module

public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Extremal Cone Elements, Potential Diameters, and Sequential Semicontinuity

In pluripotential theory and complex dynamics on compact Kähler and hyperkähler manifolds, a
pseudo-effective `(1, 1)`-cohomology class is represented by an `L¹`-compact family of zero-mean
quasi-plurisubharmonic potentials whose `L¹` diameter vanishes iff the class is rigid, contracts to
zero under expanding volume-preserving pullbacks, and varies upper semicontinuously in families.

Over `PointedCone` and `MeasureTheory`, this module establishes:
1. **Extremal elements of pointed cones and rigid-fiber lifting (`PointedCone`)**:
   `PointedCone.IsExtremalElem`, positive-scalar invariance, automatic salience, `[0, 1]`-scalar,
   order-interval, and conic-face characterizations, and `PointedCone.isExtremalElem_of_rigid_map`.
2. **Extended `L¹` distance, diameter, pullback invariance, and contraction rigidity
   (`MeasureTheory`)**: `MeasureTheory.l1Dist` and `MeasureTheory.l1Diam` in `ℝ≥0∞`, `AEMeasurable`
   vanishing criteria, `MeasurePreserving` pullback invariance, and dynamical contraction rigidity.
3. **Zero-mean normalization, local-to-global `L¹` compactness, and upper semicontinuity
   (`MeasureTheory`)**: `MeasureTheory.zero_le_sSup_of_integral_eq_zero`,
   `MeasureTheory.exists_subseq_l1_tendsto_of_local_dichotomy`,
   `MeasureTheory.integral_eq_zero_of_tendsto_l1_density`,
   `MeasureTheory.upperSemicontinuous_l1Diam_of_sequential_compactness`, and concrete examples on
   `Fin 2 → ℝ`, `Fin 3 → ℝ`, and `Set.Icc (0 : ℝ) 1`.

## Main declarations

- `PointedCone.IsExtremalElem`, `PointedCone.IsExtremalElem.salient`,
  `PointedCone.isExtremalElem_iff_ne_zero_and_isFaceOf_hull_singleton`,
  `PointedCone.isExtremalElem_of_rigid_map_monoid`, `PointedCone.isExtremalElem_of_rigid_map`.
- `MeasureTheory.l1Dist`, `MeasureTheory.l1Diam`, `MeasureTheory.MeasurePreserving.l1Dist_comp`,
  `MeasureTheory.l1Diam_eq_zero_of_le_ofReal_mul`,
  `MeasureTheory.l1Diam_eq_zero_of_measurePreserving_pullback`.
- `MeasureTheory.zero_le_sSup_of_integral_eq_zero`,
  `MeasureTheory.exists_subseq_l1_tendsto_of_local_dichotomy`,
  `MeasureTheory.integral_eq_zero_of_tendsto_l1_density`,
  `MeasureTheory.upperSemicontinuous_l1Diam_of_sequential_compactness`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

/-! ### Part 1: Extremal Elements of Pointed Cones and Rigid-Fiber Lifting -/

namespace PointedCone

section ExtremalElemMonoid

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- An element `x : E` is an **extremal element** of a pointed real cone `K` if `x ∈ K`, `x ≠ 0`,
and every decomposition `a + b = x` with `a, b ∈ K` forces both `a` and `b` to be nonnegative real
multiples of `x`. -/
def IsExtremalElem (K : PointedCone ℝ E) (x : E) : Prop :=
  x ∈ K ∧ x ≠ 0 ∧ ∀ a ∈ K, ∀ b ∈ K, a + b = x →
    (∃ c : ℝ, 0 ≤ c ∧ a = c • x) ∧ (∃ d : ℝ, 0 ≤ d ∧ b = d • x)

theorem isExtremalElem_def (K : PointedCone ℝ E) (x : E) :
    K.IsExtremalElem x = (x ∈ K ∧ x ≠ 0 ∧ ∀ a ∈ K, ∀ b ∈ K, a + b = x →
      (∃ c : ℝ, 0 ≤ c ∧ a = c • x) ∧ (∃ d : ℝ, 0 ≤ d ∧ b = d • x)) := rfl

theorem isExtremalElem_iff {K : PointedCone ℝ E} {x : E} :
    K.IsExtremalElem x ↔ x ∈ K ∧ x ≠ 0 ∧ ∀ a ∈ K, ∀ b ∈ K, a + b = x →
      (∃ c : ℝ, 0 ≤ c ∧ a = c • x) ∧ (∃ d : ℝ, 0 ≤ d ∧ b = d • x) := Iff.rfl

theorem IsExtremalElem.mem {K : PointedCone ℝ E} {x : E} (hx : K.IsExtremalElem x) : x ∈ K := hx.1

theorem IsExtremalElem.ne_zero {K : PointedCone ℝ E} {x : E} (hx : K.IsExtremalElem x) : x ≠ 0 :=
  hx.2.1

theorem IsExtremalElem.exists_smul_left {K : PointedCone ℝ E} {x a b : E}
    (hx : K.IsExtremalElem x) (ha : a ∈ K) (hb : b ∈ K) (hab : a + b = x) :
    ∃ c : ℝ, 0 ≤ c ∧ a = c • x := (hx.2.2 a ha b hb hab).1

theorem IsExtremalElem.exists_smul_right {K : PointedCone ℝ E} {x a b : E}
    (hx : K.IsExtremalElem x) (ha : a ∈ K) (hb : b ∈ K) (hab : a + b = x) :
    ∃ d : ℝ, 0 ≤ d ∧ b = d • x := (hx.2.2 a ha b hb hab).2

/-- One-sided symmetry characterization of `PointedCone.IsExtremalElem`. -/
theorem isExtremalElem_iff_left {K : PointedCone ℝ E} {x : E} :
    K.IsExtremalElem x ↔
      x ∈ K ∧ x ≠ 0 ∧ ∀ a ∈ K, ∀ b ∈ K, a + b = x → ∃ c : ℝ, 0 ≤ c ∧ a = c • x :=
  ⟨fun hx ↦ ⟨hx.1, hx.2.1, fun a ha b hb hab ↦ (hx.2.2 a ha b hb hab).1⟩,
    fun ⟨hxK, hx0, h⟩ ↦ ⟨hxK, hx0, fun a ha b hb hab ↦
      ⟨h a ha b hb hab, h b hb a ha (add_comm b a ▸ hab)⟩⟩⟩

/-- Scaling an extremal element by a strictly positive scalar preserves extremality. -/
theorem IsExtremalElem.smul {K : PointedCone ℝ E} {x : E} (hx : K.IsExtremalElem x) {r : ℝ}
    (hr : 0 < r) : K.IsExtremalElem (r • x) := by
  rw [isExtremalElem_iff_left]
  refine ⟨K.smul_mem hr.le hx.mem,
    fun h0 ↦ hx.ne_zero (by rw [← inv_smul_smul₀ hr.ne' x, h0, smul_zero]), fun a ha b hb hab ↦ ?_⟩
  obtain ⟨c, hc, ha_eq⟩ := hx.exists_smul_left (K.smul_mem (inv_pos.mpr hr).le ha)
    (K.smul_mem (inv_pos.mpr hr).le hb) (by rw [← smul_add, hab, inv_smul_smul₀ hr.ne'])
  exact ⟨c, hc, by rw [← smul_inv_smul₀ hr.ne' a, ha_eq, smul_comm]⟩

/-- Positive-scalar invariance of `PointedCone.IsExtremalElem` for `0 < r`. -/
theorem isExtremalElem_smul_iff {K : PointedCone ℝ E} {x : E} {r : ℝ} (hr : 0 < r) :
    K.IsExtremalElem (r • x) ↔ K.IsExtremalElem x :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hr.ne'] using h.smul (inv_pos.mpr hr), fun h ↦ h.smul hr⟩

/-- Linear equivalences transport extremal elements onto extremal elements of the image cone. -/
theorem IsExtremalElem.map_equiv {K : PointedCone ℝ E} {x : E} (hx : K.IsExtremalElem x)
    (e : E ≃ₗ[ℝ] F) : (K.map (e : E →ₗ[ℝ] F)).IsExtremalElem (e x) := by
  rw [isExtremalElem_iff_left]
  refine ⟨PointedCone.mem_map.mpr ⟨x, hx.mem, rfl⟩,
    fun h0 ↦ hx.ne_zero (e.injective (h0.trans (map_zero e).symm)), ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  obtain ⟨c, hc, rfl⟩ := hx.exists_smul_left ha hb (e.injective (by simpa [map_add] using hab))
  exact ⟨c, hc, map_smul e c x⟩

/-- **Rigid-fiber lifting of extremality over additive monoids**: if `f : E →ₗ[ℝ] F` maps `K` into
`L` with trivial cone kernel (`∀ y ∈ K, f y = 0 → y = 0`), `x ∈ K`, `L.IsExtremalElem (f x)`, and
`x` is rigid in its `f`-fiber (`∀ y ∈ K, f y = f x → y = x`), then `K.IsExtremalElem x`. -/
theorem isExtremalElem_of_rigid_map_monoid {K : PointedCone ℝ E} {L : PointedCone ℝ F}
    {f : E →ₗ[ℝ] F} {x : E} (hfK : ∀ y ∈ K, f y ∈ L) (hker : ∀ y ∈ K, f y = 0 → y = 0)
    (hxK : x ∈ K) (hfx : L.IsExtremalElem (f x)) (hrigid : ∀ y ∈ K, f y = f x → y = x) :
    K.IsExtremalElem x := by
  rw [isExtremalElem_iff_left]
  refine ⟨hxK, fun hx0 ↦ hfx.ne_zero (by simp [hx0]), fun a ha b hb hab ↦ ?_⟩
  obtain ⟨c, hc, hfa⟩ := hfx.exists_smul_left (hfK a ha) (hfK b hb) (by rw [← map_add, hab])
  rcases hc.eq_or_lt with rfl | hc_pos
  · exact ⟨0, le_rfl, by rw [zero_smul] at hfa; simp [hker a ha hfa]⟩
  · have hca : c⁻¹ • a = x := hrigid (c⁻¹ • a) (K.smul_mem (inv_pos.mpr hc_pos).le ha)
      (by rw [map_smul, hfa, inv_smul_smul₀ hc_pos.ne'])
    exact ⟨c, hc_pos.le, by rw [← smul_inv_smul₀ hc_pos.ne' a, hca]⟩

end ExtremalElemMonoid

section ExtremalElemGroup

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

private lemma scalar_eq_zero_of_smul_eq_zero {c : ℝ} {x : E} (hx : x ≠ 0) (hcx : c • x = 0) :
    c = 0 := by
  by_contra hc; exact hx (by rw [← inv_smul_smul₀ hc x, hcx, smul_zero])

/-- **Automatic salience**: any pointed cone `K` in a real vector space possessing at least one
extremal element `x` is salient (`K ∩ (-K) = {0}`). -/
theorem IsExtremalElem.salient {K : PointedCone ℝ E} {x : E} (hx : K.IsExtremalElem x) :
    (K : ConvexCone ℝ E).Salient := by
  intro y hy hy0 hny
  obtain ⟨d, hd, hdy⟩ := hx.exists_smul_right (K.add_mem hx.mem hy) hny (add_neg_cancel_right x y)
  obtain ⟨e, he, hey⟩ := hx.exists_smul_right (K.add_mem hx.mem hny) hy (neg_add_cancel_right x y)
  have hed : e + d = 0 := scalar_eq_zero_of_smul_eq_zero hx.ne_zero
    (by rw [add_smul, ← hey, ← hdy, add_neg_cancel])
  exact hy0 (by simp [hey, show e = 0 by linarith])

/-- For any extremal element `x` of `K`, `-x ∉ K`. -/
theorem IsExtremalElem.neg_notMem {K : PointedCone ℝ E} {x : E} (hx : K.IsExtremalElem x) :
    -x ∉ K := hx.salient x hx.mem hx.ne_zero

/-- Unit-interval characterization of `PointedCone.IsExtremalElem` in a real vector space. -/
theorem isExtremalElem_iff_exists_mem_Icc {K : PointedCone ℝ E} {x : E} :
    K.IsExtremalElem x ↔ x ∈ K ∧ x ≠ 0 ∧ ∀ a ∈ K, ∀ b ∈ K, a + b = x →
      ∃ c ∈ Set.Icc (0 : ℝ) 1, a = c • x ∧ b = (1 - c) • x := by
  refine ⟨fun hx ↦ ⟨hx.mem, hx.ne_zero, fun a ha b hb hab ↦ ?_⟩,
    fun ⟨hxK, hx0, hIcc⟩ ↦ ⟨hxK, hx0, fun a ha b hb hab ↦ ?_⟩⟩
  · obtain ⟨⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩⟩ := hx.2.2 a ha b hb hab
    have hcd1 : c + d - 1 = 0 := scalar_eq_zero_of_smul_eq_zero hx.ne_zero
      (by rw [sub_smul, add_smul, one_smul, hab, sub_self])
    exact ⟨c, ⟨hc, by linarith⟩, rfl, by rw [show d = 1 - c by linarith]⟩
  · obtain ⟨c, ⟨hc0, hc1⟩, rfl, rfl⟩ := hIcc a ha b hb hab
    exact ⟨⟨c, hc0, rfl⟩, ⟨1 - c, sub_nonneg.mpr hc1, rfl⟩⟩

/-- Conic order-interval characterization of `PointedCone.IsExtremalElem`: `x` is extremal in `K`
iff `x ∈ K`, `x ≠ 0`, and every `a ∈ K` with `x - a ∈ K` lies in `[0, 1] • x`. -/
theorem isExtremalElem_iff_sub_mem {K : PointedCone ℝ E} {x : E} :
    K.IsExtremalElem x ↔
      x ∈ K ∧ x ≠ 0 ∧ ∀ a ∈ K, x - a ∈ K → ∃ c ∈ Set.Icc (0 : ℝ) 1, a = c • x := by
  rw [isExtremalElem_iff_exists_mem_Icc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h a ha hxa ↦ ?_, fun h a ha b hb hab ↦ ?_⟩
  · obtain ⟨c, hc, ha_eq, _⟩ := h a ha (x - a) hxa (add_sub_cancel a x)
    exact ⟨c, hc, ha_eq⟩
  · obtain ⟨c, hc, rfl⟩ := h a ha (by rwa [← hab, add_sub_cancel_left])
    exact ⟨c, hc, rfl, by rw [eq_sub_of_add_eq' hab, sub_smul, one_smul]⟩

/-- **Conic face characterization**: in a real vector space, `K.IsExtremalElem x` holds if and only
if `x ≠ 0` and the ray `ℝ ∙₊ x` is a face of `K`. -/
theorem isExtremalElem_iff_ne_zero_and_isFaceOf_hull_singleton {K : PointedCone ℝ E} {x : E} :
    K.IsExtremalElem x ↔ x ≠ 0 ∧ (ℝ ∙₊ x).IsFaceOf K := by
  constructor
  · intro hx
    refine ⟨hx.ne_zero, IsFaceOf.of_mem_of_add_mem_left
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx.mem)) fun {a b} ha hb hab ↦ ?_⟩
    obtain ⟨r, hr, hrx⟩ := PointedCone.mem_hull_singleton.mp hab
    rcases hr.eq_or_lt with rfl | hr_pos
    · rw [zero_smul] at hrx
      have hna : -a ∈ K := by rwa [show -a = b by rw [← add_eq_zero_iff_neg_eq]; exact hrx.symm]
      exact by_cases (fun ha0 : a = 0 ↦ by simp [ha0]) fun ha0 ↦ (hx.salient a ha ha0 hna).elim
    · obtain ⟨c, hc, hca⟩ := hx.exists_smul_left (K.smul_mem (inv_pos.mpr hr_pos).le ha)
        (K.smul_mem (inv_pos.mpr hr_pos).le hb)
        (by rw [← smul_add, ← hrx, inv_smul_smul₀ hr_pos.ne'])
      exact PointedCone.mem_hull_singleton.mpr ⟨r * c, mul_nonneg hr_pos.le hc,
        by rw [mul_smul, ← hca, smul_inv_smul₀ hr_pos.ne']⟩
  · rintro ⟨hx0, hF⟩
    have hx_ray : x ∈ (ℝ ∙₊ x) := PointedCone.subset_hull rfl
    refine ⟨hF.le hx_ray, hx0, fun a ha b hb hab ↦ ?_⟩
    obtain ⟨ha_ray, hb_ray⟩ := (hF.add_mem_iff_mem ha hb).mp (hab.symm ▸ hx_ray)
    obtain ⟨c, hc, hcx⟩ := PointedCone.mem_hull_singleton.mp ha_ray
    obtain ⟨d, hd, hdx⟩ := PointedCone.mem_hull_singleton.mp hb_ray
    exact ⟨⟨c, hc, hcx.symm⟩, ⟨d, hd, hdx.symm⟩⟩

/-- In a real vector space `E`, rigidity of `x ∈ K` in its `f`-fiber (`∀ y ∈ K, f y = f x → y = x`)
automatically forces `f` to have trivial cone kernel (`∀ y ∈ K, f y = 0 → y = 0`). -/
theorem cone_ker_eq_zero_of_rigid_fiber {K : PointedCone ℝ E} {f : E →ₗ[ℝ] F} {x : E}
    (hxK : x ∈ K) (hrigid : ∀ y ∈ K, f y = f x → y = x) :
    ∀ y ∈ K, f y = 0 → y = 0 := fun y hy hfy ↦ by
  simpa using congrArg (-x + ·) (hrigid (x + y) (K.add_mem hxK hy) (by rw [map_add, hfy, add_zero]))

/-- **Rigid-fiber lifting of extremality**: let `K : PointedCone ℝ E` in a real vector space `E`,
`L : PointedCone ℝ F`, `f : E →ₗ[ℝ] F` mapping `K` into `L`, and `x ∈ K`. If
`L.IsExtremalElem (f x)` and `x` is rigid in its `f`-fiber (`∀ y ∈ K, f y = f x → y = x`), then
`K.IsExtremalElem x`. -/
theorem isExtremalElem_of_rigid_map {K : PointedCone ℝ E} {L : PointedCone ℝ F}
    {f : E →ₗ[ℝ] F} {x : E} (hfK : ∀ y ∈ K, f y ∈ L) (hxK : x ∈ K)
    (hfx : L.IsExtremalElem (f x)) (hrigid : ∀ y ∈ K, f y = f x → y = x) :
    K.IsExtremalElem x :=
  isExtremalElem_of_rigid_map_monoid hfK (cone_ker_eq_zero_of_rigid_fiber hxK hrigid) hxK hfx hrigid

end ExtremalElemGroup

end PointedCone

/-! ### Part 2: Extended `L¹` Distance, Diameter, Invariance, and Contraction Rigidity -/

namespace MeasureTheory

section L1DistAndDiam

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private lemma aemeasurable_abs {μ : Measure X} {f : X → ℝ} (hf : AEMeasurable f μ) :
    AEMeasurable (fun x ↦ |f x|) μ := continuous_abs.measurable.comp_aemeasurable hf

/-- Extended `L¹` distance `∫⁻ x, ENNReal.ofReal |φ x - ψ x| ∂μ` between `φ, ψ : X → ℝ`. -/
noncomputable def l1Dist (μ : Measure X) (φ ψ : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal |φ x - ψ x| ∂μ

theorem l1Dist_def (μ : Measure X) (φ ψ : X → ℝ) :
    l1Dist μ φ ψ = ∫⁻ x, ENNReal.ofReal |φ x - ψ x| ∂μ := rfl

@[simp, grind =] theorem l1Dist_self (μ : Measure X) (φ : X → ℝ) : l1Dist μ φ φ = 0 := by
  simp [l1Dist]

@[simp] theorem l1Dist_zero_measure (φ ψ : X → ℝ) : l1Dist (0 : Measure X) φ ψ = 0 := by
  simp [l1Dist]

/-- Symmetry of `MeasureTheory.l1Dist`. -/
theorem l1Dist_comm (μ : Measure X) (φ ψ : X → ℝ) : l1Dist μ φ ψ = l1Dist μ ψ φ := by
  simp only [l1Dist, abs_sub_comm]

/-- Triangle inequality for `MeasureTheory.l1Dist` when `φ - χ` is `μ`-a.e. measurable. -/
theorem l1Dist_triangle_of_aemeasurable_sub {μ : Measure X} {φ χ ψ : X → ℝ}
    (hφχ : AEMeasurable (fun x ↦ φ x - χ x) μ) :
    l1Dist μ φ ψ ≤ l1Dist μ φ χ + l1Dist μ χ ψ := by
  rw [l1Dist_def, l1Dist_def, l1Dist_def,
    ← lintegral_add_left' (aemeasurable_abs hφχ).ennreal_ofReal]
  exact lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (abs_sub_le (φ x) (χ x) (ψ x))).trans_eq
    (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))

/-- Triangle inequality for `MeasureTheory.l1Dist` for `μ`-a.e. measurable `φ` and `χ`. -/
theorem l1Dist_triangle {μ : Measure X} {φ χ ψ : X → ℝ}
    (hφ : AEMeasurable φ μ) (hχ : AEMeasurable χ μ) :
    l1Dist μ φ ψ ≤ l1Dist μ φ χ + l1Dist μ χ ψ :=
  l1Dist_triangle_of_aemeasurable_sub (hφ.sub hχ)

/-- Scalar homogeneity of `MeasureTheory.l1Dist`. -/
@[simp] theorem l1Dist_smul (μ : Measure X) (c : ℝ) (φ ψ : X → ℝ) :
    l1Dist μ (c • φ) (c • ψ) = ENNReal.ofReal |c| * l1Dist μ φ ψ := by
  rw [l1Dist_def, l1Dist_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]

@[simp] theorem l1Dist_add_right (μ : Measure X) (φ ψ u : X → ℝ) :
    l1Dist μ (φ + u) (ψ + u) = l1Dist μ φ ψ := by simp [l1Dist, add_sub_add_right_eq_sub]

@[simp] theorem l1Dist_add_left (μ : Measure X) (u φ ψ : X → ℝ) :
    l1Dist μ (u + φ) (u + ψ) = l1Dist μ φ ψ := by simp [l1Dist, add_sub_add_left_eq_sub]

/-- Additive constant invariance of `MeasureTheory.l1Dist`. -/
@[simp] theorem l1Dist_add_const (μ : Measure X) (φ ψ : X → ℝ) (c : ℝ) :
    l1Dist μ (fun x ↦ φ x + c) (fun x ↦ ψ x + c) = l1Dist μ φ ψ :=
  l1Dist_add_right μ φ ψ (fun _ ↦ c)

/-- Monotonicity of `MeasureTheory.l1Dist` with respect to restriction to a subset. -/
theorem l1Dist_restrict_le_of_subset (μ : Measure X) {s t : Set X} (hst : s ⊆ t) (φ ψ : X → ℝ) :
    l1Dist (μ.restrict s) φ ψ ≤ l1Dist (μ.restrict t) φ ψ :=
  lintegral_mono' (Measure.restrict_mono hst le_rfl) le_rfl

/-- Almost-everywhere equality characterization of `l1Dist μ φ ψ = 0` for `AEMeasurable`
functions. -/
theorem l1Dist_eq_zero_iff {μ : Measure X} {φ ψ : X → ℝ}
    (hφ : AEMeasurable φ μ) (hψ : AEMeasurable ψ μ) :
    l1Dist μ φ ψ = 0 ↔ φ =ᵐ[μ] ψ := by
  have hsub : AEMeasurable (fun x ↦ φ x - ψ x) μ := hφ.sub hψ
  rw [l1Dist_def, lintegral_eq_zero_iff' (aemeasurable_abs hsub).ennreal_ofReal]
  exact ⟨fun h ↦ h.mono fun _ hx ↦
    sub_eq_zero.mp (abs_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp hx)),
    fun h ↦ h.mono fun _ hx ↦ by simp [hx]⟩

/-- Bochner integral representation of `MeasureTheory.l1Dist` when `φ - ψ` is `μ`-integrable. -/
theorem l1Dist_eq_ofReal_integral_abs_of_integrable_sub {μ : Measure X} {φ ψ : X → ℝ}
    (h : Integrable (fun x ↦ φ x - ψ x) μ) :
    l1Dist μ φ ψ = ENNReal.ofReal (∫ x, |φ x - ψ x| ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal h.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm

/-- Bochner integral representation of `MeasureTheory.l1Dist` for `μ`-integrable `φ` and `ψ`. -/
theorem l1Dist_eq_ofReal_integral_abs {μ : Measure X} {φ ψ : X → ℝ}
    (hφ : Integrable φ μ) (hψ : Integrable ψ μ) :
    l1Dist μ φ ψ = ENNReal.ofReal (∫ x, |φ x - ψ x| ∂μ) :=
  l1Dist_eq_ofReal_integral_abs_of_integrable_sub (hφ.sub hψ)

/-- Finiteness `l1Dist μ φ ψ < ⊤` when `φ - ψ` is `μ`-integrable. -/
theorem l1Dist_lt_top_of_integrable_sub {μ : Measure X} {φ ψ : X → ℝ}
    (h : Integrable (fun x ↦ φ x - ψ x) μ) : l1Dist μ φ ψ < ⊤ :=
  l1Dist_eq_ofReal_integral_abs_of_integrable_sub h ▸ ENNReal.ofReal_lt_top

/-- Equivalence between `Integrable (φ - ψ) μ` and `l1Dist μ φ ψ < ⊤` under `AEMeasurable`. -/
theorem integrable_sub_iff_l1Dist_lt_top {μ : Measure X} {φ ψ : X → ℝ}
    (h : AEMeasurable (fun x ↦ φ x - ψ x) μ) :
    Integrable (fun x ↦ φ x - ψ x) μ ↔ l1Dist μ φ ψ < ⊤ := by
  refine ⟨l1Dist_lt_top_of_integrable_sub, fun hlt ↦ ⟨h.aestronglyMeasurable, ?_⟩⟩
  rw [hasFiniteIntegral_def]
  exact (lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal_abs _).trans_lt hlt

/-- Real value `(l1Dist μ φ ψ).toReal = ∫ x, |φ x - ψ x| ∂μ` when `φ - ψ` is `μ`-integrable. -/
theorem toReal_l1Dist_of_integrable_sub {μ : Measure X} {φ ψ : X → ℝ}
    (h : Integrable (fun x ↦ φ x - ψ x) μ) :
    (l1Dist μ φ ψ).toReal = ∫ x, |φ x - ψ x| ∂μ := by
  rw [l1Dist_eq_ofReal_integral_abs_of_integrable_sub h,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

/-- Extended `L¹` diameter `⨆ (φ ∈ S) (ψ ∈ S), l1Dist μ φ ψ` of a family `S : Set (X → ℝ)`. -/
noncomputable def l1Diam (μ : Measure X) (S : Set (X → ℝ)) : ℝ≥0∞ :=
  ⨆ (φ ∈ S) (ψ ∈ S), l1Dist μ φ ψ

theorem l1Diam_def (μ : Measure X) (S : Set (X → ℝ)) :
    l1Diam μ S = ⨆ (φ ∈ S) (ψ ∈ S), l1Dist μ φ ψ := rfl

/-- Pairwise distance bound `l1Dist μ φ ψ ≤ l1Diam μ S` for `φ, ψ ∈ S`. -/
theorem l1Dist_le_l1Diam {μ : Measure X} {S : Set (X → ℝ)} {φ ψ : X → ℝ}
    (hφ : φ ∈ S) (hψ : ψ ∈ S) : l1Dist μ φ ψ ≤ l1Diam μ S :=
  le_iSup₂_of_le φ hφ (le_iSup₂_of_le ψ hψ le_rfl)

/-- Upper-bound characterization of `MeasureTheory.l1Diam`. -/
theorem l1Diam_le_iff {μ : Measure X} {S : Set (X → ℝ)} {c : ℝ≥0∞} :
    l1Diam μ S ≤ c ↔ ∀ φ ∈ S, ∀ ψ ∈ S, l1Dist μ φ ψ ≤ c := by simp [l1Diam]

@[simp, grind =] theorem l1Diam_empty (μ : Measure X) : l1Diam μ ∅ = 0 := by simp [l1Diam]

@[simp, grind =] theorem l1Diam_singleton (μ : Measure X) (φ : X → ℝ) : l1Diam μ {φ} = 0 := by
  simp [l1Diam]

@[simp] theorem l1Diam_zero_measure (S : Set (X → ℝ)) : l1Diam (0 : Measure X) S = 0 := by
  simp [l1Diam]

/-- Subset monotonicity of `MeasureTheory.l1Diam`. -/
theorem l1Diam_mono {μ : Measure X} {S T : Set (X → ℝ)} (hST : S ⊆ T) :
    l1Diam μ S ≤ l1Diam μ T :=
  l1Diam_le_iff.mpr fun _ hφ _ hψ ↦ l1Dist_le_l1Diam (hST hφ) (hST hψ)

/-- Vanishing characterization of `MeasureTheory.l1Diam` for `AEMeasurable` families. -/
theorem l1Diam_eq_zero_iff {μ : Measure X} {S : Set (X → ℝ)} (hS : ∀ φ ∈ S, AEMeasurable φ μ) :
    l1Diam μ S = 0 ↔ ∀ φ ∈ S, ∀ ψ ∈ S, φ =ᵐ[μ] ψ := by
  rw [← nonpos_iff_eq_zero, l1Diam_le_iff]
  exact forall₂_congr fun φ hφ ↦ forall₂_congr fun ψ hψ ↦
    nonpos_iff_eq_zero.trans (l1Dist_eq_zero_iff (hS φ hφ) (hS ψ hψ))

/-- Scalar homogeneity of `MeasureTheory.l1Diam`. -/
theorem l1Diam_smul (μ : Measure X) (c : ℝ) (S : Set (X → ℝ)) :
    l1Diam μ ((c • ·) '' S) = ENNReal.ofReal |c| * l1Diam μ S := by
  simp only [l1Diam, iSup_image, l1Dist_smul, ENNReal.mul_iSup]

/-- Left-translation invariance of `MeasureTheory.l1Diam` by any shift function `u : X → ℝ`. -/
theorem l1Diam_image_add_left (μ : Measure X) (u : X → ℝ) (S : Set (X → ℝ)) :
    l1Diam μ ((u + ·) '' S) = l1Diam μ S := by simp only [l1Diam, iSup_image, l1Dist_add_left]

/-- Right-translation invariance of `MeasureTheory.l1Diam` by any shift function `u : X → ℝ`. -/
theorem l1Diam_image_add_right (μ : Measure X) (S : Set (X → ℝ)) (u : X → ℝ) :
    l1Diam μ ((· + u) '' S) = l1Diam μ S := by simp only [l1Diam, iSup_image, l1Dist_add_right]

/-- Additive constant invariance of `MeasureTheory.l1Diam`. -/
theorem l1Diam_image_add_const (μ : Measure X) (S : Set (X → ℝ)) (c : ℝ) :
    l1Diam μ ((fun φ x ↦ φ x + c) '' S) = l1Diam μ S :=
  l1Diam_image_add_right μ S (fun _ ↦ c)

/-- **Measure-preserving pullback invariance of `l1Dist`** for `ν`-a.e. measurable `φ, ψ`. -/
theorem MeasurePreserving.l1Dist_comp_of_aemeasurable {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) {φ ψ : Y → ℝ}
    (hφ : AEMeasurable φ ν) (hψ : AEMeasurable ψ ν) :
    l1Dist μ (φ ∘ f) (ψ ∘ f) = l1Dist ν φ ψ :=
  hf.lintegral_comp' (f := fun y ↦ ENNReal.ofReal |φ y - ψ y|)
    (aemeasurable_abs (hφ.sub hψ)).ennreal_ofReal

/-- **Measure-preserving pullback invariance of `l1Dist`** for measurable `φ, ψ`. -/
theorem MeasurePreserving.l1Dist_comp {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) {φ ψ : Y → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) :
    l1Dist μ (φ ∘ f) (ψ ∘ f) = l1Dist ν φ ψ :=
  hf.l1Dist_comp_of_aemeasurable hφ.aemeasurable hψ.aemeasurable

/-- **Measure-preserving pullback invariance of `l1Diam`** for `ν`-a.e. measurable families. -/
theorem MeasurePreserving.l1Diam_image_comp_of_aemeasurable {μ : Measure X} {ν : Measure Y}
    {f : X → Y} (hf : MeasurePreserving f μ ν) {S : Set (Y → ℝ)}
    (hS : ∀ φ ∈ S, AEMeasurable φ ν) :
    l1Diam μ ((· ∘ f) '' S) = l1Diam ν S := by
  simp only [l1Diam, iSup_image]
  exact iSup_congr fun φ ↦ iSup_congr fun hφ ↦ iSup_congr fun ψ ↦ iSup_congr fun hψ ↦
    hf.l1Dist_comp_of_aemeasurable (hS φ hφ) (hS ψ hψ)

/-- **Measure-preserving pullback invariance of `l1Diam`** for measurable families. -/
theorem MeasurePreserving.l1Diam_image_comp {μ : Measure X} {ν : Measure Y}
    {f : X → Y} (hf : MeasurePreserving f μ ν) {S : Set (Y → ℝ)} (hS : ∀ φ ∈ S, Measurable φ) :
    l1Diam μ ((· ∘ f) '' S) = l1Diam ν S :=
  hf.l1Diam_image_comp_of_aemeasurable fun φ hφ ↦ (hS φ hφ).aemeasurable

/-- **Unconditional pullback invariance of `l1Dist`** along a measure-preserving measurable
embedding. -/
theorem MeasurePreserving.l1Dist_comp_of_measurableEmbedding {μ : Measure X} {ν : Measure Y}
    {f : X → Y} (hf : MeasurePreserving f μ ν) (hfe : MeasurableEmbedding f) (φ ψ : Y → ℝ) :
    l1Dist μ (φ ∘ f) (ψ ∘ f) = l1Dist ν φ ψ :=
  hf.lintegral_comp_emb hfe (fun y ↦ ENNReal.ofReal |φ y - ψ y|)

/-- **Unconditional pullback invariance of `l1Diam`** along a measure-preserving measurable
embedding. -/
theorem MeasurePreserving.l1Diam_image_comp_of_measurableEmbedding {μ : Measure X} {ν : Measure Y}
    {f : X → Y} (hf : MeasurePreserving f μ ν) (hfe : MeasurableEmbedding f) (S : Set (Y → ℝ)) :
    l1Diam μ ((· ∘ f) '' S) = l1Diam ν S := by
  simp only [l1Diam, iSup_image, hf.l1Dist_comp_of_measurableEmbedding hfe]

/-- **Contraction rigidity of `l1Diam`**: if `l1Diam μ S < ⊤` and
`l1Diam μ S ≤ ENNReal.ofReal c * l1Diam μ S` for some `c < 1`, then `l1Diam μ S = 0`. -/
theorem l1Diam_eq_zero_of_le_ofReal_mul {μ : Measure X} {S : Set (X → ℝ)}
    (hdiam : l1Diam μ S < ⊤) {c : ℝ} (hc : c < 1)
    (hle : l1Diam μ S ≤ ENNReal.ofReal c * l1Diam μ S) :
    l1Diam μ S = 0 := by
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiam.ne) hle
  rw [ENNReal.toReal_mul] at htr
  have htrc : (ENNReal.ofReal c).toReal < 1 := by
    rcases le_total 0 c with hc0 | hc0
    · rwa [ENNReal.toReal_ofReal hc0]
    · rw [ENNReal.ofReal_of_nonpos hc0, ENNReal.toReal_zero]; exact zero_lt_one
  have h0 : (l1Diam μ S).toReal = 0 := by nlinarith [ENNReal.toReal_nonneg (a := l1Diam μ S)]
  exact (ENNReal.toReal_eq_zero_iff (l1Diam μ S)).mp h0 |>.resolve_right hdiam.ne

/-- **Dynamical pullback contraction rigidity**: if `f : X → X` preserves `μ`, `1 < lam`, `S`
consists of `μ`-a.e. measurable functions with `l1Diam μ S < ⊤`, and every potential in `S` lies in
`{u + lam⁻¹ • (φ ∘ f) | φ ∈ S}` for a shift function `u : X → ℝ`, then `l1Diam μ S = 0`. -/
theorem l1Diam_eq_zero_of_measurePreserving_pullback {μ : Measure X} {f : X → X}
    (hf : MeasurePreserving f μ μ) {lam : ℝ} (hlam : 1 < lam) (u : X → ℝ) {S : Set (X → ℝ)}
    (hS : ∀ φ ∈ S, AEMeasurable φ μ) (hdiam : l1Diam μ S < ⊤)
    (hsub : S ⊆ (fun φ ↦ u + lam⁻¹ • (φ ∘ f)) '' S) :
    l1Diam μ S = 0 := by
  refine l1Diam_eq_zero_of_le_ofReal_mul hdiam (inv_lt_one_of_one_lt₀ hlam)
    ((l1Diam_mono hsub).trans (l1Diam_le_iff.mpr ?_))
  rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩
  rw [l1Dist_add_left, l1Dist_smul, abs_of_pos (inv_pos.mpr (zero_lt_one.trans hlam)),
    hf.l1Dist_comp_of_aemeasurable (hS φ hφ) (hS ψ hψ)]
  exact mul_le_mul_of_nonneg_left (l1Dist_le_l1Diam hφ hψ) zero_le

end L1DistAndDiam

/-! ### Part 3: Zero-Mean Normalization, Local-to-Global `L¹` Compactness, and Semicontinuity -/

section ZeroMeanAndBounds

variable {X : Type*} [MeasurableSpace X]

/-- If `μ ≠ 0`, `Integrable φ μ`, and `0 ≤ ∫ x, φ x ∂μ`, then `0 ≤ φ x₀` for some `x₀ : X`. -/
theorem exists_nonneg_of_integral_nonneg {μ : Measure X} (hμ : μ ≠ 0) {φ : X → ℝ}
    (hint : Integrable φ μ) (hnonneg : 0 ≤ ∫ x, φ x ∂μ) :
    ∃ x₀ : X, 0 ≤ φ x₀ := by
  by_contra hall; push Not at hall
  have hsupp : Function.support (fun x ↦ -φ x) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ neg_ne_zero.mpr (hall x).ne
  have hμ_univ : 0 < μ Set.univ := pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp hμ)
  have hpos : 0 < ∫ x, -φ x ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun x ↦ neg_nonneg.mpr (hall x).le) hint.neg).mpr
      (hsupp ▸ hμ_univ)
  rw [integral_neg] at hpos; linarith

/-- If `μ ≠ 0`, `Integrable φ μ`, `0 ≤ ∫ x, φ x ∂μ`, and `BddAbove (Set.range φ)`, then
`0 ≤ sSup (Set.range φ)`. -/
theorem zero_le_sSup_of_integral_nonneg {μ : Measure X} (hμ : μ ≠ 0) {φ : X → ℝ}
    (hint : Integrable φ μ) (hnonneg : 0 ≤ ∫ x, φ x ∂μ) (hbdd : BddAbove (Set.range φ)) :
    0 ≤ sSup (Set.range φ) :=
  let ⟨x₀, hx₀⟩ := exists_nonneg_of_integral_nonneg hμ hint hnonneg
  hx₀.trans (le_csSup hbdd (Set.mem_range_self x₀))

/-- **Nonnegativity of the supremum of a zero-mean potential**: if `μ ≠ 0`, `Integrable φ μ`,
`∫ x, φ x ∂μ = 0`, and `BddAbove (Set.range φ)`, then `0 ≤ sSup (Set.range φ)`. -/
theorem zero_le_sSup_of_integral_eq_zero {μ : Measure X} (hμ : μ ≠ 0) {φ : X → ℝ}
    (hint : Integrable φ μ) (hzero : ∫ x, φ x ∂μ = 0) (hbdd : BddAbove (Set.range φ)) :
    0 ≤ sSup (Set.range φ) :=
  zero_le_sSup_of_integral_nonneg hμ hint hzero.ge hbdd

/-- **Uniform `L¹` norm bound from an upper bound and an integral lower bound**: on a finite measure
space, if `Integrable φ μ`, `φ x ≤ M` everywhere, and `C ≤ ∫ x, φ x ∂μ`, then
`∫ x, |φ x| ∂μ ≤ 2 * max M 0 * μ.real Set.univ - C`. -/
theorem integral_abs_le_of_le_of_le_integral {μ : Measure X} [IsFiniteMeasure μ] {φ : X → ℝ}
    (hint : Integrable φ μ) {M C : ℝ} (hM : ∀ x, φ x ≤ M) (hC : C ≤ ∫ x, φ x ∂μ) :
    ∫ x, |φ x| ∂μ ≤ 2 * max M 0 * μ.real Set.univ - C := by
  have hle : ∫ x, |φ x| ∂μ ≤ ∫ x, ((fun _ ↦ 2 * max M 0) x - φ x) ∂μ := by
    refine integral_mono hint.abs ((integrable_const (2 * max M 0)).sub hint) fun x ↦ ?_
    have hmx : max (φ x) 0 ≤ max M 0 := max_le_max_right 0 (hM x)
    rcases le_total 0 (φ x) with h0 | h0
    · rw [abs_of_nonneg h0]; rw [max_eq_left h0] at hmx; linarith
    · rw [abs_of_nonpos h0]; linarith [le_max_right M 0]
  rw [integral_sub (integrable_const _) hint, integral_const, smul_eq_mul, mul_comm (μ.real _)]
    at hle
  linarith

end ZeroMeanAndBounds

section LocalToGlobalCompactness

variable {X : Type*} [MeasurableSpace X]

private lemma tendsto_zero_of_le_ennreal {f g : ℕ → ℝ≥0∞} (hle : ∀ k, f k ≤ g k)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) :=
  ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
    (ENNReal.tendsto_nhds_zero.mp hg ε hε).mono fun k hk ↦ (hle k).trans hk

private lemma glue_two_measurable_l1 {μ : Measure X} {U₁ U₂ : Set X}
    (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂) {u : ℕ → X → ℝ} {ψ₁ ψ₂ : X → ℝ}
    (hint₁ : IntegrableOn ψ₁ U₁ μ) (hint₂ : IntegrableOn ψ₂ U₂ μ)
    (hlim₁ : Tendsto (fun k ↦ l1Dist (μ.restrict U₁) (u k) ψ₁) atTop (𝓝 0))
    (hlim₂ : Tendsto (fun k ↦ l1Dist (μ.restrict U₂) (u k) ψ₂) atTop (𝓝 0)) :
    ∃ ψ : X → ℝ, IntegrableOn ψ (U₁ ∪ U₂) μ ∧
      Tendsto (fun k ↦ l1Dist (μ.restrict (U₁ ∪ U₂)) (u k) ψ) atTop (𝓝 0) := by
  classical
  let ψ : X → ℝ := U₁.piecewise ψ₁ ψ₂
  have hψU₁ : IntegrableOn ψ U₁ μ :=
    hint₁.congr_fun (fun x hx ↦ (Set.piecewise_eq_of_mem U₁ ψ₁ ψ₂ hx).symm) hU₁
  have hψdiff : IntegrableOn ψ (U₂ \ U₁) μ := (hint₂.mono_set Set.sdiff_subset).congr_fun
    (fun x hx ↦ (Set.piecewise_eq_of_notMem U₁ ψ₁ ψ₂ hx.2).symm) (hU₂.diff hU₁)
  have hunion : U₁ ∪ U₂ = U₁ ∪ (U₂ \ U₁) := Set.union_sdiff_self.symm
  refine ⟨ψ, hunion ▸ hψU₁.union hψdiff, ?_⟩
  have heq : ∀ k, l1Dist (μ.restrict (U₁ ∪ U₂)) (u k) ψ =
      l1Dist (μ.restrict U₁) (u k) ψ₁ + l1Dist (μ.restrict (U₂ \ U₁)) (u k) ψ₂ := fun k ↦ by
    rw [hunion, l1Dist_def, lintegral_union (hU₂.diff hU₁) disjoint_sdiff_self_right]
    exact congrArg₂ (· + ·)
      (setLIntegral_congr_fun hU₁ fun x hx ↦ by simp [ψ, Set.piecewise_eq_of_mem U₁ ψ₁ ψ₂ hx])
      (setLIntegral_congr_fun (hU₂.diff hU₁) fun x hx ↦ by
        simp [ψ, Set.piecewise_eq_of_notMem U₁ ψ₁ ψ₂ hx.2])
  have hsum : Tendsto
      (fun k ↦ l1Dist (μ.restrict U₁) (u k) ψ₁ + l1Dist (μ.restrict (U₂ \ U₁)) (u k) ψ₂)
      atTop (𝓝 0) := by
    simpa using hlim₁.add (tendsto_zero_of_le_ennreal
      (fun k ↦ l1Dist_restrict_le_of_subset μ Set.sdiff_subset (u k) ψ₂) hlim₂)
  exact hsum.congr fun k ↦ (heq k).symm

private lemma glue_finset_l1 {ι : Type*} {μ : Measure X} (S : Finset ι) {V : ι → Set X}
    (hV_meas : ∀ i ∈ S, MeasurableSet (V i)) {u : ℕ → X → ℝ}
    (hloc : ∀ i ∈ S, ∃ ψ : X → ℝ, IntegrableOn ψ (V i) μ ∧
      Tendsto (fun k ↦ l1Dist (μ.restrict (V i)) (u k) ψ) atTop (𝓝 0)) :
    ∃ ψ : X → ℝ, IntegrableOn ψ (⋃ i ∈ S, V i) μ ∧
      Tendsto (fun k ↦ l1Dist (μ.restrict (⋃ i ∈ S, V i)) (u k) ψ) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert a T haT ih =>
    obtain ⟨ψa, hinta, hlima⟩ := hloc a (Finset.mem_insert_self a T)
    obtain ⟨ψT, hintT, hlimT⟩ := ih (fun i hi ↦ hV_meas i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hloc i (Finset.mem_insert_of_mem hi))
    obtain ⟨ψ, hint, hlim⟩ := glue_two_measurable_l1 (hV_meas a (Finset.mem_insert_self a T))
      (Finset.measurableSet_biUnion T fun i hi ↦ hV_meas i (Finset.mem_insert_of_mem hi))
      hinta hintT hlima hlimT
    simpa only [Finset.set_biUnion_insert] using ⟨ψ, hint, hlim⟩

variable [TopologicalSpace X]

private lemma not_unif_neg_infty_of_l1_on_open_inter [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {W : Set X} (hW_open : IsOpen W)
    (hW_ne : W.Nonempty) {u : ℕ → X → ℝ} (hu_int : ∀ k, IntegrableOn (u k) W μ) {ψ : X → ℝ}
    (hψ_int : IntegrableOn ψ W μ)
    (hl1 : Tendsto (fun k ↦ l1Dist (μ.restrict W) (u k) ψ) atTop (𝓝 0)) :
    ¬ (∀ A : ℝ, ∀ᶠ k in atTop, ∀ y ∈ W, u k y ≤ A) := by
  intro hunif
  have hμW_pos : 0 < μ.real W :=
    ENNReal.toReal_pos (hW_open.measure_ne_zero μ hW_ne) (measure_ne_top μ W)
  have hdiff : Tendsto (fun k ↦ ∫ x in W, |u k x - ψ x| ∂μ) atTop (𝓝 0) :=
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hl1).congr fun k ↦
      toReal_l1Dist_of_integrable_sub ((hu_int k).sub hψ_int)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hdiff 1 zero_lt_one
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hunif ((∫ x in W, ψ x ∂μ - 2) / μ.real W))
  let k₀ : ℕ := max N₁ N₂
  have hdist := hN₁ k₀ (le_max_left N₁ N₂)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hdist
  have hlow : ∫ x in W, ψ x ∂μ - ∫ x in W, u k₀ x ∂μ ≤ ∫ x in W, |u k₀ x - ψ x| ∂μ := by
    rw [← integral_sub hψ_int (hu_int k₀)]
    exact (le_abs_self _).trans
      (by simpa [abs_sub_comm] using abs_integral_le_integral_abs (f := fun x ↦ ψ x - u k₀ x))
  have hup : ∫ x in W, u k₀ x ∂μ ≤ ∫ x in W, ψ x ∂μ - 2 := by
    have hle := setIntegral_mono_on (hu_int k₀) (integrableOn_const (hs := measure_ne_top μ W))
      hW_open.measurableSet (hN₂ k₀ (le_max_right N₁ N₂))
    rwa [setIntegral_const, smul_eq_mul, mul_div_cancel₀ _ hμW_pos.ne'] at hle
  linarith

/-- **Local-to-global `L¹` subsequence compactness from a local dichotomy**: on a compact connected
topological space `X` with `[OpensMeasurableSpace X]` and a finite open-positive measure `μ`, let
`φ : ℕ → X → ℝ` be a sequence of `μ`-integrable functions with uniformly lower-bounded integrals
`C ≤ ∫ x, φ n x ∂μ`. Suppose every `x : X` admits an open neighborhood `V` on which every
subsequence `φ ∘ σ` either diverges uniformly to `-∞` or admits a further subsequence converging in
`L¹(μ.restrict V)` to an `IntegrableOn` limit. Then `φ` admits a subsequence converging in `L¹(μ)`
to a `μ`-integrable (hence `AEMeasurable`) function `ψ : X → ℝ`. -/
theorem exists_subseq_l1_tendsto_of_local_dichotomy [CompactSpace X] [ConnectedSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {φ : ℕ → X → ℝ} (hφ : ∀ n, Integrable (φ n) μ) {C : ℝ} (hC : ∀ n, C ≤ ∫ x, φ n x ∂μ)
    (hdich : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ σ : ℕ → ℕ, StrictMono σ →
        (∀ A : ℝ, ∀ᶠ k in atTop, ∀ y ∈ V, φ (σ k) y ≤ A) ∨
        (∃ (τ : ℕ → ℕ) (ψ : X → ℝ), StrictMono τ ∧ IntegrableOn ψ V μ ∧
          Tendsto (fun k ↦ l1Dist (μ.restrict V) (φ (σ (τ k))) ψ) atTop (𝓝 0))) :
    ∃ (σ : ℕ → ℕ) (ψ : X → ℝ), StrictMono σ ∧ Integrable ψ μ ∧ AEMeasurable ψ μ ∧
      Tendsto (fun k ↦ l1Dist μ (φ (σ k)) ψ) atTop (𝓝 0) := by
  classical
  choose V hV_open hxV hV_dich using hdich
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover V hV_open
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxV x⟩
  have hcov_eq : (⋃ i ∈ F, V i) = Set.univ := Set.Subset.antisymm (Set.subset_univ _) hF_cov
  have hμ_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero μ Set.univ_nonempty) (measure_ne_top μ Set.univ)
  have hex_i₀ : ∃ i₀ ∈ F, ¬ (∀ A : ℝ, ∀ᶠ n in atTop, ∀ y ∈ V i₀, φ n y ≤ A) := by
    by_contra hall; push Not at hall
    obtain ⟨n₀, hn₀⟩ := ((eventually_all_finset F).mpr fun i hi ↦
      hall i hi ((C - 1) / μ.real Set.univ)).exists
    have hle := integral_mono (hφ n₀) (integrable_const _) fun y ↦
      let ⟨i, hi, hy⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ y)); hn₀ i hi y hy
    rw [integral_const, smul_eq_mul, mul_div_cancel₀ _ hμ_pos.ne'] at hle
    linarith [hC n₀]
  obtain ⟨i₀, hi₀F, hnot_unif₀⟩ := hex_i₀
  obtain ⟨σ₀, ψ₀, hσ₀, hψ₀_int, hψ₀_lim⟩ :=
    (hV_dich i₀ id strictMono_id).resolve_left hnot_unif₀
  have hprop : ∀ m : ℕ, ∀ S : Finset X, S ⊆ F → S.Nonempty → (F \ S).card = m →
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i ∈ S, ∃ ψ : X → ℝ, IntegrableOn ψ (V i) μ ∧
        Tendsto (fun k ↦ l1Dist (μ.restrict (V i)) (φ (σ k)) ψ) atTop (𝓝 0)) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i ∈ F, ∃ ψ : X → ℝ, IntegrableOn ψ (V i) μ ∧
        Tendsto (fun k ↦ l1Dist (μ.restrict (V i)) (φ (σ k)) ψ) atTop (𝓝 0) := by
    intro m; induction m with
    | zero =>
      intro S hSF _ hcard hS
      exact Finset.Subset.antisymm hSF
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)) ▸ hS
    | succ m ih =>
      intro S hSF hS_ne hcard ⟨σ, hσ, hS_conv⟩
      have hdiff_ne : (F \ S).Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos m)
      have hunion_univ : Set.univ ⊆ (⋃ i ∈ S, V i) ∪ (⋃ j ∈ F \ S, V j) := fun x _ ↦ by
        obtain ⟨i, hiF, hxi⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ x))
        exact if hiS : i ∈ S then Or.inl (Set.mem_biUnion hiS hxi)
          else Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hiF, hiS⟩) hxi)
      obtain ⟨z, -, hz₁, hz₂⟩ := isPreconnected_univ _ _
        (isOpen_biUnion fun i _ ↦ hV_open i) (isOpen_biUnion fun j _ ↦ hV_open j) hunion_univ
        (let ⟨i, hi⟩ := hS_ne; ⟨i, trivial, Set.mem_biUnion hi (hxV i)⟩)
        (let ⟨j, hj⟩ := hdiff_ne; ⟨j, trivial, Set.mem_biUnion hj (hxV j)⟩)
      obtain ⟨i₁, hi₁S, hzi₁⟩ := Set.mem_iUnion₂.mp hz₁
      obtain ⟨j₁, hj₁diff, hzj₁⟩ := Set.mem_iUnion₂.mp hz₂
      obtain ⟨ψ₁, hψ₁_int, hψ₁_lim⟩ := hS_conv i₁ hi₁S
      have hnot_unif_W := not_unif_neg_infty_of_l1_on_open_inter
        ((hV_open i₁).inter (hV_open j₁)) ⟨z, hzi₁, hzj₁⟩
        (fun k ↦ (hφ (σ k)).integrableOn) (hψ₁_int.mono_set Set.inter_subset_left)
        (tendsto_zero_of_le_ennreal
          (fun k ↦ l1Dist_restrict_le_of_subset μ Set.inter_subset_left (φ (σ k)) ψ₁) hψ₁_lim)
      obtain ⟨τ, ψ₂, hτ, hψ₂_int, hψ₂_lim⟩ := (hV_dich j₁ σ hσ).resolve_left fun h ↦
        hnot_unif_W fun A ↦ (h A).mono fun _ hk y hy ↦ hk y hy.2
      have hcard' : (F \ insert j₁ S).card = m := by
        have hsdiff : F \ insert j₁ S = (F \ S).erase j₁ := by ext x; simp [and_left_comm]
        rw [hsdiff, Finset.card_erase_of_mem hj₁diff, hcard]; rfl
      refine ih (insert j₁ S) (Finset.insert_subset (Finset.mem_sdiff.mp hj₁diff).1 hSF)
        (Finset.insert_nonempty j₁ S) hcard' ⟨σ ∘ τ, hσ.comp hτ, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact ⟨ψ₂, hψ₂_int, hψ₂_lim⟩
      · obtain ⟨ψi, hψi_int, hψi_lim⟩ := hS_conv i hiS
        exact ⟨ψi, hψi_int, hψi_lim.comp hτ.tendsto_atTop⟩
  obtain ⟨σ, hσ, hall_F⟩ := hprop (F \ {i₀}).card {i₀} (Finset.singleton_subset_iff.mpr hi₀F)
    (Finset.singleton_nonempty i₀) rfl ⟨σ₀, hσ₀, fun i hi ↦ by
      rw [Finset.mem_singleton.mp hi]; exact ⟨ψ₀, hψ₀_int, hψ₀_lim⟩⟩
  obtain ⟨ψ, hψ_intOn, hψ_limOn⟩ :=
    glue_finset_l1 F (fun i _ ↦ (hV_open i).measurableSet) hall_F
  rw [hcov_eq, integrableOn_univ] at hψ_intOn
  rw [hcov_eq, Measure.restrict_univ] at hψ_limOn
  exact ⟨σ, ψ, hσ, hψ_intOn, hψ_intOn.aemeasurable, hψ_limOn⟩

end LocalToGlobalCompactness

section VaryingDensityAndSemicontinuity

variable {T X : Type*} [TopologicalSpace T] [MeasurableSpace X]

private lemma integrable_of_l1Dist_lt_top {μ : Measure X} {u u₀ : X → ℝ}
    (hu : AEMeasurable u μ) (hu₀ : Integrable u₀ μ) (hfin : l1Dist μ u u₀ < ⊤) :
    Integrable u μ :=
  (((integrable_sub_iff_l1Dist_lt_top (hu.sub hu₀.aemeasurable)).mpr hfin).add hu₀).congr
    (Eventually.of_forall fun x ↦ sub_add_cancel (u x) (u₀ x))

private lemma integrable_mul_of_bdd {μ : Measure X} {u g : X → ℝ} (hu : Integrable u μ)
    (hg : AEMeasurable g μ) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    Integrable (fun x ↦ u x * g x) μ := by
  refine Integrable.mono' (hu.norm.const_mul (max B 0))
    (hu.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left B 0)) (abs_nonneg _)

/-- **Product integral convergence under `L¹` convergence and uniform bounded density
convergence**: if `φ k` and `g k` are `μ`-a.e. measurable, `Integrable ψ μ`, `|g₀ x| ≤ B`,
`l1Dist μ (φ k) ψ → 0`, and `TendstoUniformly g g₀ atTop`, then `Integrable (ψ * g₀) μ` and
`∫ x, φ k x * g k x ∂μ → ∫ x, ψ x * g₀ x ∂μ`. -/
theorem tendsto_integral_mul_of_tendsto_l1Dist {μ : Measure X} {φ g : ℕ → X → ℝ} {ψ g₀ : X → ℝ}
    (hφ : ∀ k, AEMeasurable (φ k) μ) (hg : ∀ k, AEMeasurable (g k) μ) (hψ : Integrable ψ μ)
    {B : ℝ} (hg₀_bdd : ∀ x, |g₀ x| ≤ B)
    (hl1 : Tendsto (fun k ↦ l1Dist μ (φ k) ψ) atTop (𝓝 0))
    (hunif : TendstoUniformly g g₀ atTop) :
    Integrable (fun x ↦ ψ x * g₀ x) μ ∧
      Tendsto (fun k ↦ ∫ x, φ k x * g k x ∂μ) atTop (𝓝 (∫ x, ψ x * g₀ x ∂μ)) := by
  have hg₀_meas : AEMeasurable g₀ μ :=
    aemeasurable_of_tendsto_metrizable_ae atTop hg (Eventually.of_forall hunif.tendsto_at)
  have hψg₀_int : Integrable (fun x ↦ ψ x * g₀ x) μ := integrable_mul_of_bdd hψ hg₀_meas hg₀_bdd
  refine ⟨hψg₀_int, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let M : ℝ := max B 0 + 1
  have hM_pos : 0 < M := by positivity
  let δg : ℝ := ε / (2 * (∫ x, |ψ x| ∂μ + 1))
  have hδg_pos : 0 < δg := div_pos hε (mul_pos zero_lt_two
    (add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ abs_nonneg _) zero_lt_one))
  have htoReal : Tendsto (fun k ↦ (l1Dist μ (φ k) ψ).toReal) atTop (𝓝 0) :=
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hl1).congr fun _ ↦ rfl
  have hev_l1 : ∀ᶠ k in atTop, (l1Dist μ (φ k) ψ).toReal < ε / (2 * M) := by
    simpa [Real.dist_eq] using Metric.tendsto_atTop.mp htoReal (ε / (2 * M))
      (div_pos hε (mul_pos zero_lt_two hM_pos))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hl1.eventually (Iio_mem_nhds ENNReal.zero_lt_top)).and (hev_l1.and
      ((Metric.tendstoUniformly_iff.mp hunif 1 zero_lt_one).and
        (Metric.tendstoUniformly_iff.mp hunif δg hδg_pos))))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hfin, hl1_lt, hg1, hgδ⟩ := hN k hk
  have hφk_int : Integrable (φ k) μ := integrable_of_l1Dist_lt_top (hφ k) hψ hfin
  have hsub_int : Integrable (fun x ↦ φ k x - ψ x) μ := hφk_int.sub hψ
  have hgk_bdd : ∀ x, |g k x| ≤ M := fun x ↦ by
    have hd := hg1 x; rw [Real.dist_eq, abs_sub_comm] at hd
    linarith [abs_sub_abs_le_abs_sub (g k x) (g₀ x), (hg₀_bdd x).trans (le_max_left B 0)]
  have hφkgk_int : Integrable (fun x ↦ φ k x * g k x) μ :=
    integrable_mul_of_bdd hφk_int (hg k) hgk_bdd
  rw [Real.dist_eq, ← integral_sub hφkgk_int hψg₀_int]
  have hbound : ∫ x, |φ k x * g k x - ψ x * g₀ x| ∂μ ≤
      M * ∫ x, |φ k x - ψ x| ∂μ + δg * ∫ x, |ψ x| ∂μ := by
    have hmono : ∫ x, |φ k x * g k x - ψ x * g₀ x| ∂μ ≤
        ∫ x, ((fun y ↦ M * |φ k y - ψ y|) x + (fun y ↦ δg * |ψ y|) x) ∂μ := by
      refine integral_mono (hφkgk_int.sub hψg₀_int).abs
        ((hsub_int.abs.const_mul M).add (hψ.abs.const_mul δg)) fun x ↦ ?_
      change |φ k x * g k x - ψ x * g₀ x| ≤ M * |φ k x - ψ x| + δg * |ψ x|
      rw [show φ k x * g k x - ψ x * g₀ x =
        (φ k x - ψ x) * g k x + ψ x * (g k x - g₀ x) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hgk_bdd x) (abs_nonneg _)
      · have hd := hgδ x; rw [Real.dist_eq, abs_sub_comm] at hd
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hd.le (abs_nonneg _)
    rwa [integral_add (hsub_int.abs.const_mul M) (hψ.abs.const_mul δg),
      integral_const_mul, integral_const_mul] at hmono
  have hterm1 : M * ∫ x, |φ k x - ψ x| ∂μ < ε / 2 := by
    rw [← toReal_l1Dist_of_integrable_sub hsub_int]
    exact (mul_lt_mul_of_pos_left hl1_lt hM_pos).trans_eq (by field_simp [hM_pos.ne'])
  have hden_pos : 0 < ∫ x, |ψ x| ∂μ + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ abs_nonneg _) zero_lt_one
  have hterm2 : δg * ∫ x, |ψ x| ∂μ < ε / 2 :=
    (mul_lt_mul_of_pos_left (lt_add_one _) hδg_pos).trans_eq
      (by simp only [δg]; field_simp [hden_pos.ne'])
  exact abs_integral_le_integral_abs.trans_lt
    (hbound.trans_lt ((add_lt_add hterm1 hterm2).trans_eq (add_halves ε)))

/-- **Persistence of zero-mean normalization under varying densities**: if `l1Dist μ (φ k) ψ → 0`,
`g k → g₀` uniformly with bounded `g₀`, and `∫ x, φ k x * g k x ∂μ = 0` for all `k`, then
`∫ x, ψ x * g₀ x ∂μ = 0`. -/
theorem integral_eq_zero_of_tendsto_l1_density {μ : Measure X} {φ g : ℕ → X → ℝ} {ψ g₀ : X → ℝ}
    (hφ : ∀ k, AEMeasurable (φ k) μ) (hg : ∀ k, AEMeasurable (g k) μ) (hψ : Integrable ψ μ)
    {B : ℝ} (hg₀_bdd : ∀ x, |g₀ x| ≤ B)
    (hl1 : Tendsto (fun k ↦ l1Dist μ (φ k) ψ) atTop (𝓝 0))
    (hunif : TendstoUniformly g g₀ atTop) (hzero : ∀ k, ∫ x, φ k x * g k x ∂μ = 0) :
    ∫ x, ψ x * g₀ x ∂μ = 0 :=
  tendsto_nhds_unique (tendsto_integral_mul_of_tendsto_l1Dist hφ hg hψ hg₀_bdd hl1 hunif).2
    (by simp only [hzero]; exact tendsto_const_nhds)

private lemma l1Dist_withDensity_eq_ofReal_integral {μ : Measure X} {g u v : X → ℝ}
    (hg : AEMeasurable g μ) {B : ℝ} (hg_bdd : ∀ x, max (g x) 0 ≤ B)
    (huv_int : Integrable (fun x ↦ u x - v x) μ) :
    l1Dist (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) u v =
      ENNReal.ofReal (∫ x, |u x - v x| * max (g x) 0 ∂μ) := by
  rw [l1Dist_def, lintegral_withDensity_eq_lintegral_mul₀ hg.ennreal_ofReal
    (aemeasurable_abs huv_int.aemeasurable).ennreal_ofReal]
  have hprod_int : Integrable (fun x ↦ |u x - v x| * max (g x) 0) μ :=
    integrable_mul_of_bdd huv_int.abs (hg.max aemeasurable_const) fun x ↦ by
      rw [abs_of_nonneg (le_max_right _ _)]; exact hg_bdd x
  rw [ofReal_integral_eq_lintegral_ofReal hprod_int
    (Eventually.of_forall fun x ↦ mul_nonneg (abs_nonneg _) (le_max_right _ _))]
  refine lintegral_congr fun x ↦ ?_
  simp only [Pi.mul_apply]
  rcases le_total 0 (g x) with hgx | hgx
  · rw [max_eq_left hgx, ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
  · rw [max_eq_right hgx, mul_zero, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hgx, zero_mul]

/-- **Sequential upper semicontinuity of `l1Diam` across varying densities**: over a
first-countable space `T`, let `ν t = μ.withDensity (fun x ↦ ENNReal.ofReal (g t x))` where each
`g t` is `μ`-a.e. measurable, bounded on `X`, and converges uniformly to `g t₀` as `t → t₀`. If `S`
consists of `μ`-a.e. measurable functions and is sequentially `L¹(μ)`-compact along convergent
sequences in `T`, then `t ↦ l1Diam (ν t) (S t)` is upper semicontinuous on `T`. -/
theorem upperSemicontinuous_l1Diam_of_sequential_compactness [FirstCountableTopology T]
    {μ : Measure X} {g : T → X → ℝ} (hg_meas : ∀ t, AEMeasurable (g t) μ)
    (hg_bdd : ∀ t₀, ∃ B : ℝ, ∀ x, |g t₀ x| ≤ B)
    (hg_unif : ∀ t₀, TendstoUniformly g (g t₀) (𝓝 t₀)) {S : T → Set (X → ℝ)}
    (hS_meas : ∀ t, ∀ u ∈ S t, AEMeasurable u μ)
    (hS_seq : ∀ (t : ℕ → T) (t₀ : T), Tendsto t atTop (𝓝 t₀) →
      ∀ u : ℕ → X → ℝ, (∀ k, u k ∈ S (t k)) →
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u₀ ∈ S t₀, Integrable u₀ μ ∧
          Tendsto (fun m ↦ l1Dist μ (u (σ m)) u₀) atTop (𝓝 0)) :
    UpperSemicontinuous
      (fun t ↦ l1Diam (μ.withDensity fun x ↦ ENNReal.ofReal (g t x)) (S t)) := by
  let ν : T → Measure X := fun t ↦ μ.withDensity fun x ↦ ENNReal.ofReal (g t x)
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro y
  refine IsSeqClosed.isClosed fun t t₀ hmem ht ↦ ?_
  change y ≤ l1Diam (ν t₀) (S t₀)
  by_contra hlt; push Not at hlt
  obtain ⟨r, hr_gt, hry⟩ := exists_between hlt
  have hex_pair : ∀ k, ∃ φ ∈ S (t k), ∃ ψ ∈ S (t k), r < l1Dist (ν (t k)) φ ψ := fun k ↦ by
    obtain ⟨φ, hφ_lt⟩ := lt_iSup_iff.mp (hry.trans_le (hmem k))
    obtain ⟨hφS, hψ_sup⟩ := lt_iSup_iff.mp hφ_lt
    obtain ⟨ψ, hψ_lt⟩ := lt_iSup_iff.mp hψ_sup
    obtain ⟨hψS, hr_dist⟩ := lt_iSup_iff.mp hψ_lt
    exact ⟨φ, hφS, ψ, hψS, hr_dist⟩
  choose φ hφS ψ hψS hr_dist using hex_pair
  obtain ⟨σ₁, hσ₁, φ₀, hφ₀S, hφ₀_int, hφ₀_lim⟩ := hS_seq t t₀ ht φ hφS
  obtain ⟨σ₂, hσ₂, ψ₀, hψ₀S, hψ₀_int, hψ₀_lim⟩ :=
    hS_seq (t ∘ σ₁) t₀ (ht.comp hσ₁.tendsto_atTop) (ψ ∘ σ₁) (fun m ↦ hψS (σ₁ m))
  let τ : ℕ → ℕ := σ₁ ∘ σ₂
  have hτ : StrictMono τ := hσ₁.comp hσ₂
  have hφ_τ : Tendsto (fun j ↦ l1Dist μ (φ (τ j)) φ₀) atTop (𝓝 0) :=
    hφ₀_lim.comp hσ₂.tendsto_atTop
  have hψ_τ : Tendsto (fun j ↦ l1Dist μ (ψ (τ j)) ψ₀) atTop (𝓝 0) := hψ₀_lim
  let d : ℕ → X → ℝ := fun j x ↦ |φ (τ j) x - ψ (τ j) x|
  let d₀ : X → ℝ := fun x ↦ |φ₀ x - ψ₀ x|
  have hd_meas : ∀ j, AEMeasurable (d j) μ := fun j ↦
    aemeasurable_abs ((hS_meas (t (τ j)) _ (hφS (τ j))).sub (hS_meas (t (τ j)) _ (hψS (τ j))))
  have hd_sum_lim :
      Tendsto (fun j ↦ l1Dist μ (φ (τ j)) φ₀ + l1Dist μ (ψ (τ j)) ψ₀) atTop (𝓝 0) := by
    simpa using hφ_τ.add hψ_τ
  have hd_l1 : Tendsto (fun j ↦ l1Dist μ (d j) d₀) atTop (𝓝 0) := by
    refine tendsto_zero_of_le_ennreal (fun j ↦ ?_) hd_sum_lim
    have hsub_meas : AEMeasurable (fun x ↦ φ (τ j) x - φ₀ x) μ :=
      (hS_meas (t (τ j)) _ (hφS (τ j))).sub hφ₀_int.aemeasurable
    rw [l1Dist_def, l1Dist_def, l1Dist_def,
      ← lintegral_add_left' (aemeasurable_abs hsub_meas).ennreal_ofReal]
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_)
    rw [show (φ (τ j) x - ψ (τ j) x) - (φ₀ x - ψ₀ x) =
      (φ (τ j) x - φ₀ x) - (ψ (τ j) x - ψ₀ x) by ring]
    exact abs_sub _ _
  let h : ℕ → X → ℝ := fun j x ↦ max (g (t (τ j)) x) 0
  let h₀ : X → ℝ := fun x ↦ max (g t₀ x) 0
  obtain ⟨B, hB⟩ := hg_bdd t₀
  have hh₀_bdd : ∀ x, |h₀ x| ≤ max B 0 := fun x ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans ((hB x).trans (le_max_left B 0))) (le_max_right B 0)
  have hh_unif : TendstoUniformly h h₀ atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    filter_upwards [(ht.comp hτ.tendsto_atTop).eventually
      (Metric.tendstoUniformly_iff.mp (hg_unif t₀) ε hε)] with j hj x
    have hjx : |g t₀ x - g (t (τ j)) x| < ε := by simpa [Real.dist_eq] using hj x
    rw [Real.dist_eq]
    refine (?_ : |h₀ x - h j x| ≤ |g t₀ x - g (t (τ j)) x|).trans_lt hjx
    dsimp only [h₀, h]
    rcases le_total (g t₀ x) 0 with ha | ha <;> rcases le_total (g (t (τ j)) x) 0 with hb | hb <;>
      simp only [max_eq_left, max_eq_right, ha, hb]
    · simp
    · rw [zero_sub, abs_neg, abs_of_nonneg hb, abs_of_nonpos (by linarith)]; linarith
    · rw [sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]; linarith
    · exact le_rfl
  have hint_lim := (tendsto_integral_mul_of_tendsto_l1Dist hd_meas
    (fun j ↦ (hg_meas (t (τ j))).max aemeasurable_const) (hφ₀_int.sub hψ₀_int).abs hh₀_bdd hd_l1
    hh_unif).2
  have hofReal_lim : Tendsto (fun j ↦ ENNReal.ofReal (∫ x, d j x * h j x ∂μ)) atTop
      (𝓝 (l1Dist (ν t₀) φ₀ ψ₀)) := by
    rw [l1Dist_withDensity_eq_ofReal_integral (hg_meas t₀)
      (fun x ↦ (le_abs_self _).trans (hh₀_bdd x)) (hφ₀_int.sub hψ₀_int)]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hint_lim).congr fun _ ↦ rfl
  have hev_eq : ∀ᶠ j in atTop,
      ENNReal.ofReal (∫ x, d j x * h j x ∂μ) = l1Dist (ν (t (τ j))) (φ (τ j)) (ψ (τ j)) := by
    filter_upwards [hφ_τ.eventually (Iio_mem_nhds ENNReal.zero_lt_top),
      hψ_τ.eventually (Iio_mem_nhds ENNReal.zero_lt_top),
      (ht.comp hτ.tendsto_atTop).eventually
        (Metric.tendstoUniformly_iff.mp (hg_unif t₀) 1 zero_lt_one)] with j hjφ hjψ hjg
    have hφj_int := integrable_of_l1Dist_lt_top (hS_meas (t (τ j)) _ (hφS (τ j))) hφ₀_int hjφ
    have hψj_int := integrable_of_l1Dist_lt_top (hS_meas (t (τ j)) _ (hψS (τ j))) hψ₀_int hjψ
    have hhj_bdd : ∀ x, max (g (t (τ j)) x) 0 ≤ max B 0 + 1 := fun x ↦ by
      have hd : |g (t (τ j)) x - g t₀ x| < 1 := by simpa [Real.dist_eq, abs_sub_comm] using hjg x
      have hb : g t₀ x ≤ max B 0 := (le_abs_self _).trans ((hB x).trans (le_max_left B 0))
      exact max_le (by linarith [le_abs_self (g (t (τ j)) x - g t₀ x)]) (by positivity)
    exact (l1Dist_withDensity_eq_ofReal_integral (hg_meas (t (τ j))) hhj_bdd
      (hφj_int.sub hψj_int)).symm
  exact hr_gt.not_ge
    ((ge_of_tendsto (hofReal_lim.congr' hev_eq) (Eventually.of_forall fun j ↦ (hr_dist (τ j)).le))
      |>.trans (l1Dist_le_l1Diam hφ₀S hψ₀S))

/-- **Continuous-density specialization on a compact space `X`**: when `X` is compact with
`[OpensMeasurableSpace X]` and each `g t` is continuous with `g s → g t₀` uniformly as `s → t₀`,
`t ↦ l1Diam (μ.withDensity (fun x ↦ ENNReal.ofReal (g t x))) (S t)` is upper semicontinuous. -/
theorem upperSemicontinuous_l1Diam_withDensity_continuous [FirstCountableTopology T]
    [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {g : T → X → ℝ} (hg_cont : ∀ t, Continuous (g t))
    (hg_unif : ∀ t₀, TendstoUniformly g (g t₀) (𝓝 t₀)) {S : T → Set (X → ℝ)}
    (hS_meas : ∀ t, ∀ u ∈ S t, AEMeasurable u μ)
    (hS_seq : ∀ (t : ℕ → T) (t₀ : T), Tendsto t atTop (𝓝 t₀) →
      ∀ u : ℕ → X → ℝ, (∀ k, u k ∈ S (t k)) →
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u₀ ∈ S t₀, Integrable u₀ μ ∧
          Tendsto (fun m ↦ l1Dist μ (u (σ m)) u₀) atTop (𝓝 0)) :
    UpperSemicontinuous
      (fun t ↦ l1Diam (μ.withDensity fun x ↦ ENNReal.ofReal (g t x)) (S t)) := by
  refine upperSemicontinuous_l1Diam_of_sequential_compactness
    (fun t ↦ (hg_cont t).measurable.aemeasurable) (fun t₀ ↦ ?_) hg_unif hS_meas hS_seq
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hg_cont t₀).continuousOn
  exact ⟨B, fun x ↦ by simpa [Real.norm_eq_abs] using hB x (Set.mem_univ x)⟩

/-- **Constant-measure sequential upper semicontinuity of `l1Diam`**. -/
theorem upperSemicontinuous_l1Diam_const_measure [FirstCountableTopology T] {μ : Measure X}
    {S : T → Set (X → ℝ)} (hS_meas : ∀ t, ∀ u ∈ S t, AEMeasurable u μ)
    (hS_seq : ∀ (t : ℕ → T) (t₀ : T), Tendsto t atTop (𝓝 t₀) →
      ∀ u : ℕ → X → ℝ, (∀ k, u k ∈ S (t k)) →
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u₀ ∈ S t₀, Integrable u₀ μ ∧
          Tendsto (fun m ↦ l1Dist μ (u (σ m)) u₀) atTop (𝓝 0)) :
    UpperSemicontinuous (fun t ↦ l1Diam μ (S t)) := by
  have husc := upperSemicontinuous_l1Diam_of_sequential_compactness (g := fun _ _ ↦ 1)
    (fun _ ↦ aemeasurable_const) (fun _ ↦ ⟨1, fun _ ↦ by norm_num⟩)
    (fun _ ↦ Metric.tendstoUniformly_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ ↦ by simpa)
    hS_meas hS_seq
  have hd : (μ.withDensity fun _ : X ↦ ENNReal.ofReal (1 : ℝ)) = μ := by simp
  simpa [hd] using husc

/-- **Real-valued sequential upper semicontinuity of `(l1Diam (ν t) (S t)).toReal`** when every
fiber diameter is finite (`< ⊤`). -/
theorem upperSemicontinuous_toReal_l1Diam_of_sequential_compactness [FirstCountableTopology T]
    {μ : Measure X} {g : T → X → ℝ} (hg_meas : ∀ t, AEMeasurable (g t) μ)
    (hg_bdd : ∀ t₀, ∃ B : ℝ, ∀ x, |g t₀ x| ≤ B)
    (hg_unif : ∀ t₀, TendstoUniformly g (g t₀) (𝓝 t₀)) {S : T → Set (X → ℝ)}
    (hS_meas : ∀ t, ∀ u ∈ S t, AEMeasurable u μ)
    (hS_seq : ∀ (t : ℕ → T) (t₀ : T), Tendsto t atTop (𝓝 t₀) →
      ∀ u : ℕ → X → ℝ, (∀ k, u k ∈ S (t k)) →
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u₀ ∈ S t₀, Integrable u₀ μ ∧
          Tendsto (fun m ↦ l1Dist μ (u (σ m)) u₀) atTop (𝓝 0))
    (hfin : ∀ t, l1Diam (μ.withDensity fun x ↦ ENNReal.ofReal (g t x)) (S t) < ⊤) :
    UpperSemicontinuous
      (fun t ↦ (l1Diam (μ.withDensity fun x ↦ ENNReal.ofReal (g t x)) (S t)).toReal) := by
  have husc := upperSemicontinuous_l1Diam_of_sequential_compactness
    hg_meas hg_bdd hg_unif hS_meas hS_seq
  rw [upperSemicontinuous_iff_isClosed_preimage] at husc ⊢
  intro c; convert husc (ENNReal.ofReal c) using 1; ext t
  exact (ENNReal.ofReal_le_iff_le_toReal (hfin t).ne).symm

end VaryingDensityAndSemicontinuity
end MeasureTheory

/-! ### Part 4: `[Nontrivial]` Witnesses on `Fin 2 → ℝ`, `Fin 3 → ℝ`, and `Set.Icc (0 : ℝ) 1` -/

namespace PointedCone

/-- Positive witness: `(1, 0)` is extremal in `PointedCone.positive ℝ (Fin 2 → ℝ)`. -/
theorem isExtremalElem_positive_fin_two_fst :
    (PointedCone.positive ℝ (Fin 2 → ℝ)).IsExtremalElem (![1, 0] : Fin 2 → ℝ) := by
  rw [isExtremalElem_iff_left]
  refine ⟨by intro i; fin_cases i <;> norm_num,
    fun h ↦ by have h0 := congrFun h 0; norm_num at h0, fun a ha b hb hab ↦ ?_⟩
  have ha1_nn : 0 ≤ a 1 := ha 1
  have hb1_nn : 0 ≤ b 1 := hb 1
  have hsum1 : a 1 + b 1 = 0 := by simpa using congrFun hab 1
  have ha1 : a 1 = 0 := by linarith
  exact ⟨a 0, ha 0, by ext i; fin_cases i <;> simp [ha1]⟩

/-- Negative witness: `(1, 1)` is a nonzero non-extremal element of the positive quadrant. -/
theorem not_isExtremalElem_positive_fin_two_one_one :
    (![1, 1] : Fin 2 → ℝ) ∈ PointedCone.positive ℝ (Fin 2 → ℝ) ∧
      (![1, 1] : Fin 2 → ℝ) ≠ 0 ∧
      ¬ (PointedCone.positive ℝ (Fin 2 → ℝ)).IsExtremalElem (![1, 1] : Fin 2 → ℝ) := by
  refine ⟨by intro i; fin_cases i <;> norm_num,
    fun h ↦ by have h0 := congrFun h 0; norm_num at h0, fun hex ↦ ?_⟩
  obtain ⟨c, _, hc⟩ := hex.exists_smul_left
    (a := ![1, 0]) (b := ![0, 1]) (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) (by ext i; fin_cases i <;> norm_num)
  have hc0 : 1 = c := by simpa using congrFun hc 0
  have hc1 : 0 = c := by simpa using congrFun hc 1
  linarith

/-- Planar subcone `{(y₀, y₁, 0) | y₀ ≥ 0, y₁ ≥ 0}` in `Fin 3 → ℝ`. -/
def finThreePlanarSubcone : PointedCone ℝ (Fin 3 → ℝ) where
  carrier := {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 = 0}
  add_mem' {a b} ha hb :=
    ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2.1 hb.2.1, by simp [ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨le_rfl, le_rfl, rfl⟩
  smul_mem' c {y} hy := ⟨mul_nonneg c.2 hy.1, mul_nonneg c.2 hy.2.1, by simp [hy.2.2]⟩

theorem finThreePlanarSubcone_def :
    (finThreePlanarSubcone : Set (Fin 3 → ℝ)) = {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 = 0} := rfl

@[simp, grind =] theorem mem_finThreePlanarSubcone_iff {y : Fin 3 → ℝ} :
    y ∈ finThreePlanarSubcone ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 = 0 := Iff.rfl

/-- Active witness for `PointedCone.isExtremalElem_of_rigid_map` on `Fin 3 → ℝ`. -/
theorem isExtremalElem_planarSubcone_fin_three :
    finThreePlanarSubcone.IsExtremalElem (![1, 0, 0] : Fin 3 → ℝ) := by
  let proj : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun y ↦ ![y 0, y 1]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  refine isExtremalElem_of_rigid_map (L := PointedCone.positive ℝ (Fin 2 → ℝ)) (f := proj)
    (fun y hy i ↦ by fin_cases i; exacts [hy.1, hy.2.1])
    (by simp) (by simpa [proj] using isExtremalElem_positive_fin_two_fst) (fun y hy hfy ↦ ?_)
  have hy0 : y 0 = 1 := by simpa [proj] using congrFun hfy 0
  have hy1 : y 1 = 0 := by simpa [proj] using congrFun hfy 1
  ext i; fin_cases i <;> simp [hy0, hy1, hy.2.2]

end PointedCone

namespace MeasureTheory
section UnitIntervalWitnesses

/-- The `[Nontrivial]` two-function family `{0, 1}` on `Set.Icc (0 : ℝ) 1`. -/
def unitIntervalZeroOneSet : Set (Set.Icc (0 : ℝ) 1 → ℝ) := {0, 1}

theorem unitIntervalZeroOneSet_def :
    unitIntervalZeroOneSet = ({0, 1} : Set (Set.Icc (0 : ℝ) 1 → ℝ)) := rfl

@[simp, grind =] theorem mem_unitIntervalZeroOneSet_iff {φ : Set.Icc (0 : ℝ) 1 → ℝ} :
    φ ∈ unitIntervalZeroOneSet ↔ φ = 0 ∨ φ = 1 := Iff.rfl

private lemma l1Dist_unitInterval_zero_one :
    l1Dist (volume : Measure (Set.Icc (0 : ℝ) 1)) 0 1 = 1 := by simp [l1Dist]

/-- Explicit `l1Diam` evaluation `l1Diam volume {0, 1} = 1` on `Set.Icc (0 : ℝ) 1`. -/
theorem l1Diam_unitInterval_zero_one :
    l1Diam (volume : Measure (Set.Icc (0 : ℝ) 1)) unitIntervalZeroOneSet = 1 := by
  refine le_antisymm (l1Diam_le_iff.mpr ?_)
    (l1Dist_unitInterval_zero_one ▸ l1Dist_le_l1Diam (Or.inl rfl) (Or.inr rfl))
  rintro φ (rfl | rfl) ψ (rfl | rfl) <;>
    simp [l1Dist_unitInterval_zero_one, l1Dist_comm _ (1 : Set.Icc (0 : ℝ) 1 → ℝ) 0]

/-- Upper-jumping family on `Set.Icc (0 : ℝ) 1` (`{0, 1}` at `t = 0`, `{0}` for `t ≠ 0`). -/
def unitIntervalJumpFamily (t : ℝ) : Set (Set.Icc (0 : ℝ) 1 → ℝ) := {φ | φ = 0 ∨ (t = 0 ∧ φ = 1)}

theorem unitIntervalJumpFamily_def (t : ℝ) :
    unitIntervalJumpFamily t = {φ | φ = 0 ∨ (t = 0 ∧ φ = 1)} := rfl

@[simp, grind =] theorem mem_unitIntervalJumpFamily_iff {t : ℝ} {φ : Set.Icc (0 : ℝ) 1 → ℝ} :
    φ ∈ unitIntervalJumpFamily t ↔ φ = 0 ∨ (t = 0 ∧ φ = 1) := Iff.rfl

@[simp] theorem l1Diam_unitIntervalJumpFamily_zero :
    l1Diam (volume : Measure (Set.Icc (0 : ℝ) 1)) (unitIntervalJumpFamily 0) = 1 := by
  rw [show unitIntervalJumpFamily 0 = unitIntervalZeroOneSet by ext φ; simp,
    l1Diam_unitInterval_zero_one]

theorem l1Diam_unitIntervalJumpFamily_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    l1Diam (volume : Measure (Set.Icc (0 : ℝ) 1)) (unitIntervalJumpFamily t) = 0 := by
  rw [show unitIntervalJumpFamily t = {0} by ext φ; simp [ht], l1Diam_singleton]

/-- Active upper semicontinuity witness on `Set.Icc (0 : ℝ) 1`. -/
theorem upperSemicontinuous_l1Diam_unitInterval_jump :
    UpperSemicontinuous
      (fun t : ℝ ↦ l1Diam (volume : Measure (Set.Icc (0 : ℝ) 1)) (unitIntervalJumpFamily t)) := by
  refine upperSemicontinuous_l1Diam_const_measure
    (fun t u hu ↦ by rcases hu with rfl | ⟨_, rfl⟩ <;> exact aemeasurable_const)
    fun t t₀ ht u hu ↦ ?_
  by_cases ht₀ : t₀ = 0
  · subst ht₀
    by_cases hfreq : ∃ᶠ k in atTop, u k = 0
    · obtain ⟨σ, hσ, h0⟩ := extraction_of_frequently_atTop hfreq
      exact ⟨σ, hσ, 0, Or.inl rfl, integrable_zero _ _ _, by simp [h0]⟩
    · obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.not_frequently.mp hfreq)
      have h1 : ∀ k, u (k + N) = 1 := fun k ↦
        (hu (k + N)).elim (fun h0 ↦ absurd h0 (hN (k + N) (Nat.le_add_left N k))) And.right
      exact ⟨fun k ↦ k + N, fun a b hab ↦ Nat.add_lt_add_right hab N, 1, Or.inr ⟨rfl, rfl⟩,
        integrable_const 1, by simp [h1]⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (isOpen_compl_singleton.mem_nhds ht₀))
    have h0 : ∀ k, u (k + N) = 0 := fun k ↦
      (hu (k + N)).elim id fun h ↦ absurd h.1 (hN (k + N) (Nat.le_add_left N k))
    exact ⟨fun k ↦ k + N, fun a b hab ↦ Nat.add_lt_add_right hab N, 0, Or.inl rfl,
      integrable_zero _ _ _, by simp [h0]⟩

/-- Strictness witness: the upper semicontinuous diameter of `unitIntervalJumpFamily` is NOT
continuous on `ℝ`. -/
theorem not_continuous_l1Diam_unitInterval_jump :
    ¬ Continuous
      (fun t : ℝ ↦ l1Diam (volume : Measure (Set.Icc (0 : ℝ) 1)) (unitIntervalJumpFamily t)) := by
  intro hcont
  have hcomp := (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  rw [l1Diam_unitIntervalJumpFamily_zero] at hcomp
  have hlim : Tendsto (fun k : ℕ ↦ l1Diam (volume : Measure (Set.Icc (0 : ℝ) 1))
      (unitIntervalJumpFamily ((1 : ℝ) / ((k : ℝ) + 1)))) atTop (𝓝 1) := hcomp.congr fun _ ↦ rfl
  have hzero : (fun k : ℕ ↦ l1Diam (volume : Measure (Set.Icc (0 : ℝ) 1))
      (unitIntervalJumpFamily ((1 : ℝ) / ((k : ℝ) + 1)))) = fun _ ↦ 0 :=
    funext fun _ ↦ l1Diam_unitIntervalJumpFamily_of_ne_zero (by positivity)
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds (hzero ▸ hlim))

/-- Non-closed sharpness witness family (`{0}` at `t = 0`, `{0, 1}` for `t ≠ 0`). -/
def unitIntervalNonclosedFamily (t : ℝ) : Set (Set.Icc (0 : ℝ) 1 → ℝ) :=
  {φ | φ = 0 ∨ (t ≠ 0 ∧ φ = 1)}

theorem unitIntervalNonclosedFamily_def (t : ℝ) :
    unitIntervalNonclosedFamily t = {φ | φ = 0 ∨ (t ≠ 0 ∧ φ = 1)} := rfl

@[simp, grind =] theorem mem_unitIntervalNonclosedFamily_iff {t : ℝ} {φ : Set.Icc (0 : ℝ) 1 → ℝ} :
    φ ∈ unitIntervalNonclosedFamily t ↔ φ = 0 ∨ (t ≠ 0 ∧ φ = 1) := Iff.rfl

/-- **Sharpness witness**: dropping sequential `L¹`-closedness destroys upper semicontinuity. -/
theorem not_upperSemicontinuous_l1Diam_unitInterval_nonclosed :
    ¬ UpperSemicontinuous (fun t : ℝ ↦
      l1Diam (volume : Measure (Set.Icc (0 : ℝ) 1)) (unitIntervalNonclosedFamily t)) := by
  intro husc
  have hmem0 : (0 : ℝ) ∈ (fun t : ℝ ↦
      l1Diam (volume : Measure (Set.Icc (0 : ℝ) 1)) (unitIntervalNonclosedFamily t)) ⁻¹'
        Set.Ici 1 := by
    refine ((upperSemicontinuous_iff_isClosed_preimage.mp husc) 1).mem_of_tendsto
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun k ↦ ?_)
    change 1 ≤ l1Diam (volume : Measure (Set.Icc (0 : ℝ) 1))
      (unitIntervalNonclosedFamily ((1 : ℝ) / ((k : ℝ) + 1)))
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [show unitIntervalNonclosedFamily ((1 : ℝ) / ((k : ℝ) + 1)) = unitIntervalZeroOneSet by
      ext φ; simp [hne], l1Diam_unitInterval_zero_one]
  change 1 ≤ l1Diam (volume : Measure (Set.Icc (0 : ℝ) 1)) (unitIntervalNonclosedFamily 0) at hmem0
  rw [show unitIntervalNonclosedFamily 0 = {0} by ext φ; simp, l1Diam_singleton] at hmem0
  exact not_le_of_gt zero_lt_one hmem0

end UnitIntervalWitnesses
end MeasureTheory
