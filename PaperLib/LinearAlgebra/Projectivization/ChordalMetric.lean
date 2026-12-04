module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.LinearAlgebra.Projectivization.Subspace

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Projective Chordal Metric, Hyperplane Distance Bounds, and Linear Lipschitz Estimates

This module develops the chordal metric `Projectivization.chordalDist` on `ℙ K V` over a normed
field `K`, unit-norm scalar rescaling (`HasUnitNormScalar`, `Projectivization.unitRep`), the scoped
`MetricSpace (ℙ K V)` over proper normed fields (`Projectivization.Chordal.instMetricSpace`),
hyperplane distance lower bounds, displacement and Lipschitz bounds for continuous linear
automorphisms, and ball / thickening / biproximal-domain transport.

## Main declarations

- `HasUnitNormScalar`, `hasUnitNormScalar_iff`, `instHasUnitNormScalarOfRCLike`,
  `instHasUnitNormScalarPi`, `instHasUnitNormScalarEuclideanSpace`,
  `not_hasUnitNormScalar_piLp_two_rat`.
- `Projectivization.unitRep`, `Projectivization.norm_unitRep`, `Projectivization.unitRep_ne_zero`,
  `Projectivization.mk_unitRep`, `Projectivization.exists_unit_norm_smul_eq`,
  `Projectivization.exists_unit_norm_smul_eq_unitRep`.
- `Projectivization.chordalDist`, `Projectivization.chordalDist_def`,
  `Projectivization.chordalDist_eq_sInf_unitScalar`, `Projectivization.chordalDist_nonneg`,
  `Projectivization.chordalDist_self`, `Projectivization.chordalDist_comm`,
  `Projectivization.chordalDist_le_two`, `Projectivization.chordalDist_le_one`,
  `Projectivization.chordalDist_mk_le_of_norm_eq_one`, `Projectivization.chordalDist_triangle`,
  `Projectivization.exists_unit_scalar_chordalDist_eq`,
  `Projectivization.chordalDist_eq_zero_iff`, `Projectivization.Chordal.instMetricSpace`,
  `Projectivization.Chordal.dist_eq_chordalDist`.
- `Projectivization.chordalDist_mk_le_norm_sub_of_norm_eq_one`,
  `Projectivization.chordalDist_mk_le_norm_sub_of_norm_eq_one_of_isUltrametricDist`,
  `Projectivization.chordalDist_mk_le_norm_sub_of_one_le_norm`,
  `Projectivization.chordalDist_linearIsometryEquiv`.
- `Submodule.projectivization_nonempty_iff`, `Submodule.image_map_projectivization`,
  `Projectivization.div_mul_norm_le_chordalDist_of_mem_ker`,
  `Projectivization.div_mul_norm_le_infDist_ker_projectivization`,
  `Projectivization.norm_inner_div_le_infDist_orthogonal_projectivization`,
  `Projectivization.dotProductCLM`, `Projectivization.dotProductOrthogonal`,
  `Projectivization.norm_dotProduct_div_le_infDist_dotProductOrthogonal`.
- `Projectivization.lipschitzConst`, `Projectivization.biproximalDomainSubspace`,
  `Projectivization.biproximalDomain`, `Projectivization.chordalDist_map_self_le`,
  `Projectivization.chordalDist_map_le`, `Projectivization.image_map_closedBall_subset`,
  `Projectivization.image_map_thickening_subset`,
  `Projectivization.image_map_biproximalDomainSubspace_subset`, and ultrametric counterparts.
- `Projectivization.chordalDist_euclidean_basis_zero_one`,
  `Projectivization.chordalDist_euclidean_basis_zero_zero`,
  `Projectivization.exists_mem_and_notMem_biproximalDomainSubspace_real`.
-/

public section

open scoped LinearAlgebra.Projectivization InnerProductSpace Matrix

/-! ### Unit-norm scalar rescaling -/

/-- A normed `K`-vector space `V` satisfies `HasUnitNormScalar K V` if every nonzero vector can be
scaled by an element of `K` to have norm `1`. -/
class HasUnitNormScalar (K V : Type*) [NormedField K] [NormedAddCommGroup V]
    [NormedSpace K V] : Prop where
  /-- Every nonzero vector admits a scalar multiple of norm `1`. -/
  exists_norm_smul_eq_one : ∀ {v : V}, v ≠ 0 → ∃ c : K, ‖c • v‖ = 1

/-- Characterization of `HasUnitNormScalar K V` by existence of unit-norm scalar multiples. -/
@[simp, grind =]
theorem hasUnitNormScalar_iff (K V : Type*) [NormedField K] [NormedAddCommGroup V]
    [NormedSpace K V] : HasUnitNormScalar K V ↔ ∀ v : V, v ≠ 0 → ∃ c : K, ‖c • v‖ = 1 :=
  ⟨fun h _ hv ↦ h.exists_norm_smul_eq_one hv, fun h ↦ ⟨fun hv ↦ h _ hv⟩⟩

/-- Every normed space over `ℝ` or `ℂ` (`RCLike K`) admits unit-norm scalar rescalings. -/
instance instHasUnitNormScalarOfRCLike (K V : Type*) [RCLike K] [NormedAddCommGroup V]
    [NormedSpace K V] : HasUnitNormScalar K V where
  exists_norm_smul_eq_one {v} hv := ⟨((‖v‖ : ℝ) : K)⁻¹, by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg v)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)⟩

private lemma exists_pi_norm_eq {ι K : Type*} [Fintype ι] [NormedField K]
    {v : ι → K} (hv : v ≠ 0) : ∃ i₀ : ι, ‖v‖ = ‖v i₀‖ := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : IsEmpty ι := ⟨fun i ↦ by have := Finset.mem_univ i; simp [h] at this⟩
    exact hv (Subsingleton.elim v 0)
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i ↦ ‖v i‖₊)
  exact ⟨i₀, by rw [Pi.norm_def, hi₀]; rfl⟩

/-- Every finite coordinate space `ι → K` admits unit-norm scalar rescalings over any normed field
`K`. -/
instance instHasUnitNormScalarPi (ι K : Type*) [Fintype ι] [NormedField K] :
    HasUnitNormScalar K (ι → K) where
  exists_norm_smul_eq_one {v} hv := by
    obtain ⟨i₀, hnorm⟩ := exists_pi_norm_eq hv
    refine ⟨(v i₀)⁻¹, ?_⟩
    rw [norm_smul, norm_inv, hnorm, inv_mul_cancel₀ (hnorm ▸ norm_ne_zero_iff.mpr hv)]

/-- Every finite-dimensional Euclidean space `EuclideanSpace K ι` admits unit-norm rescalings. -/
instance instHasUnitNormScalarEuclideanSpace (ι K : Type*) [RCLike K] [Fintype ι] :
    HasUnitNormScalar K (EuclideanSpace K ι) :=
  instHasUnitNormScalarOfRCLike K (EuclideanSpace K ι)

/-- Non-tautology witness: `WithLp 2 (Fin 2 → ℚ)` fails `HasUnitNormScalar` since
`‖(1, 1)‖ = √2 ∉ ℚ`. -/
theorem not_hasUnitNormScalar_piLp_two_rat : ¬ HasUnitNormScalar ℚ (WithLp 2 (Fin 2 → ℚ)) := by
  intro h
  let v : WithLp 2 (Fin 2 → ℚ) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℚ))
  have hv : v ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : WithLp 2 (Fin 2 → ℚ) ↦ x 0) h0; simp [v] at this
  obtain ⟨c, hc⟩ := h.exists_norm_smul_eq_one hv
  have hvnorm : ‖v‖ = Real.sqrt 2 := by rw [PiLp.norm_eq_of_L2]; simp [v]
  have hnormc : ‖c‖ = ((|c| : ℚ) : ℝ) := by
    rw [← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_abs]
  rw [norm_smul, hvnorm, hnormc] at hc
  refine irrational_sqrt_two ⟨|c|⁻¹, ?_⟩
  rw [Rat.cast_inv]
  exact (eq_inv_of_mul_eq_one_right hc).symm

namespace Projectivization

/-! ### Unit-norm representatives and chordal distance -/

section ChordalBasic

variable {K V : Type*} [NormedField K] [NormedAddCommGroup V] [NormedSpace K V]

/-- Two unit-norm vectors representing the same projective point differ by a unit-norm scalar. -/
theorem exists_unit_norm_smul_eq {u v : V} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : mk K u hu0 = mk K v hv0) :
    ∃ ζ : K, ‖ζ‖ = 1 ∧ ζ • u = v := by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K v u hv0 hu0).mp huv.symm
  refine ⟨c, ?_, hc⟩
  have hnorm : ‖c‖ * ‖u‖ = ‖v‖ := by rw [← norm_smul, hc]
  rwa [hu, hv, mul_one] at hnorm

/-- Choose a unit-norm representative of `x : ℙ K V` in `V`. -/
noncomputable def unitRep [HasUnitNormScalar K V] (x : ℙ K V) : V :=
  (HasUnitNormScalar.exists_norm_smul_eq_one (K := K) x.rep_ne_zero).choose • x.rep

/-- The chosen unit representative `x.unitRep` has norm `1`. -/
@[simp]
theorem norm_unitRep [HasUnitNormScalar K V] (x : ℙ K V) : ‖x.unitRep‖ = 1 := by
  simpa [unitRep] using
    (HasUnitNormScalar.exists_norm_smul_eq_one (K := K) x.rep_ne_zero).choose_spec

/-- The chosen unit representative `x.unitRep` is nonzero. -/
theorem unitRep_ne_zero [HasUnitNormScalar K V] (x : ℙ K V) : x.unitRep ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_unitRep]; exact one_ne_zero)

/-- The projective class of `x.unitRep` equals `x`. -/
@[simp]
theorem mk_unitRep [HasUnitNormScalar K V] (x : ℙ K V) : mk K x.unitRep x.unitRep_ne_zero = x :=
  ((mk_eq_mk_iff' K _ _ _ _).mpr ⟨_, rfl⟩).trans x.mk_rep

/-- Every unit-norm representative `u` of `x : ℙ K V` differs from `x.unitRep` by a unit scalar. -/
theorem exists_unit_norm_smul_eq_unitRep [HasUnitNormScalar K V] {u : V} (hu0 : u ≠ 0)
    (hu : ‖u‖ = 1) {x : ℙ K V} (hx : mk K u hu0 = x) :
    ∃ ζ : K, ‖ζ‖ = 1 ∧ ζ • u = x.unitRep :=
  exists_unit_norm_smul_eq hu0 x.unitRep_ne_zero hu x.norm_unitRep (hx.trans x.mk_unitRep.symm)

/-- The projective chordal distance between `x, y : ℙ K V`, defined as the infimum of `‖u - v‖`
over all pairs of unit-norm representatives `u` of `x` and `v` of `y`. -/
noncomputable def chordalDist (x y : ℙ K V) : ℝ :=
  sInf {r : ℝ | ∃ (u v : V) (hu : u ≠ 0) (hv : v ≠ 0),
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ mk K u hu = x ∧ mk K v hv = y ∧ r = ‖u - v‖}

/-- Unfolding equation for `Projectivization.chordalDist`. -/
theorem chordalDist_def (x y : ℙ K V) :
    x.chordalDist y = sInf {r : ℝ | ∃ (u v : V) (hu : u ≠ 0) (hv : v ≠ 0),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ mk K u hu = x ∧ mk K v hv = y ∧ r = ‖u - v‖} := by rfl

private lemma chordalDist_bddBelow (x y : ℙ K V) :
    BddBelow {r : ℝ | ∃ (u v : V) (hu : u ≠ 0) (hv : v ≠ 0),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ mk K u hu = x ∧ mk K v hv = y ∧ r = ‖u - v‖} :=
  ⟨0, by rintro r ⟨_, _, -, -, -, -, -, -, rfl⟩; exact norm_nonneg _⟩

private lemma unitScalarSet_nonempty (u₀ v₀ : V) :
    {r : ℝ | ∃ ζ : K, ‖ζ‖ = 1 ∧ r = ‖ζ • u₀ - v₀‖}.Nonempty :=
  ⟨‖(1 : K) • u₀ - v₀‖, 1, norm_one, rfl⟩

private lemma unitScalarSet_bddBelow (u₀ v₀ : V) :
    BddBelow {r : ℝ | ∃ ζ : K, ‖ζ‖ = 1 ∧ r = ‖ζ • u₀ - v₀‖} :=
  ⟨0, by rintro r ⟨_, -, rfl⟩; exact norm_nonneg _⟩

/-- The chordal distance is always nonnegative. -/
theorem chordalDist_nonneg (x y : ℙ K V) : 0 ≤ x.chordalDist y := by
  rw [chordalDist_def]; refine Real.sInf_nonneg ?_
  rintro r ⟨_, _, -, -, -, -, -, -, rfl⟩; exact norm_nonneg _

/-- The chordal distance is symmetric. -/
theorem chordalDist_comm (x y : ℙ K V) : x.chordalDist y = y.chordalDist x := by
  simp only [chordalDist_def]; congr 1; ext r
  constructor <;>
  · rintro ⟨u, v, hu, hv, hu1, hv1, hx, hy, rfl⟩
    exact ⟨v, u, hv, hu, hv1, hu1, hy, hx, norm_sub_rev u v⟩

/-- For any two unit-norm vectors `u, v : V`, `d_P([u], [v]) ≤ ‖u - v‖`. -/
theorem chordalDist_mk_le_of_norm_eq_one {u v : V} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : (mk K u hu0).chordalDist (mk K v hv0) ≤ ‖u - v‖ :=
  csInf_le (chordalDist_bddBelow _ _) ⟨u, v, hu0, hv0, hu, hv, rfl, rfl, rfl⟩

/-- Any linear isometry equivalence `e : V ≃ₗᵢ[K] W` preserves the projective chordal distance. -/
theorem chordalDist_linearIsometryEquiv {W : Type*} [NormedAddCommGroup W] [NormedSpace K W]
    (e : V ≃ₗᵢ[K] W) (x y : ℙ K V) :
    (map e.toLinearEquiv.toLinearMap e.injective x).chordalDist
      (map e.toLinearEquiv.toLinearMap e.injective y) = x.chordalDist y := by
  simp only [chordalDist_def]; congr 1; ext r
  constructor
  · rintro ⟨u', v', hu', hv', hu1, hv1, hx', hy', rfl⟩
    refine ⟨e.symm u', e.symm v',
      fun h ↦ hu' (by simpa using congrArg e h), fun h ↦ hv' (by simpa using congrArg e h),
      by simpa using hu1, by simpa using hv1, ?_, ?_, by rw [← map_sub, e.symm.norm_map]⟩
    · exact map_injective e.toLinearEquiv.toLinearMap e.injective (by simpa [map_mk] using hx')
    · exact map_injective e.toLinearEquiv.toLinearMap e.injective (by simpa [map_mk] using hy')
  · rintro ⟨u, v, hu, hv, hu1, hv1, hx, hy, rfl⟩
    exact ⟨e u, e v, fun h ↦ hu (e.injective (by simpa using h)),
      fun h ↦ hv (e.injective (by simpa using h)), by simpa using hu1, by simpa using hv1,
      by rw [← hx]; rfl, by rw [← hy]; rfl, by rw [← map_sub, e.norm_map]⟩

/-- Given fixed unit-norm representatives `u₀, v₀`, `d_P([u₀], [v₀])` equals the infimum of
`‖ζ • u₀ - v₀‖` over unit-norm scalars `ζ : K`. -/
theorem chordalDist_eq_sInf_unitScalar_of_norm_eq_one {u₀ v₀ : V} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (hu1 : ‖u₀‖ = 1) (hv1 : ‖v₀‖ = 1) :
    (mk K u₀ hu₀).chordalDist (mk K v₀ hv₀) =
      sInf {r : ℝ | ∃ ζ : K, ‖ζ‖ = 1 ∧ r = ‖ζ • u₀ - v₀‖} := by
  rw [chordalDist_def]; congr 1; ext r
  constructor
  · rintro ⟨u, v, hu, hv, hu', hv', hux, hvy, rfl⟩
    obtain ⟨a, ha1, ha⟩ := exists_unit_norm_smul_eq hu₀ hu hu1 hu' hux.symm
    obtain ⟨b, hb1, hb⟩ := exists_unit_norm_smul_eq hv₀ hv hv1 hv' hvy.symm
    have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (hb1.symm ▸ one_ne_zero)
    refine ⟨b⁻¹ * a, by rw [norm_mul, norm_inv, hb1, ha1, inv_one, one_mul], ?_⟩
    rw [← ha, ← hb]
    calc ‖a • u₀ - b • v₀‖ = ‖b • ((b⁻¹ * a) • u₀ - v₀)‖ := by
          rw [smul_sub, smul_smul, mul_inv_cancel_left₀ hb0]
      _ = ‖(b⁻¹ * a) • u₀ - v₀‖ := by rw [norm_smul, hb1, one_mul]
  · rintro ⟨ζ, hζ1, rfl⟩
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ1.symm ▸ one_ne_zero)
    exact ⟨ζ • u₀, v₀, smul_ne_zero hζ0 hu₀, hv₀, by rw [norm_smul, hζ1, hu1, one_mul], hv1,
      (mk_eq_mk_iff' K _ _ _ _).mpr ⟨ζ, rfl⟩, rfl, rfl⟩

/-- `x.chordalDist y` equals the infimum of `‖ζ • x.unitRep - y.unitRep‖` over `‖ζ‖ = 1`. -/
theorem chordalDist_eq_sInf_unitScalar [HasUnitNormScalar K V] (x y : ℙ K V) :
    x.chordalDist y = sInf {r : ℝ | ∃ ζ : K, ‖ζ‖ = 1 ∧ r = ‖ζ • x.unitRep - y.unitRep‖} := by
  have h := chordalDist_eq_sInf_unitScalar_of_norm_eq_one (K := K)
    x.unitRep_ne_zero y.unitRep_ne_zero x.norm_unitRep y.norm_unitRep
  rwa [x.mk_unitRep, y.mk_unitRep] at h

/-- The chordal distance from a point to itself is zero. -/
@[simp]
theorem chordalDist_self [HasUnitNormScalar K V] (x : ℙ K V) : x.chordalDist x = 0 := by
  refine le_antisymm ?_ (chordalDist_nonneg x x)
  have h := chordalDist_mk_le_of_norm_eq_one (K := K) x.unitRep_ne_zero x.unitRep_ne_zero
    x.norm_unitRep x.norm_unitRep
  simpa [sub_self] using h

/-- The chordal distance between any two points of `ℙ K V` is at most `2`. -/
theorem chordalDist_le_two [HasUnitNormScalar K V] (x y : ℙ K V) : x.chordalDist y ≤ 2 := by
  have h := chordalDist_mk_le_of_norm_eq_one (K := K) x.unitRep_ne_zero y.unitRep_ne_zero
    x.norm_unitRep y.norm_unitRep
  rw [x.mk_unitRep, y.mk_unitRep] at h
  calc x.chordalDist y ≤ ‖x.unitRep - y.unitRep‖ := h
    _ ≤ ‖x.unitRep‖ + ‖y.unitRep‖ := norm_sub_le _ _
    _ = 2 := by rw [x.norm_unitRep, y.norm_unitRep]; norm_num

/-- The projective chordal distance satisfies the triangle inequality. -/
theorem chordalDist_triangle [HasUnitNormScalar K V] (x y z : ℙ K V) :
    x.chordalDist z ≤ x.chordalDist y + y.chordalDist z := by
  rw [chordalDist_eq_sInf_unitScalar x y, chordalDist_eq_sInf_unitScalar y z]
  have hbound : ∀ a ∈ {r : ℝ | ∃ ζ : K, ‖ζ‖ = 1 ∧ r = ‖ζ • x.unitRep - y.unitRep‖},
      ∀ b ∈ {r : ℝ | ∃ ζ : K, ‖ζ‖ = 1 ∧ r = ‖ζ • y.unitRep - z.unitRep‖},
      x.chordalDist z ≤ a + b := by
    rintro _ ⟨ζ₁, hζ₁, rfl⟩ _ ⟨ζ₂, hζ₂, rfl⟩
    have hle : x.chordalDist z ≤ ‖(ζ₂ * ζ₁) • x.unitRep - z.unitRep‖ := by
      rw [chordalDist_eq_sInf_unitScalar]
      exact csInf_le (unitScalarSet_bddBelow _ _)
        ⟨ζ₂ * ζ₁, by rw [norm_mul, hζ₂, hζ₁, mul_one], rfl⟩
    calc x.chordalDist z ≤ ‖(ζ₂ * ζ₁) • x.unitRep - z.unitRep‖ := hle
      _ = ‖ζ₂ • (ζ₁ • x.unitRep - y.unitRep) + (ζ₂ • y.unitRep - z.unitRep)‖ := by
        rw [smul_sub, smul_smul, sub_add_sub_cancel]
      _ ≤ ‖ζ₂ • (ζ₁ • x.unitRep - y.unitRep)‖ + ‖ζ₂ • y.unitRep - z.unitRep‖ := norm_add_le _ _
      _ = ‖ζ₁ • x.unitRep - y.unitRep‖ + ‖ζ₂ • y.unitRep - z.unitRep‖ := by
        rw [norm_smul, hζ₂, one_mul]
  have h1 : ∀ b ∈ {r : ℝ | ∃ ζ : K, ‖ζ‖ = 1 ∧ r = ‖ζ • y.unitRep - z.unitRep‖},
      x.chordalDist z - b ≤
        sInf {r : ℝ | ∃ ζ : K, ‖ζ‖ = 1 ∧ r = ‖ζ • x.unitRep - y.unitRep‖} := fun b hb ↦
    le_csInf (unitScalarSet_nonempty _ _) fun a ha ↦ by linarith [hbound a ha b hb]
  have h2 : x.chordalDist z -
      sInf {r : ℝ | ∃ ζ : K, ‖ζ‖ = 1 ∧ r = ‖ζ • x.unitRep - y.unitRep‖} ≤
      sInf {r : ℝ | ∃ ζ : K, ‖ζ‖ = 1 ∧ r = ‖ζ • y.unitRep - z.unitRep‖} :=
    le_csInf (unitScalarSet_nonempty _ _) fun b hb ↦ by linarith [h1 b hb]
  linarith

/-- In an ultrametric normed vector space `V`, the projective chordal distance is at most `1`. -/
theorem chordalDist_le_one [HasUnitNormScalar K V] [IsUltrametricDist V] (x y : ℙ K V) :
    x.chordalDist y ≤ 1 := by
  have h := chordalDist_mk_le_of_norm_eq_one (K := K) x.unitRep_ne_zero y.unitRep_ne_zero
    x.norm_unitRep y.norm_unitRep
  rw [x.mk_unitRep, y.mk_unitRep] at h
  calc x.chordalDist y ≤ ‖x.unitRep + -y.unitRep‖ := by simpa [sub_eq_add_neg] using h
    _ ≤ max ‖x.unitRep‖ ‖-y.unitRep‖ := IsUltrametricDist.norm_add_le_max _ _
    _ = 1 := by rw [norm_neg, x.norm_unitRep, y.norm_unitRep, max_self]

/-- In an ultrametric normed vector space `V`, `d_P([u], [v]) ≤ ‖u - v‖` whenever `‖v‖ = 1`. -/
theorem chordalDist_mk_le_norm_sub_of_norm_eq_one_of_isUltrametricDist [HasUnitNormScalar K V]
    [IsUltrametricDist V] {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) (hv1 : ‖v‖ = 1) :
    (mk K u hu).chordalDist (mk K v hv) ≤ ‖u - v‖ := by
  by_cases hlt : ‖u - v‖ < 1
  · have hu1 : ‖u‖ = 1 := by
      have hadd := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (x := u - v) (y := v) (by rw [hv1]; exact hlt.ne)
      rwa [sub_add_cancel, hv1, max_eq_right hlt.le] at hadd
    exact chordalDist_mk_le_of_norm_eq_one hu hv hu1 hv1
  · push Not at hlt; exact (chordalDist_le_one _ _).trans hlt

end ChordalBasic

section ChordalProper

variable {K V : Type*} [NormedField K] [ProperSpace K] [NormedAddCommGroup V] [NormedSpace K V]

/-- Over a proper normed field `K`, the infimum defining `chordalDist` is attained on any fixed
unit-norm representatives `u₀, v₀`. -/
theorem exists_unit_scalar_chordalDist_eq_of_norm_eq_one {u₀ v₀ : V} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (hu1 : ‖u₀‖ = 1) (hv1 : ‖v₀‖ = 1) :
    ∃ ζ : K, ‖ζ‖ = 1 ∧ (mk K u₀ hu₀).chordalDist (mk K v₀ hv₀) = ‖ζ • u₀ - v₀‖ := by
  have hcont : ContinuousOn (fun ζ : K ↦ ‖ζ • u₀ - v₀‖) (Metric.sphere (0 : K) 1) :=
    ((continuous_id.smul continuous_const).sub continuous_const).norm.continuousOn
  obtain ⟨ζ₀, hζ₀, hmin⟩ := (isCompact_sphere (0 : K) 1).exists_isMinOn ⟨1, by simp⟩ hcont
  rw [mem_sphere_zero_iff_norm] at hζ₀
  refine ⟨ζ₀, hζ₀, ?_⟩
  rw [chordalDist_eq_sInf_unitScalar_of_norm_eq_one hu₀ hv₀ hu1 hv1]
  refine le_antisymm (csInf_le (unitScalarSet_bddBelow u₀ v₀) ⟨ζ₀, hζ₀, rfl⟩)
    (le_csInf (unitScalarSet_nonempty u₀ v₀) ?_)
  rintro r ⟨ζ, hζ, rfl⟩; exact hmin (mem_sphere_zero_iff_norm.mpr hζ)

/-- Over a proper normed field `K`, `x.chordalDist y` is attained on `x.unitRep` and `y.unitRep`. -/
theorem exists_unit_scalar_chordalDist_eq [HasUnitNormScalar K V] (x y : ℙ K V) :
    ∃ ζ : K, ‖ζ‖ = 1 ∧ x.chordalDist y = ‖ζ • x.unitRep - y.unitRep‖ := by
  have h := exists_unit_scalar_chordalDist_eq_of_norm_eq_one (K := K)
    x.unitRep_ne_zero y.unitRep_ne_zero x.norm_unitRep y.norm_unitRep
  rwa [x.mk_unitRep, y.mk_unitRep] at h

/-- Over a proper normed field `K`, `x.chordalDist y = 0 ↔ x = y`. -/
@[simp, grind =]
theorem chordalDist_eq_zero_iff [HasUnitNormScalar K V] (x y : ℙ K V) :
    x.chordalDist y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun hxy ↦ hxy ▸ chordalDist_self x⟩
  obtain ⟨ζ, -, hζ⟩ := exists_unit_scalar_chordalDist_eq x y
  have heq : ζ • x.unitRep = y.unitRep := sub_eq_zero.mp (norm_eq_zero.mp (h0 ▸ hζ).symm)
  rw [← x.mk_unitRep, ← y.mk_unitRep]
  exact ((mk_eq_mk_iff' K _ _ _ _).mpr ⟨ζ, heq⟩).symm

namespace Chordal

/-- The chordal `MetricSpace` structure on `ℙ K V` over a proper normed field `K` satisfying
`HasUnitNormScalar K V`, scoped inside `Projectivization.Chordal`. -/
noncomputable scoped instance instMetricSpace [HasUnitNormScalar K V] : MetricSpace (ℙ K V) where
  dist := chordalDist
  dist_self := chordalDist_self
  dist_comm := chordalDist_comm
  dist_triangle := chordalDist_triangle
  eq_of_dist_eq_zero h := (chordalDist_eq_zero_iff _ _).mp h

/-- The distance in the scoped chordal metric space agrees definitionally with `chordalDist`. -/
@[simp, grind =]
theorem dist_eq_chordalDist [HasUnitNormScalar K V] (x y : ℙ K V) :
    dist x y = x.chordalDist y := rfl

end Chordal

end ChordalProper

/-! ### Radial projection bounds in `RCLike` and inner-product spaces -/

section ChordalRCLike

variable {K V : Type*} [RCLike K] [NormedAddCommGroup V] [NormedSpace K V]

/-- Over an `RCLike` field `K`, `d_P([u], [v]) ≤ 2 * ‖u - v‖` whenever `‖v‖ = 1`. -/
theorem chordalDist_mk_le_norm_sub_of_norm_eq_one {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (hv1 : ‖v‖ = 1) : (mk K u hu).chordalDist (mk K v hv) ≤ 2 * ‖u - v‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let c : K := ((‖u‖ : ℝ) : K)⁻¹
  have hcu_norm : ‖c • u‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hcu_ne : c • u ≠ 0 := norm_ne_zero_iff.mp (hcu_norm.symm ▸ one_ne_zero)
  have hdecomp : c • u - v = (u - v) + (((1 - ‖u‖ : ℝ) : K)) • (c • u) := by
    rw [smul_smul]
    have hmul : (((1 - ‖u‖ : ℝ) : K)) * c = c - 1 := by
      have hne : ((‖u‖ : ℝ) : K) ≠ 0 := by exact_mod_cast hu_pos.ne'
      simp only [c, map_sub, map_one]; field_simp [hne]
    rw [hmul, sub_smul, one_smul]; abel
  calc (mk K u hu).chordalDist (mk K v hv)
      = (mk K (c • u) hcu_ne).chordalDist (mk K v hv) := by
        rw [(mk_eq_mk_iff' K _ _ _ _).mpr ⟨c, rfl⟩]
    _ ≤ ‖c • u - v‖ := chordalDist_mk_le_of_norm_eq_one hcu_ne hv hcu_norm hv1
    _ ≤ ‖u - v‖ + ‖(((1 - ‖u‖ : ℝ) : K)) • (c • u)‖ := hdecomp ▸ norm_add_le _ _
    _ = ‖u - v‖ + |‖v‖ - ‖u‖| := by rw [norm_smul, hcu_norm, mul_one, RCLike.norm_ofReal, hv1]
    _ ≤ ‖u - v‖ + ‖v - u‖ := by gcongr; exact abs_norm_sub_norm_le v u
    _ = 2 * ‖u - v‖ := by rw [norm_sub_rev]; ring

end ChordalRCLike

section ChordalInnerProduct

variable {K V : Type*} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]

/-- In an inner-product space over `ℝ` or `ℂ`, `d_P([a], [b]) ≤ ‖a - b‖` whenever `1 ≤ ‖a‖` and
`1 ≤ ‖b‖`. -/
theorem chordalDist_mk_le_norm_sub_of_one_le_norm {a b : V} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha1 : 1 ≤ ‖a‖) (hb1 : 1 ≤ ‖b‖) : (mk K a ha).chordalDist (mk K b hb) ≤ ‖a - b‖ := by
  have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le zero_lt_one ha1
  have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le zero_lt_one hb1
  let ca : K := ((‖a‖ : ℝ) : K)⁻¹; let cb : K := ((‖b‖ : ℝ) : K)⁻¹
  let u : V := ca • a; let v : V := cb • b
  have hu1 : ‖u‖ = 1 := by simp [u, ca, norm_smul, inv_mul_cancel₀ ha_pos.ne']
  have hv1 : ‖v‖ = 1 := by simp [v, cb, norm_smul, inv_mul_cancel₀ hb_pos.ne']
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu1.symm ▸ one_ne_zero)
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (hv1.symm ▸ one_ne_zero)
  have hre : RCLike.re ⟪u, v⟫_K = (‖a‖ * ‖b‖)⁻¹ * RCLike.re ⟪a, b⟫_K := by
    rw [show u = (RCLike.ofReal ‖a‖⁻¹ : K) • a by simp [u, ca],
      show v = (RCLike.ofReal ‖b‖⁻¹ : K) • b by simp [v, cb],
      inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
      ← mul_assoc, ← map_mul, ← mul_inv, RCLike.re_ofReal_mul]
  have hsq : ‖u - v‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := K) u v, norm_sub_sq (𝕜 := K) a b, hu1, hv1, hre]
    have hcs : RCLike.re ⟪a, b⟫_K ≤ ‖a‖ * ‖b‖ :=
      (RCLike.re_le_norm ⟪a, b⟫_K).trans (norm_inner_le_norm a b)
    have hrs : 1 ≤ ‖a‖ * ‖b‖ := one_le_mul_of_one_le_of_one_le ha1 hb1
    have hdiff : 0 ≤ (‖a‖ * ‖b‖ - RCLike.re ⟪a, b⟫_K) * (1 - (‖a‖ * ‖b‖)⁻¹) :=
      mul_nonneg (sub_nonneg.mpr hcs) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hrs))
    have hid :
        (‖a‖ ^ 2 - 2 * RCLike.re ⟪a, b⟫_K + ‖b‖ ^ 2) -
          (1 ^ 2 - 2 * ((‖a‖ * ‖b‖)⁻¹ * RCLike.re ⟪a, b⟫_K) + 1 ^ 2) =
        (‖a‖ - ‖b‖) ^ 2 + 2 * ((‖a‖ * ‖b‖ - RCLike.re ⟪a, b⟫_K) * (1 - (‖a‖ * ‖b‖)⁻¹)) := by
      field_simp [ha_pos.ne', hb_pos.ne']; ring
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  calc (mk K a ha).chordalDist (mk K b hb)
      = (mk K u hu0).chordalDist (mk K v hv0) := by
        rw [(mk_eq_mk_iff' K _ _ _ _).mpr ⟨ca, rfl⟩, (mk_eq_mk_iff' K _ _ _ _).mpr ⟨cb, rfl⟩]
    _ ≤ ‖u - v‖ := chordalDist_mk_le_of_norm_eq_one hu0 hv0 hu1 hv1
    _ ≤ ‖a - b‖ := by nlinarith [norm_nonneg (u - v), norm_nonneg (a - b)]

end ChordalInnerProduct

end Projectivization

/-! ### Submodule projectivization helpers -/

namespace Submodule

section ProjectivizationHelpers

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The projectivization of a submodule `U ≤ V` is nonempty if and only if `U ≠ ⊥`. -/
@[simp, grind =]
theorem projectivization_nonempty_iff (U : Submodule K V) :
    (U.projectivization : Set (ℙ K V)).Nonempty ↔ U ≠ ⊥ := by
  constructor
  · rintro ⟨x, hx⟩ hbot
    induction x using Projectivization.ind with | h v hv =>
    have hvU := (Submodule.mk_mem_projectivization_iff U hv).mp hx
    rw [hbot, Submodule.mem_bot] at hvU; exact hv hvU
  · intro hne
    obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨Projectivization.mk K v hv0, (Submodule.mk_mem_projectivization_iff U hv0).mpr hvU⟩

/-- The image of a submodule's projectivization under `e : V ≃ₗ[K] W` equals the projectivization
of `U.map e.toLinearMap`. -/
theorem image_map_projectivization (e : V ≃ₗ[K] W) (U : Submodule K V) :
    Projectivization.map e.toLinearMap e.injective '' (U.projectivization : Set (ℙ K V)) =
      ((U.map e.toLinearMap).projectivization : Set (ℙ K W)) := by
  ext y
  induction y using Projectivization.ind with | h w hw =>
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mk_mem_projectivization_iff,
    Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxy⟩
    induction x using Projectivization.ind with | h v hv =>
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K w (e v) hw
      (map_zero e.toLinearMap ▸ e.injective.ne hv)).mp hxy.symm
    exact ⟨c • v, U.smul_mem c ((Submodule.mk_mem_projectivization_iff U hv).mp hx), by
      rw [map_smul]; exact hc⟩
  · rintro ⟨v, hvU, hvw⟩
    have hv : v ≠ 0 := by rintro rfl; exact hw (hvw.symm.trans (map_zero _))
    refine ⟨Projectivization.mk K v hv, (Submodule.mk_mem_projectivization_iff U hv).mpr hvU, ?_⟩
    rw [Projectivization.map_mk]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by simpa using hvw.symm⟩

end ProjectivizationHelpers

end Submodule

namespace Projectivization

/-! ### Hyperplane distance bounds -/

section HyperplaneDistance

variable {K V : Type*} [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]

/-- For nonzero `φ : V →L[K] K`, nonzero `ω : V`, and `y ∈ (ker φ).projectivization`,
`‖φ ω‖ / (‖ω‖ * ‖φ‖) ≤ ([ω]).chordalDist y`. -/
theorem div_mul_norm_le_chordalDist_of_mem_ker [HasUnitNormScalar K V]
    (φ : V →L[K] K) (hφ : φ ≠ 0) {ω : V} (hω : ω ≠ 0) {y : ℙ K V}
    (hy : y ∈ (LinearMap.ker φ.toLinearMap).projectivization) :
    ‖φ ω‖ / (‖ω‖ * ‖φ‖) ≤ (mk K ω hω).chordalDist y := by
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  rw [chordalDist_def]
  have hne : {r : ℝ | ∃ (u v : V) (hu : u ≠ 0) (hv : v ≠ 0),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ mk K u hu = mk K ω hω ∧ mk K v hv = y ∧ r = ‖u - v‖}.Nonempty :=
    ⟨‖(mk K ω hω).unitRep - y.unitRep‖, (mk K ω hω).unitRep, y.unitRep,
      unitRep_ne_zero _, unitRep_ne_zero _, norm_unitRep _, norm_unitRep _,
      mk_unitRep _, mk_unitRep _, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨u, v, hu, hv, hu1, -, hux, hvy, rfl⟩
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K u ω hu hω).mp hux
  have hc_norm : ‖c‖ = ‖ω‖⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← norm_smul, hc, hu1])
  have hv_ker : φ v = 0 := by
    rw [← hvy, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker] at hy; exact hy
  have hle : ‖φ ω‖ / ‖ω‖ ≤ ‖φ‖ * ‖u - v‖ := calc
    ‖φ ω‖ / ‖ω‖ = ‖φ u‖ := by rw [← hc, map_smul, norm_smul, hc_norm, div_eq_inv_mul]
    _ = ‖φ (u - v)‖ := by rw [map_sub, hv_ker, sub_zero]
    _ ≤ ‖φ‖ * ‖u - v‖ := φ.le_opNorm (u - v)
  rw [div_mul_eq_div_div, div_le_iff₀ hφ_pos]; linarith

open scoped Chordal in
/-- Hyperplane distance bound: for nonzero `φ : V →L[K] K` with nontrivial kernel and nonzero
`ω : V`, `‖φ ω‖ / (‖ω‖ * ‖φ‖) ≤ Metric.infDist [ω] (ker φ).projectivization`. -/
theorem div_mul_norm_le_infDist_ker_projectivization [ProperSpace K] [HasUnitNormScalar K V]
    (φ : V →L[K] K) (hφ : φ ≠ 0) (hker : LinearMap.ker φ.toLinearMap ≠ ⊥) {ω : V} (hω : ω ≠ 0) :
    ‖φ ω‖ / (‖ω‖ * ‖φ‖) ≤
      Metric.infDist (mk K ω hω) ((LinearMap.ker φ.toLinearMap).projectivization : Set (ℙ K V)) :=
  (Metric.le_infDist ((Submodule.projectivization_nonempty_iff _).mpr hker)).mpr fun _ hy ↦
    div_mul_norm_le_chordalDist_of_mem_ker φ hφ hω hy

end HyperplaneDistance

section HyperplaneInnerProduct

variable {K V : Type*} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]

open scoped Chordal in
/-- Euclidean hyperplane distance bound: for nonzero `v, ω : V` with `(K ∙ v)ᗮ ≠ ⊥`,
`‖⟪ω, v⟫_K‖ / (‖ω‖ * ‖v‖) ≤ Metric.infDist [ω] ((K ∙ v)ᗮ).projectivization`. -/
theorem norm_inner_div_le_infDist_orthogonal_projectivization {v ω : V} (hv : v ≠ 0) (hω : ω ≠ 0)
    (horth : (K ∙ v)ᗮ ≠ ⊥) :
    ‖⟪ω, v⟫_K‖ / (‖ω‖ * ‖v‖) ≤
      Metric.infDist (mk K ω hω) (((K ∙ v)ᗮ).projectivization : Set (ℙ K V)) := by
  let φ : V →L[K] K := innerSL K v
  have hφ_norm : ‖φ‖ = ‖v‖ := innerSL_apply_norm K v
  have hφ_ne : φ ≠ 0 := norm_ne_zero_iff.mp (hφ_norm.symm ▸ norm_ne_zero_iff.mpr hv)
  have hker_eq : LinearMap.ker φ.toLinearMap = (K ∙ v)ᗮ := by
    ext u
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, φ, innerSL_apply_apply,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
  have h := div_mul_norm_le_infDist_ker_projectivization φ hφ_ne (hker_eq.symm ▸ horth) hω
  rw [hφ_norm, hker_eq] at h
  simpa only [φ, innerSL_apply_apply, norm_inner_symm] using h

end HyperplaneInnerProduct

section HyperplaneUltrametric

variable {ι K : Type*} [Fintype ι] [NontriviallyNormedField K]

/-- The continuous linear functional `u ↦ u ⬝ᵥ v` on `ι → K` over an ultrametric normed field. -/
def dotProductCLM [IsUltrametricDist K] (v : ι → K) : (ι → K) →L[K] K :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u ⬝ᵥ v
      map_add' := fun u₁ u₂ ↦ add_dotProduct u₁ u₂ v
      map_smul' := fun c u ↦ by simp [smul_dotProduct] }
    ‖v‖
    (fun u ↦ by
      change ‖∑ i, u i * v i‖ ≤ ‖v‖ * ‖u‖
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ ↦ ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm u i) (norm_nonneg _) (norm_nonneg _))

/-- Evaluation of `dotProductCLM v` at `u` is `u ⬝ᵥ v`. -/
@[simp, grind =]
theorem dotProductCLM_apply [IsUltrametricDist K] (v u : ι → K) :
    dotProductCLM v u = u ⬝ᵥ v := by rfl

/-- Over an ultrametric normed field `K`, `‖dotProductCLM v‖ = ‖v‖`. -/
@[simp]
theorem norm_dotProductCLM [IsUltrametricDist K] (v : ι → K) : ‖dotProductCLM v‖ = ‖v‖ := by
  classical
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg v) _) ?_
  by_cases hv : v = 0
  · simp [hv]
  · obtain ⟨i₀, hnorm⟩ := exists_pi_norm_eq hv
    have hle := (dotProductCLM v).le_opNorm (Pi.single i₀ (1 : K))
    have hsingle : ‖(Pi.single i₀ (1 : K) : ι → K)‖ = 1 := by rw [Pi.norm_single, norm_one]
    have heval : dotProductCLM v (Pi.single i₀ (1 : K)) = v i₀ := by
      simp [dotProductCLM_apply, dotProduct, Pi.single_apply]
    rwa [hsingle, mul_one, heval, ← hnorm] at hle

/-- The dot-product orthogonal hyperplane `{u : ι → K | u ⬝ᵥ v = 0}` as a submodule of `ι → K`. -/
def dotProductOrthogonal (v : ι → K) : Submodule K (ι → K) where
  carrier := {u | u ⬝ᵥ v = 0}
  add_mem' {u₁ u₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢; rw [add_dotProduct, h₁, h₂, add_zero]
  zero_mem' := by simp
  smul_mem' c u hu := by
    rw [Set.mem_ofPred_eq] at hu ⊢; rw [smul_dotProduct, hu, smul_zero]

/-- Unfolding equation for `Projectivization.dotProductOrthogonal`. -/
theorem dotProductOrthogonal_def (v : ι → K) :
    (dotProductOrthogonal v : Set (ι → K)) = {u | u ⬝ᵥ v = 0} := by rfl

/-- Membership in `dotProductOrthogonal v` is equivalent to `u ⬝ᵥ v = 0`. -/
@[simp, grind =]
theorem mem_dotProductOrthogonal_iff (v u : ι → K) :
    u ∈ dotProductOrthogonal v ↔ u ⬝ᵥ v = 0 := by rfl

/-- Whenever `2 ≤ Fintype.card ι`, `dotProductOrthogonal v ≠ ⊥`. -/
theorem dotProductOrthogonal_ne_bot_of_two_le_card (hcard : 2 ≤ Fintype.card ι) (v : ι → K) :
    dotProductOrthogonal v ≠ ⊥ := by
  classical
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (lt_of_lt_of_le Nat.one_lt_two hcard)
  by_cases hvi : v i = 0
  · intro hbot
    have hmem : Pi.single i (1 : K) ∈ dotProductOrthogonal v := by
      rw [mem_dotProductOrthogonal_iff, dotProduct]; simp [Pi.single_apply, hvi]
    rw [hbot, Submodule.mem_bot] at hmem
    have := congrFun hmem i; simp at this
  · intro hbot
    let u : ι → K := Pi.single j (v i) - Pi.single i (v j)
    have hmem : u ∈ dotProductOrthogonal v := by
      rw [mem_dotProductOrthogonal_iff, show u = Pi.single j (v i) - Pi.single i (v j) from rfl,
        sub_dotProduct, dotProduct, dotProduct]
      simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      ring
    rw [hbot, Submodule.mem_bot] at hmem
    exact hvi (by simpa [u, hij.symm] using congrFun hmem j)

open scoped Chordal in
/-- Ultrametric hyperplane distance bound for `dotProductOrthogonal v` over a proper ultrametric
normed field `K`. -/
theorem norm_dotProduct_div_le_infDist_dotProductOrthogonal [ProperSpace K] [IsUltrametricDist K]
    {v ω : ι → K} (hv : v ≠ 0) (hω : ω ≠ 0) (horth : dotProductOrthogonal v ≠ ⊥) :
    ‖ω ⬝ᵥ v‖ / (‖ω‖ * ‖v‖) ≤
      Metric.infDist (mk K ω hω)
        ((dotProductOrthogonal v).projectivization : Set (ℙ K (ι → K))) := by
  let φ : (ι → K) →L[K] K := dotProductCLM v
  have hφ_norm : ‖φ‖ = ‖v‖ := norm_dotProductCLM v
  have hφ_ne : φ ≠ 0 := norm_ne_zero_iff.mp (hφ_norm.symm ▸ norm_ne_zero_iff.mpr hv)
  have hker_eq : LinearMap.ker φ.toLinearMap = dotProductOrthogonal v := by
    ext u; simp [φ, dotProductCLM_apply]
  have h := div_mul_norm_le_infDist_ker_projectivization φ hφ_ne (hker_eq.symm ▸ horth) hω
  rwa [hφ_norm, hker_eq] at h

end HyperplaneUltrametric

/-! ### Lipschitz constants and biproximal domains -/

section LipschitzConst

variable {K V : Type*} [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]

/-- The projective Lipschitz constant `C(h) = 2 * ‖h‖ * ‖h⁻¹‖` of `h : V ≃L[K] V`. -/
noncomputable def lipschitzConst (h : V ≃L[K] V) : ℝ :=
  2 * ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V)‖

/-- Unfolding equation for `Projectivization.lipschitzConst`. -/
theorem lipschitzConst_def (h : V ≃L[K] V) :
    lipschitzConst h = 2 * ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V)‖ := by rfl

/-- Evaluation formula for `Projectivization.lipschitzConst`. -/
theorem lipschitzConst_apply (h : V ≃L[K] V) :
    lipschitzConst h = 2 * ‖h.toContinuousLinearMap‖ * ‖h.symm.toContinuousLinearMap‖ := by rfl

/-- `lipschitzConst` is invariant under passing to the inverse automorphism. -/
@[simp]
theorem lipschitzConst_symm (h : V ≃L[K] V) : lipschitzConst h.symm = lipschitzConst h := by
  rw [lipschitzConst_def, lipschitzConst_def, ContinuousLinearEquiv.symm_symm]; ring

/-- `lipschitzConst h` is always nonnegative. -/
theorem lipschitzConst_nonneg (h : V ≃L[K] V) : 0 ≤ lipschitzConst h := by
  rw [lipschitzConst_def]; positivity

/-- On a nontrivial normed space `V`, `2 ≤ lipschitzConst h`. -/
theorem two_le_lipschitzConst [Nontrivial V] (h : V ≃L[K] V) : 2 ≤ lipschitzConst h := by
  have h1 : (1 : ℝ) ≤ ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V)‖ := calc
    (1 : ℝ) = ‖ContinuousLinearMap.id K V‖ := (ContinuousLinearMap.norm_id).symm
    _ = ‖(h : V →L[K] V).comp (h.symm : V →L[K] V)‖ := by congr 1; ext v; simp
    _ ≤ ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V)‖ := ContinuousLinearMap.opNorm_comp_le _ _
  rw [lipschitzConst_def]; linarith

/-- On a nontrivial normed space `V`, `0 < lipschitzConst h`. -/
theorem lipschitzConst_pos [Nontrivial V] (h : V ≃L[K] V) : 0 < lipschitzConst h :=
  lt_of_lt_of_le two_pos (two_le_lipschitzConst h)

end LipschitzConst

section BiproximalDomain

variable {K V : Type*} [NormedField K] [ProperSpace K] [NormedAddCommGroup V] [NormedSpace K V]
  [HasUnitNormScalar K V]

open scoped Chordal

/-- The subset of `ℙ K V` of points at chordal distance at least `θ` from `W.projectivization`. -/
def biproximalDomainSubspace (W : Submodule K V) (θ : ℝ) : Set (ℙ K V) :=
  {x | θ ≤ Metric.infDist x (W.projectivization : Set (ℙ K V))}

/-- Unfolding equation for `Projectivization.biproximalDomainSubspace`. -/
theorem biproximalDomainSubspace_def (W : Submodule K V) (θ : ℝ) :
    biproximalDomainSubspace W θ =
      {x | θ ≤ Metric.infDist x (W.projectivization : Set (ℙ K V))} := by rfl

/-- Membership in `biproximalDomainSubspace W θ`. -/
@[simp, grind =]
theorem mem_biproximalDomainSubspace_iff (W : Submodule K V) (θ : ℝ) (x : ℙ K V) :
    x ∈ biproximalDomainSubspace W θ ↔
      θ ≤ Metric.infDist x (W.projectivization : Set (ℙ K V)) := by rfl

/-- For `W ≠ ⊥`, `biproximalDomainSubspace W θ` is the complement of the open `θ`-thickening. -/
theorem biproximalDomainSubspace_eq_compl_thickening {W : Submodule K V} (hW : W ≠ ⊥) (θ : ℝ) :
    biproximalDomainSubspace W θ =
      (Metric.thickening θ (W.projectivization : Set (ℙ K V)))ᶜ := by
  have hne := (Submodule.projectivization_nonempty_iff W).mpr hW
  ext x
  simp only [mem_biproximalDomainSubspace_iff, Set.mem_compl_iff,
    Metric.mem_thickening_iff_infDist_lt hne, not_lt]

/-- `biproximalDomainSubspace W` is antitone in the threshold `θ`. -/
theorem biproximalDomainSubspace_antitone (W : Submodule K V) :
    Antitone (biproximalDomainSubspace W) := fun _ _ hθ _ hx ↦ le_trans hθ hx

/-- The biproximal domain away from two subspaces `W₁, W₂ ≤ V` at threshold `θ`. -/
def biproximalDomain (W₁ W₂ : Submodule K V) (θ : ℝ) : Set (ℙ K V) :=
  biproximalDomainSubspace W₁ θ ∩ biproximalDomainSubspace W₂ θ

/-- Unfolding equation for `Projectivization.biproximalDomain`. -/
theorem biproximalDomain_def (W₁ W₂ : Submodule K V) (θ : ℝ) :
    biproximalDomain W₁ W₂ θ =
      biproximalDomainSubspace W₁ θ ∩ biproximalDomainSubspace W₂ θ := by rfl

/-- Membership in `biproximalDomain W₁ W₂ θ`. -/
@[simp, grind =]
theorem mem_biproximalDomain_iff (W₁ W₂ : Submodule K V) (θ : ℝ) (x : ℙ K V) :
    x ∈ biproximalDomain W₁ W₂ θ ↔
      θ ≤ Metric.infDist x (W₁.projectivization : Set (ℙ K V)) ∧
      θ ≤ Metric.infDist x (W₂.projectivization : Set (ℙ K V)) := by rfl

/-- For `W₁, W₂ ≠ ⊥`, `biproximalDomain W₁ W₂ θ` is the complement of the union of thickenings. -/
theorem biproximalDomain_eq_compl_union_thickening {W₁ W₂ : Submodule K V}
    (hW₁ : W₁ ≠ ⊥) (hW₂ : W₂ ≠ ⊥) (θ : ℝ) :
    biproximalDomain W₁ W₂ θ =
      (Metric.thickening θ (W₁.projectivization : Set (ℙ K V)) ∪
        Metric.thickening θ (W₂.projectivization : Set (ℙ K V)))ᶜ := by
  rw [biproximalDomain_def, biproximalDomainSubspace_eq_compl_thickening hW₁,
    biproximalDomainSubspace_eq_compl_thickening hW₂, Set.compl_union]

/-- `biproximalDomain W₁ W₂` is antitone in the threshold `θ`. -/
theorem biproximalDomain_antitone (W₁ W₂ : Submodule K V) :
    Antitone (biproximalDomain W₁ W₂) := fun _ _ hθ _ hx ↦ ⟨le_trans hθ hx.1, le_trans hθ hx.2⟩

end BiproximalDomain

/-! ### Core linear displacement, Lipschitz, and transport proofs -/

section LinearActionCore

variable {K V : Type*} [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]

private lemma inv_norm_apply_le_norm_symm (h : V ≃L[K] V) {u : V} (hu1 : ‖u‖ = 1) :
    ‖h u‖⁻¹ ≤ ‖(h.symm : V →L[K] V)‖ := by
  have hhu : h u ≠ 0 := fun h0 ↦ by
    have := h.injective (h0.trans (map_zero h).symm)
    rw [this, norm_zero] at hu1; exact zero_ne_one hu1
  have h1 : (1 : ℝ) ≤ ‖(h.symm : V →L[K] V)‖ * ‖h u‖ := calc
    (1 : ℝ) = ‖u‖ := hu1.symm
    _ = ‖h.symm (h u)‖ := by simp
    _ ≤ ‖(h.symm : V →L[K] V)‖ * ‖h u‖ := (h.symm : V →L[K] V).le_opNorm (h u)
  rw [inv_le_iff_one_le_mul₀' (norm_pos_iff.mpr hhu)]; linarith

private lemma map_symm_map (h : V ≃L[K] V) (x : ℙ K V) :
    map h.symm.toLinearMap h.symm.injective (map h.toLinearMap h.injective x) = x := by
  induction x using Projectivization.ind with | h v hv => simp [map_mk]

private lemma exists_unit_smul_norm_inv [HasUnitNormScalar K V] {w : V} (hw : w ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ‖c • w‖ = 1 ∧ ‖c‖ = ‖w‖⁻¹ := by
  obtain ⟨c, hc1⟩ := HasUnitNormScalar.exists_norm_smul_eq_one (K := K) hw
  have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, zero_smul, norm_zero] at hc1; exact zero_ne_one hc1
  exact ⟨c, hc0, hc1, eq_inv_of_mul_eq_one_left (by rw [← norm_smul, hc1])⟩

private lemma chordalDist_map_self_le_of_proj_bound [HasUnitNormScalar K V] {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hproj : ∀ {u v : V} (hu : u ≠ 0) (hv : v ≠ 0), ‖v‖ = 1 →
      (mk K u hu).chordalDist (mk K v hv) ≤ C₀ * ‖u - v‖)
    (h : V ≃L[K] V) (x : ℙ K V) :
    (map h.toLinearMap h.injective x).chordalDist x ≤
      C₀ * ‖(h.symm : V →L[K] V)‖ * ‖(h : V →L[K] V) - 1‖ := by
  let u : V := x.unitRep
  obtain ⟨c, hc0, hc1, hc_norm⟩ :=
    exists_unit_smul_norm_inv (K := K) (map_zero h.toLinearMap ▸ h.injective.ne x.unitRep_ne_zero)
  have hcu0 : c • u ≠ 0 := smul_ne_zero hc0 x.unitRep_ne_zero
  have hchw0 : c • h u ≠ 0 := norm_ne_zero_iff.mp (hc1.symm ▸ one_ne_zero)
  have hmk_x : mk K (c • u) hcu0 = x := by
    rw [← x.mk_unitRep]; exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨c, rfl⟩
  have hmk_hx : mk K (c • h u) hchw0 = map h.toLinearMap h.injective x := by
    rw [← x.mk_unitRep, map_mk]; exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨c, rfl⟩
  calc (map h.toLinearMap h.injective x).chordalDist x
      = (mk K (c • u) hcu0).chordalDist (mk K (c • h u) hchw0) := by
        rw [chordalDist_comm, hmk_x, hmk_hx]
    _ ≤ C₀ * ‖c • u - c • h u‖ := hproj hcu0 hchw0 hc1
    _ = C₀ * ‖h u‖⁻¹ * ‖((h : V →L[K] V) - 1) u‖ := by
      rw [← smul_sub, norm_smul, norm_sub_rev, hc_norm, sub_apply, one_apply_eq_self]
      change C₀ * (‖h u‖⁻¹ * ‖h u - u‖) = C₀ * ‖h u‖⁻¹ * ‖h u - u‖; ring
    _ ≤ C₀ * ‖(h.symm : V →L[K] V)‖ * (‖(h : V →L[K] V) - 1‖ * ‖u‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (inv_norm_apply_le_norm_symm h x.norm_unitRep) hC₀)
        (((h : V →L[K] V) - 1).le_opNorm u) (norm_nonneg _) (mul_nonneg hC₀ (norm_nonneg _))
    _ = C₀ * ‖(h.symm : V →L[K] V)‖ * ‖(h : V →L[K] V) - 1‖ := by rw [x.norm_unitRep, mul_one]

private lemma chordalDist_map_le_of_proj_bound [HasUnitNormScalar K V] {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hproj : ∀ {u v : V} (hu : u ≠ 0) (hv : v ≠ 0), ‖v‖ = 1 →
      (mk K u hu).chordalDist (mk K v hv) ≤ C₀ * ‖u - v‖)
    (h : V ≃L[K] V) (x y : ℙ K V) :
    (map h.toLinearMap h.injective x).chordalDist (map h.toLinearMap h.injective y) ≤
      C₀ * ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V)‖ * x.chordalDist y := by
  have : Nontrivial V := ⟨⟨x.unitRep, 0, x.unitRep_ne_zero⟩⟩
  set L : ℝ := C₀ * ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V)‖
  have h1 : (1 : ℝ) ≤ ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V)‖ := by
    have := two_le_lipschitzConst h; rw [lipschitzConst_def] at this; linarith
  have hL_pos : 0 < L := by have := mul_le_mul_of_nonneg_left h1 hC₀.le; linarith
  rw [chordalDist_eq_sInf_unitScalar x y, ← div_le_iff₀' hL_pos]
  refine le_csInf (unitScalarSet_nonempty _ _) ?_
  rintro r ⟨ζ, hζ1, rfl⟩
  rw [div_le_iff₀' hL_pos]
  let u : V := ζ • x.unitRep; let v : V := y.unitRep
  have hu0 : u ≠ 0 := smul_ne_zero (norm_ne_zero_iff.mp (hζ1.symm ▸ one_ne_zero)) x.unitRep_ne_zero
  obtain ⟨c, hc0, hc1, hc_norm⟩ :=
    exists_unit_smul_norm_inv (K := K) (map_zero h.toLinearMap ▸ h.injective.ne y.unitRep_ne_zero)
  have hchu0 : c • h u ≠ 0 := smul_ne_zero hc0 (map_zero h.toLinearMap ▸ h.injective.ne hu0)
  have hchv0 : c • h v ≠ 0 := norm_ne_zero_iff.mp (hc1.symm ▸ one_ne_zero)
  have hmk_hx : mk K (c • h u) hchu0 = map h.toLinearMap h.injective x := by
    rw [← x.mk_unitRep, map_mk]
    exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨c * ζ, by simp [u, map_smul, mul_smul]⟩
  have hmk_hy : mk K (c • h v) hchv0 = map h.toLinearMap h.injective y := by
    rw [← y.mk_unitRep, map_mk]; exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨c, rfl⟩
  calc (map h.toLinearMap h.injective x).chordalDist (map h.toLinearMap h.injective y)
      = (mk K (c • h u) hchu0).chordalDist (mk K (c • h v) hchv0) := by rw [hmk_hx, hmk_hy]
    _ ≤ C₀ * ‖c • h u - c • h v‖ := hproj hchu0 hchv0 hc1
    _ = C₀ * ‖h v‖⁻¹ * ‖h (u - v)‖ := by rw [← smul_sub, ← map_sub, norm_smul, hc_norm]; ring
    _ ≤ C₀ * ‖(h.symm : V →L[K] V)‖ * (‖(h : V →L[K] V)‖ * ‖u - v‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (inv_norm_apply_le_norm_symm h y.norm_unitRep) hC₀.le)
        ((h : V →L[K] V).le_opNorm (u - v)) (norm_nonneg _) (mul_nonneg hC₀.le (norm_nonneg _))
    _ = L * ‖ζ • x.unitRep - y.unitRep‖ := by simp only [L, u, v]; ring

open scoped Chordal in
private lemma image_map_closedBall_subset_of_bounds [ProperSpace K] [HasUnitNormScalar K V]
    (h : V ≃L[K] V) (x : ℙ K V) (ε : ℝ)
    (hdisp : (map h.toLinearMap h.injective x).chordalDist x ≤
      2 * ‖(h.symm : V →L[K] V)‖ * ‖(h : V →L[K] V) - 1‖)
    (hlip : ∀ y, (map h.toLinearMap h.injective y).chordalDist (map h.toLinearMap h.injective x) ≤
      lipschitzConst h * y.chordalDist x) :
    map h.toLinearMap h.injective '' Metric.closedBall x ε ⊆
      Metric.closedBall x
        (lipschitzConst h * ε + 2 * ‖(h.symm : V →L[K] V)‖ * ‖(h : V →L[K] V) - 1‖) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [Metric.mem_closedBall, Chordal.dist_eq_chordalDist] at hy ⊢
  calc (map h.toLinearMap h.injective y).chordalDist x
      ≤ (map h.toLinearMap h.injective y).chordalDist (map h.toLinearMap h.injective x) +
          (map h.toLinearMap h.injective x).chordalDist x := chordalDist_triangle _ _ _
    _ ≤ lipschitzConst h * y.chordalDist x +
          2 * ‖(h.symm : V →L[K] V)‖ * ‖(h : V →L[K] V) - 1‖ := add_le_add (hlip y) hdisp
    _ ≤ lipschitzConst h * ε +
          2 * ‖(h.symm : V →L[K] V)‖ * ‖(h : V →L[K] V) - 1‖ := by
      gcongr; exact lipschitzConst_nonneg h

open scoped Chordal in
private lemma image_map_thickening_subset_of_bounds [ProperSpace K] [HasUnitNormScalar K V]
    (h : V ≃L[K] V) (S : Set (ℙ K V)) (ε : ℝ)
    (hdisp_symm : ∀ w : ℙ K V,
      (map h.toLinearMap h.injective w).chordalDist w ≤
        2 * ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V) - 1‖)
    (hlip : ∀ y w : ℙ K V,
      (map h.toLinearMap h.injective y).chordalDist (map h.toLinearMap h.injective w) ≤
        lipschitzConst h * y.chordalDist w) :
    map h.toLinearMap h.injective '' Metric.thickening ε S ⊆
      Metric.thickening
        (lipschitzConst h * ε + 2 * ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V) - 1‖) S := by
  rintro _ ⟨y, hy, rfl⟩
  have : Nontrivial V := ⟨⟨y.unitRep, 0, y.unitRep_ne_zero⟩⟩
  rw [Metric.mem_thickening_iff] at hy ⊢
  obtain ⟨w, hwS, hyw⟩ := hy
  refine ⟨w, hwS, ?_⟩
  rw [Chordal.dist_eq_chordalDist] at hyw ⊢
  have hCpos : 0 < lipschitzConst h := lipschitzConst_pos h
  calc (map h.toLinearMap h.injective y).chordalDist w
      ≤ (map h.toLinearMap h.injective y).chordalDist (map h.toLinearMap h.injective w) +
          (map h.toLinearMap h.injective w).chordalDist w := chordalDist_triangle _ _ _
    _ ≤ lipschitzConst h * y.chordalDist w +
          2 * ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V) - 1‖ :=
      add_le_add (hlip y w) (hdisp_symm w)
    _ < lipschitzConst h * ε +
          2 * ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V) - 1‖ := by gcongr

open scoped Chordal in
private lemma image_map_biproximalDomainSubspace_subset_of_thickening [ProperSpace K]
    [HasUnitNormScalar K V] (h : V ≃L[K] V) {W : Submodule K V} (hW : W ≠ ⊥) (ε : ℝ)
    (hthick :
      map h.symm.toLinearMap h.symm.injective ''
          Metric.thickening ε (W.projectivization : Set (ℙ K V)) ⊆
        Metric.thickening
          (lipschitzConst h * ε + 2 * ‖(h.symm : V →L[K] V)‖ * ‖(h : V →L[K] V) - 1‖)
          (W.projectivization : Set (ℙ K V))) :
    map h.toLinearMap h.injective ''
        biproximalDomainSubspace W
          (lipschitzConst h * ε + 2 * ‖(h.symm : V →L[K] V)‖ * ‖(h : V →L[K] V) - 1‖) ⊆
      biproximalDomainSubspace W ε := by
  rw [biproximalDomainSubspace_eq_compl_thickening hW,
    biproximalDomainSubspace_eq_compl_thickening hW]
  rintro _ ⟨x, hx, rfl⟩ hx'
  exact hx (map_symm_map h x ▸ hthick ⟨map h.toLinearMap h.injective x, hx', rfl⟩)

end LinearActionCore

/-! ### Linear displacement, Lipschitz, and neighborhood transport (`RCLike` fields) -/

section LinearActionRCLike

variable {K V : Type*} [RCLike K] [NormedAddCommGroup V] [NormedSpace K V]

/-- Displacement bound for `h : V ≃L[K] V` over an `RCLike` field:
`d_P(h x, x) ≤ 2 * ‖h⁻¹‖ * ‖h - 1‖`. -/
theorem chordalDist_map_self_le (h : V ≃L[K] V) (x : ℙ K V) :
    (map h.toLinearMap h.injective x).chordalDist x ≤
      2 * ‖(h.symm : V →L[K] V)‖ * ‖(h : V →L[K] V) - 1‖ :=
  chordalDist_map_self_le_of_proj_bound (C₀ := 2) (by norm_num)
    (fun hu hv hv1 ↦ chordalDist_mk_le_norm_sub_of_norm_eq_one (K := K) hu hv hv1) h x

/-- Symmetric displacement bound for `h : V ≃L[K] V` over an `RCLike` field. -/
theorem chordalDist_map_self_le_symm (h : V ≃L[K] V) (x : ℙ K V) :
    (map h.toLinearMap h.injective x).chordalDist x ≤
      2 * ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V) - 1‖ := by
  have h1 := chordalDist_map_self_le h.symm (map h.toLinearMap h.injective x)
  rwa [map_symm_map h x, chordalDist_comm, ContinuousLinearEquiv.symm_symm] at h1

/-- Lipschitz bound for `h : V ≃L[K] V` over an `RCLike` field. -/
theorem chordalDist_map_le (h : V ≃L[K] V) (x y : ℙ K V) :
    (map h.toLinearMap h.injective x).chordalDist (map h.toLinearMap h.injective y) ≤
      lipschitzConst h * x.chordalDist y := by
  rw [lipschitzConst_def]
  exact chordalDist_map_le_of_proj_bound (C₀ := 2) (by norm_num)
    (fun hu hv hv1 ↦ chordalDist_mk_le_norm_sub_of_norm_eq_one (K := K) hu hv hv1) h x y

open scoped Chordal in
/-- Closed-ball transport under `h : V ≃L[K] V` over an `RCLike` field. -/
theorem image_map_closedBall_subset (h : V ≃L[K] V) (x : ℙ K V) (ε : ℝ) :
    map h.toLinearMap h.injective '' Metric.closedBall x ε ⊆
      Metric.closedBall x
        (lipschitzConst h * ε + 2 * ‖(h.symm : V →L[K] V)‖ * ‖(h : V →L[K] V) - 1‖) :=
  image_map_closedBall_subset_of_bounds h x ε (chordalDist_map_self_le h x)
    (fun y ↦ chordalDist_map_le h y x)

open scoped Chordal in
/-- Tubular-neighborhood transport for `W.projectivization` under `h : V ≃L[K] V` (`RCLike`). -/
theorem image_map_thickening_subset (h : V ≃L[K] V) (W : Submodule K V) (ε : ℝ) :
    map h.toLinearMap h.injective '' Metric.thickening ε (W.projectivization : Set (ℙ K V)) ⊆
      Metric.thickening
        (lipschitzConst h * ε + 2 * ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V) - 1‖)
        (W.projectivization : Set (ℙ K V)) :=
  image_map_thickening_subset_of_bounds h _ ε (chordalDist_map_self_le_symm h)
    (chordalDist_map_le h)

/-- Complement transport on `biproximalDomainSubspace W` under `h : V ≃L[K] V` (`RCLike`). -/
theorem image_map_biproximalDomainSubspace_subset (h : V ≃L[K] V) {W : Submodule K V}
    (hW : W ≠ ⊥) (ε : ℝ) :
    map h.toLinearMap h.injective ''
        biproximalDomainSubspace W
          (lipschitzConst h * ε + 2 * ‖(h.symm : V →L[K] V)‖ * ‖(h : V →L[K] V) - 1‖) ⊆
      biproximalDomainSubspace W ε := by
  refine image_map_biproximalDomainSubspace_subset_of_thickening h hW ε ?_
  have h1 := image_map_thickening_subset h.symm W ε
  rwa [lipschitzConst_symm, ContinuousLinearEquiv.symm_symm] at h1

end LinearActionRCLike

/-! ### Linear displacement, Lipschitz, and neighborhood transport (ultrametric spaces) -/

section LinearActionUltrametric

variable {K V : Type*} [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]
  [HasUnitNormScalar K V] [IsUltrametricDist V]

/-- Sharp ultrametric displacement bound: `d_P(h x, x) ≤ ‖h⁻¹‖ * ‖h - 1‖`. -/
theorem chordalDist_map_self_le_of_isUltrametricDist (h : V ≃L[K] V) (x : ℙ K V) :
    (map h.toLinearMap h.injective x).chordalDist x ≤
      ‖(h.symm : V →L[K] V)‖ * ‖(h : V →L[K] V) - 1‖ := by
  simpa only [one_mul] using chordalDist_map_self_le_of_proj_bound (C₀ := 1) zero_le_one
    (fun hu hv hv1 ↦ by
      rw [one_mul]
      exact chordalDist_mk_le_norm_sub_of_norm_eq_one_of_isUltrametricDist hu hv hv1) h x

/-- Sharp ultrametric Lipschitz bound: `d_P(h x, h y) ≤ ‖h‖ * ‖h⁻¹‖ * d_P(x, y)`. -/
theorem chordalDist_map_le_of_isUltrametricDist (h : V ≃L[K] V) (x y : ℙ K V) :
    (map h.toLinearMap h.injective x).chordalDist (map h.toLinearMap h.injective y) ≤
      ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V)‖ * x.chordalDist y := by
  simpa only [one_mul] using chordalDist_map_le_of_proj_bound (C₀ := 1) zero_lt_one
    (fun hu hv hv1 ↦ by
      rw [one_mul]
      exact chordalDist_mk_le_norm_sub_of_norm_eq_one_of_isUltrametricDist hu hv hv1) h x y

private lemma chordalDist_map_le_lipschitzConst_ultra (h : V ≃L[K] V) (x y : ℙ K V) :
    (map h.toLinearMap h.injective x).chordalDist (map h.toLinearMap h.injective y) ≤
      lipschitzConst h * x.chordalDist y := by
  have h0 := chordalDist_map_le_of_isUltrametricDist h x y
  have hnn : 0 ≤ ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V)‖ * x.chordalDist y :=
    mul_nonneg (by positivity) (chordalDist_nonneg x y)
  rw [lipschitzConst_def]; linarith

open scoped Chordal in
/-- Ultrametric closed-ball transport under `h : V ≃L[K] V`. -/
theorem image_map_closedBall_subset_of_isUltrametricDist [ProperSpace K]
    (h : V ≃L[K] V) (x : ℙ K V) (ε : ℝ) :
    map h.toLinearMap h.injective '' Metric.closedBall x ε ⊆
      Metric.closedBall x
        (lipschitzConst h * ε + 2 * ‖(h.symm : V →L[K] V)‖ * ‖(h : V →L[K] V) - 1‖) := by
  refine image_map_closedBall_subset_of_bounds h x ε ?_
    (fun y ↦ chordalDist_map_le_lipschitzConst_ultra h y x)
  have h0 := chordalDist_map_self_le_of_isUltrametricDist h x
  have hnn : 0 ≤ ‖(h.symm : V →L[K] V)‖ * ‖(h : V →L[K] V) - 1‖ := by positivity
  linarith

open scoped Chordal in
/-- Ultrametric tubular-neighborhood transport for `W.projectivization` under `h : V ≃L[K] V`. -/
theorem image_map_thickening_subset_of_isUltrametricDist [ProperSpace K]
    (h : V ≃L[K] V) (W : Submodule K V) (ε : ℝ) :
    map h.toLinearMap h.injective '' Metric.thickening ε (W.projectivization : Set (ℙ K V)) ⊆
      Metric.thickening
        (lipschitzConst h * ε + 2 * ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V) - 1‖)
        (W.projectivization : Set (ℙ K V)) := by
  refine image_map_thickening_subset_of_bounds h _ ε (fun w ↦ ?_)
    (chordalDist_map_le_lipschitzConst_ultra h)
  have h1 := chordalDist_map_self_le_of_isUltrametricDist h.symm (map h.toLinearMap h.injective w)
  rw [map_symm_map h w, chordalDist_comm, ContinuousLinearEquiv.symm_symm] at h1
  have hnn : 0 ≤ ‖(h : V →L[K] V)‖ * ‖(h.symm : V →L[K] V) - 1‖ := by positivity
  linarith

/-- Ultrametric complement transport on `biproximalDomainSubspace W` under `h : V ≃L[K] V`. -/
theorem image_map_biproximalDomainSubspace_subset_of_isUltrametricDist [ProperSpace K]
    (h : V ≃L[K] V) {W : Submodule K V} (hW : W ≠ ⊥) (ε : ℝ) :
    map h.toLinearMap h.injective ''
        biproximalDomainSubspace W
          (lipschitzConst h * ε + 2 * ‖(h.symm : V →L[K] V)‖ * ‖(h : V →L[K] V) - 1‖) ⊆
      biproximalDomainSubspace W ε := by
  refine image_map_biproximalDomainSubspace_subset_of_thickening h hW ε ?_
  have h1 := image_map_thickening_subset_of_isUltrametricDist h.symm W ε
  rwa [lipschitzConst_symm, ContinuousLinearEquiv.symm_symm] at h1

end LinearActionUltrametric

/-! ### Concrete nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma euclidean_basis_norm (i : Fin 2) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp [PiLp.norm_single]

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)`: `d_P([e₀], [e₁]) = √2`. -/
theorem chordalDist_euclidean_basis_zero_one :
    (mk ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)).chordalDist
      (mk ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (by simp)) = Real.sqrt 2 := by
  rw [chordalDist_eq_sInf_unitScalar_of_norm_eq_one (by simp) (by simp)
    (euclidean_basis_norm 0) (euclidean_basis_norm 1)]
  have hset : {r : ℝ | ∃ ζ : ℝ, ‖ζ‖ = 1 ∧
      r = ‖ζ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖} = {Real.sqrt 2} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      rw [PiLp.norm_eq_of_L2]
      have hζ2 : ζ ^ 2 = 1 := by rw [← sq_abs, ← Real.norm_eq_abs, hζ, one_pow]
      simp [Fin.sum_univ_two, hζ2]; norm_num
    · rintro rfl
      refine ⟨1, norm_one, ?_⟩
      rw [PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_two]; norm_num
  rw [hset, csInf_singleton]

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)`: `d_P([e₀], [e₀]) = 0`. -/
theorem chordalDist_euclidean_basis_zero_zero :
    (mk ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)).chordalDist
      (mk ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)) = 0 :=
  chordalDist_self _

open scoped Chordal in
/-- Concrete positive and negative separation witness for `biproximalDomainSubspace` on
`EuclideanSpace ℝ (Fin 2)`: for `W = ℝ ∙ e₀` and threshold `1`, `[e₁]` belongs to
`biproximalDomainSubspace W 1` whereas `[e₀]` does not. -/
theorem exists_mem_and_notMem_biproximalDomainSubspace_real :
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    (∃ x : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), x ∈ biproximalDomainSubspace W 1) ∧
    (∃ y : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), y ∉ biproximalDomainSubspace W 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  have hWne : (W.projectivization : Set (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    ⟨mk ℝ e₀ (by simp [e₀]),
      (Submodule.mk_mem_projectivization_iff W _).mpr (Submodule.mem_span_singleton_self e₀)⟩
  refine ⟨⟨mk ℝ e₁ (by simp [e₁]), ?_⟩, ⟨mk ℝ e₀ (by simp [e₀]), ?_⟩⟩
  · rw [mem_biproximalDomainSubspace_iff, Metric.le_infDist hWne]
    intro z hz
    induction z using Projectivization.ind with | h w hw =>
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.mk_mem_projectivization_iff W hw).mp hz)
    have hmk : mk ℝ (c • e₀) hw = mk ℝ e₀ (by simp [e₀]) :=
      (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨c, rfl⟩
    rw [Chordal.dist_eq_chordalDist, hmk, chordalDist_comm, chordalDist_euclidean_basis_zero_one]
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
    simpa only [Real.sqrt_one] using this
  · rw [mem_biproximalDomainSubspace_iff, not_le]
    have hmem : mk ℝ e₀ (by simp [e₀]) ∈ (W.projectivization : Set _) :=
      (Submodule.mk_mem_projectivization_iff W _).mpr (Submodule.mem_span_singleton_self e₀)
    linarith [Metric.infDist_zero_of_mem hmem]

end Witnesses

end Projectivization
