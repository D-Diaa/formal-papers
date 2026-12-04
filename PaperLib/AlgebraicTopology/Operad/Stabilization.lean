module

public import PaperLib.AlgebraicTopology.Operad.Configuration
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Stabilization Maps on Euclidean Ordered Configuration Spaces

This module develops dimensional stabilization maps on coordinate-free ordered configuration
spaces `Conf_I(ℝ^n) → Conf_I(ℝ^{n+1})` and `Conf_I(ℝ^m) → Conf_I(ℝ^n)` (`m ≤ n`),
their `Σ_I`-equivariance, compatibility with point-forgetting maps and the binary Gauss sphere map
`Conf_2(ℝ^n) → S^{n-1}`, the explicit non-equivariant nullhomotopy of the equatorial sphere
inclusion `S^{n-1} ↪ S^n` and binary configuration stabilization
`Conf_2(ℝ^n) → Conf_2(ℝ^{n+1})`, and the `Σ_2`-equivariant obstruction showing that no
`Σ_2`-equivariant map `Conf_2(ℝ^n) → Conf_2(ℝ^{n+1})` is constant for `n ≥ 1`.

## Main declarations

- `PaperLib.Topology.euclideanEquatorialEmb`, `PaperLib.Topology.euclideanLeEmb`: linear isometric
  equatorial and coordinate-prefix embeddings `ℝ^n →ₗᵢ[ℝ] ℝ^{n+1}` and `ℝ^m →ₗᵢ[ℝ] ℝ^n` (`m ≤ n`).
- `PaperLib.Topology.sphereEquatorialInclusion`, `PaperLib.Topology.sphereNorthPole`,
  `PaperLib.Topology.sphereEquatorialNullhomotopy`,
  `PaperLib.Topology.sphereEquatorialInclusion_homotopic_const`,
  `PaperLib.Topology.sphereEquatorialInclusion_not_antipodal_const`: the equatorial sphere inclusion
  `S^{n-1} ↪ S^n`, its explicit orthogonal trigonometric nullhomotopy to the north pole, and the
  antipodal obstruction to equivariant constancy for `n ≥ 1`.
- `PaperLib.Topology.OrderedConfigurationSpace.stabilize`,
  `PaperLib.Topology.OrderedConfigurationSpace.stabilizeLe`,
  `PaperLib.Topology.OrderedConfigurationSpace.forget`,
  `PaperLib.Topology.OrderedConfigurationSpace.forgetOption`: continuous `Σ_I`-equivariant
  stabilization embeddings and point-forgetting maps with their mutual commutation laws.
- `PaperLib.Topology.OrderedConfigurationSpace.binaryGaussMap_comp_stabilize`,
  `PaperLib.Topology.OrderedConfigurationSpace.stabilize_binary_homotopic_const`,
  `PaperLib.Topology.OrderedConfigurationSpace.not_exists_const_equivariant_binary`,
  `PaperLib.Topology.OrderedConfigurationSpace.not_exists_equivariant_nullhomotopy_binary`:
  compatibility of stabilization with the binary Gauss map, the non-equivariant nullhomotopy of
  `Conf_2(ℝ^n) → Conf_2(ℝ^{n+1})`, and the free-action obstruction to `Σ_2`-equivariant
  constancy and `Σ_2`-equivariant nullhomotopy.
- `PaperLib.Topology.OrderedConfigurationSpace.not_joined_stdBinary_finOne`,
  `PaperLib.Topology.OrderedConfigurationSpace.joined_stabilize_stdBinary_finOne`,
  `PaperLib.Topology.OrderedConfigurationSpace.binaryStabilizationWitness_one`,
  `PaperLib.Topology.OrderedConfigurationSpace.binaryStabilizationWitness_two`,
  `PaperLib.Topology.OrderedConfigurationSpace.binaryStabilizationWitness_three`,
  `PaperLib.Topology.OrderedConfigurationSpace.binaryStabilizationWitness_four`: concrete witnesses
  in dimensions `n = 1, 2, 3, 4`, including `Conf_2(ℝ^1) → Conf_2(ℝ^2)` collapsing two path
  components and `Conf_2(ℝ^3) → Conf_2(ℝ^4)` being non-equivariantly nullhomotopic yet not
  equivariantly nullhomotopic.
-/

public section

namespace PaperLib.Topology
open _root_.Topology ContinuousMap

section EuclideanEmbeddings

/-- Linear isometric equatorial embedding `ℝ^n →ₗᵢ[ℝ] ℝ^{n+1}` appending `0` as the last
coordinate. -/
noncomputable def euclideanEquatorialEmb (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun v := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp v) 0)
  map_add' v w := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c v := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp

/-- Definitional unfolding of `euclideanEquatorialEmb`. -/
lemma euclideanEquatorialEmb_def (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    euclideanEquatorialEmb n v =
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp v) 0) := by rfl

/-- Coordinate evaluation of `euclideanEquatorialEmb n v`. -/
@[simp, grind =] lemma euclideanEquatorialEmb_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) :
    euclideanEquatorialEmb n v i = Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp v) 0 i := by rfl

/-- Evaluating `euclideanEquatorialEmb n v` on the first `n` coordinates recovers `v`. -/
theorem euclideanEquatorialEmb_castSucc (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    euclideanEquatorialEmb n v i.castSucc = v i := by
  rw [euclideanEquatorialEmb_apply, Fin.snoc_castSucc]

/-- The appended last coordinate of `euclideanEquatorialEmb n v` vanishes. -/
theorem euclideanEquatorialEmb_last (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    euclideanEquatorialEmb n v (Fin.last n) = 0 := by
  rw [euclideanEquatorialEmb_apply, Fin.snoc_last]

/-- Every image of `euclideanEquatorialEmb n` is orthogonal to the last standard basis vector. -/
theorem inner_euclideanEquatorialEmb_last (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (euclideanEquatorialEmb n v) (EuclideanSpace.single (Fin.last n) (1 : ℝ)) = 0 := by
  rw [EuclideanSpace.inner_single_right]
  simp

/-- Linear isometric coordinate-prefix embedding `ℝ^m →ₗᵢ[ℝ] ℝ^n` for `m ≤ n`, padding
coordinates `≥ m` with `0`. -/
noncomputable def euclideanLeEmb {m n : ℕ} (h : m ≤ n) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 fun i : Fin n ↦ if hi : (i : ℕ) < m then v ⟨i, hi⟩ else 0
  map_add' v w := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c v := by
    ext i
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine (Finset.sum_of_injOn (Fin.castLE h) (fun _ _ _ _ heq ↦ Fin.castLE_injective h heq)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun i _ hi ↦ ?_) (fun j _ ↦ ?_)).symm
    · have hge : ¬ (i : ℕ) < m :=
        fun hlt ↦ hi ⟨⟨i, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      simp [hge]
    · simp

/-- Definitional unfolding of `euclideanLeEmb`. -/
lemma euclideanLeEmb_def {m n : ℕ} (h : m ≤ n) (v : EuclideanSpace ℝ (Fin m)) :
    euclideanLeEmb h v =
      WithLp.toLp 2 (fun i : Fin n ↦ if hi : (i : ℕ) < m then v ⟨i, hi⟩ else 0) := by rfl

/-- Coordinate evaluation of `euclideanLeEmb h v`. -/
@[simp, grind =] lemma euclideanLeEmb_apply {m n : ℕ} (h : m ≤ n)
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    euclideanLeEmb h v i = if hi : (i : ℕ) < m then v ⟨i, hi⟩ else 0 := by rfl

/-- Evaluating `euclideanLeEmb h v` at an embedded index `Fin.castLE h j` recovers `v j`. -/
theorem euclideanLeEmb_castLE {m n : ℕ} (h : m ≤ n) (v : EuclideanSpace ℝ (Fin m))
    (j : Fin m) :
    euclideanLeEmb h v (Fin.castLE h j) = v j := by simp

/-- Coordinates `i` with `m ≤ i` vanish under `euclideanLeEmb h`. -/
theorem euclideanLeEmb_of_le {m n : ℕ} (h : m ≤ n) (v : EuclideanSpace ℝ (Fin m))
    {i : Fin n} (hi : m ≤ (i : ℕ)) : euclideanLeEmb h v i = 0 := by
  simp [not_lt_of_ge hi]

/-- Reflexivity of `euclideanLeEmb`: the self-embedding `n ≤ n` is the identity isometry. -/
@[simp, grind =] theorem euclideanLeEmb_refl (n : ℕ) :
    euclideanLeEmb (le_refl n) = LinearIsometry.id := by
  ext v i
  simp

/-- Transitivity of `euclideanLeEmb` under `m ≤ n ≤ k`. -/
theorem euclideanLeEmb_trans {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k) :
    (euclideanLeEmb h₂).comp (euclideanLeEmb h₁) = euclideanLeEmb (h₁.trans h₂) := by
  ext v i
  by_cases hi₁ : (i : ℕ) < m
  · have hi₂ : (i : ℕ) < n := hi₁.trans_le h₁
    simp [hi₁, hi₂]
  · by_cases hi₂ : (i : ℕ) < n <;> simp [hi₁, hi₂]

/-- Applying `euclideanLeEmb h₂` after `euclideanLeEmb h₁` agrees with
`euclideanLeEmb (h₁.trans h₂)`. -/
@[simp, grind =] theorem euclideanLeEmb_trans_apply {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k)
    (v : EuclideanSpace ℝ (Fin m)) :
    euclideanLeEmb h₂ (euclideanLeEmb h₁ v) = euclideanLeEmb (h₁.trans h₂) v :=
  congrArg (· v) (euclideanLeEmb_trans h₁ h₂)

/-- The one-step embedding `euclideanLeEmb (Nat.le_succ n)` coincides with
`euclideanEquatorialEmb n`. -/
theorem euclideanLeEmb_succ_eq_equatorial (n : ℕ) :
    euclideanLeEmb (Nat.le_succ n) = euclideanEquatorialEmb n := by
  ext v i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [euclideanEquatorialEmb_last, euclideanLeEmb_of_le (Nat.le_succ n) v (by simp)]
  · rw [euclideanEquatorialEmb_castSucc]
    exact euclideanLeEmb_castLE (Nat.le_succ n) v j

end EuclideanEmbeddings

section EquatorialSphere

/-- Equatorial inclusion `S^{n-1} ↪ S^n` of unit spheres induced by `euclideanEquatorialEmb n`. -/
noncomputable def sphereEquatorialInclusion (n : ℕ) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) where
  toFun x := ⟨euclideanEquatorialEmb n x, by
    rw [mem_sphere_zero_iff_norm, LinearIsometry.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.2⟩
  continuous_toFun :=
    Continuous.subtype_mk ((euclideanEquatorialEmb n).continuous.comp continuous_subtype_val) _

/-- Definitional unfolding of `sphereEquatorialInclusion`. -/
lemma sphereEquatorialInclusion_def (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (sphereEquatorialInclusion n x : EuclideanSpace ℝ (Fin (n + 1))) =
      euclideanEquatorialEmb n x := by rfl

/-- Underlying Euclidean vector of `sphereEquatorialInclusion n x`. -/
@[simp, grind =] lemma sphereEquatorialInclusion_coe (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (sphereEquatorialInclusion n x : EuclideanSpace ℝ (Fin (n + 1))) =
      euclideanEquatorialEmb n x := by rfl

/-- The equatorial sphere inclusion `sphereEquatorialInclusion n` is a topological embedding. -/
theorem isEmbedding_sphereEquatorialInclusion (n : ℕ) :
    IsEmbedding (sphereEquatorialInclusion n) :=
  IsEmbedding.of_comp (sphereEquatorialInclusion n).continuous continuous_subtype_val
    ((euclideanEquatorialEmb n).isometry.isEmbedding.comp IsEmbedding.subtypeVal)

/-- `sphereEquatorialInclusion n` is antipodally equivariant. -/
@[simp, grind =] theorem sphereEquatorialInclusion_neg (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereEquatorialInclusion n (-x) = -sphereEquatorialInclusion n x :=
  Subtype.ext (by simp [coe_neg_sphere])

/-- North pole `(0, …, 0, 1) ∈ S^n` given by the last standard basis vector in `ℝ^{n+1}`. -/
noncomputable def sphereNorthPole (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single (Fin.last n) 1, by
    rw [mem_sphere_zero_iff_norm]
    simp [PiLp.norm_single]⟩

/-- Underlying Euclidean vector of `sphereNorthPole n`. -/
@[simp, grind =] lemma sphereNorthPole_coe (n : ℕ) :
    (sphereNorthPole n : EuclideanSpace ℝ (Fin (n + 1))) =
      EuclideanSpace.single (Fin.last n) 1 := by rfl

/-- The unit sphere `S^n` in `ℝ^{n+1}` is nonempty, witnessed by `sphereNorthPole n`. -/
local instance instNonemptySphereSucc (n : ℕ) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨sphereNorthPole n⟩

private lemma nonempty_sphere_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  exact inferInstance

private lemma equatorial_ortho_northPole_norm (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (θ : ℝ) :
    ‖Real.cos θ • euclideanEquatorialEmb n (x : EuclideanSpace ℝ (Fin n)) +
      Real.sin θ • (sphereNorthPole n : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
  have hinner :
      inner ℝ (Real.cos θ • euclideanEquatorialEmb n (x : EuclideanSpace ℝ (Fin n)))
        (Real.sin θ • (sphereNorthPole n : EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by
    rw [inner_smul_left, inner_smul_right, sphereNorthPole_coe,
      inner_euclideanEquatorialEmb_last]
    simp
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    norm_add_sq_real, hinner,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    LinearIsometry.norm_map, mem_sphere_zero_iff_norm.mp x.2,
    mem_sphere_zero_iff_norm.mp (sphereNorthPole n).2]
  simp [Real.cos_sq_add_sin_sq]

/-- Explicit orthogonal trigonometric nullhomotopy
`H(t, x) = cos(π t / 2) ι(x) + sin(π t / 2) e_last` contracting `sphereEquatorialInclusion n`
to `sphereNorthPole n` inside `S^n`. -/
noncomputable def sphereEquatorialNullhomotopy (n : ℕ) :
    ContinuousMap.Homotopy (sphereEquatorialInclusion n)
      (ContinuousMap.const _ (sphereNorthPole n)) where
  toFun tx :=
    ⟨Real.cos (Real.pi * (tx.1 : ℝ) / 2) •
        euclideanEquatorialEmb n (tx.2 : EuclideanSpace ℝ (Fin n)) +
      Real.sin (Real.pi * (tx.1 : ℝ) / 2) •
        (sphereNorthPole n : EuclideanSpace ℝ (Fin (n + 1))), by
      rw [mem_sphere_zero_iff_norm]
      exact equatorial_ortho_northPole_norm n tx.2 _⟩
  continuous_toFun := by
    have hθ : Continuous
        (fun tx : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          Real.pi * (tx.1 : ℝ) / 2) :=
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).div_const 2
    exact Continuous.subtype_mk
      (((Real.continuous_cos.comp hθ).smul
          ((euclideanEquatorialEmb n).continuous.comp
            (continuous_subtype_val.comp continuous_snd))).add
        ((Real.continuous_sin.comp hθ).smul continuous_const)) _
  map_zero_left x := Subtype.ext (by simp)
  map_one_left x := Subtype.ext (by simp)

/-- Underlying Euclidean vector of `sphereEquatorialNullhomotopy n (t, x)`. -/
@[simp, grind =] lemma sphereEquatorialNullhomotopy_coe (n : ℕ) (t : unitInterval)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (sphereEquatorialNullhomotopy n (t, x) : EuclideanSpace ℝ (Fin (n + 1))) =
      Real.cos (Real.pi * (t : ℝ) / 2) •
          euclideanEquatorialEmb n (x : EuclideanSpace ℝ (Fin n)) +
        Real.sin (Real.pi * (t : ℝ) / 2) •
          (sphereNorthPole n : EuclideanSpace ℝ (Fin (n + 1))) := by rfl

/-- The equatorial sphere inclusion `S^{n-1} ↪ S^n` is non-equivariantly nullhomotopic. -/
theorem sphereEquatorialInclusion_homotopic_const (n : ℕ) :
    ContinuousMap.Homotopic (sphereEquatorialInclusion n)
      (ContinuousMap.const _ (sphereNorthPole n)) :=
  ⟨sphereEquatorialNullhomotopy n⟩

/-- The antipodal involution `x ↦ -x` on any unit sphere `S(E)` is fixed-point-free. -/
theorem antipodal_sphere_ne_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Metric.sphere (0 : E) 1) : -x ≠ x := by
  intro h
  have hcoe : -(x : E) = (x : E) := by simpa [coe_neg_sphere] using congrArg Subtype.val h
  have h2 : (2 : ℝ) • (x : E) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hcoe.symm
  have hx0 : (x : E) = 0 := (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp h2
  have hnorm : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  rw [hx0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- No antipodal-equivariant map `S(E) → S(F)` from a nonempty unit sphere can be constant. -/
theorem not_exists_const_antipodal_sphere {E F : Type*}
    [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nonempty (Metric.sphere (0 : E) 1)]
    (f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : F) 1)
    (hf : ∀ x, f (-x) = -f x) (y : Metric.sphere (0 : F) 1) :
    f ≠ fun _ ↦ y := by
  intro hconst
  obtain ⟨x⟩ := ‹Nonempty (Metric.sphere (0 : E) 1)›
  have h1 : f (-x) = y := congrFun hconst (-x)
  have h2 : f x = y := congrFun hconst x
  have hy : -y = y := by
    nth_rw 1 [← h2]
    rw [← hf x, h1]
  exact antipodal_sphere_ne_self y hy

/-- For `n ≥ 1`, no antipodal-equivariant continuous map `S^{n-1} → S^n` is constant. -/
theorem sphereEquatorialInclusion_not_antipodal_const {n : ℕ} (hn : 1 ≤ n)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hf : ∀ x, f (-x) = -f x)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    f ≠ ContinuousMap.const _ y := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    nonempty_sphere_of_one_le hn
  intro h
  exact not_exists_const_antipodal_sphere f hf y (congrArg DFunLike.coe h)

/-- In particular, for `n ≥ 1`, `sphereEquatorialInclusion n` is not a constant map. -/
theorem sphereEquatorialInclusion_not_const {n : ℕ} (hn : 1 ≤ n)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereEquatorialInclusion n ≠ ContinuousMap.const _ y :=
  sphereEquatorialInclusion_not_antipodal_const hn (sphereEquatorialInclusion n)
    (sphereEquatorialInclusion_neg n) y

end EquatorialSphere

namespace OrderedConfigurationSpace

section StabilizationMaps

/-- Pushforward of configurations along a topological embedding commutes with contravariant index
reindexing. -/
theorem mapOfEmbedding_reindex {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) {I I' : Type*} (e : I' ≃ I)
    (p : OrderedConfigurationSpace X I) :
    mapOfEmbedding hf (p.reindex e) = (mapOfEmbedding hf p).reindex e := by
  ext i'
  simp

/-- Pushforward of configurations along a topological embedding commutes with index restriction. -/
theorem mapOfEmbedding_restrict {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) {I J : Type*} (j : J ↪ I)
    (p : OrderedConfigurationSpace X I) :
    mapOfEmbedding hf (restrict j p) = restrict j (mapOfEmbedding hf p) := by
  ext k
  simp

/-- Naturality of `OrderedConfigurationSpace.restrict` along a commuting square of embeddings and
bijections. -/
theorem restrict_reindex_comm {X : Type*} [TopologicalSpace X] {I I' J J' : Type*}
    (j : J ↪ I) (j' : J' ↪ I') (eI : I' ≃ I) (eJ : J' ≃ J)
    (hcomm : ∀ x, eI (j' x) = j (eJ x)) (p : OrderedConfigurationSpace X I) :
    restrict j' (p.reindex eI) = (restrict j p).reindex eJ := by
  ext x
  simp [hcomm x]

/-- Freeness of the `(Equiv.Perm I)ᵐᵒᵖ` scalar action on `OrderedConfigurationSpace X I`. -/
@[simp] theorem smul_eq_self_iff {X I : Type*} (g : (Equiv.Perm I)ᵐᵒᵖ)
    (p : OrderedConfigurationSpace X I) :
    g • p = p ↔ g = 1 := by
  rw [smul_def, reindex_eq_self_iff]
  exact ⟨fun h ↦ MulOpposite.unop_injective h, fun h ↦ congrArg MulOpposite.unop h⟩

/-- Dimensional stabilization map `Conf_I(ℝ^n) → Conf_I(ℝ^{n+1})` induced by
`euclideanEquatorialEmb n`. -/
noncomputable def stabilize (n : ℕ) (I : Type*) :
    C(OrderedConfigurationSpace (EuclideanSpace ℝ (Fin n)) I,
      OrderedConfigurationSpace (EuclideanSpace ℝ (Fin (n + 1))) I) :=
  mapOfEmbedding (euclideanEquatorialEmb n).isometry.isEmbedding

/-- Definitional unfolding of `OrderedConfigurationSpace.stabilize`. -/
lemma stabilize_def (n : ℕ) (I : Type*) :
    stabilize n I = mapOfEmbedding (euclideanEquatorialEmb n).isometry.isEmbedding := by rfl

/-- Pointwise evaluation of `stabilize n I p` at an index `i : I`. -/
@[simp, grind =] lemma stabilize_apply (n : ℕ) {I : Type*}
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin n)) I) (i : I) :
    stabilize n I p i = euclideanEquatorialEmb n (p i) := by
  simp [stabilize]

/-- Dimensional stabilization `stabilize n I` is a topological embedding. -/
theorem isEmbedding_stabilize (n : ℕ) (I : Type*) : IsEmbedding (stabilize n I) :=
  isEmbedding_mapOfEmbedding (euclideanEquatorialEmb n).isometry.isEmbedding

/-- Dimensional stabilization `stabilize` commutes with contravariant index reindexing
(`Σ_I`-equivariance). -/
theorem stabilize_reindex (n : ℕ) {I I' : Type*} (e : I' ≃ I)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin n)) I) :
    stabilize n I' (p.reindex e) = (stabilize n I p).reindex e :=
  mapOfEmbedding_reindex _ e p

/-- Dimensional stabilization `stabilize n I` is `(Equiv.Perm I)ᵐᵒᵖ`-equivariant. -/
theorem stabilize_smul (n : ℕ) {I : Type*} (g : (Equiv.Perm I)ᵐᵒᵖ)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin n)) I) :
    stabilize n I (g • p) = g • stabilize n I p :=
  stabilize_reindex n g.unop p

/-- General dimensional stabilization map `Conf_I(ℝ^m) → Conf_I(ℝ^n)` (`m ≤ n`) induced by
`euclideanLeEmb h`. -/
noncomputable def stabilizeLe {m n : ℕ} (h : m ≤ n) (I : Type*) :
    C(OrderedConfigurationSpace (EuclideanSpace ℝ (Fin m)) I,
      OrderedConfigurationSpace (EuclideanSpace ℝ (Fin n)) I) :=
  mapOfEmbedding (euclideanLeEmb h).isometry.isEmbedding

/-- Definitional unfolding of `OrderedConfigurationSpace.stabilizeLe`. -/
lemma stabilizeLe_def {m n : ℕ} (h : m ≤ n) (I : Type*) :
    stabilizeLe h I = mapOfEmbedding (euclideanLeEmb h).isometry.isEmbedding := by rfl

/-- Pointwise evaluation of `stabilizeLe h I p` at an index `i : I`. -/
@[simp, grind =] lemma stabilizeLe_apply {m n : ℕ} (h : m ≤ n) {I : Type*}
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin m)) I) (i : I) :
    stabilizeLe h I p i = euclideanLeEmb h (p i) := by
  simp [stabilizeLe]

/-- General stabilization `stabilizeLe h I` is a topological embedding. -/
theorem isEmbedding_stabilizeLe {m n : ℕ} (h : m ≤ n) (I : Type*) :
    IsEmbedding (stabilizeLe h I) :=
  isEmbedding_mapOfEmbedding (euclideanLeEmb h).isometry.isEmbedding

/-- General stabilization `stabilizeLe` commutes with contravariant index reindexing. -/
theorem stabilizeLe_reindex {m n : ℕ} (h : m ≤ n) {I I' : Type*} (e : I' ≃ I)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin m)) I) :
    stabilizeLe h I' (p.reindex e) = (stabilizeLe h I p).reindex e :=
  mapOfEmbedding_reindex _ e p

/-- General stabilization `stabilizeLe h I` is `(Equiv.Perm I)ᵐᵒᵖ`-equivariant. -/
theorem stabilizeLe_smul {m n : ℕ} (h : m ≤ n) {I : Type*} (g : (Equiv.Perm I)ᵐᵒᵖ)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin m)) I) :
    stabilizeLe h I (g • p) = g • stabilizeLe h I p :=
  stabilizeLe_reindex h g.unop p

/-- Reflexivity of `stabilizeLe`: `stabilizeLe (le_refl n) I` is the identity map. -/
@[simp, grind =] theorem stabilizeLe_refl (n : ℕ) (I : Type*) :
    stabilizeLe (le_refl n) I = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun p ↦ OrderedConfigurationSpace.ext fun i ↦ ?_
  simp

/-- Pointwise reflexivity of `stabilizeLe`. -/
theorem stabilizeLe_refl_apply (n : ℕ) {I : Type*}
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin n)) I) :
    stabilizeLe (le_refl n) I p = p := by simp

/-- Transitivity of `stabilizeLe` under `m ≤ n ≤ k`. -/
theorem stabilizeLe_comp {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k) (I : Type*) :
    (stabilizeLe h₂ I).comp (stabilizeLe h₁ I) = stabilizeLe (h₁.trans h₂) I := by
  refine ContinuousMap.ext fun p ↦ OrderedConfigurationSpace.ext fun i ↦ ?_
  simp

/-- One-step `stabilizeLe (Nat.le_succ n) I` coincides with `stabilize n I`. -/
theorem stabilizeLe_succ (n : ℕ) (I : Type*) :
    stabilizeLe (Nat.le_succ n) I = stabilize n I := by
  refine ContinuousMap.ext fun p ↦ OrderedConfigurationSpace.ext fun i ↦ ?_
  simp [euclideanLeEmb_succ_eq_equatorial]

/-- Point-forgetting map `Conf_{k+1}(X) → Conf_k(X)` dropping the last point `Fin.last k`. -/
def forget (X : Type*) [TopologicalSpace X] (k : ℕ) :
    C(OrderedConfigurationSpace X (Fin (k + 1)), OrderedConfigurationSpace X (Fin k)) :=
  restrict ⟨Fin.castSucc, Fin.castSucc_injective k⟩

/-- Definitional unfolding of `OrderedConfigurationSpace.forget`. -/
lemma forget_def (X : Type*) [TopologicalSpace X] (k : ℕ) :
    forget X k = restrict ⟨Fin.castSucc, Fin.castSucc_injective k⟩ := by rfl

/-- Pointwise evaluation of `forget X k p` at `i : Fin k`. -/
@[simp, grind =] lemma forget_apply {X : Type*} [TopologicalSpace X] {k : ℕ}
    (p : OrderedConfigurationSpace X (Fin (k + 1))) (i : Fin k) :
    forget X k p i = p i.castSucc := by
  simp [forget]

/-- `Σ_k`-equivariance of `forget X k` with respect to extending a permutation `g : Perm (Fin k)`
by fixing `Fin.last k`. -/
theorem forget_reindex_viaEmbedding {X : Type*} [TopologicalSpace X] {k : ℕ}
    (g : Equiv.Perm (Fin k)) (p : OrderedConfigurationSpace X (Fin (k + 1))) :
    forget X k (p.reindex (g.viaEmbedding ⟨Fin.castSucc, Fin.castSucc_injective k⟩)) =
      (forget X k p).reindex g :=
  restrict_reindex_comm ⟨Fin.castSucc, Fin.castSucc_injective k⟩
    ⟨Fin.castSucc, Fin.castSucc_injective k⟩
    (g.viaEmbedding ⟨Fin.castSucc, Fin.castSucc_injective k⟩) g
    (fun i ↦ Equiv.Perm.viaEmbedding_apply g ⟨Fin.castSucc, Fin.castSucc_injective k⟩ i) p

/-- Dimensional stabilization `stabilize n` commutes with forgetting the last point `forget`. -/
theorem stabilize_comp_forget (n k : ℕ) :
    (stabilize n (Fin k)).comp (forget _ k) = (forget _ k).comp (stabilize n (Fin (k + 1))) := by
  refine ContinuousMap.ext fun p ↦ OrderedConfigurationSpace.ext fun i ↦ ?_
  simp

/-- General dimensional stabilization `stabilizeLe h` commutes with forgetting the last point. -/
theorem stabilizeLe_comp_forget {m n : ℕ} (h : m ≤ n) (k : ℕ) :
    (stabilizeLe h (Fin k)).comp (forget _ k) =
      (forget _ k).comp (stabilizeLe h (Fin (k + 1))) := by
  refine ContinuousMap.ext fun p ↦ OrderedConfigurationSpace.ext fun i ↦ ?_
  simp

/-- Coordinate-free point-forgetting map `Conf_{Option I}(X) → Conf_I(X)` dropping `none`. -/
def forgetOption (X : Type*) [TopologicalSpace X] (I : Type*) :
    C(OrderedConfigurationSpace X (Option I), OrderedConfigurationSpace X I) :=
  restrict ⟨some, Option.some_injective I⟩

/-- Definitional unfolding of `OrderedConfigurationSpace.forgetOption`. -/
lemma forgetOption_def (X : Type*) [TopologicalSpace X] (I : Type*) :
    forgetOption X I = restrict ⟨some, Option.some_injective I⟩ := by rfl

/-- Pointwise evaluation of `forgetOption X I p` at `i : I`. -/
@[simp, grind =] lemma forgetOption_apply {X : Type*} [TopologicalSpace X] {I : Type*}
    (p : OrderedConfigurationSpace X (Option I)) (i : I) :
    forgetOption X I p i = p (some i) := by
  simp [forgetOption]

/-- Contravariant `Σ_I`-equivariance of `forgetOption` along `Equiv.optionCongr e`. -/
theorem forgetOption_reindex {X : Type*} [TopologicalSpace X] {I I' : Type*} (e : I' ≃ I)
    (p : OrderedConfigurationSpace X (Option I)) :
    forgetOption X I' (p.reindex (Equiv.optionCongr e)) = (forgetOption X I p).reindex e :=
  restrict_reindex_comm ⟨some, Option.some_injective I⟩ ⟨some, Option.some_injective I'⟩
    (Equiv.optionCongr e) e (fun _ ↦ rfl) p

/-- Dimensional stabilization `stabilize n` commutes with `forgetOption`. -/
theorem stabilize_comp_forgetOption (n : ℕ) (I : Type*) :
    (stabilize n I).comp (forgetOption _ I) =
      (forgetOption _ I).comp (stabilize n (Option I)) := by
  refine ContinuousMap.ext fun p ↦ OrderedConfigurationSpace.ext fun i ↦ ?_
  simp

end StabilizationMaps

section BinaryGaussAndObstruction

private lemma normalize_linearIsometry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗᵢ[ℝ] F) (v : E) :
    NormedSpace.normalize (L v) = L (NormedSpace.normalize v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    refine smul_right_injective F hnorm ?_
    calc
      ‖v‖ • NormedSpace.normalize (L v) = ‖L v‖ • NormedSpace.normalize (L v) := by
        rw [L.norm_map]
      _ = L v := NormedSpace.norm_smul_normalize (L v)
      _ = L (‖v‖ • NormedSpace.normalize v) := by rw [NormedSpace.norm_smul_normalize v]
      _ = ‖v‖ • L (NormedSpace.normalize v) := map_smul L ‖v‖ _

/-- Pointwise compatibility of the binary Gauss map with dimensional stabilization:
`binaryGaussMap (stabilize n (Fin 2) p) = sphereEquatorialInclusion n (binaryGaussMap p)`. -/
theorem binaryGaussMap_stabilize (n : ℕ)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin n)) (Fin 2)) :
    binaryGaussMap (stabilize n (Fin 2) p) = sphereEquatorialInclusion n (binaryGaussMap p) := by
  refine Subtype.ext ?_
  simp only [binaryGaussMap_coe, stabilize_apply, sphereEquatorialInclusion_coe, ← map_sub]
  exact normalize_linearIsometry (euclideanEquatorialEmb n) (p 1 - p 0)

/-- Functorial compatibility of `binaryGaussMap` with `stabilize n (Fin 2)` as continuous maps. -/
theorem binaryGaussMap_comp_stabilize (n : ℕ) :
    (binaryGaussMap (E := EuclideanSpace ℝ (Fin (n + 1)))).comp (stabilize n (Fin 2)) =
      (sphereEquatorialInclusion n).comp (binaryGaussMap (E := EuclideanSpace ℝ (Fin n))) :=
  ContinuousMap.ext (binaryGaussMap_stabilize n)

private lemma binaryRetractDiff_eq' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (p : OrderedConfigurationSpace E (Fin 2)) :
    ((1 - t) • p 1 + t • ((2 : ℝ)⁻¹ • NormedSpace.normalize (p 1 - p 0))) -
      ((1 - t) • p 0 + t • -((2 : ℝ)⁻¹ • NormedSpace.normalize (p 1 - p 0))) =
      ((1 - t) * ‖p 1 - p 0‖ + t) • NormedSpace.normalize (p 1 - p 0) := by
  set u := NormedSpace.normalize (p 1 - p 0)
  have h1 : (1 - t) • (p 1 - p 0) = ((1 - t) * ‖p 1 - p 0‖) • u := by
    nth_rw 1 [(NormedSpace.norm_smul_normalize (p 1 - p 0)).symm]
    exact (mul_smul (1 - t) ‖p 1 - p 0‖ u).symm
  have h2 : t • ((2 : ℝ)⁻¹ • u) - t • -((2 : ℝ)⁻¹ • u) = t • u := by
    rw [smul_neg, sub_neg_eq_add, ← smul_add, ← add_smul]
    norm_num
  rw [add_sub_add_comm, ← smul_sub, h1, h2, ← add_smul]

private lemma binaryGaussSection_comp_binaryGaussMap_homotopic (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousMap.Homotopic (ContinuousMap.id (OrderedConfigurationSpace E (Fin 2)))
      (binaryGaussSection.comp (binaryGaussMap (E := E))) :=
  ⟨{
    toFun := fun tp ↦ ⟨fun i ↦
      (1 - (tp.1 : ℝ)) • tp.2 i +
        (tp.1 : ℝ) • binaryGaussSection (binaryGaussMap tp.2) i, by
      intro i j hij
      have hn : 0 < ‖tp.2 1 - tp.2 0‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (tp.2.apply_ne (by decide)))
      have hpos : 0 < (1 - (tp.1 : ℝ)) * ‖tp.2 1 - tp.2 0‖ + (tp.1 : ℝ) := by
        by_cases h0 : (tp.1 : ℝ) = 0
        · rw [h0]; simpa using hn
        · linarith [mul_nonneg (sub_nonneg.mpr tp.1.2.2) hn.le,
            lt_of_le_of_ne tp.1.2.1 (Ne.symm h0)]
      have hne01 : ((1 - (tp.1 : ℝ)) • tp.2 1 +
            (tp.1 : ℝ) • binaryGaussSection (binaryGaussMap tp.2) 1) -
          ((1 - (tp.1 : ℝ)) • tp.2 0 +
            (tp.1 : ℝ) • binaryGaussSection (binaryGaussMap tp.2) 0) ≠ 0 := by
        rw [binaryGaussSection_apply_one, binaryGaussSection_apply_zero, binaryGaussMap_coe,
          binaryRetractDiff_eq']
        exact smul_ne_zero hpos.ne' ((NormedSpace.normalize_eq_zero_iff _).not.mpr
          (sub_ne_zero.mpr (tp.2.apply_ne (by decide))))
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (hne01 (sub_eq_zero.mpr hij.symm))
      · exact False.elim (hne01 (sub_eq_zero.mpr hij))
      · rfl⟩
    continuous_toFun := continuous_iff.mpr fun i ↦ by
      have hc_t : Continuous (fun tp : unitInterval × OrderedConfigurationSpace E (Fin 2) ↦
          (tp.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub hc_t).smul ((continuous_eval i).comp continuous_snd)).add
        (hc_t.smul ((continuous_eval i).comp (binaryGaussSection.continuous.comp
          (binaryGaussMap.continuous.comp continuous_snd))))
    map_zero_left := fun p ↦ OrderedConfigurationSpace.ext fun i ↦ by dsimp only; simp
    map_one_left := fun p ↦ OrderedConfigurationSpace.ext fun i ↦ by dsimp only; simp }⟩

/-- Non-equivariant nullhomotopy of binary configuration stabilization
`Conf_2(ℝ^n) → Conf_2(ℝ^{n+1})` onto `binaryGaussSection (sphereNorthPole n)`. -/
theorem stabilize_binary_homotopic_const (n : ℕ) :
    ContinuousMap.Homotopic (stabilize n (Fin 2))
      (ContinuousMap.const _ (binaryGaussSection (sphereNorthPole n))) := by
  have h1 : ContinuousMap.Homotopic (stabilize n (Fin 2))
      ((binaryGaussSection.comp binaryGaussMap).comp (stabilize n (Fin 2))) :=
    (ContinuousMap.Homotopic.refl (stabilize n (Fin 2))).trans
      ((binaryGaussSection_comp_binaryGaussMap_homotopic (EuclideanSpace ℝ (Fin (n + 1)))).comp
        (ContinuousMap.Homotopic.refl (stabilize n (Fin 2))))
  have h2 :
      ((binaryGaussSection (E := EuclideanSpace ℝ (Fin (n + 1)))).comp binaryGaussMap).comp
          (stabilize n (Fin 2)) =
        binaryGaussSection.comp ((sphereEquatorialInclusion n).comp
          (binaryGaussMap (E := EuclideanSpace ℝ (Fin n)))) := by
    rw [ContinuousMap.comp_assoc, binaryGaussMap_comp_stabilize]
  have h3 : ContinuousMap.Homotopic
      (binaryGaussSection.comp
        ((sphereEquatorialInclusion n).comp (binaryGaussMap (E := EuclideanSpace ℝ (Fin n)))))
      (binaryGaussSection.comp
        ((ContinuousMap.const _ (sphereNorthPole n)).comp
          (binaryGaussMap (E := EuclideanSpace ℝ (Fin n))))) :=
    (ContinuousMap.Homotopic.refl binaryGaussSection).comp
      ((sphereEquatorialInclusion_homotopic_const n).comp
        (ContinuousMap.Homotopic.refl (binaryGaussMap (E := EuclideanSpace ℝ (Fin n)))))
  rw [h2] at h1
  refine h1.trans ?_
  simpa only [ContinuousMap.comp_assoc, ContinuousMap.const_comp, ContinuousMap.comp_const] using h3

/-- Any strict dimension increase `m < n` makes `stabilizeLe h.le (Fin 2)` non-equivariantly
nullhomotopic. -/
theorem stabilizeLe_binary_homotopic_const {m n : ℕ} (h : m < n) :
    ∃ p₀ : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin n)) (Fin 2),
      ContinuousMap.Homotopic (stabilizeLe h.le (Fin 2)) (ContinuousMap.const _ p₀) := by
  have hfac : stabilizeLe h.le (Fin 2) =
      (stabilizeLe h (Fin 2)).comp (stabilize m (Fin 2)) := by
    rw [← stabilizeLe_succ m (Fin 2), stabilizeLe_comp]
  rw [hfac]
  refine ⟨stabilizeLe h (Fin 2) (binaryGaussSection (sphereNorthPole m)), ?_⟩
  simpa only [ContinuousMap.comp_const] using
    (ContinuousMap.Homotopic.refl (stabilizeLe h (Fin 2))).comp
      (stabilize_binary_homotopic_const m)

/-- Any nontrivial topological space `X` admits a binary ordered configuration. -/
theorem nonempty_of_nontrivial_finTwo (X : Type*) [Nontrivial X] :
    Nonempty (OrderedConfigurationSpace X (Fin 2)) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact ⟨⟨fun i ↦ if i = 0 then x else y, fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hxy (by simpa using hij))
    · exact False.elim (hxy (by simpa using hij.symm))
    · rfl⟩⟩

/-- For `n ≥ 1`, `Conf_2(ℝ^n)` is nonempty. -/
theorem nonempty_euclidean_finTwo {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (OrderedConfigurationSpace (EuclideanSpace ℝ (Fin n)) (Fin 2)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    exact ⟨⟨0, EuclideanSpace.single (Fin.last k) 1, fun h ↦ by
      have hval := congrArg (· (Fin.last k)) h
      simp at hval⟩⟩
  exact nonempty_of_nontrivial_finTwo _

/-- Free-action obstruction: for `n ≥ 1`, no `Σ_2`-equivariant map
`Conf_2(ℝ^n) → Conf_2(ℝ^{n+1})` can be constant. -/
theorem not_exists_const_equivariant_binary {n : ℕ} (hn : 1 ≤ n)
    (f : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin n)) (Fin 2) →
      OrderedConfigurationSpace (EuclideanSpace ℝ (Fin (n + 1))) (Fin 2))
    (hf : ∀ (g : Equiv.Perm (Fin 2))
      (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin n)) (Fin 2)),
      f (p.reindex g) = (f p).reindex g)
    (q₀ : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin (n + 1))) (Fin 2)) :
    f ≠ fun _ ↦ q₀ := by
  intro hconst
  obtain ⟨p⟩ := nonempty_euclidean_finTwo hn
  have h1 : f (p.reindex (Equiv.swap (0 : Fin 2) 1)) = q₀ :=
    congrFun hconst (p.reindex (Equiv.swap (0 : Fin 2) 1))
  have h2 : f p = q₀ := congrFun hconst p
  have hswap : q₀.reindex (Equiv.swap (0 : Fin 2) 1) = q₀ := by
    nth_rw 1 [← h2]
    rw [← hf (Equiv.swap (0 : Fin 2) 1) p, h1]
  have htriv : Equiv.swap (0 : Fin 2) 1 = 1 := (reindex_eq_self_iff _ q₀).mp hswap
  exact absurd (congrArg (· (0 : Fin 2)) htriv) (by decide)

/-- For `n ≥ 1`, no homotopy from `stabilize n (Fin 2)` to a constant configuration can be
`Σ_2`-equivariant at all times `t ∈ [0, 1]`. -/
theorem not_exists_equivariant_nullhomotopy_binary {n : ℕ} (hn : 1 ≤ n)
    (H : ContinuousMap.Homotopy (stabilize n (Fin 2))
      (ContinuousMap.const _ (binaryGaussSection (sphereNorthPole n)))) :
    ¬ ∀ (t : unitInterval) (g : Equiv.Perm (Fin 2))
      (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin n)) (Fin 2)),
      H (t, p.reindex g) = (H (t, p)).reindex g := by
  intro heq
  refine not_exists_const_equivariant_binary hn (fun p ↦ H (1, p)) (heq 1)
    (binaryGaussSection (sphereNorthPole n)) ?_
  funext p
  exact H.apply_one p

end BinaryGaussAndObstruction

section Witnesses

/-- Standard explicit binary configuration `(0, e_0) ∈ Conf_2(ℝ^n)` for `n ≥ 1`. -/
noncomputable def stdBinaryEuclideanConfig {n : ℕ} (hn : 1 ≤ n) :
    OrderedConfigurationSpace (EuclideanSpace ℝ (Fin n)) (Fin 2) where
  toFun i := if i = 0 then 0 else EuclideanSpace.single ⟨0, hn⟩ 1
  injective' i j hij := by
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrArg (· ⟨0, hn⟩) hij
      simp at h0
    · have h0 := congrArg (· ⟨0, hn⟩) hij
      simp at h0
    · rfl

/-- In `Conf_2(ℝ^1)`, the two configurations `(0, e_0)` and `(e_0, 0)` lie in distinct path
components. -/
theorem not_joined_stdBinary_finOne :
    ¬ Joined (stdBinaryEuclideanConfig (n := 1) le_rfl)
      ((stdBinaryEuclideanConfig (n := 1) le_rfl).reindex (Equiv.swap 0 1)) := by
  intro ⟨γ⟩
  set f : unitInterval → ℝ :=
    fun t ↦ (binaryGaussMap (γ t) : EuclideanSpace ℝ (Fin 1)) 0
  have hf_cont : Continuous f :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      (continuous_subtype_val.comp (binaryGaussMap.continuous.comp γ.continuous))
  have hf_sq : ∀ t : unitInterval, f t ^ 2 = 1 := fun t ↦ by
    have hnorm := EuclideanSpace.real_norm_sq_eq
      (binaryGaussMap (γ t) : EuclideanSpace ℝ (Fin 1))
    rw [mem_sphere_zero_iff_norm.mp (binaryGaussMap (γ t)).2, one_pow,
      Fin.sum_univ_one] at hnorm
    exact hnorm.symm
  have hf_mem : Set.range f ⊆ ({-1, 1} : Set ℝ) := by
    rintro _ ⟨t, rfl⟩
    have hsq : f t = 1 ∨ f t = -1 := sq_eq_one_iff.mp (hf_sq t)
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm] using hsq
  have hf0 : f 0 = 1 := by
    dsimp [f]
    rw [γ.source, binaryGaussMap_coe]
    have hsub : stdBinaryEuclideanConfig (n := 1) le_rfl 1 -
        stdBinaryEuclideanConfig (n := 1) le_rfl 0 = EuclideanSpace.single 0 1 := by
      ext j
      fin_cases j
      simp [stdBinaryEuclideanConfig]
    rw [hsub, NormedSpace.normalize_eq_self_of_norm_eq_one (by simp [PiLp.norm_single])]
    simp
  have hf1 : f 1 = -1 := by
    dsimp [f]
    rw [γ.target, binaryGaussMap_swap]
    have h0 : (binaryGaussMap (stdBinaryEuclideanConfig (n := 1) le_rfl) :
        EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
      simpa [f, γ.source] using hf0
    simp only [PiLp.neg_apply, h0]
  have hconn : IsConnected (Set.range f) := isConnected_range hf_cont
  have h1mem : (1 : ℝ) ∈ Set.range f := ⟨0, hf0⟩
  have hm1mem : (-1 : ℝ) ∈ Set.range f := ⟨1, hf1⟩
  have heq : Set.range f = ({-1, 1} : Set ℝ) := by
    refine Set.Subset.antisymm hf_mem ?_
    rintro x (rfl | rfl) <;> assumption
  rw [heq] at hconn
  have hnot : ¬ IsPreconnected ({-1, 1} : Set ℝ) := by
    intro hp
    have hsub : ({-1, 1} : Set ℝ) ⊆ Set.Iio 0 ∪ Set.Ioi 0 := by
      rintro x (rfl | rfl) <;> [left; right] <;> norm_num
    obtain ⟨x, _, hx1, hx2⟩ := hp (Set.Iio 0) (Set.Ioi 0) isOpen_Iio isOpen_Ioi hsub
      ⟨-1, Or.inl rfl, by norm_num⟩ ⟨1, Or.inr rfl, by norm_num⟩
    exact (lt_asymm hx1 hx2).elim
  exact hnot hconn.isPreconnected

/-- Under `stabilize 1 (Fin 2) : Conf_2(ℝ^1) → Conf_2(ℝ^2)`, the two disconnected standard
configurations become joined by a path in `Conf_2(ℝ^2)`. -/
theorem joined_stabilize_stdBinary_finOne :
    Joined (stabilize 1 (Fin 2) (stdBinaryEuclideanConfig (n := 1) le_rfl))
      (stabilize 1 (Fin 2)
        ((stdBinaryEuclideanConfig (n := 1) le_rfl).reindex (Equiv.swap 0 1))) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)
  let _ := pathConnectedSpace_of_one_lt_rank hrank (Fin 2)
  exact PathConnectedSpace.joined _ _

/-- Concrete dimension `1 → 2` witness: `Conf_2(ℝ^1) → Conf_2(ℝ^2)` is non-equivariantly
nullhomotopic (collapsing the two path components of `Conf_2(ℝ^1)` into one), yet admits no
constant `Σ_2`-equivariant map. -/
theorem binaryStabilizationWitness_one :
    ContinuousMap.Homotopic (stabilize 1 (Fin 2))
        (ContinuousMap.const _ (binaryGaussSection (sphereNorthPole 1))) ∧
      ∀ (f : C(OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 1)) (Fin 2),
          OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin 2))),
        (∀ (g : Equiv.Perm (Fin 2)) p, f (p.reindex g) = (f p).reindex g) →
        ∀ q₀, f ≠ ContinuousMap.const _ q₀ :=
  ⟨stabilize_binary_homotopic_const 1, fun f hf q₀ h ↦
    not_exists_const_equivariant_binary (n := 1) le_rfl f hf q₀ (congrArg DFunLike.coe h)⟩

/-- Concrete dimension `2 → 3` witness: `Conf_2(ℝ^2) → Conf_2(ℝ^3)` is non-equivariantly
nullhomotopic, yet no `Σ_2`-equivariant map `Conf_2(ℝ^2) → Conf_2(ℝ^3)` is constant. -/
theorem binaryStabilizationWitness_two :
    ContinuousMap.Homotopic (stabilize 2 (Fin 2))
        (ContinuousMap.const _ (binaryGaussSection (sphereNorthPole 2))) ∧
      ∀ (f : C(OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin 2),
          OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 3)) (Fin 2))),
        (∀ (g : Equiv.Perm (Fin 2)) p, f (p.reindex g) = (f p).reindex g) →
        ∀ q₀, f ≠ ContinuousMap.const _ q₀ :=
  ⟨stabilize_binary_homotopic_const 2, fun f hf q₀ h ↦
    not_exists_const_equivariant_binary (n := 2) (by decide) f hf q₀ (congrArg DFunLike.coe h)⟩

/-- Concrete dimension `3 → 4` witness: `Conf_2(ℝ^3) → Conf_2(ℝ^4)` is non-equivariantly
nullhomotopic, yet no `Σ_2`-equivariant map `Conf_2(ℝ^3) → Conf_2(ℝ^4)` is constant. -/
theorem binaryStabilizationWitness_three :
    ContinuousMap.Homotopic (stabilize 3 (Fin 2))
        (ContinuousMap.const _ (binaryGaussSection (sphereNorthPole 3))) ∧
      ∀ (f : C(OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 3)) (Fin 2),
          OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 4)) (Fin 2))),
        (∀ (g : Equiv.Perm (Fin 2)) p, f (p.reindex g) = (f p).reindex g) →
        ∀ q₀, f ≠ ContinuousMap.const _ q₀ :=
  ⟨stabilize_binary_homotopic_const 3, fun f hf q₀ h ↦
    not_exists_const_equivariant_binary (n := 3) (by decide) f hf q₀ (congrArg DFunLike.coe h)⟩

/-- Concrete dimension `4 → 5` witness: `Conf_2(ℝ^4) → Conf_2(ℝ^5)` is non-equivariantly
nullhomotopic, yet no `Σ_2`-equivariant map `Conf_2(ℝ^4) → Conf_2(ℝ^5)` is constant. -/
theorem binaryStabilizationWitness_four :
    ContinuousMap.Homotopic (stabilize 4 (Fin 2))
        (ContinuousMap.const _ (binaryGaussSection (sphereNorthPole 4))) ∧
      ∀ (f : C(OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 4)) (Fin 2),
          OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 5)) (Fin 2))),
        (∀ (g : Equiv.Perm (Fin 2)) p, f (p.reindex g) = (f p).reindex g) →
        ∀ q₀, f ≠ ContinuousMap.const _ q₀ :=
  ⟨stabilize_binary_homotopic_const 4, fun f hf q₀ h ↦
    not_exists_const_equivariant_binary (n := 4) (by decide) f hf q₀ (congrArg DFunLike.coe h)⟩

end Witnesses

end OrderedConfigurationSpace

end PaperLib.Topology
