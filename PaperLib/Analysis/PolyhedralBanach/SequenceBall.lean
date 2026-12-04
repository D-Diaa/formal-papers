module

public import PaperLib.Analysis.NormedSpace.Polyhedral
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Birkhoff--James Right-Orthogonal Sets and Extreme Points of Sequence-Space Balls

This module develops two reusable components of finite-dimensional polyhedral Banach-space geometry
over `𝕜` (`ℝ` or `ℂ` via `[RCLike 𝕜]`):

1. **Birkhoff--James right-orthogonal sets** (`NormedSpace.birkhoffRightOrthogonal`), built on
   `NormedSpace.IsBirkhoffOrthogonal` (`PaperLib.Analysis.NormedSpace.Orthogonality`) and
   `TauCeti.dualitySet` (`TauCeti.Analysis.Normed.Module.DualitySet`). We establish cone and
   homogeneity properties, linear-isometry invariance, Hahn--Banach existence of codimension-one
   subspaces inside `x^⊥`, existence of nonzero right-orthogonal vectors when
   `1 < Module.rank 𝕜 X`, and sharpness witnesses for both `[Nontrivial X]` and
   `1 < Module.rank 𝕜 X`.
2. **Extreme points, polyhedrality, and convex-hull representations of finite `ℓ_∞` and `ℓ_1`
   closed unit balls** (`ι → 𝕜` and `PiLp 1 (fun _ : ι ↦ 𝕜)` for `[Fintype ι]`, `[RCLike 𝕜]`):
   coordinatewise and basis-vector characterizations (including the `[IsEmpty ι]` sharpness case),
   polyhedrality over `ℝ` vs. non-polyhedrality over `ℂ`, constructive polar and convex-hull
   representations of both closed unit balls, and explicit `[Nontrivial]` witnesses on `Fin 2`.

## Main declarations

* `NormedSpace.birkhoffRightOrthogonal`, `NormedSpace.birkhoffRightOrthogonal_def`,
  `NormedSpace.mem_birkhoffRightOrthogonal_iff`,
  `NormedSpace.mem_birkhoffRightOrthogonal_iff_forall`,
  `NormedSpace.zero_mem_birkhoffRightOrthogonal`, `NormedSpace.birkhoffRightOrthogonal_nonempty`,
  `NormedSpace.birkhoffRightOrthogonal_zero`, `NormedSpace.smul_mem_birkhoffRightOrthogonal`,
  `NormedSpace.neg_mem_birkhoffRightOrthogonal`, `NormedSpace.neg_mem_birkhoffRightOrthogonal_iff`,
  `NormedSpace.birkhoffRightOrthogonal_neg`, `NormedSpace.smul_mem_birkhoffRightOrthogonal_iff`,
  `NormedSpace.birkhoffRightOrthogonal_smul`, `LinearIsometry.mem_birkhoffRightOrthogonal_iff`,
  `LinearIsometryEquiv.image_birkhoffRightOrthogonal`,
  `NormedSpace.self_notMem_birkhoffRightOrthogonal`, `NormedSpace.birkhoffRightOrthogonal_ne_univ`:
  definition, homogeneity, and isometry-invariance API for `birkhoffRightOrthogonal`.
* `NormedSpace.birkhoffRightOrthogonal_one_real`,
  `NormedSpace.snd_mem_birkhoffRightOrthogonal_fst_prod`,
  `NormedSpace.fst_notMem_birkhoffRightOrthogonal_fst_prod`,
  `NormedSpace.not_exists_submodule_rank_quotient_eq_one_of_subsingleton`:
  concrete witnesses and sharpness checks.
* `NormedSpace.ker_subset_birkhoffRightOrthogonal_of_mem_dualitySet`,
  `NormedSpace.exists_hyperplane_subset_birkhoffRightOrthogonal_of_ne_zero`,
  `NormedSpace.exists_submodule_subset_birkhoffRightOrthogonal`,
  `NormedSpace.exists_ne_zero_mem_birkhoffRightOrthogonal`:
  duality-set hyperplane and nonzero right-orthogonal existence theorems.
* `NormedSpace.mem_extremePoints_closedBall_pi_iff`, `NormedSpace.extremePoints_closedBall_pi_eq`,
  `NormedSpace.isPolyhedral_pi_real`, `NormedSpace.not_isPolyhedral_pi_complex`,
  `NormedSpace.closedBall_pi_eq_convexHull_norm_eq_one`,
  `NormedSpace.closedBall_pi_eq_convexHull_extremePoints`,
  `NormedSpace.closedBall_pi_eq_convexHull_abs_eq_one`:
  finite `ℓ_∞` extreme points, polyhedrality, and convex-hull identities.
* `NormedSpace.extremePoints_closedBall_piLp_one_empty`,
  `NormedSpace.zero_mem_extremePoints_closedBall_piLp_one_of_isEmpty`,
  `NormedSpace.mem_extremePoints_closedBall_piLp_one_iff`,
  `NormedSpace.mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun`,
  `NormedSpace.isPolyhedral_piLp_one_real`, `NormedSpace.not_isPolyhedral_piLp_one_complex`,
  `NormedSpace.piLp_one_eq_sum_norm_smul_basisFun`,
  `NormedSpace.exists_convex_comb_basisFun_of_mem_sphere_piLp_one`,
  `NormedSpace.sphere_piLp_one_subset_convexHull_extremePoints`,
  `NormedSpace.closedBall_piLp_one_subset_convexHull_extremePoints`,
  `NormedSpace.closedBall_piLp_one_eq_convexHull_extremePoints`:
  finite `ℓ_1` extreme points, polar decomposition, polyhedrality, and convex-hull identities.
* `NormedSpace.exists_extremePoints_closedBall_witness_fin2_real`,
  `NormedSpace.exists_extremePoints_closedBall_witness_fin2_complex`,
  `NormedSpace.exists_extremePoints_closedBall_witness_piLp_one_fin2_real`,
  `NormedSpace.exists_extremePoints_closedBall_witness_piLp_one_fin2_complex`:
  explicit positive and negative `[Nontrivial]` witnesses.
-/

public section

namespace NormedSpace

/-! ### Birkhoff--James right-orthogonal sets -/

section BirkhoffSemiring

variable (𝕜 : Type*) {X : Type*} [Semiring 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]

/-- The **Birkhoff--James right-orthogonal set** of `x : X`, defined as
`{y : X | IsBirkhoffOrthogonal 𝕜 x y}`. -/
def birkhoffRightOrthogonal (x : X) : Set X :=
  {y | IsBirkhoffOrthogonal 𝕜 x y}

variable {𝕜}

/-- Definitional equality for `NormedSpace.birkhoffRightOrthogonal`. -/
theorem birkhoffRightOrthogonal_def (x : X) :
    birkhoffRightOrthogonal 𝕜 x = {y | IsBirkhoffOrthogonal 𝕜 x y} := by rfl

/-- Membership in `birkhoffRightOrthogonal 𝕜 x` coincides with `IsBirkhoffOrthogonal 𝕜 x`. -/
@[simp, grind =]
theorem mem_birkhoffRightOrthogonal_iff {x y : X} :
    y ∈ birkhoffRightOrthogonal 𝕜 x ↔ IsBirkhoffOrthogonal 𝕜 x y := Iff.rfl

/-- Expanded norm-inequality characterization of `birkhoffRightOrthogonal 𝕜 x`. -/
theorem mem_birkhoffRightOrthogonal_iff_forall {x y : X} :
    y ∈ birkhoffRightOrthogonal 𝕜 x ↔ ∀ c : 𝕜, ‖x‖ ≤ ‖x + c • y‖ := isBirkhoffOrthogonal_def

/-- Zero belongs to the right Birkhoff--James orthogonal set of every vector. -/
theorem zero_mem_birkhoffRightOrthogonal (x : X) : (0 : X) ∈ birkhoffRightOrthogonal 𝕜 x :=
  isBirkhoffOrthogonal_zero_right x

variable (𝕜) in
/-- The right Birkhoff--James orthogonal set of every vector is nonempty. -/
theorem birkhoffRightOrthogonal_nonempty (x : X) : (birkhoffRightOrthogonal 𝕜 x).Nonempty :=
  ⟨0, zero_mem_birkhoffRightOrthogonal x⟩

/-- The right Birkhoff--James orthogonal set of `0` is all of `X`. -/
@[simp]
theorem birkhoffRightOrthogonal_zero : birkhoffRightOrthogonal 𝕜 (0 : X) = Set.univ :=
  Set.eq_univ_of_forall isBirkhoffOrthogonal_zero_left

/-- The right Birkhoff--James orthogonal set is closed under scalar multiplication. -/
theorem smul_mem_birkhoffRightOrthogonal {x y : X} (hy : y ∈ birkhoffRightOrthogonal 𝕜 x)
    (c : 𝕜) : c • y ∈ birkhoffRightOrthogonal 𝕜 x := hy.smul_right c

end BirkhoffSemiring

section BirkhoffRing

variable {𝕜 X : Type*} [Ring 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]

/-- The right Birkhoff--James orthogonal set is closed under negation. -/
theorem neg_mem_birkhoffRightOrthogonal {x y : X} (hy : y ∈ birkhoffRightOrthogonal 𝕜 x) :
    -y ∈ birkhoffRightOrthogonal 𝕜 x := isBirkhoffOrthogonal_neg_right.mpr hy

/-- Negation preserves and reflects membership in `birkhoffRightOrthogonal 𝕜 x`. -/
theorem neg_mem_birkhoffRightOrthogonal_iff {x y : X} :
    -y ∈ birkhoffRightOrthogonal 𝕜 x ↔ y ∈ birkhoffRightOrthogonal 𝕜 x :=
  isBirkhoffOrthogonal_neg_right

/-- Negating the base vector leaves `birkhoffRightOrthogonal` unchanged. -/
@[simp]
theorem birkhoffRightOrthogonal_neg (x : X) :
    birkhoffRightOrthogonal 𝕜 (-x) = birkhoffRightOrthogonal 𝕜 x :=
  Set.ext fun _ ↦ isBirkhoffOrthogonal_neg_left

end BirkhoffRing

section BirkhoffNormedRing

variable {𝕜 X : Type*} [Ring 𝕜] [NormedAddCommGroup X] [Module 𝕜 X]

/-- A nonzero vector does not belong to its own right Birkhoff--James orthogonal set. -/
theorem self_notMem_birkhoffRightOrthogonal {x : X} (hx : x ≠ 0) :
    x ∉ birkhoffRightOrthogonal 𝕜 x :=
  fun h ↦ hx (isBirkhoffOrthogonal_self_iff_eq_zero.mp h)

/-- For any nonzero vector `x`, `birkhoffRightOrthogonal 𝕜 x` is a proper subset of `X`. -/
theorem birkhoffRightOrthogonal_ne_univ {x : X} (hx : x ≠ 0) :
    birkhoffRightOrthogonal 𝕜 x ≠ Set.univ :=
  fun h ↦ self_notMem_birkhoffRightOrthogonal hx (h ▸ Set.mem_univ x)

end BirkhoffNormedRing

section BirkhoffDivision

variable {𝕜 X : Type*} [DivisionSemiring 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]

/-- Scaling by a nonzero scalar preserves and reflects membership in `birkhoffRightOrthogonal`. -/
theorem smul_mem_birkhoffRightOrthogonal_iff {x y : X} {c : 𝕜} (hc : c ≠ 0) :
    c • y ∈ birkhoffRightOrthogonal 𝕜 x ↔ y ∈ birkhoffRightOrthogonal 𝕜 x :=
  isBirkhoffOrthogonal_smul_right_iff hc

end BirkhoffDivision

section BirkhoffNormedDivision

variable {𝕜 X : Type*} [NormedDivisionRing 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
  [NormSMulClass 𝕜 X]

/-- Scaling the base vector by a nonzero scalar leaves `birkhoffRightOrthogonal` unchanged. -/
@[simp]
theorem birkhoffRightOrthogonal_smul {x : X} {c : 𝕜} (hc : c ≠ 0) :
    birkhoffRightOrthogonal 𝕜 (c • x) = birkhoffRightOrthogonal 𝕜 x :=
  Set.ext fun _ ↦ isBirkhoffOrthogonal_smul_left_iff hc

end BirkhoffNormedDivision

end NormedSpace

namespace LinearIsometry

/-- Linear isometries preserve and reflect membership in `NormedSpace.birkhoffRightOrthogonal`. -/
theorem mem_birkhoffRightOrthogonal_iff {𝕜 X Y : Type*} [Semiring 𝕜] [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] [Module 𝕜 X] [Module 𝕜 Y] (T : X →ₗᵢ[𝕜] Y) {x y : X} :
    T y ∈ NormedSpace.birkhoffRightOrthogonal 𝕜 (T x) ↔
      y ∈ NormedSpace.birkhoffRightOrthogonal 𝕜 x := T.isBirkhoffOrthogonal_iff

end LinearIsometry

namespace LinearIsometryEquiv

/-- Linear isometric equivalences transport `NormedSpace.birkhoffRightOrthogonal`. -/
@[simp]
theorem image_birkhoffRightOrthogonal {𝕜 X Y : Type*} [Semiring 𝕜] [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] [Module 𝕜 X] [Module 𝕜 Y] (e : X ≃ₗᵢ[𝕜] Y) (x : X) :
    e '' NormedSpace.birkhoffRightOrthogonal 𝕜 x = NormedSpace.birkhoffRightOrthogonal 𝕜 (e x) := by
  ext z
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ e.toLinearIsometry.mem_birkhoffRightOrthogonal_iff.mpr hy,
    fun hz ↦ ⟨e.symm z, e.toLinearIsometry.mem_birkhoffRightOrthogonal_iff.mp (by simpa using hz),
      e.apply_symm_apply z⟩⟩

end LinearIsometryEquiv

namespace NormedSpace

section BirkhoffWitnesses

/-- In `ℝ`, `birkhoffRightOrthogonal ℝ (1 : ℝ) = {0}`, showing the dimension hypothesis
`1 < Module.rank 𝕜 X` in `exists_ne_zero_mem_birkhoffRightOrthogonal` is sharp. -/
theorem birkhoffRightOrthogonal_one_real : birkhoffRightOrthogonal ℝ (1 : ℝ) = {0} := by
  ext y
  rw [mem_birkhoffRightOrthogonal_iff_forall, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hy ↦ by simp [hy]⟩
  by_contra hy
  have h1 := h (-y⁻¹)
  rw [smul_eq_mul, neg_mul, inv_mul_cancel₀ hy] at h1
  norm_num at h1

/-- In `(ℝ × ℝ, ‖·‖_∞)`, `(0, 1) ∈ birkhoffRightOrthogonal ℝ (1, 0)`. -/
theorem snd_mem_birkhoffRightOrthogonal_fst_prod :
    ((0 : ℝ), (1 : ℝ)) ∈ birkhoffRightOrthogonal ℝ ((1 : ℝ), (0 : ℝ)) := by
  rw [mem_birkhoffRightOrthogonal_iff_forall]
  intro c
  have h1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have h2 : ‖(((1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (1 : ℝ)))‖ = max 1 |c| := by
    simp [Prod.norm_def]
  rw [h1, h2]
  exact le_max_left 1 |c|

/-- In `(ℝ × ℝ, ‖·‖_∞)`, `(1, 0) ∉ birkhoffRightOrthogonal ℝ (1, 0)`. -/
theorem fst_notMem_birkhoffRightOrthogonal_fst_prod :
    ((1 : ℝ), (0 : ℝ)) ∉ birkhoffRightOrthogonal ℝ ((1 : ℝ), (0 : ℝ)) :=
  self_notMem_birkhoffRightOrthogonal (by simp)

/-- In a subsingleton module `X` over a division ring `𝕜`, no submodule has quotient rank `1`,
showing the `[Nontrivial X]` hypothesis in `exists_submodule_subset_birkhoffRightOrthogonal` is
sharp. -/
theorem not_exists_submodule_rank_quotient_eq_one_of_subsingleton {𝕜 X : Type*} [DivisionRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Subsingleton X] :
    ¬ ∃ W : Submodule 𝕜 X, Module.rank 𝕜 (X ⧸ W) = 1 := by
  rintro ⟨W, hrank⟩
  exact zero_ne_one ((rank_subsingleton' 𝕜 (X ⧸ W)).symm.trans hrank)

end BirkhoffWitnesses

section BirkhoffHyperplane

private lemma isCompl_span_singleton_ker_of_apply_ne_zero {𝕜 X : Type*} [DivisionRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] {f : X →ₗ[𝕜] 𝕜} {x : X} (hfx : f x ≠ 0) :
    IsCompl (Submodule.span 𝕜 {x}) (LinearMap.ker f) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hv_span hv_ker
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_span
    have hfc : c * f x = 0 := by simpa [smul_eq_mul] using LinearMap.mem_ker.mp hv_ker
    rcases mul_eq_zero.mp hfc with rfl | hfx0
    · simp
    · exact False.elim (hfx hfx0)
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    intro z
    refine ⟨(f z * (f x)⁻¹) • x, z - (f z * (f x)⁻¹) • x,
      Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, ?_, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hfx,
      mul_one, sub_self]

private lemma rank_quotient_ker_eq_one_of_apply_ne_zero {𝕜 X : Type*} [DivisionRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] {f : X →ₗ[𝕜] 𝕜} {x : X} (hfx : f x ≠ 0) :
    Module.rank 𝕜 (X ⧸ LinearMap.ker f) = 1 := by
  have hsurj : Function.Surjective f := fun c ↦
    ⟨(c * (f x)⁻¹) • x, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hfx, mul_one]⟩
  let e : (X ⧸ LinearMap.ker f) ≃ₗ[𝕜] 𝕜 :=
    f.quotKerEquivRange.trans
      ((LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hsurj)).trans (LinearEquiv.refl 𝕜 𝕜))
  have hlift := e.lift_rank_eq
  rwa [Module.rank_self, Cardinal.lift_one, Cardinal.lift_eq_one] at hlift

/-- The kernel of any normalized duality functional `f ∈ TauCeti.dualitySet 𝕜 x` lies in
`birkhoffRightOrthogonal 𝕜 x`. -/
theorem ker_subset_birkhoffRightOrthogonal_of_mem_dualitySet {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {x : X} {f : StrongDual 𝕜 X}
    (hf : f ∈ TauCeti.dualitySet 𝕜 x) :
    (LinearMap.ker f.toLinearMap : Set X) ⊆ birkhoffRightOrthogonal 𝕜 x :=
  fun _ hy ↦ isBirkhoffOrthogonal_iff_exists_dualitySet.mpr ⟨f, hf, hy⟩

/-- For any nonzero vector `x` in a normed space `X` over `𝕜` (`ℝ` or `ℂ`), Hahn--Banach via
`TauCeti.dualitySet` yields a codimension-one subspace `W ≤ X` complementary to `𝕜 ∙ x` and
contained in `birkhoffRightOrthogonal 𝕜 x`. -/
theorem exists_hyperplane_subset_birkhoffRightOrthogonal_of_ne_zero (𝕜 : Type*) {X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {x : X} (hx : x ≠ 0) :
    ∃ W : Submodule 𝕜 X, (W : Set X) ⊆ birkhoffRightOrthogonal 𝕜 x ∧
      IsCompl (Submodule.span 𝕜 {x}) W ∧
      Module.rank 𝕜 (X ⧸ W) = 1 ∧ Module.finrank 𝕜 (X ⧸ W) = 1 := by
  obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty 𝕜 x
  obtain ⟨hfx, _⟩ := TauCeti.mem_dualitySet_iff.mp hf
  have hfx_ne : f.toLinearMap x ≠ 0 := by
    rw [ContinuousLinearMap.coe_coe, hfx]
    exact pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
  have hrank := rank_quotient_ker_eq_one_of_apply_ne_zero hfx_ne
  exact ⟨LinearMap.ker f.toLinearMap, ker_subset_birkhoffRightOrthogonal_of_mem_dualitySet hf,
    isCompl_span_singleton_ker_of_apply_ne_zero hfx_ne, hrank, Module.finrank_eq_of_rank_eq hrank⟩

/-- In any nontrivial normed space `X` over `𝕜` (`ℝ` or `ℂ`), for every vector `x : X` (including
`x = 0`), `birkhoffRightOrthogonal 𝕜 x` contains a codimension-one subspace `W ≤ X`. -/
theorem exists_submodule_subset_birkhoffRightOrthogonal (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X] (x : X) :
    ∃ W : Submodule 𝕜 X, (W : Set X) ⊆ birkhoffRightOrthogonal 𝕜 x ∧
      Module.rank 𝕜 (X ⧸ W) = 1 ∧ Module.finrank 𝕜 (X ⧸ W) = 1 := by
  by_cases hx : x = 0
  · subst hx
    obtain ⟨v, hv⟩ := exists_ne (0 : X)
    obtain ⟨W, _, _, hrank, hfinrank⟩ :=
      exists_hyperplane_subset_birkhoffRightOrthogonal_of_ne_zero 𝕜 hv
    exact ⟨W, by simp, hrank, hfinrank⟩
  · obtain ⟨W, hsub, _, hrank, hfinrank⟩ :=
      exists_hyperplane_subset_birkhoffRightOrthogonal_of_ne_zero 𝕜 hx
    exact ⟨W, hsub, hrank, hfinrank⟩

/-- In any normed space `X` over `𝕜` (`ℝ` or `ℂ`) with `1 < Module.rank 𝕜 X`, every vector `x : X`
admits a nonzero vector `y ∈ birkhoffRightOrthogonal 𝕜 x`. -/
theorem exists_ne_zero_mem_birkhoffRightOrthogonal {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hdim : 1 < Module.rank 𝕜 X) (x : X) :
    ∃ y : X, y ≠ 0 ∧ y ∈ birkhoffRightOrthogonal 𝕜 x := by
  have : Nontrivial X := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hdim)
  obtain ⟨W, hW_sub, hW_codim, _⟩ := exists_submodule_subset_birkhoffRightOrthogonal 𝕜 x
  have hW_ne_bot : W ≠ ⊥ := fun hbot ↦ by
    rw [hbot, (Submodule.quotEquivOfEqBot ⊥ rfl).rank_eq] at hW_codim
    exact hdim.ne' hW_codim
  obtain ⟨y, hyW, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
  exact ⟨y, hy0, hW_sub hyW⟩

end BirkhoffHyperplane

/-! ### Extreme points and convex hulls of finite `ℓ_∞` closed unit balls -/

section LInftyExtremePoints

private lemma exists_convex_comb_unit_of_norm_le_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {z : E} (hz : ‖z‖ ≤ 1) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, z = t • e + (1 - t) • (-e) := by
  by_cases hz0 : z = 0
  · subst hz0
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨‖v‖⁻¹ • v, ?_, (1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩, by module⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  · have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    refine ⟨‖z‖⁻¹ • z, ?_, (1 + ‖z‖) / 2, ⟨by linarith [norm_nonneg z], by linarith⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg z)), inv_mul_cancel₀ hzn]
    · calc
        z = (‖z‖ * ‖z‖⁻¹) • z := by rw [mul_inv_cancel₀ hzn, one_smul]
        _ = ((1 + ‖z‖) / 2 - (1 - (1 + ‖z‖) / 2)) • (‖z‖⁻¹ • z) := by
          rw [smul_smul]; congr 1; ring
        _ = ((1 + ‖z‖) / 2) • (‖z‖⁻¹ • z) + (1 - (1 + ‖z‖) / 2) • (-(‖z‖⁻¹ • z)) := by module

/-- Extreme points of the closed unit ball in finite `ℓ_∞` space `ι → 𝕜` (for `[Fintype ι]` and
`[RCLike 𝕜]`, including the empty index type `ι`): `u` is an extreme point if and only if every
coordinate satisfies `‖u i‖ = 1`. -/
theorem mem_extremePoints_closedBall_pi_iff {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {u : ι → 𝕜} :
    u ∈ (Metric.closedBall (0 : ι → 𝕜) 1).extremePoints ℝ ↔ ∀ i : ι, ‖u i‖ = 1 := by
  have hball : Metric.closedBall (0 : ι → 𝕜) 1 =
      Set.univ.pi fun _ : ι ↦ Metric.closedBall (0 : 𝕜) 1 := by
    simpa using closedBall_pi (0 : ι → 𝕜) (r := (1 : ℝ)) zero_le_one
  rw [hball, extremePoints_pi]
  simp only [StrictConvexSpace.extremePoints_closedBall_eq_sphere, Set.mem_univ_pi,
    mem_sphere_zero_iff_norm]

/-- Set equality identifying the extreme points of the closed unit ball of `ι → 𝕜` as
`{u : ι → 𝕜 | ∀ i, ‖u i‖ = 1}`. -/
theorem extremePoints_closedBall_pi_eq {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] :
    (Metric.closedBall (0 : ι → 𝕜) 1).extremePoints ℝ = {u : ι → 𝕜 | ∀ i : ι, ‖u i‖ = 1} :=
  Set.ext fun _ ↦ mem_extremePoints_closedBall_pi_iff

/-- Every finite-dimensional real supremum space `ι → ℝ` (`[Fintype ι]`) is polyhedral. -/
theorem isPolyhedral_pi_real {ι : Type*} [Fintype ι] : IsPolyhedral (ι → ℝ) := by
  rw [isPolyhedral_iff, extremePoints_closedBall_pi_eq]
  have hsub : {u : ι → ℝ | ∀ i : ι, ‖u i‖ = 1} = Set.univ.pi fun _ : ι ↦ ({-1, 1} : Set ℝ) := by
    ext u; simp [Real.norm_eq_abs, abs_eq zero_le_one, or_comm]
  rw [hsub]
  exact Set.Finite.pi fun _ ↦ Set.toFinite _

/-- Every nonempty finite-dimensional complex supremum space `ι → ℂ` is not polyhedral. -/
theorem not_isPolyhedral_pi_complex {ι : Type*} [Fintype ι] [Nonempty ι] :
    ¬ IsPolyhedral (ι → ℂ) := by
  rw [isPolyhedral_iff]
  have hinf : ((Metric.closedBall (0 : ℂ) 1).extremePoints ℝ).Infinite := by
    simpa [isPolyhedral_iff] using not_isPolyhedral_complex
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hinj : Function.Injective (fun (z : ℂ) (_ : ι) ↦ z) := fun _ _ h ↦ congrFun h i₀
  refine (hinf.image hinj.injOn).mono (Set.image_subset_iff.mpr ?_)
  intro z hz
  rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere, mem_sphere_zero_iff_norm] at hz
  exact mem_extremePoints_closedBall_pi_iff.mpr fun _ ↦ hz

/-- The closed unit ball of `ι → 𝕜` (`[Fintype ι]`, `[RCLike 𝕜]`) equals the real convex hull of
`{u : ι → 𝕜 | ∀ i, ‖u i‖ = 1}`. -/
theorem closedBall_pi_eq_convexHull_norm_eq_one {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] :
    Metric.closedBall (0 : ι → 𝕜) 1 = convexHull ℝ {u : ι → 𝕜 | ∀ i : ι, ‖u i‖ = 1} := by
  classical
  refine Set.Subset.antisymm ?_ (convexHull_min (fun u hu ↦ by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i ↦ (hu i).le) (convex_closedBall (0 : ι → 𝕜) 1))
  have hind : ∀ (s : Finset ι) (x : ι → 𝕜),
      (∀ i ∈ s, ‖x i‖ ≤ 1) → (∀ i ∉ s, ‖x i‖ = 1) →
        x ∈ convexHull ℝ {u : ι → 𝕜 | ∀ i : ι, ‖u i‖ = 1} := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x _ hrest
      exact subset_convexHull ℝ _ fun i ↦ hrest i (Finset.notMem_empty i)
    | @insert a s ha ih =>
      intro x hle hrest
      obtain ⟨e, he_norm, t, ht, hxa_eq⟩ :=
        exists_convex_comb_unit_of_norm_le_one (hle a (Finset.mem_insert_self a s))
      have hupd (c : 𝕜) (hc : ‖c‖ = 1) :
          Function.update x a c ∈ convexHull ℝ {u : ι → 𝕜 | ∀ i : ι, ‖u i‖ = 1} := by
        refine ih _ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
        · have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
          simpa only [Function.update_of_ne hia] using hle i (Finset.mem_insert_of_mem hi)
        · by_cases hia : i = a
          · subst hia; simp [hc]
          · simpa only [Function.update_of_ne hia] using
              hrest i (by simp [Finset.mem_insert, hia, hi])
      have hx_combo : t • Function.update x a e + (1 - t) • Function.update x a (-e) = x := by
        ext i
        by_cases hia : i = a
        · subst hia; simpa using hxa_eq.symm
        · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hia]
          rw [← add_smul, add_sub_cancel, one_smul]
      rw [← hx_combo]
      exact (convex_convexHull ℝ _) (hupd e he_norm) (hupd (-e) (by simpa using he_norm))
        ht.1 (sub_nonneg.2 ht.2) (add_sub_cancel _ _)
  intro x hx
  exact hind Finset.univ x (fun i _ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mp
    (mem_closedBall_zero_iff.mp hx) i) (fun i hi ↦ absurd (Finset.mem_univ i) hi)

/-- The closed unit ball of `ι → 𝕜` equals the real convex hull of its extreme points. -/
theorem closedBall_pi_eq_convexHull_extremePoints {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] :
    Metric.closedBall (0 : ι → 𝕜) 1 =
      convexHull ℝ ((Metric.closedBall (0 : ι → 𝕜) 1).extremePoints ℝ) := by
  rw [extremePoints_closedBall_pi_eq]
  exact closedBall_pi_eq_convexHull_norm_eq_one

/-- In `ι → ℝ` (`[Fintype ι]`), the closed unit ball equals the real convex hull of its sign
vertices `{ε : ι → ℝ | ∀ i, |ε i| = 1}`. -/
theorem closedBall_pi_eq_convexHull_abs_eq_one {ι : Type*} [Fintype ι] :
    Metric.closedBall (0 : ι → ℝ) 1 = convexHull ℝ {ε : ι → ℝ | ∀ i : ι, |ε i| = 1} := by
  simpa only [Real.norm_eq_abs] using (closedBall_pi_eq_convexHull_norm_eq_one (ι := ι) (𝕜 := ℝ))

end LInftyExtremePoints

/-! ### Extreme points, polar decomposition, and convex hull of finite `ℓ_1` unit balls -/

section LOneExtremePoints

private lemma piLp_one_nontrivial {ι 𝕜 : Type*} [Nonempty ι] [RCLike 𝕜] :
    Nontrivial (PiLp 1 (fun _ : ι ↦ 𝕜)) := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  exact ⟨⟨WithLp.toLp 1 (fun _ : ι ↦ (1 : 𝕜)), 0, fun h ↦ by
    have h0 := congrArg (fun v : PiLp 1 (fun _ : ι ↦ 𝕜) ↦ v j₀) h
    simp at h0⟩⟩

/-- Sharpness of `[Nonempty ι]` for `mem_extremePoints_closedBall_piLp_one_iff`: when `ι` is empty,
the closed unit ball of `PiLp 1 (fun _ : ι ↦ 𝕜)` is `{0}`, whose unique extreme point is `0`. -/
theorem extremePoints_closedBall_piLp_one_empty {ι 𝕜 : Type*} [Fintype ι] [IsEmpty ι] [RCLike 𝕜] :
    (Metric.closedBall (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1).extremePoints ℝ = {0} := by
  have hball : Metric.closedBall (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1 = {0} := by
    ext x; simp [Subsingleton.elim x 0]
  rw [hball, extremePoints_singleton]

/-- Explicit sharpness witness: when `ι` is empty, `0` lies in
`(Metric.closedBall (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1).extremePoints ℝ` whereas no `i₀ : ι` exists. -/
theorem zero_mem_extremePoints_closedBall_piLp_one_of_isEmpty {ι 𝕜 : Type*} [Fintype ι]
    [IsEmpty ι] [RCLike 𝕜] :
    (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) ∈
      (Metric.closedBall (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1).extremePoints ℝ ∧
      ¬ ∃ i₀ : ι, ‖(0 : PiLp 1 (fun _ : ι ↦ 𝕜)) i₀‖ = 1 ∧
        ∀ i : ι, i ≠ i₀ → (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) i = 0 :=
  ⟨by simp [extremePoints_closedBall_piLp_one_empty], fun ⟨i₀, _⟩ ↦ IsEmpty.false i₀⟩

/-- Extreme points of the closed unit ball in finite `ℓ_1` space `PiLp 1 (fun _ : ι ↦ 𝕜)`
(`[Fintype ι]`, `[Nonempty ι]`, `[RCLike 𝕜]`): `w` is an extreme point if and only if it is
supported on a single coordinate `i₀` with `‖w i₀‖ = 1`. -/
theorem mem_extremePoints_closedBall_piLp_one_iff {ι 𝕜 : Type*} [Fintype ι] [Nonempty ι]
    [RCLike 𝕜] {w : PiLp 1 (fun _ : ι ↦ 𝕜)} :
    w ∈ (Metric.closedBall (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1).extremePoints ℝ ↔
      ∃ i₀ : ι, ‖w i₀‖ = 1 ∧ ∀ i : ι, i ≠ i₀ → w i = 0 := by
  classical
  constructor
  · intro hw
    have : Nontrivial (PiLp 1 (fun _ : ι ↦ 𝕜)) := piLp_one_nontrivial
    have hsum : ∑ i : ι, ‖w i‖ = 1 := by
      simpa [PiLp.norm_eq_of_L1] using
        mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hw)
    obtain ⟨i₀, _, hi₀_ne⟩ : ∃ i₀ ∈ (Finset.univ : Finset ι), ‖w i₀‖ ≠ 0 := by
      by_contra! hzero
      have := Finset.sum_eq_zero hzero
      linarith
    have ht_pos : 0 < ‖w i₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hi₀_ne)
    have ht_le : ‖w i₀‖ ≤ 1 := hsum ▸
      Finset.single_le_sum (fun i _ ↦ norm_nonneg (w i)) (Finset.mem_univ i₀)
    have ht_eq : ‖w i₀‖ = 1 := by
      by_contra ht_ne
      set t : ℝ := ‖w i₀‖
      have h1mt_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht_le ht_ne)
      let u : PiLp 1 (fun _ : ι ↦ 𝕜) :=
        WithLp.toLp 1 (fun i ↦ if i = i₀ then t⁻¹ • w i₀ else 0)
      let v : PiLp 1 (fun _ : ι ↦ 𝕜) :=
        WithLp.toLp 1 (fun i ↦ if i = i₀ then 0 else (1 - t)⁻¹ • w i)
      have hu_ball : u ∈ Metric.closedBall (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1 := by
        rw [mem_closedBall_zero_iff, PiLp.norm_eq_of_L1, Finset.sum_eq_single i₀
          (fun i _ hi ↦ by simp [u, hi]) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        simp only [u, ↓reduceIte, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le)]
        change t⁻¹ * t ≤ 1
        rw [inv_mul_cancel₀ ht_pos.ne']
      have hv_ball : v ∈ Metric.closedBall (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1 := by
        rw [mem_closedBall_zero_iff, PiLp.norm_eq_of_L1,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hsum_rest : ∑ i ∈ Finset.univ.erase i₀, ‖w i‖ = 1 - t := by
          have := Finset.add_sum_erase Finset.univ (fun i ↦ ‖w i‖) (Finset.mem_univ i₀); linarith
        have hv0 : ‖v i₀‖ = 0 := by simp [v]
        have hcongr : ∑ i ∈ Finset.univ.erase i₀, ‖v i‖ =
            (1 - t)⁻¹ * ∑ i ∈ Finset.univ.erase i₀, ‖w i‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [v, Finset.ne_of_mem_erase hi, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 h1mt_pos.le)]
        rw [hv0, zero_add, hcongr, hsum_rest, inv_mul_cancel₀ h1mt_pos.ne']
      have hw_seg : w ∈ openSegment ℝ u v := by
        refine ⟨t, 1 - t, ht_pos, h1mt_pos, add_sub_cancel t 1, ?_⟩
        ext i; by_cases hi : i = i₀
        · subst hi; simp [u, v, smul_smul, mul_inv_cancel₀ ht_pos.ne']
        · simp [u, v, hi, smul_smul, mul_inv_cancel₀ h1mt_pos.ne']
      have hcoord := congrArg (fun z : PiLp 1 (fun _ : ι ↦ 𝕜) ↦ ‖z i₀‖)
        ((mem_extremePoints_iff_left.mp hw).2 u hu_ball v hv_ball hw_seg)
      simp only [u, ↓reduceIte, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le)] at hcoord
      have hcoord' : t⁻¹ * t = t := hcoord
      rw [inv_mul_cancel₀ ht_pos.ne'] at hcoord'
      exact ht_ne hcoord'.symm
    refine ⟨i₀, ht_eq, fun i hi ↦ norm_eq_zero.mp ?_⟩
    have hrest : ∑ j ∈ Finset.univ.erase i₀, ‖w j‖ = 0 := by
      have := Finset.add_sum_erase Finset.univ (fun j ↦ ‖w j‖) (Finset.mem_univ i₀); linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ norm_nonneg (w j)).mp hrest i
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  · rintro ⟨i₀, hi₀_norm, hzero⟩
    have hw_ball : w ∈ Metric.closedBall (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1 := by
      rw [mem_closedBall_zero_iff, PiLp.norm_eq_of_L1, Finset.sum_eq_single i₀
        (fun i _ hi ↦ by simp [hzero i hi]) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      exact hi₀_norm.le
    refine mem_extremePoints_iff_left.mpr ⟨hw_ball, fun x hx y hy ⟨a, b, ha, hb, hab, hcombo⟩ ↦ ?_⟩
    have hx_le : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hy_le : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
    have hxi₀_le : ‖x i₀‖ ≤ ‖x‖ := by
      rw [PiLp.norm_eq_of_L1]
      exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (x i)) (Finset.mem_univ i₀)
    have hyi₀_le : ‖y i₀‖ ≤ ‖y‖ := by
      rw [PiLp.norm_eq_of_L1]
      exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (y i)) (Finset.mem_univ i₀)
    have hcoord_combo : a • x i₀ + b • y i₀ = w i₀ := by
      simpa using congrArg (fun z : PiLp 1 (fun _ : ι ↦ 𝕜) ↦ z i₀) hcombo
    have hchain1 : 1 ≤ a * ‖x i₀‖ + b * ‖y i₀‖ := by
      calc (1 : ℝ) = ‖w i₀‖ := hi₀_norm.symm
        _ = ‖a • x i₀ + b • y i₀‖ := by rw [hcoord_combo]
        _ ≤ ‖a • x i₀‖ + ‖b • y i₀‖ := norm_add_le _ _
        _ = a * ‖x i₀‖ + b * ‖y i₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
    have hxi₀_eq_norm : ‖x i₀‖ = ‖x‖ := by nlinarith
    have hrest_x : ∑ i ∈ Finset.univ.erase i₀, ‖x i‖ = 0 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun i ↦ ‖x i‖) (Finset.mem_univ i₀)
      rw [← PiLp.norm_eq_of_L1] at hadd; linarith
    have hw_i₀_ext : w i₀ ∈ (Metric.closedBall (0 : 𝕜) 1).extremePoints ℝ := by
      rwa [StrictConvexSpace.extremePoints_closedBall_eq_sphere, mem_sphere_zero_iff_norm]
    have hxi₀_eq : x i₀ = w i₀ := (mem_extremePoints_iff_left.mp hw_i₀_ext).2 (x i₀)
      (mem_closedBall_zero_iff.mpr (hxi₀_le.trans hx_le)) (y i₀)
      (mem_closedBall_zero_iff.mpr (hyi₀_le.trans hy_le)) ⟨a, b, ha, hb, hab, hcoord_combo⟩
    ext i; by_cases hi : i = i₀
    · subst hi; exact hxi₀_eq
    · rw [norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ norm_nonneg (x j)).mp
        hrest_x i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)), hzero i hi]

/-- Equivalent basis-vector characterization of extreme points of the closed unit ball of
`PiLp 1 (fun _ : ι ↦ 𝕜)`: `w` is an extreme point if and only if
`w = c • PiLp.basisFun 1 𝕜 ι i` for some `i : ι` and unimodular `c : 𝕜` (`‖c‖ = 1`). -/
theorem mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun {ι 𝕜 : Type*} [Fintype ι]
    [Nonempty ι] [RCLike 𝕜] {w : PiLp 1 (fun _ : ι ↦ 𝕜)} :
    w ∈ (Metric.closedBall (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1).extremePoints ℝ ↔
      ∃ (i : ι) (c : 𝕜), ‖c‖ = 1 ∧ w = c • PiLp.basisFun 1 𝕜 ι i := by
  classical
  rw [mem_extremePoints_closedBall_piLp_one_iff]
  constructor
  · rintro ⟨i₀, hi₀_norm, hzero⟩
    refine ⟨i₀, w i₀, hi₀_norm, ?_⟩
    ext j; by_cases hj : j = i₀
    · subst hj; simp [PiLp.basisFun_apply]
    · simp [PiLp.basisFun_apply, hzero j hj, hj]
  · rintro ⟨i₀, c, hc_norm, rfl⟩
    exact ⟨i₀, by simp [PiLp.basisFun_apply, hc_norm],
      fun j hj ↦ by simp [PiLp.basisFun_apply, hj]⟩

/-- Every finite-dimensional real `ℓ_1` space `PiLp 1 (fun _ : ι ↦ ℝ)` is polyhedral. -/
theorem isPolyhedral_piLp_one_real {ι : Type*} [Fintype ι] :
    IsPolyhedral (PiLp 1 (fun _ : ι ↦ ℝ)) := by
  by_cases hne : Nonempty ι
  · rw [isPolyhedral_iff]
    refine (((Set.toFinite (Set.univ : Set ι)).prod (Set.toFinite ({-1, 1} : Set ℝ))).image
      (fun p : ι × ℝ ↦ p.2 • PiLp.basisFun 1 ℝ ι p.1)).subset fun w hw ↦ ?_
    obtain ⟨i, c, hc, rfl⟩ := mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun.mp hw
    rw [Real.norm_eq_abs, abs_eq zero_le_one] at hc
    exact ⟨(i, c), ⟨Set.mem_univ i, by rcases hc with rfl | rfl <;> simp⟩, rfl⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    exact isPolyhedral_of_subsingleton

/-- Every nonempty finite-dimensional complex `ℓ_1` space `PiLp 1 (fun _ : ι ↦ ℂ)` is not
polyhedral. -/
theorem not_isPolyhedral_piLp_one_complex {ι : Type*} [Fintype ι] [Nonempty ι] :
    ¬ IsPolyhedral (PiLp 1 (fun _ : ι ↦ ℂ)) := by
  classical
  rw [isPolyhedral_iff]
  have hinf : ((Metric.closedBall (0 : ℂ) 1).extremePoints ℝ).Infinite := by
    simpa [isPolyhedral_iff] using not_isPolyhedral_complex
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hinj : Function.Injective (fun c : ℂ ↦ c • PiLp.basisFun 1 ℂ ι i₀) := fun c₁ c₂ h ↦ by
    simpa [PiLp.basisFun_apply] using congrArg (fun v : PiLp 1 (fun _ : ι ↦ ℂ) ↦ v i₀) h
  refine (hinf.image hinj.injOn).mono (Set.image_subset_iff.mpr fun c hc ↦ ?_)
  rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere, mem_sphere_zero_iff_norm] at hc
  exact mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun.mpr ⟨i₀, c, hc, rfl⟩

/-- Polar decomposition of any vector `w : PiLp 1 (fun _ : ι ↦ 𝕜)` along `PiLp.basisFun 1 𝕜 ι`
with weights `‖w i‖` summing to `‖w‖` and unimodular phase factors `d : ι → 𝕜` (`‖d i‖ = 1`). -/
theorem piLp_one_eq_sum_norm_smul_basisFun {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (w : PiLp 1 (fun _ : ι ↦ 𝕜)) :
    ∃ d : ι → 𝕜, (∀ i : ι, ‖d i‖ = 1) ∧
      (∑ i : ι, ‖w i‖ = ‖w‖) ∧
      w = ∑ i : ι, ‖w i‖ • (d i • PiLp.basisFun 1 𝕜 ι i) := by
  classical
  let d : ι → 𝕜 := fun i ↦ if w i = 0 then 1 else (‖w i‖ : 𝕜)⁻¹ * w i
  have hd_norm : ∀ i : ι, ‖d i‖ = 1 := fun i ↦ by
    dsimp only [d]; by_cases hw0 : w i = 0
    · simp [hw0]
    · simp only [hw0, ↓reduceIte, norm_mul, norm_inv, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  refine ⟨d, hd_norm, (PiLp.norm_eq_of_L1 w).symm, ?_⟩
  have hterm (i : ι) :
      ‖w i‖ • (d i • PiLp.basisFun 1 𝕜 ι i) = w i • PiLp.basisFun 1 𝕜 ι i := by
    rw [← algebraMap_smul 𝕜, smul_smul]; congr 1
    dsimp only [d]; by_cases hw0 : w i = 0
    · simp [hw0]
    · simp only [hw0, ↓reduceIte, ← mul_assoc]
      rw [mul_inv_cancel₀ (RCLike.ofReal_ne_zero (K := 𝕜).mpr (norm_ne_zero_iff.mpr hw0)), one_mul]
  simp only [hterm]
  exact ((PiLp.basisFun 1 𝕜 ι).sum_repr w).symm

/-- Every unit-sphere vector `w ∈ Metric.sphere (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1` is an explicit
convex combination `∑ i, ‖w i‖ • (d i • PiLp.basisFun 1 𝕜 ι i)` of unimodular multiples of the
standard basis vectors with weights `‖w i‖` summing to `1`. -/
theorem exists_convex_comb_basisFun_of_mem_sphere_piLp_one {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    {w : PiLp 1 (fun _ : ι ↦ 𝕜)} (hw : w ∈ Metric.sphere (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1) :
    ∃ d : ι → 𝕜, (∀ i : ι, ‖d i‖ = 1) ∧
      (∑ i : ι, ‖w i‖ = 1) ∧
      w = ∑ i : ι, ‖w i‖ • (d i • PiLp.basisFun 1 𝕜 ι i) := by
  obtain ⟨d, hd, hsum, hdecomp⟩ := piLp_one_eq_sum_norm_smul_basisFun w
  exact ⟨d, hd, hsum.trans (mem_sphere_zero_iff_norm.mp hw), hdecomp⟩

/-- Every unit-sphere vector of `PiLp 1 (fun _ : ι ↦ 𝕜)` belongs to the real convex hull of the
extreme points of the closed unit ball. -/
theorem sphere_piLp_one_subset_convexHull_extremePoints {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] :
    Metric.sphere (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1 ⊆
      convexHull ℝ ((Metric.closedBall (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1).extremePoints ℝ) := by
  intro w hw
  by_cases hne : Nonempty ι
  · obtain ⟨d, hd, hsum, hdecomp⟩ := exists_convex_comb_basisFun_of_mem_sphere_piLp_one hw
    rw [hdecomp]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ norm_nonneg (w i)) hsum fun i _ ↦
      subset_convexHull ℝ _
        (mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun.mpr ⟨i, d i, hd i, rfl⟩)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hnorm := mem_sphere_zero_iff_norm.mp hw
    rw [Subsingleton.elim w 0, norm_zero] at hnorm
    exact absurd hnorm zero_ne_one

/-- Every vector in the closed unit ball of `PiLp 1 (fun _ : ι ↦ 𝕜)` belongs to the real convex
hull of its extreme points. -/
theorem closedBall_piLp_one_subset_convexHull_extremePoints {ι 𝕜 : Type*} [Fintype ι]
    [RCLike 𝕜] :
    Metric.closedBall (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1 ⊆
      convexHull ℝ ((Metric.closedBall (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1).extremePoints ℝ) := by
  intro w hw
  by_cases hne : Nonempty ι
  · have : Nontrivial (PiLp 1 (fun _ : ι ↦ 𝕜)) := piLp_one_nontrivial
    obtain ⟨e, he_norm, t, ht, hw_eq⟩ :=
      exists_convex_comb_unit_of_norm_le_one (mem_closedBall_zero_iff.mp hw)
    rw [hw_eq]
    exact (convex_convexHull ℝ _)
      (sphere_piLp_one_subset_convexHull_extremePoints (mem_sphere_zero_iff_norm.mpr he_norm))
      (sphere_piLp_one_subset_convexHull_extremePoints
        (mem_sphere_zero_iff_norm.mpr (by simpa using he_norm)))
      ht.1 (sub_nonneg.2 ht.2) (add_sub_cancel _ _)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [Subsingleton.elim w 0]
    exact subset_convexHull ℝ _ (by simp [extremePoints_closedBall_piLp_one_empty])

/-- The closed unit ball of `PiLp 1 (fun _ : ι ↦ 𝕜)` equals the real convex hull of its extreme
points. -/
theorem closedBall_piLp_one_eq_convexHull_extremePoints {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] :
    Metric.closedBall (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1 =
      convexHull ℝ ((Metric.closedBall (0 : PiLp 1 (fun _ : ι ↦ 𝕜)) 1).extremePoints ℝ) :=
  Set.Subset.antisymm closedBall_piLp_one_subset_convexHull_extremePoints
    (convexHull_min extremePoints_subset (convex_closedBall _ _))

end LOneExtremePoints

/-! ### Explicit `[Nontrivial]` positive and negative witnesses -/

section ConcreteWitnesses

/-- On `Fin 2 → ℝ`, `![1, -1]` is an extreme point of the closed unit ball whereas `![1, 0]` lies
on the unit sphere without being extreme; moreover `Fin 2 → ℝ` is polyhedral. -/
theorem exists_extremePoints_closedBall_witness_fin2_real :
    ∃ u v : Fin 2 → ℝ,
      u ∈ (Metric.closedBall (0 : Fin 2 → ℝ) 1).extremePoints ℝ ∧
      v ∈ Metric.sphere (0 : Fin 2 → ℝ) 1 ∧
      v ∉ (Metric.closedBall (0 : Fin 2 → ℝ) 1).extremePoints ℝ ∧
      IsPolyhedral (Fin 2 → ℝ) := by
  let u : Fin 2 → ℝ := ![(1 : ℝ), -1]
  let v : Fin 2 → ℝ := ![(1 : ℝ), 0]
  refine ⟨u, v, mem_extremePoints_closedBall_pi_iff.mpr fun i ↦ by fin_cases i <;> simp [u], ?_,
    fun hv ↦ by simpa [v] using mem_extremePoints_closedBall_pi_iff.mp hv 1, isPolyhedral_pi_real⟩
  rw [mem_sphere_zero_iff_norm]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    fin_cases i <;> simp [v]) (by simpa [v] using norm_le_pi_norm v 0)

/-- On `Fin 2 → ℂ`, `![1, Complex.I]` is an extreme point of the closed unit ball whereas
`![1, 0]` lies on the unit sphere without being extreme; moreover `Fin 2 → ℂ` is not polyhedral. -/
theorem exists_extremePoints_closedBall_witness_fin2_complex :
    ∃ u v : Fin 2 → ℂ,
      u ∈ (Metric.closedBall (0 : Fin 2 → ℂ) 1).extremePoints ℝ ∧
      v ∈ Metric.sphere (0 : Fin 2 → ℂ) 1 ∧
      v ∉ (Metric.closedBall (0 : Fin 2 → ℂ) 1).extremePoints ℝ ∧
      ¬ IsPolyhedral (Fin 2 → ℂ) := by
  let u : Fin 2 → ℂ := ![(1 : ℂ), Complex.I]
  let v : Fin 2 → ℂ := ![(1 : ℂ), 0]
  refine ⟨u, v, mem_extremePoints_closedBall_pi_iff.mpr fun i ↦ by fin_cases i <;> simp [u], ?_,
    fun hv ↦ by simpa [v] using mem_extremePoints_closedBall_pi_iff.mp hv 1,
    not_isPolyhedral_pi_complex⟩
  rw [mem_sphere_zero_iff_norm]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    fin_cases i <;> simp [v]) (by simpa [v] using norm_le_pi_norm v 0)

/-- On `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, `PiLp.basisFun 1 ℝ (Fin 2) 0` is an extreme point whereas
`(1 / 2) • e₀ + (1 / 2) • e₁` lies on the unit sphere without being extreme; moreover
`PiLp 1 (fun _ : Fin 2 ↦ ℝ)` is polyhedral. -/
theorem exists_extremePoints_closedBall_witness_piLp_one_fin2_real :
    ∃ u v : PiLp 1 (fun _ : Fin 2 ↦ ℝ),
      u ∈ (Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1).extremePoints ℝ ∧
      v ∈ Metric.sphere (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1 ∧
      v ∉ (Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1).extremePoints ℝ ∧
      IsPolyhedral (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
  let e0 := PiLp.basisFun 1 ℝ (Fin 2) 0
  let e1 := PiLp.basisFun 1 ℝ (Fin 2) 1
  let v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := ((1 : ℝ) / 2) • e0 + ((1 : ℝ) / 2) • e1
  refine ⟨e0, v, mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun.mpr
      ⟨0, 1, by simp, by simp [e0]⟩, ?_, ?_, isPolyhedral_piLp_one_real⟩
  · rw [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    have h0 : v 0 = (1 : ℝ) / 2 := by simp [v, e0, e1, PiLp.basisFun_apply]
    have h1 : v 1 = (1 : ℝ) / 2 := by simp [v, e0, e1, PiLp.basisFun_apply]
    rw [h0, h1]; norm_num
  · intro hv
    obtain ⟨i₀, _, hzero⟩ := mem_extremePoints_closedBall_piLp_one_iff.mp hv
    fin_cases i₀
    · simpa [v, e0, e1, PiLp.basisFun_apply] using hzero 1 (by decide)
    · simpa [v, e0, e1, PiLp.basisFun_apply] using hzero 0 (by decide)

/-- On `PiLp 1 (fun _ : Fin 2 ↦ ℂ)`, `Complex.I • PiLp.basisFun 1 ℂ (Fin 2) 0` is an extreme point
whereas `(1 / 2) • e₀ + (1 / 2) • e₁` lies on the unit sphere without being extreme; moreover
`PiLp 1 (fun _ : Fin 2 ↦ ℂ)` is not polyhedral. -/
theorem exists_extremePoints_closedBall_witness_piLp_one_fin2_complex :
    ∃ u v : PiLp 1 (fun _ : Fin 2 ↦ ℂ),
      u ∈ (Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℂ)) 1).extremePoints ℝ ∧
      v ∈ Metric.sphere (0 : PiLp 1 (fun _ : Fin 2 ↦ ℂ)) 1 ∧
      v ∉ (Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℂ)) 1).extremePoints ℝ ∧
      ¬ IsPolyhedral (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) := by
  let e0 := PiLp.basisFun 1 ℂ (Fin 2) 0
  let e1 := PiLp.basisFun 1 ℂ (Fin 2) 1
  let v : PiLp 1 (fun _ : Fin 2 ↦ ℂ) := ((1 : ℝ) / 2) • e0 + ((1 : ℝ) / 2) • e1
  refine ⟨Complex.I • e0, v, mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun.mpr
      ⟨0, Complex.I, Complex.norm_I, rfl⟩, ?_, ?_, not_isPolyhedral_piLp_one_complex⟩
  · rw [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    have h0 : v 0 = (1 / 2 : ℂ) := by simp [v, e0, e1, PiLp.basisFun_apply, Complex.real_smul]
    have h1 : v 1 = (1 / 2 : ℂ) := by simp [v, e0, e1, PiLp.basisFun_apply, Complex.real_smul]
    rw [h0, h1]; norm_num
  · intro hv
    obtain ⟨i₀, _, hzero⟩ := mem_extremePoints_closedBall_piLp_one_iff.mp hv
    fin_cases i₀
    · simpa [v, e0, e1, PiLp.basisFun_apply] using hzero 1 (by decide)
    · simpa [v, e0, e1, PiLp.basisFun_apply] using hzero 0 (by decide)

end ConcreteWitnesses

end NormedSpace
