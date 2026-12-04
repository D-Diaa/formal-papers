/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.Geometry.Integral.BesicovitchProjection
public import PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import PaperLib.Geometry.Integral.PureUnrectifiability
import PaperLib.MeasureTheory.Geometric.FedererProjection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Besicovitch–Federer Projection Theorem and Sharpness Witnesses

This module formalizes $1$-dimensional orthogonal line projections `MeasureTheory.dirProj` and
scalar coordinate projections `MeasureTheory.dirProjCoord` along unit directions
$\theta \in \mathbb{S}^{d-1} \subseteq \mathbb{R}^d$, together with the **Besicovitch–Federer
projection theorem** characterizing pure $1$-unrectifiability via $\sigma^{d-1}$-almost-every
directional projection (where $\sigma^{d-1}$ is the unnormalized spherical measure
`Measure.toSphere volume`, with total mass $2\pi$ on $\mathbb{S}^1$), unconditional theorems under
standard Lean axioms, sharpness witnesses, and dimensional bridges:

1. **Directional Projections & Measure Preservation**:
   - `MeasureTheory.dirProj` and `MeasureTheory.dirProjCoord`: orthogonal projection onto
     $\mathrm{span}_{\mathbb{R}}\{\theta\}$ and scalar inner-product coordinate
     $x \mapsto \langle \theta, x \rangle$ for $\theta \in \mathbb{S}^{d-1}$.
   - `MeasureTheory.hausdorffMeasure_one_image_dirProj_eq_dirProjCoord`: equality of
     $1$-dimensional Hausdorff measures $\mathcal{H}^1(P_\theta(E)) = \mathcal{H}^1(\pi_\theta(E))$
     via the canonical linear isometry $\mathbb{R} \simeq_{\mathrm{li}}
     \mathrm{span}_{\mathbb{R}}\{\theta\}$.

2. **Unconditional Theorems & Sharpness Witnesses (under standard Lean axioms)**:
   - `MeasureTheory.purelyUnrectifiable_one_of_ae_dirProj_eq_zero` and
     `MeasureTheory.exists_dirProj_pos_of_not_purelyUnrectifiable_unconditional`: for any
     $d \in \mathbb{N}$ and arbitrary $E \subseteq \mathbb{R}^d$, $\sigma^{d-1}$-almost-every
     nullity of $\mathcal{H}^1(P_\theta(E))$ implies pure $1$-unrectifiability of $E$ (and hence
     any non-purely-$1$-unrectifiable set admits a positive-length directional projection).
   - `MeasureTheory.besicovitch_federer_fin_two_iff`: full planar equivalence ($d = 2$) under
     $\mathcal{H}^1(E) < \infty$, bridged from `ae_hausdorffMeasure_one_image_lineProj_eq_zero` via
     `complexEuclideanEquiv` and `map_polarUnitVec_restrict_Ioc_eq_toSphere`.
   - `MeasureTheory.besicovitch_federer_le_one_iff`: unconditional low-dimensional equivalence
     ($d \le 1$).
   - `MeasureTheory.unitSegment2D` and `MeasureTheory.cantorCarpet2D`: compact Borel witnesses
     showing necessity of pure $1$-unrectifiability and of $\mathcal{H}^1(E) < \infty$,
     respectively.

3. **Conditional Higher-Dimensional Bridge & Federer's $d$-Lines Theorem**:
   - `MeasureTheory.BesicovitchFedererProjection` and
     `MeasureTheory.besicovitchFedererProjection_of_le_two`: specification of the
     Besicovitch–Federer projection property in dimension $d$, proved unconditionally here for
     $d \le 2$ and kept as an explicit conditional hypothesis for $d \ge 3$.
   - `MeasureTheory.besicovitch_federer_iff`, `MeasureTheory.federer_dLines_forward`,
     `MeasureTheory.federer_dLines_iff_fin_two`, and `MeasureTheory.federer_dLines_iff`:
     Federer's $d$-lines projection theorem (unconditional in the forward direction for all $d$,
     unconditionally bidirectional for $d = 2$, and conditional on
     `BesicovitchFedererProjection d` for $d \ge 3$).

## Main definitions

- `MeasureTheory.dirProj`, `MeasureTheory.dirProjCoord`: orthogonal line projection and signed
  scalar coordinate projection along a unit vector $\theta \in \mathbb{S}^{d-1}$.
- `MeasureTheory.unitSegment2D`, `MeasureTheory.cantorCarpet2D`: planar sharpness witnesses for pure
  $1$-unrectifiability and finite $\mathcal{H}^1$-measure.
- `MeasureTheory.BesicovitchFedererProjection`: specification of the Besicovitch–Federer projection
  property in dimension $d$ (established unconditionally here for $d \le 2$).

## Main results

- `MeasureTheory.hausdorffMeasure_one_image_dirProj_eq_dirProjCoord`,
  `MeasureTheory.hausdorffMeasure_one_image_dirProj_eq_volume_dirProjCoord`,
  `MeasureTheory.hausdorffMeasure_one_image_dirProj_le`: isometric $\mathcal{H}^1$ preservation and
  $1$-Lipschitz bound.
- `MeasureTheory.purelyUnrectifiable_one_of_ae_dirProj_eq_zero`,
  `MeasureTheory.exists_dirProj_pos_of_not_purelyUnrectifiable_unconditional`,
  `MeasureTheory.besicovitch_federer_fin_two_iff`,
  `MeasureTheory.besicovitch_federer_le_one_iff`: unconditional Besicovitch–Federer theorems under
  standard Lean axioms.
- `MeasureTheory.isCompact_unitSegment2D`, `MeasureTheory.isCompact_cantorCarpet2D`,
  `MeasureTheory.not_ae_dirProj_eq_zero_unitSegment2D`,
  `MeasureTheory.not_ae_dirProj_eq_zero_cantorCarpet2D`: sharpness witnesses.
- `MeasureTheory.besicovitchFedererProjection_of_le_two`, `MeasureTheory.besicovitch_federer_iff`,
  `MeasureTheory.exists_dirProj_pos_of_not_purelyUnrectifiable_fin_two`,
  `MeasureTheory.exists_dirProj_pos_of_not_purelyUnrectifiable`,
  `MeasureTheory.federer_dLines_forward`, `MeasureTheory.federer_dLines_iff_fin_two`,
  `MeasureTheory.federer_dLines_iff`: dimensional bridge and Federer's $d$-lines theorem.

## References

- A. S. Besicovitch, *On the fundamental geometrical properties of linearly measurable plane sets
  of points (II)*, Math. Ann. **115** (1938), 296–329, `doi:10.1007/bf01448943`; *(III)*,
  Math. Ann. **116** (1939), 349–357, `doi:10.1007/bf01597361`.
- H. Federer, *The $(\varphi, k)$ rectifiable subsets of $n$ space*, Trans. Amer. Math. Soc. **62**
  (1947), 114–192, `doi:10.1090/s0002-9947-1947-0022594-3`; *Geometric Measure Theory*,
  Springer (1969/1996), §3.3.13, `doi:10.1007/978-3-642-62010-2`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Univ. Press (1995),
  Theorem 18.1, `doi:10.1017/CBO9780511623813`, ISBN `0-521-46576-1`.
-/

public section

namespace MeasureTheory

open Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Directional Projections and Isometric Measure Preservation -/

section DirectionalProjections

/-- Orthogonal projection onto the $1$-dimensional subspace spanned by a unit direction
$\theta \in \mathbb{S}^{d-1} \subseteq \mathbb{R}^d$. -/
@[expose] noncomputable def dirProj {d : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  Submodule.starProjection (Submodule.span ℝ {(θ : EuclideanSpace ℝ (Fin d))})

/-- Signed scalar orthogonal projection coordinate $x \mapsto \langle \theta, x \rangle$ along a
unit direction $\theta \in \mathbb{S}^{d-1} \subseteq \mathbb{R}^d$. -/
@[expose] noncomputable def dirProjCoord {d : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  innerSL ℝ (θ : EuclideanSpace ℝ (Fin d))

/-- Definitional unfolding of `MeasureTheory.dirProj`. -/
lemma dirProj_def {d : ℕ} (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    dirProj θ = Submodule.starProjection (Submodule.span ℝ {(θ : EuclideanSpace ℝ (Fin d))}) :=
  rfl

/-- Definitional unfolding of `MeasureTheory.dirProjCoord`. -/
lemma dirProjCoord_def {d : ℕ} (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    dirProjCoord θ = innerSL ℝ (θ : EuclideanSpace ℝ (Fin d)) :=
  rfl

/-- Evaluation of `MeasureTheory.dirProjCoord` as the real inner product
$\langle \theta, x \rangle$. -/
@[simp, grind =]
theorem dirProjCoord_apply {d : ℕ} (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    dirProjCoord θ x = ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫ :=
  rfl

/-- Evaluation of `MeasureTheory.dirProj` as $\langle \theta, x \rangle \theta$. -/
@[simp, grind =]
theorem dirProj_apply {d : ℕ} (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    dirProj θ x = ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫ • (θ : EuclideanSpace ℝ (Fin d)) :=
  Submodule.starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere θ) x

/-- Expresses `MeasureTheory.dirProj` in terms of `MeasureTheory.dirProjCoord`. -/
theorem dirProj_eq_dirProjCoord_smul {d : ℕ} (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    dirProj θ x = dirProjCoord θ x • (θ : EuclideanSpace ℝ (Fin d)) :=
  dirProj_apply θ x

/-- Cauchy–Schwarz bound $|\langle \theta, x \rangle| \le \|x\|$ for `dirProjCoord`. -/
theorem abs_dirProjCoord_le_norm {d : ℕ} (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    |dirProjCoord θ x| ≤ ‖x‖ := by
  rw [dirProjCoord_apply]
  exact (abs_real_inner_le_norm (θ : EuclideanSpace ℝ (Fin d)) x).trans_eq
    (by rw [norm_eq_of_mem_sphere θ, one_mul])

/-- Every scalar projection `dirProjCoord θ` is $1$-Lipschitz. -/
theorem lipschitzWith_dirProjCoord {d : ℕ} (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    LipschitzWith 1 (dirProjCoord θ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, ← map_sub, NNReal.coe_one, one_mul, dist_eq_norm]
    exact abs_dirProjCoord_le_norm θ (x - y)

/-- Every orthogonal projection `dirProj θ` is $1$-Lipschitz. -/
theorem lipschitzWith_dirProj {d : ℕ} (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    LipschitzWith 1 (dirProj θ) := by
  rw [dirProj_def]
  exact Submodule.lipschitzWith_starProjection _

/-- Orthogonal projection onto the line spanned by a unit direction $\theta \in \mathbb{S}^{d-1}$
preserves $1$-dimensional Hausdorff measure relative to the scalar coordinate projection
`dirProjCoord θ`. -/
theorem hausdorffMeasure_one_image_dirProj_eq_dirProjCoord {d : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    μH[1] (dirProj θ '' E) = μH[1] (dirProjCoord θ '' E) := by
  let e : ℝ ≃ₗᵢ[ℝ] Submodule.span ℝ {(θ : EuclideanSpace ℝ (Fin d))} :=
    LinearIsometryEquiv.toSpanUnitSingleton (θ : EuclideanSpace ℝ (Fin d))
      (norm_eq_of_mem_sphere θ)
  have himg : dirProj θ '' E = (Subtype.val ∘ e) '' (dirProjCoord θ '' E) := by
    ext y
    simp only [Set.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨dirProjCoord θ x, ⟨x, hx, rfl⟩, ?_⟩
      simp [e, dirProj_apply, dirProjCoord_apply]
    · rintro ⟨t, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      simp [e, dirProj_apply, dirProjCoord_apply]
  rw [himg]
  exact (isometry_subtype_coe.comp e.isometry).hausdorffMeasure_image (Or.inl zero_le_one) _

/-- Expresses $\mathcal{H}^1(\mathrm{dirProj}\,\theta(E))$ as $1$-dimensional Lebesgue measure of
`dirProjCoord θ '' E`. -/
theorem hausdorffMeasure_one_image_dirProj_eq_volume_dirProjCoord {d : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    μH[1] (dirProj θ '' E) = volume (dirProjCoord θ '' E) := by
  rw [hausdorffMeasure_one_image_dirProj_eq_dirProjCoord, hausdorffMeasure_real]

/-- The $1$-dimensional Hausdorff measure of `dirProj θ '' E` never exceeds $\mathcal{H}^1(E)$. -/
theorem hausdorffMeasure_one_image_dirProj_le {d : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    μH[1] (dirProj θ '' E) ≤ μH[1] E := by
  simpa using (lipschitzWith_dirProj θ).hausdorffMeasure_image_le zero_le_one E

end DirectionalProjections

/-! ### 2. Unconditional Besicovitch–Federer Theorems under standard Lean axioms -/

section UnconditionalTheorems

/-- **Unconditional zero-projection sufficiency for pure $1$-unrectifiability**: for any dimension
$d \in \mathbb{N}$ and any (not necessarily Borel measurable and not necessarily
$\mathcal{H}^1$-finite) subset $E \subseteq \mathbb{R}^d$, if $\mathcal{H}^1(P_\theta(E)) = 0$
for $\sigma^{d-1}$-almost every $\theta \in \mathbb{S}^{d-1}$, then $E$ is purely
$1$-unrectifiable. -/
theorem purelyUnrectifiable_one_of_ae_dirProj_eq_zero {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hae : ∀ᵐ θ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      μH[1] (dirProj θ '' E) = 0) :
    PurelyUnrectifiable 1 E := by
  rw [purelyUnrectifiable_one_iff]
  rintro g ⟨K, hg⟩
  by_contra hne
  -- Step 1: Isolate a positive-measure regular subset where `‖deriv g t‖ ≥ 1 / (m + 1)`.
  let P_reg : Set ℝ := {t : ℝ | g t ∈ E ∧ DifferentiableAt ℝ g t ∧ deriv g t ≠ 0}
  have hPreg_pos : 0 < volume P_reg :=
    volume_preimage_differentiableAt_deriv_ne_zero_pos hg (pos_iff_ne_zero.mpr hne)
  let Pm : ℕ → Set ℝ := fun m ↦ {t : ℝ | t ∈ P_reg ∧ ((m : ℝ) + 1)⁻¹ ≤ ‖deriv g t‖}
  have hcov_m : P_reg ⊆ ⋃ m : ℕ, Pm m := fun t ht ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖deriv g t‖⁻¹
    exact Set.mem_iUnion.mpr ⟨m, ht,
      inv_le_of_inv_le₀ (norm_pos_iff.mpr ht.2.2) (hm.le.trans (by linarith))⟩
  obtain ⟨m, hm_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (fun h0 ↦ hPreg_pos.ne' (measure_mono_null hcov_m h0))
  -- Step 2: Localize to a positive-measure piece `T` approximated by `v₀ = deriv g y₀`.
  set s : Set ℝ := Pm m
  set ε_real : ℝ := (8 * ((m : ℝ) + 1))⁻¹
  have hc_pos : 0 < ε_real := by positivity
  let ε : ℝ≥0 := ⟨ε_real, hc_pos.le⟩
  have hε_ne : ε ≠ 0 := NNReal.coe_ne_zero.mp hc_pos.ne'
  let f' : ℝ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g t)
  obtain ⟨t_part, A_lin, -, -, hs_cov, hap, hval⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt g s f'
      (fun t ht ↦ ht.1.2.1.hasDerivAt.hasFDerivAt.hasFDerivWithinAt) (fun _ ↦ ε) (fun _ ↦ hε_ne)
  obtain ⟨n, hn_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (fun h0 ↦ hm_pos.ne' (measure_mono_null
      (Set.inter_iUnion _ _ ▸ Set.subset_inter Subset.rfl hs_cov) h0))
  obtain ⟨y₀, hy₀, hAn⟩ := hval (nonempty_of_measure_ne_zero hm_pos.ne') n
  set T : Set ℝ := s ∩ t_part n
  set v₀ : EuclideanSpace ℝ (Fin d) := deriv g y₀
  have h8ε : 8 * ε_real ≤ ‖v₀‖ := by
    have heq : 8 * ε_real = ((m : ℝ) + 1)⁻¹ := by dsimp [ε_real]; field_simp
    exact heq.trans_le hy₀.2
  have hv₀_pos : 0 < ‖v₀‖ := by linarith
  have hlin : ∀ x ∈ T, ∀ y ∈ T, ‖g x - g y - (x - y) • v₀‖ ≤ ε_real * |x - y| := by
    intro x hx y hy
    have hraw := hap n x hx y hy
    rwa [hAn, show f' y₀ (x - y) = (x - y) • v₀ by
        simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, f', v₀],
      show (ε : ℝ) = ε_real from rfl, Real.norm_eq_abs] at hraw
  -- Step 3: Build a nonempty open cap `J ⊆ S^{d-1}` around `‖v₀‖⁻¹ • v₀` with positive measure.
  have hθ₀_norm : ‖‖v₀‖⁻¹ • v₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₀_pos),
      inv_mul_cancel₀ hv₀_pos.ne']
  let θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨‖v₀‖⁻¹ • v₀, mem_sphere_zero_iff_norm.mpr hθ₀_norm⟩
  let J : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {θ | 2 * ε_real < |⟪(θ : EuclideanSpace ℝ (Fin d)), v₀⟫|}
  have hcont : Continuous
      (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        |⟪(θ : EuclideanSpace ℝ (Fin d)), v₀⟫|) :=
    (continuous_subtype_val.inner continuous_const).abs
  have hJ_open : IsOpen J := isOpen_lt continuous_const hcont
  have hθ₀_inner : ⟪(θ₀ : EuclideanSpace ℝ (Fin d)), v₀⟫ = ‖v₀‖ := by
    change ⟪‖v₀‖⁻¹ • v₀, v₀⟫ = ‖v₀‖
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hv₀_pos.ne', one_mul]
  have hθ₀J : θ₀ ∈ J := by
    rw [Set.mem_ofPred_eq, hθ₀_inner, abs_of_pos hv₀_pos]
    linarith
  have hJ_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere J :=
    hJ_open.measure_pos _ ⟨θ₀, hθ₀J⟩
  -- Step 4: Show `dirProjCoord θ ∘ g` expands `T` for every `θ ∈ J`, giving positive measure.
  have hJ_sub : J ⊆ {θ | μH[1] (dirProj θ '' E) ≠ 0} := by
    intro θ hθ
    rw [Set.mem_ofPred_eq] at hθ
    let h : ℝ → ℝ := fun x ↦ dirProjCoord θ (g x)
    have hanti : ∀ x ∈ T, ∀ y ∈ T, ε_real * dist x y ≤ dist (h x) (h y) := by
      intro x hx y hy
      have hdecomp : h x - h y =
          dirProjCoord θ (g x - g y - (x - y) • v₀) + (x - y) * dirProjCoord θ v₀ := by
        dsimp only [h]
        rw [← map_sub, ← smul_eq_mul, ← map_smul, ← map_add, sub_add_cancel]
      have hrem : |dirProjCoord θ (g x - g y - (x - y) • v₀)| ≤ ε_real * |x - y| :=
        (abs_dirProjCoord_le_norm θ _).trans (hlin x hx y hy)
      have hmain : 2 * ε_real * |x - y| ≤ |(x - y) * dirProjCoord θ v₀| := by
        rw [abs_mul, mul_comm |x - y|, dirProjCoord_apply]
        exact mul_le_mul_of_nonneg_right hθ.le (abs_nonneg _)
      have hrev := abs_sub_abs_le_abs_sub ((x - y) * dirProjCoord θ v₀)
        (-dirProjCoord θ (g x - g y - (x - y) • v₀))
      rw [sub_neg_eq_add, add_comm ((x - y) * dirProjCoord θ v₀), ← hdecomp, abs_neg] at hrev
      rw [Real.dist_eq, Real.dist_eq]
      linarith
    have hvol_T : volume T ≤ ENNReal.ofReal ε_real⁻¹ * volume (h '' T) :=
      volume_le_of_mul_dist_le hc_pos hanti
    have hT_sub_E : h '' T ⊆ dirProjCoord θ '' E := by
      rintro _ ⟨x, hxT, rfl⟩
      exact ⟨g x, hxT.1.1.1, rfl⟩
    have hpos_meas : 0 < μH[1] (dirProj θ '' E) := by
      rw [hausdorffMeasure_one_image_dirProj_eq_volume_dirProjCoord]
      calc 0 < ENNReal.ofReal ε_real * volume T :=
            ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hn_pos.ne'
        _ ≤ ENNReal.ofReal ε_real * (ENNReal.ofReal ε_real⁻¹ * volume (dirProjCoord θ '' E)) :=
            mul_le_mul_right (hvol_T.trans (mul_le_mul_right (measure_mono hT_sub_E) _)) _
        _ = volume (dirProjCoord θ '' E) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
              ENNReal.ofReal_one, one_mul]
    exact hpos_meas.ne'
  exact hJ_pos.ne' (measure_mono_null hJ_sub (ae_iff.mp hae))

/-- **Unconditional existence of a positive-length directional projection in arbitrary dimension**:
for every $d \in \mathbb{N}$ and every (not necessarily Borel measurable and not necessarily
$\mathcal{H}^1$-finite) subset $E \subseteq \mathbb{R}^d$ that is not purely $1$-unrectifiable,
there exists a unit direction $\theta \in \mathbb{S}^{d-1}$ such that
$\mathcal{H}^1(P_\theta(E)) > 0$. -/
theorem exists_dirProj_pos_of_not_purelyUnrectifiable_unconditional {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hnot : ¬ PurelyUnrectifiable 1 E) :
    ∃ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      0 < μH[1] (dirProj θ '' E) := by
  by_contra! hall
  exact hnot (purelyUnrectifiable_one_of_ae_dirProj_eq_zero
    (ae_of_all _ fun θ ↦ nonpos_iff_eq_zero.mp (hall θ)))

private lemma ae_dirProj_eq_zero_iff_ae_lineProjCoord_eq_zero
    (E : Set (EuclideanSpace ℝ (Fin 2))) :
    (∀ᵐ u ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))),
        μH[1] (dirProj u '' E) = 0) ↔
      ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
        volume (lineProjCoord θ '' (complexEuclideanEquiv.symm '' E)) = 0 := by
  let φ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun θ ↦ ⟨polarUnitVec θ, polarUnitVec_mem_sphere θ⟩
  have hφ_meas : Measurable φ := (continuous_polarUnitVec.subtype_mk _).measurable
  have himg_eq : ∀ θ : ℝ,
      μH[1] (dirProj (φ θ) '' E) =
        volume (lineProjCoord θ '' (complexEuclideanEquiv.symm '' E)) := fun θ ↦ by
    rw [hausdorffMeasure_one_image_dirProj_eq_volume_dirProjCoord]
    congr 1
    rw [← Set.image_comp]
    congr 1
    ext x
    simp only [Function.comp_apply, dirProjCoord_apply, φ, lineProjCoord_eq_inner_polarUnitVec,
      complexEuclideanEquiv.apply_symm_apply]
  constructor
  · intro hu
    let N : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      {u | μH[1] (dirProj u '' E) ≠ 0}
    let M : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      toMeasurable (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere N
    have hM0 : (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere M = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp hu
    have hpre_M : (volume.restrict (Set.Ioc 0 (2 * Real.pi))) (φ ⁻¹' M) = 0 := by
      rw [← Measure.map_apply hφ_meas (measurableSet_toMeasurable _ N),
        map_polarUnitVec_restrict_Ioc_eq_toSphere]
      exact hM0
    rw [ae_iff]
    refine measure_mono_null (fun θ hθ ↦ ?_) hpre_M
    refine subset_toMeasurable _ N ?_
    rw [Set.mem_ofPred_eq, himg_eq θ]
    exact hθ
  · intro hθ
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let A : Set ℝ :=
      {θ | volume (lineProjCoord θ '' (complexEuclideanEquiv.symm '' E)) ≠ 0}
    have hA_Ioc : volume (A ∩ Set.Ioc 0 (2 * Real.pi)) = 0 := by
      rw [← Measure.restrict_apply' measurableSet_Ioc]
      exact ae_iff.mp hθ
    let B : Set ℝ := toMeasurable volume (A ∩ Set.Ioc 0 (2 * Real.pi))
    have hBm : MeasurableSet B := measurableSet_toMeasurable volume _
    have hB0 : volume B = 0 := by
      rw [measure_toMeasurable]
      exact hA_Ioc
    let e : Set.Ioc 0 (0 + 2 * Real.pi) ≃ᵐ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      (AddCircle.measurableEquivIoc (2 * Real.pi) 0).symm.trans
        TauCeti.circleSphereHomeomorph.toMeasurableEquiv
    have he_val : ∀ x : Set.Ioc 0 (0 + 2 * Real.pi), e x = φ x.1 := fun x ↦
      Subtype.ext (polarUnitVec_eq_circleSphereHomeomorph x.1).symm
    let T_sphere : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      e '' (Subtype.val ⁻¹' B)
    have hTm : MeasurableSet T_sphere := e.measurableSet_image.mpr (measurable_subtype_coe hBm)
    have hT0 : (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere T_sphere = 0 := by
      rw [← map_polarUnitVec_restrict_Ioc_eq_toSphere, Measure.map_apply hφ_meas hTm,
        Measure.restrict_apply' measurableSet_Ioc]
      refine measure_mono_null (fun θ ⟨hθT, hθI⟩ ↦ ?_) hB0
      let x : Set.Ioc 0 (0 + 2 * Real.pi) := ⟨θ, by simpa only [zero_add] using hθI⟩
      have hex : e x ∈ T_sphere := by
        rw [he_val x]
        exact hθT
      obtain ⟨y, hyB, hyx⟩ := hex
      have hxy : y = x := e.injective hyx
      rw [hxy] at hyB
      exact hyB
    rw [ae_iff]
    refine measure_mono_null (fun u hu ↦ ?_) hT0
    let x : Set.Ioc 0 (0 + 2 * Real.pi) := e.symm u
    have hux : φ x.1 = u := by rw [← he_val x]; exact e.apply_symm_apply u
    have hxI : x.1 ∈ Set.Ioc 0 (2 * Real.pi) := by simpa only [zero_add] using x.2
    have hxA : x.1 ∈ A := by
      rw [Set.mem_ofPred_eq, ← himg_eq x.1, hux]
      exact hu
    have hxB : x ∈ Subtype.val ⁻¹' B := subset_toMeasurable volume _ ⟨hxA, hxI⟩
    exact ⟨x, hxB, e.apply_symm_apply u⟩

/-- **Besicovitch's planar projection characterization** ($d = 2$, under standard Lean axioms):
for any (not necessarily Borel measurable) subset $E \subseteq \mathbb{R}^2$ satisfying
$\mathcal{H}^1(E) < \infty$, $E$ is purely $1$-unrectifiable if and only if
$\mathcal{H}^1(P_\theta(E)) = 0$ for $\sigma^1$-almost every unit direction
$\theta \in \mathbb{S}^1$. -/
theorem besicovitch_federer_fin_two_iff {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hfin : μH[1] E < ⊤) :
    PurelyUnrectifiable 1 E ↔
      ∀ᵐ θ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))),
        μH[1] (dirProj θ '' E) = 0 := by
  refine ⟨fun hpure ↦ ?_, purelyUnrectifiable_one_of_ae_dirProj_eq_zero⟩
  rw [ae_dirProj_eq_zero_iff_ae_lineProjCoord_eq_zero]
  have hpure_C : PurelyUnrectifiable 1 (complexEuclideanEquiv.symm '' E) :=
    complexEuclideanEquiv.symm.toIsometryEquiv.purelyUnrectifiable_image_iff.mpr hpure
  have hfin_C : μH[1] (complexEuclideanEquiv.symm '' E) < ⊤ := by
    rwa [complexEuclideanEquiv.symm.isometry.hausdorffMeasure_image (Or.inl zero_le_one)]
  exact ae_restrict_of_ae (ae_volume_image_lineProjCoord_eq_zero_real hpure_C hfin_C)

/-- **Unconditional Besicovitch–Federer equivalence in low dimensions** ($d \le 1$, in Lean with
standard axioms): for every $d \le 1$ and every subset $E \subseteq \mathbb{R}^d$, $E$ is purely
$1$-unrectifiable if and only if $\mathcal{H}^1(P_\theta(E)) = 0$ for $\sigma^{d-1}$-almost every
$\theta \in \mathbb{S}^{d-1}$. -/
theorem besicovitch_federer_le_one_iff {d : ℕ} (hd : d ≤ 1)
    {E : Set (EuclideanSpace ℝ (Fin d))} :
    PurelyUnrectifiable 1 E ↔
      ∀ᵐ θ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        μH[1] (dirProj θ '' E) = 0 := by
  refine ⟨fun hpure ↦ ?_, purelyUnrectifiable_one_of_ae_dirProj_eq_zero⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · have hemp : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      ⟨fun θ ↦ by
        have h0 : (θ : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
        have h1 : ‖(θ : EuclideanSpace ℝ (Fin 0))‖ = 1 := norm_eq_of_mem_sphere θ
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1⟩
    exact ae_of_all _ fun θ ↦ IsEmpty.elim hemp θ
  · have hvol0 : volume E = 0 := by
      simpa only [purelyUnrectifiable_euclideanSpace_iff] using hpure
    have hH0 : μH[1] E = 0 := by
      rw [← Measure.euclideanHausdorffMeasure_one,
        EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hvol0]
    refine ae_of_all _ fun θ ↦ nonpos_iff_eq_zero.mp ?_
    calc μH[1] (dirProj θ '' E) ≤ μH[1] E := hausdorffMeasure_one_image_dirProj_le θ E
      _ = 0 := hH0

end UnconditionalTheorems

/-! ### 3. Hypothesis-Sharpness Witnesses under standard Lean axioms -/

section SharpnessWitnesses

/-- The horizontal unit line segment $[0, 1] \times \{0\} \subseteq \mathbb{R}^2$ (coinciding
definitionally with `planarUnitSegment`). -/
@[expose] def unitSegment2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 0}

/-- Definitional unfolding of `MeasureTheory.unitSegment2D`. -/
lemma unitSegment2D_def :
    unitSegment2D = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 0} :=
  rfl

/-- Membership characterization for `MeasureTheory.unitSegment2D`. -/
@[simp, grind =]
theorem mem_unitSegment2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSegment2D ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 0 :=
  Iff.rfl

/-- Positive membership witness: $0 \in \mathrm{unitSegment2D}$. -/
theorem zero_mem_unitSegment2D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitSegment2D := by
  simp [mem_unitSegment2D_iff]

/-- Negative membership witness: $(0, 1) \notin \mathrm{unitSegment2D}$. -/
theorem secondCoord_one_notMem_unitSegment2D :
    !₂[(0 : ℝ), 1] ∉ unitSegment2D := by
  simp [mem_unitSegment2D_iff]

/-- `unitSegment2D` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_unitSegment2D : IsCompact unitSegment2D := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have himg : unitSegment2D = (fun t : ℝ ↦ t • e₀) '' Set.Icc (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨hx0, hx1⟩
      refine ⟨x 0, hx0, ?_⟩
      ext i
      fin_cases i
      · simp [e₀]
      · simpa [e₀] using hx1.symm
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by simpa [e₀] using ht, by simp [e₀]⟩
  rw [himg]
  exact isCompact_Icc.image (continuous_id.smul continuous_const)

/-- `unitSegment2D` is Borel measurable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurableSet_unitSegment2D : MeasurableSet unitSegment2D :=
  measurableSet_planarUnitSegment

/-- `unitSegment2D` has $1$-dimensional Hausdorff measure equal to $1$. -/
theorem hausdorffMeasure_one_unitSegment2D : μH[1] unitSegment2D = 1 := by
  rw [← Measure.euclideanHausdorffMeasure_one]
  exact euclideanHausdorffMeasure_planarUnitSegment

/-- `unitSegment2D` is not purely $1$-unrectifiable. -/
theorem not_purelyUnrectifiable_one_unitSegment2D : ¬ PurelyUnrectifiable 1 unitSegment2D :=
  not_purelyUnrectifiable_planarUnitSegment

/-- **Sharpness witness for pure $1$-unrectifiability**: `unitSegment2D` is Borel measurable with
$0 < \mathcal{H}^1(\mathrm{unitSegment2D}) = 1 < \infty$, yet $\mathcal{H}^1(P_\theta(E)) = 0$
fails to hold $\sigma^1$-almost everywhere. -/
theorem not_ae_dirProj_eq_zero_unitSegment2D :
    ¬ ∀ᵐ θ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))),
      μH[1] (dirProj θ '' unitSegment2D) = 0 :=
  fun hae ↦ not_purelyUnrectifiable_one_unitSegment2D
    (purelyUnrectifiable_one_of_ae_dirProj_eq_zero hae)

/-- The planar ternary Cantor carpet $\mathcal{C} \times \mathcal{C} \subseteq \mathbb{R}^2$,
realized as the image of `planarCantorCarpet` under `complexEuclideanEquiv`. -/
@[expose] noncomputable def cantorCarpet2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  complexEuclideanEquiv '' planarCantorCarpet

/-- Definitional unfolding of `MeasureTheory.cantorCarpet2D`. -/
lemma cantorCarpet2D_def :
    cantorCarpet2D = complexEuclideanEquiv '' planarCantorCarpet :=
  rfl

/-- Membership characterization for `MeasureTheory.cantorCarpet2D`. -/
@[simp, grind =]
theorem mem_cantorCarpet2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ cantorCarpet2D ↔ x 0 ∈ cantorSet ∧ x 1 ∈ cantorSet := by
  rw [cantorCarpet2D_def, complexEuclideanEquiv.image_eq_preimage_symm, Set.mem_preimage,
    mem_planarCantorCarpet_iff, complexEuclideanEquiv_symm_apply]
  simp

/-- Positive membership witness: $0 \in \mathrm{cantorCarpet2D}$. -/
theorem zero_mem_cantorCarpet2D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ cantorCarpet2D := by
  rw [cantorCarpet2D_def, ← map_zero complexEuclideanEquiv]
  exact Set.mem_image_of_mem _ zero_mem_planarCantorCarpet

/-- Negative membership witness: $(1/2, 0) \notin \mathrm{cantorCarpet2D}$. -/
theorem half_notMem_cantorCarpet2D :
    !₂[(1 / 2 : ℝ), 0] ∉ cantorCarpet2D := by
  rw [cantorCarpet2D_def, complexEuclideanEquiv.image_eq_preimage_symm, Set.mem_preimage,
    complexEuclideanEquiv_symm_apply]
  simpa using half_notMem_planarCantorCarpet

/-- `cantorCarpet2D` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_cantorCarpet2D : IsCompact cantorCarpet2D :=
  isCompact_planarCantorCarpet.image complexEuclideanEquiv.continuous

/-- `cantorCarpet2D` is Borel measurable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurableSet_cantorCarpet2D : MeasurableSet cantorCarpet2D :=
  isCompact_cantorCarpet2D.isClosed.measurableSet

/-- `cantorCarpet2D` is purely $1$-unrectifiable. -/
theorem purelyUnrectifiable_one_cantorCarpet2D : PurelyUnrectifiable 1 cantorCarpet2D :=
  complexEuclideanEquiv.toIsometryEquiv.purelyUnrectifiable_image_iff.mpr
    purelyUnrectifiable_one_planarCantorCarpet

/-- `cantorCarpet2D` has infinite $1$-dimensional Hausdorff measure ($\mathcal{H}^1 = \infty$). -/
theorem hausdorffMeasure_one_cantorCarpet2D : μH[1] cantorCarpet2D = ⊤ := by
  rw [cantorCarpet2D_def,
    complexEuclideanEquiv.isometry.hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_one_planarCantorCarpet]

/-- **Sharpness witness for finite $\mathcal{H}^1$ measure**: `cantorCarpet2D` is compact (hence
Borel measurable) and purely $1$-unrectifiable with $\mathcal{H}^1(\mathrm{cantorCarpet2D}) =
\infty$, yet $\mathcal{H}^1(P_\theta(\mathrm{cantorCarpet2D})) = 0$ fails to hold
$\sigma^1$-almost everywhere. -/
theorem not_ae_dirProj_eq_zero_cantorCarpet2D :
    ¬ ∀ᵐ θ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))),
      μH[1] (dirProj θ '' cantorCarpet2D) = 0 := by
  intro hae
  rw [ae_dirProj_eq_zero_iff_ae_lineProjCoord_eq_zero] at hae
  have hsymm : complexEuclideanEquiv.symm '' cantorCarpet2D = planarCantorCarpet := by
    rw [cantorCarpet2D_def, ← Set.image_comp]
    simp
  rw [hsymm] at hae
  have hfav0 : favardLengthENNReal planarCantorCarpet = 0 := by
    rw [favardLengthENNReal_eq_lintegral_Ioc_two_pi, lintegral_congr_ae hae, lintegral_zero,
      mul_zero]
  exact favardLengthENNReal_planarCantorCarpet_pos.ne' hfav0

end SharpnessWitnesses

/-! ### 4. Conditional Higher-Dimensional Bridge and Federer's d-Lines Projection Theorem -/

section DimensionalBridge

/-- **Besicovitch–Federer projection property in dimension `d`** (Federer 1947, *GMT* §3.3.13;
Mattila 1995, Theorem 18.1): every Borel purely $1$-unrectifiable subset $E \subseteq \mathbb{R}^d$
with $\mathcal{H}^1(E) < \infty$ satisfies $\mathcal{H}^1(P_\theta(E)) = 0$ for
$\sigma^{d-1}$-almost every unit direction $\theta \in \mathbb{S}^{d-1}$.

In this module, this property is proved unconditionally for $d \le 2$
(`besicovitchFedererProjection_of_le_two`) and serves as an explicit conditional hypothesis for
higher dimensions $d \ge 3$. -/
@[expose] def BesicovitchFedererProjection (d : ℕ) : Prop :=
  ∀ {E : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet E →
    PurelyUnrectifiable 1 E → μH[1] E < ⊤ →
      ∀ᵐ θ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        μH[1] (dirProj θ '' E) = 0

/-- Definitional unfolding of `MeasureTheory.BesicovitchFedererProjection`. -/
theorem besicovitchFedererProjection_def (d : ℕ) :
    BesicovitchFedererProjection d =
      (∀ {E : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet E →
        PurelyUnrectifiable 1 E → μH[1] E < ⊤ →
          ∀ᵐ θ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))),
            μH[1] (dirProj θ '' E) = 0) :=
  rfl

/-- Equivalence characterization of `MeasureTheory.BesicovitchFedererProjection`. -/
theorem besicovitchFedererProjection_iff (d : ℕ) :
    BesicovitchFedererProjection d ↔
      ∀ {E : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet E →
        PurelyUnrectifiable 1 E → μH[1] E < ⊤ →
          ∀ᵐ θ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))),
            μH[1] (dirProj θ '' E) = 0 :=
  Iff.rfl

/-- Unconditional proof of `MeasureTheory.BesicovitchFedererProjection` for $d \le 2$ under standard
Lean axioms. -/
theorem besicovitchFedererProjection_of_le_two {d : ℕ} (hd : d ≤ 2) :
    BesicovitchFedererProjection d := by
  intro E _ hpure hfin
  rcases Nat.le_succ_iff.mp hd with hd1 | rfl
  · exact (besicovitch_federer_le_one_iff hd1).mp hpure
  · exact (besicovitch_federer_fin_two_iff hfin).mp hpure

/-- **Conditional Besicovitch–Federer projection equivalence** in dimension $d$: assuming the
Besicovitch–Federer projection property in dimension $d$ (proved unconditionally in this module
for $d \le 2$ via `besicovitch_federer_le_one_iff` and `besicovitch_federer_fin_two_iff`), a Borel
subset $E \subseteq \mathbb{R}^d$ with $\mathcal{H}^1(E) < \infty$ is purely $1$-unrectifiable if
and only if $\mathcal{H}^1(P_\theta(E)) = 0$ for $\sigma^{d-1}$-almost every unit direction
$\theta \in \mathbb{S}^{d-1}$. -/
theorem besicovitch_federer_iff {d : ℕ} (hBF : BesicovitchFedererProjection d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hfin : μH[1] E < ⊤) :
    PurelyUnrectifiable 1 E ↔
      ∀ᵐ θ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        μH[1] (dirProj θ '' E) = 0 :=
  ⟨fun hpure ↦ hBF hBorel hpure hfin, purelyUnrectifiable_one_of_ae_dirProj_eq_zero⟩

/-- **Unconditional planar existence of positive-length directional projection**: for every
(not necessarily Borel measurable) subset $E \subseteq \mathbb{R}^2$ with
$\mathcal{H}^1(E) < \infty$ that is not purely $1$-unrectifiable, there exists at least one unit
direction $\theta \in \mathbb{S}^1$ such that $\mathcal{H}^1(P_\theta(E)) > 0$.

Note: `exists_dirProj_pos_of_not_purelyUnrectifiable_unconditional` gives the same conclusion
unconditionally for all $d \in \mathbb{N}$ without `μH[1] E < ⊤`. -/
theorem exists_dirProj_pos_of_not_purelyUnrectifiable_fin_two
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hfin : μH[1] E < ⊤)
    (hnot : ¬ PurelyUnrectifiable 1 E) :
    ∃ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      0 < μH[1] (dirProj θ '' E) := by
  have hnot_ae : ¬ ∀ᵐ θ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))),
      μH[1] (dirProj θ '' E) = 0 :=
    (besicovitch_federer_fin_two_iff hfin).not.mp hnot
  by_contra! hall
  exact hnot_ae (ae_of_all _ fun θ ↦ nonpos_iff_eq_zero.mp (hall θ))

/-- **Existence of positive-length directional projection** in dimension $d$: given the
Besicovitch–Federer projection property in dimension $d$, every Borel subset
$E \subseteq \mathbb{R}^d$ with $\mathcal{H}^1(E) < \infty$ that is not purely $1$-unrectifiable
admits at least one unit direction $\theta \in \mathbb{S}^{d-1}$ with
$\mathcal{H}^1(P_\theta(E)) > 0$.

Note: `exists_dirProj_pos_of_not_purelyUnrectifiable_unconditional` gives the same conclusion
unconditionally for all $d \in \mathbb{N}$ without `hBF`, Borel measurability, or `μH[1] E < ⊤`. -/
theorem exists_dirProj_pos_of_not_purelyUnrectifiable {d : ℕ}
    (hBF : BesicovitchFedererProjection d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hfin : μH[1] E < ⊤) (hnot : ¬ PurelyUnrectifiable 1 E) :
    ∃ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      0 < μH[1] (dirProj θ '' E) := by
  have hnot_ae : ¬ ∀ᵐ θ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      μH[1] (dirProj θ '' E) = 0 :=
    (besicovitch_federer_iff hBF hBorel hfin).not.mp hnot
  by_contra! hall
  exact hnot_ae (ae_of_all _ fun θ ↦ nonpos_iff_eq_zero.mp (hall θ))

/-- **Forward direction of Federer's $d$-lines projection theorem** (in Lean with standard
axioms): if a Borel subset $E \subseteq \mathbb{R}^d$ contains a Borel countably $1$-rectifiable
part $E_r \subseteq E$ with $\mathcal{H}^1(E_r) > 0$, then for every spanning tuple of unit
directions $\theta_1, \dots, \theta_d \in \mathbb{S}^{d-1}$, at least one directional projection
satisfies $\mathcal{H}^1(P_{\theta_j}(E)) > 0$. -/
theorem federer_dLines_forward {d : ℕ} {E E_r : Set (EuclideanSpace ℝ (Fin d))}
    (hSub : E_r ⊆ E) (hEr_m : MeasurableSet E_r) (hEr_rect : TauCeti.CountablyRectifiable 1 E_r)
    (hEr_pos : 0 < μH[1] E_r)
    (θ : Fin d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hspan : Submodule.span ℝ (Set.range (fun j ↦ (θ j : EuclideanSpace ℝ (Fin d)))) = ⊤) :
    ∃ j : Fin d, 0 < μH[1] (dirProj (θ j) '' E) := by
  let L : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun j ↦ dirProjCoord (θ j)
  have hL : ∀ x, (∀ j, L j x = 0) → x = 0 := by
    intro x hx
    have hx_mem : x ∈ Submodule.span ℝ
        (Set.range (fun j ↦ (θ j : EuclideanSpace ℝ (Fin d)))) :=
      hspan ▸ Submodule.mem_top
    have hinner : ∀ y ∈ Submodule.span ℝ
        (Set.range (fun j ↦ (θ j : EuclideanSpace ℝ (Fin d)))), ⟪y, x⟫ = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem v hv =>
          obtain ⟨j, rfl⟩ := hv
          simpa only [L, dirProjCoord_apply] using hx j
      | zero => exact inner_zero_left x
      | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
      | smul a u _ hu => rw [real_inner_smul_left, hu, mul_zero]
    exact inner_self_eq_zero.mp (hinner x hx_mem)
  obtain ⟨j, hj⟩ :=
    exists_continuousLinearMap_image_hausdorffMeasure_one_pos hEr_m hEr_rect hEr_pos L hL
  refine ⟨j, ?_⟩
  rw [hausdorffMeasure_one_image_dirProj_eq_dirProjCoord]
  exact hj.trans_le (measure_mono (Set.image_mono hSub))

private lemma exists_linearIndependent_sphere_notMem {d : ℕ}
    {B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hB : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere B = 0) :
    ∀ k : ℕ, k ≤ d →
      ∃ v : Fin k → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∀ i, v i ∉ B) ∧ LinearIndependent ℝ (fun i ↦ (v i : EuclideanSpace ℝ (Fin d)))
  | 0, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, linearIndependent_empty_type⟩
  | k + 1, hk => by
    obtain ⟨v, hvB, hvLin⟩ :=
      exists_linearIndependent_sphere_notMem hB k (Nat.le_of_succ_le hk)
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ (Set.range (fun i ↦ (v i : EuclideanSpace ℝ (Fin d))))
    have hW_lt : Module.finrank ℝ W < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]
      calc Module.finrank ℝ W
          ≤ (Set.range (fun i ↦ (v i : EuclideanSpace ℝ (Fin d)))).toFinset.card :=
              finrank_span_le_card _
        _ = (Finset.univ.image (fun i ↦ (v i : EuclideanSpace ℝ (Fin d)))).card := by
              rw [Set.toFinset_range]
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := Finset.card_fin k
        _ < d := Nat.lt_of_succ_le hk
    have hW_ne_top : W ≠ ⊤ := fun htop ↦ by
      have hlt := hW_lt
      rw [htop, finrank_top] at hlt
      exact lt_irrefl _ hlt
    have hex_w : ∃ w : EuclideanSpace ℝ (Fin d), w ∉ W := by
      by_contra! hsub
      exact hW_ne_top (top_unique fun x _ ↦ hsub x)
    obtain ⟨w, hwW⟩ := hex_w
    have hw_ne : w ≠ 0 := by
      rintro rfl
      exact hwW W.zero_mem
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hu₀_norm : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
        inv_mul_cancel₀ hw_pos.ne']
    let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr hu₀_norm⟩
    have hu₀W : (u₀ : EuclideanSpace ℝ (Fin d)) ∉ W := by
      intro hmem
      have hw_mem : w ∈ W := by
        simpa only [u₀, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul] using
          W.smul_mem ‖w‖ hmem
      exact hwW hw_mem
    let U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      {u | (u : EuclideanSpace ℝ (Fin d)) ∉ W}
    have hW_closed : IsClosed (W : Set (EuclideanSpace ℝ (Fin d))) :=
      W.isClosed_of_finiteDimensional
    have hU_open : IsOpen U := (hW_closed.preimage continuous_subtype_val).isOpen_compl
    have hU_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere U :=
      hU_open.measure_pos _ ⟨u₀, hu₀W⟩
    have hnot_sub : ¬ U ⊆ B := fun hsub ↦ hU_pos.ne' (measure_mono_null hsub hB)
    obtain ⟨u, huU, huB⟩ := Set.not_subset.mp hnot_sub
    let wSeq : Fin (k + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      Fin.snoc v u
    refine ⟨wSeq, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa only [wSeq, Fin.snoc_last] using huB
      | cast j => simpa only [wSeq, Fin.snoc_castSucc] using hvB j
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_castSucc] at hg
      simp only [wSeq, Fin.snoc_castSucc, Fin.snoc_last] at hg
      have hlast : g (Fin.last k) = 0 := by
        by_contra hne
        have hu_mem : (u : EuclideanSpace ℝ (Fin d)) ∈ W := by
          have heq : (u : EuclideanSpace ℝ (Fin d)) = -(g (Fin.last k))⁻¹ •
              ∑ j : Fin k, g j.castSucc • (v j : EuclideanSpace ℝ (Fin d)) := by
            rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right hg, smul_smul,
              inv_mul_cancel₀ hne, one_smul]
          rw [heq]
          exact W.smul_mem _ (W.sum_mem fun j _ ↦ W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
        exact huU hu_mem
      rw [hlast, zero_smul, add_zero] at hg
      have hcast : ∀ j : Fin k, g j.castSucc = 0 := (Fintype.linearIndependent_iff.mp hvLin) _ hg
      intro i
      induction i using Fin.lastCases with
      | last => exact hlast
      | cast j => exact hcast j

/-- **Federer's $d$-lines projection theorem** (conditional on `BesicovitchFedererProjection d` for
the converse direction when $d \ge 3$; proved unconditionally for $d = 2$ in
`federer_dLines_iff_fin_two` and unconditionally in the forward direction for all $d$ in
`federer_dLines_forward`): for any Borel subset $E \subseteq \mathbb{R}^d$ with
$\mathcal{H}^1(E) < \infty$ decomposed as $E = E_r \cup E_u \cup E_0$ into a Borel countably
$1$-rectifiable part $E_r$, a purely $1$-unrectifiable part $E_u$, and an $\mathcal{H}^1$-null
part $E_0$, one has $\mathcal{H}^1(E_r) > 0$ if and only if for every spanning tuple of unit
directions $\theta_1, \dots, \theta_d \in \mathbb{S}^{d-1}$, at least one directional projection
satisfies $\mathcal{H}^1(P_{\theta_j}(E)) > 0$. -/
theorem federer_dLines_iff {d : ℕ} (hBF : BesicovitchFedererProjection d)
    {E E_r E_u E_0 : Set (EuclideanSpace ℝ (Fin d))}
    (hEm : MeasurableSet E) (hEfin : μH[1] E < ⊤)
    (hE_eq : E = E_r ∪ E_u ∪ E_0)
    (hEr_m : MeasurableSet E_r) (hEr_rect : TauCeti.CountablyRectifiable 1 E_r)
    (hEu_pure : PurelyUnrectifiable 1 E_u) (hE0_null : μH[1] E_0 = 0) :
    0 < μH[1] E_r ↔
      ∀ θ : Fin d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        Submodule.span ℝ (Set.range (fun j ↦ (θ j : EuclideanSpace ℝ (Fin d)))) = ⊤ →
          ∃ j : Fin d, 0 < μH[1] (dirProj (θ j) '' E) := by
  refine ⟨fun hEr_pos ↦ federer_dLines_forward
    (by rw [hE_eq]; exact fun x hx ↦ Or.inl (Or.inl hx)) hEr_m hEr_rect hEr_pos, fun hall ↦ ?_⟩
  by_contra hnot_pos
  rw [not_lt, nonpos_iff_eq_zero] at hnot_pos
  have hEr_pure : PurelyUnrectifiable 1 E_r := by
    refine PurelyUnrectifiable.of_null ?_
    rwa [Measure.euclideanHausdorffMeasure_one]
  have hE0_pure : PurelyUnrectifiable 1 E_0 := by
    refine PurelyUnrectifiable.of_null ?_
    rwa [Measure.euclideanHausdorffMeasure_one]
  have hE_pure : PurelyUnrectifiable 1 E := by
    rw [hE_eq]
    exact (hEr_pure.union hEu_pure).union hE0_pure
  have hae : ∀ᵐ θ ∂(Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      μH[1] (dirProj θ '' E) = 0 :=
    (besicovitch_federer_iff hBF hEm hEfin).mp hE_pure
  obtain ⟨θ, hθ_good, hθ_lin⟩ :=
    exists_linearIndependent_sphere_notMem (ae_iff.mp hae) d le_rfl
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · obtain ⟨j, _⟩ := hall Fin.elim0 (Subsingleton.elim _ _)
    exact j.elim0
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  have hspan : Submodule.span ℝ (Set.range (fun j ↦ (θ j : EuclideanSpace ℝ (Fin d)))) = ⊤ :=
    hθ_lin.span_eq_top_of_card_eq_finrank (by simp only [Fintype.card_fin,
      finrank_euclideanSpace_fin])
  obtain ⟨j, hj_pos⟩ := hall θ hspan
  exact hθ_good j hj_pos.ne'

/-- **Unconditional planar Federer $2$-lines projection theorem** (under standard Lean axioms):
for any Borel $1$-set $E \subseteq \mathbb{R}^2$ with decomposition $E = E_r \cup E_u \cup E_0$,
$\mathcal{H}^1(E_r) > 0$ if and only if for every pair of linearly independent unit directions
$\theta_1, \theta_2 \in \mathbb{S}^1$, at least one directional projection satisfies
$\mathcal{H}^1(P_{\theta_j}(E)) > 0$. -/
theorem federer_dLines_iff_fin_two
    {E E_r E_u E_0 : Set (EuclideanSpace ℝ (Fin 2))}
    (hEm : MeasurableSet E) (hEfin : μH[1] E < ⊤)
    (hE_eq : E = E_r ∪ E_u ∪ E_0)
    (hEr_m : MeasurableSet E_r) (hEr_rect : TauCeti.CountablyRectifiable 1 E_r)
    (hEu_pure : PurelyUnrectifiable 1 E_u) (hE0_null : μH[1] E_0 = 0) :
    0 < μH[1] E_r ↔
      ∀ θ : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Submodule.span ℝ (Set.range (fun j ↦ (θ j : EuclideanSpace ℝ (Fin 2)))) = ⊤ →
          ∃ j : Fin 2, 0 < μH[1] (dirProj (θ j) '' E) :=
  federer_dLines_iff (besicovitchFedererProjection_of_le_two le_rfl)
    hEm hEfin hE_eq hEr_m hEr_rect hEu_pure hE0_null

end DimensionalBridge

end MeasureTheory
