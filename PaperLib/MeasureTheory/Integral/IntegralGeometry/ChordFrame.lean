module

public import PaperLib.Geometry.Integral.DirectionalProjection

/-!
# Planar Normal-Tangent Moving Frame, Chord Parametrization, and Line-Foot Observables

Moving normal-tangent frames `(polarUnitVec γ, polarOrthVec γ)`, the planar frame map
`planarChordFrame` and linear isometry `planarChordFrameIso`, the two-point chord map
`planarChordMap` / `planarChordMapTuple`, the canonical polar angle `planarPolarAngle` on `[0, 2π)`,
orthogonal line-foot observables (`planarLineFoot`, `planarChordDist`, `planarChordAngle`,
`planarChordCoordFst`, `planarChordCoordSnd`, `planarChordObs`), the measure-zero determinantal
degenerate locus `planarChordDegenerateSet`, closed-ball decoupling, affine-line minimal-norm
projection identities, and two-sided inverse chord recovery.

## Main definitions

- `PaperLib.MeasureTheory.planarChordFrame`, `PaperLib.MeasureTheory.planarChordFrameIso`:
  moving-frame parametrization and `L²` linear isometric equivalence on `ℝ²`.
- `PaperLib.MeasureTheory.planarChordMap`, `PaperLib.MeasureTheory.planarChordMapTuple`:
  two-point chord parametrization on `ℝ⁴` and its uncurried tuple form.
- `PaperLib.MeasureTheory.planarPolarAngle`, `PaperLib.MeasureTheory.planarLineFoot`,
  `PaperLib.MeasureTheory.planarChordDist`, `PaperLib.MeasureTheory.planarChordAngle`,
  `PaperLib.MeasureTheory.planarChordCoordFst`, `PaperLib.MeasureTheory.planarChordCoordSnd`,
  `PaperLib.MeasureTheory.planarChordObs`: canonical polar angle on `[0, 2π)` and Borel-measurable
  orthogonal line-foot observables.
- `PaperLib.MeasureTheory.planarChordDegenerateSet`: determinantal degenerate locus where endpoints
  coincide or are collinear with the origin.

## Main results

- `PaperLib.MeasureTheory.inner_polarUnitVec_self`,
  `PaperLib.MeasureTheory.inner_polarOrthVec_self`,
  `PaperLib.MeasureTheory.inner_polarUnitVec_polarOrthVec`,
  `PaperLib.MeasureTheory.polarUnitVec_periodic`, `PaperLib.MeasureTheory.polarOrthVec_periodic`,
  `PaperLib.MeasureTheory.polarUnitVec_add_pi`, `PaperLib.MeasureTheory.polarOrthVec_add_pi`:
  orthonormality, `2π`-periodicity, and half-turn sign reversal of the planar normal-tangent frame.
- `PaperLib.MeasureTheory.planarChordFrame_def`,
  `PaperLib.MeasureTheory.planarChordFrame_apply_zero`,
  `PaperLib.MeasureTheory.planarChordFrame_apply_one`,
  `PaperLib.MeasureTheory.planarChordFrame_add_polarOrthVec`,
  `PaperLib.MeasureTheory.continuous_planarChordFrame_uncurry`,
  `PaperLib.MeasureTheory.continuous_planarChordFrame`,
  `PaperLib.MeasureTheory.planarChordFrameIso_apply`,
  `PaperLib.MeasureTheory.planarChordFrameIso_symm_apply`,
  `PaperLib.MeasureTheory.det_planarChordFrameIso`,
  `PaperLib.MeasureTheory.measurePreserving_planarChordFrame`: frame coordinate evaluation,
  continuity, proper rotation (`det = 1`), and planar Lebesgue measure preservation.
- `PaperLib.MeasureTheory.planarChordMap_def`, `PaperLib.MeasureTheory.planarChordMap_fst`,
  `PaperLib.MeasureTheory.planarChordMap_snd`, `PaperLib.MeasureTheory.planarChordMapTuple_def`,
  `PaperLib.MeasureTheory.planarChordMapTuple_mk`,
  `PaperLib.MeasureTheory.continuous_planarChordMapTuple`,
  `PaperLib.MeasureTheory.measurable_planarChordMapTuple`,
  `PaperLib.MeasureTheory.planarChordMap_add_two_pi`,
  `PaperLib.MeasureTheory.planarChordMap_neg_rho`: chord map regularity, `2π`-periodicity, and
  antipodal involution.
- `PaperLib.MeasureTheory.planarPolarAngle_def`, `PaperLib.MeasureTheory.planarPolarAngle_zero`,
  `PaperLib.MeasureTheory.planarPolarAngle_mem_Ico`,
  `PaperLib.MeasureTheory.norm_smul_polarUnitVec_planarPolarAngle`,
  `PaperLib.MeasureTheory.planarPolarAngle_smul_polarUnitVec`,
  `PaperLib.MeasureTheory.eq_planarPolarAngle_of_smul_polarUnitVec`,
  `PaperLib.MeasureTheory.existsUnique_planarPolarAngle`: unique polar angle reconstruction on
  `[0, 2π)`.
- `PaperLib.MeasureTheory.planarLineFoot_def`, `PaperLib.MeasureTheory.planarLineFoot_self`,
  `PaperLib.MeasureTheory.planarLineFoot_zero_left`,
  `PaperLib.MeasureTheory.planarLineFoot_zero_right`,
  `PaperLib.MeasureTheory.planarChordDist_def`, `PaperLib.MeasureTheory.planarChordDist_nonneg`,
  `PaperLib.MeasureTheory.planarChordDist_self`,
  `PaperLib.MeasureTheory.planarChordDist_zero_left`,
  `PaperLib.MeasureTheory.planarChordDist_zero_right`,
  `PaperLib.MeasureTheory.planarChordAngle_def`, `PaperLib.MeasureTheory.planarChordCoordFst_def`,
  `PaperLib.MeasureTheory.planarChordCoordSnd_def`, `PaperLib.MeasureTheory.planarChordObs_def`,
  `PaperLib.MeasureTheory.planarChordObs_mk`,
  `PaperLib.MeasureTheory.measurable_planarPolarAngle`,
  `PaperLib.MeasureTheory.measurable_planarLineFoot`,
  `PaperLib.MeasureTheory.measurable_planarChordDist`,
  `PaperLib.MeasureTheory.measurable_planarChordAngle`,
  `PaperLib.MeasureTheory.measurable_planarChordCoordFst`,
  `PaperLib.MeasureTheory.measurable_planarChordCoordSnd`,
  `PaperLib.MeasureTheory.measurable_planarChordObs`: evaluation rules and Borel measurability
  of all line-foot observables.
- `PaperLib.MeasureTheory.planarLineFoot_eq_det`,
  `PaperLib.MeasureTheory.planarChordDist_eq_abs_det_div_norm`,
  `PaperLib.MeasureTheory.planarChordDegenerateSet_def`,
  `PaperLib.MeasureTheory.mem_planarChordDegenerateSet_iff`,
  `PaperLib.MeasureTheory.mem_planarChordDegenerateSet_iff_det_eq_zero`,
  `PaperLib.MeasureTheory.isClosed_planarChordDegenerateSet`,
  `PaperLib.MeasureTheory.measurableSet_planarChordDegenerateSet`,
  `PaperLib.MeasureTheory.volume_planarChordDegenerateSet_eq_zero`: determinantal formulas and
  closed Lebesgue-nullity of the degenerate locus.
- `PaperLib.MeasureTheory.norm_planarChordFrame_sq`,
  `PaperLib.MeasureTheory.norm_planarChordFrame_sub`,
  `PaperLib.MeasureTheory.planarChordMap_mem_closedBall_prod_iff`,
  `PaperLib.MeasureTheory.planarLineFoot_mem_affineSpan`,
  `PaperLib.MeasureTheory.inner_planarLineFoot_sub_eq_zero`,
  `PaperLib.MeasureTheory.planarLineFoot_comm`, `PaperLib.MeasureTheory.planarChordDist_comm`,
  `PaperLib.MeasureTheory.norm_sq_eq_planarChordDist_sq_add_of_mem_affineSpan`,
  `PaperLib.MeasureTheory.eq_planarLineFoot_of_mem_affineSpan_of_norm_le`,
  `PaperLib.MeasureTheory.nonempty_image_norm_affineSpan_pair`,
  `PaperLib.MeasureTheory.bddBelow_image_norm_affineSpan_pair`,
  `PaperLib.MeasureTheory.planarChordDist_eq_csInf_affineSpan`,
  `PaperLib.MeasureTheory.planarChordFrame_ne_of_ne`,
  `PaperLib.MeasureTheory.planarLineFoot_planarChordFrame`,
  `PaperLib.MeasureTheory.planarChordDist_planarChordFrame`,
  `PaperLib.MeasureTheory.planarChordMap_notMem_planarChordDegenerateSet`,
  `PaperLib.MeasureTheory.planarChordAngle_planarChordFrame`,
  `PaperLib.MeasureTheory.planarChordCoordFst_planarChordFrame`,
  `PaperLib.MeasureTheory.planarChordCoordSnd_planarChordFrame`,
  `PaperLib.MeasureTheory.planarChordObs_planarChordMap`,
  `PaperLib.MeasureTheory.fst_ne_snd_of_notMem_planarChordDegenerateSet`,
  `PaperLib.MeasureTheory.planarChordDist_pos_of_notMem_planarChordDegenerateSet`,
  `PaperLib.MeasureTheory.planarChordAngle_mem_Ico`,
  `PaperLib.MeasureTheory.planarChordMapTuple_planarChordObs`,
  `PaperLib.MeasureTheory.norm_sub_eq_abs_planarChordCoord_sub`,
  `PaperLib.MeasureTheory.planarChordCoordFst_ne_planarChordCoordSnd`,
  `PaperLib.MeasureTheory.norm_fst_sq_eq_planarChordDist_sq_add_planarChordCoordFst_sq`,
  `PaperLib.MeasureTheory.norm_snd_sq_eq_planarChordDist_sq_add_planarChordCoordSnd_sq`:
  disk-chord decoupling, affine-line minimal-norm projection, and exact two-sided inverses.
- `PaperLib.MeasureTheory.planarLineFoot_one_one_neg_one_one`,
  `PaperLib.MeasureTheory.one_one_neg_one_one_notMem_planarChordDegenerateSet`,
  `PaperLib.MeasureTheory.one_zero_two_zero_mem_planarChordDegenerateSet`,
  `PaperLib.MeasureTheory.exists_mem_and_notMem_planarChordDegenerateSet`: concrete degenerate
  and non-degenerate chord witnesses.

## References

- L. A. Santaló, *Integral Geometry and Geometric Probability*, 2nd ed., Cambridge Mathematical
  Library, Cambridge University Press, 2004, `doi:10.1017/cbo9780511617331`.
- R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Probability and Its Applications,
  Springer-Verlag, 2008, `doi:10.1007/978-3-540-78859-1`.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Coordinate Norm and Inner-Product Helpers -/

private lemma euclidean_norm_sq_eq (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euclidean_inner_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  ring

/-! ### Moving Frame, Linear Isometry, and Two-Point Chord Map -/

/-- Self-inner product of the unit normal `polarUnitVec γ` equals `1`. -/
@[grind =] theorem inner_polarUnitVec_self (γ : ℝ) :
    ⟪polarUnitVec γ, polarUnitVec γ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_polarUnitVec, one_pow]

/-- Self-inner product of the unit tangent `polarOrthVec γ` equals `1`. -/
@[grind =] theorem inner_polarOrthVec_self (γ : ℝ) :
    ⟪polarOrthVec γ, polarOrthVec γ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_polarOrthVec, one_pow]

/-- Orthogonality `⟪n(γ), u(γ)⟫ = 0` of the planar normal-tangent frame. -/
@[simp, grind =] theorem inner_polarUnitVec_polarOrthVec (γ : ℝ) :
    ⟪polarUnitVec γ, polarOrthVec γ⟫ = 0 := by
  rw [real_inner_comm, inner_polarOrthVec_polarUnitVec]

/-- `polarUnitVec` is `2π`-periodic on `ℝ`. -/
theorem polarUnitVec_periodic : Function.Periodic polarUnitVec (2 * Real.pi) := fun γ ↦ by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `polarOrthVec` is `2π`-periodic on `ℝ`. -/
theorem polarOrthVec_periodic : Function.Periodic polarOrthVec (2 * Real.pi) := fun γ ↦ by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Shifting the angle by `π` negates `polarUnitVec`. -/
@[simp, grind =] theorem polarUnitVec_add_pi (γ : ℝ) :
    polarUnitVec (γ + Real.pi) = -polarUnitVec γ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Shifting the angle by `π` negates `polarOrthVec`. -/
@[simp, grind =] theorem polarOrthVec_add_pi (γ : ℝ) :
    polarOrthVec (γ + Real.pi) = -polarOrthVec γ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Moving-frame map $R_\gamma(\rho, t) = \rho\,n(\gamma) + t\,u(\gamma)$ sending normal-tangent
coordinates $(\rho, t) \in \mathbb{R} \times \mathbb{R}$ to `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarChordFrame (γ : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  p.1 • polarUnitVec γ + p.2 • polarOrthVec γ

lemma planarChordFrame_def (γ : ℝ) (p : ℝ × ℝ) :
    planarChordFrame γ p = p.1 • polarUnitVec γ + p.2 • polarOrthVec γ := by
  unfold planarChordFrame; rfl

/-- First coordinate of `planarChordFrame γ p` equals `p.1 cos γ - p.2 sin γ`. -/
@[simp, grind =] theorem planarChordFrame_apply_zero (γ : ℝ) (p : ℝ × ℝ) :
    planarChordFrame γ p 0 = p.1 * Real.cos γ - p.2 * Real.sin γ := by
  simp only [planarChordFrame_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    polarUnitVec_apply_zero, polarOrthVec_apply_zero]; ring

/-- Second coordinate of `planarChordFrame γ p` equals `p.1 sin γ + p.2 cos γ`. -/
@[simp, grind =] theorem planarChordFrame_apply_one (γ : ℝ) (p : ℝ × ℝ) :
    planarChordFrame γ p 1 = p.1 * Real.sin γ + p.2 * Real.cos γ := by
  simp only [planarChordFrame_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    polarUnitVec_apply_one, polarOrthVec_apply_one]

/-- Translating along `polarOrthVec γ` shifts the tangent coordinate in `planarChordFrame`. -/
theorem planarChordFrame_add_polarOrthVec (γ ρ t r : ℝ) :
    planarChordFrame γ (ρ, t) + r • polarOrthVec γ = planarChordFrame γ (ρ, t + r) := by
  simp only [planarChordFrame_def, add_smul, add_assoc]

/-- Joint continuity of `(γ, p) ↦ planarChordFrame γ p`. -/
@[continuity, fun_prop] theorem continuous_planarChordFrame_uncurry :
    Continuous fun q : ℝ × (ℝ × ℝ) ↦ planarChordFrame q.1 q.2 := by
  simp_rw [planarChordFrame_def]
  exact ((continuous_fst.comp continuous_snd).smul
    (continuous_polarUnitVec.comp continuous_fst)).add
    ((continuous_snd.comp continuous_snd).smul (continuous_polarOrthVec.comp continuous_fst))

/-- Continuity of `planarChordFrame γ` on `ℝ × ℝ`. -/
@[continuity, fun_prop] theorem continuous_planarChordFrame (γ : ℝ) :
    Continuous (planarChordFrame γ) :=
  continuous_planarChordFrame_uncurry.comp (continuous_const.prodMk continuous_id)

/-- Linear isometric equivalence on `EuclideanSpace ℝ (Fin 2)` sending `v` to
`v 0 • polarUnitVec γ + v 1 • polarOrthVec γ`, with inverse
`z ↦ !₂[⟪z, polarUnitVec γ⟫, ⟪z, polarOrthVec γ⟫]`. -/
noncomputable def planarChordFrameIso (γ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := v 0 • polarUnitVec γ + v 1 • polarOrthVec γ
  map_add' u v := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]
  invFun z := !₂[⟪z, polarUnitVec γ⟫, ⟪z, polarOrthVec γ⟫]
  left_inv v := by
    ext i; fin_cases i <;> simp [inner_add_left, inner_smul_left, inner_polarOrthVec_polarUnitVec]
  right_inv z := by
    change (!₂[⟪z, polarUnitVec γ⟫, ⟪z, polarOrthVec γ⟫] : EuclideanSpace ℝ (Fin 2)) 0 •
        polarUnitVec γ +
      (!₂[⟪z, polarUnitVec γ⟫, ⟪z, polarOrthVec γ⟫] : EuclideanSpace ℝ (Fin 2)) 1 •
        polarOrthVec γ = z
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, inner_polarUnitVec_right,
      inner_polarOrthVec_right]
    exact polarCoordProjUnit_smul_add_polarCoordProjOrth_smul γ z
  norm_map' v := by
    change ‖v 0 • polarUnitVec γ + v 1 • polarOrthVec γ‖ = ‖v‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_polarUnitVec, norm_polarOrthVec,
      real_inner_smul_left, real_inner_smul_right, inner_polarUnitVec_polarOrthVec,
      euclidean_norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]

/-- Evaluation of `planarChordFrameIso γ` at `v`. -/
@[simp, grind =] theorem planarChordFrameIso_apply (γ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarChordFrameIso γ v = v 0 • polarUnitVec γ + v 1 • polarOrthVec γ := by
  unfold planarChordFrameIso; rfl

/-- Inverse evaluation of `planarChordFrameIso γ` at `z`. -/
@[simp, grind =] theorem planarChordFrameIso_symm_apply (γ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (planarChordFrameIso γ).symm z = !₂[⟪z, polarUnitVec γ⟫, ⟪z, polarOrthVec γ⟫] := by
  unfold planarChordFrameIso; rfl

/-- `planarChordFrameIso γ` has determinant `1`, so it is a proper rotation of `ℝ²`. -/
theorem det_planarChordFrameIso (γ : ℝ) :
    LinearMap.det (planarChordFrameIso γ).toLinearMap = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = !₂[1, 0] := by ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = !₂[0, 1] := by ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hrepr (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : b.repr v i = v i := by
    simp [b, EuclideanSpace.basisFun_repr]
  simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    hrepr, hb0, hb1, planarChordFrameIso_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_smul, zero_smul, add_zero, zero_add, polarUnitVec_apply_zero,
    polarUnitVec_apply_one, polarOrthVec_apply_zero, polarOrthVec_apply_one]
  linear_combination Real.cos_sq_add_sin_sq γ

/-- `planarChordFrame γ` preserves two-dimensional Lebesgue measure between `ℝ × ℝ` and
`EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_planarChordFrame (γ : ℝ) :
    MeasurePreserving (planarChordFrame γ) volume volume := by
  have hfun : planarChordFrame γ =
      (planarChordFrameIso γ) ∘ (@WithLp.toLp 2 (Fin 2 → ℝ)) ∘
        (@MeasurableEquiv.finTwoArrow ℝ _).symm := by
    ext p
    simp [planarChordFrame_def, Function.comp_apply, MeasurableEquiv.finTwoArrow]
  rw [hfun]
  exact (planarChordFrameIso γ).measurePreserving.comp
    ((PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm)

/-- Planar two-point chord map $\Phi(\rho, \gamma, t_1, t_2) = (R_\gamma(\rho, t_1),
R_\gamma(\rho, t_2))$. -/
noncomputable def planarChordMap (ρ γ t₁ t₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (planarChordFrame γ (ρ, t₁), planarChordFrame γ (ρ, t₂))

lemma planarChordMap_def (ρ γ t₁ t₂ : ℝ) :
    planarChordMap ρ γ t₁ t₂ = (planarChordFrame γ (ρ, t₁), planarChordFrame γ (ρ, t₂)) := by
  unfold planarChordMap; rfl

@[simp, grind =] theorem planarChordMap_fst (ρ γ t₁ t₂ : ℝ) :
    (planarChordMap ρ γ t₁ t₂).1 = planarChordFrame γ (ρ, t₁) := by
  unfold planarChordMap; rfl

@[simp, grind =] theorem planarChordMap_snd (ρ γ t₁ t₂ : ℝ) :
    (planarChordMap ρ γ t₁ t₂).2 = planarChordFrame γ (ρ, t₂) := by
  unfold planarChordMap; rfl

/-- Uncurried planar two-point chord map on `ℝ × ℝ × ℝ × ℝ`. -/
noncomputable def planarChordMapTuple (q : ℝ × ℝ × ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  planarChordMap q.1 q.2.1 q.2.2.1 q.2.2.2

lemma planarChordMapTuple_def (q : ℝ × ℝ × ℝ × ℝ) :
    planarChordMapTuple q = planarChordMap q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold planarChordMapTuple; rfl

@[simp, grind =] theorem planarChordMapTuple_mk (ρ γ t₁ t₂ : ℝ) :
    planarChordMapTuple (ρ, γ, t₁, t₂) = planarChordMap ρ γ t₁ t₂ := by
  unfold planarChordMapTuple; rfl

/-- Continuity of the uncurried chord parametrization `planarChordMapTuple`. -/
@[continuity, fun_prop] theorem continuous_planarChordMapTuple :
    Continuous planarChordMapTuple := by
  have h1 : Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦ planarChordFrame q.2.1 (q.1, q.2.2.1) :=
    continuous_planarChordFrame_uncurry.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have h2 : Continuous fun q : ℝ × ℝ × ℝ × ℝ ↦ planarChordFrame q.2.1 (q.1, q.2.2.2) :=
    continuous_planarChordFrame_uncurry.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  exact h1.prodMk h2

/-- Borel measurability of `planarChordMapTuple`. -/
@[fun_prop] theorem measurable_planarChordMapTuple : Measurable planarChordMapTuple :=
  continuous_planarChordMapTuple.measurable

/-- `2π`-periodicity of `planarChordMap` in the angle variable. -/
@[simp, grind =] theorem planarChordMap_add_two_pi (ρ γ t₁ t₂ : ℝ) :
    planarChordMap ρ (γ + 2 * Real.pi) t₁ t₂ = planarChordMap ρ γ t₁ t₂ := by
  simp only [planarChordMap_def, planarChordFrame_def, polarUnitVec_periodic γ,
    polarOrthVec_periodic γ]

/-- Antipodal involution $\Phi(-\rho, \gamma, t_1, t_2) = \Phi(\rho, \gamma + \pi, -t_1, -t_2)$. -/
theorem planarChordMap_neg_rho (ρ γ t₁ t₂ : ℝ) :
    planarChordMap (-ρ) γ t₁ t₂ = planarChordMap ρ (γ + Real.pi) (-t₁) (-t₂) := by
  simp only [planarChordMap_def, planarChordFrame_def, polarUnitVec_add_pi, polarOrthVec_add_pi,
    smul_neg, neg_smul, neg_neg]

/-! ### Canonical Polar Angle and Orthogonal Line-Foot Observables -/

/-- Canonical planar polar angle $\Theta(z) \in [0, 2\pi)$ of $z \in \mathbb{R}^2$, equal to $0$
at the origin, $\arccos(z_0 / \lVert z \rVert)$ when $z \neq 0$ and $z_1 \ge 0$, and
$2\pi - \arccos(z_0 / \lVert z \rVert)$ when $z_1 < 0$. -/
noncomputable def planarPolarAngle (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if z = 0 then 0 else if 0 ≤ z 1 then Real.arccos (z 0 / ‖z‖)
  else 2 * Real.pi - Real.arccos (z 0 / ‖z‖)

lemma planarPolarAngle_def (z : EuclideanSpace ℝ (Fin 2)) :
    planarPolarAngle z = if z = 0 then 0 else if 0 ≤ z 1 then Real.arccos (z 0 / ‖z‖)
      else 2 * Real.pi - Real.arccos (z 0 / ‖z‖) := by
  unfold planarPolarAngle; rfl

@[simp, grind =] theorem planarPolarAngle_zero : planarPolarAngle 0 = 0 := by
  simp [planarPolarAngle_def]

/-- Orthogonal foot $F(x, y) = x - \frac{\langle x, y - x \rangle}{\lVert y - x \rVert^2}(y - x)$
of the origin onto the affine line through $x$ and $y$ in `EuclideanSpace ℝ (Fin 2)`, equal to $x$
when $x = y$. -/
noncomputable def planarLineFoot (x y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x - (⟪x, y - x⟫ / ‖y - x‖ ^ 2) • (y - x)

lemma planarLineFoot_def (x y : EuclideanSpace ℝ (Fin 2)) :
    planarLineFoot x y = x - (⟪x, y - x⟫ / ‖y - x‖ ^ 2) • (y - x) := by
  unfold planarLineFoot; rfl

@[simp, grind =] theorem planarLineFoot_self (x : EuclideanSpace ℝ (Fin 2)) :
    planarLineFoot x x = x := by simp [planarLineFoot_def]

@[simp, grind =] theorem planarLineFoot_zero_left (y : EuclideanSpace ℝ (Fin 2)) :
    planarLineFoot 0 y = 0 := by simp [planarLineFoot_def]

@[simp, grind =] theorem planarLineFoot_zero_right (x : EuclideanSpace ℝ (Fin 2)) :
    planarLineFoot x 0 = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    rw [planarLineFoot_def, zero_sub, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg,
      neg_div, div_self hnorm, smul_neg, neg_smul, neg_neg, one_smul, sub_self]

/-- Euclidean distance $\rho(x, y) = \lVert F(x, y) \rVert$ from the origin to `planarLineFoot`. -/
noncomputable def planarChordDist (x y : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖planarLineFoot x y‖

lemma planarChordDist_def (x y : EuclideanSpace ℝ (Fin 2)) :
    planarChordDist x y = ‖planarLineFoot x y‖ := by
  unfold planarChordDist; rfl

/-- `planarChordDist` is always nonnegative. -/
theorem planarChordDist_nonneg (x y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ planarChordDist x y :=
  norm_nonneg _

@[simp, grind =] theorem planarChordDist_self (x : EuclideanSpace ℝ (Fin 2)) :
    planarChordDist x x = ‖x‖ := by simp [planarChordDist_def]

@[simp, grind =] theorem planarChordDist_zero_left (y : EuclideanSpace ℝ (Fin 2)) :
    planarChordDist 0 y = 0 := by simp [planarChordDist_def]

@[simp, grind =] theorem planarChordDist_zero_right (x : EuclideanSpace ℝ (Fin 2)) :
    planarChordDist x 0 = 0 := by simp [planarChordDist_def]

/-- Polar angle $\gamma(x, y) = \Theta(F(x, y)) \in [0, 2\pi)$ of `planarLineFoot x y`. -/
noncomputable def planarChordAngle (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  planarPolarAngle (planarLineFoot x y)

lemma planarChordAngle_def (x y : EuclideanSpace ℝ (Fin 2)) :
    planarChordAngle x y = planarPolarAngle (planarLineFoot x y) := by
  unfold planarChordAngle; rfl

/-- Signed coordinate $t_1(x, y) = \langle x, u(\gamma(x, y)) \rangle$ of the first endpoint along
the unit tangent at `planarChordAngle x y`. -/
noncomputable def planarChordCoordFst (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪x, polarOrthVec (planarChordAngle x y)⟫

lemma planarChordCoordFst_def (x y : EuclideanSpace ℝ (Fin 2)) :
    planarChordCoordFst x y = ⟪x, polarOrthVec (planarChordAngle x y)⟫ := by
  unfold planarChordCoordFst; rfl

/-- Signed coordinate $t_2(x, y) = \langle y, u(\gamma(x, y)) \rangle$ of the second endpoint along
the unit tangent at `planarChordAngle x y`. -/
noncomputable def planarChordCoordSnd (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪y, polarOrthVec (planarChordAngle x y)⟫

lemma planarChordCoordSnd_def (x y : EuclideanSpace ℝ (Fin 2)) :
    planarChordCoordSnd x y = ⟪y, polarOrthVec (planarChordAngle x y)⟫ := by
  unfold planarChordCoordSnd; rfl

/-- Bundled planar chord observable map
$\Psi(x, y) = (\rho(x, y), \gamma(x, y), t_1(x, y), t_2(x, y))$. -/
noncomputable def planarChordObs
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ × ℝ × ℝ :=
  (planarChordDist p.1 p.2, planarChordAngle p.1 p.2,
    planarChordCoordFst p.1 p.2, planarChordCoordSnd p.1 p.2)

lemma planarChordObs_def (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    planarChordObs p = (planarChordDist p.1 p.2, planarChordAngle p.1 p.2,
      planarChordCoordFst p.1 p.2, planarChordCoordSnd p.1 p.2) := by
  unfold planarChordObs; rfl

@[simp, grind =] theorem planarChordObs_mk (x y : EuclideanSpace ℝ (Fin 2)) :
    planarChordObs (x, y) = (planarChordDist x y, planarChordAngle x y,
      planarChordCoordFst x y, planarChordCoordSnd x y) := by
  unfold planarChordObs; rfl

/-! ### Polar Reconstruction, Measurability, and Determinantal Degenerate Set -/

private lemma abs_coord_zero_le_norm (z : EuclideanSpace ℝ (Fin 2)) : |z 0| ≤ ‖z‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, euclidean_norm_sq_eq]
  linarith [sq_nonneg (z 1)]

private lemma sin_arccos_coord_zero_div_norm {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    Real.sin (Real.arccos (z 0 / ‖z‖)) = |z 1| / ‖z‖ := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [Real.sin_arccos]
  have hsub : 1 - (z 0 / ‖z‖) ^ 2 = (z 1 / ‖z‖) ^ 2 := by
    field_simp [hnorm.ne']
    linarith [euclidean_norm_sq_eq z]
  rw [hsub, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hnorm]

/-- Every `planarPolarAngle z` lies in `[0, 2π)`. -/
theorem planarPolarAngle_mem_Ico (z : EuclideanSpace ℝ (Fin 2)) :
    planarPolarAngle z ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [planarPolarAngle_def]
  split_ifs with hz hz1
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨Real.arccos_nonneg _, (Real.arccos_le_pi _).trans_lt (by linarith [Real.pi_pos])⟩
  · push Not at hz1
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hlt_sq : z 0 ^ 2 < ‖z‖ ^ 2 := by
      rw [euclidean_norm_sq_eq]; linarith [sq_pos_of_ne_zero hz1.ne]
    have hlt_abs : |z 0| < ‖z‖ :=
      (sq_lt_sq₀ (abs_nonneg _) hnorm.le).mp ((sq_abs (z 0)).symm ▸ hlt_sq)
    have hdiv_lt : z 0 / ‖z‖ < 1 :=
      (div_lt_one hnorm).mpr (le_abs_self (z 0) |>.trans_lt hlt_abs)
    exact ⟨by linarith [Real.pi_pos, Real.arccos_le_pi (z 0 / ‖z‖)],
      by linarith [Real.arccos_pos.mpr hdiv_lt]⟩

/-- Polar reconstruction identity `‖z‖ • n(Θ(z)) = z` on all of `ℝ²`. -/
@[simp, grind =] theorem norm_smul_polarUnitVec_planarPolarAngle
    (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ • polarUnitVec (planarPolarAngle z) = z := by
  by_cases hz : z = 0
  · simp [hz]
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨hlow, hhigh⟩ := abs_le.mp (show |z 0 / ‖z‖| ≤ 1 by
    rw [abs_div, abs_of_pos hnorm]; exact (div_le_one hnorm).mpr (abs_coord_zero_le_norm z))
  by_cases hz1 : 0 ≤ z 1
  · rw [show planarPolarAngle z = Real.arccos (z 0 / ‖z‖) by simp [planarPolarAngle_def, hz, hz1]]
    ext i; fin_cases i
    · change (‖z‖ • polarUnitVec (Real.arccos (z 0 / ‖z‖))) 0 = z 0
      rw [PiLp.smul_apply, smul_eq_mul, polarUnitVec_apply_zero, Real.cos_arccos hlow hhigh]
      exact mul_div_cancel₀ _ hnorm.ne'
    · change (‖z‖ • polarUnitVec (Real.arccos (z 0 / ‖z‖))) 1 = z 1
      rw [PiLp.smul_apply, smul_eq_mul, polarUnitVec_apply_one,
        sin_arccos_coord_zero_div_norm hz, abs_of_nonneg hz1]
      exact mul_div_cancel₀ _ hnorm.ne'
  · push Not at hz1
    rw [show planarPolarAngle z = 2 * Real.pi - Real.arccos (z 0 / ‖z‖) by
      simp [planarPolarAngle_def, hz, not_le.mpr hz1]]
    ext i; fin_cases i
    · change (‖z‖ • polarUnitVec (2 * Real.pi - Real.arccos (z 0 / ‖z‖))) 0 = z 0
      rw [PiLp.smul_apply, smul_eq_mul, polarUnitVec_apply_zero, Real.cos_two_pi_sub,
        Real.cos_arccos hlow hhigh]
      exact mul_div_cancel₀ _ hnorm.ne'
    · change (‖z‖ • polarUnitVec (2 * Real.pi - Real.arccos (z 0 / ‖z‖))) 1 = z 1
      rw [PiLp.smul_apply, smul_eq_mul, polarUnitVec_apply_one, Real.sin_two_pi_sub,
        sin_arccos_coord_zero_div_norm hz, abs_of_neg hz1]
      field_simp [hnorm.ne']

/-- Left-inverse identity `Θ(r • n(γ)) = γ` for `r > 0` and `γ ∈ [0, 2π)`. -/
theorem planarPolarAngle_smul_polarUnitVec {r γ : ℝ} (hr : 0 < r)
    (hγ : γ ∈ Set.Ico 0 (2 * Real.pi)) :
    planarPolarAngle (r • polarUnitVec γ) = γ := by
  have hnorm : ‖r • polarUnitVec γ‖ = r := by
    rw [norm_smul, norm_polarUnitVec, Real.norm_of_nonneg hr.le, mul_one]
  have hne : r • polarUnitVec γ ≠ 0 := norm_ne_zero_iff.mp (hnorm.symm ▸ hr.ne')
  have hdiv : (r • polarUnitVec γ) 0 / ‖r • polarUnitVec γ‖ = Real.cos γ := by
    rw [hnorm, PiLp.smul_apply, smul_eq_mul, polarUnitVec_apply_zero, mul_div_cancel_left₀ _ hr.ne']
  by_cases hle : γ ≤ Real.pi
  · have hz1 : 0 ≤ (r • polarUnitVec γ) 1 := by
      rw [PiLp.smul_apply, smul_eq_mul, polarUnitVec_apply_one]
      exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi hγ.1 hle)
    simp only [planarPolarAngle_def, hne, hz1, ↓reduceIte, hdiv, Real.arccos_cos hγ.1 hle]
  · push Not at hle
    have hsin_neg : Real.sin γ < 0 := by
      have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hle) (by linarith [hγ.2])
      have hshift : Real.sin γ = -Real.sin (γ - Real.pi) := by
        have h := Real.sin_add_pi (γ - Real.pi)
        simp only [sub_add_cancel] at h
        exact h
      linarith
    have hz1 : ¬ 0 ≤ (r • polarUnitVec γ) 1 := by
      rw [PiLp.smul_apply, smul_eq_mul, polarUnitVec_apply_one, not_le]
      exact mul_neg_of_pos_of_neg hr hsin_neg
    have hcos : Real.cos γ = Real.cos (2 * Real.pi - γ) := (Real.cos_two_pi_sub γ).symm
    have harc : Real.arccos (Real.cos (2 * Real.pi - γ)) = 2 * Real.pi - γ :=
      Real.arccos_cos (by linarith [hγ.2]) (by linarith)
    simp only [planarPolarAngle_def, hne, hz1, ↓reduceIte, hdiv, hcos, harc]; ring

/-- Uniqueness of the polar angle in `[0, 2π)` for any nonzero planar vector. -/
theorem eq_planarPolarAngle_of_smul_polarUnitVec {z : EuclideanSpace ℝ (Fin 2)} {γ : ℝ}
    (hz : z ≠ 0) (hγ : γ ∈ Set.Ico 0 (2 * Real.pi)) (h : ‖z‖ • polarUnitVec γ = z) :
    γ = planarPolarAngle z := by
  rw [← h, planarPolarAngle_smul_polarUnitVec (norm_pos_iff.mpr hz) hγ]

/-- Existence and uniqueness of the polar angle in `[0, 2π)` representing `z ≠ 0`. -/
theorem existsUnique_planarPolarAngle {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    ∃! γ, γ ∈ Set.Ico 0 (2 * Real.pi) ∧ ‖z‖ • polarUnitVec γ = z :=
  ⟨planarPolarAngle z,
    ⟨planarPolarAngle_mem_Ico z, norm_smul_polarUnitVec_planarPolarAngle z⟩,
    fun _ hγ ↦ eq_planarPolarAngle_of_smul_polarUnitVec hz hγ.1 hγ.2⟩

/-- Borel measurability of `planarPolarAngle`. -/
@[fun_prop] theorem measurable_planarPolarAngle : Measurable planarPolarAngle := by
  rw [funext planarPolarAngle_def]
  have hm0 : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | z = 0} :=
    isClosed_singleton.measurableSet
  have hm1 : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 1} :=
    (isClosed_Ici.preimage (PiLp.continuous_apply 2 _ 1)).measurableSet
  have harc : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.arccos (z 0 / ‖z‖) :=
    Real.continuous_arccos.measurable.comp
      (((PiLp.continuous_apply 2 _ 0).measurable).div continuous_norm.measurable)
  exact Measurable.ite hm0 measurable_const (Measurable.ite hm1 harc (measurable_const.sub harc))

/-- Borel measurability of the uncurried orthogonal-foot map `planarLineFoot`. -/
@[fun_prop] theorem measurable_planarLineFoot :
    Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      planarLineFoot p.1 p.2 := by
  simp_rw [planarLineFoot_def]
  have hsub : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      p.2 - p.1 := continuous_snd.sub continuous_fst
  have hcoef : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ⟪p.1, p.2 - p.1⟫ / ‖p.2 - p.1‖ ^ 2 :=
    (continuous_fst.inner hsub).measurable.div ((continuous_norm.comp hsub).measurable.pow_const 2)
  exact measurable_fst.sub (hcoef.smul hsub.measurable)

/-- Borel measurability of the uncurried normal distance `planarChordDist`. -/
@[fun_prop] theorem measurable_planarChordDist :
    Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      planarChordDist p.1 p.2 := continuous_norm.measurable.comp measurable_planarLineFoot

/-- Borel measurability of the uncurried chord polar angle `planarChordAngle`. -/
@[fun_prop] theorem measurable_planarChordAngle :
    Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      planarChordAngle p.1 p.2 := measurable_planarPolarAngle.comp measurable_planarLineFoot

/-- Borel measurability of the first signed chord coordinate `planarChordCoordFst`. -/
@[fun_prop] theorem measurable_planarChordCoordFst :
    Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      planarChordCoordFst p.1 p.2 :=
  continuous_inner.measurable.comp
    (measurable_fst.prodMk (continuous_polarOrthVec.measurable.comp measurable_planarChordAngle))

/-- Borel measurability of the second signed chord coordinate `planarChordCoordSnd`. -/
@[fun_prop] theorem measurable_planarChordCoordSnd :
    Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      planarChordCoordSnd p.1 p.2 :=
  continuous_inner.measurable.comp
    (measurable_snd.prodMk (continuous_polarOrthVec.measurable.comp measurable_planarChordAngle))

/-- Borel measurability of the bundled chord-observable map `planarChordObs`. -/
@[fun_prop] theorem measurable_planarChordObs : Measurable planarChordObs :=
  measurable_planarChordDist.prodMk (measurable_planarChordAngle.prodMk
    (measurable_planarChordCoordFst.prodMk measurable_planarChordCoordSnd))

/-- Determinantal formula for `planarLineFoot x y` when `x ≠ y`. -/
theorem planarLineFoot_eq_det {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    planarLineFoot x y =
      ((x 0 * y 1 - x 1 * y 0) / ‖y - x‖ ^ 2) • !₂[y 1 - x 1, x 0 - y 0] := by
  have hnorm_sq : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
    simpa using euclidean_norm_sq_eq (y - x)
  have hne : ‖y - x‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm))
  have hinner : ⟪x, y - x⟫ = x 0 * (y 0 - x 0) + x 1 * (y 1 - x 1) := by
    simpa using euclidean_inner_eq x (y - x)
  ext i; fin_cases i
  · change planarLineFoot x y 0 =
        (((x 0 * y 1 - x 1 * y 0) / ‖y - x‖ ^ 2) • !₂[y 1 - x 1, x 0 - y 0] :
          EuclideanSpace ℝ (Fin 2)) 0
    simp only [planarLineFoot_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero]
    refine mul_right_cancel₀ hne ?_
    rw [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hne, div_mul_eq_mul_div,
      div_mul_cancel₀ _ hne, hinner, hnorm_sq]; ring
  · change planarLineFoot x y 1 =
        (((x 0 * y 1 - x 1 * y 0) / ‖y - x‖ ^ 2) • !₂[y 1 - x 1, x 0 - y 0] :
          EuclideanSpace ℝ (Fin 2)) 1
    simp only [planarLineFoot_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine mul_right_cancel₀ hne ?_
    rw [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hne, div_mul_eq_mul_div,
      div_mul_cancel₀ _ hne, hinner, hnorm_sq]; ring

/-- Determinantal distance formula `ρ(x, y) = |x₀ y₁ - x₁ y₀| / ‖y - x‖` for `x ≠ y`. -/
theorem planarChordDist_eq_abs_det_div_norm {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    planarChordDist x y = |x 0 * y 1 - x 1 * y 0| / ‖y - x‖ := by
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hrot_norm : ‖(!₂[y 1 - x 1, x 0 - y 0] : EuclideanSpace ℝ (Fin 2))‖ = ‖y - x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [euclidean_norm_sq_eq, euclidean_norm_sq_eq]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]; ring
  rw [planarChordDist_def, planarLineFoot_eq_det hxy, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (sq_pos_of_pos hpos), hrot_norm]; field_simp [hpos.ne']

/-- Degenerate locus $Z = \{(x, y) \in \mathbb{R}^2 \times \mathbb{R}^2 : x = y \text{ or }
\rho(x, y) = 0\}$ where the affine line collapses to a point or passes through the origin. -/
def planarChordDegenerateSet : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  {p | p.1 = p.2 ∨ planarChordDist p.1 p.2 = 0}

lemma planarChordDegenerateSet_def :
    planarChordDegenerateSet = {p | p.1 = p.2 ∨ planarChordDist p.1 p.2 = 0} := by
  unfold planarChordDegenerateSet; rfl

@[simp, grind =] theorem mem_planarChordDegenerateSet_iff
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    p ∈ planarChordDegenerateSet ↔ p.1 = p.2 ∨ planarChordDist p.1 p.2 = 0 := Iff.rfl

/-- Characterization of `planarChordDegenerateSet` as the zero locus of the `2 × 2` determinant
`x₀ y₁ - x₁ y₀ = 0`. -/
theorem mem_planarChordDegenerateSet_iff_det_eq_zero
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    p ∈ planarChordDegenerateSet ↔ p.1 0 * p.2 1 - p.1 1 * p.2 0 = 0 := by
  rw [mem_planarChordDegenerateSet_iff]
  by_cases hxy : p.1 = p.2
  · simp [hxy, mul_comm]
  · have hsub : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    simp only [hxy, false_or, planarChordDist_eq_abs_det_div_norm hxy, div_eq_zero_iff,
      abs_eq_zero, norm_eq_zero, hsub, or_false]

/-- The degenerate chord locus `planarChordDegenerateSet` is closed in `ℝ² × ℝ²`. -/
theorem isClosed_planarChordDegenerateSet : IsClosed planarChordDegenerateSet := by
  rw [show planarChordDegenerateSet = {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      p.1 0 * p.2 1 - p.1 1 * p.2 0 = 0} from Set.ext mem_planarChordDegenerateSet_iff_det_eq_zero]
  have hc01 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      p.1 0 * p.2 1 := ((PiLp.continuous_apply 2 _ 0).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 _ 1).comp continuous_snd)
  have hc10 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      p.1 1 * p.2 0 := ((PiLp.continuous_apply 2 _ 1).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
  exact isClosed_eq (hc01.sub hc10) continuous_const

/-- The degenerate chord locus `planarChordDegenerateSet` is Borel measurable. -/
theorem measurableSet_planarChordDegenerateSet : MeasurableSet planarChordDegenerateSet :=
  isClosed_planarChordDegenerateSet.measurableSet

private def detSliceLinearMap (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun y := x 0 * y 1 - x 1 * y 0
  map_add' u v := by simp only [PiLp.add_apply]; ring
  map_smul' c u := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Four-dimensional Lebesgue measure of `planarChordDegenerateSet` vanishes. -/
theorem volume_planarChordDegenerateSet_eq_zero : volume planarChordDegenerateSet = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_planarChordDegenerateSet]
  have hslice_zero : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ≠ 0 →
      volume (Prod.mk x ⁻¹' planarChordDegenerateSet) = 0 := fun {x} hx ↦ by
    have hker : Prod.mk x ⁻¹' planarChordDegenerateSet =
        (LinearMap.ker (detSliceLinearMap x) : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext y
      rw [Set.mem_preimage, mem_planarChordDegenerateSet_iff_det_eq_zero, SetLike.mem_coe,
        LinearMap.mem_ker]; rfl
    have hne_top : LinearMap.ker (detSliceLinearMap x) ≠ ⊤ := fun htop ↦ by
      have hmem : (!₂[-x 1, x 0] : EuclideanSpace ℝ (Fin 2)) ∈
          LinearMap.ker (detSliceLinearMap x) := by simp [htop]
      rw [LinearMap.mem_ker] at hmem
      have hcalc : detSliceLinearMap x !₂[-x 1, x 0] = ‖x‖ ^ 2 := by
        rw [euclidean_norm_sq_eq]
        simp only [detSliceLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx) (hcalc ▸ hmem)
    rw [hker]
    exact Measure.addHaar_submodule volume (LinearMap.ker (detSliceLinearMap x)) hne_top
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      volume (Prod.mk x ⁻¹' planarChordDegenerateSet) = 0 :=
    Filter.eventually_of_mem (compl_mem_ae_iff.mpr (measure_singleton 0)) fun _ hx ↦
      hslice_zero hx
  simpa using lintegral_congr_ae hae

/-! ### Norm, Closed-Ball, Orthogonal-Projection, and Inverse Chord Identities -/

/-- Pythagorean identity `‖R_γ(p)‖² = p.1² + p.2²` for `planarChordFrame`. -/
theorem norm_planarChordFrame_sq (γ : ℝ) (p : ℝ × ℝ) :
    ‖planarChordFrame γ p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  have hiso : planarChordFrame γ p = planarChordFrameIso γ !₂[p.1, p.2] := by
    unfold planarChordFrame planarChordFrameIso; rfl
  rw [hiso, LinearIsometryEquiv.norm_map, euclidean_norm_sq_eq]; simp

/-- Chord-length identity `‖R_γ(ρ, t₁) - R_γ(ρ, t₂)‖ = |t₁ - t₂|`. -/
@[simp, grind =] theorem norm_planarChordFrame_sub (γ ρ t₁ t₂ : ℝ) :
    ‖planarChordFrame γ (ρ, t₁) - planarChordFrame γ (ρ, t₂)‖ = |t₁ - t₂| := by
  have hsub : planarChordFrame γ (ρ, t₁) - planarChordFrame γ (ρ, t₂) =
      (t₁ - t₂) • polarOrthVec γ := by simp only [planarChordFrame_def, sub_smul]; abel
  rw [hsub, norm_smul, norm_polarOrthVec, Real.norm_eq_abs, mul_one]

/-- Closed-ball characterization of `planarChordMap` on `closedBall 0 R ×ˢ closedBall 0 R`. -/
theorem planarChordMap_mem_closedBall_prod_iff {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : 0 ≤ R)
    (γ t₁ t₂ : ℝ) :
    planarChordMap ρ γ t₁ t₂ ∈ Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R ↔
      ρ ≤ R ∧ |t₁| ≤ √(R ^ 2 - ρ ^ 2) ∧ |t₂| ≤ √(R ^ 2 - ρ ^ 2) := by
  simp only [Set.mem_prod, planarChordMap_fst, planarChordMap_snd, Metric.mem_closedBall,
    dist_zero_right]
  rw [← sq_le_sq₀ (norm_nonneg _) hR, ← sq_le_sq₀ (norm_nonneg _) hR,
    norm_planarChordFrame_sq, norm_planarChordFrame_sq]
  constructor
  · rintro ⟨h1, h2⟩
    have hρR : ρ ≤ R := (sq_le_sq₀ hρ hR).mp (by linarith [sq_nonneg t₁])
    have hsub_nn : 0 ≤ R ^ 2 - ρ ^ 2 := by nlinarith
    have hbd : ∀ t : ℝ, ρ ^ 2 + t ^ 2 ≤ R ^ 2 → |t| ≤ √(R ^ 2 - ρ ^ 2) := fun t ht ↦ by
      refine (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [sq_abs, Real.sq_sqrt hsub_nn]; linarith
    exact ⟨hρR, hbd t₁ h1, hbd t₂ h2⟩
  · rintro ⟨hρR, ht1, ht2⟩
    have hρ_sq : ρ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hρ hR).mpr hρR
    have hsub_nn : 0 ≤ R ^ 2 - ρ ^ 2 := by linarith
    have hbd : ∀ t : ℝ, |t| ≤ √(R ^ 2 - ρ ^ 2) → ρ ^ 2 + t ^ 2 ≤ R ^ 2 := fun t ht ↦ by
      have hsq := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr ht
      rw [sq_abs, Real.sq_sqrt hsub_nn] at hsq; linarith
    exact ⟨hbd t₁ ht1, hbd t₂ ht2⟩

/-- `planarLineFoot x y` lies on the affine span of `{x, y}`. -/
theorem planarLineFoot_mem_affineSpan (x y : EuclideanSpace ℝ (Fin 2)) :
    planarLineFoot x y ∈ affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have heq : planarLineFoot x y = AffineMap.lineMap x y (-(⟪x, y - x⟫ / ‖y - x‖ ^ 2)) := by
    rw [planarLineFoot_def, AffineMap.lineMap_apply_module', neg_smul, sub_eq_neg_add]
  rw [heq]; exact AffineMap.lineMap_mem_affineSpan_pair _ x y

/-- Orthogonality `⟪F(x, y), y - x⟫ = 0` of `planarLineFoot` to the chord direction `y - x`. -/
theorem inner_planarLineFoot_sub_eq_zero (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarLineFoot x y, y - x⟫ = 0 := by
  by_cases hxy : x = y
  · simp [hxy]
  have hne : ‖y - x‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy)))
  rw [planarLineFoot_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hne, sub_self]

/-- Symmetry `F(y, x) = F(x, y)` of the orthogonal foot under swapping endpoints. -/
theorem planarLineFoot_comm (x y : EuclideanSpace ℝ (Fin 2)) :
    planarLineFoot y x = planarLineFoot x y := by
  by_cases hxy : x = y
  · rw [hxy]
  have hne : ‖y - x‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy)))
  have hsub : x - y = -(y - x) := (neg_sub y x).symm
  have hy : y = x + (y - x) := (add_sub_cancel x y).symm
  have hcoef : ⟪y, x - y⟫ / ‖x - y‖ ^ 2 = -(⟪x, y - x⟫ / ‖y - x‖ ^ 2 + 1) := by
    rw [hsub, norm_neg, inner_neg_right, neg_div]
    nth_rw 1 [hy]
    rw [inner_add_left, real_inner_self_eq_norm_sq, add_div, div_self hne]
  rw [planarLineFoot_def, planarLineFoot_def, hcoef, hsub, smul_neg, neg_smul, neg_neg,
    add_smul, one_smul]; abel

/-- Symmetry `ρ(y, x) = ρ(x, y)` of the normal distance. -/
theorem planarChordDist_comm (x y : EuclideanSpace ℝ (Fin 2)) :
    planarChordDist y x = planarChordDist x y := by
  rw [planarChordDist_def, planarLineFoot_comm, ← planarChordDist_def]

/-- Pythagorean decomposition `‖w‖² = ρ(x, y)² + ‖w - F(x, y)‖²` along `affineSpan ℝ {x, y}`. -/
theorem norm_sq_eq_planarChordDist_sq_add_of_mem_affineSpan
    {x y w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ‖w‖ ^ 2 = planarChordDist x y ^ 2 + ‖w - planarLineFoot x y‖ ^ 2 := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hw
  have hdiff : AffineMap.lineMap x y r - planarLineFoot x y =
      (r + ⟪x, y - x⟫ / ‖y - x‖ ^ 2) • (y - x) := by
    rw [AffineMap.lineMap_apply_module', planarLineFoot_def, add_smul]; abel
  have horth : ⟪planarLineFoot x y, AffineMap.lineMap x y r - planarLineFoot x y⟫ = 0 := by
    rw [hdiff, inner_smul_right, inner_planarLineFoot_sub_eq_zero, mul_zero]
  have hdecomp : AffineMap.lineMap x y r =
      planarLineFoot x y + (AffineMap.lineMap x y r - planarLineFoot x y) := by abel
  nth_rw 1 [hdecomp]
  rw [norm_add_sq_real, horth, planarChordDist_def]; ring

private lemma planarChordDist_le_norm_of_mem_affineSpan {x y w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2)))) :
    planarChordDist x y ≤ ‖w‖ := by
  refine (sq_le_sq₀ (planarChordDist_nonneg x y) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_planarChordDist_sq_add_of_mem_affineSpan hw]
  linarith [sq_nonneg ‖w - planarLineFoot x y‖]

/-- `planarLineFoot x y` is the unique point on `affineSpan ℝ {x, y}` of norm at most `ρ(x, y)`. -/
theorem eq_planarLineFoot_of_mem_affineSpan_of_norm_le
    {x y w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2))))
    (hnorm : ‖w‖ ≤ planarChordDist x y) : w = planarLineFoot x y := by
  have hpyth := norm_sq_eq_planarChordDist_sq_add_of_mem_affineSpan hw
  have hsq_le : ‖w‖ ^ 2 ≤ planarChordDist x y ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (planarChordDist_nonneg x y)).mpr hnorm
  have hzero : ‖w - planarLineFoot x y‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- The image of `affineSpan ℝ {x, y}` under the Euclidean norm is nonempty. -/
theorem nonempty_image_norm_affineSpan_pair (x y : EuclideanSpace ℝ (Fin 2)) :
    (norm '' (affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
  ⟨planarChordDist x y, planarLineFoot x y, planarLineFoot_mem_affineSpan x y, rfl⟩

/-- The image of `affineSpan ℝ {x, y}` under the Euclidean norm is bounded below. -/
theorem bddBelow_image_norm_affineSpan_pair (x y : EuclideanSpace ℝ (Fin 2)) :
    BddBelow (norm '' (affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨planarChordDist x y, fun _ ⟨_, hw, h⟩ ↦ h ▸ planarChordDist_le_norm_of_mem_affineSpan hw⟩

/-- Infimum-distance identity `ρ(x, y) = inf_{w ∈ aff{x, y}} ‖w‖`. -/
theorem planarChordDist_eq_csInf_affineSpan (x y : EuclideanSpace ℝ (Fin 2)) :
    planarChordDist x y =
      sInf (norm '' (affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2)))) :=
  le_antisymm
    (le_csInf (nonempty_image_norm_affineSpan_pair x y)
      (fun _ ⟨_, hw, h⟩ ↦ h ▸ planarChordDist_le_norm_of_mem_affineSpan hw))
    (csInf_le (bddBelow_image_norm_affineSpan_pair x y)
      ⟨planarLineFoot x y, planarLineFoot_mem_affineSpan x y, rfl⟩)

/-- Distinct tangent offsets produce distinct planar points under `planarChordFrame`. -/
theorem planarChordFrame_ne_of_ne {ρ γ t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) :
    planarChordFrame γ (ρ, t₁) ≠ planarChordFrame γ (ρ, t₂) := by
  intro heq
  have hnorm : ‖planarChordFrame γ (ρ, t₁) - planarChordFrame γ (ρ, t₂)‖ = 0 := by simp [heq]
  rw [norm_planarChordFrame_sub, abs_eq_zero, sub_eq_zero] at hnorm
  exact ht hnorm

/-- Orthogonal foot of `(R_γ(ρ, t₁), R_γ(ρ, t₂))` for `t₁ ≠ t₂` recovers `ρ • n(γ)`. -/
theorem planarLineFoot_planarChordFrame {ρ γ t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) :
    planarLineFoot (planarChordFrame γ (ρ, t₁)) (planarChordFrame γ (ρ, t₂)) =
      ρ • polarUnitVec γ := by
  have hdiff : planarChordFrame γ (ρ, t₂) - planarChordFrame γ (ρ, t₁) =
      (t₂ - t₁) • polarOrthVec γ := by simp only [planarChordFrame_def, sub_smul]; abel
  have hsub_ne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht.symm
  have hnorm_sq : ‖planarChordFrame γ (ρ, t₂) - planarChordFrame γ (ρ, t₁)‖ ^ 2 =
      (t₂ - t₁) ^ 2 := by
    rw [hdiff, norm_smul, norm_polarOrthVec, mul_one, Real.norm_eq_abs, sq_abs]
  have hinner : ⟪planarChordFrame γ (ρ, t₁),
      planarChordFrame γ (ρ, t₂) - planarChordFrame γ (ρ, t₁)⟫ = t₁ * (t₂ - t₁) := by
    rw [hdiff, planarChordFrame_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, inner_polarUnitVec_polarOrthVec,
      inner_polarOrthVec_self]; ring
  rw [planarLineFoot_def, hinner, hnorm_sq, hdiff, smul_smul]
  have hcancel : t₁ * (t₂ - t₁) / (t₂ - t₁) ^ 2 * (t₂ - t₁) = t₁ := by field_simp [hsub_ne]
  rw [hcancel, planarChordFrame_def, add_sub_cancel_right]

/-- Normal distance of `(R_γ(ρ, t₁), R_γ(ρ, t₂))` for `0 ≤ ρ` and `t₁ ≠ t₂` equals `ρ`. -/
theorem planarChordDist_planarChordFrame {ρ γ t₁ t₂ : ℝ} (hρ : 0 ≤ ρ) (ht : t₁ ≠ t₂) :
    planarChordDist (planarChordFrame γ (ρ, t₁)) (planarChordFrame γ (ρ, t₂)) = ρ := by
  rw [planarChordDist_def, planarLineFoot_planarChordFrame ht, norm_smul, norm_polarUnitVec,
    Real.norm_of_nonneg hρ, mul_one]

/-- For `0 < ρ` and `t₁ ≠ t₂`, `planarChordMap ρ γ t₁ t₂` lies outside
`planarChordDegenerateSet`. -/
theorem planarChordMap_notMem_planarChordDegenerateSet {ρ γ t₁ t₂ : ℝ}
    (hρ : 0 < ρ) (ht : t₁ ≠ t₂) :
    planarChordMap ρ γ t₁ t₂ ∉ planarChordDegenerateSet := by
  rw [mem_planarChordDegenerateSet_iff, planarChordMap_fst, planarChordMap_snd,
    planarChordDist_planarChordFrame hρ.le ht, not_or]
  exact ⟨planarChordFrame_ne_of_ne ht, hρ.ne'⟩

/-- Polar angle observable of `(R_γ(ρ, t₁), R_γ(ρ, t₂))` recovers `γ ∈ [0, 2π)`. -/
theorem planarChordAngle_planarChordFrame {ρ γ t₁ t₂ : ℝ} (hρ : 0 < ρ)
    (hγ : γ ∈ Set.Ico 0 (2 * Real.pi)) (ht : t₁ ≠ t₂) :
    planarChordAngle (planarChordFrame γ (ρ, t₁)) (planarChordFrame γ (ρ, t₂)) = γ := by
  rw [planarChordAngle_def, planarLineFoot_planarChordFrame ht,
    planarPolarAngle_smul_polarUnitVec hρ hγ]

/-- First signed chord coordinate of `(R_γ(ρ, t₁), R_γ(ρ, t₂))` recovers `t₁`. -/
theorem planarChordCoordFst_planarChordFrame {ρ γ t₁ t₂ : ℝ} (hρ : 0 < ρ)
    (hγ : γ ∈ Set.Ico 0 (2 * Real.pi)) (ht : t₁ ≠ t₂) :
    planarChordCoordFst (planarChordFrame γ (ρ, t₁)) (planarChordFrame γ (ρ, t₂)) = t₁ := by
  rw [planarChordCoordFst_def, planarChordAngle_planarChordFrame hρ hγ ht, planarChordFrame_def,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_polarUnitVec_polarOrthVec,
    inner_polarOrthVec_self]; ring

/-- Second signed chord coordinate of `(R_γ(ρ, t₁), R_γ(ρ, t₂))` recovers `t₂`. -/
theorem planarChordCoordSnd_planarChordFrame {ρ γ t₁ t₂ : ℝ} (hρ : 0 < ρ)
    (hγ : γ ∈ Set.Ico 0 (2 * Real.pi)) (ht : t₁ ≠ t₂) :
    planarChordCoordSnd (planarChordFrame γ (ρ, t₁)) (planarChordFrame γ (ρ, t₂)) = t₂ := by
  rw [planarChordCoordSnd_def, planarChordAngle_planarChordFrame hρ hγ ht, planarChordFrame_def,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_polarUnitVec_polarOrthVec,
    inner_polarOrthVec_self]; ring

/-- Exact left-inverse identity `Ψ(Φ(ρ, γ, t₁, t₂)) = (ρ, γ, t₁, t₂)` on
`(0, ∞) × [0, 2π) × {t₁ ≠ t₂}`. -/
theorem planarChordObs_planarChordMap {ρ γ t₁ t₂ : ℝ} (hρ : 0 < ρ)
    (hγ : γ ∈ Set.Ico 0 (2 * Real.pi)) (ht : t₁ ≠ t₂) :
    planarChordObs (planarChordMap ρ γ t₁ t₂) = (ρ, γ, t₁, t₂) := by
  simp only [planarChordObs_def, planarChordMap_fst, planarChordMap_snd,
    planarChordDist_planarChordFrame hρ.le ht, planarChordAngle_planarChordFrame hρ hγ ht,
    planarChordCoordFst_planarChordFrame hρ hγ ht,
    planarChordCoordSnd_planarChordFrame hρ hγ ht]

/-- Points outside `planarChordDegenerateSet` have distinct endpoints. -/
theorem fst_ne_snd_of_notMem_planarChordDegenerateSet
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ planarChordDegenerateSet) : p.1 ≠ p.2 := fun h ↦ hp (Or.inl h)

/-- Points outside `planarChordDegenerateSet` have strictly positive normal distance
`ρ(x, y) > 0`. -/
theorem planarChordDist_pos_of_notMem_planarChordDegenerateSet
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ planarChordDegenerateSet) : 0 < planarChordDist p.1 p.2 :=
  (planarChordDist_nonneg p.1 p.2).lt_of_ne' (fun h ↦ hp (Or.inr h))

/-- Every chord polar angle `planarChordAngle x y` lies in `[0, 2π)`. -/
theorem planarChordAngle_mem_Ico (x y : EuclideanSpace ℝ (Fin 2)) :
    planarChordAngle x y ∈ Set.Ico 0 (2 * Real.pi) :=
  planarPolarAngle_mem_Ico (planarLineFoot x y)

private lemma inner_sub_polarUnitVec_planarChordAngle_eq_zero
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ planarChordDegenerateSet) :
    ⟪p.2 - p.1, polarUnitVec (planarChordAngle p.1 p.2)⟫ = 0 := by
  have hρ : 0 < planarChordDist p.1 p.2 :=
    planarChordDist_pos_of_notMem_planarChordDegenerateSet hp
  have hfoot : planarChordDist p.1 p.2 • polarUnitVec (planarChordAngle p.1 p.2) =
      planarLineFoot p.1 p.2 :=
    norm_smul_polarUnitVec_planarPolarAngle (planarLineFoot p.1 p.2)
  have hmul : planarChordDist p.1 p.2 * ⟪p.2 - p.1, polarUnitVec (planarChordAngle p.1 p.2)⟫ =
      0 := by
    rw [← real_inner_smul_right, hfoot, real_inner_comm]
    exact inner_planarLineFoot_sub_eq_zero p.1 p.2
  exact (mul_eq_zero.mp hmul).resolve_left hρ.ne'

private lemma inner_fst_polarUnitVec_planarChordAngle
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ planarChordDegenerateSet) :
    ⟪p.1, polarUnitVec (planarChordAngle p.1 p.2)⟫ = planarChordDist p.1 p.2 := by
  have hx : p.1 = planarLineFoot p.1 p.2 +
      (⟪p.1, p.2 - p.1⟫ / ‖p.2 - p.1‖ ^ 2) • (p.2 - p.1) := by
    rw [planarLineFoot_def, sub_add_cancel]
  have hfoot : planarLineFoot p.1 p.2 =
      planarChordDist p.1 p.2 • polarUnitVec (planarChordAngle p.1 p.2) :=
    (norm_smul_polarUnitVec_planarPolarAngle (planarLineFoot p.1 p.2)).symm
  nth_rw 1 [hx]
  rw [inner_add_left, real_inner_smul_left, inner_sub_polarUnitVec_planarChordAngle_eq_zero hp,
    hfoot, real_inner_smul_left, inner_polarUnitVec_self]; ring

private lemma inner_snd_polarUnitVec_planarChordAngle
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ planarChordDegenerateSet) :
    ⟪p.2, polarUnitVec (planarChordAngle p.1 p.2)⟫ = planarChordDist p.1 p.2 := by
  have hy : p.2 = p.1 + (p.2 - p.1) := (add_sub_cancel p.1 p.2).symm
  nth_rw 1 [hy]
  rw [inner_add_left, inner_fst_polarUnitVec_planarChordAngle hp,
    inner_sub_polarUnitVec_planarChordAngle_eq_zero hp, add_zero]

/-- Exact right-inverse identity `Φ(Ψ(x, y)) = (x, y)` off `planarChordDegenerateSet`. -/
theorem planarChordMapTuple_planarChordObs
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ planarChordDegenerateSet) :
    planarChordMapTuple (planarChordObs p) = p := by
  apply Prod.ext
  · simp only [planarChordObs_def, planarChordMapTuple_mk, planarChordMap_fst,
      planarChordFrame_def, planarChordCoordFst_def]
    rw [← inner_fst_polarUnitVec_planarChordAngle hp, inner_polarUnitVec_right,
      inner_polarOrthVec_right]
    exact polarCoordProjUnit_smul_add_polarCoordProjOrth_smul (planarChordAngle p.1 p.2) p.1
  · simp only [planarChordObs_def, planarChordMapTuple_mk, planarChordMap_snd,
      planarChordFrame_def, planarChordCoordSnd_def]
    rw [← inner_snd_polarUnitVec_planarChordAngle hp, inner_polarUnitVec_right,
      inner_polarOrthVec_right]
    exact polarCoordProjUnit_smul_add_polarCoordProjOrth_smul (planarChordAngle p.1 p.2) p.2

/-- Chord length equals `|t₁(x, y) - t₂(x, y)|` off `planarChordDegenerateSet`. -/
theorem norm_sub_eq_abs_planarChordCoord_sub
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ planarChordDegenerateSet) :
    ‖p.1 - p.2‖ = |planarChordCoordFst p.1 p.2 - planarChordCoordSnd p.1 p.2| := by
  have hrec := planarChordMapTuple_planarChordObs hp
  have hsub : p.1 - p.2 =
      planarChordFrame (planarChordAngle p.1 p.2)
        (planarChordDist p.1 p.2, planarChordCoordFst p.1 p.2) -
      planarChordFrame (planarChordAngle p.1 p.2)
        (planarChordDist p.1 p.2, planarChordCoordSnd p.1 p.2) :=
    congrArg₂ (· - ·) (congrArg Prod.fst hrec).symm (congrArg Prod.snd hrec).symm
  rw [hsub, norm_planarChordFrame_sub]

/-- Off `planarChordDegenerateSet`, the signed chord coordinates `t₁(x, y)` and `t₂(x, y)` are
distinct. -/
theorem planarChordCoordFst_ne_planarChordCoordSnd
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ planarChordDegenerateSet) :
    planarChordCoordFst p.1 p.2 ≠ planarChordCoordSnd p.1 p.2 := by
  intro heq
  have hpos : 0 < ‖p.1 - p.2‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fst_ne_snd_of_notMem_planarChordDegenerateSet hp))
  rw [norm_sub_eq_abs_planarChordCoord_sub hp, heq, sub_self, abs_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Pythagorean norm identity `‖x‖² = ρ(x, y)² + t₁(x, y)²` off `planarChordDegenerateSet`. -/
theorem norm_fst_sq_eq_planarChordDist_sq_add_planarChordCoordFst_sq
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ planarChordDegenerateSet) :
    ‖p.1‖ ^ 2 = planarChordDist p.1 p.2 ^ 2 + planarChordCoordFst p.1 p.2 ^ 2 :=
  (congrArg (fun v ↦ ‖v‖ ^ 2)
    (congrArg Prod.fst (planarChordMapTuple_planarChordObs hp)).symm).trans
    (norm_planarChordFrame_sq _ _)

/-- Pythagorean norm identity `‖y‖² = ρ(x, y)² + t₂(x, y)²` off `planarChordDegenerateSet`. -/
theorem norm_snd_sq_eq_planarChordDist_sq_add_planarChordCoordSnd_sq
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ planarChordDegenerateSet) :
    ‖p.2‖ ^ 2 = planarChordDist p.1 p.2 ^ 2 + planarChordCoordSnd p.1 p.2 ^ 2 :=
  (congrArg (fun v ↦ ‖v‖ ^ 2)
    (congrArg Prod.snd (planarChordMapTuple_planarChordObs hp)).symm).trans
    (norm_planarChordFrame_sq _ _)

/-! ### Concrete Non-Degenerate and Degenerate Benchmark Examples -/

/-- Orthogonal foot of the horizontal chord between `(1, 1)` and `(-1, 1)` is `(0, 1)`. -/
theorem planarLineFoot_one_one_neg_one_one :
    planarLineFoot !₂[(1 : ℝ), 1] !₂[(-1 : ℝ), 1] = !₂[(0 : ℝ), 1] := by
  have hx : (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) =
      planarChordFrame (Real.pi / 2) (1, -1) := by ext i; fin_cases i <;> simp
  have hy : (!₂[(-1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) =
      planarChordFrame (Real.pi / 2) (1, 1) := by ext i; fin_cases i <;> simp
  rw [hx, hy, planarLineFoot_planarChordFrame (by norm_num : (-1 : ℝ) ≠ 1), one_smul]
  ext i; fin_cases i <;> simp

/-- The horizontal chord `((1, 1), (-1, 1))` at height `1` lies outside
`planarChordDegenerateSet`. -/
theorem one_one_neg_one_one_notMem_planarChordDegenerateSet :
    (!₂[(1 : ℝ), 1], !₂[(-1 : ℝ), 1]) ∉ planarChordDegenerateSet := by
  rw [mem_planarChordDegenerateSet_iff_det_eq_zero]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- The origin-collinear pair `((1, 0), (2, 0))` lies in `planarChordDegenerateSet`. -/
theorem one_zero_two_zero_mem_planarChordDegenerateSet :
    (!₂[(1 : ℝ), 0], !₂[(2 : ℝ), 0]) ∈ planarChordDegenerateSet := by
  rw [mem_planarChordDegenerateSet_iff_det_eq_zero]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- Both `planarChordDegenerateSet` and its complement are inhabited. -/
theorem exists_mem_and_notMem_planarChordDegenerateSet :
    (∃ p, p ∈ planarChordDegenerateSet) ∧ (∃ p, p ∉ planarChordDegenerateSet) :=
  ⟨⟨(!₂[1, 0], !₂[2, 0]), one_zero_two_zero_mem_planarChordDegenerateSet⟩,
    ⟨(!₂[1, 1], !₂[-1, 1]), one_one_neg_one_one_notMem_planarChordDegenerateSet⟩⟩

end PaperLib.MeasureTheory
