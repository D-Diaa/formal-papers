module

public import PaperLib.Geometry.AffineDifferentialGeometry.SharpCone
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Model Lorentz Cones, Planar Volume Form, Positive Octant, and Half-Plane Witnesses

Explicit proved under standard Lean axioms model cones (`futureLorentzCone`, `futureLightCone2`,
`positiveOctant3`,
`upperHalfPlane2`), the canonical Minkowski self-duality equivalence `dualLorentzEquiv2`, and the
standard planar volume form `planarVolumeForm`, together with their sharp-cone, strict-convexity,
and open-dual-cone characterizations.

## Main declarations

- `TauCeti.futureLorentzCone`, `TauCeti.futureLightCone2`, `TauCeti.dualLorentzEquiv2`,
  `TauCeti.planarVolumeForm`, `TauCeti.positiveOctant3`, `TauCeti.upperHalfPlane2`.
- `TauCeti.isOpen_futureLorentzCone`, `TauCeti.closure_futureLorentzCone_eq`,
  `TauCeti.frontier_futureLorentzCone_eq`, `TauCeti.isSharpConvexCone_futureLorentzCone`,
  `TauCeti.isStrictlyConvexCone_futureLorentzCone`, `TauCeti.isSharpConvexCone_futureLightCone2`,
  `TauCeti.isStrictlyConvexCone_futureLightCone2`, `TauCeti.openDualCone_futureLightCone2_eq`,
  `TauCeti.dualLorentzEquiv2_image_futureLightCone2`,
  `TauCeti.isStrictlyConvexCone_openDualCone_futureLightCone2`.
- `TauCeti.planarVolumeForm_ne_zero`, `TauCeti.isSharpConvexCone_positiveOctant3`,
  `TauCeti.not_isStrictlyConvexCone_positiveOctant3`, `TauCeti.openDualCone_positiveOctant3_eq`,
  `TauCeti.not_isStrictlyConvexCone_openDualCone_positiveOctant3`,
  `TauCeti.not_isSharpConvexCone_upperHalfPlane2`, `TauCeti.openDualCone_upperHalfPlane2_eq_empty`.
-/

@[expose] public section

open Filter Set Topology

namespace TauCeti

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))

/-! ### Model cones and canonical planar volume form -/

section ModelCones

/-- Future Lorentz cone `{(t, x) ∈ ℝ × E | ‖x‖ < t}` over a normed group `E`. -/
def futureLorentzCone (E : Type*) [NormedAddCommGroup E] : Set (ℝ × E) := {v : ℝ × E | ‖v.2‖ < v.1}

/-- Definitional unfolding of `futureLorentzCone E`. -/
lemma futureLorentzCone_def (E : Type*) [NormedAddCommGroup E] :
    futureLorentzCone E = {v : ℝ × E | ‖v.2‖ < v.1} := rfl

/-- Membership characterization for `futureLorentzCone E`. -/
@[simp, grind =] lemma mem_futureLorentzCone_iff {E : Type*} [NormedAddCommGroup E] {v : ℝ × E} :
    v ∈ futureLorentzCone E ↔ ‖v.2‖ < v.1 := Iff.rfl

/-- `futureLorentzCone E` is open in `ℝ × E`. -/
lemma isOpen_futureLorentzCone (E : Type*) [NormedAddCommGroup E] : IsOpen (futureLorentzCone E) :=
  isOpen_lt (continuous_norm.comp continuous_snd) continuous_fst

/-- The closure of `futureLorentzCone E` is `{(t, x) | ‖x‖ ≤ t}`. -/
lemma closure_futureLorentzCone_eq (E : Type*) [NormedAddCommGroup E] :
    closure (futureLorentzCone E) = {v : ℝ × E | ‖v.2‖ ≤ v.1} := by
  refine Subset.antisymm (closure_minimal (fun _ hv ↦ (mem_futureLorentzCone_iff.mp hv).le)
    (isClosed_le (continuous_norm.comp continuous_snd) continuous_fst)) fun v hv ↦ ?_
  have ht : Tendsto (fun n : ℕ ↦ (v.1 + ((n : ℝ) + 1)⁻¹, v.2)) atTop (𝓝 v) := by
    simpa only [add_zero] using (tendsto_const_nhds.add tendsto_inv_nat_add_one).prodMk_nhds
      tendsto_const_nhds
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
  have hp : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  have hv' : ‖v.2‖ ≤ v.1 := hv; rw [mem_futureLorentzCone_iff]; linarith

/-- The frontier of `futureLorentzCone E` is `{(t, x) | ‖x‖ = t}`. -/
lemma frontier_futureLorentzCone_eq (E : Type*) [NormedAddCommGroup E] :
    frontier (futureLorentzCone E) = {v : ℝ × E | ‖v.2‖ = v.1} := by
  rw [frontier, closure_futureLorentzCone_eq, (isOpen_futureLorentzCone E).interior_eq]
  ext v; change (‖v.2‖ ≤ v.1 ∧ ¬ ‖v.2‖ < v.1) ↔ ‖v.2‖ = v.1
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp h2), fun h ↦ ⟨h.le, not_lt_of_ge h.ge⟩⟩

/-- For every real normed space `E`, `futureLorentzCone E` is a sharp open convex cone. -/
theorem isSharpConvexCone_futureLorentzCone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsSharpConvexCone (futureLorentzCone E) := by
  refine ⟨isOpen_futureLorentzCone E, ⟨(1, 0), by simp⟩, ?_, by simp, fun v hv t ht ↦ ?_,
    fun v hv hnv ↦ ?_⟩
  · intro x hx y hy a b ha hb hab; rw [mem_futureLorentzCone_iff] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha_p
    · rw [zero_add] at hab; subst hab; simpa using hy
    · rcases hb.eq_or_lt with rfl | hb_p
      · rw [add_zero] at hab; subst hab; simpa using hx
      · calc ‖a • x.2 + b • y.2‖ ≤ ‖a • x.2‖ + ‖b • y.2‖ := norm_add_le _ _
          _ = a * ‖x.2‖ + b * ‖y.2‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha_p.le, Real.norm_of_nonneg hb_p.le]
          _ < a * x.1 + b * y.1 :=
            add_lt_add (mul_lt_mul_of_pos_left hx ha_p) (mul_lt_mul_of_pos_left hy hb_p)
  · rw [mem_futureLorentzCone_iff] at hv ⊢
    change ‖t • v.2‖ < t * v.1; rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_lt_mul_of_pos_left hv ht
  · rw [closure_futureLorentzCone_eq] at hv hnv
    have h1 : ‖v.2‖ ≤ v.1 := hv; have h2 : ‖-v.2‖ ≤ -v.1 := hnv; rw [norm_neg] at h2
    exact Prod.ext (by change v.1 = 0; linarith [norm_nonneg v.2])
      (norm_le_zero_iff.mp (by linarith))

/-- For every real inner product space `E`, `futureLorentzCone E` is strictly convex. -/
theorem isStrictlyConvexCone_futureLorentzCone (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsStrictlyConvexCone (futureLorentzCone E) := by
  refine ⟨isSharpConvexCone_futureLorentzCone E, fun u v hu0 hv0 hu_fr hv_fr hnc w hw ↦ ?_⟩
  rw [frontier_futureLorentzCone_eq] at hu_fr hv_fr
  have hu_eq : ‖u.2‖ = u.1 := hu_fr; have hv_eq : ‖v.2‖ = v.1 := hv_fr
  have hpos : ∀ {z : ℝ × E}, z ≠ 0 → ‖z.2‖ = z.1 → 0 < z.1 := fun hz0 hzeq ↦
    (norm_nonneg _).eq_or_lt.elim
      (fun h0 ↦ False.elim (hz0 (Prod.ext (hzeq.symm.trans h0.symm) (norm_eq_zero.mp h0.symm))))
      (fun hp ↦ hzeq ▸ hp)
  have hu1 : 0 < u.1 := hpos hu0 hu_eq; have hv1 : 0 < v.1 := hpos hv0 hv_eq
  rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
  rw [mem_futureLorentzCone_iff]; change ‖a • u.2 + b • v.2‖ < a * u.1 + b * v.1; by_contra! hge
  have hna : ‖a • u.2‖ = a * u.1 := by rw [norm_smul, Real.norm_of_nonneg ha.le, hu_eq]
  have hnb : ‖b • v.2‖ = b * v.1 := by rw [norm_smul, Real.norm_of_nonneg hb.le, hv_eq]
  have hcol := norm_add_eq_iff_real.mp (le_antisymm (norm_add_le _ _) (by linarith))
  rw [hna, hnb, smul_smul, smul_smul] at hcol
  have hsmul : v.1 • u.2 = u.1 • v.2 := by
    have h1 := congrArg ((a * b)⁻¹ • ·) hcol
    rwa [smul_smul, smul_smul, show (a * b)⁻¹ * (b * v.1 * a) = v.1 by field_simp [ha.ne', hb.ne'],
      show (a * b)⁻¹ * (a * u.1 * b) = u.1 by field_simp [ha.ne', hb.ne']] at h1
  apply hnc (u.1 / v.1) (div_pos hu1 hv1); ext
  · simp [div_mul_cancel₀ _ hv1.ne']
  · change u.2 = (u.1 / v.1) • v.2
    have h2 := congrArg (v.1⁻¹ • ·) hsmul
    rwa [smul_smul, inv_mul_cancel₀ hv1.ne', one_smul, smul_smul, inv_mul_eq_div] at h2

/-- The planar future light cone `{(t, x) ∈ ℝ × ℝ | |x| < t}`. -/
def futureLightCone2 : Set (ℝ × ℝ) := futureLorentzCone ℝ

/-- Definitional unfolding of `futureLightCone2`. -/
lemma futureLightCone2_def : futureLightCone2 = futureLorentzCone ℝ := rfl

/-- Membership characterization for `futureLightCone2`. -/
@[simp, grind =] lemma mem_futureLightCone2_iff {v : ℝ × ℝ} :
    v ∈ futureLightCone2 ↔ |v.2| < v.1 := by simp [futureLightCone2, Real.norm_eq_abs]

/-- The closure of `futureLightCone2` is `{(t, x) ∈ ℝ × ℝ | |x| ≤ t}`. -/
lemma closure_futureLightCone2_eq : closure futureLightCone2 = {v : ℝ × ℝ | |v.2| ≤ v.1} := by
  simpa [futureLightCone2, Real.norm_eq_abs] using closure_futureLorentzCone_eq ℝ

/-- The frontier of `futureLightCone2` is `{(t, x) ∈ ℝ × ℝ | |x| = t}`. -/
lemma frontier_futureLightCone2_eq : frontier futureLightCone2 = {v : ℝ × ℝ | |v.2| = v.1} := by
  simpa [futureLightCone2, Real.norm_eq_abs] using frontier_futureLorentzCone_eq ℝ

/-- `futureLightCone2` is a sharp open convex cone in `ℝ × ℝ`. -/
theorem isSharpConvexCone_futureLightCone2 : IsSharpConvexCone futureLightCone2 :=
  isSharpConvexCone_futureLorentzCone ℝ

/-- `futureLightCone2` is a strictly convex sharp open convex cone in `ℝ × ℝ`. -/
theorem isStrictlyConvexCone_futureLightCone2 : IsStrictlyConvexCone futureLightCone2 :=
  isStrictlyConvexCone_futureLorentzCone ℝ

private lemma strongDual2_apply (φ : StrongDual ℝ (ℝ × ℝ)) (v : ℝ × ℝ) :
    φ v = φ (1, 0) * v.1 + φ (0, 1) * v.2 := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  simp [mul_comm]

/-- Minkowski inner-product self-duality equivalence `v ↦ ((w) ↦ v.1 * w.1 - v.2 * w.2)` from
`ℝ × ℝ` onto `StrongDual ℝ (ℝ × ℝ)`. -/
noncomputable def dualLorentzEquiv2 : (ℝ × ℝ) ≃L[ℝ] StrongDual ℝ (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ - v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
      invFun := fun φ ↦ (φ (1, 0), -φ (0, 1))
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun w ↦ by simp; ring
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun w ↦ by simp; ring
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
      right_inv := fun φ ↦ ContinuousLinearMap.ext fun w ↦ by rw [strongDual2_apply φ w]; simp }

/-- Evaluation formula for `dualLorentzEquiv2 v w`. -/
@[simp, grind =] lemma dualLorentzEquiv2_apply (v w : ℝ × ℝ) :
    dualLorentzEquiv2 v w = v.1 * w.1 - v.2 * w.2 := by
  change (v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ - v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) w = _; simp

/-- The open dual cone of `futureLightCone2` consists of functionals `φ` with
`|φ (0, 1)| < φ (1, 0)`. -/
theorem openDualCone_futureLightCone2_eq :
    openDualCone futureLightCone2 = {φ : StrongDual ℝ (ℝ × ℝ) | |φ (0, 1)| < φ (1, 0)} := by
  ext φ; rw [mem_openDualCone_iff, Set.mem_ofPred_eq]
  refine ⟨fun hφ ↦ ?_, fun hlt v hv0 hv_cl ↦ ?_⟩
  · have h1 : 0 < φ (1, 1) := hφ (by simp) (by rw [closure_futureLightCone2_eq]; simp)
    have h2 : 0 < φ (1, -1) := hφ (by simp) (by rw [closure_futureLightCone2_eq]; simp)
    rw [strongDual2_apply] at h1 h2; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rw [closure_futureLightCone2_eq] at hv_cl; have hv_le : |v.2| ≤ v.1 := hv_cl
    have hv1 : 0 < v.1 := (abs_nonneg v.2).eq_or_lt.elim
      (fun h0 ↦ ((abs_nonneg v.2).trans hv_le).eq_or_lt.elim
        (fun h1 ↦ False.elim (hv0 (Prod.ext h1.symm (abs_eq_zero.mp h0.symm)))) id)
      (fun hp ↦ hp.trans_le hv_le)
    rw [strongDual2_apply]
    have h1 : -(φ (0, 1) * v.2) ≤ |φ (0, 1)| * |v.2| := by rw [← abs_mul]; exact neg_le_abs _
    linarith [mul_le_mul_of_nonneg_left hv_le (abs_nonneg (φ (0, 1))),
      mul_lt_mul_of_pos_right hlt hv1]

/-- `dualLorentzEquiv2` maps `futureLightCone2` onto its open dual cone. -/
theorem dualLorentzEquiv2_image_futureLightCone2 :
    dualLorentzEquiv2 '' futureLightCone2 = openDualCone futureLightCone2 := by
  rw [openDualCone_futureLightCone2_eq]; ext φ
  refine ⟨fun ⟨v, hv, h⟩ ↦ h ▸ by
      have h1 : dualLorentzEquiv2 v (1, 0) = v.1 := by simp [dualLorentzEquiv2_apply]
      have h2 : dualLorentzEquiv2 v (0, 1) = -v.2 := by simp [dualLorentzEquiv2_apply]
      rw [Set.mem_ofPred_eq, h1, h2, abs_neg]; exact hv,
    fun hφ ↦ ⟨(φ (1, 0), -φ (0, 1)), by simpa [mem_futureLightCone2_iff, abs_neg] using hφ,
      ContinuousLinearMap.ext fun w ↦ by rw [dualLorentzEquiv2_apply, strongDual2_apply φ w]; ring⟩⟩

/-- The open dual cone of `futureLightCone2` is strictly convex. -/
theorem isStrictlyConvexCone_openDualCone_futureLightCone2 :
    IsStrictlyConvexCone (openDualCone futureLightCone2) :=
  dualLorentzEquiv2_image_futureLightCone2 ▸
    isStrictlyConvexCone_futureLightCone2.image_cle dualLorentzEquiv2

/-- Standard planar volume form `ω₂((t₁, x₁), (t₂, x₂)) = t₁ x₂ - x₁ t₂` on `ℝ × ℝ`. -/
def planarVolumeForm : AlternatingMap ℝ (ℝ × ℝ) ℝ (Fin 2) where
  toFun v := (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1
  map_update_add' v i x y := by fin_cases i <;> simp <;> ring
  map_update_smul' v i c x := by fin_cases i <;> simp <;> ring
  map_eq_zero_of_eq' v i j h hij := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simp only [Fin.zero_eta, Fin.mk_one] at h; rw [h]; ring
    · simp only [Fin.zero_eta, Fin.mk_one] at h; rw [h]; ring
    · exact False.elim (hij rfl)

/-- Evaluation formula for `planarVolumeForm v`. -/
@[simp, grind =] lemma planarVolumeForm_apply (v : Fin 2 → ℝ × ℝ) :
    planarVolumeForm v = (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1 := rfl

/-- The standard planar volume form is nonzero. -/
theorem planarVolumeForm_ne_zero : planarVolumeForm ≠ 0 := fun h0 ↦ by
  have h1 : planarVolumeForm ![(1, 0), (0, 1)] = 0 := by rw [h0]; rfl
  simp at h1

/-- The positive octant `{(x, y, z) ∈ ℝ³ | 0 < x ∧ 0 < y ∧ 0 < z}`. -/
def positiveOctant3 : Set (ℝ × ℝ × ℝ) := {v : ℝ × ℝ × ℝ | 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2}

/-- Definitional unfolding of `positiveOctant3`. -/
lemma positiveOctant3_def :
    positiveOctant3 = {v : ℝ × ℝ × ℝ | 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2} := rfl

/-- Membership characterization for `positiveOctant3`. -/
@[simp, grind =] lemma mem_positiveOctant3_iff {v : ℝ × ℝ × ℝ} :
    v ∈ positiveOctant3 ↔ 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 := Iff.rfl

private lemma closure_positiveOctant3_eq :
    closure positiveOctant3 = {v : ℝ × ℝ × ℝ | 0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2} := by
  refine Subset.antisymm (closure_minimal (fun _ hv ↦ ⟨hv.1.le, hv.2.1.le, hv.2.2.le⟩)
    ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        (isClosed_le continuous_const (continuous_snd.comp continuous_snd))))) fun v hv ↦ ?_
  have ht : Tendsto (fun n : ℕ ↦
      (v.1 + ((n : ℝ) + 1)⁻¹, v.2.1 + ((n : ℝ) + 1)⁻¹, v.2.2 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 v) := by
    simpa only [add_zero] using (tendsto_const_nhds.add tendsto_inv_nat_add_one).prodMk_nhds
      ((tendsto_const_nhds.add tendsto_inv_nat_add_one).prodMk_nhds
        (tendsto_const_nhds.add tendsto_inv_nat_add_one))
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
  have hp : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  exact ⟨by linarith [hv.1], by linarith [hv.2.1], by linarith [hv.2.2]⟩

/-- `positiveOctant3` is a sharp open convex cone in `ℝ × ℝ × ℝ`. -/
theorem isSharpConvexCone_positiveOctant3 : IsSharpConvexCone positiveOctant3 := by
  refine ⟨(isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
        (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))),
    ⟨(1, 1, 1), by simp⟩, ?_, by simp,
    fun v hv t ht ↦ ⟨mul_pos ht hv.1, mul_pos ht hv.2.1, mul_pos ht hv.2.2⟩, fun v hv hnv ↦ ?_⟩
  · intro x hx y hy a b ha hb hab; rw [mem_positiveOctant3_iff] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha_p
    · rw [zero_add] at hab; subst hab; simpa using hy
    · exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha_p hx.1) (mul_nonneg hb hy.1.le),
        add_pos_of_pos_of_nonneg (mul_pos ha_p hx.2.1) (mul_nonneg hb hy.2.1.le),
        add_pos_of_pos_of_nonneg (mul_pos ha_p hx.2.2) (mul_nonneg hb hy.2.2.le)⟩
  · rw [closure_positiveOctant3_eq] at hv hnv; obtain ⟨h1, h2, h3⟩ := hv; obtain ⟨n1, n2, n3⟩ := hnv
    simp only [Prod.fst_neg, Prod.snd_neg] at n1 n2 n3; ext <;> dsimp <;> linarith

/-- `positiveOctant3` is not strictly convex because its coordinate faces contain open segments. -/
theorem not_isStrictlyConvexCone_positiveOctant3 :
    ¬ IsStrictlyConvexCone positiveOctant3 := fun h ↦ by
  let u : ℝ × ℝ × ℝ := (1, 1, 0); let v : ℝ × ℝ × ℝ := (2, 1, 0)
  have hmem := h.2 (u := u) (v := v) (by simp [u]) (by simp [v])
    (by rw [h.1.frontier_eq, closure_positiveOctant3_eq]; simp [u])
    (by rw [h.1.frontier_eq, closure_positiveOctant3_eq]; simp [v])
    (fun t _ heq ↦ by
      have h1 : (1 : ℝ) = t * 2 := congrArg Prod.fst heq
      have h2 : (1 : ℝ) = t * 1 := congrArg (Prod.fst ∘ Prod.snd) heq; linarith)
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  simp [u, v] at hmem

private lemma strongDual3_apply (φ : StrongDual ℝ (ℝ × ℝ × ℝ)) (v : ℝ × ℝ × ℝ) :
    φ v = φ (1, 0, 0) * v.1 + φ (0, 1, 0) * v.2.1 + φ (0, 0, 1) * v.2.2 := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      v.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
  simp [mul_comm]

/-- The open dual cone of `positiveOctant3` consists of functionals positive on basis vectors. -/
theorem openDualCone_positiveOctant3_eq :
    openDualCone positiveOctant3 =
      {φ : StrongDual ℝ (ℝ × ℝ × ℝ) | 0 < φ (1, 0, 0) ∧ 0 < φ (0, 1, 0) ∧ 0 < φ (0, 0, 1)} := by
  ext φ; rw [mem_openDualCone_iff, Set.mem_ofPred_eq]
  refine ⟨fun hφ ↦ ⟨hφ (by simp) (by rw [closure_positiveOctant3_eq]; simp),
      hφ (by simp) (by rw [closure_positiveOctant3_eq]; simp),
      hφ (by simp) (by rw [closure_positiveOctant3_eq]; simp)⟩,
    fun ⟨ha, hb, hc⟩ v hv0 hv_cl ↦ ?_⟩
  rw [closure_positiveOctant3_eq] at hv_cl; obtain ⟨h1, h2, h3⟩ := hv_cl; rw [strongDual3_apply]
  rcases h1.eq_or_lt with h10 | h1p
  · rcases h2.eq_or_lt with h20 | h2p
    · rcases h3.eq_or_lt with h30 | h3p
      · exact False.elim (hv0 (Prod.ext h10.symm (Prod.ext h20.symm h30.symm)))
      · nlinarith [mul_pos hc h3p]
    · nlinarith [mul_pos hb h2p, mul_nonneg hc.le h3]
  · nlinarith [mul_pos ha h1p, mul_nonneg hb.le h2, mul_nonneg hc.le h3]

/-- The open dual cone of `positiveOctant3` is not strictly convex. -/
theorem not_isStrictlyConvexCone_openDualCone_positiveOctant3 :
    ¬ IsStrictlyConvexCone (openDualCone positiveOctant3) := by
  let e : (ℝ × ℝ × ℝ) ≃L[ℝ] StrongDual ℝ (ℝ × ℝ × ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v ↦
          v.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
            v.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
            v.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        invFun := fun φ ↦ (φ (1, 0, 0), φ (0, 1, 0), φ (0, 0, 1))
        map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun w ↦ by simp; ring
        map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun w ↦ by simp; ring
        left_inv := fun ⟨_, _, _⟩ ↦ by ext <;> simp
        right_inv := fun φ ↦ ContinuousLinearMap.ext fun w ↦ by rw [strongDual3_apply φ w]; simp }
  have himg : e '' positiveOctant3 = openDualCone positiveOctant3 := by
    rw [openDualCone_positiveOctant3_eq]; ext φ
    exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ by simpa [e] using hv,
      fun hφ ↦ ⟨(φ (1, 0, 0), φ (0, 1, 0), φ (0, 0, 1)), hφ,
        ContinuousLinearMap.ext fun w ↦ by rw [strongDual3_apply φ w]; simp [e]⟩⟩
  rw [← himg, isStrictlyConvexCone_image_cle_iff]; exact not_isStrictlyConvexCone_positiveOctant3

/-- The open upper half-plane `{(x, y) ∈ ℝ × ℝ | 0 < y}`. -/
def upperHalfPlane2 : Set (ℝ × ℝ) := {v : ℝ × ℝ | 0 < v.2}

/-- Definitional unfolding of `upperHalfPlane2`. -/
lemma upperHalfPlane2_def : upperHalfPlane2 = {v : ℝ × ℝ | 0 < v.2} := rfl

/-- Membership characterization for `upperHalfPlane2`. -/
@[simp, grind =] lemma mem_upperHalfPlane2_iff {v : ℝ × ℝ} : v ∈ upperHalfPlane2 ↔ 0 < v.2 :=
  Iff.rfl

/-- `upperHalfPlane2` is open in `ℝ × ℝ`. -/
lemma isOpen_upperHalfPlane2 : IsOpen upperHalfPlane2 := isOpen_lt continuous_const continuous_snd

/-- `upperHalfPlane2` is nonempty. -/
lemma nonempty_upperHalfPlane2 : upperHalfPlane2.Nonempty := ⟨(0, 1), by simp⟩

/-- `upperHalfPlane2` is convex over `ℝ`. -/
lemma convex_upperHalfPlane2 : Convex ℝ upperHalfPlane2 := by
  intro x hx y hy a b ha hb hab; rw [mem_upperHalfPlane2_iff] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha_p
  · rw [zero_add] at hab; subst hab; simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_p hx) (mul_nonneg hb hy.le)

/-- `upperHalfPlane2` excludes the origin. -/
lemma zero_notMem_upperHalfPlane2 : (0 : ℝ × ℝ) ∉ upperHalfPlane2 := by simp

/-- `upperHalfPlane2` is invariant under positive real scaling. -/
lemma smul_mem_upperHalfPlane2 {v : ℝ × ℝ} (hv : v ∈ upperHalfPlane2) {t : ℝ} (ht : 0 < t) :
    t • v ∈ upperHalfPlane2 := mul_pos ht hv

private lemma pair_zero_mem_closure_upperHalfPlane2 (x : ℝ) :
    (x, (0 : ℝ)) ∈ closure upperHalfPlane2 :=
  mem_closure_of_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_inv_nat_add_one)
    (Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))

/-- `upperHalfPlane2` is not a sharp convex cone because its closure contains `±(1, 0)`. -/
theorem not_isSharpConvexCone_upperHalfPlane2 : ¬ IsSharpConvexCone upperHalfPlane2 := fun h ↦
  h.closure_lineFree (by simp) (pair_zero_mem_closure_upperHalfPlane2 1)
    (by simpa using pair_zero_mem_closure_upperHalfPlane2 (-1))

/-- The open dual cone of `upperHalfPlane2` is empty. -/
theorem openDualCone_upperHalfPlane2_eq_empty : openDualCone upperHalfPlane2 = ∅ := by
  ext φ; simp only [mem_openDualCone_iff, mem_empty_iff_false, iff_false]; intro hφ
  have h1 := hφ (by simp) (pair_zero_mem_closure_upperHalfPlane2 1)
  have h2 := hφ (by simp) (pair_zero_mem_closure_upperHalfPlane2 (-1))
  rw [show ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) by ext <;> simp, map_neg] at h2; linarith

end ModelCones

end TauCeti
