module

public import PaperLib.AlgebraicGeometry.BridgelandStability.SupportWallCrossing
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Thin-Slice Phase Lifting, Deformed Support Bounds, and Active Lattice Finiteness

For an essentially small triangulated category `D` equipped with an additive class map
`cl : TauCeti.TriangulatedK0 D →+ V` into a real normed space `V` and a reference Bridgeland
stability condition `σ₀ : BridgelandStabilitySpace D cl`, this module develops the analytic and
homological foundation for deforming central charges on thin phase slices `σ₀.slicing.sliceIoc a b`
of width `0 < b - a ≤ 7 / 8`. Rotating the midpoint `(a + b) / 2` to the positive real axis via
`thinCenterRot a b` maps reference and deformed central charges into the open right half-plane,
yielding uniform norm-support bounds, polar reconstruction for `thinLiftedPhase`, extremal
Harder–Narasimhan phase enclosure, overlap gluing independence, the triangulated see-saw
equivalences, and bounded-norm finiteness of discrete additive subgroups in finite dimension.

## Main declarations

- `CategoryTheory.Triangulated.thinCenterRot`,
  `CategoryTheory.Triangulated.thinLiftedPhase`,
  `CategoryTheory.Triangulated.thinSupportConst`,
  `CategoryTheory.Triangulated.thinDeformRadius`:
  centering rotation, lifted phase on a thin slice, chosen norm-support constant, and admissible
  operator-norm deformation radius.
- `CategoryTheory.Triangulated.thinSupportConst_pos`,
  `CategoryTheory.Triangulated.thinDeformRadius_pos`,
  `CategoryTheory.Triangulated.thinLiftedPhase_congr_iso`,
  `CategoryTheory.Triangulated.thinLiftedPhase_shift`:
  strict positivity of support and deformation constants, isomorphism invariance, and shift
  equivariance of `thinLiftedPhase`.
- `CategoryTheory.Triangulated.re_thinCenterRot_centralCharge_pos_and_norm_le`,
  `CategoryTheory.Triangulated.re_thinCenterRot_deformed_pos_and_norm_le`,
  `CategoryTheory.Triangulated.exists_pos_deformed_charge_eq`:
  open right half-plane positivity, deformed norm-support inequality, and polar charge
  decomposition along `thinLiftedPhase`.
- `CategoryTheory.Triangulated.thinLiftedPhase_mem_Ioo_botPhase_topPhase`,
  `CategoryTheory.Triangulated.thinLiftedPhase_eq_of_overlap`,
  `CategoryTheory.Triangulated.thinLiftedPhase_seesaw_of_distTriang`,
  `CategoryTheory.Triangulated.finite_thinActiveLattice`:
  `ε`-enclosure between `botPhase` and `topPhase`, slice-overlap independence, right half-plane
  see-saw equivalences on distinguished triangles, and bounded-norm finiteness of discrete lattices.
-/

@[expose] public section

universe w u₁ u uV

namespace CategoryTheory.Triangulated

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {D : Type u} [Category.{u₁} D] [EssentiallySmall.{w} D]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Unit-modulus rotation centering the interval `(a, b]` on the positive real axis. -/
noncomputable def thinCenterRot (a b : ℝ) : ℂ :=
  Complex.exp (-((((a + b) / 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I)

/-- Lifted phase on a thin slice `(a, b]` measured relative to `(a + b) / 2`. -/
noncomputable def thinLiftedPhase {V : Type uV} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (W : V →L[ℝ] ℂ) (cl : TauCeti.TriangulatedK0 D →+ V) (a b : ℝ) (X : D) : ℝ :=
  (a + b) / 2 + (thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of X))).arg / Real.pi

/-- Chosen norm-support constant for `σ₀ : BridgelandStabilitySpace D cl`. -/
@[nolint unusedArguments]
noncomputable def thinSupportConst [IsTriangulated D]
    {V : Type uV} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {cl : TauCeti.TriangulatedK0 D →+ V} (σ₀ : BridgelandStabilitySpace D cl) : ℝ :=
  (BridgelandPreStability.hasSupportProperty_iff.mp σ₀.hasSupportProperty).choose

/-- Admissible operator-norm deformation radius around `σ₀` at phase tolerance `ε`. -/
noncomputable def thinDeformRadius [IsTriangulated D]
    {V : Type uV} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {cl : TauCeti.TriangulatedK0 D →+ V} (σ₀ : BridgelandStabilitySpace D cl) (ε : ℝ) : ℝ :=
  Real.cos (7 * Real.pi / 16) * Real.sin (Real.pi * ε / 2) / (2 * thinSupportConst σ₀)

/-- Definitional unfolding of `thinCenterRot`. -/
theorem thinCenterRot_def (a b : ℝ) :
    thinCenterRot a b =
      Complex.exp (-((((a + b) / 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) :=
  rfl

/-- At `a = 0` and `b = 0`, `thinCenterRot 0 0 = 1`. -/
@[simp]
theorem thinCenterRot_zero : thinCenterRot 0 0 = 1 := by
  simp [thinCenterRot]

/-- Definitional unfolding of `thinLiftedPhase`. -/
theorem thinLiftedPhase_def {V : Type uV} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (W : V →L[ℝ] ℂ) (cl : TauCeti.TriangulatedK0 D →+ V) (a b : ℝ) (X : D) :
    thinLiftedPhase W cl a b X =
      (a + b) / 2 + (thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of X))).arg / Real.pi :=
  rfl

/-- Definitional unfolding of `thinSupportConst`. -/
@[nolint unusedArguments]
theorem thinSupportConst_def [IsTriangulated D]
    {V : Type uV} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {cl : TauCeti.TriangulatedK0 D →+ V} (σ₀ : BridgelandStabilitySpace D cl) :
    thinSupportConst σ₀ =
      (BridgelandPreStability.hasSupportProperty_iff.mp σ₀.hasSupportProperty).choose :=
  rfl

/-- Definitional unfolding of `thinDeformRadius`. -/
theorem thinDeformRadius_def [IsTriangulated D]
    {V : Type uV} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {cl : TauCeti.TriangulatedK0 D →+ V} (σ₀ : BridgelandStabilitySpace D cl) (ε : ℝ) :
    thinDeformRadius σ₀ ε =
      Real.cos (7 * Real.pi / 16) * Real.sin (Real.pi * ε / 2) / (2 * thinSupportConst σ₀) :=
  rfl

/-- At zero phase tolerance `ε = 0`, `thinDeformRadius σ₀ 0 = 0`. -/
@[simp]
theorem thinDeformRadius_zero [IsTriangulated D]
    {V : Type uV} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {cl : TauCeti.TriangulatedK0 D →+ V} (σ₀ : BridgelandStabilitySpace D cl) :
    thinDeformRadius σ₀ 0 = 0 := by
  simp [thinDeformRadius]

section PrivateAnalyticHelpers

private lemma cos_seven_pi_div_sixteen_pos : 0 < Real.cos (7 * Real.pi / 16) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma sin_pi_mul_div_two_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) :
    0 < Real.sin (Real.pi * ε / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

private lemma norm_thinCenterRot (a b : ℝ) : ‖thinCenterRot a b‖ = 1 := by
  rw [thinCenterRot]
  have heq : (-((((a + b) / 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) =
      ((-(((a + b) / 2 : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma cos_centered_ge {a b φ : ℝ} (hab : b - a ≤ 7 / 8) (ha : a ≤ φ) (hb : φ ≤ b) :
    Real.cos (7 * Real.pi / 16) ≤ Real.cos ((φ - (a + b) / 2) * Real.pi) := by
  let θ : ℝ := (φ - (a + b) / 2) * Real.pi
  have habs : |φ - (a + b) / 2| ≤ 7 / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hθ_abs : |θ| ≤ 7 * Real.pi / 16 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hcos_abs : Real.cos |θ| = Real.cos θ := by
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, Real.cos_neg]
  rw [← hcos_abs]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) hθ_abs

private lemma cross_im_re_eq_sin {z w : ℂ} :
    w.im * z.re - z.im * w.re = (‖z‖ * ‖w‖) * Real.sin (w.arg - z.arg) := by
  rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z,
    ← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w, Real.sin_sub]
  ring

private lemma arg_mem_Ioo_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    -(Real.pi / 2) < z.arg ∧ z.arg < Real.pi / 2 :=
  abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))

private lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro h0
  rw [h0, Complex.zero_re] at hz
  exact lt_irrefl 0 hz

private lemma arg_le_iff_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    z.arg ≤ w.arg ↔ z.im * w.re ≤ w.im * z.re := by
  have hza := arg_mem_Ioo_of_re_pos hz
  have hwa := arg_mem_Ioo_of_re_pos hw
  have hnorm : 0 < ‖z‖ * ‖w‖ :=
    mul_pos (norm_pos_iff.mpr (ne_zero_of_re_pos hz)) (norm_pos_iff.mpr (ne_zero_of_re_pos hw))
  rw [← sub_nonneg (a := w.im * z.re), cross_im_re_eq_sin, mul_nonneg_iff_of_pos_left hnorm]
  refine ⟨fun hle ↦ Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle) ?_, fun hsin ↦ ?_⟩
  · linarith [hza.1, hwa.2]
  · by_contra hlt
    push Not at hlt
    have hneg := Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hlt) (by linarith [hwa.1, hza.2])
    linarith

private lemma arg_lt_iff_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    z.arg < w.arg ↔ z.im * w.re < w.im * z.re := by
  rw [← not_le, arg_le_iff_of_re_pos hw hz, not_le]

private lemma exp_ofReal_mul_I_re_pos_and_arg {θ : ℝ}
    (h1 : -(Real.pi / 2) < θ) (h2 : θ < Real.pi / 2) :
    0 < (Complex.exp ((θ : ℂ) * Complex.I)).re ∧
      (Complex.exp ((θ : ℂ) * Complex.I)).arg = θ := by
  refine ⟨?_, ?_⟩
  · rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  · rw [Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma abs_arg_div_lt_of_norm_sub_lt {z₀ w : ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hz₀ : 0 < z₀.re)
    (h_arg_z₀ : |z₀.arg| ≤ 7 * Real.pi / 16)
    (hdiff : ‖w - z₀‖ < (1 / 2) * Real.sin (Real.pi * ε / 2) * z₀.re) :
    |w.arg - z₀.arg| < Real.pi * ε := by
  let s : ℝ := Real.sin (Real.pi * ε / 2)
  have hs_pos : 0 < s := sin_pi_mul_div_two_pos hε0 hε1
  have hs_le : s ≤ 1 := Real.sin_le_one _
  have hz₀_ne : z₀ ≠ 0 := ne_zero_of_re_pos hz₀
  have hz₀_norm : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
  have hdiff_norm : ‖w - z₀‖ < (1 / 2) * s * ‖z₀‖ :=
    hdiff.trans_le (mul_le_mul_of_nonneg_left (Complex.re_le_norm z₀) (by positivity))
  let q : ℂ := w / z₀
  have hq_sub : q - 1 = (w - z₀) / z₀ := div_sub_one hz₀_ne
  have hq_norm_sub : ‖q - 1‖ < (1 / 2) * s := by
    rw [hq_sub, norm_div, div_lt_iff₀ hz₀_norm]
    exact hdiff_norm
  have hq_re_half : 1 / 2 < q.re := by
    have habs_re : |q.re - 1| ≤ ‖q - 1‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (q - 1)
    have hle := (neg_le_abs _).trans habs_re
    nlinarith
  have hq_re : 0 < q.re := by linarith
  have hq_ne : q ≠ 0 := ne_zero_of_re_pos hq_re
  have hq_norm_half : 1 / 2 < ‖q‖ := hq_re_half.trans_le (Complex.re_le_norm q)
  have hq_norm_pos : 0 < ‖q‖ := by linarith
  have hq_im : |q.im| < s * ‖q‖ := by
    have him_le : |q.im| ≤ ‖q - 1‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (q - 1)
    have hlt1 : |q.im| < (1 / 2) * s := him_le.trans_lt hq_norm_sub
    have hlt2 : (1 / 2) * s < s * ‖q‖ := by nlinarith
    exact hlt1.trans hlt2
  have hsin_lt : Real.sin |q.arg| < s := by
    have hqa := arg_mem_Ioo_of_re_pos hq_re
    have habs_pi : |q.arg| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi habs_pi, Complex.sin_arg, abs_div, abs_norm,
      div_lt_iff₀ hq_norm_pos]
    exact hq_im
  have hq_arg_abs : |q.arg| < Real.pi * ε / 2 := by
    have hqa := arg_mem_Ioo_of_re_pos hq_re
    have hqa_le : |q.arg| ≤ Real.pi / 2 := abs_le.mpr ⟨hqa.1.le, hqa.2.le⟩
    by_contra hge
    push Not at hge
    have hle_sin := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith [Real.pi_pos]) hqa_le hge
    exact hsin_lt.not_ge hle_sin
  have hsum_Ioc : z₀.arg + q.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hz_bounds := abs_le.mp h_arg_z₀
    have hq_bounds := abs_lt.mp hq_arg_abs
    refine ⟨?_, ?_⟩
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have hw_eq : z₀ * q = w := mul_div_cancel₀ w hz₀_ne
  have harg_w : w.arg = z₀.arg + q.arg := by
    rw [← hw_eq]
    exact Complex.arg_mul hz₀_ne hq_ne hsum_Ioc
  rw [harg_w, add_sub_cancel_left]
  have hhalf_lt : Real.pi * ε / 2 < Real.pi * ε := by nlinarith [Real.pi_pos]
  exact hq_arg_abs.trans hhalf_lt

end PrivateAnalyticHelpers

section PrivateTowerHelpers

omit [EssentiallySmall.{w} D] in
private lemma sliceIoc_botPhase_topPhase_bounds (P : Slicing D) {a b : ℝ} {X : D}
    (hX_mem : P.sliceIoc a b X) (hX : ¬ IsZero X) :
    a < P.botPhase X hX ∧ P.topPhase X hX ≤ b := by
  rw [Slicing.mem_sliceIoc_iff, Slicing.mem_sliceIoi_iff, Slicing.mem_sliceIic_iff] at hX_mem
  rcases hX_mem with ⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩
  have hm₁ : 0 < T₁.length := (P.tower_length_pos_iff T₁).mpr hX
  have hm₂ : 0 < T₂.length := (P.tower_length_pos_iff T₂).mpr hX
  refine ⟨?_, ?_⟩
  · rw [P.botPhase_eq_tower_phase hX T₁]
    exact hT₁ ⟨T₁.length - 1, Nat.sub_lt hm₁ zero_lt_one⟩
  · rw [P.topPhase_eq_tower_phase hX T₂]
    exact hT₂ ⟨0, hm₂⟩

omit [EssentiallySmall.{w} D] in
private lemma tower_phase_mem_Icc_botPhase_topPhase (P : Slicing D) {X : D} (hX : ¬ IsZero X)
    (T : HarderNarasimhanTower P.slice X) (i : Fin T.length) :
    P.botPhase X hX ≤ T.phase i ∧ T.phase i ≤ P.topPhase X hX := by
  have hm : 0 < T.length := (P.tower_length_pos_iff T).mpr hX
  refine ⟨?_, ?_⟩
  · rw [P.botPhase_eq_tower_phase hX T]
    exact T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2))
  · rw [P.topPhase_eq_tower_phase hX T]
    exact T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))

end PrivateTowerHelpers

section SupportLemmas

variable [IsTriangulated D] {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {cl : TauCeti.TriangulatedK0 D →+ V}

/-- The chosen norm-support constant `thinSupportConst σ₀` is strictly positive. -/
theorem thinSupportConst_pos (σ₀ : BridgelandStabilitySpace D cl) :
    0 < thinSupportConst σ₀ :=
  (BridgelandPreStability.hasSupportProperty_iff.mp σ₀.hasSupportProperty).choose_spec.1

/-- For `0 < ε ≤ 1 / 64`, the admissible deformation radius `thinDeformRadius σ₀ ε` is strictly
positive. -/
theorem thinDeformRadius_pos (σ₀ : BridgelandStabilitySpace D cl) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) :
    0 < thinDeformRadius σ₀ ε :=
  div_pos (mul_pos cos_seven_pi_div_sixteen_pos (sin_pi_mul_div_two_pos hε0 hε1))
    (mul_pos zero_lt_two (thinSupportConst_pos σ₀))

omit [IsTriangulated D] in
/-- Isomorphic objects have equal `thinLiftedPhase`. -/
theorem thinLiftedPhase_congr_iso (W : V →L[ℝ] ℂ) (cl : TauCeti.TriangulatedK0 D →+ V)
    (a b : ℝ) {X Y : D} (e : X ≅ Y) :
    thinLiftedPhase W cl a b X = thinLiftedPhase W cl a b Y := by
  rw [thinLiftedPhase, thinLiftedPhase, TauCeti.TriangulatedK0.of_congr e]

omit [IsTriangulated D] in
/-- Shifting an object and its thin-slice endpoints by `n : ℤ` translates `thinLiftedPhase` by
`n`. -/
theorem thinLiftedPhase_shift (W : V →L[ℝ] ℂ) (cl : TauCeti.TriangulatedK0 D →+ V)
    (a b : ℝ) (n : ℤ) (X : D) :
    thinLiftedPhase W cl (a + n) (b + n) (X⟦n⟧) = thinLiftedPhase W cl a b X + n := by
  have hrot : thinCenterRot (a + n) (b + n) * (-1 : ℂ) ^ n = thinCenterRot a b := by
    rw [thinCenterRot, thinCenterRot]
    have hexp_sub : (-((((a + n + (b + n)) / 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) =
        (-((((a + b) / 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) -
          (n : ℂ) * (Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hexp_sub, Complex.exp_sub, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    exact div_mul_cancel₀ _ (zpow_ne_zero n (by norm_num))
  have hvec : thinCenterRot (a + n) (b + n) * W (cl (TauCeti.TriangulatedK0.of (X⟦n⟧))) =
      thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of X)) := by
    rw [TauCeti.TriangulatedK0.of_shift, map_zsmul, map_zsmul, zsmul_eq_mul, Int.cast_negOnePow,
      ← mul_assoc, hrot]
  rw [thinLiftedPhase, thinLiftedPhase, hvec]
  ring

private lemma norm_cl_le_thinSupportConst (σ₀ : BridgelandStabilitySpace D cl)
    {φ : ℝ} {E : D} (hslice : σ₀.slicing.slice φ E) (hE : ¬ IsZero E) :
    ‖cl (TauCeti.TriangulatedK0.of E)‖ ≤
      thinSupportConst σ₀ * ‖σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of E))‖ :=
  (BridgelandPreStability.hasSupportProperty_iff.mp σ₀.hasSupportProperty).choose_spec.2
    φ hslice hE

omit [IsTriangulated D] in
private lemma rotated_grade_polar (σ₀ : BridgelandStabilitySpace D cl) (a b : ℝ)
    {φ : ℝ} {E : D} (hslice : σ₀.slicing.slice φ E) (hE : ¬ IsZero E) :
    let m := ‖σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of E))‖
    0 < m ∧
      thinCenterRot a b * σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of E)) =
        (m : ℂ) * Complex.exp ((((φ - (a + b) / 2) * Real.pi : ℝ) : ℂ) * Complex.I) := by
  intro m
  obtain ⟨m₀, hm₀, hZ⟩ := σ₀.exists_pos_charge_eq φ hslice hE
  have hm_eq : m = m₀ := by
    dsimp [m]
    have hexp : (Real.pi * (φ : ℂ) * Complex.I) = ((Real.pi * φ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hZ, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hm₀]
  refine ⟨hm_eq.symm ▸ hm₀, ?_⟩
  rw [hm_eq, hZ, thinCenterRot]
  calc
    Complex.exp (-((((a + b) / 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) *
        ((m₀ : ℂ) * Complex.exp (Real.pi * (φ : ℂ) * Complex.I)) =
      (m₀ : ℂ) * (Complex.exp (-((((a + b) / 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Real.pi * (φ : ℂ) * Complex.I)) := by ring
    _ = (m₀ : ℂ) * Complex.exp ((((φ - (a + b) / 2) * Real.pi : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring

/-- Every nonzero `X ∈ σ₀.slicing.sliceIoc a b` on a slice of width `0 < b - a ≤ 7 / 8` has
strictly positive rotated central charge real part, bounding `‖cl [X]‖` up to
`thinSupportConst σ₀ / cos(7π / 16)`. -/
theorem re_thinCenterRot_centralCharge_pos_and_norm_le
    (σ₀ : BridgelandStabilitySpace D cl) {a b : ℝ} (_hab0 : 0 < b - a) (hab : b - a ≤ 7 / 8)
    {X : D} (hX_mem : σ₀.slicing.sliceIoc a b X) (hX : ¬ IsZero X) :
    0 < (thinCenterRot a b * σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of X))).re ∧
      ‖cl (TauCeti.TriangulatedK0.of X)‖ ≤
        (thinSupportConst σ₀ / Real.cos (7 * Real.pi / 16)) *
          (thinCenterRot a b * σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of X))).re := by
  obtain ⟨ha_bot, htop_b⟩ := sliceIoc_botPhase_topPhase_bounds σ₀.slicing hX_mem hX
  let T := (σ₀.slicing.exists_harderNarasimhan X).some
  have hm_len : 0 < T.length := (σ₀.slicing.tower_length_pos_iff T).mpr hX
  let m : Fin T.length → ℝ := fun i ↦ ‖σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of (T.grade i)))‖
  let z : Fin T.length → ℂ := fun i ↦
    thinCenterRot a b * σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of (T.grade i)))
  have hm_pos : ∀ i, 0 < m i := fun i ↦
    (rotated_grade_polar σ₀ a b (T.grade_mem i) (T.not_isZero_grade i)).1
  have hz_re_ge : ∀ i, m i * Real.cos (7 * Real.pi / 16) ≤ (z i).re := fun i ↦ by
    have hpol := (rotated_grade_polar σ₀ a b (T.grade_mem i) (T.not_isZero_grade i)).2
    have hph := tower_phase_mem_Icc_botPhase_topPhase σ₀.slicing hX T i
    have hcos := cos_centered_ge hab (ha_bot.le.trans hph.1) (hph.2.trans htop_b)
    have hre : (z i).re = m i * Real.cos ((T.phase i - (a + b) / 2) * Real.pi) := by
      dsimp [z]
      rw [hpol, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [hre]
    exact mul_le_mul_of_nonneg_left hcos (hm_pos i).le
  have hK0 := BridgelandPreStability.triangulatedK0_of_tower T
  have hz_sum : thinCenterRot a b * σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of X)) =
      ∑ i, z i := by
    rw [hK0, map_sum, map_sum, Finset.mul_sum]
  have hre_sum : (thinCenterRot a b * σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of X))).re =
      ∑ i, (z i).re := by
    rw [hz_sum]
    exact map_sum Complex.reLm z Finset.univ
  have hsum_m_pos : 0 < ∑ i, m i :=
    Finset.sum_pos (fun i _ ↦ hm_pos i) ⟨⟨0, hm_len⟩, Finset.mem_univ _⟩
  have hcos_pos : 0 < Real.cos (7 * Real.pi / 16) := cos_seven_pi_div_sixteen_pos
  have hre_lower : Real.cos (7 * Real.pi / 16) * (∑ i, m i) ≤
      (thinCenterRot a b * σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of X))).re := by
    rw [hre_sum, mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hz_re_ge i
  refine ⟨lt_of_lt_of_le (mul_pos hcos_pos hsum_m_pos) hre_lower, ?_⟩
  have hcl_norm : ‖cl (TauCeti.TriangulatedK0.of X)‖ ≤ thinSupportConst σ₀ * (∑ i, m i) := by
    rw [hK0, map_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact norm_cl_le_thinSupportConst σ₀ (T.grade_mem i) (T.not_isZero_grade i)
  have hC_pos : 0 < thinSupportConst σ₀ := thinSupportConst_pos σ₀
  have hsum_le : ∑ i, m i ≤
      (thinCenterRot a b * σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of X))).re /
        Real.cos (7 * Real.pi / 16) :=
    (le_div_iff₀ hcos_pos).mpr (by linarith)
  calc
    ‖cl (TauCeti.TriangulatedK0.of X)‖ ≤ thinSupportConst σ₀ * (∑ i, m i) := hcl_norm
    _ ≤ thinSupportConst σ₀ *
          ((thinCenterRot a b * σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of X))).re /
            Real.cos (7 * Real.pi / 16)) :=
        mul_le_mul_of_nonneg_left hsum_le hC_pos.le
    _ = (thinSupportConst σ₀ / Real.cos (7 * Real.pi / 16)) *
          (thinCenterRot a b * σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of X))).re := by ring

private lemma norm_rotated_deformed_sub_lt
    (σ₀ : BridgelandStabilitySpace D cl) {W : V →L[ℝ] ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε)
    {a b : ℝ} (hab0 : 0 < b - a) (hab : b - a ≤ 7 / 8)
    {X : D} (hX_mem : σ₀.slicing.sliceIoc a b X) (hX : ¬ IsZero X) :
    ‖thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of X)) -
        thinCenterRot a b * σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of X))‖ <
      (1 / 2) * Real.sin (Real.pi * ε / 2) *
        (thinCenterRot a b * σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of X))).re := by
  obtain ⟨hz₀_re, hcl_le⟩ :=
    re_thinCenterRot_centralCharge_pos_and_norm_le σ₀ hab0 hab hX_mem hX
  let vX : V := cl (TauCeti.TriangulatedK0.of X)
  have hvX_ne : vX ≠ 0 := by
    intro hv0
    have hzero : (thinCenterRot a b * σ₀.linearCharge vX).re = 0 := by simp [hv0]
    exact hz₀_re.ne' hzero
  have hvX_pos : 0 < ‖vX‖ := norm_pos_iff.mpr hvX_ne
  have hrad_pos : 0 < thinDeformRadius σ₀ ε := thinDeformRadius_pos σ₀ hε0 hε1
  have hC_ne : thinSupportConst σ₀ ≠ 0 := (thinSupportConst_pos σ₀).ne'
  have hcos_ne : Real.cos (7 * Real.pi / 16) ≠ 0 := cos_seven_pi_div_sixteen_pos.ne'
  calc
    ‖thinCenterRot a b * W vX - thinCenterRot a b * σ₀.linearCharge vX‖ =
        ‖thinCenterRot a b * ((W - σ₀.linearCharge) vX)‖ := by
          rw [← mul_sub, sub_apply]
    _ = ‖(W - σ₀.linearCharge) vX‖ := by rw [norm_mul, norm_thinCenterRot, one_mul]
    _ ≤ ‖W - σ₀.linearCharge‖ * ‖vX‖ := (W - σ₀.linearCharge).le_opNorm vX
    _ < thinDeformRadius σ₀ ε * ‖vX‖ := mul_lt_mul_of_pos_right hW hvX_pos
    _ ≤ thinDeformRadius σ₀ ε *
          ((thinSupportConst σ₀ / Real.cos (7 * Real.pi / 16)) *
            (thinCenterRot a b * σ₀.linearCharge vX).re) :=
        mul_le_mul_of_nonneg_left hcl_le hrad_pos.le
    _ = (1 / 2) * Real.sin (Real.pi * ε / 2) * (thinCenterRot a b * σ₀.linearCharge vX).re := by
        rw [thinDeformRadius]
        field_simp

/-- Under a central charge perturbation `‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε` with
`0 < ε ≤ 1 / 64`, every nonzero `X ∈ σ₀.slicing.sliceIoc a b` (`0 < b - a ≤ 7 / 8`) retains
strictly positive rotated real part and satisfies the deformed norm-support bound. -/
theorem re_thinCenterRot_deformed_pos_and_norm_le
    (σ₀ : BridgelandStabilitySpace D cl) {W : V →L[ℝ] ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε)
    {a b : ℝ} (hab0 : 0 < b - a) (hab : b - a ≤ 7 / 8)
    {X : D} (hX_mem : σ₀.slicing.sliceIoc a b X) (hX : ¬ IsZero X) :
    0 < (thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of X))).re ∧
      ‖cl (TauCeti.TriangulatedK0.of X)‖ ≤
        (2 * thinSupportConst σ₀ / Real.cos (7 * Real.pi / 16)) *
          ‖W (cl (TauCeti.TriangulatedK0.of X))‖ := by
  obtain ⟨hz₀_re, hcl_le⟩ :=
    re_thinCenterRot_centralCharge_pos_and_norm_le σ₀ hab0 hab hX_mem hX
  have hdiff := norm_rotated_deformed_sub_lt σ₀ hε0 hε1 hW hab0 hab hX_mem hX
  let z₀ : ℂ := thinCenterRot a b * σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of X))
  let w : ℂ := thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of X))
  have hsin_le : Real.sin (Real.pi * ε / 2) ≤ 1 := Real.sin_le_one _
  have habs_re : |w.re - z₀.re| ≤ ‖w - z₀‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)
  have hre_diff := (neg_le_abs _).trans habs_re
  have hw_gt_half : (1 / 2) * z₀.re < w.re := by nlinarith
  have hw_pos : 0 < w.re := by linarith
  have hw_le_norm : w.re ≤ ‖W (cl (TauCeti.TriangulatedK0.of X))‖ := by
    have h1 : w.re ≤ ‖w‖ := Complex.re_le_norm w
    have h2 : ‖w‖ = ‖W (cl (TauCeti.TriangulatedK0.of X))‖ := by
      dsimp [w]
      rw [norm_mul, norm_thinCenterRot, one_mul]
    exact h2 ▸ h1
  have hz₀_le_two_norm : z₀.re ≤ 2 * ‖W (cl (TauCeti.TriangulatedK0.of X))‖ := by linarith
  have hcoeff_nonneg : 0 ≤ thinSupportConst σ₀ / Real.cos (7 * Real.pi / 16) :=
    div_nonneg (thinSupportConst_pos σ₀).le cos_seven_pi_div_sixteen_pos.le
  refine ⟨hw_pos, ?_⟩
  calc
    ‖cl (TauCeti.TriangulatedK0.of X)‖ ≤
        (thinSupportConst σ₀ / Real.cos (7 * Real.pi / 16)) * z₀.re := hcl_le
    _ ≤ (thinSupportConst σ₀ / Real.cos (7 * Real.pi / 16)) *
          (2 * ‖W (cl (TauCeti.TriangulatedK0.of X))‖) :=
        mul_le_mul_of_nonneg_left hz₀_le_two_norm hcoeff_nonneg
    _ = (2 * thinSupportConst σ₀ / Real.cos (7 * Real.pi / 16)) *
          ‖W (cl (TauCeti.TriangulatedK0.of X))‖ := by ring

/-- Polar decomposition of `W (cl [X])` with positive modulus and phase `thinLiftedPhase W cl a b X`
for any nonzero `X ∈ σ₀.slicing.sliceIoc a b` under admissible central charge deformation. -/
theorem exists_pos_deformed_charge_eq
    (σ₀ : BridgelandStabilitySpace D cl) {W : V →L[ℝ] ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε)
    {a b : ℝ} (hab0 : 0 < b - a) (hab : b - a ≤ 7 / 8)
    {X : D} (hX_mem : σ₀.slicing.sliceIoc a b X) (hX : ¬ IsZero X) :
    ∃ m : ℝ, 0 < m ∧ W (cl (TauCeti.TriangulatedK0.of X)) =
      m * Complex.exp (Real.pi * (thinLiftedPhase W cl a b X : ℂ) * Complex.I) := by
  have hw_re := (re_thinCenterRot_deformed_pos_and_norm_le σ₀ hε0 hε1 hW hab0 hab hX_mem hX).1
  let w : ℂ := thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of X))
  have hw_norm_eq : ‖w‖ = ‖W (cl (TauCeti.TriangulatedK0.of X))‖ := by
    dsimp [w]
    rw [norm_mul, norm_thinCenterRot, one_mul]
  have hm_pos : 0 < ‖W (cl (TauCeti.TriangulatedK0.of X))‖ := by
    rw [← hw_norm_eq]
    exact lt_of_lt_of_le hw_re (Complex.re_le_norm w)
  refine ⟨‖W (cl (TauCeti.TriangulatedK0.of X))‖, hm_pos, ?_⟩
  have hpolar : (‖W (cl (TauCeti.TriangulatedK0.of X))‖ : ℂ) *
      Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
    rw [← hw_norm_eq]
    exact Complex.norm_mul_exp_arg_mul_I w
  have hexp_split : Real.pi * (thinLiftedPhase W cl a b X : ℂ) * Complex.I =
      ((((a + b) / 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I + (w.arg : ℂ) * Complex.I := by
    rw [thinLiftedPhase]
    dsimp [w]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  have hrot_cancel : Complex.exp (((((a + b) / 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) *
      thinCenterRot a b = 1 := by
    rw [thinCenterRot, ← Complex.exp_add]
    have h0 : ((((a + b) / 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I +
        (-((((a + b) / 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) = 0 := by ring
    rw [h0, Complex.exp_zero]
  symm
  calc
    (‖W (cl (TauCeti.TriangulatedK0.of X))‖ : ℂ) *
        Complex.exp (Real.pi * (thinLiftedPhase W cl a b X : ℂ) * Complex.I) =
      Complex.exp (((((a + b) / 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) *
        ((‖W (cl (TauCeti.TriangulatedK0.of X))‖ : ℂ) *
          Complex.exp ((w.arg : ℂ) * Complex.I)) := by
        rw [hexp_split, Complex.exp_add]
        ring
    _ = Complex.exp (((((a + b) / 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) * w := by rw [hpolar]
    _ = (Complex.exp (((((a + b) / 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) * thinCenterRot a b) *
          W (cl (TauCeti.TriangulatedK0.of X)) := by
        dsimp [w]
        ring
    _ = W (cl (TauCeti.TriangulatedK0.of X)) := by rw [hrot_cancel, one_mul]

/-- For nonzero `X ∈ σ₀.slicing.sliceIoc a b` (`0 < b - a ≤ 7 / 8`) and
`‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε` (`0 < ε ≤ 1 / 64`), `thinLiftedPhase W cl a b X`
lies strictly within `ε` of `[botPhase X, topPhase X]`. -/
theorem thinLiftedPhase_mem_Ioo_botPhase_topPhase
    (σ₀ : BridgelandStabilitySpace D cl) {W : V →L[ℝ] ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε)
    {a b : ℝ} (hab0 : 0 < b - a) (hab : b - a ≤ 7 / 8)
    {X : D} (hX_mem : σ₀.slicing.sliceIoc a b X) (hX : ¬ IsZero X) :
    σ₀.slicing.botPhase X hX - ε < thinLiftedPhase W cl a b X ∧
      thinLiftedPhase W cl a b X < σ₀.slicing.topPhase X hX + ε := by
  obtain ⟨ha_bot, htop_b⟩ := sliceIoc_botPhase_topPhase_bounds σ₀.slicing hX_mem hX
  have hbot_le_top : σ₀.slicing.botPhase X hX ≤ σ₀.slicing.topPhase X hX :=
    σ₀.slicing.botPhase_le_topPhase X hX
  obtain ⟨hz₀_re, _⟩ := re_thinCenterRot_centralCharge_pos_and_norm_le σ₀ hab0 hab hX_mem hX
  have hdiff := norm_rotated_deformed_sub_lt σ₀ hε0 hε1 hW hab0 hab hX_mem hX
  let z₀ : ℂ := thinCenterRot a b * σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of X))
  let w : ℂ := thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of X))
  let θ_bot : ℝ := (σ₀.slicing.botPhase X hX - (a + b) / 2) * Real.pi
  let θ_top : ℝ := (σ₀.slicing.topPhase X hX - (a + b) / 2) * Real.pi
  have hθ_bot_ge : -(7 * Real.pi / 16) ≤ θ_bot := by
    dsimp [θ_bot]
    nlinarith [Real.pi_pos]
  have hθ_top_le : θ_top ≤ 7 * Real.pi / 16 := by
    dsimp [θ_top]
    nlinarith [Real.pi_pos]
  have hθ_bot_le_top : θ_bot ≤ θ_top := by
    dsimp [θ_bot, θ_top]
    nlinarith [Real.pi_pos]
  obtain ⟨hu_bot_re, hu_bot_arg⟩ := exp_ofReal_mul_I_re_pos_and_arg (θ := θ_bot)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  obtain ⟨hu_top_re, hu_top_arg⟩ := exp_ofReal_mul_I_re_pos_and_arg (θ := θ_top)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  let u_bot : ℂ := Complex.exp ((θ_bot : ℂ) * Complex.I)
  let u_top : ℂ := Complex.exp ((θ_top : ℂ) * Complex.I)
  let T := (σ₀.slicing.exists_harderNarasimhan X).some
  let z : Fin T.length → ℂ := fun i ↦
    thinCenterRot a b * σ₀.linearCharge (cl (TauCeti.TriangulatedK0.of (T.grade i)))
  have hz_sum : z₀ = ∑ i, z i := by
    dsimp [z₀, z]
    rw [BridgelandPreStability.triangulatedK0_of_tower T, map_sum, map_sum, Finset.mul_sum]
  have hz_re_sum : z₀.re = ∑ i, (z i).re := by
    rw [hz_sum]
    exact map_sum Complex.reLm z Finset.univ
  have hz_im_sum : z₀.im = ∑ i, (z i).im := by
    rw [hz_sum]
    exact map_sum Complex.imLm z Finset.univ
  have hz_grade : ∀ i : Fin T.length, 0 < (z i).re ∧
      θ_bot ≤ (z i).arg ∧ (z i).arg ≤ θ_top := fun i ↦ by
    obtain ⟨hm_i, hpol_i⟩ := rotated_grade_polar σ₀ a b (T.grade_mem i) (T.not_isZero_grade i)
    have hph_i := tower_phase_mem_Icc_botPhase_topPhase σ₀.slicing hX T i
    let θ_i : ℝ := (T.phase i - (a + b) / 2) * Real.pi
    have hθ_i_bot : θ_bot ≤ θ_i := by
      dsimp [θ_bot, θ_i]
      nlinarith [Real.pi_pos, hph_i.1]
    have hθ_i_top : θ_i ≤ θ_top := by
      dsimp [θ_i, θ_top]
      nlinarith [Real.pi_pos, hph_i.2]
    obtain ⟨hue_re, hue_arg⟩ := exp_ofReal_mul_I_re_pos_and_arg (θ := θ_i)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hzi_re : 0 < (z i).re := by
      dsimp [z]
      rw [hpol_i, Complex.re_ofReal_mul]
      exact mul_pos hm_i hue_re
    have hzi_arg : (z i).arg = θ_i := by
      dsimp [z]
      rw [hpol_i, Complex.arg_real_mul _ hm_i]
      exact hue_arg
    exact ⟨hzi_re, hzi_arg ▸ hθ_i_bot, hzi_arg ▸ hθ_i_top⟩
  have harg_bot : θ_bot ≤ z₀.arg := by
    rw [← hu_bot_arg, arg_le_iff_of_re_pos hu_bot_re hz₀_re, hz_re_sum, hz_im_sum,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← arg_le_iff_of_re_pos hu_bot_re (hz_grade i).1, hu_bot_arg]
    exact (hz_grade i).2.1
  have harg_top : z₀.arg ≤ θ_top := by
    rw [← hu_top_arg, arg_le_iff_of_re_pos hz₀_re hu_top_re, hz_re_sum, hz_im_sum,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← arg_le_iff_of_re_pos (hz_grade i).1 hu_top_re, hu_top_arg]
    exact (hz_grade i).2.2
  have hz₀_arg_abs : |z₀.arg| ≤ 7 * Real.pi / 16 :=
    abs_le.mpr ⟨hθ_bot_ge.trans harg_bot, harg_top.trans hθ_top_le⟩
  have hw_sub_z₀ : |w.arg - z₀.arg| < Real.pi * ε :=
    abs_arg_div_lt_of_norm_sub_lt hε0 hε1 hz₀_re hz₀_arg_abs hdiff
  have hw_bounds := abs_lt.mp hw_sub_z₀
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hbot_id : σ₀.slicing.botPhase X hX - ε =
      (a + b) / 2 + (θ_bot - Real.pi * ε) / Real.pi := by
    dsimp [θ_bot]
    field_simp
    ring
  have htop_id : σ₀.slicing.topPhase X hX + ε =
      (a + b) / 2 + (θ_top + Real.pi * ε) / Real.pi := by
    dsimp [θ_top]
    field_simp
    ring
  rw [thinLiftedPhase, hbot_id, htop_id]
  refine ⟨?_, ?_⟩
  · have hlt : (θ_bot - Real.pi * ε) / Real.pi < w.arg / Real.pi :=
      (div_lt_div_iff_of_pos_right hpi_pos).mpr (by linarith)
    linarith
  · have hlt : w.arg / Real.pi < (θ_top + Real.pi * ε) / Real.pi :=
      (div_lt_div_iff_of_pos_right hpi_pos).mpr (by linarith)
    linarith

/-- Overlap independence of `thinLiftedPhase`: whenever a nonzero `X` lies in two thin slices
`σ₀.slicing.sliceIoc a₁ b₁` and `σ₀.slicing.sliceIoc a₂ b₂` of width `≤ 7 / 8`, the lifted deformed
phases agree identically. -/
theorem thinLiftedPhase_eq_of_overlap
    (σ₀ : BridgelandStabilitySpace D cl) {W : V →L[ℝ] ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε)
    {a₁ b₁ a₂ b₂ : ℝ} (h₁0 : 0 < b₁ - a₁) (h₁ : b₁ - a₁ ≤ 7 / 8)
    (h₂0 : 0 < b₂ - a₂) (h₂ : b₂ - a₂ ≤ 7 / 8)
    {X : D} (hX₁ : σ₀.slicing.sliceIoc a₁ b₁ X) (hX₂ : σ₀.slicing.sliceIoc a₂ b₂ X)
    (hX : ¬ IsZero X) :
    thinLiftedPhase W cl a₁ b₁ X = thinLiftedPhase W cl a₂ b₂ X := by
  let φ₁ : ℝ := thinLiftedPhase W cl a₁ b₁ X
  let φ₂ : ℝ := thinLiftedPhase W cl a₂ b₂ X
  obtain ⟨m₁, hm₁, hpol₁⟩ := exists_pos_deformed_charge_eq σ₀ hε0 hε1 hW h₁0 h₁ hX₁ hX
  obtain ⟨m₂, hm₂, hpol₂⟩ := exists_pos_deformed_charge_eq σ₀ hε0 hε1 hW h₂0 h₂ hX₂ hX
  have hm₁_norm : ‖W (cl (TauCeti.TriangulatedK0.of X))‖ = m₁ := by
    have hexp₁ : (Real.pi * (φ₁ : ℂ) * Complex.I) = ((Real.pi * φ₁ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hpol₁, norm_mul, hexp₁, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hm₁]
  have hm₂_norm : ‖W (cl (TauCeti.TriangulatedK0.of X))‖ = m₂ := by
    have hexp₂ : (Real.pi * (φ₂ : ℂ) * Complex.I) = ((Real.pi * φ₂ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hpol₂, norm_mul, hexp₂, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hm₂]
  have hm_eq : m₁ = m₂ := hm₁_norm.symm.trans hm₂_norm
  have hexp_eq : Complex.exp (Real.pi * (φ₁ : ℂ) * Complex.I) =
      Complex.exp (Real.pi * (φ₂ : ℂ) * Complex.I) := by
    have hm_ne : (m₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm₁.ne'
    apply mul_left_cancel₀ hm_ne
    rw [← hpol₁, hpol₂, hm_eq]
  have hexp_one : Complex.exp ((((φ₁ - φ₂) * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    have hsub : ((((φ₁ - φ₂) * Real.pi : ℝ) : ℂ) * Complex.I) =
        Real.pi * (φ₁ : ℂ) * Complex.I - Real.pi * (φ₂ : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hsub, Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
  have hcos_one : Real.cos ((φ₁ - φ₂) * Real.pi) = 1 := by
    have hre := congr_arg Complex.re hexp_one
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    exact hre
  obtain ⟨hφ₁_lo, hφ₁_hi⟩ := thinLiftedPhase_mem_Ioo_botPhase_topPhase σ₀ hε0 hε1 hW h₁0 h₁ hX₁ hX
  obtain ⟨hφ₂_lo, hφ₂_hi⟩ := thinLiftedPhase_mem_Ioo_botPhase_topPhase σ₀ hε0 hε1 hW h₂0 h₂ hX₂ hX
  obtain ⟨ha₁_bot, htop_b₁⟩ := sliceIoc_botPhase_topPhase_bounds σ₀.slicing hX₁ hX
  have hdiff_lo : -2 < φ₁ - φ₂ := by linarith
  have hdiff_hi : φ₁ - φ₂ < 2 := by linarith
  have hmul_zero : (φ₁ - φ₂) * Real.pi = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).mp hcos_one
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_zero).resolve_right Real.pi_ne_zero)

omit [IsTriangulated D] in
private lemma thinLiftedPhase_le_iff_of_re_pos (W : V →L[ℝ] ℂ)
    (cl : TauCeti.TriangulatedK0 D →+ V) (a b : ℝ) {X Y : D}
    (hX : 0 < (thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of X))).re)
    (hY : 0 < (thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of Y))).re) :
    thinLiftedPhase W cl a b X ≤ thinLiftedPhase W cl a b Y ↔
      (thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of X))).im *
          (thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of Y))).re ≤
        (thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of Y))).im *
          (thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of X))).re := by
  rw [thinLiftedPhase, thinLiftedPhase, add_le_add_iff_left,
    div_le_div_iff_of_pos_right Real.pi_pos, arg_le_iff_of_re_pos hX hY]

omit [IsTriangulated D] in
private lemma thinLiftedPhase_lt_iff_of_re_pos (W : V →L[ℝ] ℂ)
    (cl : TauCeti.TriangulatedK0 D →+ V) (a b : ℝ) {X Y : D}
    (hX : 0 < (thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of X))).re)
    (hY : 0 < (thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of Y))).re) :
    thinLiftedPhase W cl a b X < thinLiftedPhase W cl a b Y ↔
      (thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of X))).im *
          (thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of Y))).re <
        (thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of Y))).im *
          (thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of X))).re := by
  rw [thinLiftedPhase, thinLiftedPhase, add_lt_add_iff_left,
    div_lt_div_iff_of_pos_right Real.pi_pos, arg_lt_iff_of_re_pos hX hY]

/-- Triangulated see-saw equivalences for `thinLiftedPhase` along any distinguished triangle in
`σ₀.slicing.sliceIoc a b` with nonzero vertices under admissible central charge deformation. -/
theorem thinLiftedPhase_seesaw_of_distTriang
    (σ₀ : BridgelandStabilitySpace D cl) {W : V →L[ℝ] ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hW : ‖W - σ₀.linearCharge‖ < thinDeformRadius σ₀ ε)
    {a b : ℝ} (hab0 : 0 < b - a) (hab : b - a ≤ 7 / 8)
    {T : Triangle D} (hT : T ∈ distTriang D)
    (h1 : σ₀.slicing.sliceIoc a b T.obj₁) (h2 : σ₀.slicing.sliceIoc a b T.obj₂)
    (h3 : σ₀.slicing.sliceIoc a b T.obj₃)
    (hz1 : ¬ IsZero T.obj₁) (hz2 : ¬ IsZero T.obj₂) (hz3 : ¬ IsZero T.obj₃) :
    (thinLiftedPhase W cl a b T.obj₂ < thinLiftedPhase W cl a b T.obj₁ ↔
        thinLiftedPhase W cl a b T.obj₃ < thinLiftedPhase W cl a b T.obj₁) ∧
      (thinLiftedPhase W cl a b T.obj₂ < thinLiftedPhase W cl a b T.obj₁ ↔
        thinLiftedPhase W cl a b T.obj₃ < thinLiftedPhase W cl a b T.obj₂) ∧
      (thinLiftedPhase W cl a b T.obj₁ ≤ thinLiftedPhase W cl a b T.obj₂ ↔
        thinLiftedPhase W cl a b T.obj₁ ≤ thinLiftedPhase W cl a b T.obj₃) ∧
      (thinLiftedPhase W cl a b T.obj₁ ≤ thinLiftedPhase W cl a b T.obj₂ ↔
        thinLiftedPhase W cl a b T.obj₂ ≤ thinLiftedPhase W cl a b T.obj₃) := by
  have hr1 := (re_thinCenterRot_deformed_pos_and_norm_le σ₀ hε0 hε1 hW hab0 hab h1 hz1).1
  have hr2 := (re_thinCenterRot_deformed_pos_and_norm_le σ₀ hε0 hε1 hW hab0 hab h2 hz2).1
  have hr3 := (re_thinCenterRot_deformed_pos_and_norm_le σ₀ hε0 hε1 hW hab0 hab h3 hz3).1
  have hw2 : thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of T.obj₂)) =
      thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of T.obj₁)) +
        thinCenterRot a b * W (cl (TauCeti.TriangulatedK0.of T.obj₃)) := by
    rw [TauCeti.TriangulatedK0.of_distTriang hT, map_add, map_add, mul_add]
  rw [thinLiftedPhase_lt_iff_of_re_pos W cl a b hr2 hr1,
    thinLiftedPhase_lt_iff_of_re_pos W cl a b hr3 hr1,
    thinLiftedPhase_lt_iff_of_re_pos W cl a b hr3 hr2,
    thinLiftedPhase_le_iff_of_re_pos W cl a b hr1 hr2,
    thinLiftedPhase_le_iff_of_re_pos W cl a b hr1 hr3,
    thinLiftedPhase_le_iff_of_re_pos W cl a b hr2 hr3, hw2, Complex.add_re, Complex.add_im]
  refine ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

end SupportLemmas

/-- Every discrete additive subgroup `Γ` of a finite-dimensional real normed space `V` has only
finitely many elements of norm at most `M`. -/
theorem finite_thinActiveLattice {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (Γ : AddSubgroup V) [DiscreteTopology Γ] (M : ℝ) :
    {γ : V | γ ∈ (Γ : Set V) ∧ ‖γ‖ ≤ M}.Finite := by
  have hpre : IsCompact (((↑) : Γ → V) ⁻¹' Metric.closedBall 0 M) :=
    AddSubgroup.isClosed_of_discreteTopology.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_closedBall (0 : V) M)
  refine (hpre.finite_of_discrete.image ((↑) : Γ → V)).subset fun γ ⟨hΓ, hnorm⟩ ↦
    ⟨⟨γ, hΓ⟩, ?_, rfl⟩
  change dist γ 0 ≤ M
  rw [dist_zero_right]
  exact hnorm

end CategoryTheory.Triangulated
