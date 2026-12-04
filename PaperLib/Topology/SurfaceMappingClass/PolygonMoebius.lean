module

public import PaperLib.Topology.SurfaceMappingClass.MoebiusObstruction
public import PaperLib.Topology.SurfaceMappingClass.PolygonDisk

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Embedded Open Möbius Strip in Non-Orientable Polygonal Quotients

This module constructs an explicit open embedding of the open Möbius strip
`OpenMoebius := TauCeti.MappingTorus (Homeomorph.neg ℝ)` into `PolygonQuotient (crosscapWord k)`
for every `k ≥ 1`, and deduces that no Hausdorff topological 2-manifold homeomorphic to
`PolygonQuotient (crosscapWord k)` carries a `TauCeti.HomologicalOrientation`.

## Main declarations

- `Homeomorph.MappingClassGroup.exists_isOpenEmbedding_openMoebius_crosscapWord`
- `Homeomorph.MappingClassGroup.not_nonempty_homologicalOrientation_of_homeomorph_crosscapWord`
-/

public section

open Metric Set Topology

namespace Homeomorph.MappingClassGroup

/-- Odd homeomorphism `ℝ ≃ₜ Ioo (-1/4) (1/4)` given by `x ↦ x / (4 * √(1 + x²))`. -/
private noncomputable def shrinkInterval : ℝ ≃ₜ Ioo (-(1 / 4 : ℝ)) (1 / 4) where
  toFun x := ⟨x / (4 * Real.sqrt (1 + x ^ 2)), by
    have hpos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq : x ^ 2 < (Real.sqrt (1 + x ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith
    have habs : |x| < Real.sqrt (1 + x ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
    constructor
    · rw [lt_div_iff₀ (by positivity)]; linarith [(abs_lt.mp habs).1]
    · rw [div_lt_iff₀ (by positivity)]; linarith [(abs_lt.mp habs).2]⟩
  invFun y := (4 * y.1) / Real.sqrt (1 - (4 * y.1) ^ 2)
  left_inv x := by
    dsimp only
    have h1 : 0 < 1 + x ^ 2 := by positivity
    have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr h1
    have h4 : 4 * (x / (4 * Real.sqrt (1 + x ^ 2))) = x / Real.sqrt (1 + x ^ 2) := by
      field_simp [hs.ne']
    rw [h4]
    have hsub : 1 - (x / Real.sqrt (1 + x ^ 2)) ^ 2 = 1 / (1 + x ^ 2) := by
      rw [div_pow, Real.sq_sqrt h1.le]; field_simp [h1.ne']; ring
    rw [hsub, Real.sqrt_div zero_le_one, Real.sqrt_one]; field_simp [hs.ne']
  right_inv y := by
    apply Subtype.ext; dsimp only
    have h4y : (4 * y.1) ^ 2 < 1 := by
      have h1 : -1 < 4 * y.1 := by linarith [y.2.1]
      have h2 : 4 * y.1 < 1 := by linarith [y.2.2]
      nlinarith
    have hpos : 0 < 1 - (4 * y.1) ^ 2 := by linarith
    have hs : 0 < Real.sqrt (1 - (4 * y.1) ^ 2) := Real.sqrt_pos.mpr hpos
    have hadd : 1 + ((4 * y.1) / Real.sqrt (1 - (4 * y.1) ^ 2)) ^ 2 =
        1 / (1 - (4 * y.1) ^ 2) := by
      rw [div_pow, Real.sq_sqrt hpos.le, one_add_div hpos.ne']
      congr 1; ring
    rw [hadd, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have h4ne : Real.sqrt (1 - (4 * y.1) ^ 2) ≠ 0 := hs.ne'
    have hdiv : (4 * y.1 / Real.sqrt (1 - (4 * y.1) ^ 2)) /
        (4 * (1 / Real.sqrt (1 - (4 * y.1) ^ 2))) = y.1 := by
      rw [div_div, show 4 * (1 / Real.sqrt (1 - (4 * y.1) ^ 2)) =
        4 / Real.sqrt (1 - (4 * y.1) ^ 2) by ring, mul_div_assoc',
        mul_div_cancel_left₀ 4 h4ne]; ring
    exact hdiv
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_id.div ?_ fun x ↦
      mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne'
    exact continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
  continuous_invFun := by
    refine (continuous_const.mul continuous_subtype_val).div ?_ fun y ↦ ?_
    · exact Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_const.mul continuous_subtype_val).pow 2))
    · have h4y : (4 * y.1) ^ 2 < 1 := by nlinarith [y.2.1, y.2.2]
      exact (Real.sqrt_pos.mpr (by linarith)).ne'

private lemma shrinkInterval_neg (x : ℝ) : (shrinkInterval (-x) : ℝ) = -(shrinkInterval x : ℝ) := by
  change (-x) / (4 * Real.sqrt (1 + (-x) ^ 2)) = -(x / (4 * Real.sqrt (1 + x ^ 2)))
  rw [neg_sq, neg_div]

private lemma shrinkInterval_symm_neg (y : Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    shrinkInterval.symm ⟨-y.1, by constructor <;> linarith [y.2.1, y.2.2]⟩ =
      -shrinkInterval.symm y := by
  apply shrinkInterval.injective; apply Subtype.ext
  rw [shrinkInterval.apply_symm_apply, shrinkInterval_neg, shrinkInterval.apply_symm_apply]

private lemma crosscapWord_getElem {m j : ℕ} (hj : j < (crosscapWord m).length) :
    (crosscapWord m)[j] = (j / 2, true) := by
  induction m with
  | zero => simp [crosscapWord_def] at hj
  | succ m ih =>
    have hsplit : crosscapWord (m + 1) = crosscapWord m ++ [(m, true), (m, true)] := by
      simp [crosscapWord_def, List.range_succ]
    have hmlen : (crosscapWord m).length = 2 * m := crosscapWord_length m
    by_cases hlt : j < (crosscapWord m).length
    · have hget : (crosscapWord (m + 1))[j] = (crosscapWord m)[j] := by
        simp only [hsplit, List.getElem_append_left hlt]
      rw [hget, ih hlt]
    · have hj_le : (crosscapWord m).length ≤ j := Nat.le_of_not_lt hlt
      have hj2 : j = 2 * m ∨ j = 2 * m + 1 := by rw [crosscapWord_length] at hj; omega
      have hget : (crosscapWord (m + 1))[j] =
          ([(m, true), (m, true)])[j - (crosscapWord m).length]'(by
            rw [crosscapWord_length] at hj
            simp only [List.length_cons, List.length_nil]; omega) := by
        simp only [hsplit, List.getElem_append_right hj_le]
      rw [hget]
      rcases hj2 with rfl | rfl
      · simp [hmlen]
      · simp [hmlen, show (2 * m + 1) / 2 = m by omega]

/-! ### Polar Strip Coordinates Around the First Two Crosscap Arcs -/

private noncomputable def stripPhi (k : ℕ) (y : Ioo (-(1 / 4 : ℝ)) (1 / 4)) (u : ℝ) :
    closedBall (0 : ℂ) 1 :=
  let ρ := 1 / 2 - y.1
  let r := 1 - (1 / 2) * ρ * |Real.sin (Real.pi * u)|
  let θ := (1 - ρ * Real.cos (Real.pi * u)) / (2 * (k : ℝ))
  ⟨(r : ℂ) * Complex.exp (↑(2 * Real.pi * θ) * Complex.I), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
    have hρ1 : 1 / 4 < ρ := by dsimp [ρ]; linarith [y.2.2]
    have hρ2 : ρ < 3 / 4 := by dsimp [ρ]; linarith [y.2.1]
    have hsin0 : 0 ≤ |Real.sin (Real.pi * u)| := abs_nonneg _
    have hsin1 : |Real.sin (Real.pi * u)| ≤ 1 := Real.abs_sin_le_one _
    rw [abs_of_nonneg (by dsimp [r]; nlinarith)]
    dsimp [r]; nlinarith⟩

private lemma continuous_stripPhi (k : ℕ) :
    Continuous fun p : Ioo (-(1 / 4 : ℝ)) (1 / 4) × ℝ ↦ stripPhi k p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have hρ : Continuous fun p : Ioo (-(1 / 4 : ℝ)) (1 / 4) × ℝ ↦ (1 / 2 : ℝ) - p.1.1 :=
    continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  have hr : Continuous fun p : Ioo (-(1 / 4 : ℝ)) (1 / 4) × ℝ ↦
      1 - (1 / 2) * ((1 / 2 : ℝ) - p.1.1) * |Real.sin (Real.pi * p.2)| :=
    continuous_const.sub ((continuous_const.mul hρ).mul
      ((Real.continuous_sin.comp (continuous_const.mul continuous_snd)).abs))
  have hθ : Continuous fun p : Ioo (-(1 / 4 : ℝ)) (1 / 4) × ℝ ↦
      (1 - ((1 / 2 : ℝ) - p.1.1) * Real.cos (Real.pi * p.2)) / (2 * (k : ℝ)) :=
    (continuous_const.sub (hρ.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))).div_const _
  exact (Complex.continuous_ofReal.comp hr).mul
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul hθ)).mul continuous_const))

private lemma stripPhi_zero {k : ℕ} (hk : 1 ≤ k) (y : Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    stripPhi k y 0 = polygonArc (crosscapWord k).length ⟨0, by rw [crosscapWord_length]; omega⟩
      ⟨1 / 2 + y.1, by constructor <;> linarith [y.2.1, y.2.2]⟩ := by
  apply Subtype.ext
  rw [polygonArc_val]
  dsimp only [stripPhi]
  rw [crosscapWord_length]
  simp only [mul_zero, Real.sin_zero, abs_zero, Real.cos_zero, mul_one, sub_zero,
    Complex.ofReal_one, one_mul, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat]
  congr 1; push_cast; ring

private lemma stripPhi_one {k : ℕ} (hk : 1 ≤ k) (y : Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    stripPhi k y 1 = polygonArc (crosscapWord k).length ⟨1, by rw [crosscapWord_length]; omega⟩
      ⟨1 / 2 - y.1, by constructor <;> linarith [y.2.1, y.2.2]⟩ := by
  apply Subtype.ext
  rw [polygonArc_val]
  dsimp only [stripPhi]
  rw [crosscapWord_length]
  simp only [mul_one, Real.sin_pi, abs_zero, mul_zero, sub_zero, Real.cos_pi,
    Complex.ofReal_one, one_mul, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  congr 1; push_cast; ring

private lemma stripPhi_glue {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    polygonQuotientMk (crosscapWord k) (stripPhi k (shrinkInterval (-x)) 1) =
      polygonQuotientMk (crosscapWord k) (stripPhi k (shrinkInterval x) 0) := by
  have h0lt : 0 < (crosscapWord k).length := by rw [crosscapWord_length]; omega
  have h1lt : 1 < (crosscapWord k).length := by rw [crosscapWord_length]; omega
  rw [polygonQuotientMk_eq_iff, stripPhi_one hk, stripPhi_zero hk]
  refine Relation.EqvGen.rel _ _ ((polygonRel_def _ _ _).mpr ?_)
  refine ⟨⟨1, h1lt⟩, ⟨0, h0lt⟩, ⟨1 / 2 + (shrinkInterval x).1, by
      constructor <;> linarith [(shrinkInterval x).2.1, (shrinkInterval x).2.2]⟩,
    by simp [Fin.ext_iff], by simp [crosscapWord_getElem], ?_, ?_⟩
  · congr 1; apply Subtype.ext
    change 1 / 2 - (shrinkInterval (-x)).1 = 1 / 2 + (shrinkInterval x).1
    rw [shrinkInterval_neg]; ring
  · simp [crosscapWord_getElem]

private noncomputable def stripRot (k : ℕ) (z : closedBall (0 : ℂ) 1) : ℂ :=
  (z : ℂ) * Complex.exp (-((Real.pi / (k : ℝ)) : ℂ) * Complex.I)

private noncomputable def stripA (k : ℕ) (z : closedBall (0 : ℂ) 1) : ℝ :=
  -((k : ℝ) / Real.pi) * Complex.arg (stripRot k z)

private noncomputable def stripB (z : closedBall (0 : ℂ) 1) : ℝ :=
  2 * (1 - ‖(z : ℂ)‖)

private noncomputable def stripRho (k : ℕ) (z : closedBall (0 : ℂ) 1) : ℝ :=
  Real.sqrt (stripA k z ^ 2 + stripB z ^ 2)

private def stripOmega (k : ℕ) : Set (closedBall (0 : ℂ) 1) :=
  {z | stripRot k z ∈ Complex.slitPlane ∧ 1 / 4 < stripRho k z ∧ stripRho k z < 3 / 4}

private lemma stripRot_norm (k : ℕ) (z : closedBall (0 : ℂ) 1) :
    ‖stripRot k z‖ = ‖(z : ℂ)‖ := by
  simp only [stripRot, norm_mul, show (-((Real.pi / (k : ℝ)) : ℂ) * Complex.I) =
      ((-(Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma isOpen_stripOmega (k : ℕ) : IsOpen (stripOmega k) := by
  have hrot : Continuous (stripRot k) := continuous_subtype_val.mul continuous_const
  have hB : Continuous stripB :=
    continuous_const.mul (continuous_const.sub (continuous_norm.comp continuous_subtype_val))
  rw [isOpen_iff_mem_nhds]
  intro z ⟨hslit, h1, h2⟩
  have hA : ContinuousAt (stripA k) z :=
    continuousAt_const.mul ((Complex.continuousAt_arg hslit).comp hrot.continuousAt)
  have hρ : ContinuousAt (stripRho k) z :=
    Real.continuous_sqrt.continuousAt.comp ((hA.pow 2).add (hB.continuousAt.pow 2))
  have hU1 : {z' | stripRot k z' ∈ Complex.slitPlane} ∈ 𝓝 z :=
    (Complex.isOpen_slitPlane.preimage hrot).mem_nhds hslit
  have hU2 : {z' | 1 / 4 < stripRho k z' ∧ stripRho k z' < 3 / 4} ∈ 𝓝 z :=
    hρ.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨h1, h2⟩)
  filter_upwards [hU1, hU2] with z' hz1 hz2; exact ⟨hz1, hz2.1, hz2.2⟩

private noncomputable def stripRetract (k : ℕ) (z : stripOmega k) : OpenMoebius :=
  TauCeti.MappingTorus.mk (Homeomorph.neg ℝ)
    (shrinkInterval.symm ⟨1 / 2 - stripRho k z.1, by constructor <;> linarith [z.2.2.1, z.2.2.2]⟩)
    (Real.arccos (stripA k z.1 / stripRho k z.1) / Real.pi)

private lemma continuous_stripRetract (k : ℕ) : Continuous (stripRetract k) := by
  have hrot : Continuous (stripRot k) := continuous_subtype_val.mul continuous_const
  have hB : Continuous stripB :=
    continuous_const.mul (continuous_const.sub (continuous_norm.comp continuous_subtype_val))
  have hA_cont : Continuous fun z' : stripOmega k ↦ stripA k z'.1 := by
    rw [continuous_iff_continuousAt]; intro z
    exact (continuousAt_const.mul ((Complex.continuousAt_arg z.2.1).comp hrot.continuousAt)).comp
      continuous_subtype_val.continuousAt
  have hρ_cont : Continuous fun z' : stripOmega k ↦ stripRho k z'.1 :=
    Real.continuous_sqrt.comp
      ((hA_cont.pow 2).add ((hB.comp continuous_subtype_val).pow 2))
  have h1 : Continuous fun z' : stripOmega k ↦ shrinkInterval.symm
      ⟨1 / 2 - stripRho k z'.1, by constructor <;> linarith [z'.2.2.1, z'.2.2.2]⟩ :=
    shrinkInterval.symm.continuous.comp ((continuous_const.sub hρ_cont).subtype_mk _)
  have h2 : Continuous fun z' : stripOmega k ↦
      Real.arccos (stripA k z'.1 / stripRho k z'.1) / Real.pi :=
    (Real.continuous_arccos.comp
      (hA_cont.div hρ_cont fun z' ↦ by linarith [z'.2.2.1])).div_const _
  exact (TauCeti.MappingTorus.continuous_mk (Homeomorph.neg ℝ)).comp (h1.prodMk h2)

private lemma stripPhi_coords {k : ℕ} (hk : 1 ≤ k) (y : Ioo (-(1 / 4 : ℝ)) (1 / 4))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    stripRot k (stripPhi k y u) ∈ Complex.slitPlane ∧
    stripA k (stripPhi k y u) = (1 / 2 - y.1) * Real.cos (Real.pi * u) ∧
    stripB (stripPhi k y u) = (1 / 2 - y.1) * Real.sin (Real.pi * u) ∧
    stripRho k (stripPhi k y u) = 1 / 2 - y.1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set ρ := 1 / 2 - y.1
  have hρ1 : 1 / 4 < ρ := by dsimp [ρ]; linarith [y.2.2]
  have hρ2 : ρ < 3 / 4 := by dsimp [ρ]; linarith [y.2.1]
  have hsin0 : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu0)
      (mul_le_of_le_one_right Real.pi_pos.le hu1)
  have hsin1 : Real.sin (Real.pi * u) ≤ 1 := Real.sin_le_one _
  set r := 1 - (1 / 2) * ρ * Real.sin (Real.pi * u)
  have hr0 : 0 < r := by dsimp [r]; nlinarith
  have hrot_eq : stripRot k (stripPhi k y u) = (r : ℂ) *
      Complex.exp (↑(-(Real.pi / (k : ℝ)) * (ρ * Real.cos (Real.pi * u))) * Complex.I) := by
    simp only [stripRot, stripPhi, abs_of_nonneg hsin0, mul_assoc, ← Complex.exp_add]
    refine congrArg₂ (· * Complex.exp ·) (by congr 1; dsimp only [r, ρ]; ring) ?_
    have hexp_r : 2 * (Real.pi * ((1 - (1 / 2 - y.1) * Real.cos (Real.pi * u)) / (2 * (k : ℝ)))) -
        Real.pi / (k : ℝ) = -(Real.pi / (k : ℝ)) * (ρ * Real.cos (Real.pi * u)) := by
      dsimp only [ρ]; field_simp [hk_pos.ne']; ring
    have hexp_c := congrArg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hexp_r
    simpa [sub_eq_add_neg, add_mul] using hexp_c
  set α := -(Real.pi / (k : ℝ)) * (ρ * Real.cos (Real.pi * u))
  have hcos_abs : |Real.cos (Real.pi * u)| ≤ 1 := Real.abs_cos_le_one _
  have hα_lt : -Real.pi < α ∧ α < Real.pi := by
    have h1 : |ρ * Real.cos (Real.pi * u)| < 1 := by
      rw [abs_mul, abs_of_pos (by linarith)]
      nlinarith [abs_nonneg (Real.cos (Real.pi * u))]
    have h2 : |α| < Real.pi := by
      dsimp [α]; rw [abs_mul, abs_neg, abs_of_pos (div_pos Real.pi_pos hk_pos)]
      have hdiv : Real.pi / (k : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le hk_ge1
      nlinarith [Real.pi_pos, abs_nonneg (ρ * Real.cos (Real.pi * u))]
    exact abs_lt.mp h2
  have harg : Complex.arg (stripRot k (stripPhi k y u)) = α := by
    rw [hrot_eq, Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I hr0 ⟨hα_lt.1, hα_lt.2.le⟩
  have hslit : stripRot k (stripPhi k y u) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨by rw [harg]; exact hα_lt.2.ne, ?_⟩
    rw [hrot_eq]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)
  have hA_eq : stripA k (stripPhi k y u) = ρ * Real.cos (Real.pi * u) := by
    dsimp only [stripA]; rw [harg]; dsimp only [α]
    field_simp [Real.pi_ne_zero, hk_pos.ne']
  have hB_eq : stripB (stripPhi k y u) = ρ * Real.sin (Real.pi * u) := by
    dsimp only [stripB, stripPhi]; rw [abs_of_nonneg hsin0, norm_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
    dsimp [r]; ring
  have hρ_eq : stripRho k (stripPhi k y u) = ρ := by
    dsimp only [stripRho]; rw [hA_eq, hB_eq,
      show (ρ * Real.cos (Real.pi * u)) ^ 2 + (ρ * Real.sin (Real.pi * u)) ^ 2 = ρ ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * u)], Real.sqrt_sq (by linarith)]
  exact ⟨hslit, hA_eq, hB_eq, hρ_eq⟩

private lemma stripPhi_mem_omega {k : ℕ} (hk : 1 ≤ k) (y : Ioo (-(1 / 4 : ℝ)) (1 / 4))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : stripPhi k y u ∈ stripOmega k := by
  obtain ⟨hslit, _, _, hρ⟩ := stripPhi_coords hk y hu0 hu1
  exact ⟨hslit, by rw [hρ]; linarith [y.2.2], by rw [hρ]; linarith [y.2.1]⟩

private lemma stripRetract_stripPhi {k : ℕ} (hk : 1 ≤ k) (x : ℝ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    stripRetract k ⟨stripPhi k (shrinkInterval x) u, stripPhi_mem_omega hk _ hu0 hu1⟩ =
      TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) x u := by
  obtain ⟨_, hA, _, hρ⟩ := stripPhi_coords hk (shrinkInterval x) hu0 hu1
  dsimp only [stripRetract]
  have hρ0 : 0 < 1 / 2 - (shrinkInterval x).1 := by linarith [(shrinkInterval x).2.2]
  congr 1
  · have heq : (⟨1 / 2 - stripRho k (stripPhi k (shrinkInterval x) u), by
        rw [hρ]; constructor <;> linarith [(shrinkInterval x).2.1, (shrinkInterval x).2.2]⟩ :
        Ioo (-(1 / 4 : ℝ)) (1 / 4)) = shrinkInterval x := by
      apply Subtype.ext; dsimp only; rw [hρ]; ring
    rw [heq, shrinkInterval.symm_apply_apply]
  · rw [hA, hρ, mul_div_cancel_left₀ _ hρ0.ne',
      Real.arccos_cos (mul_nonneg Real.pi_pos.le hu0) (mul_le_of_le_one_right Real.pi_pos.le hu1),
      mul_div_cancel_left₀ _ Real.pi_ne_zero]

private lemma stripOmega_eq_stripPhi {k : ℕ} (hk : 1 ≤ k) (z : stripOmega k) :
    z.1 = stripPhi k ⟨1 / 2 - stripRho k z.1, by constructor <;> linarith [z.2.2.1, z.2.2.2]⟩
      (Real.arccos (stripA k z.1 / stripRho k z.1) / Real.pi) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set ρ := stripRho k z.1
  have hρ_pos : 0 < ρ := by linarith [z.2.2.1]
  set y : Ioo (-(1 / 4 : ℝ)) (1 / 4) :=
    ⟨1 / 2 - ρ, by constructor <;> linarith [z.2.2.1, z.2.2.2]⟩
  set u : ℝ := Real.arccos (stripA k z.1 / ρ) / Real.pi
  have hB0 : 0 ≤ stripB z.1 := by dsimp only [stripB]; linarith [mem_closedBall_zero_iff.mp z.1.2]
  have hAB : stripA k z.1 ^ 2 + stripB z.1 ^ 2 = ρ ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hdiv_ge : -1 ≤ stripA k z.1 / ρ := by
    rw [le_div_iff₀ hρ_pos]; nlinarith [sq_nonneg (stripA k z.1 + ρ), sq_nonneg (stripB z.1)]
  have hdiv_le : stripA k z.1 / ρ ≤ 1 := by
    rw [div_le_iff₀ hρ_pos]; nlinarith [sq_nonneg (stripA k z.1 - ρ), sq_nonneg (stripB z.1)]
  have hcos_u : Real.cos (Real.pi * u) = stripA k z.1 / ρ := by
    dsimp only [u]; rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos hdiv_ge hdiv_le]
  have hsin_u : Real.sin (Real.pi * u) = stripB z.1 / ρ := by
    dsimp only [u]; rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arccos]
    have hsq : 1 - (stripA k z.1 / ρ) ^ 2 = (stripB z.1 / ρ) ^ 2 := by
      rw [div_pow, div_pow]; field_simp [hρ_pos.ne']; linarith
    rw [hsq, Real.sqrt_sq (div_nonneg hB0 hρ_pos.le)]
  apply Subtype.ext
  have hsin0 : 0 ≤ Real.sin (Real.pi * u) := by rw [hsin_u]; exact div_nonneg hB0 hρ_pos.le
  have hr : 1 - (1 / 2) * (1 / 2 - y.1) * |Real.sin (Real.pi * u)| = ‖(z.1 : ℂ)‖ := by
    rw [abs_of_nonneg hsin0, hsin_u, show 1 / 2 - y.1 = ρ by dsimp [y]; ring,
      mul_assoc, mul_div_cancel₀ _ hρ_pos.ne']
    dsimp only [stripB]; ring
  have hang : 2 * Real.pi * ((1 - (1 / 2 - y.1) * Real.cos (Real.pi * u)) / (2 * (k : ℝ))) =
      Complex.arg (stripRot k z.1) + Real.pi / (k : ℝ) := by
    rw [hcos_u, show 1 / 2 - y.1 = ρ by dsimp [y]; ring, mul_div_cancel₀ _ hρ_pos.ne']
    dsimp only [stripA]; field_simp [Real.pi_ne_zero, hk_pos.ne']; ring
  have hgoal : (stripPhi k y u : ℂ) = (‖(z.1 : ℂ)‖ : ℂ) *
      Complex.exp ((Complex.arg (stripRot k z.1) : ℂ) * Complex.I) *
      Complex.exp (((Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
    dsimp only [stripPhi]; rw [hr, hang]; push_cast; rw [add_mul, Complex.exp_add, mul_assoc]
  rw [hgoal, ← stripRot_norm k z.1, Complex.norm_mul_exp_arg_mul_I]
  dsimp only [stripRot]; rw [mul_assoc, ← Complex.exp_add]
  have h0 : (-((Real.pi / (k : ℝ)) : ℂ) * Complex.I) +
      ((Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, mul_one]

private lemma circlePt_eq_iff_sub_int {θ₁ θ₂ : ℝ}
    (h : polygonCirclePt θ₁ = polygonCirclePt θ₂) : ∃ m : ℤ, θ₁ - θ₂ = m := by
  have hexp : Complex.exp (↑(2 * Real.pi * (θ₁ - θ₂)) * Complex.I) = 1 := by
    have hsub : ↑(2 * Real.pi * (θ₁ - θ₂)) * Complex.I =
        ↑(2 * Real.pi * θ₁) * Complex.I - ↑(2 * Real.pi * θ₂) * Complex.I := by push_cast; ring
    rw [hsub, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    simpa [polygonCirclePt_val] using congrArg Subtype.val h
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨m, hm⟩ := hexp
  refine ⟨m, ?_⟩
  have hmul : (↑(θ₁ - θ₂) : ℂ) * (2 * Real.pi * Complex.I) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    calc (↑(θ₁ - θ₂) : ℂ) * (2 * Real.pi * Complex.I)
        = ↑(2 * Real.pi * (θ₁ - θ₂)) * Complex.I := by push_cast; ring
      _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
  have hnz : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact Complex.ofReal_injective (mul_right_cancel₀ hnz hmul)

private lemma stripOmega_rel {k : ℕ} (hk : 1 ≤ k) {z₁ z₂ : closedBall (0 : ℂ) 1}
    (hrel : polygonRel (crosscapWord k) z₁ z₂) (hz₁ : z₁ ∈ stripOmega k) :
    ∃ hz₂ : z₂ ∈ stripOmega k, stripRetract k ⟨z₁, hz₁⟩ = stripRetract k ⟨z₂, hz₂⟩ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hwlen : (crosscapWord k).length = 2 * k := crosscapWord_length k
  rcases (polygonRel_def _ _ _).mp hrel with ⟨i₁, i₂, t, hne, hlab, rfl, rfl⟩
  have hsgn : (crosscapWord k)[i₁.1].2 = (crosscapWord k)[i₂.1].2 := by simp [crosscapWord_getElem]
  simp only [hsgn, ↓reduceIte]
  have hnorm1 : ‖(polygonArc (crosscapWord k).length i₁ t : ℂ)‖ = 1 := by
    rw [polygonArc_eq_circlePt, polygonCirclePt_val, Complex.norm_exp_ofReal_mul_I]
  have hB0 : stripB (polygonArc (crosscapWord k).length i₁ t) = 0 := by
    dsimp only [stripB]; rw [hnorm1]; ring
  set a₁ := stripA k (polygonArc (crosscapWord k).length i₁ t)
  have hρ_abs : stripRho k (polygonArc (crosscapWord k).length i₁ t) = |a₁| := by
    dsimp only [stripRho]; rw [hB0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Real.sqrt_sq_eq_abs]; rfl
  have hA_bd : 1 / 4 < |a₁| ∧ |a₁| < 3 / 4 := ⟨hρ_abs ▸ hz₁.2.1, hρ_abs ▸ hz₁.2.2⟩
  have ha₁_range : 1 / 4 < 1 - a₁ ∧ 1 - a₁ < 7 / 4 := by
    rcases abs_lt.mp hA_bd.2 with ⟨h1, h2⟩; constructor <;> linarith
  have hθ_eq : polygonCirclePt (((i₁.1 : ℝ) + t.1) / (2 * (k : ℝ))) =
      polygonCirclePt ((1 - a₁) / (2 * (k : ℝ))) := by
    apply Subtype.ext; rw [polygonCirclePt_val, polygonCirclePt_val]
    have h1 : (polygonArc (crosscapWord k).length i₁ t : ℂ) =
        Complex.exp (↑(2 * Real.pi * (((i₁.1 : ℝ) + t.1) / (2 * (k : ℝ)))) * Complex.I) := by
      rw [polygonArc_eq_circlePt, polygonCirclePt_val]
      have hlen_r : ((crosscapWord k).length : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hwlen
      rw [hlen_r]
    rw [← h1]
    have h2 := Complex.norm_mul_exp_arg_mul_I (stripRot k (polygonArc (crosscapWord k).length i₁ t))
    rw [stripRot_norm, hnorm1, Complex.ofReal_one, one_mul] at h2
    have h3 : (polygonArc (crosscapWord k).length i₁ t : ℂ) =
        stripRot k (polygonArc (crosscapWord k).length i₁ t) *
        Complex.exp (((Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [stripRot]; rw [mul_assoc, ← Complex.exp_add]
      have h0 : (-((Real.pi / (k : ℝ)) : ℂ) * Complex.I) +
          ((Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero, mul_one]
    rw [h3, ← h2, ← Complex.exp_add]
    congr 1
    have hang_r : Complex.arg (stripRot k (polygonArc (crosscapWord k).length i₁ t)) +
        Real.pi / (k : ℝ) = 2 * Real.pi * ((1 - a₁) / (2 * (k : ℝ))) := by
      dsimp only [a₁, stripA]; field_simp [Real.pi_ne_zero, hk_pos.ne']; ring
    have hang_c := congrArg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hang_r
    simpa [add_mul] using hang_c
  obtain ⟨m, hm⟩ := circlePt_eq_iff_sub_int hθ_eq
  have hm0 : m = 0 := by
    have hi1_le : (i₁.1 : ℝ) + t.1 ≤ 2 * (k : ℝ) := by
      have : (i₁.1 : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast (hwlen ▸ i₁.2 : i₁.1 < 2 * k)
      linarith [t.2.2]
    have h1 : 0 ≤ ((i₁.1 : ℝ) + t.1) / (2 * (k : ℝ)) :=
      div_nonneg (add_nonneg (Nat.cast_nonneg _) t.2.1) (by linarith)
    have h2 : ((i₁.1 : ℝ) + t.1) / (2 * (k : ℝ)) ≤ 1 := (div_le_one (by linarith)).mpr hi1_le
    have h3 : 0 < (1 - a₁) / (2 * (k : ℝ)) := div_pos (by linarith) (by linarith)
    have h4 : (1 - a₁) / (2 * (k : ℝ)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have : (-1 : ℤ) < m ∧ m < 1 :=
      ⟨by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by linarith),
       by exact_mod_cast (show (m : ℝ) < 1 by linarith)⟩
    omega
  have hsum : (i₁.1 : ℝ) + t.1 = 1 - a₁ := by
    rw [hm0, Int.cast_zero, sub_eq_zero] at hm
    exact (div_left_inj₀ (by linarith : (2 * (k : ℝ)) ≠ 0)).mp hm
  rcases lt_or_gt_of_ne (show a₁ ≠ 0 by intro h0; rw [h0, abs_zero] at hA_bd; linarith) with
      ha_neg | ha_pos
  · have ha_lo : -3 / 4 < a₁ := by linarith [(abs_lt.mp hA_bd.2).1]
    have ha_hi : a₁ < -1 / 4 := by rw [abs_of_neg ha_neg] at hA_bd; linarith [hA_bd.1]
    have hi1_eq : i₁.1 = 1 := by
      have : 0 < i₁.1 ∧ i₁.1 < 2 :=
        ⟨by exact_mod_cast (show (0 : ℝ) < (i₁.1 : ℝ) by linarith [t.2.2]),
         by exact_mod_cast (show (i₁.1 : ℝ) < 2 by linarith [t.2.1])⟩
      omega
    have ht_bd : 1 / 4 < t.1 ∧ t.1 < 3 / 4 := by
      rw [hi1_eq, Nat.cast_one] at hsum; constructor <;> linarith
    have hi2_eq : i₂.1 = 0 := by
      simp only [crosscapWord_getElem] at hlab
      have hne' : i₁.1 ≠ i₂.1 := fun h ↦ hne (Fin.ext h)
      omega
    let y : Ioo (-(1 / 4 : ℝ)) (1 / 4) := ⟨t.1 - 1 / 2, by constructor <;> linarith⟩
    let ny : Ioo (-(1 / 4 : ℝ)) (1 / 4) := ⟨-y.1, by constructor <;> linarith [y.2.1, y.2.2]⟩
    have hz1_eq : polygonArc (crosscapWord k).length i₁ t = stripPhi k ny 1 := by
      rw [stripPhi_one hk]; apply Subtype.ext; rw [polygonArc_val, polygonArc_val, hi1_eq]
      congr 1; dsimp [ny, y]; push_cast; ring
    have hz2_eq : polygonArc (crosscapWord k).length i₂ t = stripPhi k y 0 := by
      rw [stripPhi_zero hk]; apply Subtype.ext; rw [polygonArc_val, polygonArc_val, hi2_eq]
      congr 1; dsimp [y]; push_cast; ring
    refine ⟨hz2_eq ▸ stripPhi_mem_omega hk y le_rfl zero_le_one, ?_⟩
    have h1 : stripRetract k ⟨polygonArc (crosscapWord k).length i₁ t, hz₁⟩ =
        TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) (shrinkInterval.symm ny) 1 := by
      have hsub : (⟨polygonArc (crosscapWord k).length i₁ t, hz₁⟩ : stripOmega k) =
          ⟨stripPhi k (shrinkInterval (shrinkInterval.symm ny)) 1,
            stripPhi_mem_omega hk _ zero_le_one le_rfl⟩ := by
        apply Subtype.ext; rw [shrinkInterval.apply_symm_apply]; exact hz1_eq
      rw [hsub, stripRetract_stripPhi hk _ zero_le_one le_rfl]
    have h2 : stripRetract k ⟨polygonArc (crosscapWord k).length i₂ t,
          hz2_eq ▸ stripPhi_mem_omega hk y le_rfl zero_le_one⟩ =
        TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) (shrinkInterval.symm y) 0 := by
      have hsub : (⟨polygonArc (crosscapWord k).length i₂ t,
            hz2_eq ▸ stripPhi_mem_omega hk y le_rfl zero_le_one⟩ : stripOmega k) =
          ⟨stripPhi k (shrinkInterval (shrinkInterval.symm y)) 0,
            stripPhi_mem_omega hk _ le_rfl zero_le_one⟩ := by
        apply Subtype.ext; rw [shrinkInterval.apply_symm_apply]; exact hz2_eq
      rw [hsub, stripRetract_stripPhi hk _ le_rfl zero_le_one]
    rw [h1, h2, shrinkInterval_symm_neg]
    simpa using TauCeti.MappingTorus.mk_apply_add_one (Homeomorph.neg ℝ) (shrinkInterval.symm y) 0
  · have ha_lo : 1 / 4 < a₁ := by rw [abs_of_pos ha_pos] at hA_bd; exact hA_bd.1
    have ha_hi : a₁ < 3 / 4 := (abs_lt.mp hA_bd.2).2
    have hi1_eq : i₁.1 = 0 := by
      have : i₁.1 < 1 := by exact_mod_cast (show (i₁.1 : ℝ) < 1 by linarith [t.2.1])
      omega
    have ht_bd : 1 / 4 < t.1 ∧ t.1 < 3 / 4 := by
      rw [hi1_eq, Nat.cast_zero, zero_add] at hsum; constructor <;> linarith
    have hi2_eq : i₂.1 = 1 := by
      simp only [crosscapWord_getElem] at hlab
      have hne' : i₁.1 ≠ i₂.1 := fun h ↦ hne (Fin.ext h)
      omega
    let y : Ioo (-(1 / 4 : ℝ)) (1 / 4) := ⟨t.1 - 1 / 2, by constructor <;> linarith⟩
    let ny : Ioo (-(1 / 4 : ℝ)) (1 / 4) := ⟨-y.1, by constructor <;> linarith [y.2.1, y.2.2]⟩
    have hz1_eq : polygonArc (crosscapWord k).length i₁ t = stripPhi k y 0 := by
      rw [stripPhi_zero hk]; apply Subtype.ext; rw [polygonArc_val, polygonArc_val, hi1_eq]
      congr 1; dsimp [y]; push_cast; ring
    have hz2_eq : polygonArc (crosscapWord k).length i₂ t = stripPhi k ny 1 := by
      rw [stripPhi_one hk]; apply Subtype.ext; rw [polygonArc_val, polygonArc_val, hi2_eq]
      congr 1; dsimp [ny, y]; push_cast; ring
    refine ⟨hz2_eq ▸ stripPhi_mem_omega hk ny zero_le_one le_rfl, ?_⟩
    have h1 : stripRetract k ⟨polygonArc (crosscapWord k).length i₁ t, hz₁⟩ =
        TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) (shrinkInterval.symm y) 0 := by
      have hsub : (⟨polygonArc (crosscapWord k).length i₁ t, hz₁⟩ : stripOmega k) =
          ⟨stripPhi k (shrinkInterval (shrinkInterval.symm y)) 0,
            stripPhi_mem_omega hk _ le_rfl zero_le_one⟩ := by
        apply Subtype.ext; rw [shrinkInterval.apply_symm_apply]; exact hz1_eq
      rw [hsub, stripRetract_stripPhi hk _ le_rfl zero_le_one]
    have h2 : stripRetract k ⟨polygonArc (crosscapWord k).length i₂ t,
          hz2_eq ▸ stripPhi_mem_omega hk ny zero_le_one le_rfl⟩ =
        TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) (shrinkInterval.symm ny) 1 := by
      have hsub : (⟨polygonArc (crosscapWord k).length i₂ t,
            hz2_eq ▸ stripPhi_mem_omega hk ny zero_le_one le_rfl⟩ : stripOmega k) =
          ⟨stripPhi k (shrinkInterval (shrinkInterval.symm ny)) 1,
            stripPhi_mem_omega hk _ zero_le_one le_rfl⟩ := by
        apply Subtype.ext; rw [shrinkInterval.apply_symm_apply]; exact hz2_eq
      rw [hsub, stripRetract_stripPhi hk _ zero_le_one le_rfl]
    rw [h1, h2, shrinkInterval_symm_neg]
    have hmk := TauCeti.MappingTorus.mk_apply_add_one (Homeomorph.neg ℝ) (shrinkInterval.symm y) 0
    exact (by simpa using hmk :
      TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) (-(shrinkInterval.symm y)) 1 =
        TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) (shrinkInterval.symm y) 0).symm

/-- For every `k ≥ 1`, there is an explicit open embedding of the open Möbius strip `OpenMoebius`
into `PolygonQuotient (crosscapWord k)`. -/
theorem exists_isOpenEmbedding_openMoebius_crosscapWord {k : ℕ} (hk : 1 ≤ k) :
    ∃ j : OpenMoebius → PolygonQuotient (crosscapWord k), Topology.IsOpenEmbedding j := by
  set w := crosscapWord k
  let f : ℝ × ℝ → PolygonQuotient w := fun p ↦
    polygonQuotientMk w
      (stripPhi k (shrinkInterval ((Homeomorph.neg ℝ ^ (-⌊p.2⌋)) p.1)) (Int.fract p.2))
  have hf_inv : ∀ (n : ℤ) (x t : ℝ), f ((Homeomorph.neg ℝ ^ n) x, t + n) = f (x, t) := by
    intro n x t; dsimp only [f]
    rw [Int.floor_add_intCast, Int.fract_add_intCast, ← Homeomorph.mul_apply, ← zpow_add,
      show -(⌊t⌋ + n) + n = -⌊t⌋ by ring]
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]; intro ⟨x₀, t₀⟩
    set m : ℤ := ⌊t₀⌋
    have hfl_eq : ∀ (n : ℤ) (u : ℝ), (n : ℝ) ≤ u → u < (n : ℝ) + 1 →
        ⌊u⌋ = n ∧ Int.fract u = u - (n : ℝ) := fun n u h1 h2 ↦
      ⟨Int.floor_eq_iff.mpr ⟨h1, h2⟩, by rw [Int.fract, Int.floor_eq_iff.mpr ⟨h1, h2⟩]⟩
    have hf_mk : ∀ n : ℤ, Continuous fun p : ℝ × ℝ ↦
        polygonQuotientMk w
          (stripPhi k (shrinkInterval ((Homeomorph.neg ℝ ^ (-n)) p.1)) (p.2 - (n : ℝ))) :=
      fun n ↦ (isQuotientMap_polygonQuotientMk w).continuous.comp
        ((continuous_stripPhi k).comp ((shrinkInterval.continuous.comp
          ((Homeomorph.neg ℝ ^ (-n)).continuous.comp continuous_fst)).prodMk
          (continuous_snd.sub continuous_const)))
    by_cases htm : (m : ℝ) < t₀
    · have hnhd : (univ ×ˢ Ioo (m : ℝ) ((m : ℝ) + 1)) ∈ 𝓝 (x₀, t₀) :=
        (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, htm, Int.lt_floor_add_one t₀⟩
      refine (hf_mk m).continuousAt.congr ?_
      filter_upwards [hnhd] with ⟨x, t⟩ ⟨_, ht1, ht2⟩
      obtain ⟨h1, h2⟩ := hfl_eq m t ht1.le ht2; simp only [f, h1, h2]
    · have ht_eq : t₀ = (m : ℝ) := le_antisymm (not_lt.mp htm) (Int.floor_le t₀)
      let S₁ : Set (ℝ × ℝ) := univ ×ˢ Icc ((m : ℝ) - 1 / 2) (m : ℝ)
      let S₂ : Set (ℝ × ℝ) := univ ×ˢ Icc (m : ℝ) ((m : ℝ) + 1 / 2)
      have hS₁ : ContinuousOn f S₁ := by
        refine (hf_mk (m - 1)).continuousOn.congr fun ⟨x, t⟩ ⟨_, ht1, ht2⟩ ↦ ?_
        by_cases hlt : t < (m : ℝ)
        · obtain ⟨h1, h2⟩ := hfl_eq (m - 1) t (by push_cast; linarith) (by push_cast; linarith)
          simp only [f, h1, h2]
        · have rfl_t : t = (m : ℝ) := le_antisymm ht2 (not_lt.mp hlt)
          subst rfl_t; simp only [f, Int.floor_intCast, Int.fract_intCast]
          have h1 : (m : ℝ) - ((m - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
          have h2 : (Homeomorph.neg ℝ ^ (-(m - 1))) x = -((Homeomorph.neg ℝ ^ (-m)) x) := by
            rw [show -(m - 1) = 1 + (-m) by ring, zpow_add, Homeomorph.mul_apply, zpow_one]; rfl
          rw [h1, h2, stripPhi_glue hk]
      have hS₂ : ContinuousOn f S₂ := by
        refine (hf_mk m).continuousOn.congr fun ⟨x, t⟩ ⟨_, ht1, ht2⟩ ↦ ?_
        obtain ⟨h1, h2⟩ := hfl_eq m t ht1 (by linarith); simp only [f, h1, h2]
      have hU : ContinuousOn f (S₁ ∪ S₂) :=
        hS₁.union_of_isClosed hS₂
          (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)
      have hnhd : S₁ ∪ S₂ ∈ 𝓝 (x₀, t₀) := by
        refine Filter.mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds
          ⟨trivial, show (m : ℝ) - 1 / 2 < t₀ by linarith,
            show t₀ < (m : ℝ) + 1 / 2 by linarith⟩)
          fun ⟨x, t⟩ ⟨_, ht1, ht2⟩ ↦ ?_
        by_cases hle : t ≤ (m : ℝ)
        · exact Or.inl ⟨trivial, ht1.le, hle⟩
        · exact Or.inr ⟨trivial, (not_le.mp hle).le, ht2.le⟩
      exact hU.continuousAt hnhd
  let j : OpenMoebius → PolygonQuotient w := TauCeti.MappingTorus.lift (Homeomorph.neg ℝ) f hf_inv
  have hj_cont : Continuous j :=
    TauCeti.MappingTorus.continuous_lift (Homeomorph.neg ℝ) hf_inv hf_cont
  have hrel_symm : ∀ z₁ z₂, polygonRel w z₁ z₂ → polygonRel w z₂ z₁ := by
    intro z₁ z₂ h
    rcases (polygonRel_def _ _ _).mp h with ⟨i₁, i₂, t, hne, hlab, rfl, rfl⟩
    have hsgn : w[i₁.1].2 = w[i₂.1].2 := by simp [w, crosscapWord_getElem]
    simp only [hsgn, ↓reduceIte]
    exact (polygonRel_def _ _ _).mpr ⟨i₂, i₁, t, hne.symm, hlab.symm, rfl, by simp [hsgn]⟩
  have hΩ_eqv : ∀ z₁ z₂, polygonQuotientMk w z₁ = polygonQuotientMk w z₂ →
      (z₁ ∈ stripOmega k ↔ z₂ ∈ stripOmega k) ∧
      (∀ (h1 : z₁ ∈ stripOmega k) (h2 : z₂ ∈ stripOmega k),
        stripRetract k ⟨z₁, h1⟩ = stripRetract k ⟨z₂, h2⟩) := by
    intro z₁ z₂ heq
    rw [polygonQuotientMk_eq_iff] at heq
    induction heq with
    | refl _ => exact ⟨Iff.rfl, fun _ _ ↦ rfl⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, fun h1 h2 ↦ (ih.2 h2 h1).symm⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun h1 h3 ↦ (ih1.2 h1 (ih1.1.mp h1)).trans (ih2.2 (ih1.1.mp h1) h3)⟩
    | rel a b hab =>
      refine ⟨⟨fun ha ↦ (stripOmega_rel hk hab ha).1,
        fun hb ↦ (stripOmega_rel hk (hrel_symm a b hab) hb).1⟩,
        fun ha hb ↦ (stripOmega_rel hk hab ha).2⟩
  have hj_repr : ∀ p : OpenMoebius,
      ∃ z : stripOmega k, j p = polygonQuotientMk w z.1 ∧ stripRetract k z = p := by
    intro p
    obtain ⟨⟨x, t⟩, rfl⟩ := TauCeti.MappingTorus.mk_surjective (Homeomorph.neg ℝ) p
    let x' := (Homeomorph.neg ℝ ^ (-⌊t⌋)) x
    let u := Int.fract t
    have hu0 : 0 ≤ u := Int.fract_nonneg t
    have hu1 : u ≤ 1 := (Int.fract_lt_one t).le
    refine ⟨⟨stripPhi k (shrinkInterval x') u, stripPhi_mem_omega hk _ hu0 hu1⟩, ?_, ?_⟩
    · exact TauCeti.MappingTorus.lift_mk (Homeomorph.neg ℝ) f hf_inv x t
    · rw [stripRetract_stripPhi hk x' hu0 hu1]
      have hshift := TauCeti.MappingTorus.mk_vadd (Homeomorph.neg ℝ) (-⌊t⌋) x t
      simpa only [x', u, Int.fract, Int.cast_neg, sub_eq_add_neg] using hshift
  have hφ_R : ∀ z : stripOmega k, polygonQuotientMk w z.1 = j (stripRetract k z) := by
    intro z
    set y : Ioo (-(1 / 4 : ℝ)) (1 / 4) :=
      ⟨1 / 2 - stripRho k z.1, by constructor <;> linarith [z.2.2.1, z.2.2.2]⟩
    set u : ℝ := Real.arccos (stripA k z.1 / stripRho k z.1) / Real.pi
    have hu0 : 0 ≤ u := div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    have hu1 : u ≤ 1 := (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)
    have hz_eq : z.1 = stripPhi k y u := stripOmega_eq_stripPhi hk z
    rw [hz_eq]
    have hlift : j (stripRetract k z) = f (shrinkInterval.symm y, u) :=
      TauCeti.MappingTorus.lift_mk (Homeomorph.neg ℝ) f hf_inv (shrinkInterval.symm y) u
    rw [hlift]
    by_cases hlt1 : u < 1
    · dsimp only [f]
      have hfl : ⌊u⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hu0, by simpa using hlt1⟩
      have hfr : Int.fract u = u := by rw [Int.fract, hfl]; simp
      rw [hfl, hfr, neg_zero, zpow_zero, Homeomorph.one_apply, shrinkInterval.apply_symm_apply]
    · have hu_eq : u = 1 := le_antisymm hu1 (not_lt.mp hlt1)
      rw [hu_eq]; dsimp only [f]
      rw [Int.floor_one, Int.fract_one, zpow_neg_one]
      have hneg : (Homeomorph.neg ℝ)⁻¹ (shrinkInterval.symm y) = -(shrinkInterval.symm y) := rfl
      rw [hneg, ← stripPhi_glue hk (-(shrinkInterval.symm y)), neg_neg,
        shrinkInterval.apply_symm_apply]
  have hj_inj : Function.Injective j := by
    intro p₁ p₂ hp
    obtain ⟨z₁, hz1, hR1⟩ := hj_repr p₁
    obtain ⟨z₂, hz2, hR2⟩ := hj_repr p₂
    rw [← hR1, ← hR2]
    exact (hΩ_eqv z₁.1 z₂.1 (hz1.symm.trans (hp.trans hz2))).2 z₁.2 z₂.2
  have hj_open : IsOpenMap j := by
    intro V hV
    rw [← (isQuotientMap_polygonQuotientMk w).isOpen_preimage]
    have hpre : (polygonQuotientMk w) ⁻¹' (j '' V) = Subtype.val '' (stripRetract k ⁻¹' V) := by
      ext z; constructor
      · rintro ⟨p, hpV, hpz⟩
        obtain ⟨z', hz', hRz'⟩ := hj_repr p
        have hq : polygonQuotientMk w z' = polygonQuotientMk w z := hz'.symm.trans hpz
        have hzΩ : z ∈ stripOmega k := (hΩ_eqv z'.1 z hq).1.mp z'.2
        refine ⟨⟨z, hzΩ⟩, ?_, rfl⟩
        change stripRetract k ⟨z, hzΩ⟩ ∈ V
        rw [← (hΩ_eqv z'.1 z hq).2 z'.2 hzΩ, hRz']; exact hpV
      · rintro ⟨z', hz'V, rfl⟩; exact ⟨stripRetract k z', hz'V, (hφ_R z').symm⟩
    rw [hpre]
    exact (isOpen_stripOmega k).isOpenEmbedding_subtypeVal.isOpenMap _
      (hV.preimage (continuous_stripRetract k))
  exact ⟨j, IsOpenEmbedding.of_continuous_injective_isOpenMap hj_cont hj_inj hj_open⟩

/-- No Hausdorff topological 2-manifold homeomorphic to `PolygonQuotient (crosscapWord k)` (`k ≥ 1`)
admits a homological orientation. -/
theorem not_nonempty_homologicalOrientation_of_homeomorph_crosscapWord
    {S E : Type} [TopologicalSpace S] [T2Space S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2) {k : ℕ} (hk : 1 ≤ k)
    (e : S ≃ₜ PolygonQuotient (crosscapWord k)) :
    ¬ Nonempty (TauCeti.HomologicalOrientation S E 2) := by
  obtain ⟨j, hj⟩ := exists_isOpenEmbedding_openMoebius_crosscapWord hk
  exact not_nonempty_homologicalOrientation_of_isOpenEmbedding_openMoebius hE
    (e.symm.isOpenEmbedding.comp hj)

end Homeomorph.MappingClassGroup
