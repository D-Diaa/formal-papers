module

public import PaperLib.Analysis.PDE.BenjaminOno.SolitonSobolev

/-!
# Soliton Moment Lifts, Nonlocal Profile Equation, and `H^{1/2}` Seminorm

This module constructs `H¹(ℝ)` lifts of the weighted and quadratic soliton profiles
`(x - a) Q_{a,c}(x)`, `Q_{a,c}(x)²`, and `(x - a) ∂_x Q_{a,c}(x)`, verifies the weak-derivative
identity `∂_x((x - a) Q_{a,c}) = Q_{a,c} + (x - a) ∂_x Q_{a,c}`, proves the exact nonlocal
Benjamin–Ono soliton equation `D Q_{a,c} = (1 / 2) Q_{a,c}² - c Q_{a,c}`, and computes
`|Q_{a,c}|_{H^{1/2}}² = 4π c²`.

## Main declarations

* `BenjaminOno.mulSubSolitonH1`, `BenjaminOno.solitonSqH1`, `BenjaminOno.mulDerivSolitonH1`:
  canonical `H¹(ℝ)` lifts of `(x - a) Q_{a,c}`, `Q_{a,c}²`, and `(x - a) ∂_x Q_{a,c}` (`0` for
  `c ≤ 0`), together with almost-everywhere value/derivative formulas and
  `BenjaminOno.h1DerivL_mulSubSolitonH1_eq`.
* `BenjaminOno.h1DerivL_wkpHilbertTransform`, `BenjaminOno.fracDerivOne1D_wkpHilbertTransform`,
  `BenjaminOno.wkpHilbert_wkpDeriv_solitonWkp_eq`, `BenjaminOno.h1ValueL_wkpDeriv1D_solitonWkp_ae`:
  commutation and profile identities on `H¹(ℝ)` and `W^{2,2}(ℝ)`.
* `BenjaminOno.fracDerivOne1D_solitonH1_ae`, `BenjaminOno.weak_solitonHalf_eq`,
  `BenjaminOno.fracSeminormSq_solitonHalf`: nonlocal profile equation
  `D Q_{a,c} = (1 / 2) Q_{a,c}² - c Q_{a,c}`, `H^{1/2}(ℝ)` weak variational form, and exact
  seminorm `|Q_{a,c}|_{H^{1/2}}² = 4π c²`.
-/

public section
noncomputable section

namespace BenjaminOno

open Filter MeasureTheory Set TauCeti TopologicalSpace
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

private lemma memLp_mulSub_scaledSoliton_two {c : ℝ} (hc : 0 < c) (a : ℝ) :
    MemLp (fun x : ℝ ↦ (x - a) * scaledSoliton a c x) 2 (volume : Measure ℝ) := by
  have hcont : Continuous (fun x : ℝ ↦ (x - a) * scaledSoliton a c x) :=
    (continuous_id.sub continuous_const).mul (contDiff_scaledSoliton a c).continuous
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hpt : (fun x : ℝ ↦ ‖(x - a) * scaledSoliton a c x‖ ^ 2) =
      fun x : ℝ ↦ 4 * c⁻¹ * scaledSoliton a c x - c⁻¹ ^ 2 * (scaledSoliton a c x) ^ 2 := by
    ext x; rw [Real.norm_eq_abs, sq_abs, mul_pow, scaledSoliton_apply, solitonProfile_apply]
    have hden : (1 : ℝ) + (c * (x - a)) ^ 2 ≠ 0 := by positivity
    field_simp [hden, hc.ne']; ring
  rw [hpt]
  have hInt1 : Integrable (scaledSoliton a c) volume := by
    simpa [scaledSoliton_def] using
      ((integrable_solitonProfile.comp_mul_left' hc.ne').comp_sub_right a).const_mul c
  have hInt2 : Integrable (fun x : ℝ ↦ (scaledSoliton a c x) ^ 2) volume := by
    refine ((memLp_two_iff_integrable_sq_norm
      (contDiff_scaledSoliton a c).continuous.aestronglyMeasurable).mp
      (memLp_scaledSoliton_two hc a)).congr (.of_forall fun x ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs]
  exact (hInt1.const_mul (4 * c⁻¹)).sub (hInt2.const_mul (c⁻¹ ^ 2))

private lemma deriv_mulSub_scaledSoliton {c : ℝ} (hc : c ≠ 0) (a x : ℝ) :
    deriv (fun y ↦ (y - a) * scaledSoliton a c y) x =
      (1 / (2 * c)) * (scaledSoliton a c x) ^ 2 - scaledSoliton a c x := by
  have hd := ((hasDerivAt_id' x).sub_const a).mul (hasDerivAt_scaledSoliton a c x)
  change HasDerivAt (fun y ↦ (y - a) * scaledSoliton a c y) _ x at hd
  rw [hd.deriv, one_mul]
  have hmul := mul_deriv_solitonProfile (c * (x - a))
  calc scaledSoliton a c x + (x - a) * (c ^ 2 * deriv solitonProfile (c * (x - a)))
      = scaledSoliton a c x + c * (c * (x - a) * deriv solitonProfile (c * (x - a))) := by ring
    _ = (1 / (2 * c)) * (scaledSoliton a c x) ^ 2 - scaledSoliton a c x := by
        rw [hmul, scaledSoliton_apply]; field_simp [hc]; ring

/-- `L²(ℝ)` membership of `(scaledSoliton a c)²` for `c > 0`. -/
theorem memLp_sq_scaledSoliton_two {c : ℝ} (hc : 0 < c) (a : ℝ) :
    MemLp (fun x : ℝ ↦ (scaledSoliton a c x) ^ 2) 2 (volume : Measure ℝ) := by
  have hcont : Continuous (fun x : ℝ ↦ (scaledSoliton a c x) ^ 2) :=
    (contDiff_scaledSoliton a c).continuous.pow 2
  refine (memLp_scaledSoliton_two hc a).const_mul (4 * c) |>.mono hcont.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg (by positivity)
    (scaledSoliton_pos hc a x).le), sq]
  have hle := abs_scaledSoliton_le a c x
  rw [abs_of_pos (scaledSoliton_pos hc a x), abs_of_pos hc] at hle
  exact mul_le_mul_of_nonneg_right hle (scaledSoliton_pos hc a x).le

private lemma memLp_deriv_sq_scaledSoliton_two {c : ℝ} (hc : 0 < c) (a : ℝ) :
    MemLp (deriv (fun x : ℝ ↦ (scaledSoliton a c x) ^ 2)) 2 (volume : Measure ℝ) := by
  have hd_eq : deriv (fun x : ℝ ↦ (scaledSoliton a c x) ^ 2) =
      fun x : ℝ ↦ 2 * scaledSoliton a c x * deriv (scaledSoliton a c) x := by
    ext x; exact ((hasDerivAt_scaledSoliton a c x).pow 2).deriv.trans (by
      rw [← (hasDerivAt_scaledSoliton a c x).deriv]; ring)
  rw [hd_eq]
  refine ((memLp_deriv_scaledSoliton_two hc a).const_mul (8 * c)).mono
    ((contDiff_scaledSoliton a c).continuous.const_mul 2 |>.mul
      ((contDiff_scaledSoliton a c).continuous_deriv (by simp))).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos (by positivity : (0 : ℝ) < 8 * c)]
  have hle := abs_scaledSoliton_le a c x
  rw [abs_of_pos hc] at hle
  nlinarith [abs_nonneg (deriv (scaledSoliton a c) x)]

/-- Canonical `H¹(ℝ)` lift of `x ↦ (x - a) Q_{a,c}(x)` for `c > 0` (and `0` if `c ≤ 0`). -/
def mulSubSolitonH1 (a c : ℝ) : W1p (volume : Measure ℝ) ⊤ 2 :=
  if hc : 0 < c then
    h1OfContDiff1
      (((contDiff_id.sub contDiff_const).mul (contDiff_scaledSoliton a c)).of_le (by simp))
      (memLp_mulSub_scaledSoliton_two hc a)
      (by
        have heq : deriv (fun x ↦ (id x - a) * scaledSoliton a c x) =
            fun x ↦ (1 / (2 * c)) * (scaledSoliton a c x) ^ 2 - scaledSoliton a c x :=
          funext (deriv_mulSub_scaledSoliton hc.ne' a)
        rw [heq]
        exact ((memLp_sq_scaledSoliton_two hc a).const_mul _).sub (memLp_scaledSoliton_two hc a))
  else 0

/-- Canonical `H¹(ℝ)` lift of `x ↦ Q_{a,c}(x)²` for `c > 0` (and `0` if `c ≤ 0`). -/
def solitonSqH1 (a c : ℝ) : W1p (volume : Measure ℝ) ⊤ 2 :=
  if hc : 0 < c then
    h1OfContDiff1 (((contDiff_scaledSoliton a c).pow 2).of_le (by simp))
      (memLp_sq_scaledSoliton_two hc a) (memLp_deriv_sq_scaledSoliton_two hc a)
  else 0

/-- Canonical `H¹(ℝ)` lift of `x ↦ (x - a) ∂_x Q_{a,c}(x)` for `c > 0` (and `0` if `c ≤ 0`). -/
def mulDerivSolitonH1 (a c : ℝ) : W1p (volume : Measure ℝ) ⊤ 2 :=
  if 0 < c then (1 / (2 * c)) • solitonSqH1 a c - (2 : ℝ) • solitonH1 a c else 0

/-- Expansion `mulDerivSolitonH1 a c = (1 / (2 c)) • solitonSqH1 a c - 2 • solitonH1 a c`
for `c > 0`. -/
theorem mulDerivSolitonH1_of_pos {c : ℝ} (hc : 0 < c) (a : ℝ) :
    mulDerivSolitonH1 a c = (1 / (2 * c)) • solitonSqH1 a c - (2 : ℝ) • solitonH1 a c := by
  simp only [mulDerivSolitonH1, ite_eq_left hc]

@[simp]
theorem mulSubSolitonH1_of_nonpos {c : ℝ} (hc : c ≤ 0) (a : ℝ) :
    mulSubSolitonH1 a c = 0 := by
  simp [mulSubSolitonH1, not_lt.mpr hc]

@[simp]
theorem solitonSqH1_of_nonpos {c : ℝ} (hc : c ≤ 0) (a : ℝ) :
    solitonSqH1 a c = 0 := by
  simp [solitonSqH1, not_lt.mpr hc]

@[simp]
theorem mulDerivSolitonH1_of_nonpos {c : ℝ} (hc : c ≤ 0) (a : ℝ) :
    mulDerivSolitonH1 a c = 0 := by
  simp [mulDerivSolitonH1, not_lt.mpr hc]

/-- Almost-everywhere value representative of `mulSubSolitonH1`. -/
theorem h1ValueL_mulSubSolitonH1_ae {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (h1ValueL (mulSubSolitonH1 a c) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ (x - a) * scaledSoliton a c x := by
  simp only [mulSubSolitonH1, dite_eq_left hc]
  exact h1ValueL_h1OfContDiff1_ae _ _ _

/-- Almost-everywhere weak-derivative representative of `mulSubSolitonH1`. -/
theorem h1DerivL_mulSubSolitonH1_ae {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (h1DerivL (mulSubSolitonH1 a c) : ℝ → ℝ) =ᵐ[volume]
      deriv (fun x ↦ (x - a) * scaledSoliton a c x) := by
  simp only [mulSubSolitonH1, dite_eq_left hc]
  exact h1DerivL_h1OfContDiff1_ae _ _ _

/-- Almost-everywhere value representative of `solitonSqH1`. -/
theorem h1ValueL_solitonSqH1_ae {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (h1ValueL (solitonSqH1 a c) : ℝ → ℝ) =ᵐ[volume] fun x ↦ (scaledSoliton a c x) ^ 2 := by
  simp only [solitonSqH1, dite_eq_left hc]
  exact h1ValueL_h1OfContDiff1_ae _ _ _

/-- Almost-everywhere weak-derivative representative of `solitonSqH1`. -/
theorem h1DerivL_solitonSqH1_ae {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (h1DerivL (solitonSqH1 a c) : ℝ → ℝ) =ᵐ[volume]
      deriv (fun x ↦ (scaledSoliton a c x) ^ 2) := by
  simp only [solitonSqH1, dite_eq_left hc]
  exact h1DerivL_h1OfContDiff1_ae _ _ _

/-- Almost-everywhere value representative `(x - a) ∂_x Q_{a,c}(x)` of `mulDerivSolitonH1`. -/
theorem h1ValueL_mulDerivSolitonH1_ae {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (h1ValueL (mulDerivSolitonH1 a c) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ (x - a) * deriv (scaledSoliton a c) x := by
  simp only [mulDerivSolitonH1, ite_eq_left hc, map_sub, map_smul]
  filter_upwards [Lp.coeFn_sub ((1 / (2 * c)) • h1ValueL (solitonSqH1 a c))
      ((2 : ℝ) • h1ValueL (solitonH1 a c)),
    Lp.coeFn_smul (1 / (2 * c)) (h1ValueL (solitonSqH1 a c)),
    Lp.coeFn_smul (2 : ℝ) (h1ValueL (solitonH1 a c)),
    h1ValueL_solitonSqH1_ae hc a, h1ValueL_solitonH1_ae hc a] with x hsub h1 h2 hsq hsol
  rw [hsub, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, hsq, hsol, smul_eq_mul,
    smul_eq_mul, (hasDerivAt_scaledSoliton a c x).deriv]
  have hmul := mul_deriv_solitonProfile (c * (x - a))
  calc 1 / (2 * c) * scaledSoliton a c x ^ 2 - 2 * scaledSoliton a c x
      = c * ((1 / 2 : ℝ) * (solitonProfile (c * (x - a))) ^ 2 -
          2 * solitonProfile (c * (x - a))) := by
        rw [scaledSoliton_apply]; field_simp [hc.ne']
    _ = (x - a) * (c ^ 2 * deriv solitonProfile (c * (x - a))) := by rw [← hmul]; ring

/-- Weak-derivative bridge `∂_x((x - a) Q_{a,c}) = Q_{a,c} + (x - a) ∂_x Q_{a,c}` in `L²(ℝ)`. -/
theorem h1DerivL_mulSubSolitonH1_eq {c : ℝ} (hc : 0 < c) (a : ℝ) :
    h1DerivL (mulSubSolitonH1 a c) = h1ValueL (solitonH1 a c + mulDerivSolitonH1 a c) := by
  apply Lp.ext
  rw [map_add]
  filter_upwards [h1DerivL_mulSubSolitonH1_ae hc a,
    Lp.coeFn_add (h1ValueL (solitonH1 a c)) (h1ValueL (mulDerivSolitonH1 a c)),
    h1ValueL_solitonH1_ae hc a, h1ValueL_mulDerivSolitonH1_ae hc a] with x hd hadd hsol hmul
  rw [hd, hadd, Pi.add_apply, hsol, hmul]
  have hprod := ((hasDerivAt_id' x).sub_const a).mul (hasDerivAt_scaledSoliton a c x)
  change HasDerivAt (fun y ↦ (y - a) * scaledSoliton a c y) _ x at hprod
  rw [hprod.deriv, (hasDerivAt_scaledSoliton a c x).deriv]; ring

private lemma h1DerivL_eq_wkpValue_wkpDeriv (u : W1p (volume : Measure ℝ) ⊤ 2) :
    let w : Wkp (volume : Measure ℝ) ⊤ 2 1 := u
    h1DerivL u = wkpValue1D 0 (wkpDeriv1D 0 w) := by
  intro w
  exact Lp.ext (.of_forall fun x ↦ by
    rw [coeFn_h1DerivL, coeFn_wkpValue1D 0 (wkpDeriv1D 0 w), value_wkpDeriv1D 0 w,
      Wkp.firstOrder_zero])

/-- Commutation `∂_x (H u) = D u` for `u ∈ H¹(ℝ)`. -/
theorem h1DerivL_wkpHilbertTransform (u : W1p (volume : Measure ℝ) ⊤ 2) :
    h1DerivL (wkpHilbertTransform 1 u) = fracDerivOne1D u := by
  let w : Wkp (volume : Measure ℝ) ⊤ 2 1 := u
  let hw : W1p (volume : Measure ℝ) ⊤ 2 := wkpHilbertTransform 1 w
  change h1DerivL hw = fracDerivOne1D u
  rw [h1DerivL_eq_wkpValue_wkpDeriv hw]
  change wkpValue1D 0 (wkpDeriv1D 0 (wkpHilbertTransform 1 w)) = fracDerivOne1D u
  rw [wkpDeriv1D_wkpHilbertTransform 0 w, wkpValue1D_wkpHilbertTransform,
    ← h1DerivL_eq_wkpValue_wkpDeriv u, fracDerivOne1D_apply]

/-- Involution relation `D (H u) = -∂_x u` for `u ∈ H¹(ℝ)`. -/
theorem fracDerivOne1D_wkpHilbertTransform (u : W1p (volume : Measure ℝ) ⊤ 2) :
    fracDerivOne1D (wkpHilbertTransform 1 u) = -h1DerivL u := by
  let w : Wkp (volume : Measure ℝ) ⊤ 2 1 := u
  let hw : W1p (volume : Measure ℝ) ⊤ 2 := wkpHilbertTransform 1 w
  change fracDerivOne1D hw = -h1DerivL u
  rw [fracDerivOne1D_apply hw,
    show h1DerivL hw = fracDerivOne1D u from h1DerivL_wkpHilbertTransform u,
    fracDerivOne1D_apply u, realHilbertTransform_realHilbertTransform]

/-- Nonlocal Benjamin–Ono soliton profile equation
`(D Q_{a,c})(x) = (1 / 2) Q_{a,c}(x)² - c Q_{a,c}(x)` almost everywhere on `ℝ` for `c > 0`. -/
theorem fracDerivOne1D_solitonH1_ae {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (MeasureTheory.fracDerivOne1D (solitonH1 a c) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ (1 / 2 : ℝ) * (scaledSoliton a c x) ^ 2 - c * scaledSoliton a c x := by
  rw [← h1DerivL_wkpHilbertTransform]
  let g : ℝ → ℝ := fun x ↦ 4 * c ^ 2 * (x - a) / (1 + (c * (x - a)) ^ 2)
  have hg_smooth : ContDiff ℝ 1 g := by
    have hnum : ContDiff ℝ 1 (fun x : ℝ ↦ 4 * c ^ 2 * (x - a)) :=
      contDiff_const.mul (contDiff_id.sub contDiff_const)
    have hden : ContDiff ℝ 1 (fun x : ℝ ↦ 1 + (c * (x - a)) ^ 2) :=
      contDiff_const.add ((contDiff_const.mul (contDiff_id.sub contDiff_const)).pow 2)
    exact hnum.div hden fun x ↦ by positivity
  let w : Wkp (volume : Measure ℝ) ⊤ 2 1 := solitonH1 a c
  let hw : W1p (volume : Measure ℝ) ⊤ 2 := wkpHilbertTransform 1 w
  have hval : (h1ValueL hw : ℝ → ℝ) =ᵐ[volume] g := by
    rw [h1ValueL_eq_wkpValue1D_one hw]
    change (wkpValue1D 1 (wkpHilbertTransform 1 w) : ℝ → ℝ) =ᵐ[volume] g
    rw [wkpValue1D_wkpHilbertTransform 1 w, ← h1ValueL_eq_wkpValue1D_one (solitonH1 a c),
      ← solitonL2_def]
    exact realHilbertTransform_solitonL2_ae hc a
  have hg0 : MemLp g 2 (volume : Measure ℝ) :=
    (Lp.memLp (h1ValueL hw)).ae_eq hval
  have hg_deriv : ∀ x : ℝ, deriv g x =
      (1 / 2 : ℝ) * (scaledSoliton a c x) ^ 2 - c * scaledSoliton a c x := fun x ↦ by
    have hin : HasDerivAt (fun y : ℝ ↦ 1 + (c * (y - a)) ^ 2) (2 * c ^ 2 * (x - a)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ c * (y - a)) c x := by
        simpa using ((hasDerivAt_id' x).sub_const a).const_mul c
      convert (hasDerivAt_const x (1 : ℝ)).add (h1.pow 2) using 1; ring
    have hnum : HasDerivAt (fun y : ℝ ↦ 4 * c ^ 2 * (y - a)) (4 * c ^ 2) x := by
      simpa using ((hasDerivAt_id' x).sub_const a).const_mul (4 * c ^ 2)
    have hdiv := hnum.div hin (by positivity)
    change HasDerivAt g _ x at hdiv
    rw [hdiv.deriv, scaledSoliton_apply, solitonProfile_apply]
    have hden : (1 : ℝ) + (c * (x - a)) ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hg1 : MemLp (deriv g) 2 (volume : Measure ℝ) := by
    rw [funext hg_deriv]
    exact ((memLp_sq_scaledSoliton_two hc a).const_mul _).sub
      ((memLp_scaledSoliton_two hc a).const_mul c)
  exact (h1DerivL_ae_of_contDiff hg_smooth hg0 hg1 hval).mono fun x hx ↦ hx.trans (hg_deriv x)

/-- Weak variational form of the soliton profile equation on `H^{1/2}(ℝ)` for `c > 0`:
`c ⟪Q_{a,c}, v⟫_{L²} + B_{1/2}(Q_{a,c}, v) = (1 / 2) ∫ Q_{a,c}² v`. -/
theorem weak_solitonHalf_eq {c : ℝ} (hc : 0 < c) (a : ℝ) (v : RealFracSobolev ℝ (1 / 2)) :
    c * inner ℝ (solitonHalf a c).toLp v.toLp + (solitonHalf a c).fracDirichletForm v =
      (1 / 2 : ℝ) * ∫ x : ℝ, (scaledSoliton a c x) ^ 2 * v.toLp x := by
  rw [RealFracSobolev.fracDirichletForm_symm, solitonHalf_def,
    ← inner_toLp_fracDerivOne1D v (solitonH1 a c), ← solitonHalf_def, toLp_solitonHalf,
    show inner ℝ v.toLp (fracDerivOne1D (solitonH1 a c)) =
      inner ℝ (fracDerivOne1D (solitonH1 a c)) v.toLp from real_inner_comm _ _,
    ← real_inner_smul_left, ← inner_add_left, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (c • solitonL2 a c) (fracDerivOne1D (solitonH1 a c)),
    Lp.coeFn_smul c (solitonL2 a c), solitonL2_ae hc a,
    fracDerivOne1D_solitonH1_ae hc a] with x hadd hsmul hsol hfrac
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hsol, hfrac, smul_eq_mul, RCLike.inner_apply,
    conj_trivial]
  ring

/-- Exact `H^{1/2}(ℝ)` squared seminorm `|Q_{a,c}|_{H^{1/2}}² = 4π c²` for `c > 0`. -/
theorem fracSeminormSq_solitonHalf {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (solitonHalf a c).fracSeminormSq = 4 * Real.pi * c ^ 2 := by
  have hw := weak_solitonHalf_eq hc a (solitonHalf a c)
  rw [RealFracSobolev.fracSeminormSq_def]
  have hinner : inner ℝ (solitonHalf a c).toLp (solitonHalf a c).toLp = 8 * Real.pi * c := by
    rw [toLp_solitonHalf, L2.inner_def, ← integral_scaledSoliton_sq hc a]
    refine integral_congr_ae ?_
    filter_upwards [solitonL2_ae hc a] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hcube : ∫ x : ℝ, (scaledSoliton a c x) ^ 2 * (solitonHalf a c).toLp x =
      24 * Real.pi * c ^ 2 := by
    rw [toLp_solitonHalf, ← integral_scaledSoliton_cube hc a]
    refine integral_congr_ae ?_
    filter_upwards [solitonL2_ae hc a] with x hx
    rw [hx]; ring
  rw [hinner, hcube] at hw
  linarith

/-- Hilbert transform of `∂_x Q_{a,c}` inside `H¹(ℝ)` equals `(1 / 2) Q_{a,c}² - c Q_{a,c}`. -/
theorem wkpHilbert_wkpDeriv_solitonWkp_eq {c : ℝ} (hc : 0 < c) (a : ℝ) :
    wkpHilbertTransform 1 (wkpDeriv1D 1 (solitonWkp 2 a c)) =
      (1 / 2 : ℝ) • solitonSqH1 a c - c • solitonH1 a c := by
  let d : Wkp (volume : Measure ℝ) ⊤ 2 1 := wkpDeriv1D 1 (solitonWkp 2 a c)
  let hd : W1p (volume : Measure ℝ) ⊤ 2 := wkpHilbertTransform 1 d
  change hd = (1 / 2 : ℝ) • solitonSqH1 a c - c • solitonH1 a c
  apply h1ValueL_injective
  have hL : h1ValueL hd = fracDerivOne1D (solitonH1 a c) := by
    rw [h1ValueL_eq_wkpValue1D_one hd]
    change wkpValue1D 1 (wkpHilbertTransform 1 d) = fracDerivOne1D (solitonH1 a c)
    rw [wkpValue1D_wkpHilbertTransform 1 d, fracDerivOne1D_apply, ← firstOrder_solitonWkp 1 a c]
    congr 1
    exact Lp.ext (.of_forall fun x ↦ by
      rw [coeFn_wkpValue1D 1 d, value_wkpDeriv1D 1, coeFn_h1DerivL])
  rw [hL, map_sub, map_smul, map_smul]
  apply Lp.ext
  filter_upwards [fracDerivOne1D_solitonH1_ae hc a,
    Lp.coeFn_sub ((1 / 2 : ℝ) • h1ValueL (solitonSqH1 a c)) (c • h1ValueL (solitonH1 a c)),
    Lp.coeFn_smul (1 / 2 : ℝ) (h1ValueL (solitonSqH1 a c)),
    Lp.coeFn_smul c (h1ValueL (solitonH1 a c)),
    h1ValueL_solitonSqH1_ae hc a, h1ValueL_solitonH1_ae hc a] with x hfrac hsub h1 h2 hsq hsol
  rw [hfrac, hsub, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, hsq, hsol, smul_eq_mul,
    smul_eq_mul]

/-- Almost-everywhere value representative `∂_x Q_{a,c}` of `wkpDeriv1D 1 (solitonWkp 2 a c)`. -/
theorem h1ValueL_wkpDeriv1D_solitonWkp_ae {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (h1ValueL (wkpDeriv1D 1 (solitonWkp 2 a c)) : ℝ → ℝ) =ᵐ[volume] deriv (scaledSoliton a c) := by
  let d : Wkp (volume : Measure ℝ) ⊤ 2 1 := wkpDeriv1D 1 (solitonWkp 2 a c)
  let d' : W1p (volume : Measure ℝ) ⊤ 2 := d
  have heq : h1ValueL d' = h1DerivL (solitonH1 a c) := by
    rw [← firstOrder_solitonWkp 1 a c]
    exact Lp.ext (.of_forall fun x ↦ by
      rw [coeFn_h1ValueL d', coeFn_h1DerivL]
      change W1p.value d x = W1p.gradient (Wkp.firstOrder 1 (solitonWkp 2 a c)) x
      rw [← Wkp.value_one d, value_wkpDeriv1D 1])
  exact heq ▸ h1DerivL_solitonH1_ae hc a

end BenjaminOno
