module

public import PaperLib.Analysis.PDE.BenjaminOno.SolitonTransforms

/-!
# Linearized Benjamin–Ono Operator `L_{a,c} = c I + D - Q_{a,c}` and Exact Eigenfunctions

This module defines the linearized Benjamin–Ono operator `L_{a,c} = c I + D - Q_{a,c}` on `H¹(ℝ)`,
its symmetric bilinear form `B_{a,c}` on `H^{1/2}(ℝ)`, its action on the translation and scaling
generators `∂_x Q_{a,c}` and `Q_{a,c} + (x - a) ∂_x Q_{a,c}`, and the four explicit nonzero `H¹(ℝ)`
eigenfunctions of `L_{0,1}` at eigenvalues `-(1 + √5)/2`, `0`, `(-1 + √5)/2`, and `1`.

## Main declarations

* `BenjaminOno.linearizedOp`, `BenjaminOno.linearizedForm`,
  `BenjaminOno.inner_linearizedOp_eq_linearizedForm`: bounded operator `H¹(ℝ) →L[ℝ] L²(ℝ)` and
  its `H^{1/2}(ℝ)` energy form.
* `BenjaminOno.linearizedOp_wkpDeriv1D_solitonWkp`, `BenjaminOno.linearizedOp_solitonH1`,
  `BenjaminOno.linearizedOp_solitonSqH1`, `BenjaminOno.linearizedOp_add_mulDerivSolitonH1`: exact
  actions `L_{a,c}(∂_x Q_{a,c}) = 0`, `L_{a,c}(Q_{a,c}) = -(1 / 2) Q_{a,c}²`,
  `L_{a,c}(Q_{a,c}²) = -2 c² Q_{a,c} - c Q_{a,c}²`, and
  `L_{a,c}(Q_{a,c} + (x - a) ∂_x Q_{a,c}) = -c Q_{a,c}`.
* `BenjaminOno.eigvalNeg`, `BenjaminOno.eigfunNeg`, `BenjaminOno.eigvalZero`,
  `BenjaminOno.eigfunZero`, `BenjaminOno.eigvalPos`, `BenjaminOno.eigfunPos`,
  `BenjaminOno.eigvalOne`, `BenjaminOno.eigfunOne`: explicit nonzero `H¹(ℝ)` eigenfunctions of
  `L_{0,1}` with eigenvalues `-(1 + √5)/2 < 0`, `0`, `(-1 + √5)/2 ∈ (0, 1)`, and `1`.
-/

public section
noncomputable section

namespace BenjaminOno

open Filter MeasureTheory Set TauCeti TopologicalSpace
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

/-- Uniform `L^∞(ℝ)` membership of `scaledSoliton a c`. -/
theorem memLp_scaledSoliton_top (a c : ℝ) :
    MemLp (scaledSoliton a c) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound (contDiff_scaledSoliton a c).continuous.aestronglyMeasurable (4 * |c|)
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_scaledSoliton_le a c x)

/-- The linearized Benjamin–Ono operator `L_{a,c} = c I + D - Q_{a,c} : H¹(ℝ) →L[ℝ] L²(ℝ)`. -/
def linearizedOp (a c : ℝ) :
    W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  c • h1ValueL + fracDerivOne1D -
    (lpInftyMulL2 ((memLp_scaledSoliton_top a c).toLp (scaledSoliton a c))).comp h1ValueL

/-- Pointwise operator application of `BenjaminOno.linearizedOp`. -/
theorem linearizedOp_apply (a c : ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) :
    linearizedOp a c u = c • h1ValueL u + fracDerivOne1D u -
      lpInftyMulL2 ((memLp_scaledSoliton_top a c).toLp (scaledSoliton a c)) (h1ValueL u) := by
  rfl

/-- Almost-everywhere formula `(L_{a,c} u)(x) = c u(x) + (D u)(x) - Q_{a,c}(x) u(x)`. -/
theorem linearizedOp_ae (a c : ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (linearizedOp a c u : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ c * h1ValueL u x + fracDerivOne1D u x - scaledSoliton a c x * h1ValueL u x := by
  rw [linearizedOp_apply]
  let qLp := (memLp_scaledSoliton_top a c).toLp (scaledSoliton a c)
  filter_upwards [Lp.coeFn_sub (c • h1ValueL u + fracDerivOne1D u)
      (lpInftyMulL2 qLp (h1ValueL u)),
    Lp.coeFn_add (c • h1ValueL u) (fracDerivOne1D u),
    Lp.coeFn_smul c (h1ValueL u),
    lpInftyMulL2_ae qLp (h1ValueL u),
    (memLp_scaledSoliton_top a c).coeFn_toLp] with x hsub hadd hsmul hmul htop
  rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hmul, htop]

/-- Integrability of `x ↦ Q_{a,c}(x) f(x) g(x)` for all `f, g ∈ L²(ℝ)`. -/
theorem integrable_scaledSoliton_mul_lp (a c : ℝ) (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ scaledSoliton a c x * f x * g x) volume := by
  have hfg : Integrable (fun x : ℝ ↦ f x * g x) volume :=
    (L2.integrable_inner (𝕜 := ℝ) f g).congr (.of_forall fun x ↦ by
      simp [RCLike.inner_apply, mul_comm])
  have hmul : Integrable (fun x : ℝ ↦ scaledSoliton a c x * (f x * g x)) volume :=
    hfg.bdd_mul (c := 4 * |c|) (contDiff_scaledSoliton a c).continuous.aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_scaledSoliton_le a c x)
  exact hmul.congr (.of_forall fun x ↦ by dsimp only; ring)

/-- Symmetric bilinear form on `H^{1/2}(ℝ)` associated with `L_{a,c}`:
`B_{a,c}(u, v) = c ⟪u, v⟫_{L²} + B_{1/2}(u, v) - ∫ Q_{a,c} u v`. -/
def linearizedForm (a c : ℝ) (u v : RealFracSobolev ℝ (1 / 2)) : ℝ :=
  c * inner ℝ u.toLp v.toLp + u.fracDirichletForm v -
    ∫ x : ℝ, scaledSoliton a c x * u.toLp x * v.toLp x

/-- Definitional equation for `BenjaminOno.linearizedForm`. -/
theorem linearizedForm_def (a c : ℝ) (u v : RealFracSobolev ℝ (1 / 2)) :
    linearizedForm a c u v = c * inner ℝ u.toLp v.toLp + u.fracDirichletForm v -
      ∫ x : ℝ, scaledSoliton a c x * u.toLp x * v.toLp x := by rfl

/-- Symmetry `B_{a,c}(u, v) = B_{a,c}(v, u)` of `linearizedForm`. -/
theorem linearizedForm_symm (a c : ℝ) (u v : RealFracSobolev ℝ (1 / 2)) :
    linearizedForm a c u v = linearizedForm a c v u := by
  rw [linearizedForm_def, linearizedForm_def, real_inner_comm u.toLp,
    RealFracSobolev.fracDirichletForm_symm]
  congr 1; exact integral_congr_ae (.of_forall fun x ↦ by ring)

@[simp]
theorem linearizedForm_zero_left (a c : ℝ) (v : RealFracSobolev ℝ (1 / 2)) :
    linearizedForm a c 0 v = 0 := by
  rw [linearizedForm_def, RealFracSobolev.toLp_zero, inner_zero_left, mul_zero,
    RealFracSobolev.fracDirichletForm_zero_left, add_zero, zero_sub, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
  rw [hx, Pi.zero_apply, mul_zero, zero_mul]

@[simp]
theorem linearizedForm_zero_right (a c : ℝ) (u : RealFracSobolev ℝ (1 / 2)) :
    linearizedForm a c u 0 = 0 := by
  rw [linearizedForm_symm, linearizedForm_zero_left]

/-- Exact pairing bridge `⟪L_{a,c} u, v⟫_{L²} = B_{a,c}(u, v)` for `u, v ∈ H¹(ℝ)`. -/
theorem inner_linearizedOp_eq_linearizedForm (a c : ℝ)
    (u v : W1p (volume : Measure ℝ) ⊤ 2) :
    inner ℝ (linearizedOp a c u) (h1ValueL v) =
      linearizedForm a c (W1p.toRealFracSobolev (by norm_num) (by norm_num) u)
        (W1p.toRealFracSobolev (by norm_num) (by norm_num) v) := by
  set uHalf := W1p.toRealFracSobolev (s := (1 / 2 : ℝ)) (by norm_num) (by norm_num) u
  set vHalf := W1p.toRealFracSobolev (s := (1 / 2 : ℝ)) (by norm_num) (by norm_num) v
  have hu : h1ValueL u = uHalf.toLp :=
    Lp.ext (.of_forall fun x ↦ (coeFn_h1ValueL u x).trans
      (W1p.toLp_toRealFracSobolev_apply (by norm_num) (by norm_num) u x).symm)
  have hv : h1ValueL v = vHalf.toLp :=
    Lp.ext (.of_forall fun x ↦ (coeFn_h1ValueL v x).trans
      (W1p.toLp_toRealFracSobolev_apply (by norm_num) (by norm_num) v x).symm)
  rw [linearizedOp_apply, inner_sub_left, inner_add_left, real_inner_smul_left,
    show inner ℝ (fracDerivOne1D u) (h1ValueL v) = inner ℝ (h1ValueL v) (fracDerivOne1D u)
      from real_inner_comm _ _,
    hv, inner_toLp_fracDerivOne1D vHalf u,
    RealFracSobolev.fracDirichletForm_symm vHalf uHalf, hu, linearizedForm_def]
  congr 1
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  let qLp := (memLp_scaledSoliton_top a c).toLp (scaledSoliton a c)
  filter_upwards [lpInftyMulL2_ae qLp uHalf.toLp,
    (memLp_scaledSoliton_top a c).coeFn_toLp] with x hmul htop
  rw [hmul, htop, RCLike.inner_apply, conj_trivial]; ring

/-- Translation kernel identity `L_{a,c}(∂_x Q_{a,c}) = 0` for `c > 0`. -/
theorem linearizedOp_wkpDeriv1D_solitonWkp {c : ℝ} (hc : 0 < c) (a : ℝ) :
    linearizedOp a c (wkpDeriv1D 1 (solitonWkp 2 a c)) = 0 := by
  let d : Wkp (volume : Measure ℝ) ⊤ 2 1 := wkpDeriv1D 1 (solitonWkp 2 a c)
  let d' : W1p (volume : Measure ℝ) ⊤ 2 := d
  change linearizedOp a c d' = 0
  have hfrac : fracDerivOne1D d' =
      (1 / 2 : ℝ) • h1DerivL (solitonSqH1 a c) - c • h1DerivL (solitonH1 a c) := by
    have h1 : h1DerivL (wkpHilbertTransform 1 d) = fracDerivOne1D d' :=
      h1DerivL_wkpHilbertTransform d'
    rw [← h1, show wkpHilbertTransform 1 d =
        (1 / 2 : ℝ) • solitonSqH1 a c - c • solitonH1 a c from
        wkpHilbert_wkpDeriv_solitonWkp_eq hc a,
      map_sub, map_smul, map_smul]
  have hval_ae : (h1ValueL d' : ℝ → ℝ) =ᵐ[volume] deriv (scaledSoliton a c) :=
    h1ValueL_wkpDeriv1D_solitonWkp_ae hc a
  apply Lp.ext
  filter_upwards [linearizedOp_ae a c d', hval_ae,
    EventuallyEq.of_eq (congrArg (fun u : Lp ℝ 2 volume ↦ (u : ℝ → ℝ)) hfrac),
    Lp.coeFn_sub ((1 / 2 : ℝ) • h1DerivL (solitonSqH1 a c)) (c • h1DerivL (solitonH1 a c)),
    Lp.coeFn_smul (1 / 2 : ℝ) (h1DerivL (solitonSqH1 a c)),
    Lp.coeFn_smul c (h1DerivL (solitonH1 a c)),
    h1DerivL_solitonSqH1_ae hc a, h1DerivL_solitonH1_ae hc a,
    Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hop hval hf hsub h1 h2 hsq hsol h0
  rw [hop, hval, hf, hsub, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, hsq, hsol,
    smul_eq_mul, smul_eq_mul, h0, Pi.zero_apply]
  have hd_sq : deriv (fun y ↦ (scaledSoliton a c y) ^ 2) x =
      2 * scaledSoliton a c x * deriv (scaledSoliton a c) x :=
    ((hasDerivAt_scaledSoliton a c x).pow 2).deriv.trans (by
      rw [← (hasDerivAt_scaledSoliton a c x).deriv]; ring)
  rw [hd_sq]; ring

/-- Translation kernel identity `L_{0,1}(Q') = 0`. -/
theorem linearizedOp_zero_one_wkpDeriv1D_solitonWkp :
    linearizedOp 0 1 (wkpDeriv1D 1 (solitonWkp 2 0 1)) = 0 :=
  linearizedOp_wkpDeriv1D_solitonWkp one_pos 0

/-- Action of `L_{a,c}` on `Q_{a,c}`: `L_{a,c}(Q_{a,c}) = -(1 / 2) Q_{a,c}²` for `c > 0`. -/
theorem linearizedOp_solitonH1 {c : ℝ} (hc : 0 < c) (a : ℝ) :
    linearizedOp a c (solitonH1 a c) = -(1 / 2 : ℝ) • h1ValueL (solitonSqH1 a c) := by
  apply Lp.ext
  filter_upwards [linearizedOp_ae a c (solitonH1 a c), h1ValueL_solitonH1_ae hc a,
    fracDerivOne1D_solitonH1_ae hc a,
    Lp.coeFn_smul (-(1 / 2 : ℝ)) (h1ValueL (solitonSqH1 a c)),
    h1ValueL_solitonSqH1_ae hc a] with x hop hsol hfrac hsmul hsq
  rw [hop, hsol, hfrac, hsmul, Pi.smul_apply, hsq, smul_eq_mul]; ring

/-- Action of `L_{0,1}` on `Q`: `L_{0,1}(Q) = -(1 / 2) Q²`. -/
theorem linearizedOp_zero_one_solitonH1 :
    linearizedOp 0 1 (solitonH1 0 1) = -(1 / 2 : ℝ) • h1ValueL (solitonSqH1 0 1) :=
  linearizedOp_solitonH1 one_pos 0

private lemma deriv_deriv_scaledSoliton {c : ℝ} (_hc : 0 < c) (a x : ℝ) :
    deriv (deriv (scaledSoliton a c)) x =
      (3 / 2 : ℝ) * c * (scaledSoliton a c x) ^ 2 -
        (1 / 2 : ℝ) * (scaledSoliton a c x) ^ 3 := by
  have hd1 : deriv (scaledSoliton a c) =
      fun y : ℝ ↦ -8 * c ^ 3 * (y - a) / (1 + (c * (y - a)) ^ 2) ^ 2 := by
    ext y; rw [(hasDerivAt_scaledSoliton a c y).deriv, deriv_solitonProfile]; ring
  rw [hd1]
  have hnum : HasDerivAt (fun y : ℝ ↦ -8 * c ^ 3 * (y - a)) (-8 * c ^ 3) x := by
    convert ((hasDerivAt_id' x).sub_const a).const_mul (-8 * c ^ 3) using 1; ring
  have hbase : HasDerivAt (fun y : ℝ ↦ 1 + (c * (y - a)) ^ 2) (2 * c ^ 2 * (x - a)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ c * (y - a)) c x := by
      simpa using ((hasDerivAt_id' x).sub_const a).const_mul c
    convert (hasDerivAt_const x (1 : ℝ)).add (h1.pow 2) using 1; ring
  have hden : HasDerivAt (fun y : ℝ ↦ (1 + (c * (y - a)) ^ 2) ^ 2)
      (2 * (1 + (c * (x - a)) ^ 2) ^ (2 - 1) * (2 * c ^ 2 * (x - a))) x :=
    hbase.pow 2
  have hdiv := hnum.fun_div hden (by positivity)
  rw [hdiv.deriv, scaledSoliton_apply, solitonProfile_apply]
  have hpos : (1 : ℝ) + (c * (x - a)) ^ 2 ≠ 0 := by positivity
  field_simp [hpos]; ring

private lemma fracDerivOne1D_solitonSqH1_ae {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (fracDerivOne1D (solitonSqH1 a c) : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦
      (scaledSoliton a c x) ^ 3 - 2 * c * (scaledSoliton a c x) ^ 2 -
        2 * c ^ 2 * scaledSoliton a c x := by
  let d : Wkp (volume : Measure ℝ) ⊤ 2 1 := wkpDeriv1D 1 (solitonWkp 2 a c)
  let hd : W1p (volume : Measure ℝ) ⊤ 2 := wkpHilbertTransform 1 d
  have hdecomp : solitonSqH1 a c = (2 * c) • solitonH1 a c + (2 : ℝ) • hd := by
    have hw : hd = (1 / 2 : ℝ) • solitonSqH1 a c - c • solitonH1 a c :=
      wkpHilbert_wkpDeriv_solitonWkp_eq hc a
    rw [hw]; module
  have hmap : fracDerivOne1D (solitonSqH1 a c) =
      (2 * c) • fracDerivOne1D (solitonH1 a c) - (2 : ℝ) • h1DerivL d := by
    have h1 : fracDerivOne1D hd = -h1DerivL d := fracDerivOne1D_wkpHilbertTransform d
    rw [hdecomp, map_add, map_smul, map_smul, h1, smul_neg, sub_eq_add_neg]
  have hd2_mem : MemLp (deriv (deriv (scaledSoliton a c))) 2 (volume : Measure ℝ) := by
    rw [funext (deriv_deriv_scaledSoliton hc a)]
    have hcube : MemLp (fun x : ℝ ↦ (scaledSoliton a c x) ^ 3) 2 (volume : Measure ℝ) := by
      refine ((memLp_sq_scaledSoliton_two hc a).const_mul (4 * c)).mono
        ((contDiff_scaledSoliton a c).continuous.pow 3).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (scaledSoliton_pos hc a x).le 3),
        Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _)), pow_succ']
      have hle := abs_scaledSoliton_le a c x
      rw [abs_of_pos (scaledSoliton_pos hc a x), abs_of_pos hc] at hle
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    exact ((memLp_sq_scaledSoliton_two hc a).const_mul _).sub (hcube.const_mul _)
  let d' : W1p (volume : Measure ℝ) ⊤ 2 := d
  have hval_d' : (h1ValueL d' : ℝ → ℝ) =ᵐ[volume] deriv (scaledSoliton a c) :=
    h1ValueL_wkpDeriv1D_solitonWkp_ae hc a
  have hcd2 : ContDiff ℝ 1 (deriv (scaledSoliton a c)) :=
    ((contDiff_scaledSoliton a c).of_le
      (by simp only [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe, le_top] :
        ((1 : WithTop ℕ∞) + 1) ≤ (⊤ : ℕ∞))).deriv' (n := 1)
  have hd2_ae : (h1DerivL d' : ℝ → ℝ) =ᵐ[volume] deriv (deriv (scaledSoliton a c)) :=
    h1DerivL_ae_of_contDiff hcd2 (memLp_deriv_scaledSoliton_two hc a) hd2_mem hval_d'
  rw [hmap]
  filter_upwards [Lp.coeFn_sub ((2 * c) • fracDerivOne1D (solitonH1 a c))
      ((2 : ℝ) • h1DerivL d'),
    Lp.coeFn_smul (2 * c) (fracDerivOne1D (solitonH1 a c)),
    Lp.coeFn_smul (2 : ℝ) (h1DerivL d'),
    fracDerivOne1D_solitonH1_ae hc a, hd2_ae] with x hsub h1 h2 hfrac hd2
  rw [hsub, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, hfrac, hd2,
    deriv_deriv_scaledSoliton hc a x, smul_eq_mul, smul_eq_mul]
  ring

/-- Action of `L_{a,c}` on `Q_{a,c}²`:
`L_{a,c}(Q_{a,c}²) = -2 c² Q_{a,c} - c Q_{a,c}²` for `c > 0`. -/
theorem linearizedOp_solitonSqH1 {c : ℝ} (hc : 0 < c) (a : ℝ) :
    linearizedOp a c (solitonSqH1 a c) =
      -(2 * c ^ 2) • solitonL2 a c - c • h1ValueL (solitonSqH1 a c) := by
  apply Lp.ext
  filter_upwards [linearizedOp_ae a c (solitonSqH1 a c), h1ValueL_solitonSqH1_ae hc a,
    fracDerivOne1D_solitonSqH1_ae hc a,
    Lp.coeFn_sub (-(2 * c ^ 2) • solitonL2 a c) (c • h1ValueL (solitonSqH1 a c)),
    Lp.coeFn_smul (-(2 * c ^ 2)) (solitonL2 a c),
    Lp.coeFn_smul c (h1ValueL (solitonSqH1 a c)),
    solitonL2_ae hc a] with x hop hsq hfrac hsub h1 h2 hsol
  rw [hop, hsq, hfrac, hsub, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, hsol, hsq,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Action of `L_{0,1}` on `Q²`: `L_{0,1}(Q²) = -2 Q - Q²`. -/
theorem linearizedOp_zero_one_solitonSqH1 :
    linearizedOp 0 1 (solitonSqH1 0 1) =
      -(2 : ℝ) • solitonL2 0 1 - h1ValueL (solitonSqH1 0 1) := by
  simpa using linearizedOp_solitonSqH1 one_pos 0

/-- Generalized kernel identity `L_{a,c}(Q_{a,c} + (x - a) ∂_x Q_{a,c}) = -c Q_{a,c}`
for `c > 0`. -/
theorem linearizedOp_add_mulDerivSolitonH1 {c : ℝ} (hc : 0 < c) (a : ℝ) :
    linearizedOp a c (solitonH1 a c + mulDerivSolitonH1 a c) = -(c • solitonL2 a c) := by
  have heq : solitonH1 a c + mulDerivSolitonH1 a c =
      (1 / (2 * c)) • solitonSqH1 a c - solitonH1 a c := by
    rw [mulDerivSolitonH1_of_pos hc a]; module
  rw [heq, map_sub, map_smul, linearizedOp_solitonSqH1 hc a, linearizedOp_solitonH1 hc a]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub
      ((1 / (2 * c)) • (-(2 * c ^ 2) • solitonL2 a c - c • h1ValueL (solitonSqH1 a c)))
      (-(1 / 2 : ℝ) • h1ValueL (solitonSqH1 a c)),
    Lp.coeFn_smul (1 / (2 * c)) (-(2 * c ^ 2) • solitonL2 a c - c • h1ValueL (solitonSqH1 a c)),
    Lp.coeFn_sub (-(2 * c ^ 2) • solitonL2 a c) (c • h1ValueL (solitonSqH1 a c)),
    Lp.coeFn_smul (-(2 * c ^ 2)) (solitonL2 a c),
    Lp.coeFn_smul c (h1ValueL (solitonSqH1 a c)),
    Lp.coeFn_smul (-(1 / 2 : ℝ)) (h1ValueL (solitonSqH1 a c)),
    Lp.coeFn_neg (c • solitonL2 a c),
    Lp.coeFn_smul c (solitonL2 a c)] with x h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6, h7, Pi.neg_apply, h8]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hc.ne']; ring

/-- Generalized kernel identity `L_{0,1}(Q + x Q') = -Q`. -/
theorem linearizedOp_zero_one_add_mulDerivSolitonH1 :
    linearizedOp 0 1 (solitonH1 0 1 + mulDerivSolitonH1 0 1) = -solitonL2 0 1 := by
  simpa using linearizedOp_add_mulDerivSolitonH1 one_pos 0

private lemma h1_ne_zero_of_ae_eq_continuous {u : W1p (volume : Measure ℝ) ⊤ 2} {f : ℝ → ℝ}
    (hf : Continuous f) (hae : (h1ValueL u : ℝ → ℝ) =ᵐ[volume] f) {x₀ : ℝ} (hx₀ : f x₀ ≠ 0) :
    u ≠ 0 := fun hu ↦ by
  have hzero : f =ᵐ[volume] (0 : ℝ → ℝ) := by
    rw [hu, map_zero] at hae; exact hae.symm.trans (Lp.coeFn_zero ℝ 2 volume)
  exact hx₀ (congrFun ((Continuous.ae_eq_iff_eq volume hf continuous_zero).mp hzero) x₀)

/-- Unique negative eigenvalue `λ₋ = -(1 + √5) / 2` of `L_{0,1} = I + D - Q`. -/
def eigvalNeg : ℝ := -(1 + Real.sqrt 5) / 2

/-- Definitional formula for `BenjaminOno.eigvalNeg`. -/
theorem eigvalNeg_def : eigvalNeg = -(1 + Real.sqrt 5) / 2 := by rfl

/-- Strict negativity `eigvalNeg < 0`. -/
theorem eigvalNeg_lt_zero : eigvalNeg < 0 := by
  rw [eigvalNeg_def]; linarith [Real.sqrt_nonneg 5]

/-- Explicit ground-state `H¹(ℝ)` eigenfunction `ψ₋ = 2 Q + ((1 + √5) / 2) Q²` of `L_{0,1}`. -/
def eigfunNeg : W1p (volume : Measure ℝ) ⊤ 2 :=
  (2 : ℝ) • solitonH1 0 1 + ((1 + Real.sqrt 5) / 2) • solitonSqH1 0 1

/-- Definitional formula for `BenjaminOno.eigfunNeg`. -/
theorem eigfunNeg_def :
    eigfunNeg = (2 : ℝ) • solitonH1 0 1 + ((1 + Real.sqrt 5) / 2) • solitonSqH1 0 1 := by rfl

/-- Almost-everywhere value representative of `eigfunNeg`. -/
theorem h1ValueL_eigfunNeg_ae :
    (h1ValueL eigfunNeg : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ 2 * solitonProfile x + ((1 + Real.sqrt 5) / 2) * (solitonProfile x) ^ 2 := by
  rw [eigfunNeg_def, map_add, map_smul, map_smul]
  filter_upwards [Lp.coeFn_add ((2 : ℝ) • h1ValueL (solitonH1 0 1))
      (((1 + Real.sqrt 5) / 2) • h1ValueL (solitonSqH1 0 1)),
    Lp.coeFn_smul (2 : ℝ) (h1ValueL (solitonH1 0 1)),
    Lp.coeFn_smul ((1 + Real.sqrt 5) / 2) (h1ValueL (solitonSqH1 0 1)),
    h1ValueL_solitonH1_ae one_pos 0, h1ValueL_solitonSqH1_ae one_pos 0]
    with x hadd h1 h2 hsol hsq
  rw [hadd, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, hsol, hsq, scaledSoliton_zero_one]
  simp [smul_eq_mul]

/-- `eigfunNeg` is a nonzero element of `H¹(ℝ)`. -/
theorem eigfunNeg_ne_zero : eigfunNeg ≠ 0 :=
  h1_ne_zero_of_ae_eq_continuous
    ((contDiff_solitonProfile.continuous.const_mul 2).add
      ((contDiff_solitonProfile.continuous.pow 2).const_mul _))
    h1ValueL_eigfunNeg_ae (x₀ := 0) <| by
      rw [Pi.add_apply, Pi.pow_apply, solitonProfile_apply]; norm_num
      linarith [Real.sqrt_nonneg 5]

/-- Eigenvalue equation `L_{0,1} eigfunNeg = eigvalNeg • eigfunNeg`. -/
theorem linearizedOp_eigfunNeg :
    linearizedOp 0 1 eigfunNeg = eigvalNeg • h1ValueL eigfunNeg := by
  rw [eigfunNeg_def, map_add, map_smul, map_smul, linearizedOp_zero_one_solitonH1,
    linearizedOp_zero_one_solitonSqH1, map_add, map_smul, map_smul, eigvalNeg_def, ← solitonL2_def]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc1 : -((1 + Real.sqrt 5) / 2 * 2) = -(1 + Real.sqrt 5) / 2 * 2 := by ring
  have hc2 : -(2 * (1 / 2) + (1 + Real.sqrt 5) / 2) =
      -(1 + Real.sqrt 5) / 2 * ((1 + Real.sqrt 5) / 2) := by
    linear_combination (1 / 4 : ℝ) * h5
  have hL : (2 : ℝ) • (-(1 / 2 : ℝ) • h1ValueL (solitonSqH1 0 1)) +
      ((1 + Real.sqrt 5) / 2) • (-(2 : ℝ) • solitonL2 0 1 - h1ValueL (solitonSqH1 0 1)) =
      (-((1 + Real.sqrt 5) / 2 * 2)) • solitonL2 0 1 +
        (-(2 * (1 / 2) + (1 + Real.sqrt 5) / 2)) • h1ValueL (solitonSqH1 0 1) := by
    module
  have hR : (-(1 + Real.sqrt 5) / 2) •
      ((2 : ℝ) • solitonL2 0 1 + ((1 + Real.sqrt 5) / 2) • h1ValueL (solitonSqH1 0 1)) =
      (-(1 + Real.sqrt 5) / 2 * 2) • solitonL2 0 1 +
        (-(1 + Real.sqrt 5) / 2 * ((1 + Real.sqrt 5) / 2)) • h1ValueL (solitonSqH1 0 1) := by
    module
  rw [hL, hR, hc1, hc2]

/-- Zero eigenvalue `λ₀ = 0` of `L_{0,1} = I + D - Q`. -/
def eigvalZero : ℝ := 0

/-- Definitional formula for `BenjaminOno.eigvalZero`. -/
theorem eigvalZero_def : eigvalZero = 0 := by rfl

/-- Explicit translation-mode `H¹(ℝ)` eigenfunction `ψ₀ = Q'` of `L_{0,1}`. -/
def eigfunZero : W1p (volume : Measure ℝ) ⊤ 2 := wkpDeriv1D 1 (solitonWkp 2 0 1)

/-- Definitional formula for `BenjaminOno.eigfunZero`. -/
theorem eigfunZero_def : eigfunZero = wkpDeriv1D 1 (solitonWkp 2 0 1) := by rfl

/-- Almost-everywhere value representative `Q'` of `eigfunZero`. -/
theorem h1ValueL_eigfunZero_ae :
    (h1ValueL eigfunZero : ℝ → ℝ) =ᵐ[volume] deriv solitonProfile := by
  rw [eigfunZero_def]
  simpa [scaledSoliton_zero_one] using h1ValueL_wkpDeriv1D_solitonWkp_ae one_pos 0

/-- `eigfunZero` is a nonzero element of `H¹(ℝ)`. -/
theorem eigfunZero_ne_zero : eigfunZero ≠ 0 :=
  h1_ne_zero_of_ae_eq_continuous (contDiff_solitonProfile.continuous_deriv (by simp))
    h1ValueL_eigfunZero_ae (x₀ := 1) (by rw [deriv_solitonProfile]; norm_num)

/-- Eigenvalue equation `L_{0,1} eigfunZero = eigvalZero • eigfunZero`. -/
theorem linearizedOp_eigfunZero :
    linearizedOp 0 1 eigfunZero = eigvalZero • h1ValueL eigfunZero := by
  rw [eigfunZero_def, eigvalZero_def, zero_smul, linearizedOp_zero_one_wkpDeriv1D_solitonWkp]

/-- Isolated positive eigenvalue `λ₊ = (-1 + √5) / 2 ∈ (0, 1)` of `L_{0,1} = I + D - Q`. -/
def eigvalPos : ℝ := (-1 + Real.sqrt 5) / 2

/-- Definitional formula for `BenjaminOno.eigvalPos`. -/
theorem eigvalPos_def : eigvalPos = (-1 + Real.sqrt 5) / 2 := by rfl

/-- Strict positivity `0 < eigvalPos`. -/
theorem zero_lt_eigvalPos : 0 < eigvalPos := by
  rw [eigvalPos_def]
  have h : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Strict upper bound `eigvalPos < 1`. -/
theorem eigvalPos_lt_one : eigvalPos < 1 := by
  rw [eigvalPos_def]
  have h : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Explicit even excited `H¹(ℝ)` eigenfunction `ψ₊ = 2 Q + ((1 - √5) / 2) Q²` of `L_{0,1}`. -/
def eigfunPos : W1p (volume : Measure ℝ) ⊤ 2 :=
  (2 : ℝ) • solitonH1 0 1 + ((1 - Real.sqrt 5) / 2) • solitonSqH1 0 1

/-- Definitional formula for `BenjaminOno.eigfunPos`. -/
theorem eigfunPos_def :
    eigfunPos = (2 : ℝ) • solitonH1 0 1 + ((1 - Real.sqrt 5) / 2) • solitonSqH1 0 1 := by rfl

/-- Almost-everywhere value representative of `eigfunPos`. -/
theorem h1ValueL_eigfunPos_ae :
    (h1ValueL eigfunPos : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ 2 * solitonProfile x + ((1 - Real.sqrt 5) / 2) * (solitonProfile x) ^ 2 := by
  rw [eigfunPos_def, map_add, map_smul, map_smul]
  filter_upwards [Lp.coeFn_add ((2 : ℝ) • h1ValueL (solitonH1 0 1))
      (((1 - Real.sqrt 5) / 2) • h1ValueL (solitonSqH1 0 1)),
    Lp.coeFn_smul (2 : ℝ) (h1ValueL (solitonH1 0 1)),
    Lp.coeFn_smul ((1 - Real.sqrt 5) / 2) (h1ValueL (solitonSqH1 0 1)),
    h1ValueL_solitonH1_ae one_pos 0, h1ValueL_solitonSqH1_ae one_pos 0]
    with x hadd h1 h2 hsol hsq
  rw [hadd, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, hsol, hsq, scaledSoliton_zero_one]
  simp [smul_eq_mul]

/-- `eigfunPos` is a nonzero element of `H¹(ℝ)`. -/
theorem eigfunPos_ne_zero : eigfunPos ≠ 0 :=
  h1_ne_zero_of_ae_eq_continuous
    ((contDiff_solitonProfile.continuous.const_mul 2).add
      ((contDiff_solitonProfile.continuous.pow 2).const_mul _))
    h1ValueL_eigfunPos_ae (x₀ := 1) <| by
      have h : Real.sqrt 5 < 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rw [Pi.add_apply, Pi.pow_apply, solitonProfile_apply]; norm_num; linarith

/-- Eigenvalue equation `L_{0,1} eigfunPos = eigvalPos • eigfunPos`. -/
theorem linearizedOp_eigfunPos :
    linearizedOp 0 1 eigfunPos = eigvalPos • h1ValueL eigfunPos := by
  rw [eigfunPos_def, map_add, map_smul, map_smul, linearizedOp_zero_one_solitonH1,
    linearizedOp_zero_one_solitonSqH1, map_add, map_smul, map_smul, eigvalPos_def, ← solitonL2_def]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc1 : -((1 - Real.sqrt 5) / 2 * 2) = (-1 + Real.sqrt 5) / 2 * 2 := by ring
  have hc2 : -(2 * (1 / 2) + (1 - Real.sqrt 5) / 2) =
      (-1 + Real.sqrt 5) / 2 * ((1 - Real.sqrt 5) / 2) := by
    linear_combination (1 / 4 : ℝ) * h5
  have hL : (2 : ℝ) • (-(1 / 2 : ℝ) • h1ValueL (solitonSqH1 0 1)) +
      ((1 - Real.sqrt 5) / 2) • (-(2 : ℝ) • solitonL2 0 1 - h1ValueL (solitonSqH1 0 1)) =
      (-((1 - Real.sqrt 5) / 2 * 2)) • solitonL2 0 1 +
        (-(2 * (1 / 2) + (1 - Real.sqrt 5) / 2)) • h1ValueL (solitonSqH1 0 1) := by
    module
  have hR : ((-1 + Real.sqrt 5) / 2) •
      ((2 : ℝ) • solitonL2 0 1 + ((1 - Real.sqrt 5) / 2) • h1ValueL (solitonSqH1 0 1)) =
      ((-1 + Real.sqrt 5) / 2 * 2) • solitonL2 0 1 +
        ((-1 + Real.sqrt 5) / 2 * ((1 - Real.sqrt 5) / 2)) • h1ValueL (solitonSqH1 0 1) := by
    module
  rw [hL, hR, hc1, hc2]

/-- Threshold eigenvalue `λ₁ = 1` at the bottom of the continuous spectrum of `L_{0,1}`. -/
def eigvalOne : ℝ := 1

/-- Definitional formula for `BenjaminOno.eigvalOne`. -/
theorem eigvalOne_def : eigvalOne = 1 := by rfl

/-- Explicit odd threshold `H¹(ℝ)` eigenfunction `ψ₁(x) = x(1 - x²) / (1 + x²)²` of `L_{0,1}`,
constructed as `-(1 / 4) Q' - (1 / 4) H Q`. -/
def eigfunOne : W1p (volume : Measure ℝ) ⊤ 2 :=
  -(1 / 4 : ℝ) • eigfunZero -
    (1 / 4 : ℝ) • Wkp.firstOrder 0 (wkpHilbertTransform 1 (solitonWkp 1 0 1))

/-- Definitional formula for `BenjaminOno.eigfunOne`. -/
theorem eigfunOne_def :
    eigfunOne = -(1 / 4 : ℝ) • eigfunZero -
      (1 / 4 : ℝ) • Wkp.firstOrder 0 (wkpHilbertTransform 1 (solitonWkp 1 0 1)) := by
  rfl

/-- Almost-everywhere value representative `x ↦ x(1 - x²) / (1 + x²)²` of `eigfunOne`. -/
theorem h1ValueL_eigfunOne_ae :
    (h1ValueL eigfunOne : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ x * (1 - x ^ 2) / (1 + x ^ 2) ^ 2 := by
  let w : Wkp (volume : Measure ℝ) ⊤ 2 1 := solitonWkp 1 0 1
  let hw : W1p (volume : Measure ℝ) ⊤ 2 := Wkp.firstOrder 0 (wkpHilbertTransform 1 w)
  have hhQ : (h1ValueL hw : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ 4 * x / (1 + x ^ 2) := by
    have heq : h1ValueL hw = realHilbertTransform (solitonL2 0 1) := by
      apply Lp.ext
      refine .of_forall fun x ↦ ?_
      dsimp only [hw]
      rw [coeFn_h1ValueL, Wkp.value_firstOrder 0, ← coeFn_wkpValue1D 1,
        wkpValue1D_wkpHilbertTransform 1 w, wkpValue1D_solitonWkp]
    exact heq ▸ realHilbertTransform_solitonL2_zero_one_ae
  rw [eigfunOne_def, map_sub, map_smul, map_smul]
  filter_upwards [Lp.coeFn_sub (-(1 / 4 : ℝ) • h1ValueL eigfunZero) ((1 / 4 : ℝ) • h1ValueL hw),
    Lp.coeFn_smul (-(1 / 4 : ℝ)) (h1ValueL eigfunZero),
    Lp.coeFn_smul (1 / 4 : ℝ) (h1ValueL hw),
    h1ValueL_eigfunZero_ae, hhQ] with x hsub h1 h2 hzero hh
  rw [hsub, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, hzero, hh,
    deriv_solitonProfile, smul_eq_mul, smul_eq_mul]
  have hden : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- `eigfunOne` is a nonzero element of `H¹(ℝ)`. -/
theorem eigfunOne_ne_zero : eigfunOne ≠ 0 :=
  h1_ne_zero_of_ae_eq_continuous
    ((continuous_id.mul (continuous_const.sub (continuous_id.pow 2))).div
      ((continuous_const.add (continuous_id.pow 2)).pow 2) fun x ↦ by
        simp only [Pi.add_apply, Pi.pow_apply, id_eq]; positivity)
    h1ValueL_eigfunOne_ae (x₀ := 2) (by norm_num)

/-- Eigenvalue equation `L_{0,1} eigfunOne = eigvalOne • eigfunOne` at threshold `λ₁ = 1`. -/
theorem linearizedOp_eigfunOne :
    linearizedOp 0 1 eigfunOne = eigvalOne • h1ValueL eigfunOne := by
  let d : Wkp (volume : Measure ℝ) ⊤ 2 1 := wkpDeriv1D 1 (solitonWkp 2 0 1)
  let d' : W1p (volume : Measure ℝ) ⊤ 2 := d
  have hfrac_zero : (fracDerivOne1D eigfunZero : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ solitonProfile x * deriv solitonProfile x - deriv solitonProfile x := by
    have hmap : fracDerivOne1D eigfunZero =
        (1 / 2 : ℝ) • h1DerivL (solitonSqH1 0 1) - (1 : ℝ) • h1DerivL (solitonH1 0 1) := by
      have h1 : h1DerivL (wkpHilbertTransform 1 d) = fracDerivOne1D d' :=
        h1DerivL_wkpHilbertTransform d'
      change fracDerivOne1D d' = _
      rw [← h1, show wkpHilbertTransform 1 d =
          (1 / 2 : ℝ) • solitonSqH1 0 1 - (1 : ℝ) • solitonH1 0 1 from
          wkpHilbert_wkpDeriv_solitonWkp_eq one_pos 0,
        map_sub, map_smul, map_smul]
    rw [hmap, one_smul]
    filter_upwards [Lp.coeFn_sub ((1 / 2 : ℝ) • h1DerivL (solitonSqH1 0 1))
        (h1DerivL (solitonH1 0 1)),
      Lp.coeFn_smul (1 / 2 : ℝ) (h1DerivL (solitonSqH1 0 1)),
      h1DerivL_solitonSqH1_ae one_pos 0, h1DerivL_solitonH1_ae one_pos 0]
      with x hsub hsmul hsq hsol
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hsq, hsol, scaledSoliton_zero_one, smul_eq_mul]
    have hd_sq : deriv (fun y ↦ (solitonProfile y) ^ 2) x =
        2 * solitonProfile x * deriv solitonProfile x :=
      ((hasDerivAt_solitonProfile x).pow 2).deriv.trans (by
        rw [← deriv_solitonProfile]; ring)
    rw [hd_sq]; ring
  have hfrac_one : (fracDerivOne1D eigfunOne : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ -(1 / 4 : ℝ) * (solitonProfile x * deriv solitonProfile x) +
        (1 / 2 : ℝ) * deriv solitonProfile x := by
    have hmap : fracDerivOne1D eigfunOne =
        -(1 / 4 : ℝ) • fracDerivOne1D eigfunZero + (1 / 4 : ℝ) • h1DerivL (solitonH1 0 1) := by
      rw [eigfunOne_def, map_sub, map_smul, map_smul]
      let u : Wkp (volume : Measure ℝ) ⊤ 2 1 := solitonWkp 1 0 1
      let u' : W1p (volume : Measure ℝ) ⊤ 2 := u
      let hu : W1p (volume : Measure ℝ) ⊤ 2 := wkpHilbertTransform 1 u
      have hfst : Wkp.firstOrder 0 (wkpHilbertTransform 1 u) = hu := by
        apply h1ValueL_injective
        apply Lp.ext
        refine .of_forall fun x ↦ ?_
        rw [coeFn_h1ValueL, coeFn_h1ValueL, Wkp.value_firstOrder 0]
        change (Wkp.value 1 (wkpHilbertTransform 1 u) : ℝ → ℝ) x =
          (W1p.value (wkpHilbertTransform 1 u) : ℝ → ℝ) x
        rw [Wkp.value_one]
      have hu_eq : u' = solitonH1 0 1 := by
        rw [solitonH1_def]
        apply h1ValueL_injective
        apply Lp.ext
        refine .of_forall fun x ↦ ?_
        rw [coeFn_h1ValueL, coeFn_h1ValueL, Wkp.value_firstOrder 0]
        change (W1p.value u : ℝ → ℝ) x = (Wkp.value 1 u : ℝ → ℝ) x
        rw [Wkp.value_one]
      have hh : fracDerivOne1D (Wkp.firstOrder 0 (wkpHilbertTransform 1 u)) =
          -h1DerivL (solitonH1 0 1) := by
        rw [hfst, ← hu_eq]; exact fracDerivOne1D_wkpHilbertTransform u'
      rw [hh, smul_neg, sub_neg_eq_add]
    rw [hmap]
    filter_upwards [Lp.coeFn_add (-(1 / 4 : ℝ) • fracDerivOne1D eigfunZero)
        ((1 / 4 : ℝ) • h1DerivL (solitonH1 0 1)),
      Lp.coeFn_smul (-(1 / 4 : ℝ)) (fracDerivOne1D eigfunZero),
      Lp.coeFn_smul (1 / 4 : ℝ) (h1DerivL (solitonH1 0 1)),
      hfrac_zero, h1DerivL_solitonH1_ae one_pos 0] with x hadd h1 h2 hfz hsol
    rw [hadd, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, hfz, hsol,
      scaledSoliton_zero_one, smul_eq_mul, smul_eq_mul]
    ring
  rw [eigvalOne_def, one_smul]
  apply Lp.ext
  filter_upwards [linearizedOp_ae 0 1 eigfunOne, h1ValueL_eigfunOne_ae, hfrac_one]
    with x hop hval hfrac
  rw [hop, hval, hfrac, scaledSoliton_zero_one, solitonProfile_apply, deriv_solitonProfile]
  have hden : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  field_simp [hden]; ring

end BenjaminOno
