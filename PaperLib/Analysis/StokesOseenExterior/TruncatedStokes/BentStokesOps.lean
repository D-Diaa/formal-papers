module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceStokes
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.BentNeumann
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.ChartDiffeo

/-!
# Bent Half-Space Stokes Perturbation Operators and Estimates

This module defines the bent half-space Stokes perturbation operators on $\mathbb{R}^3_+$ arising
from flattening a $C^{1,1}$ boundary graph $y_3 = \psi(y_1, y_2)$ via `chartF`, and establishes
their $L^q$ ($1 < q < \infty$) regularity, weak-derivative, zero-normal-trace, and contraction
estimates.

In particular, `bentStokesPerturb_props` proves $L^q$ membership, the weak gradient of
`bentStokesDiv`, the zero-normal-trace divergence identity for `bentStokesDivPot`, and explicit
$L^q$ bounds; `bentStokes_contraction_bound` shows that for small slope
$\|\nabla' \psi\|_\infty \le \varepsilon \le \min(1, 1 / (48 C_{\mathrm{hs}}))$ and large
$\mathrm{Re}\,\lambda \ge (24 C_{\mathrm{hs}} M)^2 + 1$, the weighted perturbation norms satisfy a
$1/2$-contraction bound. The file also provides elementary $L^q$, weak-derivative, curl-free,
Dirichlet-trace, and geometric-Cauchy limit helpers.
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open MeasureTheory Filter Set

namespace TauCeti.PDE

open PaperLib.Analysis.PDE

/-! ### Section 1: Bent Stokes Perturbation Operators -/

section BentStokesDefs

/-- Restricted Lebesgue measure on the upper half-space $\mathbb{R}^3_+$. -/
noncomputable abbrev μHsB : Measure Euclid3 := volume.restrict halfSpace3

/-- Real-to-$\mathbb{R}_{\ge 0}^\infty$ integrability exponent $q \mapsto \mathrm{ofReal}(q)$. -/
abbrev pQB (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private noncomputable abbrev e3B (k : Fin 3) : Euclid3 := EuclideanSpace.single k 1

private noncomputable abbrev e2B (α : Fin 2) : Euc2 := EuclideanSpace.single α 1

/-- Bent Laplacian perturbation $\mathcal{L}_{\mathrm{bent}}^\psi(Dv, D^2 v)$ produced by
pulling back $\Delta_x$ under `chartF z Q ψ`. -/
noncomputable def bentStokesLap (ψ : Euc2 → ℝ) (Dv : Euclid3 → Mat3C)
    (D2v : Euclid3 → Hess3C) (u : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    (∑ k : Fin 3, ∑ l : Fin 3, (bentCoeff ψ k l u : ℂ) * D2v u (j, k, l)) -
      ((lineDeriv ℝ (bentSlope ψ 0) u (EuclideanSpace.single 0 1) +
        lineDeriv ℝ (bentSlope ψ 1) u (EuclideanSpace.single 1 1) : ℝ) : ℂ) * Dv u (j, 2)

/-- Bent pressure-gradient perturbation $\mathcal{P}_{\mathrm{bent}}^\psi(P)$ produced by
pulling back $Q^T \nabla_x p$ under `chartF z Q ψ`. -/
noncomputable def bentStokesPres (ψ : Euc2 → ℝ) (P : Euclid3 → Vec3C) (u : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    match j with
    | 0 => -(bentSlope ψ 0 u : ℂ) * P u 2
    | 1 => -(bentSlope ψ 1 u : ℂ) * P u 2
    | 2 => 0

/-- Bent divergence perturbation $\mathcal{D}_{\mathrm{bent}}^\psi(Dv)$ produced by pulling back
$\mathrm{div}_x w$ under `chartF z Q ψ`. -/
noncomputable def bentStokesDiv (ψ : Euc2 → ℝ) (Dv : Euclid3 → Mat3C) (u : Euclid3) : ℂ :=
  (bentSlope ψ 0 u : ℂ) * Dv u (0, 2) + (bentSlope ψ 1 u : ℂ) * Dv u (1, 2)

/-- Weak spatial gradient of `bentStokesDiv ψ Dv` on $\mathbb{R}^3_+$. -/
noncomputable def bentStokesDivGrad (ψ : Euc2 → ℝ) (Dv : Euclid3 → Mat3C)
    (D2v : Euclid3 → Hess3C) (u : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun k : Fin 3 ↦
    ((bentSlope ψ 0 u : ℂ) * D2v u (0, 2, k) +
      ((lineDeriv ℝ (bentSlope ψ 0) u (EuclideanSpace.single k 1) : ℝ) : ℂ) * Dv u (0, 2)) +
    ((bentSlope ψ 1 u : ℂ) * D2v u (1, 2, k) +
      ((lineDeriv ℝ (bentSlope ψ 1) u (EuclideanSpace.single k 1) : ℝ) : ℂ) * Dv u (1, 2))

/-- Zero-normal-trace divergence potential $\mathcal{G}_{\mathrm{bent}}^\psi(v)$ satisfying
$\mathrm{div}\,\mathcal{G}_{\mathrm{bent}}^\psi(v) = \mathcal{D}_{\mathrm{bent}}^\psi(Dv)$
with zero normal trace on $\partial \mathbb{R}^3_+$. -/
noncomputable def bentStokesDivPot (ψ : Euc2 → ℝ) (v : Euclid3 → Vec3C) (u : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    match j with
    | 0 => 0
    | 1 => 0
    | 2 => (bentSlope ψ 0 u : ℂ) * v u 0 + (bentSlope ψ 1 u : ℂ) * v u 1

@[simp] lemma bentStokesLap_apply (ψ : Euc2 → ℝ) (Dv : Euclid3 → Mat3C)
    (D2v : Euclid3 → Hess3C) (u : Euclid3) (j : Fin 3) :
    bentStokesLap ψ Dv D2v u j =
      (∑ k : Fin 3, ∑ l : Fin 3, (bentCoeff ψ k l u : ℂ) * D2v u (j, k, l)) -
        ((lineDeriv ℝ (bentSlope ψ 0) u (EuclideanSpace.single 0 1) +
          lineDeriv ℝ (bentSlope ψ 1) u (EuclideanSpace.single 1 1) : ℝ) : ℂ) * Dv u (j, 2) := by
  rfl

@[simp] lemma bentStokesPres_apply (ψ : Euc2 → ℝ) (P : Euclid3 → Vec3C)
    (u : Euclid3) (j : Fin 3) :
    bentStokesPres ψ P u j = match j with
      | 0 => -(bentSlope ψ 0 u : ℂ) * P u 2
      | 1 => -(bentSlope ψ 1 u : ℂ) * P u 2
      | 2 => 0 := by rfl

@[simp] lemma bentStokesDiv_apply (ψ : Euc2 → ℝ) (Dv : Euclid3 → Mat3C) (u : Euclid3) :
    bentStokesDiv ψ Dv u =
      (bentSlope ψ 0 u : ℂ) * Dv u (0, 2) + (bentSlope ψ 1 u : ℂ) * Dv u (1, 2) := by rfl

@[simp] lemma bentStokesDivGrad_apply (ψ : Euc2 → ℝ) (Dv : Euclid3 → Mat3C)
    (D2v : Euclid3 → Hess3C) (u : Euclid3) (k : Fin 3) :
    bentStokesDivGrad ψ Dv D2v u k =
      ((bentSlope ψ 0 u : ℂ) * D2v u (0, 2, k) +
        ((lineDeriv ℝ (bentSlope ψ 0) u (EuclideanSpace.single k 1) : ℝ) : ℂ) * Dv u (0, 2)) +
      ((bentSlope ψ 1 u : ℂ) * D2v u (1, 2, k) +
        ((lineDeriv ℝ (bentSlope ψ 1) u (EuclideanSpace.single k 1) : ℝ) : ℂ) * Dv u (1, 2)) := by
  rfl

@[simp] lemma bentStokesDivPot_apply (ψ : Euc2 → ℝ) (v : Euclid3 → Vec3C)
    (u : Euclid3) (j : Fin 3) :
    bentStokesDivPot ψ v u j = match j with
      | 0 => 0
      | 1 => 0
      | 2 => (bentSlope ψ 0 u : ℂ) * v u 0 + (bentSlope ψ 1 u : ℂ) * v u 1 := by rfl

lemma bentStokesLap_zero (ψ : Euc2 → ℝ) : bentStokesLap ψ 0 0 = 0 := by
  ext u j; simp

lemma bentStokesPres_zero (ψ : Euc2 → ℝ) : bentStokesPres ψ 0 = 0 := by
  ext u j; fin_cases j <;> simp

lemma bentStokesDiv_zero (ψ : Euc2 → ℝ) : bentStokesDiv ψ 0 = 0 := by
  ext u; simp

lemma bentStokesDivGrad_zero (ψ : Euc2 → ℝ) : bentStokesDivGrad ψ 0 0 = 0 := by
  ext u k; simp

lemma bentStokesDivPot_zero (ψ : Euc2 → ℝ) : bentStokesDivPot ψ 0 = 0 := by
  ext u j; fin_cases j <;> simp

lemma bentStokesLap_sub (ψ : Euc2 → ℝ) (Dv₁ Dv₂ : Euclid3 → Mat3C)
    (D2v₁ D2v₂ : Euclid3 → Hess3C) (u : Euclid3) :
    bentStokesLap ψ (fun x ↦ Dv₁ x - Dv₂ x) (fun x ↦ D2v₁ x - D2v₂ x) u =
      bentStokesLap ψ Dv₁ D2v₁ u - bentStokesLap ψ Dv₂ D2v₂ u := by
  ext j
  simp only [PiLp.sub_apply, bentStokesLap_apply, mul_sub, Finset.sum_sub_distrib]
  ring

lemma bentStokesPres_sub (ψ : Euc2 → ℝ) (P₁ P₂ : Euclid3 → Vec3C) (u : Euclid3) :
    bentStokesPres ψ (fun x ↦ P₁ x - P₂ x) u = bentStokesPres ψ P₁ u - bentStokesPres ψ P₂ u := by
  ext j; fin_cases j <;> simp [PiLp.sub_apply, mul_sub]

lemma bentStokesDiv_sub (ψ : Euc2 → ℝ) (Dv₁ Dv₂ : Euclid3 → Mat3C) (u : Euclid3) :
    bentStokesDiv ψ (fun x ↦ Dv₁ x - Dv₂ x) u = bentStokesDiv ψ Dv₁ u - bentStokesDiv ψ Dv₂ u := by
  simp only [bentStokesDiv_apply, PiLp.sub_apply]; ring

lemma bentStokesDivGrad_sub (ψ : Euc2 → ℝ) (Dv₁ Dv₂ : Euclid3 → Mat3C)
    (D2v₁ D2v₂ : Euclid3 → Hess3C) (u : Euclid3) :
    bentStokesDivGrad ψ (fun x ↦ Dv₁ x - Dv₂ x) (fun x ↦ D2v₁ x - D2v₂ x) u =
      bentStokesDivGrad ψ Dv₁ D2v₁ u - bentStokesDivGrad ψ Dv₂ D2v₂ u := by
  ext k; simp only [PiLp.sub_apply, bentStokesDivGrad_apply]; ring

lemma bentStokesDivPot_sub (ψ : Euc2 → ℝ) (v₁ v₂ : Euclid3 → Vec3C) (u : Euclid3) :
    bentStokesDivPot ψ (fun x ↦ v₁ x - v₂ x) u =
      bentStokesDivPot ψ v₁ u - bentStokesDivPot ψ v₂ u := by
  ext j; fin_cases j <;> simp [PiLp.sub_apply]; ring

end BentStokesDefs

/-! ### Section 2: Elementary $L^q$, Weak-Derivative, and Trace Helpers -/

section Helpers

lemma ofReal_q_gt_one_bs {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < pQB q := by
  rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq

private lemma fact_pQ_ge_one_bs {q : ℝ} (hq : 1 < q) : Fact (1 ≤ pQB q) :=
  ⟨(ofReal_q_gt_one_bs hq).le⟩

lemma memLp_coord_bs {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    MemLp (fun x ↦ f x i) p μ :=
  hf.norm.mono' ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) i).comp_aestronglyMeasurable
    hf.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using PiLp.norm_apply_le (f x) i)

lemma lpNorm_coord_le_bs {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    lpNorm (fun x ↦ f x i) p μ ≤ lpNorm f p μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top <|
    eLpNorm_mono (memLp_coord_bs hf i).aestronglyMeasurable fun x ↦ PiLp.norm_apply_le (f x) i

lemma lpNorm_add_le_bs {E : Type*} [NormedAddCommGroup E] {q : ℝ} (hq : 1 < q)
    {μ : Measure Euclid3} {f g : Euclid3 → E} (hf : MemLp f (pQB q) μ) (hg : MemLp g (pQB q) μ) :
    lpNorm (fun x ↦ f x + g x) (pQB q) μ ≤ lpNorm f (pQB q) μ + lpNorm g (pQB q) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQB q := (ofReal_q_gt_one_bs hq).le
  have hadd : eLpNorm (f + g) (pQB q) μ ≤ eLpNorm f (pQB q) μ + eLpNorm g (pQB q) μ :=
    eLpNorm_add_le hp1
  calc lpNorm (fun x ↦ f x + g x) (pQB q) μ
      ≤ (eLpNorm f (pQB q) μ + eLpNorm g (pQB q) μ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) hadd
    _ = lpNorm f (pQB q) μ + lpNorm g (pQB q) μ :=
        ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top

lemma lpNorm_sub_le_bs {E : Type*} [NormedAddCommGroup E] {q : ℝ} (hq : 1 < q)
    {μ : Measure Euclid3} {f g : Euclid3 → E} (hf : MemLp f (pQB q) μ) (hg : MemLp g (pQB q) μ) :
    lpNorm (fun x ↦ f x - g x) (pQB q) μ ≤ lpNorm f (pQB q) μ + lpNorm g (pQB q) μ := by
  have h := lpNorm_add_le_bs hq hf hg.neg
  have hneg : lpNorm (-g) (pQB q) μ = lpNorm g (pQB q) μ :=
    congrArg ENNReal.toReal (eLpNorm_neg g (pQB q) μ)
  have hfun : (fun x ↦ f x - g x) = (fun x ↦ f x + (-g) x) := by ext x; simp [sub_eq_add_neg]
  rw [hfun, ← hneg]; exact h

lemma lpNorm_zero_bs {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {μ : Measure Euclid3} :
    lpNorm (0 : Euclid3 → E) p μ = 0 := by
  simp [lpNorm]

private lemma norm_toLp_fin3_le_bs (v : Fin 3 → ℂ) :
    ‖WithLp.toLp 2 v‖ ≤ ‖v 0‖ + ‖v 1‖ + ‖v 2‖ := by
  rw [PiLp.norm_eq_of_L2]
  have hnn : 0 ≤ ‖v 0‖ + ‖v 1‖ + ‖v 2‖ := by positivity
  rw [Real.sqrt_le_left hnn, Fin.sum_univ_three]
  nlinarith [norm_nonneg (v 0), norm_nonneg (v 1), norm_nonneg (v 2)]

lemma memLp_toLp_fin3_bs {p : ℝ≥0∞} {μ : Measure Euclid3} {f : Fin 3 → Euclid3 → ℂ}
    (hf : ∀ j : Fin 3, MemLp (f j) p μ) :
    MemLp (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ f j x) p μ := by
  have heq : (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ f j x) =
      fun x ↦ (f 0 x • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
        f 1 x • EuclideanSpace.single (1 : Fin 3) (1 : ℂ)) +
        f 2 x • EuclideanSpace.single (2 : Fin 3) (1 : ℂ) := by
    ext x j; fin_cases j <;> simp
  rw [heq]
  have hsm (j : Fin 3) : MemLp (fun x ↦ f j x • EuclideanSpace.single j (1 : ℂ)) p μ :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
      (EuclideanSpace.single j (1 : ℂ))).comp_memLp' (hf j)
  exact ((hsm 0).add (hsm 1)).add (hsm 2)

lemma lpNorm_toLp_fin3_le_bs {q : ℝ} (hq : 1 < q) {μ : Measure Euclid3}
    {f : Fin 3 → Euclid3 → ℂ} (hf : ∀ j : Fin 3, MemLp (f j) (pQB q) μ) :
    lpNorm (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ f j x) (pQB q) μ ≤
      ∑ j : Fin 3, lpNorm (f j) (pQB q) μ := by
  have hsum : MemLp (fun x ↦ ‖f 0 x‖ + ‖f 1 x‖ + ‖f 2 x‖) (pQB q) μ :=
    ((hf 0).norm.add (hf 1).norm).add (hf 2).norm
  have h1 : lpNorm (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ f j x) (pQB q) μ ≤
      lpNorm (fun x ↦ ‖f 0 x‖ + ‖f 1 x‖ + ‖f 2 x‖) (pQB q) μ :=
    ENNReal.toReal_mono hsum.eLpNorm_ne_top <|
      eLpNorm_mono (memLp_toLp_fin3_bs hf).aestronglyMeasurable fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact norm_toLp_fin3_le_bs (fun j ↦ f j x)
  have h01 : MemLp (fun x ↦ ‖f 0 x‖ + ‖f 1 x‖) (pQB q) μ := (hf 0).norm.add (hf 1).norm
  have ha1 : lpNorm (fun x ↦ (‖f 0 x‖ + ‖f 1 x‖) + ‖f 2 x‖) (pQB q) μ ≤
      lpNorm (fun x ↦ ‖f 0 x‖ + ‖f 1 x‖) (pQB q) μ + lpNorm (fun x ↦ ‖f 2 x‖) (pQB q) μ :=
    lpNorm_add_le_bs hq h01 (hf 2).norm
  have ha0 := lpNorm_add_le_bs hq (hf 0).norm (hf 1).norm
  have hne (j : Fin 3) : lpNorm (fun x ↦ ‖f j x‖) (pQB q) μ = lpNorm (f j) (pQB q) μ :=
    congrArg ENNReal.toReal (eLpNorm_norm (f j) (hf j).aestronglyMeasurable)
  rw [Fin.sum_univ_three]
  linarith [hne 0, hne 1, hne 2]

lemma lpNorm_real_mul_le_bs {q C : ℝ} {μ : Measure Euclid3}
    (hC : 0 ≤ C) {a : Euclid3 → ℝ} (ha_m : AEStronglyMeasurable a μ)
    (ha_bd : ∀ x, |a x| ≤ C) {u : Euclid3 → ℂ} (hu : MemLp u (pQB q) μ) :
    MemLp (fun x ↦ (a x : ℂ) * u x) (pQB q) μ ∧
      lpNorm (fun x ↦ (a x : ℂ) * u x) (pQB q) μ ≤ C * lpNorm u (pQB q) μ := by
  have hm : AEStronglyMeasurable (fun x ↦ (a x : ℂ) * u x) μ :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable ha_m).mul hu.aestronglyMeasurable
  have hpt : ∀ x, ‖(a x : ℂ) * u x‖ ≤ ‖(C : ℂ) * u x‖ := fun x ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (ha_bd x) (norm_nonneg _)
  have hmem : MemLp (fun x ↦ (a x : ℂ) * u x) (pQB q) μ :=
    (hu.const_mul (C : ℂ)).mono hm (Eventually.of_forall hpt)
  refine ⟨hmem, ?_⟩
  have hle : eLpNorm (fun x ↦ (a x : ℂ) * u x) (pQB q) μ ≤
      ENNReal.ofReal C * eLpNorm u (pQB q) μ := by
    calc eLpNorm (fun x ↦ (a x : ℂ) * u x) (pQB q) μ
        ≤ eLpNorm (fun x ↦ (C : ℂ) • u x) (pQB q) μ :=
          eLpNorm_mono hm fun x ↦ by simpa [smul_eq_mul] using hpt x
      _ = ‖(C : ℂ)‖ₑ * eLpNorm u (pQB q) μ := eLpNorm_const_smul (C : ℂ) u (pQB q) μ
      _ = ENNReal.ofReal C * eLpNorm u (pQB q) μ := by
          rw [eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg hC,
            ENNReal.ofReal_eq_coe_nnreal hC]
  calc lpNorm (fun x ↦ (a x : ℂ) * u x) (pQB q) μ
      ≤ (ENNReal.ofReal C * eLpNorm u (pQB q) μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.eLpNorm_ne_top) hle
    _ = C * lpNorm u (pQB q) μ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]; rfl

lemma bentSlope_abs_le_bs {ψ : Euc2 → ℝ} {ε : ℝ}
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε) (α : Fin 2) (u : Euclid3) :
    |bentSlope ψ α u| ≤ ε := by
  rw [← Real.norm_eq_abs]
  calc ‖fderiv ℝ ψ (tangentialCoord u) (e2B α)‖
      ≤ ‖fderiv ℝ ψ (tangentialCoord u)‖ * ‖e2B α‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ ψ (tangentialCoord u)‖ := by simp [e2B]
    _ ≤ ε := hDψ_bd _

private lemma bentSlope_lineDeriv_two_bs (ψ : Euc2 → ℝ) (α : Fin 2) (u : Euclid3) :
    lineDeriv ℝ (bentSlope ψ α) u (e3B 2) = 0 := by
  have hconst : (fun t : ℝ ↦ bentSlope ψ α (u + t • e3B 2)) = fun _ ↦ bentSlope ψ α u := by
    ext t
    change fderiv ℝ ψ (tangentialCoord (u + t • e3B 2)) (e2B α) =
      fderiv ℝ ψ (tangentialCoord u) (e2B α)
    rw [tangentialCoord_add_smul_e3_two]
  change deriv (fun t : ℝ ↦ bentSlope ψ α (u + t • e3B 2)) 0 = 0
  rw [hconst, deriv_const]

lemma integrable_mul_cc_bs {q : ℝ} (hq : 1 < q) {f : Euclid3 → ℂ}
    (hf : MemLp f (pQB q) μHsB) {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    Integrable (fun x ↦ f x * (φ x : ℂ)) μHsB ∧
      ‖∫ x in halfSpace3, f x * (φ x : ℂ)‖ ≤
        lpNorm f (pQB q) μHsB *
          lpNorm (fun x ↦ (φ x : ℂ)) (pQB (q / (q - 1))) μHsB := by
  set r := q / (q - 1)
  have hφ_m : MemLp (fun x ↦ (φ x : ℂ)) (pQB r) μHsB :=
    ((Complex.continuous_ofReal.comp hφ.2.1.continuous).memLp_of_hasCompactSupport
      (hφ.1.comp_left Complex.ofReal_zero)).restrict halfSpace3
  have hif : MemLp (halfSpace3.indicator f) (pQB q) volume :=
    (memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hf
  have hiφ : MemLp (halfSpace3.indicator (fun x ↦ (φ x : ℂ))) (pQB r) volume :=
    (memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hφ_m
  have hmul := norm_integral_mul_le_lpNorm_mul hq hif hiφ
  have hind : (fun x ↦ halfSpace3.indicator f x * halfSpace3.indicator (fun y ↦ (φ y : ℂ)) x) =
      halfSpace3.indicator (fun x ↦ f x * (φ x : ℂ)) := by
    ext x; by_cases hx : x ∈ halfSpace3 <;> simp [hx]
  rw [hind] at hmul
  refine ⟨(integrable_indicator_iff measurableSet_halfSpace3).mp hmul.1, ?_⟩
  rw [integral_indicator measurableSet_halfSpace3] at hmul
  have hhs : NullMeasurableSet halfSpace3 (volume : Measure Euclid3) :=
    measurableSet_halfSpace3.nullMeasurableSet
  have hlf : lpNorm (halfSpace3.indicator f) (pQB q) volume = lpNorm f (pQB q) μHsB := by
    rw [lpNorm, lpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hhs]
  have hlφ : lpNorm (halfSpace3.indicator (fun x ↦ (φ x : ℂ))) (pQB r) volume =
      lpNorm (fun x ↦ (φ x : ℂ)) (pQB r) μHsB := by
    rw [lpNorm, lpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hhs]
  rw [hlf, hlφ] at hmul
  exact hmul.2

private lemma tendsto_integral_mul_cc_bs {q : ℝ} (hq : 1 < q) {fn : ℕ → Euclid3 → ℂ}
    {f : Euclid3 → ℂ} (hfn : ∀ n, MemLp (fn n) (pQB q) μHsB) (hf : MemLp f (pQB q) μHsB)
    (ht : Tendsto (fun n ↦ lpNorm (fun x ↦ fn n x - f x) (pQB q) μHsB) atTop (𝓝 0))
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    Tendsto (fun n ↦ ∫ x in halfSpace3, fn n x * (φ x : ℂ)) atTop
      (𝓝 (∫ x in halfSpace3, f x * (φ x : ℂ))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using ht.mul_const (lpNorm (fun x ↦ (φ x : ℂ)) (pQB (q / (q - 1))) μHsB))
  have hi1 := (integrable_mul_cc_bs hq (hfn n) hφ).1
  have hi2 := (integrable_mul_cc_bs hq hf hφ).1
  have hsub : (∫ x in halfSpace3, fn n x * (φ x : ℂ)) -
      ∫ x in halfSpace3, f x * (φ x : ℂ) =
      ∫ x in halfSpace3, (fn n x - f x) * (φ x : ℂ) := by
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  rw [hsub]
  exact (integrable_mul_cc_bs hq ((hfn n).sub hf) hφ).2

lemma hasComplexWeakDeriv_of_tendsto_bs {q : ℝ} (hq : 1 < q) {α : Fin 3 → ℕ}
    {un dun : ℕ → Euclid3 → ℂ} {u du : Euclid3 → ℂ}
    (hun : ∀ n, MemLp (un n) (pQB q) μHsB) (hdun : ∀ n, MemLp (dun n) (pQB q) μHsB)
    (hu : MemLp u (pQB q) μHsB) (hdu : MemLp du (pQB q) μHsB)
    (hw : ∀ n, HasComplexMultiIndexWeakDeriv halfSpace3 α (un n) (dun n))
    (htu : Tendsto (fun n ↦ lpNorm (fun x ↦ un n x - u x) (pQB q) μHsB) atTop (𝓝 0))
    (htdu : Tendsto (fun n ↦ lpNorm (fun x ↦ dun n x - du x) (pQB q) μHsB) atTop (𝓝 0)) :
    HasComplexMultiIndexWeakDeriv halfSpace3 α u du := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQB q := (ofReal_q_gt_one_bs hq).le
  have hloc {g : Euclid3 → ℂ} (hg : MemLp g (pQB q) μHsB) :
      LocallyIntegrableOn g halfSpace3 volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable hp1)
  have hpair (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn halfSpace3 φ) :
      ∫ x in halfSpace3, u x * (multiIndexPartialDeriv α φ x : ℂ) =
        (-1 : ℂ) ^ multiIndexAbs α * ∫ x in halfSpace3, du x * (φ x : ℂ) := by
    have hφU : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
    exact tendsto_nhds_unique
      (tendsto_integral_mul_cc_bs hq hun hu htu (hφU.multiIndexPartialDeriv α))
      (((tendsto_integral_mul_cc_bs hq hdun hdu htdu hφU).const_mul
        ((-1 : ℂ) ^ multiIndexAbs α)).congr fun n ↦ ((hw n).setIntegral_mul_eq hφ).symm)
  have hpart (part : ℂ →L[ℝ] ℝ) (hsm : ∀ (c : ℝ) (z : ℂ), part (z * (c : ℂ)) = part z * c)
      (hsmL : ∀ (c : ℝ) (z : ℂ), part ((c : ℂ) * z) = c * part z) :
      HasMultiIndexWeakDeriv halfSpace3 α (fun x ↦ part (u x)) (fun x ↦ part (du x)) := by
    refine ⟨part.locallyIntegrableOn_comp (hloc hu),
      part.locallyIntegrableOn_comp (hloc hdu), fun φ hφ ↦ ?_⟩
    have hφU : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
    have h1 := (part.integral_comp_comm
      (integrable_mul_cc_bs hq hu (hφU.multiIndexPartialDeriv α)).1).symm
    have h2 := (part.integral_comp_comm (integrable_mul_cc_bs hq hdu hφU).1).symm
    have hp := congrArg part (hpair φ hφ)
    have hpow : ((-1 : ℂ) ^ multiIndexAbs α) = (((-1 : ℝ) ^ multiIndexAbs α : ℝ) : ℂ) := by simp
    rw [hpow, hsmL] at hp
    calc ∫ x in halfSpace3, part (u x) * multiIndexPartialDeriv α φ x
        = ∫ x in halfSpace3, part (u x * (multiIndexPartialDeriv α φ x : ℂ)) :=
          integral_congr_ae (Eventually.of_forall fun _ ↦ (hsm _ _).symm)
      _ = part (∫ x in halfSpace3, u x * (multiIndexPartialDeriv α φ x : ℂ)) := h1.symm
      _ = (-1 : ℝ) ^ multiIndexAbs α * part (∫ x in halfSpace3, du x * (φ x : ℂ)) := hp
      _ = (-1 : ℝ) ^ multiIndexAbs α * ∫ x in halfSpace3, part (du x) * φ x := by
          rw [h2]; congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ hsm _ _)
  exact ⟨hpart Complex.reCLM
      (fun _ _ ↦ by simp [Complex.mul_re]) (fun _ _ ↦ by simp [Complex.mul_re]),
    hpart Complex.imCLM
      (fun _ _ ↦ by simp [Complex.mul_im]) (fun _ _ ↦ by simp [Complex.mul_im])⟩

lemma exists_limit_of_geom_bs {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {q : ℝ} (hq : 1 < q) {fn : ℕ → Euclid3 → E} (hfm : ∀ n, MemLp (fn n) (pQB q) μHsB) {C : ℝ}
    (hgeom : ∀ n, lpNorm (fun x ↦ fn (n + 1) x - fn n x) (pQB q) μHsB ≤ C * (1 / 2 : ℝ) ^ n) :
    ∃ f : Euclid3 → E, MemLp f (pQB q) μHsB ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ fn n x - f x) (pQB q) μHsB) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ lpNorm (fn n) (pQB q) μHsB) atTop (𝓝 (lpNorm f (pQB q) μHsB)) := by
  have : Fact (1 ≤ pQB q) := fact_pQ_ge_one_bs hq
  let L (n : ℕ) : Lp E (pQB q) μHsB := (hfm n).toLp (fn n)
  have hC : CauchySeq L := cauchySeq_of_le_geometric (1 / 2) C (by norm_num) fun n ↦ by
    rw [dist_eq_norm, norm_sub_rev, Lp.norm_def,
      eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ((hfm (n + 1)).coeFn_toLp.sub (hfm n).coeFn_toLp))]
    exact hgeom n
  obtain ⟨fL, hfL⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨fL, Lp.memLp fL, ?_, ?_⟩
  · refine (tendsto_iff_norm_sub_tendsto_zero.mp hfL).congr fun n ↦ ?_
    rw [Lp.norm_def, lpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
      ((hfm n).coeFn_toLp.sub EventuallyEq.rfl)))
  · refine (hfL.norm).congr' (Eventually.of_forall fun n ↦ ?_) |>.trans
      (by rw [Lp.norm_def, lpNorm])
    rw [Lp.norm_def, lpNorm]; exact congrArg ENNReal.toReal (eLpNorm_congr_ae (hfm n).coeFn_toLp)

lemma ae_eq_of_tendsto_bs {E : Type*} [NormedAddCommGroup E] {q r : ℝ}
    (hq : 1 < q) (hr : 1 < r) {fn gn : ℕ → Euclid3 → E} {f g : Euclid3 → E}
    (hfm : ∀ n, MemLp (fn n) (pQB q) μHsB) (hgm : ∀ n, MemLp (gn n) (pQB r) μHsB)
    (hf : MemLp f (pQB q) μHsB) (hg : MemLp g (pQB r) μHsB)
    (heq : ∀ n, fn n =ᵐ[μHsB] gn n)
    (htf : Tendsto (fun n ↦ lpNorm (fun x ↦ fn n x - f x) (pQB q) μHsB) atTop (𝓝 0))
    (htg : Tendsto (fun n ↦ lpNorm (fun x ↦ gn n x - g x) (pQB r) μHsB) atTop (𝓝 0)) :
    f =ᵐ[μHsB] g := by
  have hpq : pQB q ≠ 0 := (lt_trans zero_lt_one (ofReal_q_gt_one_bs hq)).ne'
  have hpr : pQB r ≠ 0 := (lt_trans zero_lt_one (ofReal_q_gt_one_bs hr)).ne'
  have h1 : TendstoInMeasure μHsB fn atTop f := tendstoInMeasure_of_tendsto_eLpNorm hpq (by
    have h0 : Tendsto (fun n ↦ ENNReal.ofReal (lpNorm (fun x ↦ fn n x - f x) (pQB q) μHsB))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp htf
    exact h0.congr fun n ↦ ENNReal.ofReal_toReal ((hfm n).sub hf).eLpNorm_ne_top)
  have h2 : TendstoInMeasure μHsB fn atTop g := (tendstoInMeasure_of_tendsto_eLpNorm hpr (by
    have h0 : Tendsto (fun n ↦ ENNReal.ofReal (lpNorm (fun x ↦ gn n x - g x) (pQB r) μHsB))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp htg
    exact h0.congr fun n ↦ ENNReal.ofReal_toReal ((hgm n).sub hg).eLpNorm_ne_top)).congr
    (fun n ↦ (heq n).symm) EventuallyEq.rfl
  obtain ⟨ns, hns, hfae⟩ := h1.exists_seq_tendsto_ae
  obtain ⟨ms, hms, hgae⟩ := (h2.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hfae, hgae] with x hfx hgx
  exact tendsto_nhds_unique (hfx.comp hms.tendsto_atTop) hgx

lemma hasWeakSpatialHessVec_zero_bs (U : Set Euclid3) :
    HasWeakSpatialHessVec U 0 0 0 :=
  ⟨fun _ _ ↦ ⟨hasMultiIndexWeakDeriv_zero_fun _ _, hasMultiIndexWeakDeriv_zero_fun _ _⟩,
    fun _ _ _ ↦ ⟨⟨hasMultiIndexWeakDeriv_zero_fun _ _, hasMultiIndexWeakDeriv_zero_fun _ _⟩,
      ⟨hasMultiIndexWeakDeriv_zero_fun _ _, hasMultiIndexWeakDeriv_zero_fun _ _⟩⟩⟩

lemma hasZeroDirichletTraceOn_zero_bs {q : ℝ} (hq : 1 < q) :
    HasZeroDirichletTraceOn halfSpace3 q 0 0 :=
  hasZeroDirichletTraceOn_halfSpace3_of_zeroExtension hq MemLp.zero MemLp.zero
    (hasWeakSpatialHessVec_zero_bs halfSpace3).1 fun _ _ _ ↦ by simp

lemma hasZeroDirichletTraceOn_sub_bs {q : ℝ} (hq : 1 < q)
    {u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C}
    (hu₁ : MemLp u₁ (pQB q) μHsB) (hu₂ : MemLp u₂ (pQB q) μHsB)
    (hDu₁ : MemLp Du₁ (pQB q) μHsB) (hDu₂ : MemLp Du₂ (pQB q) μHsB)
    (hg₁ : HasWeakSpatialGradVec halfSpace3 u₁ Du₁) (hg₂ : HasWeakSpatialGradVec halfSpace3 u₂ Du₂)
    (ht₁ : HasZeroDirichletTraceOn halfSpace3 q u₁ Du₁)
    (ht₂ : HasZeroDirichletTraceOn halfSpace3 q u₂ Du₂) :
    HasZeroDirichletTraceOn halfSpace3 q (fun x ↦ u₁ x - u₂ x) (fun x ↦ Du₁ x - Du₂ x) := by
  refine hasZeroDirichletTraceOn_halfSpace3_of_zeroExtension hq (hu₁.sub hu₂) (hDu₁.sub hDu₂)
    (hg₁.sub hg₂) fun j φ hφ ↦ ?_
  have hi1 := (integrable_mul_cc_bs hq (memLp_coord_bs hu₁ j) (hφ.partialDerivReal 2)).1
  have hi2 := (integrable_mul_cc_bs hq (memLp_coord_bs hu₂ j) (hφ.partialDerivReal 2)).1
  have hi3 := (integrable_mul_cc_bs hq (memLp_coord_bs hDu₁ (j, 2)) hφ).1
  have hi4 := (integrable_mul_cc_bs hq (memLp_coord_bs hDu₂ (j, 2)) hφ).1
  have h1 := zeroExtension_ibp_of_hasZeroDirichletTraceOn_halfSpace3 hq hu₁ hDu₁ ht₁ j 2 hφ
  have h2 := zeroExtension_ibp_of_hasZeroDirichletTraceOn_halfSpace3 hq hu₂ hDu₂ ht₂ j 2 hφ
  have hL : ∫ x in halfSpace3, (u₁ x - u₂ x) j * (partialDerivReal 2 φ x : ℂ) =
      (∫ x in halfSpace3, u₁ x j * (partialDerivReal 2 φ x : ℂ)) -
        ∫ x in halfSpace3, u₂ x j * (partialDerivReal 2 φ x : ℂ) := by
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [PiLp.sub_apply, sub_mul])
  have hR : ∫ x in halfSpace3, (Du₁ x - Du₂ x) (j, 2) * (φ x : ℂ) =
      (∫ x in halfSpace3, Du₁ x (j, 2) * (φ x : ℂ)) -
        ∫ x in halfSpace3, Du₂ x (j, 2) * (φ x : ℂ) := by
    rw [← integral_sub hi3 hi4]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [PiLp.sub_apply, sub_mul])
  rw [hL, hR, h1, h2]; ring

lemma isCurlFreeOn_sub_bs {q : ℝ} (hq : 1 < q) {P₁ P₂ : Euclid3 → Vec3C}
    (hP₁ : MemLp P₁ (pQB q) μHsB) (hP₂ : MemLp P₂ (pQB q) μHsB)
    (hc₁ : IsCurlFreeOn halfSpace3 P₁) (hc₂ : IsCurlFreeOn halfSpace3 P₂) :
    IsCurlFreeOn halfSpace3 (fun x ↦ P₁ x - P₂ x) := by
  rw [isCurlFreeOn_iff]
  intro k l φ hφ
  have hφU : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
  have hi (a b : Fin 3) {P : Euclid3 → Vec3C} (hP : MemLp P (pQB q) μHsB) :=
    (integrable_mul_cc_bs hq (memLp_coord_bs hP a) (hφU.partialDerivReal b)).1
  have hsub (a b : Fin 3) :
      ∫ x in halfSpace3, (P₁ x - P₂ x) a * (partialDerivReal b φ x : ℂ) =
        (∫ x in halfSpace3, P₁ x a * (partialDerivReal b φ x : ℂ)) -
          ∫ x in halfSpace3, P₂ x a * (partialDerivReal b φ x : ℂ) := by
    rw [← integral_sub (hi a b hP₁) (hi a b hP₂)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [PiLp.sub_apply, sub_mul])
  rw [hsub k l, hsub l k, ((isCurlFreeOn_iff _ _).mp hc₁) k l φ hφ,
    ((isCurlFreeOn_iff _ _).mp hc₂) k l φ hφ]

lemma isCurlFreeOn_of_tendsto_bs {q : ℝ} (hq : 1 < q) {Pn : ℕ → Euclid3 → Vec3C}
    {P : Euclid3 → Vec3C} (hPn : ∀ n, MemLp (Pn n) (pQB q) μHsB) (hP : MemLp P (pQB q) μHsB)
    (hc : ∀ n, IsCurlFreeOn halfSpace3 (Pn n))
    (ht : Tendsto (fun n ↦ lpNorm (fun x ↦ Pn n x - P x) (pQB q) μHsB) atTop (𝓝 0)) :
    IsCurlFreeOn halfSpace3 P := by
  rw [isCurlFreeOn_iff]
  intro k l φ hφ
  have hφU : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
  have htc (a : Fin 3) :
      Tendsto (fun n ↦ lpNorm (fun x ↦ Pn n x a - P x a) (pQB q) μHsB) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun n ↦ lpNorm_coord_le_bs ((hPn n).sub hP) a) ht
  exact tendsto_nhds_unique
    (tendsto_integral_mul_cc_bs hq (fun n ↦ memLp_coord_bs (hPn n) k) (memLp_coord_bs hP k)
      (htc k) (hφU.partialDerivReal l))
    ((tendsto_integral_mul_cc_bs hq (fun n ↦ memLp_coord_bs (hPn n) l) (memLp_coord_bs hP l)
      (htc l) (hφU.partialDerivReal k)).congr fun n ↦
        (((isCurlFreeOn_iff _ _).mp (hc n)) k l φ hφ).symm)

lemma hasZeroDirichletTraceOn_of_tendsto_bs {q : ℝ} (hq : 1 < q)
    {un : ℕ → Euclid3 → Vec3C} {Dun : ℕ → Euclid3 → Mat3C}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hun : ∀ n, MemLp (un n) (pQB q) μHsB) (hDun : ∀ n, MemLp (Dun n) (pQB q) μHsB)
    (hu : MemLp u (pQB q) μHsB) (hDu : MemLp Du (pQB q) μHsB)
    (hgrad : HasWeakSpatialGradVec halfSpace3 u Du)
    (htr : ∀ n, HasZeroDirichletTraceOn halfSpace3 q (un n) (Dun n))
    (htu : Tendsto (fun n ↦ lpNorm (fun x ↦ un n x - u x) (pQB q) μHsB) atTop (𝓝 0))
    (htDu : Tendsto (fun n ↦ lpNorm (fun x ↦ Dun n x - Du x) (pQB q) μHsB) atTop (𝓝 0)) :
    HasZeroDirichletTraceOn halfSpace3 q u Du := by
  refine hasZeroDirichletTraceOn_halfSpace3_of_zeroExtension hq hu hDu hgrad fun j φ hφ ↦ ?_
  have htu_j : Tendsto (fun n ↦ lpNorm (fun x ↦ un n x j - u x j) (pQB q) μHsB) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun n ↦ lpNorm_coord_le_bs ((hun n).sub hu) j) htu
  have htDu_j : Tendsto (fun n ↦ lpNorm (fun x ↦ Dun n x (j, 2) - Du x (j, 2)) (pQB q) μHsB)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun n ↦ lpNorm_coord_le_bs ((hDun n).sub hDu) (j, 2)) htDu
  exact tendsto_nhds_unique
    (tendsto_integral_mul_cc_bs hq (fun n ↦ memLp_coord_bs (hun n) j) (memLp_coord_bs hu j)
      htu_j (hφ.partialDerivReal 2))
    (((tendsto_integral_mul_cc_bs hq (fun n ↦ memLp_coord_bs (hDun n) (j, 2))
      (memLp_coord_bs hDu (j, 2)) htDu_j hφ).neg).congr fun n ↦
      (zeroExtension_ibp_of_hasZeroDirichletTraceOn_halfSpace3 hq (hun n) (hDun n)
        (htr n) j 2 hφ).symm)

end Helpers

/-! ### Section 3: Perturbation Regularity, Zero Normal Trace, and $L^q$ Bounds -/

section PerturbationBounds

private lemma hasDivWithZeroNormalTraceOnHalfSpace_bentStokesDivPot {q ε M : ℝ} (hq : 1 < q)
    (hε : 0 < ε) (hM : 0 < M) {ψ : Euc2 → ℝ}
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv : MemLp v (pQB q) μHsB) (hDv : MemLp Dv (pQB q) μHsB)
    (htrace : HasZeroDirichletTraceOn halfSpace3 q v Dv) :
    HasDivWithZeroNormalTraceOnHalfSpace (bentStokesDivPot ψ v) (bentStokesDiv ψ Dv) := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQB q := (ofReal_q_gt_one_bs hq).le
  have hcomp (α : Fin 2) (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
      ∫ x in halfSpace3, (bentSlope ψ α x : ℂ) * v x α.castSucc * (partialDerivReal 2 φ x : ℂ) =
        -∫ x in halfSpace3, (bentSlope ψ α x : ℂ) * Dv x (α.castSucc, 2) * (φ x : ℂ) := by
    let z : Euclid3 → ℂ := halfSpace3.indicator (fun x ↦ v x α.castSucc)
    let dz : Euclid3 → ℂ := halfSpace3.indicator (fun x ↦ Dv x (α.castSucc, 2))
    have hz_m : MemLp z (pQB q) volume :=
      (memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr
        (memLp_coord_bs hv α.castSucc)
    have hdz_m : MemLp dz (pQB q) volume :=
      (memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr
        (memLp_coord_bs hDv (α.castSucc, 2))
    have hwd_z : HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex 2) z dz := by
      have hpart (part : ℂ →L[ℝ] ℝ) (hsm : ∀ (c : ℝ) (w : ℂ), part (w * (c : ℂ)) = part w * c) :
          HasMultiIndexWeakDeriv Set.univ (unitMultiIndex 2)
            (fun x ↦ part (z x)) (fun x ↦ part (dz x)) := by
        refine ⟨part.locallyIntegrableOn_comp
            ((hz_m.locallyIntegrable hp1).locallyIntegrableOn _),
          part.locallyIntegrableOn_comp
            ((hdz_m.locallyIntegrable hp1).locallyIntegrableOn _),
          fun χ hχ ↦ ?_⟩
        simp only [Measure.restrict_univ, multiIndexAbs_unitMultiIndex, pow_one,
          multiIndexPartialDeriv_unitMultiIndex, neg_one_mul]
        have hibp := zeroExtension_ibp_of_hasZeroDirichletTraceOn_halfSpace3 hq hv hDv htrace
          α.castSucc 2 hχ
        have hiL := (integrable_mul_cc_bs hq (memLp_coord_bs hv α.castSucc)
          (hχ.partialDerivReal 2)).1
        have hiR := (integrable_mul_cc_bs hq (memLp_coord_bs hDv (α.castSucc, 2)) hχ).1
        have hL : ∫ x, part (z x) * partialDerivReal 2 χ x =
            part (∫ x in halfSpace3, v x α.castSucc * (partialDerivReal 2 χ x : ℂ)) := by
          have heq : (fun x ↦ part (z x) * partialDerivReal 2 χ x) =
              halfSpace3.indicator (fun x ↦ part (v x α.castSucc *
                (partialDerivReal 2 χ x : ℂ))) := by
            ext x; by_cases hx : x ∈ halfSpace3
            · simp [z, hx, hsm]
            · simp [z, hx]
          rw [heq, integral_indicator measurableSet_halfSpace3, part.integral_comp_comm hiL]
        have hR : ∫ x, part (dz x) * χ x =
            part (∫ x in halfSpace3, Dv x (α.castSucc, 2) * (χ x : ℂ)) := by
          have heq : (fun x ↦ part (dz x) * χ x) =
              halfSpace3.indicator (fun x ↦ part (Dv x (α.castSucc, 2) * (χ x : ℂ))) := by
            ext x; by_cases hx : x ∈ halfSpace3
            · simp [dz, hx, hsm]
            · simp [dz, hx]
          rw [heq, integral_indicator measurableSet_halfSpace3, part.integral_comp_comm hiR]
        rw [hL, hR, hibp, map_neg]
      exact ⟨hpart Complex.reCLM (fun _ _ ↦ by simp [Complex.mul_re]),
        hpart Complex.imCLM (fun _ _ ↦ by simp [Complex.mul_im])⟩
    have hwd_az := hasComplexWeakDeriv_lipschitz_mul_on isOpen_univ
      (bentSlope_lipschitz hM hDψ_lip α) hwd_z
    have hI := hwd_az.setIntegral_mul_eq hφ
    simp only [Measure.restrict_univ, multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul,
      multiIndexPartialDeriv_unitMultiIndex, bentSlope_lineDeriv_two_bs, Complex.ofReal_zero,
      zero_mul, add_zero] at hI
    have hL : (∫ x, (bentSlope ψ α x : ℂ) * z x * (partialDerivReal 2 φ x : ℂ)) =
        ∫ x in halfSpace3, (bentSlope ψ α x : ℂ) * v x α.castSucc *
          (partialDerivReal 2 φ x : ℂ) := by
      rw [← integral_indicator measurableSet_halfSpace3]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ halfSpace3 <;> simp [z, hx]
    have hR : (∫ x, (bentSlope ψ α x : ℂ) * dz x * (φ x : ℂ)) =
        ∫ x in halfSpace3, (bentSlope ψ α x : ℂ) * Dv x (α.castSucc, 2) * (φ x : ℂ) := by
      rw [← integral_indicator measurableSet_halfSpace3]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ halfSpace3 <;> simp [dz, hx]
    rw [← hL, ← hR]; exact hI
  intro φ hφ
  have hsm (α : Fin 2) : AEStronglyMeasurable (bentSlope ψ α) μHsB :=
    (bentSlope_lipschitz hM hDψ_lip α).continuous.aestronglyMeasurable
  have hiL (α : Fin 2) : Integrable (fun x ↦ (bentSlope ψ α x : ℂ) * v x α.castSucc *
      (partialDerivReal 2 φ x : ℂ)) μHsB :=
    (integrable_mul_cc_bs hq (lpNorm_real_mul_le_bs hε.le (hsm α)
      (bentSlope_abs_le_bs hDψ_bd α) (memLp_coord_bs hv α.castSucc)).1
      (hφ.partialDerivReal 2)).1
  have hiR (α : Fin 2) : Integrable (fun x ↦ (bentSlope ψ α x : ℂ) * Dv x (α.castSucc, 2) *
      (φ x : ℂ)) μHsB :=
    (integrable_mul_cc_bs hq (lpNorm_real_mul_le_bs hε.le (hsm α)
      (bentSlope_abs_le_bs hDψ_bd α) (memLp_coord_bs hDv (α.castSucc, 2))).1 hφ).1
  have hiL0 : Integrable (fun x ↦ (bentSlope ψ 0 x : ℂ) * v x 0 *
      (partialDerivReal 2 φ x : ℂ)) μHsB := hiL 0
  have hiL1 : Integrable (fun x ↦ (bentSlope ψ 1 x : ℂ) * v x 1 *
      (partialDerivReal 2 φ x : ℂ)) μHsB := hiL 1
  have hiR0 : Integrable (fun x ↦ (bentSlope ψ 0 x : ℂ) * Dv x (0, 2) * (φ x : ℂ)) μHsB :=
    hiR 0
  have hiR1 : Integrable (fun x ↦ (bentSlope ψ 1 x : ℂ) * Dv x (1, 2) * (φ x : ℂ)) μHsB :=
    hiR 1
  have hsumL : (∫ x in halfSpace3,
      ∑ j : Fin 3, bentStokesDivPot ψ v x j * (partialDerivReal j φ x : ℂ)) =
      (∫ x in halfSpace3, (bentSlope ψ 0 x : ℂ) * v x 0 * (partialDerivReal 2 φ x : ℂ)) +
      ∫ x in halfSpace3, (bentSlope ψ 1 x : ℂ) * v x 1 * (partialDerivReal 2 φ x : ℂ) := by
    rw [← integral_add hiL0 hiL1]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [Fin.sum_univ_three, add_mul]
  have hsumR : (∫ x in halfSpace3, bentStokesDiv ψ Dv x * (φ x : ℂ)) =
      (∫ x in halfSpace3, (bentSlope ψ 0 x : ℂ) * Dv x (0, 2) * (φ x : ℂ)) +
      ∫ x in halfSpace3, (bentSlope ψ 1 x : ℂ) * Dv x (1, 2) * (φ x : ℂ) := by
    rw [← integral_add hiR0 hiR1]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [add_mul]
  have hc0 : ∫ x in halfSpace3, (bentSlope ψ 0 x : ℂ) * v x 0 * (partialDerivReal 2 φ x : ℂ) =
      -∫ x in halfSpace3, (bentSlope ψ 0 x : ℂ) * Dv x (0, 2) * (φ x : ℂ) := hcomp 0 φ hφ
  have hc1 : ∫ x in halfSpace3, (bentSlope ψ 1 x : ℂ) * v x 1 * (partialDerivReal 2 φ x : ℂ) =
      -∫ x in halfSpace3, (bentSlope ψ 1 x : ℂ) * Dv x (1, 2) * (φ x : ℂ) := hcomp 1 φ hφ
  rw [hsumL, hsumR, hc0, hc1]; ring

lemma bentStokesPerturb_props {q ε M : ℝ} (hq : 1 < q) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hM : 0 < M) {ψ : Euc2 → ℝ}
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    {Dp : Euclid3 → Vec3C}
    (hv : MemLp v (pQB q) μHsB) (hDv : MemLp Dv (pQB q) μHsB)
    (hD2v : MemLp D2v (pQB q) μHsB) (hDp : MemLp Dp (pQB q) μHsB)
    (hhess : HasWeakSpatialHessVec halfSpace3 v Dv D2v)
    (htrace : HasZeroDirichletTraceOn halfSpace3 q v Dv) :
    MemLp (bentStokesLap ψ Dv D2v) (pQB q) μHsB ∧
    MemLp (bentStokesPres ψ Dp) (pQB q) μHsB ∧
    MemLp (bentStokesDiv ψ Dv) (pQB q) μHsB ∧
    MemLp (bentStokesDivGrad ψ Dv D2v) (pQB q) μHsB ∧
    MemLp (bentStokesDivPot ψ v) (pQB q) μHsB ∧
    HasWeakGradScalarOn halfSpace3 (bentStokesDiv ψ Dv) (bentStokesDivGrad ψ Dv D2v) ∧
    HasDivWithZeroNormalTraceOnHalfSpace (bentStokesDivPot ψ v) (bentStokesDiv ψ Dv) ∧
    lpNorm (bentStokesLap ψ Dv D2v) (pQB q) μHsB ≤
      18 * ε * lpNorm D2v (pQB q) μHsB + 6 * M * lpNorm Dv (pQB q) μHsB ∧
    lpNorm (bentStokesPres ψ Dp) (pQB q) μHsB ≤ 2 * ε * lpNorm Dp (pQB q) μHsB ∧
    lpNorm (bentStokesDivGrad ψ Dv D2v) (pQB q) μHsB ≤
      6 * ε * lpNorm D2v (pQB q) μHsB + 6 * M * lpNorm Dv (pQB q) μHsB ∧
    lpNorm (bentStokesDivPot ψ v) (pQB q) μHsB ≤ 2 * ε * lpNorm v (pQB q) μHsB := by
  have hlip (α : Fin 2) := bentSlope_lipschitz hM hDψ_lip α
  have hsm (α : Fin 2) : AEStronglyMeasurable (bentSlope ψ α) μHsB :=
    (hlip α).continuous.aestronglyMeasurable
  have hbd_a (α : Fin 2) (x : Euclid3) := bentSlope_abs_le_bs hDψ_bd α x
  have ha_mul (α : Fin 2) {u : Euclid3 → ℂ} (hu : MemLp u (pQB q) μHsB) :=
    lpNorm_real_mul_le_bs hε.le (hsm α) (hbd_a α) hu
  have hld_mul (α : Fin 2) (k : Fin 3) {u : Euclid3 → ℂ} (hu : MemLp u (pQB q) μHsB) :=
    memLp_lineDeriv_mul isOpen_halfSpace3 (hlip α) hu k
  -- 1. bentStokesLap
  have hlap_j (j : Fin 3) :
      MemLp (fun x ↦ bentStokesLap ψ Dv D2v x j) (pQB q) μHsB ∧
        lpNorm (fun x ↦ bentStokesLap ψ Dv D2v x j) (pQB q) μHsB ≤
          6 * ε * lpNorm D2v (pQB q) μHsB + 2 * M * lpNorm Dv (pQB q) μHsB := by
    have h02 := ha_mul 0 (memLp_coord_bs hD2v (j, 0, 2))
    have h20 := ha_mul 0 (memLp_coord_bs hD2v (j, 2, 0))
    have h12 := ha_mul 1 (memLp_coord_bs hD2v (j, 1, 2))
    have h21 := ha_mul 1 (memLp_coord_bs hD2v (j, 2, 1))
    have h22_m : AEStronglyMeasurable (bentCoeff ψ 2 2) μHsB :=
      ((hlip 0).continuous.pow 2 |>.add ((hlip 1).continuous.pow 2)).aestronglyMeasurable
    have h22_bd (x : Euclid3) : |bentCoeff ψ 2 2 x| ≤ 2 * ε := by
      have hc22 : bentCoeff ψ 2 2 x = (bentSlope ψ 0 x) ^ 2 + (bentSlope ψ 1 x) ^ 2 := rfl
      rw [hc22]
      have h0 : (bentSlope ψ 0 x) ^ 2 ≤ ε := by nlinarith [abs_le.mp (hbd_a 0 x)]
      have h1 : (bentSlope ψ 1 x) ^ 2 ≤ ε := by nlinarith [abs_le.mp (hbd_a 1 x)]
      rw [abs_of_nonneg (by positivity)]; linarith
    have h22 := lpNorm_real_mul_le_bs (by linarith) h22_m h22_bd (memLp_coord_bs hD2v (j, 2, 2))
    have hd0 := hld_mul 0 0 (memLp_coord_bs hDv (j, 2))
    have hd1 := hld_mul 1 1 (memLp_coord_bs hDv (j, 2))
    have heq : (fun x ↦ bentStokesLap ψ Dv D2v x j) =
        fun x ↦ ((((((bentCoeff ψ 2 2 x : ℂ) * D2v x (j, 2, 2) -
          (bentSlope ψ 0 x : ℂ) * D2v x (j, 0, 2)) -
          (bentSlope ψ 0 x : ℂ) * D2v x (j, 2, 0)) -
          (bentSlope ψ 1 x : ℂ) * D2v x (j, 1, 2)) -
          (bentSlope ψ 1 x : ℂ) * D2v x (j, 2, 1)) -
          ((lineDeriv ℝ (bentSlope ψ 0) x (e3B 0) : ℝ) : ℂ) * Dv x (j, 2)) -
          ((lineDeriv ℝ (bentSlope ψ 1) x (e3B 1) : ℝ) : ℂ) * Dv x (j, 2) := by
      ext x
      have h00 : bentCoeff ψ 0 0 x = 0 := rfl
      have h01 : bentCoeff ψ 0 1 x = 0 := rfl
      have h02' : bentCoeff ψ 0 2 x = -bentSlope ψ 0 x := rfl
      have h10 : bentCoeff ψ 1 0 x = 0 := rfl
      have h11 : bentCoeff ψ 1 1 x = 0 := rfl
      have h12' : bentCoeff ψ 1 2 x = -bentSlope ψ 1 x := rfl
      have h20' : bentCoeff ψ 2 0 x = -bentSlope ψ 0 x := rfl
      have h21' : bentCoeff ψ 2 1 x = -bentSlope ψ 1 x := rfl
      simp only [bentStokesLap_apply, Fin.sum_univ_three, h00, h01, h02', h10, h11, h12',
        h20', h21', Complex.ofReal_zero, zero_mul, add_zero, zero_add, Complex.ofReal_neg,
        Complex.ofReal_add]
      ring
    rw [heq]
    let t0 : Euclid3 → ℂ := fun x ↦ (bentCoeff ψ 2 2 x : ℂ) * D2v x (j, 2, 2)
    let t1 : Euclid3 → ℂ := fun x ↦ (bentSlope ψ 0 x : ℂ) * D2v x (j, 0, 2)
    let t2 : Euclid3 → ℂ := fun x ↦ (bentSlope ψ 0 x : ℂ) * D2v x (j, 2, 0)
    let t3 : Euclid3 → ℂ := fun x ↦ (bentSlope ψ 1 x : ℂ) * D2v x (j, 1, 2)
    let t4 : Euclid3 → ℂ := fun x ↦ (bentSlope ψ 1 x : ℂ) * D2v x (j, 2, 1)
    let t5 : Euclid3 → ℂ := fun x ↦
      ((lineDeriv ℝ (bentSlope ψ 0) x (e3B 0) : ℝ) : ℂ) * Dv x (j, 2)
    let t6 : Euclid3 → ℂ := fun x ↦
      ((lineDeriv ℝ (bentSlope ψ 1) x (e3B 1) : ℝ) : ℂ) * Dv x (j, 2)
    let s1 : Euclid3 → ℂ := fun x ↦ t0 x - t1 x
    let s2 : Euclid3 → ℂ := fun x ↦ s1 x - t2 x
    let s3 : Euclid3 → ℂ := fun x ↦ s2 x - t3 x
    let s4 : Euclid3 → ℂ := fun x ↦ s3 x - t4 x
    let s5 : Euclid3 → ℂ := fun x ↦ s4 x - t5 x
    have hm1 : MemLp s1 (pQB q) μHsB := h22.1.sub h02.1
    have hm2 : MemLp s2 (pQB q) μHsB := hm1.sub h20.1
    have hm3 : MemLp s3 (pQB q) μHsB := hm2.sub h12.1
    have hm4 : MemLp s4 (pQB q) μHsB := hm3.sub h21.1
    have hm5 : MemLp s5 (pQB q) μHsB := hm4.sub hd0.1
    refine ⟨hm5.sub hd1.1, ?_⟩
    have hb1 : lpNorm s1 (pQB q) μHsB ≤ lpNorm t0 (pQB q) μHsB + lpNorm t1 (pQB q) μHsB :=
      lpNorm_sub_le_bs hq h22.1 h02.1
    have hb2 : lpNorm s2 (pQB q) μHsB ≤ lpNorm s1 (pQB q) μHsB + lpNorm t2 (pQB q) μHsB :=
      lpNorm_sub_le_bs hq hm1 h20.1
    have hb3 : lpNorm s3 (pQB q) μHsB ≤ lpNorm s2 (pQB q) μHsB + lpNorm t3 (pQB q) μHsB :=
      lpNorm_sub_le_bs hq hm2 h12.1
    have hb4 : lpNorm s4 (pQB q) μHsB ≤ lpNorm s3 (pQB q) μHsB + lpNorm t4 (pQB q) μHsB :=
      lpNorm_sub_le_bs hq hm3 h21.1
    have hb5 : lpNorm s5 (pQB q) μHsB ≤ lpNorm s4 (pQB q) μHsB + lpNorm t5 (pQB q) μHsB :=
      lpNorm_sub_le_bs hq hm4 hd0.1
    have hb6 : lpNorm (fun x ↦ s5 x - t6 x) (pQB q) μHsB ≤
        lpNorm s5 (pQB q) μHsB + lpNorm t6 (pQB q) μHsB := lpNorm_sub_le_bs hq hm5 hd1.1
    have hc1 := mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hD2v (j, 2, 2))
      (by linarith : 0 ≤ 2 * ε)
    have hc2 := mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hD2v (j, 0, 2)) hε.le
    have hc3 := mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hD2v (j, 2, 0)) hε.le
    have hc4 := mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hD2v (j, 1, 2)) hε.le
    have hc5 := mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hD2v (j, 2, 1)) hε.le
    have hc6 := mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hDv (j, 2)) hM.le
    have ht0 : lpNorm t0 (pQB q) μHsB ≤ 2 * ε * lpNorm (fun x ↦ D2v x (j, 2, 2)) (pQB q) μHsB :=
      h22.2
    have ht1 : lpNorm t1 (pQB q) μHsB ≤ ε * lpNorm (fun x ↦ D2v x (j, 0, 2)) (pQB q) μHsB := h02.2
    have ht2 : lpNorm t2 (pQB q) μHsB ≤ ε * lpNorm (fun x ↦ D2v x (j, 2, 0)) (pQB q) μHsB := h20.2
    have ht3 : lpNorm t3 (pQB q) μHsB ≤ ε * lpNorm (fun x ↦ D2v x (j, 1, 2)) (pQB q) μHsB := h12.2
    have ht4 : lpNorm t4 (pQB q) μHsB ≤ ε * lpNorm (fun x ↦ D2v x (j, 2, 1)) (pQB q) μHsB := h21.2
    have ht5 : lpNorm t5 (pQB q) μHsB ≤ M * lpNorm (fun x ↦ Dv x (j, 2)) (pQB q) μHsB := hd0.2
    have ht6 : lpNorm t6 (pQB q) μHsB ≤ M * lpNorm (fun x ↦ Dv x (j, 2)) (pQB q) μHsB := hd1.2
    change lpNorm (fun x ↦ s5 x - t6 x) (pQB q) μHsB ≤ _
    linarith
  have hlap_m : MemLp (bentStokesLap ψ Dv D2v) (pQB q) μHsB :=
    memLp_toLp_fin3_bs fun j ↦ (hlap_j j).1
  have hlap_bd : lpNorm (bentStokesLap ψ Dv D2v) (pQB q) μHsB ≤
      18 * ε * lpNorm D2v (pQB q) μHsB + 6 * M * lpNorm Dv (pQB q) μHsB := by
    have h := lpNorm_toLp_fin3_le_bs hq fun j ↦ (hlap_j j).1
    have hself : (fun x ↦ WithLp.toLp 2 fun j ↦ bentStokesLap ψ Dv D2v x j) =
        bentStokesLap ψ Dv D2v := by ext x j; rfl
    rw [hself, Fin.sum_univ_three] at h
    linarith [(hlap_j 0).2, (hlap_j 1).2, (hlap_j 2).2]
  -- 2. bentStokesPres
  have hp0 := ha_mul 0 (memLp_coord_bs hDp 2)
  have hp1 := ha_mul 1 (memLp_coord_bs hDp 2)
  have hpres_j (j : Fin 3) : MemLp (fun x ↦ bentStokesPres ψ Dp x j) (pQB q) μHsB := by
    fin_cases j
    · change MemLp (fun x ↦ bentStokesPres ψ Dp x 0) (pQB q) μHsB
      have heq : (fun x ↦ bentStokesPres ψ Dp x 0) =
          -(fun x ↦ (bentSlope ψ 0 x : ℂ) * Dp x 2) := by ext x; simp [bentStokesPres_apply]
      rw [heq]; exact hp0.1.neg
    · change MemLp (fun x ↦ bentStokesPres ψ Dp x 1) (pQB q) μHsB
      have heq : (fun x ↦ bentStokesPres ψ Dp x 1) =
          -(fun x ↦ (bentSlope ψ 1 x : ℂ) * Dp x 2) := by ext x; simp [bentStokesPres_apply]
      rw [heq]; exact hp1.1.neg
    · simp [bentStokesPres_apply]
  have hpres_m : MemLp (bentStokesPres ψ Dp) (pQB q) μHsB := memLp_toLp_fin3_bs hpres_j
  have hpres_bd : lpNorm (bentStokesPres ψ Dp) (pQB q) μHsB ≤ 2 * ε * lpNorm Dp (pQB q) μHsB := by
    have h := lpNorm_toLp_fin3_le_bs hq hpres_j
    have hself : (fun x ↦ WithLp.toLp 2 fun j ↦ bentStokesPres ψ Dp x j) =
        bentStokesPres ψ Dp := by ext x j; rfl
    rw [hself, Fin.sum_univ_three] at h
    have hn0 : lpNorm (fun x ↦ bentStokesPres ψ Dp x 0) (pQB q) μHsB =
        lpNorm (fun x ↦ (bentSlope ψ 0 x : ℂ) * Dp x 2) (pQB q) μHsB := by
      have heq : (fun x ↦ bentStokesPres ψ Dp x 0) = -(fun x ↦ (bentSlope ψ 0 x : ℂ) * Dp x 2) := by
        ext x; simp [bentStokesPres_apply]
      rw [heq, lpNorm, lpNorm, eLpNorm_neg]
    have hn1 : lpNorm (fun x ↦ bentStokesPres ψ Dp x 1) (pQB q) μHsB =
        lpNorm (fun x ↦ (bentSlope ψ 1 x : ℂ) * Dp x 2) (pQB q) μHsB := by
      have heq : (fun x ↦ bentStokesPres ψ Dp x 1) = -(fun x ↦ (bentSlope ψ 1 x : ℂ) * Dp x 2) := by
        ext x; simp [bentStokesPres_apply]
      rw [heq, lpNorm, lpNorm, eLpNorm_neg]
    have hn2 : lpNorm (fun x ↦ bentStokesPres ψ Dp x 2) (pQB q) μHsB = 0 := by
      simp [bentStokesPres_apply, lpNorm]
    have hc := mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hDp 2) hε.le
    linarith [hp0.2, hp1.2]
  -- 3. bentStokesDiv
  have hdiv_m : MemLp (bentStokesDiv ψ Dv) (pQB q) μHsB :=
    (ha_mul 0 (memLp_coord_bs hDv (0, 2))).1.add (ha_mul 1 (memLp_coord_bs hDv (1, 2))).1
  -- 4. bentStokesDivGrad
  have hdg_k (k : Fin 3) :
      MemLp (fun x ↦ bentStokesDivGrad ψ Dv D2v x k) (pQB q) μHsB ∧
        lpNorm (fun x ↦ bentStokesDivGrad ψ Dv D2v x k) (pQB q) μHsB ≤
          2 * ε * lpNorm D2v (pQB q) μHsB + 2 * M * lpNorm Dv (pQB q) μHsB := by
    have ha0 := ha_mul 0 (memLp_coord_bs hD2v (0, 2, k))
    have hd0 := hld_mul 0 k (memLp_coord_bs hDv (0, 2))
    have ha1 := ha_mul 1 (memLp_coord_bs hD2v (1, 2, k))
    have hd1 := hld_mul 1 k (memLp_coord_bs hDv (1, 2))
    have hm0 := ha0.1.add hd0.1
    have hm1 := ha1.1.add hd1.1
    refine ⟨hm0.add hm1, ?_⟩
    have hb0 := lpNorm_add_le_bs hq ha0.1 hd0.1
    have hb1 := lpNorm_add_le_bs hq ha1.1 hd1.1
    have hb2 := lpNorm_add_le_bs hq hm0 hm1
    have hc0 := mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hD2v (0, 2, k)) hε.le
    have hc1 := mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hD2v (1, 2, k)) hε.le
    have hc2 := mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hDv (0, 2)) hM.le
    have hc3 := mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hDv (1, 2)) hM.le
    have hd0' : lpNorm (fun x ↦ ((lineDeriv ℝ (bentSlope ψ 0) x (e3B k) : ℝ) : ℂ) * Dv x (0, 2))
        (pQB q) μHsB ≤ M * lpNorm (fun x ↦ Dv x (0, 2)) (pQB q) μHsB := hd0.2
    have hd1' : lpNorm (fun x ↦ ((lineDeriv ℝ (bentSlope ψ 1) x (e3B k) : ℝ) : ℂ) * Dv x (1, 2))
        (pQB q) μHsB ≤ M * lpNorm (fun x ↦ Dv x (1, 2)) (pQB q) μHsB := hd1.2
    have hself : (fun x ↦ bentStokesDivGrad ψ Dv D2v x k) =
        fun x ↦ ((bentSlope ψ 0 x : ℂ) * D2v x (0, 2, k) +
          ((lineDeriv ℝ (bentSlope ψ 0) x (e3B k) : ℝ) : ℂ) * Dv x (0, 2)) +
        ((bentSlope ψ 1 x : ℂ) * D2v x (1, 2, k) +
          ((lineDeriv ℝ (bentSlope ψ 1) x (e3B k) : ℝ) : ℂ) * Dv x (1, 2)) := rfl
    rw [hself]
    dsimp only [hm0, hm1] at hb2
    have hb2' : lpNorm (fun x ↦ ((bentSlope ψ 0 x : ℂ) * D2v x (0, 2, k) +
          ((lineDeriv ℝ (bentSlope ψ 0) x (e3B k) : ℝ) : ℂ) * Dv x (0, 2)) +
        ((bentSlope ψ 1 x : ℂ) * D2v x (1, 2, k) +
          ((lineDeriv ℝ (bentSlope ψ 1) x (e3B k) : ℝ) : ℂ) * Dv x (1, 2))) (pQB q) μHsB ≤
        lpNorm (fun x ↦ (bentSlope ψ 0 x : ℂ) * D2v x (0, 2, k) +
          ((lineDeriv ℝ (bentSlope ψ 0) x (e3B k) : ℝ) : ℂ) * Dv x (0, 2)) (pQB q) μHsB +
        lpNorm (fun x ↦ (bentSlope ψ 1 x : ℂ) * D2v x (1, 2, k) +
          ((lineDeriv ℝ (bentSlope ψ 1) x (e3B k) : ℝ) : ℂ) * Dv x (1, 2)) (pQB q) μHsB := hb2
    linarith [ha0.2, hd0', ha1.2, hd1']
  have hdg_m : MemLp (bentStokesDivGrad ψ Dv D2v) (pQB q) μHsB :=
    memLp_toLp_fin3_bs fun k ↦ (hdg_k k).1
  have hdg_bd : lpNorm (bentStokesDivGrad ψ Dv D2v) (pQB q) μHsB ≤
      6 * ε * lpNorm D2v (pQB q) μHsB + 6 * M * lpNorm Dv (pQB q) μHsB := by
    have h := lpNorm_toLp_fin3_le_bs hq fun k ↦ (hdg_k k).1
    have hself : (fun x ↦ WithLp.toLp 2 fun k ↦ bentStokesDivGrad ψ Dv D2v x k) =
        bentStokesDivGrad ψ Dv D2v := by ext x k; rfl
    rw [hself, Fin.sum_univ_three] at h
    linarith [(hdg_k 0).2, (hdg_k 1).2, (hdg_k 2).2]
  -- 5. bentStokesDivPot
  have hpot0 := ha_mul 0 (memLp_coord_bs hv 0)
  have hpot1 := ha_mul 1 (memLp_coord_bs hv 1)
  have hpot_j (j : Fin 3) : MemLp (fun x ↦ bentStokesDivPot ψ v x j) (pQB q) μHsB := by
    fin_cases j
    · simp [bentStokesDivPot_apply]
    · simp [bentStokesDivPot_apply]
    · exact hpot0.1.add hpot1.1
  have hpot_m : MemLp (bentStokesDivPot ψ v) (pQB q) μHsB := memLp_toLp_fin3_bs hpot_j
  have hpot_bd : lpNorm (bentStokesDivPot ψ v) (pQB q) μHsB ≤ 2 * ε * lpNorm v (pQB q) μHsB := by
    have h := lpNorm_toLp_fin3_le_bs hq hpot_j
    have hself : (fun x ↦ WithLp.toLp 2 fun j ↦ bentStokesDivPot ψ v x j) =
        bentStokesDivPot ψ v := by ext x j; rfl
    rw [hself, Fin.sum_univ_three] at h
    have hn0 : lpNorm (fun x ↦ bentStokesDivPot ψ v x 0) (pQB q) μHsB = 0 := by
      simp [bentStokesDivPot_apply, lpNorm]
    have hn1 : lpNorm (fun x ↦ bentStokesDivPot ψ v x 1) (pQB q) μHsB = 0 := by
      simp [bentStokesDivPot_apply, lpNorm]
    have hn2 : lpNorm (fun x ↦ bentStokesDivPot ψ v x 2) (pQB q) μHsB ≤
        lpNorm (fun x ↦ (bentSlope ψ 0 x : ℂ) * v x 0) (pQB q) μHsB +
        lpNorm (fun x ↦ (bentSlope ψ 1 x : ℂ) * v x 1) (pQB q) μHsB :=
      lpNorm_add_le_bs hq hpot0.1 hpot1.1
    have hc0 := mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hv 0) hε.le
    have hc1 := mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs hv 1) hε.le
    linarith [hpot0.2, hpot1.2]
  -- 6. HasWeakGradScalarOn for bentStokesDiv
  have hgrad_div : HasWeakGradScalarOn halfSpace3 (bentStokesDiv ψ Dv)
      (bentStokesDivGrad ψ Dv D2v) := fun k ↦
    (hasComplexWeakDeriv_lipschitz_mul_on isOpen_halfSpace3 (hlip 0) (hhess.2 0 2 k).2).add
      (hasComplexWeakDeriv_lipschitz_mul_on isOpen_halfSpace3 (hlip 1) (hhess.2 1 2 k).2)
  -- 7. HasDivWithZeroNormalTraceOnHalfSpace for bentStokesDivPot
  have hdiv_pot := hasDivWithZeroNormalTraceOnHalfSpace_bentStokesDivPot hq hε hM hDψ_bd hDψ_lip
    hv hDv htrace
  exact ⟨hlap_m, hpres_m, hdiv_m, hdg_m, hpot_m, hgrad_div, hdiv_pot,
    hlap_bd, hpres_bd, hdg_bd, hpot_bd⟩

lemma bentStokes_contraction_bound {q C_hs ε M : ℝ} {lam : ℂ}
    (hq : 1 < q) (hC : 0 < C_hs) (hε : 0 < ε) (hε_le : ε ≤ min 1 (1 / (48 * C_hs)))
    (hM : 0 < M) (hlam_ge : (24 * C_hs * M) ^ 2 + 1 ≤ lam.re) {ψ : Euc2 → ℝ}
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ ε)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    {Dp : Euclid3 → Vec3C}
    (hv : MemLp v (pQB q) μHsB) (hDv : MemLp Dv (pQB q) μHsB)
    (hD2v : MemLp D2v (pQB q) μHsB) (hDp : MemLp Dp (pQB q) μHsB)
    (hhess : HasWeakSpatialHessVec halfSpace3 v Dv D2v)
    (htrace : HasZeroDirichletTraceOn halfSpace3 q v Dv) :
    C_hs * (lpNorm (fun x ↦ bentStokesLap ψ Dv D2v x - bentStokesPres ψ Dp x) (pQB q) μHsB +
        lpNorm (bentStokesDivGrad ψ Dv D2v) (pQB q) μHsB +
        ‖lam‖ * lpNorm (bentStokesDivPot ψ v) (pQB q) μHsB) ≤
      (1 / 2 : ℝ) * (‖lam‖ * lpNorm v (pQB q) μHsB +
        Real.sqrt ‖lam‖ * lpNorm Dv (pQB q) μHsB +
        lpNorm D2v (pQB q) μHsB + lpNorm Dp (pQB q) μHsB) := by
  have hε1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  have hεC : ε ≤ 1 / (48 * C_hs) := hε_le.trans (min_le_right _ _)
  have h48 : 48 * C_hs * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hεC (by positivity : 0 ≤ 48 * C_hs)
    rwa [mul_one_div_cancel (by positivity)] at this
  have hlam_norm : (24 * C_hs * M) ^ 2 ≤ ‖lam‖ := by
    have hre : lam.re ≤ ‖lam‖ := Complex.re_le_norm lam
    linarith
  have hsqrt : 24 * C_hs * M ≤ Real.sqrt ‖lam‖ := by
    have h := Real.sqrt_le_sqrt hlam_norm
    rwa [Real.sqrt_sq (by positivity)] at h
  obtain ⟨hlap_m, hpres_m, _, _, _, _, _, hlap_bd, hpres_bd, hdg_bd, hpot_bd⟩ :=
    bentStokesPerturb_props hq hε hε1 hM hDψ_bd hDψ_lip hv hDv hD2v hDp hhess htrace
  have hsub := lpNorm_sub_le_bs hq hlap_m hpres_m
  have hpot_lam := mul_le_mul_of_nonneg_left hpot_bd (norm_nonneg lam)
  have hnn_v : 0 ≤ lpNorm v (pQB q) μHsB := ENNReal.toReal_nonneg
  have hnn_Dv : 0 ≤ lpNorm Dv (pQB q) μHsB := ENNReal.toReal_nonneg
  have hnn_D2v : 0 ≤ lpNorm D2v (pQB q) μHsB := ENNReal.toReal_nonneg
  have hnn_Dp : 0 ≤ lpNorm Dp (pQB q) μHsB := ENNReal.toReal_nonneg
  have hsum : lpNorm (fun x ↦ bentStokesLap ψ Dv D2v x - bentStokesPres ψ Dp x) (pQB q) μHsB +
      lpNorm (bentStokesDivGrad ψ Dv D2v) (pQB q) μHsB +
      ‖lam‖ * lpNorm (bentStokesDivPot ψ v) (pQB q) μHsB ≤
      2 * ε * (‖lam‖ * lpNorm v (pQB q) μHsB) +
      12 * M * lpNorm Dv (pQB q) μHsB +
      24 * ε * lpNorm D2v (pQB q) μHsB +
      2 * ε * lpNorm Dp (pQB q) μHsB := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum hC.le
  have h1 : C_hs * (2 * ε * (‖lam‖ * lpNorm v (pQB q) μHsB)) ≤
      (1 / 2) * (‖lam‖ * lpNorm v (pQB q) μHsB) := by
    have : 2 * C_hs * ε ≤ 1 / 2 := by nlinarith
    have hnn : 0 ≤ ‖lam‖ * lpNorm v (pQB q) μHsB := mul_nonneg (norm_nonneg _) hnn_v
    nlinarith
  have h2 : C_hs * (12 * M * lpNorm Dv (pQB q) μHsB) ≤
      (1 / 2) * (Real.sqrt ‖lam‖ * lpNorm Dv (pQB q) μHsB) := by
    have : 12 * C_hs * M ≤ (1 / 2) * Real.sqrt ‖lam‖ := by linarith
    nlinarith
  have h3 : C_hs * (24 * ε * lpNorm D2v (pQB q) μHsB) ≤ (1 / 2) * lpNorm D2v (pQB q) μHsB := by
    have : 24 * C_hs * ε ≤ 1 / 2 := by linarith
    nlinarith
  have h4 : C_hs * (2 * ε * lpNorm Dp (pQB q) μHsB) ≤ (1 / 2) * lpNorm Dp (pQB q) μHsB := by
    have : 2 * C_hs * ε ≤ 1 / 2 := by nlinarith
    nlinarith
  linarith

end PerturbationBounds


end TauCeti.PDE
