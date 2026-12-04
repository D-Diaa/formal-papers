module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BdrySobolev
public import PaperLib.Analysis.MicrolocalRadialPropagation.CylDiffeo

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square

/-!
# Melrose $\mathrm{b}$-Chart Atlases and Interior Chart Localization

Builds the geometric chart atlas and smooth interior localization/reconstruction machinery for
Melrose's weighted $\mathrm{b}$-Sobolev spaces $H_{\mathrm{b}}^{r, \ell}(X)$ on a compact smooth
$(n + 1)$-manifold with boundary $(X, \rho)$ equipped with a collar `c : RhoCollar ρ` and a
collar-product Riemannian metric:

1. **Radial quadratic cutoffs and iterated $\rho$-division**: normalized radial transition pair
   `radCut0`, `radCut1` satisfying $\chi_0^2 + \chi_1^2 = 1$ with $\mathrm{tsupport}\,\chi_0
   \subseteq \{\rho < \varepsilon / 4\}$ and $\mathrm{tsupport}\,\chi_1 \subseteq \{0 < \rho\}$,
   bounded derivatives of eventually-constant 1D functions, and iterated division `divRhoPow`.
2. **$\mathrm{b}$-chart atlas (`BChartAtlas`)**: finite interior chart quadratic partition
   covering $\{\varepsilon / 10 \le \rho\}$ paired with a boundary `ClosedChartCover` of
   $\partial X$.
3. **Interior chart localization and reconstruction**: volume-weighted interior localization
   `bIntLocSchwartz` and reconstruction `bIntReconSmooth` into $\dot{C}^\infty(X; \mathbb{C})$.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace Manifold Topology SchwartzMap
open Bundle MeasureTheory Set Filter

noncomputable section

namespace Microlocal

universe u

/-! ### Section 1: Eventually-Constant Derivative Bounds, Radial Cutoffs, and `divRhoPow` -/

section RadialCutoff

/-- A smooth function `ℝ → ℂ` that is constant on `(-∞, a]` and on `[b, ∞)` has uniformly
bounded derivatives of every order on `ℝ`. -/
lemma bounded_derivs_of_eventually_const {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {a b : ℝ}
    (ha : ∀ x ≤ a, f x = f a) (hb : ∀ x ≥ b, f x = f b) :
    ∀ m : ℕ, ∃ C : ℝ, ∀ x : ℝ, ‖iteratedFDeriv ℝ m f x‖ ≤ C := by
  intro m
  let B := max a b
  have haB : a ≤ B := le_max_left a b
  have hbB : b ≤ B := le_max_right a b
  have hcont : Continuous (fun x : ℝ ↦ ‖iteratedFDeriv ℝ m f x‖) :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc (a := a) (b := B).exists_bound_of_continuousOn hcont.continuousOn
  cases m with
  | zero =>
    refine ⟨max M (max ‖f a‖ ‖f b‖), fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero]
    by_cases hxa : x ≤ a
    · rw [ha x hxa]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · by_cases hxb : B ≤ x
      · rw [hb x (hbB.trans hxb)]
        exact (le_max_right _ _).trans (le_max_right _ _)
      · push Not at hxa hxb
        have hxmem : x ∈ Icc a B := ⟨hxa.le, hxb.le⟩
        have hxM := hM x hxmem
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_iteratedFDeriv_zero] at hxM
        exact hxM.trans (le_max_left _ _)
  | succ k =>
    refine ⟨max M 0, fun x ↦ ?_⟩
    by_cases hxa : x < a
    · have hev : f =ᶠ[𝓝 x] fun _ ↦ f a :=
        Filter.eventually_of_mem (Iio_mem_nhds hxa) fun y hy ↦ ha y (le_of_lt hy)
      rw [(hev.iteratedFDeriv ℝ (k + 1)).eq_of_nhds,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
      exact le_max_right _ _
    · by_cases hxb : B < x
      · have hev : f =ᶠ[𝓝 x] fun _ ↦ f b :=
          Filter.eventually_of_mem (Ioi_mem_nhds hxb) fun y hy ↦ hb y (hbB.trans (le_of_lt hy))
        rw [(hev.iteratedFDeriv ℝ (k + 1)).eq_of_nhds,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
        exact le_max_right _ _
      · push Not at hxa hxb
        have hxM := hM x ⟨hxa, hxb⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hxM
        exact hxM.trans (le_max_left _ _)

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Smooth transition equal to `1` for `t ≤ c.eps / 10` and `0` for `t ≥ c.eps / 5`. -/
def radTransVal (c : RhoCollar ρ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((c.eps / 5 - t) / (c.eps / 10))

/-- Strictly positive quadratic normalization denominator `√(a² + (1 - a)²) ≥ √(1/2)`. -/
def radNormDenom (c : RhoCollar ρ) (t : ℝ) : ℝ :=
  √((radTransVal c t) ^ 2 + (1 - radTransVal c t) ^ 2)

/-- Normalized collar radial cutoff equal to `1` on `t ≤ c.eps / 10` and `0` on `t ≥ c.eps / 5`. -/
def radCutVal0 (c : RhoCollar ρ) (t : ℝ) : ℝ :=
  radTransVal c t / radNormDenom c t

/-- Normalized interior radial cutoff equal to `0` on `t ≤ c.eps / 10` and `1` on `t ≥ c.eps / 5`.
-/
def radCutVal1 (c : RhoCollar ρ) (t : ℝ) : ℝ :=
  (1 - radTransVal c t) / radNormDenom c t

lemma radTransVal_nonneg (c : RhoCollar ρ) (t : ℝ) : 0 ≤ radTransVal c t :=
  Real.smoothTransition.nonneg _

lemma radTransVal_le_one (c : RhoCollar ρ) (t : ℝ) : radTransVal c t ≤ 1 :=
  Real.smoothTransition.le_one _

lemma radTransVal_eq_one_of_le (c : RhoCollar ρ) {t : ℝ} (ht : t ≤ c.eps / 10) :
    radTransVal c t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hpos : 0 < c.eps / 10 := by linarith [c.eps_pos]
  rw [one_le_div hpos]
  linarith

lemma radTransVal_eq_zero_of_le (c : RhoCollar ρ) {t : ℝ} (ht : c.eps / 5 ≤ t) :
    radTransVal c t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hpos : 0 < c.eps / 10 := by linarith [c.eps_pos]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le

lemma radNormDenom_sq_pos (c : RhoCollar ρ) (t : ℝ) :
    0 < (radTransVal c t) ^ 2 + (1 - radTransVal c t) ^ 2 := by
  nlinarith [sq_nonneg (radTransVal c t - 1 / 2)]

lemma radNormDenom_pos (c : RhoCollar ρ) (t : ℝ) : 0 < radNormDenom c t :=
  Real.sqrt_pos.mpr (radNormDenom_sq_pos c t)

lemma contDiff_radTransVal (c : RhoCollar ρ) : ContDiff ℝ ∞ (radTransVal c) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

lemma contDiff_radNormDenom (c : RhoCollar ρ) : ContDiff ℝ ∞ (radNormDenom c) := by
  have hinner : ContDiff ℝ ∞ (fun t ↦ (radTransVal c t) ^ 2 + (1 - radTransVal c t) ^ 2) :=
    ((contDiff_radTransVal c).pow 2).add ((contDiff_const.sub (contDiff_radTransVal c)).pow 2)
  exact hinner.sqrt fun t ↦ (radNormDenom_sq_pos c t).ne'

lemma contDiff_radCutVal0 (c : RhoCollar ρ) : ContDiff ℝ ∞ (radCutVal0 c) :=
  (contDiff_radTransVal c).div (contDiff_radNormDenom c) fun t ↦ (radNormDenom_pos c t).ne'

lemma contDiff_radCutVal1 (c : RhoCollar ρ) : ContDiff ℝ ∞ (radCutVal1 c) :=
  (contDiff_const.sub (contDiff_radTransVal c)).div (contDiff_radNormDenom c) fun t ↦
    (radNormDenom_pos c t).ne'

lemma radCutVal0_nonneg (c : RhoCollar ρ) (t : ℝ) : 0 ≤ radCutVal0 c t :=
  div_nonneg (radTransVal_nonneg c t) (radNormDenom_pos c t).le

lemma radCutVal1_nonneg (c : RhoCollar ρ) (t : ℝ) : 0 ≤ radCutVal1 c t :=
  div_nonneg (sub_nonneg.mpr (radTransVal_le_one c t)) (radNormDenom_pos c t).le

@[simp] lemma radCutVal0_sq_add_radCutVal1_sq (c : RhoCollar ρ) (t : ℝ) :
    (radCutVal0 c t) ^ 2 + (radCutVal1 c t) ^ 2 = 1 := by
  have hpos := radNormDenom_sq_pos c t
  have hsq : (radNormDenom c t) ^ 2 = (radTransVal c t) ^ 2 + (1 - radTransVal c t) ^ 2 :=
    Real.sq_sqrt hpos.le
  simp only [radCutVal0, radCutVal1, div_pow, ← add_div, hsq]
  exact div_self hpos.ne'

lemma radCutVal0_eq_one_of_le (c : RhoCollar ρ) {t : ℝ} (ht : t ≤ c.eps / 10) :
    radCutVal0 c t = 1 := by
  simp [radCutVal0, radNormDenom, radTransVal_eq_one_of_le c ht]

lemma radCutVal1_eq_zero_of_le (c : RhoCollar ρ) {t : ℝ} (ht : t ≤ c.eps / 10) :
    radCutVal1 c t = 0 := by
  simp [radCutVal1, radTransVal_eq_one_of_le c ht]

lemma radCutVal0_eq_zero_of_le (c : RhoCollar ρ) {t : ℝ} (ht : c.eps / 5 ≤ t) :
    radCutVal0 c t = 0 := by
  simp [radCutVal0, radTransVal_eq_zero_of_le c ht]

lemma radCutVal1_eq_one_of_le (c : RhoCollar ρ) {t : ℝ} (ht : c.eps / 5 ≤ t) :
    radCutVal1 c t = 1 := by
  simp [radCutVal1, radNormDenom, radTransVal_eq_zero_of_le c ht]

lemma bounded_derivs_radCutVal0_exp (c : RhoCollar ρ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (radCutVal0 c (Real.exp x) : ℂ)) ∧
      ∀ m : ℕ, ∃ C : ℝ, ∀ x : ℝ,
        ‖iteratedFDeriv ℝ m (fun y : ℝ ↦ (radCutVal0 c (Real.exp y) : ℂ)) x‖ ≤ C := by
  have hcd : ContDiff ℝ ∞ (fun x : ℝ ↦ (radCutVal0 c (Real.exp x) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_radCutVal0 c).comp Real.contDiff_exp)
  refine ⟨hcd, bounded_derivs_of_eventually_const hcd
    (a := Real.log (c.eps / 10)) (b := Real.log (c.eps / 5)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · have hpos : 0 < c.eps / 10 := by linarith [c.eps_pos]
    have h1 : Real.exp x ≤ c.eps / 10 := by
      calc Real.exp x ≤ Real.exp (Real.log (c.eps / 10)) := Real.exp_le_exp.mpr hx
        _ = c.eps / 10 := Real.exp_log hpos
    rw [Real.exp_log hpos, radCutVal0_eq_one_of_le c h1, radCutVal0_eq_one_of_le c le_rfl]
  · have hpos : 0 < c.eps / 5 := by linarith [c.eps_pos]
    have h1 : c.eps / 5 ≤ Real.exp x := by
      calc c.eps / 5 = Real.exp (Real.log (c.eps / 5)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp x := Real.exp_le_exp.mpr hx
    rw [Real.exp_log hpos, radCutVal0_eq_zero_of_le c h1, radCutVal0_eq_zero_of_le c le_rfl]

/-- Smooth collar radial cutoff on `X`: `1` on `{ρ ≤ c.eps / 10}`, `0` on `{ρ ≥ c.eps / 5}`. -/
def radCut0 (c : RhoCollar ρ) : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
  ⟨fun x ↦ radCutVal0 c (ρ x), (contDiff_radCutVal0 c).contMDiff.comp ρ.contMDiff⟩

/-- Smooth interior radial cutoff on `X`: `0` on `{ρ ≤ c.eps / 10}`, `1` on `{ρ ≥ c.eps / 5}`. -/
def radCut1 (c : RhoCollar ρ) : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
  ⟨fun x ↦ radCutVal1 c (ρ x), (contDiff_radCutVal1 c).contMDiff.comp ρ.contMDiff⟩

@[simp] lemma radCut0_apply (c : RhoCollar ρ) (x : X) : radCut0 c x = radCutVal0 c (ρ x) := rfl

@[simp] lemma radCut1_apply (c : RhoCollar ρ) (x : X) : radCut1 c x = radCutVal1 c (ρ x) := rfl

lemma radCut0_sq_add_radCut1_sq (c : RhoCollar ρ) (x : X) :
    (radCut0 c x) ^ 2 + (radCut1 c x) ^ 2 = 1 :=
  radCutVal0_sq_add_radCutVal1_sq c (ρ x)

lemma tsupport_radCut0_subset_le (c : RhoCollar ρ) :
    tsupport (radCut0 c : X → ℝ) ⊆ {x : X | ρ x ≤ c.eps / 5} := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_le ρ.contMDiff.continuous continuous_const)
  by_contra hlt
  exact hx (radCutVal0_eq_zero_of_le c (le_of_not_ge hlt))

lemma tsupport_radCut0_subset_collarSub (c : RhoCollar ρ) :
    tsupport (radCut0 c : X → ℝ) ⊆ {x : X | ρ x < c.eps / 4} :=
  (tsupport_radCut0_subset_le c).trans fun x hx ↦ by
    change ρ x < c.eps / 4
    have hle : ρ x ≤ c.eps / 5 := hx
    linarith [c.eps_pos]

lemma tsupport_radCut1_subset_ge (c : RhoCollar ρ) :
    tsupport (radCut1 c : X → ℝ) ⊆ {x : X | c.eps / 10 ≤ ρ x} := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_le continuous_const ρ.contMDiff.continuous)
  by_contra hlt
  exact hx (radCutVal1_eq_zero_of_le c (le_of_not_ge hlt))

lemma tsupport_radCut1_subset_pos (c : RhoCollar ρ) :
    tsupport (radCut1 c : X → ℝ) ⊆ {x : X | 0 < ρ x} :=
  (tsupport_radCut1_subset_ge c).trans fun x hx ↦ by
    change 0 < ρ x
    have hge : c.eps / 10 ≤ ρ x := hx
    linarith [c.eps_pos]

/-- Iterated division by `ρ^N` on `vanishingToInfiniteOrder ρ`. -/
def divRhoPow (hρ : IsSmoothBoundaryDefFun ρ) (N : ℕ) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ :=
  (divRho hρ) ^ N

lemma mul_pow_divRhoPow (hρ : IsSmoothBoundaryDefFun ρ)
    (N : ℕ) (u : vanishingToInfiniteOrder ρ) :
    (ContMDiffMap.ofReal ρ) ^ N * (divRhoPow hρ N u).1 = u.1 := by
  induction N with
  | zero =>
    simp [divRhoPow]
  | succ k ih =>
    have hstep : divRhoPow hρ (k + 1) u = divRho hρ (divRhoPow hρ k u) := by
      simp [divRhoPow, pow_succ']
    rw [hstep, pow_succ, mul_assoc, mul_divRho hρ, ih]

lemma apply_eq_pow_mul_divRhoPow (hρ : IsSmoothBoundaryDefFun ρ)
    (N : ℕ) (u : vanishingToInfiniteOrder ρ) (x : X) :
    u.1 x = ((ρ x : ℂ) ^ N) * (divRhoPow hρ N u).1 x := by
  have h := congrArg (fun f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦ f x) (mul_pow_divRhoPow hρ N u)
  simpa only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_pow, Pi.pow_apply,
    ContMDiffMap.ofReal_apply] using h.symm

end RadialCutoff

/-! ### Section 2: `BChartAtlas` Structure and Existence -/

section BChartAtlasDef

/-- Finite chart atlas on a compact manifold with boundary `(X, ρ)` equipped with a collar
`c : RhoCollar ρ`: a quadratic smooth partition of unity covering `{c.eps / 10 ≤ ρ}` subordinate
to interior chart neighborhoods, paired with a boundary `ClosedChartCover` of `∂X`. -/
structure BChartAtlas {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
    {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (c : RhoCollar ρ) where
  /-- Number of interior charts covering `{c.eps / 10 ≤ ρ}`. -/
  intCount : ℕ
  /-- Center points of the interior charts. -/
  intCenter : Fin intCount → X
  /-- Smooth non-negative quadratic partition cutoffs supported inside interior chart domains. -/
  intCutoff : Fin intCount → C^∞⟮𝓡∂ (n + 1), X; ℝ⟯
  intCutoff_nonneg : ∀ a x, 0 ≤ intCutoff a x
  tsupport_intCutoff_subset : ∀ a,
    tsupport (intCutoff a : X → ℝ) ⊆
      (chartAt (EuclideanHalfSpace (n + 1)) (intCenter a)).source ∩ {x : X | 0 < ρ x}
  sum_intCutoff_sq : ∀ x : X, c.eps / 10 ≤ ρ x → ∑ a : Fin intCount, (intCutoff a x) ^ 2 = 1
  /-- Finite chart cover of the compact boundary manifold `∂X`. -/
  bdryCov : ClosedChartCover n ↥((𝓡∂ (n + 1)).boundary X)

/-- Existence of a finite `BChartAtlas c` on any compact smooth manifold with boundary `(X, ρ)`
(handling both `IsEmpty X` and `Nonempty X`). -/
theorem exists_bChartAtlas {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
    {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) :
    Nonempty (BChartAtlas c) := by
  have _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
  obtain ⟨bdryCov⟩ := exists_closedChartCover (n := n) (M := ↥((𝓡∂ (n + 1)).boundary X))
  let K : Set X := {x : X | c.eps / 10 ≤ ρ x}
  have hK_closed : IsClosed K := isClosed_le continuous_const ρ.contMDiff.continuous
  have hK_cpt : IsCompact K := hK_closed.isCompact
  have hopen : ∀ x : X,
      IsOpen ((chartAt (EuclideanHalfSpace (n + 1)) x).source ∩ {y : X | 0 < ρ y}) := fun x ↦
    (chartAt (EuclideanHalfSpace (n + 1)) x).open_source.inter
      (isOpen_lt continuous_const ρ.contMDiff.continuous)
  obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover
    (fun x : X ↦ (chartAt (EuclideanHalfSpace (n + 1)) x).source ∩ {y : X | 0 < ρ y}) hopen
    fun x hx ↦ Set.mem_iUnion.mpr ⟨x, mem_chart_source _ x, by
      change 0 < ρ x
      have hge : c.eps / 10 ≤ ρ x := hx
      linarith [c.eps_pos]⟩
  let eFin : s ≃ Fin s.card := s.equivFin
  let ctr : Fin s.card → X := fun a ↦ (eFin.symm a).1
  have hcov : K ⊆ ⋃ a : Fin s.card,
      ((chartAt (EuclideanHalfSpace (n + 1)) (ctr a)).source ∩ {y : X | 0 < ρ y}) := by
    intro x hx
    have hmem := hs hx
    simp only [Set.mem_iUnion] at hmem ⊢
    rcases hmem with ⟨y, hy, hxy⟩
    exact ⟨eFin ⟨y, hy⟩, by simpa [ctr] using hxy⟩
  obtain ⟨pou, hpou_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ (n + 1)) hK_closed
    (fun a : Fin s.card ↦
      (chartAt (EuclideanHalfSpace (n + 1)) (ctr a)).source ∩ {y : X | 0 < ρ y})
    (fun a ↦ hopen (ctr a)) hcov
  refine ⟨{
    intCount := s.card
    intCenter := ctr
    intCutoff := fun a ↦ pou.sqrtNormalized a
    intCutoff_nonneg := fun a x ↦ pou.sqrtNormalized_nonneg a x
    tsupport_intCutoff_subset := fun a ↦ hpou_sub.tsupport_sqrtNormalized_subset a
    sum_intCutoff_sq := fun x hx ↦ by
      have h := pou.sum_sq_sqrtNormalized_eq_one hx
      rwa [finsum_eq_sum_of_fintype] at h
    bdryCov := bdryCov }⟩

end BChartAtlasDef

/-! ### Section 3: Interior Chart Localization and Reconstruction -/

section InteriorCharts

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Open image of the interior part of `chartAt α` inside `CoordinateSpace (n + 1)`. -/
def intChartOpen (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) (α : X) : Set (TauCeti.CoordinateSpace (n + 1)) :=
  extChartAt (𝓡∂ (n + 1)) α ''
    ((chartAt (EuclideanHalfSpace (n + 1)) α).source ∩ {x : X | 0 < ρ x})

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
lemma isOpen_intChartOpen (hρ : IsSmoothBoundaryDefFun ρ) (α : X) :
    IsOpen (intChartOpen ρ α) := by
  have hopen_tgt : IsOpen (chartAt (EuclideanHalfSpace (n + 1)) α).target :=
    (chartAt (EuclideanHalfSpace (n + 1)) α).open_target
  rw [isOpen_induced_iff] at hopen_tgt
  rcases hopen_tgt with ⟨W, hW, hWt⟩
  have hEq : intChartOpen ρ α = W ∩ {z : TauCeti.CoordinateSpace (n + 1) | 0 < z.ofLp 0} := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx_src, hx_pos⟩, rfl⟩
      have hx_tgt : chartAt (EuclideanHalfSpace (n + 1)) α x ∈
          (chartAt (EuclideanHalfSpace (n + 1)) α).target :=
        (chartAt (EuclideanHalfSpace (n + 1)) α).map_source hx_src
      rw [← hWt] at hx_tgt
      have hint : (𝓡∂ (n + 1)).IsInteriorPoint x := (hρ.pos_iff_isInteriorPoint x).mp hx_pos
      have hch :=
        TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff (d := n + 1) hx_src
      exact ⟨hx_tgt, hch.mp hint⟩
    · rintro ⟨hzW, hz0⟩
      let hpt : EuclideanHalfSpace (n + 1) := ⟨z, hz0.le⟩
      have hhpt : hpt ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).target := by
        rw [← hWt]; exact hzW
      let x : X := (chartAt (EuclideanHalfSpace (n + 1)) α).symm hpt
      have hx_src : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source :=
        (chartAt (EuclideanHalfSpace (n + 1)) α).map_target hhpt
      have hchart_x : chartAt (EuclideanHalfSpace (n + 1)) α x = hpt :=
        (chartAt (EuclideanHalfSpace (n + 1)) α).right_inv hhpt
      have hext_x : extChartAt (𝓡∂ (n + 1)) α x = z := congrArg Subtype.val hchart_x
      have hch :=
        TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff (d := n + 1) hx_src
      have hx_int : (𝓡∂ (n + 1)).IsInteriorPoint x :=
        hch.mpr (by rw [hchart_x]; exact hz0)
      exact ⟨x, ⟨hx_src, (hρ.pos_iff_isInteriorPoint x).mpr hx_int⟩, hext_x⟩
  rw [hEq]
  exact hW.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous)

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
lemma intChartOpen_subset_target (α : X) :
    intChartOpen ρ α ⊆ (extChartAt (𝓡∂ (n + 1)) α).target := by
  rintro _ ⟨x, ⟨hx, _⟩, rfl⟩
  exact (extChartAt (𝓡∂ (n + 1)) α).map_source (by rwa [extChartAt_source])

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
lemma symm_mem_intSource_of_mem_intChartOpen {α : X} {z : TauCeti.CoordinateSpace (n + 1)}
    (hz : z ∈ intChartOpen ρ α) :
    (extChartAt (𝓡∂ (n + 1)) α).symm z ∈
      (chartAt (EuclideanHalfSpace (n + 1)) α).source ∩ {x : X | 0 < ρ x} := by
  rcases hz with ⟨x, hx, rfl⟩
  have hinv : (extChartAt (𝓡∂ (n + 1)) α).symm (extChartAt (𝓡∂ (n + 1)) α x) = x :=
    (extChartAt (𝓡∂ (n + 1)) α).left_inv (by rw [extChartAt_source]; exact hx.1)
  rwa [hinv]

lemma contMDiffOn_extChartAt_symm_intChartOpen (α : X) :
    ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (𝓡∂ (n + 1)) ∞
      (extChartAt (𝓡∂ (n + 1)) α).symm (intChartOpen ρ α) :=
  (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := ∞) α).mono (intChartOpen_subset_target α)

variable [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]

/-- Combined interior weight `radCut1 c * atlas.intCutoff a` on `X`. -/
def intWeight {c : RhoCollar ρ} (atlas : BChartAtlas c) (a : Fin atlas.intCount) :
    C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
  radCut1 c * atlas.intCutoff a

@[simp] lemma intWeight_apply {c : RhoCollar ρ} (atlas : BChartAtlas c) (a : Fin atlas.intCount)
    (x : X) : intWeight atlas a x = radCut1 c x * atlas.intCutoff a x := rfl

lemma sum_intWeight_sq {c : RhoCollar ρ} (atlas : BChartAtlas c) (x : X) :
    ∑ a : Fin atlas.intCount, (intWeight atlas a x) ^ 2 = (radCut1 c x) ^ 2 := by
  simp only [intWeight_apply, mul_pow, ← Finset.mul_sum]
  by_cases hx : c.eps / 10 ≤ ρ x
  · rw [atlas.sum_intCutoff_sq x hx, mul_one]
  · rw [radCut1_apply, radCutVal1_eq_zero_of_le c (le_of_not_ge hx), zero_pow two_ne_zero, zero_mul]

lemma tsupport_intWeight_subset {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (a : Fin atlas.intCount) :
    tsupport (intWeight atlas a : X → ℝ) ⊆
      (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source ∩ {x : X | 0 < ρ x} :=
  Subset.trans (tsupport_mul_subset_right (f := (radCut1 c : X → ℝ))
      (g := (atlas.intCutoff a : X → ℝ)))
    (atlas.tsupport_intCutoff_subset a)

/-- Compact image of `tsupport (intWeight atlas a)` inside `intChartOpen ρ (atlas.intCenter a)`. -/
def intChartCompact {c : RhoCollar ρ} (atlas : BChartAtlas c) (a : Fin atlas.intCount) :
    Set (TauCeti.CoordinateSpace (n + 1)) :=
  extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a) '' tsupport (intWeight atlas a : X → ℝ)

lemma intChartCompact_subset_open {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (a : Fin atlas.intCount) :
    intChartCompact atlas a ⊆ intChartOpen ρ (atlas.intCenter a) :=
  image_mono (tsupport_intWeight_subset atlas a)

lemma isCompact_intChartCompact [CompactSpace X] {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (a : Fin atlas.intCount) : IsCompact (intChartCompact atlas a) :=
  (isClosed_tsupport _).isCompact.image_of_continuousOn
    ((continuousOn_extChartAt (I := 𝓡∂ (n + 1)) (atlas.intCenter a)).mono
      ((tsupport_intWeight_subset atlas a).trans fun _ hx ↦ by rw [extChartAt_source]; exact hx.1))

variable [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- Positive smooth $\mathrm{b}$-volume density $dV / \rho$ in interior chart `a`, normalized to
Lebesgue measure `volume` on `CoordinateSpace (n + 1)`. -/
def intBDensity {c : RhoCollar ρ} (atlas : BChartAtlas c) (a : Fin atlas.intCount)
    (z : TauCeti.CoordinateSpace (n + 1)) : ℝ :=
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let x := (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z
  finBasisVolumeFactor (n + 1) *
    TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) (atlas.intCenter a) x / ρ x

lemma intBDensity_pos {c : RhoCollar ρ} (atlas : BChartAtlas c) (a : Fin atlas.intCount)
    {z : TauCeti.CoordinateSpace (n + 1)} (hz : z ∈ intChartOpen ρ (atlas.intCenter a)) :
    0 < intBDensity atlas a z := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hx := symm_mem_intSource_of_mem_intChartOpen hz
  refine div_pos (mul_pos (finBasisVolumeFactor_pos (n + 1)) ?_) hx.2
  refine TauCeti.chartVolumeDensity_pos (I := 𝓡∂ (n + 1)) (atlas.intCenter a) ?_
  simpa using hx.1

/-- Volume-weighted interior chart localization of `u ∈ vanishingToInfiniteOrder ρ`. -/
def bIntLocFun {c : RhoCollar ρ} (atlas : BChartAtlas c) (a : Fin atlas.intCount)
    (u : vanishingToInfiniteOrder ρ) : TauCeti.CoordinateSpace (n + 1) → ℂ :=
  (intChartOpen ρ (atlas.intCenter a)).indicator fun z ↦
    let x := (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z
    ((intWeight atlas a x * √(intBDensity atlas a z) : ℝ) : ℂ) * u.1 x

lemma bIntLocFun_apply_of_mem {c : RhoCollar ρ} (atlas : BChartAtlas c) (a : Fin atlas.intCount)
    (u : vanishingToInfiniteOrder ρ) {z : TauCeti.CoordinateSpace (n + 1)}
    (hz : z ∈ intChartOpen ρ (atlas.intCenter a)) :
    bIntLocFun atlas a u z =
      ((intWeight atlas a ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z) *
        √(intBDensity atlas a z) : ℝ) : ℂ) *
        u.1 ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z) :=
  Set.indicator_of_mem hz _

lemma bIntLocFun_apply_of_notMem {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (a : Fin atlas.intCount) (u : vanishingToInfiniteOrder ρ)
    {z : TauCeti.CoordinateSpace (n + 1)} (hz : z ∉ intChartOpen ρ (atlas.intCenter a)) :
    bIntLocFun atlas a u z = 0 :=
  Set.indicator_of_notMem hz _

lemma bIntLocFun_eq_zero_of_notMem {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (a : Fin atlas.intCount) (u : vanishingToInfiniteOrder ρ)
    {z : TauCeti.CoordinateSpace (n + 1)} (hz : z ∉ intChartCompact atlas a) :
    bIntLocFun atlas a u z = 0 := by
  by_cases ho : z ∈ intChartOpen ρ (atlas.intCenter a)
  · have hx : (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z ∉
        tsupport (intWeight atlas a : X → ℝ) := fun hm ↦
      hz ⟨_, hm, (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).right_inv
        (intChartOpen_subset_target _ ho)⟩
    rw [bIntLocFun_apply_of_mem atlas a u ho, image_eq_zero_of_notMem_tsupport hx]
    simp
  · exact bIntLocFun_apply_of_notMem atlas a u ho

lemma hasCompactSupport_bIntLocFun [CompactSpace X] {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (a : Fin atlas.intCount) (u : vanishingToInfiniteOrder ρ) :
    HasCompactSupport (bIntLocFun atlas a u) :=
  HasCompactSupport.intro (isCompact_intChartCompact atlas a) fun _ hz ↦
    bIntLocFun_eq_zero_of_notMem atlas a u hz

lemma tsupport_bIntLocFun_subset [CompactSpace X] {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (a : Fin atlas.intCount) (u : vanishingToInfiniteOrder ρ) :
    tsupport (bIntLocFun atlas a u) ⊆ intChartCompact atlas a :=
  closure_minimal (fun _ hz ↦ by
    by_contra hnot; exact hz (bIntLocFun_eq_zero_of_notMem atlas a u hnot))
    (isCompact_intChartCompact atlas a).isClosed

/-- Pointwise interior reconstruction from a Schwartz function `w` in interior chart `a`. -/
def bIntReconFunVal {c : RhoCollar ρ} (atlas : BChartAtlas c) (a : Fin atlas.intCount)
    (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) : X → ℂ :=
  ((chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source ∩ {x : X | 0 < ρ x}).indicator
    fun x ↦
      ((intWeight atlas a x *
        (√(intBDensity atlas a (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a) x)))⁻¹ : ℝ) : ℂ) *
        w (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a) x)

lemma bIntReconFunVal_apply_of_mem {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (a : Fin atlas.intCount) (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) {x : X}
    (hx : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source ∩
      {y : X | 0 < ρ y}) :
    bIntReconFunVal atlas a w x =
      ((intWeight atlas a x *
        (√(intBDensity atlas a (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a) x)))⁻¹ : ℝ) : ℂ) *
        w (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a) x) :=
  Set.indicator_of_mem hx _

lemma bIntReconFunVal_apply_of_notMem {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (a : Fin atlas.intCount) (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) {x : X}
    (hx : x ∉ (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source ∩
      {y : X | 0 < ρ y}) :
    bIntReconFunVal atlas a w x = 0 :=
  Set.indicator_of_notMem hx _

variable [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
  (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]

lemma contDiffOn_intBDensity {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (a : Fin atlas.intCount) :
    ContDiffOn ℝ ∞ (intBDensity atlas a) (intChartOpen ρ (atlas.intCenter a)) := by
  let _ : IsManifold (𝓡∂ (n + 1)) (∞ + 1) X := by simpa using ‹IsManifold (𝓡∂ (n + 1)) ∞ X›
  have hvol := TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓡∂ (n + 1)) (n := ∞)
    (atlas.intCenter a)
  have hbase : (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1)))
      (atlas.intCenter a)).baseSet =
      (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source := by simp
  rw [hbase] at hvol
  have hsymm := contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) (atlas.intCenter a)
  have hvol_comp : ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) 𝓘(ℝ) ∞
      (fun z ↦ TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) (atlas.intCenter a)
        ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z))
      (intChartOpen ρ (atlas.intCenter a)) :=
    hvol.comp hsymm fun z hz ↦ (symm_mem_intSource_of_mem_intChartOpen hz).1
  have hrho_comp : ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) 𝓘(ℝ) ∞
      (fun z ↦ ρ ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z))
      (intChartOpen ρ (atlas.intCenter a)) :=
    ρ.contMDiff.comp_contMDiffOn hsymm
  exact (contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp hvol_comp)).div
    (contMDiffOn_iff_contDiffOn.mp hrho_comp) fun _z hz ↦
      (symm_mem_intSource_of_mem_intChartOpen hz).2.ne'

lemma contDiffOn_sqrt_intBDensity {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (a : Fin atlas.intCount) :
    ContDiffOn ℝ ∞ (fun z ↦ √(intBDensity atlas a z)) (intChartOpen ρ (atlas.intCenter a)) :=
  (contDiffOn_intBDensity atlas a).sqrt fun _z hz ↦ (intBDensity_pos atlas a hz).ne'

lemma contDiffOn_inv_sqrt_intBDensity {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (a : Fin atlas.intCount) :
    ContDiffOn ℝ ∞ (fun z ↦ (√(intBDensity atlas a z))⁻¹)
      (intChartOpen ρ (atlas.intCenter a)) :=
  (contDiffOn_sqrt_intBDensity atlas a).inv fun _z hz ↦
    (Real.sqrt_pos.mpr (intBDensity_pos atlas a hz)).ne'

lemma contDiff_bIntLocFun [CompactSpace X] (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (a : Fin atlas.intCount) (u : vanishingToInfiniteOrder ρ) :
    ContDiff ℝ ∞ (bIntLocFun atlas a u) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases ho : z ∈ intChartOpen ρ (atlas.intCenter a)
  · have hsymm := contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) (atlas.intCenter a)
    have hw_cd : ContDiffOn ℝ ∞ (fun w ↦
        intWeight atlas a ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm w))
        (intChartOpen ρ (atlas.intCenter a)) :=
      contMDiffOn_iff_contDiffOn.mp ((intWeight atlas a).contMDiff.comp_contMDiffOn hsymm)
    have hu_cd : ContDiffOn ℝ ∞ (fun w ↦
        u.1 ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm w))
        (intChartOpen ρ (atlas.intCenter a)) :=
      contMDiffOn_iff_contDiffOn.mp (u.1.contMDiff.comp_contMDiffOn hsymm)
    have hprod : ContDiffOn ℝ ∞ (fun w ↦
        ((intWeight atlas a ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm w) *
          √(intBDensity atlas a w) : ℝ) : ℂ) *
          u.1 ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm w))
        (intChartOpen ρ (atlas.intCenter a)) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hw_cd.mul (contDiffOn_sqrt_intBDensity atlas a))).mul hu_cd
    refine (hprod.contDiffAt ((isOpen_intChartOpen hρ _).mem_nhds ho)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_intChartOpen hρ _).mem_nhds ho] with w hw
    exact bIntLocFun_apply_of_mem atlas a u hw
  · have hz_not : z ∉ intChartCompact atlas a :=
      fun hm ↦ ho (intChartCompact_subset_open atlas a hm)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isCompact_intChartCompact atlas a).isClosed.isOpen_compl.mem_nhds hz_not]
      with w hw
    exact bIntLocFun_eq_zero_of_notMem atlas a u hw

/-- Interior chart localization as a $\mathbb{C}$-linear map into Schwartz space. -/
def bIntLocSchwartz [CompactSpace X] (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (a : Fin atlas.intCount) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) where
  toFun u := (hasCompactSupport_bIntLocFun atlas a u).toSchwartzMap
    (contDiff_bIntLocFun hρ atlas a u)
  map_add' u₁ u₂ := by
    ext z
    simp only [add_apply, HasCompactSupport.toSchwartzMap_toFun]
    by_cases ho : z ∈ intChartOpen ρ (atlas.intCenter a)
    · rw [bIntLocFun_apply_of_mem atlas a (u₁ + u₂) ho, bIntLocFun_apply_of_mem atlas a u₁ ho,
        bIntLocFun_apply_of_mem atlas a u₂ ho]
      simp only [Submodule.coe_add, ContMDiffMap.coe_add, Pi.add_apply]
      ring
    · simp [bIntLocFun_apply_of_notMem atlas a _ ho]
  map_smul' k u := by
    ext z
    simp only [RingHom.id_apply, smul_apply, smul_eq_mul, HasCompactSupport.toSchwartzMap_toFun]
    by_cases ho : z ∈ intChartOpen ρ (atlas.intCenter a)
    · rw [bIntLocFun_apply_of_mem atlas a (k • u) ho, bIntLocFun_apply_of_mem atlas a u ho]
      simp only [Submodule.coe_smul_of_tower, ContMDiffMap.complex_smul_apply]
      ring
    · simp [bIntLocFun_apply_of_notMem atlas a _ ho]

lemma bIntLocSchwartz_apply [CompactSpace X] (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (a : Fin atlas.intCount) (u : vanishingToInfiniteOrder ρ)
    (z : TauCeti.CoordinateSpace (n + 1)) :
    bIntLocSchwartz hρ atlas a u z = bIntLocFun atlas a u z := rfl

lemma contMDiff_bIntReconFunVal {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (a : Fin atlas.intCount)
    (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) ∞ (bIntReconFunVal atlas a w) := by
  let S : Set X :=
    (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source ∩ {x : X | 0 < ρ x}
  have hS_open : IsOpen S :=
    (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).open_source.inter
      (isOpen_lt continuous_const ρ.contMDiff.continuous)
  intro x
  by_cases hx : x ∈ S
  · have hext_on : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) ∞
        (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)) S :=
      (contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (n := ∞) (x := atlas.intCenter a)).mono
        fun _ h ↦ h.1
    have hmaps : MapsTo (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)) S
        (intChartOpen ρ (atlas.intCenter a)) := fun y hy ↦ ⟨y, hy, rfl⟩
    have hinv_md : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
        (fun y ↦ (√(intBDensity atlas a (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a) y)))⁻¹) S :=
      (contDiffOn_inv_sqrt_intBDensity atlas a).contMDiffOn.comp hext_on hmaps
    have hw_md : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) ∞
        (fun y ↦ w (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a) y)) S :=
      w.smooth'.contMDiff.comp_contMDiffOn hext_on
    have hprod : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) ∞
        (fun y ↦ ((intWeight atlas a y *
          (√(intBDensity atlas a (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a) y)))⁻¹ : ℝ) : ℂ) *
          w (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a) y)) S :=
      (Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn
        ((intWeight atlas a).contMDiff.contMDiffOn.mul hinv_md)).mul hw_md
    refine (hprod.contMDiffAt (hS_open.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [hS_open.mem_nhds hx] with y hy
    exact bIntReconFunVal_apply_of_mem atlas a w hy
  · have hx_not : x ∉ tsupport (intWeight atlas a : X → ℝ) := fun hm ↦
      hx (tsupport_intWeight_subset atlas a hm)
    refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx_not] with y hy
    by_cases hyS : y ∈ S
    · rw [bIntReconFunVal_apply_of_mem atlas a w hyS, image_eq_zero_of_notMem_tsupport hy]
      simp
    · exact bIntReconFunVal_apply_of_notMem atlas a w hyS

/-- Smooth interior reconstruction function in `vanishingToInfiniteOrder ρ`. -/
def bIntReconSmoothFun {c : RhoCollar ρ} (atlas : BChartAtlas c) (a : Fin atlas.intCount)
    (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) : vanishingToInfiniteOrder ρ :=
  let f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ⟨bIntReconFunVal atlas a w, contMDiff_bIntReconFunVal atlas a w⟩
  ⟨f, mem_vanishingToInfiniteOrder_of_tsupport_subset_pos f <| by
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans
      ((tsupport_intWeight_subset atlas a).trans fun _ h ↦ h.2)
    by_contra hnot
    apply hx
    change bIntReconFunVal atlas a w x = 0
    by_cases hxS : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source ∩
        {y : X | 0 < ρ y}
    · rw [bIntReconFunVal_apply_of_mem atlas a w hxS, image_eq_zero_of_notMem_tsupport hnot]
      simp
    · exact bIntReconFunVal_apply_of_notMem atlas a w hxS⟩

/-- Interior chart reconstruction into `vanishingToInfiniteOrder ρ`. -/
def bIntReconSmooth {c : RhoCollar ρ} (atlas : BChartAtlas c) (a : Fin atlas.intCount) :
    𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) →ₗ[ℂ] vanishingToInfiniteOrder ρ where
  toFun := bIntReconSmoothFun atlas a
  map_add' w₁ w₂ := by
    apply Subtype.ext; ext x
    rw [Submodule.coe_add, ContMDiffMap.coe_add, Pi.add_apply]
    change bIntReconFunVal atlas a (w₁ + w₂) x =
      bIntReconFunVal atlas a w₁ x + bIntReconFunVal atlas a w₂ x
    by_cases hxS : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source ∩
        {y : X | 0 < ρ y}
    · rw [bIntReconFunVal_apply_of_mem atlas a _ hxS, bIntReconFunVal_apply_of_mem atlas a _ hxS,
        bIntReconFunVal_apply_of_mem atlas a _ hxS, add_apply]
      ring
    · simp [bIntReconFunVal_apply_of_notMem atlas a _ hxS]
  map_smul' k w := by
    apply Subtype.ext; ext x
    rw [RingHom.id_apply, Submodule.coe_smul_of_tower, ContMDiffMap.complex_smul_apply]
    change bIntReconFunVal atlas a (k • w) x = k * bIntReconFunVal atlas a w x
    by_cases hxS : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source ∩
        {y : X | 0 < ρ y}
    · rw [bIntReconFunVal_apply_of_mem atlas a _ hxS, bIntReconFunVal_apply_of_mem atlas a _ hxS,
        smul_apply, smul_eq_mul]
      ring
    · simp [bIntReconFunVal_apply_of_notMem atlas a _ hxS]

lemma bIntReconSmooth_apply {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (a : Fin atlas.intCount)
    (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (x : X) :
    (bIntReconSmooth atlas a w).1 x = bIntReconFunVal atlas a w x := rfl

end InteriorCharts

end Microlocal
