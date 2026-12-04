/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolydiscDirichletSpace.BlaschkeDirichlet
public import PaperLib.Analysis.PolydiscDirichletSpace.RationalInner.PartialDerivH1
public import PaperLib.Analysis.PolydiscDirichletSpace.RationalInner.SliceBlaschke
public import TauCeti.Analysis.Complex.PartialDeriv

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Slice Boundary Zero-Distance, Resultant Lower Bounds, and $H^1$ Level-Set Integrability

This module defines the coordinate-slice zero-distance `Complex.sliceBlaschkeZeroDist`
($\varepsilon_k(\phi; \zeta')$) and sublevel sets `Complex.sliceSublevelSet` ($\Omega_{k, x}(\phi)$)
for rational inner functions $\phi = u\,\tilde{p}/p$ on $\mathbb{D}^n$, proves Borel measurability
via Hurwitz's theorem on the nonvanishing resultant locus, bounds the slice resultant in terms of
$\varepsilon_k(\phi; \zeta')$, proves $\log|F| \in L^1(\mathbb{T}^\nu)$ for every nonzero
multivariate polynomial via Jensen's formula and Tonelli's theorem, and deduces the $p = 1$
level-set integrability $\int_1^\infty x^{-1} m_\nu(\Omega_{k, x}(\phi))\,dx < \infty$.

## Main declarations

* `Complex.sliceGoodSet`, `Complex.sliceBlaschkeZeros`,
  `Complex.sliceBlaschkeZeroDist`, `Complex.sliceSublevelSet`
* `Complex.isOpen_sliceGoodSet`, `Complex.ae_mem_sliceGoodSet`,
  `Complex.measurable_sliceBlaschkeZeroDist`, `Complex.measurableSet_sliceSublevelSet`
* `Complex.abs_eval_resultant_le_sliceBlaschkeZeroDist`
* `Complex.integrable_log_norm_mvPoly_torus`
* `Complex.integrableOn_inv_mul_measure_sliceSublevelSet`
* `Complex.levelset_hardy_char_one`
-/

public section

noncomputable section

open Filter MeasureTheory Metric MvPolynomial Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### Section 1: Slice Good Set, Zero-Distance, and Hurwitz Measurability -/

section SliceZeroDistDef

/-- Open full-measure locus on `𝕋^m` where the leading coefficients of `mvPolySplit k p` and
`mvPolySplit k (mvPolyReflect d p)` and their resultant are nonvanishing. -/
def sliceGoodSet {m : ℕ} (k : Fin (m + 1)) (d : Fin (m + 1) → ℕ)
    (p : MvPolynomial (Fin (m + 1)) ℂ) : Set (Fin m → AddCircle (1 : ℝ)) :=
  {θ' | eval (polydiscRadialPoint (fun _ ↦ 1) θ') (mvPolySplit k p).leadingCoeff ≠ 0 ∧
    eval (polydiscRadialPoint (fun _ ↦ 1) θ')
      (mvPolySplit k (mvPolyReflect d p)).leadingCoeff ≠ 0 ∧
    eval (polydiscRadialPoint (fun _ ↦ 1) θ')
      (Polynomial.resultant (mvPolySplit k p) (mvPolySplit k (mvPolyReflect d p))) ≠ 0}

/-- Univariate polynomial along coordinate slice `k` at boundary point `θ'`. -/
def slicePoly {m : ℕ} (k : Fin (m + 1)) (p : MvPolynomial (Fin (m + 1)) ℂ)
    (θ' : Fin m → AddCircle (1 : ℝ)) : Polynomial ℂ :=
  Polynomial.map (eval (polydiscRadialPoint (fun _ ↦ 1) θ')) (mvPolySplit k p)

/-- Blaschke zero multiset of the coordinate slice `θ' ↦ ϕ(·, ζ')`. -/
def sliceBlaschkeZeros {m : ℕ} (k : Fin (m + 1)) (d : Fin (m + 1) → ℕ)
    (p : MvPolynomial (Fin (m + 1)) ℂ) (θ' : Fin m → AddCircle (1 : ℝ)) : Multiset ℂ :=
  let f := slicePoly k p θ'
  Multiset.replicate (d k - f.natDegree) 0 + f.roots.map fun α ↦ (starRingEnd ℂ α)⁻¹

/-- Slice boundary zero-distance `ε_k(ϕ; θ')`, defined as `blaschkeZeroDist` on `sliceGoodSet`
and `0` on the complementary null set. -/
def sliceBlaschkeZeroDist {m : ℕ} (k : Fin (m + 1)) (d : Fin (m + 1) → ℕ)
    (p : MvPolynomial (Fin (m + 1)) ℂ) (θ' : Fin m → AddCircle (1 : ℝ)) : ℝ :=
  (sliceGoodSet k d p).indicator
    (fun θ' ↦ blaschkeZeroDist (sliceBlaschkeZeros k d p θ')) θ'

/-- Level set `Ω_{k, x}(ϕ) = {θ' ∈ 𝕋^m | ε_k(ϕ; θ') < 1 / x}`. -/
def sliceSublevelSet {m : ℕ} (k : Fin (m + 1)) (d : Fin (m + 1) → ℕ)
    (p : MvPolynomial (Fin (m + 1)) ℂ) (x : ℝ) : Set (Fin m → AddCircle (1 : ℝ)) :=
  {θ' | sliceBlaschkeZeroDist k d p θ' < 1 / x}

theorem sliceGoodSet_def {m : ℕ} (k : Fin (m + 1)) (d : Fin (m + 1) → ℕ)
    (p : MvPolynomial (Fin (m + 1)) ℂ) :
    sliceGoodSet k d p =
      {θ' | eval (polydiscRadialPoint (fun _ ↦ 1) θ') (mvPolySplit k p).leadingCoeff ≠ 0 ∧
        eval (polydiscRadialPoint (fun _ ↦ 1) θ')
          (mvPolySplit k (mvPolyReflect d p)).leadingCoeff ≠ 0 ∧
        eval (polydiscRadialPoint (fun _ ↦ 1) θ')
          (Polynomial.resultant (mvPolySplit k p) (mvPolySplit k (mvPolyReflect d p))) ≠ 0} := by
  rfl

theorem slicePoly_def {m : ℕ} (k : Fin (m + 1)) (p : MvPolynomial (Fin (m + 1)) ℂ)
    (θ' : Fin m → AddCircle (1 : ℝ)) :
    slicePoly k p θ' =
      Polynomial.map (eval (polydiscRadialPoint (fun _ ↦ 1) θ')) (mvPolySplit k p) := by
  rfl

theorem sliceBlaschkeZeros_def {m : ℕ} (k : Fin (m + 1)) (d : Fin (m + 1) → ℕ)
    (p : MvPolynomial (Fin (m + 1)) ℂ) (θ' : Fin m → AddCircle (1 : ℝ)) :
    sliceBlaschkeZeros k d p θ' =
      Multiset.replicate (d k - (slicePoly k p θ').natDegree) 0 +
        (slicePoly k p θ').roots.map fun α ↦ (starRingEnd ℂ α)⁻¹ := by
  rfl

theorem sliceBlaschkeZeroDist_def {m : ℕ} (k : Fin (m + 1)) (d : Fin (m + 1) → ℕ)
    (p : MvPolynomial (Fin (m + 1)) ℂ) (θ' : Fin m → AddCircle (1 : ℝ)) :
    sliceBlaschkeZeroDist k d p θ' =
      (sliceGoodSet k d p).indicator
        (fun θ' ↦ blaschkeZeroDist (sliceBlaschkeZeros k d p θ')) θ' := by
  rfl

theorem sliceSublevelSet_def {m : ℕ} (k : Fin (m + 1)) (d : Fin (m + 1) → ℕ)
    (p : MvPolynomial (Fin (m + 1)) ℂ) (x : ℝ) :
    sliceSublevelSet k d p x = {θ' | sliceBlaschkeZeroDist k d p θ' < 1 / x} := by
  rfl

@[simp, grind =]
theorem mem_sliceSublevelSet_iff {m : ℕ} (k : Fin (m + 1)) (d : Fin (m + 1) → ℕ)
    (p : MvPolynomial (Fin (m + 1)) ℂ) (x : ℝ) (θ' : Fin m → AddCircle (1 : ℝ)) :
    θ' ∈ sliceSublevelSet k d p x ↔ sliceBlaschkeZeroDist k d p θ' < 1 / x := by
  rfl

@[simp]
theorem slicePoly_eval {m : ℕ} (k : Fin (m + 1)) (p : MvPolynomial (Fin (m + 1)) ℂ)
    (θ' : Fin m → AddCircle (1 : ℝ)) (w : ℂ) :
    Polynomial.eval w (slicePoly k p θ') =
      eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ')) p :=
  (eval_insertNth_eq_eval_map_mvPolySplit k p w _).symm

@[simp]
theorem sliceBlaschkeZeroDist_of_mem {m : ℕ} (k : Fin (m + 1)) (d : Fin (m + 1) → ℕ)
    (p : MvPolynomial (Fin (m + 1)) ℂ) {θ' : Fin m → AddCircle (1 : ℝ)}
    (hθ' : θ' ∈ sliceGoodSet k d p) :
    sliceBlaschkeZeroDist k d p θ' = blaschkeZeroDist (sliceBlaschkeZeros k d p θ') := by
  rw [sliceBlaschkeZeroDist_def, Set.indicator_of_mem hθ']

@[simp]
theorem sliceBlaschkeZeroDist_of_notMem {m : ℕ} (k : Fin (m + 1)) (d : Fin (m + 1) → ℕ)
    (p : MvPolynomial (Fin (m + 1)) ℂ) {θ' : Fin m → AddCircle (1 : ℝ)}
    (hθ' : θ' ∉ sliceGoodSet k d p) :
    sliceBlaschkeZeroDist k d p θ' = 0 := by
  rw [sliceBlaschkeZeroDist_def, Set.indicator_of_notMem hθ']

theorem isOpen_sliceGoodSet {m : ℕ} (k : Fin (m + 1)) (d : Fin (m + 1) → ℕ)
    (p : MvPolynomial (Fin (m + 1)) ℂ) :
    IsOpen (sliceGoodSet k d p) := by
  have hcont (r : MvPolynomial (Fin m) ℂ) :
      Continuous fun θ' : Fin m → AddCircle (1 : ℝ) ↦
        eval (polydiscRadialPoint (fun _ ↦ 1) θ') r :=
    r.continuous_eval.comp (continuous_polydiscRadialPoint (fun _ ↦ (1 : ℝ)))
  have h1 : IsOpen {θ' | eval (polydiscRadialPoint (fun _ ↦ 1) θ')
      (mvPolySplit k p).leadingCoeff ≠ 0} :=
    isOpen_ne.preimage (hcont _)
  have h2 : IsOpen {θ' | eval (polydiscRadialPoint (fun _ ↦ 1) θ')
      (mvPolySplit k (mvPolyReflect d p)).leadingCoeff ≠ 0} :=
    isOpen_ne.preimage (hcont _)
  have h3 : IsOpen {θ' | eval (polydiscRadialPoint (fun _ ↦ 1) θ')
      (Polynomial.resultant (mvPolySplit k p) (mvPolySplit k (mvPolyReflect d p))) ≠ 0} :=
    isOpen_ne.preimage (hcont _)
  exact h1.inter (h2.inter h3)

theorem ae_mem_sliceGoodSet {m : ℕ} (k : Fin (m + 1)) {d : Fin (m + 1) → ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) :
    ∀ᵐ θ' ∂polydiscTorusMeasure m, θ' ∈ sliceGoodSet k d p := by
  let q := mvPolyReflect d p
  let P := mvPolySplit k p
  let Q := mvPolySplit k q
  have hp_ne : p ≠ 0 := fun h ↦ hp_nz 0 (zero_mem_unitPolydisc _) (by simp [h])
  have hq_ne : q ≠ 0 := fun h ↦ hp_ne ((mvPolyReflect_eq_zero_iff hd).mp h)
  have hP_ne : P ≠ 0 := fun h ↦ hp_ne ((mvPolySplit k).injective (by simpa [P] using h))
  have hQ_ne : Q ≠ 0 := fun h ↦ hq_ne ((mvPolySplit k).injective (by simpa [Q] using h))
  have hres_ne : Polynomial.resultant P Q ≠ 0 := resultant_mvPolySplit_ne_zero k hrel
  have hae_ne (r : MvPolynomial (Fin m) ℂ) (hr : r ≠ 0) :
      ∀ᵐ θ' ∂polydiscTorusMeasure m, eval (polydiscRadialPoint (fun _ ↦ 1) θ') r ≠ 0 := by
    rw [ae_iff]
    convert polydiscTorusMeasure_setOf_eval_eq_zero hr using 2
    ext θ'; simp
  filter_upwards [hae_ne P.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hP_ne),
    hae_ne Q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne),
    hae_ne (Polynomial.resultant P Q) hres_ne] with θ' h1 h2 h3
  exact ⟨h1, h2, h3⟩

private lemma slicePoly_nonvanishing_closedBall_of_mem_sliceGoodSet {m : ℕ} (k : Fin (m + 1))
    {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    {θ' : Fin m → AddCircle (1 : ℝ)} (hθ' : θ' ∈ sliceGoodSet k d p) :
    (slicePoly k p θ').natDegree = (mvPolySplit k p).natDegree ∧
      (slicePoly k p θ') ≠ 0 ∧
      ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Polynomial.eval w (slicePoly k p θ') ≠ 0 := by
  let P := mvPolySplit k p
  let Q := mvPolySplit k (mvPolyReflect d p)
  let ζ' := polydiscRadialPoint (fun _ ↦ 1) θ'
  have hζ' : ∀ j, ‖ζ' j‖ = 1 := norm_polydiscRadialPoint_one m θ'
  have hP_lc : eval ζ' P.leadingCoeff ≠ 0 := hθ'.1
  have hQ_lc : eval ζ' Q.leadingCoeff ≠ 0 := hθ'.2.1
  have hres_ev : eval ζ' (Polynomial.resultant P Q) ≠ 0 := hθ'.2.2
  let f : Polynomial ℂ := slicePoly k p θ'
  let g : Polynomial ℂ := Polynomial.map (eval ζ') Q
  have hf_deg : f.natDegree = P.natDegree := le_antisymm
    (by dsimp [f, slicePoly]; exact Polynomial.natDegree_map_le)
    (Polynomial.le_natDegree_of_ne_zero
      (by dsimp [f, slicePoly]; rw [Polynomial.coeff_map]; exact hP_lc))
  have hg_deg : g.natDegree = Q.natDegree := le_antisymm Polynomial.natDegree_map_le
    (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hQ_lc))
  have hf_lc : f.leadingCoeff = eval ζ' P.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hf_deg]; dsimp [f, slicePoly]; rw [Polynomial.coeff_map]; rfl
  have hf_ne : f ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (hf_lc ▸ hP_lc)
  have hcop_fg : IsCoprime f g := by
    have hres_fg : Polynomial.resultant f g ≠ 0 := by
      dsimp [Polynomial.resultant] at hres_ev ⊢
      rw [hf_deg, hg_deg]
      have hm := Polynomial.resultant_map_map (eval ζ') (f := P) (g := Q)
        (m := P.natDegree) (n := Q.natDegree)
      change Polynomial.resultant (Polynomial.map (eval ζ') P) (Polynomial.map (eval ζ') Q)
        P.natDegree Q.natDegree ≠ 0
      rw [hm]; exact hres_ev
    exact not_not.mp <| mt (fun hnc ↦ Polynomial.resultant_eq_zero_iff.mpr
      ⟨Or.inl hf_ne, hnc⟩) hres_fg
  have hf_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, Polynomial.eval w f ≠ 0 := by
    let F_seq : ℕ → Polynomial ℂ := fun n ↦
      Polynomial.map (eval ((1 - 1 / ((n : ℝ) + 2)) • ζ')) P
    have hF_nz : ∀ n, ∀ w ∈ Metric.ball (0 : ℂ) 1, Polynomial.eval w (F_seq n) ≠ 0 :=
        fun n w hw ↦ by
      dsimp [F_seq]
      rw [← eval_insertNth_eq_eval_map_mvPolySplit]
      refine hp_nz _ (mem_unitPolydisc_iff.mpr fun i ↦ ?_)
      rcases eq_or_ne i k with hik | hne
      · rw [hik, Fin.insertNth_apply_same]; exact mem_ball_zero_iff.mp hw
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        have hk2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hnn : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
          have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hk2.le
          linarith
        have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [one_div_pos.mpr hk2]
        rw [Fin.insertNth_apply_succAbove]
        dsimp only [Pi.smul_apply]
        rw [norm_smul, Real.norm_of_nonneg hnn, hζ' j, mul_one]; exact hlt1
    have hconv_unif : ∀ K ⊆ Metric.ball (0 : ℂ) 1, IsCompact K →
        TendstoUniformlyOn (fun n w ↦ Polynomial.eval w (F_seq n))
          (fun w ↦ Polynomial.eval w f) atTop K := fun K _ hK ↦ by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by dsimp; push_cast; rw [one_div]; ring
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have hrad : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) • ζ') atTop (𝓝 ζ') :=
        tendsto_pi_nhds.mpr fun j ↦ by simpa using h1.smul_const (ζ' j)
      let Φ : (Fin m → ℂ) × ℂ → ℂ := fun pair ↦ eval (Fin.insertNth k pair.2 pair.1) p
      have hΦ_cont : Continuous Φ := p.continuous_eval.comp (continuous_pi fun i ↦ by
        rcases eq_or_ne i k with rfl | hne
        · simpa using continuous_snd
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          simp only [Fin.insertNth_apply_succAbove]
          fun_prop)
      have hbox : IsCompact ((Metric.closedBall ζ' 1) ×ˢ K) :=
        (isCompact_closedBall ζ' 1).prod hK
      have huc := hbox.uniformContinuousOn_of_continuous hΦ_cont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ, hδ_unif⟩ := huc ε hε
      have hev : ∀ᶠ n : ℕ in atTop, dist ((1 - 1 / ((n : ℝ) + 2)) • ζ') ζ' < min δ 1 :=
        hrad.eventually (Metric.ball_mem_nhds ζ' (lt_min hδ zero_lt_one))
      filter_upwards [hev] with n hn w hw
      have hdist_le : ((1 - 1 / ((n : ℝ) + 2)) • ζ') ∈ Metric.closedBall ζ' 1 :=
        (hn.trans_le (min_le_right _ _)).le
      have hdist_prod : dist (((1 - 1 / ((n : ℝ) + 2)) • ζ'), w) (ζ', w) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hn.trans_le (min_le_left _ _)
      have heq_f : Polynomial.eval w f = Φ (ζ', w) :=
        (eval_insertNth_eq_eval_map_mvPolySplit k p w ζ').symm
      have heq_Fn : Polynomial.eval w (F_seq n) = Φ (((1 - 1 / ((n : ℝ) + 2)) • ζ'), w) :=
        (eval_insertNth_eq_eval_map_mvPolySplit k p w _).symm
      rw [heq_f, heq_Fn, dist_comm]
      exact hδ_unif _ ⟨hdist_le, hw⟩ _ ⟨mem_closedBall_self zero_le_one, hw⟩ hdist_prod
    have hhur := Complex.hurwitz_of_tendstoUniformlyOn_isCompact isOpen_ball
      (convex_ball _ _).isPreconnected
      (Eventually.of_forall fun n ↦ (F_seq n).differentiable.differentiableOn)
      hconv_unif (Frequently.of_forall hF_nz)
    rcases hhur with hok | hall0
    · exact hok
    · exfalso; apply hf_ne
      have hinf : (Metric.ball (0 : ℂ) 1).Infinite :=
        ((Set.Ioo_infinite zero_lt_one).image Complex.ofReal_injective.injOn).mono <| by
          rintro _ ⟨t, ht, rfl⟩
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
      exact Polynomial.eq_zero_of_infinite_isRoot f (hinf.mono fun w hw ↦ by
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]; exact hall0 w hw)
  refine ⟨hf_deg, hf_ne, fun w hw ↦ ?_⟩
  rcases (mem_closedBall_zero_iff.mp hw).lt_or_eq with hlt | heq
  · exact hf_ball w (mem_ball_zero_iff.mpr hlt)
  · intro hf0
    have hg0 : Polynomial.eval w g = 0 := by
      dsimp [g, Q]
      rw [← eval_insertNth_eq_eval_map_mvPolySplit]
      have hunit : ∀ j, ‖Fin.insertNth (α := fun _ ↦ ℂ) k w ζ' j‖ = 1 := fun j ↦ by
        rcases eq_or_ne j k with hjk | hne
        · rw [hjk, Fin.insertNth_apply_same]; exact heq
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
          rw [Fin.insertNth_apply_succAbove]; exact hζ' i
      rw [eval_mvPolyReflect_eq_zero_iff_unit hd hunit, eval_insertNth_eq_eval_map_mvPolySplit]
      exact hf0
    obtain ⟨a, b, hab⟩ := hcop_fg
    have hev := congrArg (Polynomial.eval w) hab
    have hf0' : Polynomial.eval w f = 0 := hf0
    simp [hf0', hg0] at hev

theorem sliceBlaschkeZeros_isUnitDisc {m : ℕ} (k : Fin (m + 1)) {d : Fin (m + 1) → ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    {θ' : Fin m → AddCircle (1 : ℝ)} (hθ' : θ' ∈ sliceGoodSet k d p) :
    IsUnitDiscBlaschkeZeros (sliceBlaschkeZeros k d p θ') ∧
      (sliceBlaschkeZeros k d p θ').card = d k := by
  have ⟨hf_deg, hf_ne, hf_closed⟩ :=
    slicePoly_nonvanishing_closedBall_of_mem_sliceGoodSet k hd hp_nz hθ'
  have hdeg_le : (slicePoly k p θ').natDegree ≤ d k := by
    rw [hf_deg, natDegree_mvPolySplit]; exact hd k
  constructor
  · intro z hz
    rcases Multiset.mem_add.mp hz with hz0 | hzr
    · rw [Multiset.eq_of_mem_replicate hz0, norm_zero]; exact zero_lt_one
    · rcases Multiset.mem_map.mp hzr with ⟨α, hα, rfl⟩
      have hrt : Polynomial.eval α (slicePoly k p θ') = 0 :=
        (Polynomial.mem_roots hf_ne).mp hα
      have hα1 : 1 < ‖α‖ := by
        by_contra! hle
        exact hf_closed α (mem_closedBall_zero_iff.mpr hle) hrt
      rw [norm_inv, Complex.norm_conj]
      exact inv_lt_one_of_one_lt₀ hα1
  · dsimp [sliceBlaschkeZeros]
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_map,
      ← (IsAlgClosed.splits (slicePoly k p θ')).natDegree_eq_card_roots]
    omega

theorem sliceBlaschkeZeroDist_pos_of_mem {m : ℕ} (k : Fin (m + 1)) {d : Fin (m + 1) → ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    {θ' : Fin m → AddCircle (1 : ℝ)} (hθ' : θ' ∈ sliceGoodSet k d p) :
    0 < sliceBlaschkeZeroDist k d p θ' := by
  rw [sliceBlaschkeZeroDist_of_mem k d p hθ']
  exact blaschkeZeroDist_pos (sliceBlaschkeZeros_isUnitDisc k hd hp_nz hθ').1

theorem sliceBlaschkeZeroDist_le_one {m : ℕ} (k : Fin (m + 1)) (d : Fin (m + 1) → ℕ)
    (p : MvPolynomial (Fin (m + 1)) ℂ) (θ' : Fin m → AddCircle (1 : ℝ)) :
    sliceBlaschkeZeroDist k d p θ' ≤ 1 := by
  by_cases hθ' : θ' ∈ sliceGoodSet k d p
  · rw [sliceBlaschkeZeroDist_of_mem k d p hθ']
    exact blaschkeZeroDist_le_one _
  · rw [sliceBlaschkeZeroDist_of_notMem k d p hθ']
    exact zero_le_one

private lemma sliceBlaschkeZeroDist_lt_iff_of_mem {m : ℕ} (k : Fin (m + 1))
    {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    {θ' : Fin m → AddCircle (1 : ℝ)} (hθ' : θ' ∈ sliceGoodSet k d p)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    sliceBlaschkeZeroDist k d p θ' < t ↔
      ∃ α : ℂ, Polynomial.eval α (slicePoly k p θ') = 0 ∧ ‖α‖ < (1 - t)⁻¹ := by
  have ⟨_, hf_ne, hf_closed⟩ :=
    slicePoly_nonvanishing_closedBall_of_mem_sliceGoodSet k hd hp_nz hθ'
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  rw [sliceBlaschkeZeroDist_of_mem k d p hθ']
  constructor
  · intro hlt
    have hne : (sliceBlaschkeZeros k d p θ').toFinset.Nonempty := by
      by_contra h_empty
      have heq1 : blaschkeZeroDist (sliceBlaschkeZeros k d p θ') = 1 := by
        rw [blaschkeZeroDist_def]; split_ifs; rfl
      linarith
    obtain ⟨a, ha, ha_min⟩ := (sliceBlaschkeZeros k d p θ').toFinset.exists_mem_eq_inf' hne
      (fun x ↦ 1 - ‖x‖)
    have ha_eq : blaschkeZeroDist (sliceBlaschkeZeros k d p θ') = 1 - ‖a‖ := by
      rw [blaschkeZeroDist_def]; split_ifs; exact ha_min
    have ha_lt : 1 - ‖a‖ < t := ha_eq ▸ hlt
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ha) with ha0 | har
    · rw [Multiset.eq_of_mem_replicate ha0, norm_zero, sub_zero] at ha_lt; linarith
    · rcases Multiset.mem_map.mp har with ⟨α, hα, rfl⟩
      have hα_rt : Polynomial.eval α (slicePoly k p θ') = 0 :=
        (Polynomial.mem_roots hf_ne).mp hα
      have hα_pos : 0 < ‖α‖ := by
        by_contra! hle
        exact hf_closed α (mem_closedBall_zero_iff.mpr (by linarith)) hα_rt
      rw [norm_inv, Complex.norm_conj] at ha_lt
      refine ⟨α, hα_rt, ?_⟩
      rw [lt_inv_comm₀ hα_pos h1t]
      linarith
  · rintro ⟨α, hα_rt, hα_lt⟩
    have hα_pos : 0 < ‖α‖ := by
      by_contra! hle
      exact hf_closed α (mem_closedBall_zero_iff.mpr (by linarith)) hα_rt
    have hα_mem : α ∈ (slicePoly k p θ').roots := (Polynomial.mem_roots hf_ne).mpr hα_rt
    have ha_mem : (starRingEnd ℂ α)⁻¹ ∈ sliceBlaschkeZeros k d p θ' :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨α, hα_mem, rfl⟩))
    have hle := blaschkeZeroDist_le_one_sub_norm ha_mem
    have hnorm_a : ‖(starRingEnd ℂ α)⁻¹‖ = ‖α‖⁻¹ := by rw [norm_inv, Complex.norm_conj]
    have hinv_lt : 1 - ‖α‖⁻¹ < t := by
      have : 1 - t < ‖α‖⁻¹ := (lt_inv_comm₀ hα_pos h1t).mp hα_lt
      linarith
    exact hle.trans_lt (hnorm_a ▸ hinv_lt)

private lemma isOpen_sliceGoodSet_inter_lt {m : ℕ} (k : Fin (m + 1)) {d : Fin (m + 1) → ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0) (t : ℝ) :
    IsOpen (sliceGoodSet k d p ∩ {θ' | sliceBlaschkeZeroDist k d p θ' < t}) := by
  by_cases ht0 : t ≤ 0
  · convert isOpen_empty
    ext θ'; constructor
    · rintro ⟨hθ', hlt⟩
      rw [Set.mem_ofPred_eq] at hlt
      have := sliceBlaschkeZeroDist_pos_of_mem k hd hp_nz hθ'
      linarith
    · simp
  push Not at ht0
  by_cases ht1 : 1 < t
  · convert isOpen_sliceGoodSet k d p
    ext θ'; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (sliceBlaschkeZeroDist_le_one k d p θ').trans_lt ht1⟩⟩
  push Not at ht1
  rcases ht1.lt_or_eq with ht_lt1 | rfl
  · rw [Metric.isOpen_iff]
    intro θ'₀ ⟨hθ'₀, hlt₀⟩
    obtain ⟨α₀, hα₀_rt, hα₀_lt⟩ :=
      (sliceBlaschkeZeroDist_lt_iff_of_mem k hd hp_nz hθ'₀ ht0 ht_lt1).mp hlt₀
    let r₀ : ℝ := ((1 - t)⁻¹ - ‖α₀‖) / 2
    have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
    by_contra! hnot
    have hseq : ∀ N : ℕ, ∃ θ' ∈ Metric.ball θ'₀ (1 / ((N : ℝ) + 1)),
        θ' ∉ sliceGoodSet k d p ∩ {θ' | sliceBlaschkeZeroDist k d p θ' < t} :=
      fun N ↦ Set.not_subset.mp (hnot (1 / ((N : ℝ) + 1)) (by positivity))
    choose θ_seq hθ_ball hθ_not using hseq
    have hθ_lim : Tendsto θ_seq atTop (𝓝 θ'₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ (mem_ball.mp (hθ_ball n)).trans_le (le_trans ?_ hN.le)⟩
      gcongr
    have hev_good : ∀ᶠ n in atTop, θ_seq n ∈ sliceGoodSet k d p :=
      hθ_lim.eventually ((isOpen_sliceGoodSet k d p).mem_nhds hθ'₀)
    have hF_nz : ∀ᶠ n in atTop,
        ∀ w ∈ Metric.ball α₀ r₀, Polynomial.eval w (slicePoly k p (θ_seq n)) ≠ 0 := by
      filter_upwards [hev_good] with n hn w hw
      intro hrt
      apply hθ_not n
      refine ⟨hn, (sliceBlaschkeZeroDist_lt_iff_of_mem k hd hp_nz hn ht0 ht_lt1).mpr ⟨w, hrt, ?_⟩⟩
      have hw_dist : ‖w - α₀‖ < r₀ := mem_ball_iff_norm.mp hw
      calc ‖w‖ = ‖(w - α₀) + α₀‖ := by ring_nf
        _ ≤ ‖w - α₀‖ + ‖α₀‖ := norm_add_le _ _
        _ < r₀ + ‖α₀‖ := by gcongr
        _ < (1 - t)⁻¹ := by dsimp [r₀]; linarith
    have hconv_unif : ∀ K ⊆ Metric.ball α₀ r₀, IsCompact K →
        TendstoUniformlyOn (fun n w ↦ Polynomial.eval w (slicePoly k p (θ_seq n)))
          (fun w ↦ Polynomial.eval w (slicePoly k p θ'₀)) atTop K := fun K _ hK ↦ by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let ζ_seq (n : ℕ) := polydiscRadialPoint (fun _ ↦ 1) (θ_seq n)
      let ζ'₀ := polydiscRadialPoint (fun _ ↦ 1) θ'₀
      have hζ_lim : Tendsto ζ_seq atTop (𝓝 ζ'₀) :=
        ((continuous_polydiscRadialPoint (fun _ ↦ (1 : ℝ))).continuousAt.tendsto).comp hθ_lim
      let Φ : (Fin m → ℂ) × ℂ → ℂ := fun pair ↦ eval (Fin.insertNth k pair.2 pair.1) p
      have hΦ_cont : Continuous Φ := p.continuous_eval.comp (continuous_pi fun i ↦ by
        rcases eq_or_ne i k with rfl | hne
        · simpa using continuous_snd
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          simp only [Fin.insertNth_apply_succAbove]
          fun_prop)
      have hbox : IsCompact ((Metric.closedBall ζ'₀ 1) ×ˢ K) :=
        (isCompact_closedBall ζ'₀ 1).prod hK
      have huc := hbox.uniformContinuousOn_of_continuous hΦ_cont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ, hδ_unif⟩ := huc ε hε
      have hev : ∀ᶠ n in atTop, dist (ζ_seq n) ζ'₀ < min δ 1 :=
        hζ_lim.eventually (Metric.ball_mem_nhds ζ'₀ (lt_min hδ zero_lt_one))
      filter_upwards [hev] with n hn w hw
      have hdist_le : ζ_seq n ∈ Metric.closedBall ζ'₀ 1 := (hn.trans_le (min_le_right _ _)).le
      have hdist_prod : dist (ζ_seq n, w) (ζ'₀, w) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hn.trans_le (min_le_left _ _)
      have heq_f : Polynomial.eval w (slicePoly k p θ'₀) = Φ (ζ'₀, w) :=
        (eval_insertNth_eq_eval_map_mvPolySplit k p w ζ'₀).symm
      have heq_Fn : Polynomial.eval w (slicePoly k p (θ_seq n)) = Φ (ζ_seq n, w) :=
        (eval_insertNth_eq_eval_map_mvPolySplit k p w (ζ_seq n)).symm
      rw [heq_f, heq_Fn, dist_comm]
      exact hδ_unif _ ⟨hdist_le, hw⟩ _ ⟨mem_closedBall_self zero_le_one, hw⟩ hdist_prod
    have hhur := Complex.hurwitz_of_tendstoUniformlyOn_isCompact isOpen_ball
      (convex_ball _ _).isPreconnected
      (Eventually.of_forall fun n ↦ (slicePoly k p (θ_seq n)).differentiable.differentiableOn)
      hconv_unif hF_nz.frequently
    rcases hhur with hok | hall0
    · exact hok α₀ (mem_ball_self hr₀) hα₀_rt
    · have ⟨_, hf_ne, _⟩ := slicePoly_nonvanishing_closedBall_of_mem_sliceGoodSet k hd hp_nz hθ'₀
      have hinf : (Metric.ball α₀ r₀).Infinite :=
        ((Set.Ioo_infinite hr₀).image fun s t₁ s₁ t₂ h ↦
          Complex.ofReal_injective (add_left_cancel h)).mono <| by
          rintro _ ⟨s, hs, rfl⟩
          rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_of_nonneg hs.1.le]
          exact hs.2
      exact hf_ne (Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun w hw ↦ by
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]; exact hall0 w hw))
  · by_cases hdeg : (mvPolySplit k p).natDegree = 0
    · convert isOpen_empty
      ext θ'; constructor
      · rintro ⟨hθ', hlt⟩
        have ⟨hf_deg, _, _⟩ :=
          slicePoly_nonvanishing_closedBall_of_mem_sliceGoodSet k hd hp_nz hθ'
        have hrt0 : (slicePoly k p θ').roots = 0 :=
          Multiset.card_eq_zero.mp <| Nat.eq_zero_of_le_zero <|
            (Polynomial.card_roots' _).trans_eq (hf_deg.trans hdeg)
        have hzeros : sliceBlaschkeZeros k d p θ' = Multiset.replicate (d k) 0 := by
          dsimp [sliceBlaschkeZeros]; rw [hrt0, hf_deg, hdeg, Nat.sub_zero]; simp
        have h1 : blaschkeZeroDist (sliceBlaschkeZeros k d p θ') = 1 := by
          rw [hzeros]; by_cases hdk : d k = 0
          · simp [hdk]
          · rw [blaschkeZeroDist_def]; split_ifs with hne
            · have heq : (Multiset.replicate (d k) (0 : ℂ)).toFinset = {0} := by
                ext x; simp [hdk]
              simp [heq]
            · exact absurd ⟨0, by simp [hdk]⟩ hne
        rw [Set.mem_ofPred_eq, sliceBlaschkeZeroDist_of_mem k d p hθ', h1] at hlt
        exact lt_irrefl 1 hlt
      · simp
    · convert isOpen_sliceGoodSet k d p
      ext θ'; constructor
      · exact fun h ↦ h.1
      · intro hθ'
        refine ⟨hθ', ?_⟩
        have ⟨hf_deg, hf_ne, hf_closed⟩ :=
          slicePoly_nonvanishing_closedBall_of_mem_sliceGoodSet k hd hp_nz hθ'
        have hf_pos : 0 < (slicePoly k p θ').natDegree := by omega
        have hroots_ne : (slicePoly k p θ').roots ≠ 0 := by
          rw [← Multiset.card_pos,
            ← (IsAlgClosed.splits (slicePoly k p θ')).natDegree_eq_card_roots]
          exact hf_pos
        obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
        have hα_rt : Polynomial.eval α (slicePoly k p θ') = 0 :=
          (Polynomial.mem_roots hf_ne).mp hα
        have hα_gt : 1 < ‖α‖ := by
          by_contra! hle
          exact hf_closed α (mem_closedBall_zero_iff.mpr hle) hα_rt
        have ha_mem : (starRingEnd ℂ α)⁻¹ ∈ sliceBlaschkeZeros k d p θ' :=
          Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨α, hα, rfl⟩))
        rw [Set.mem_ofPred_eq, sliceBlaschkeZeroDist_of_mem k d p hθ']
        refine (blaschkeZeroDist_le_one_sub_norm ha_mem).trans_lt ?_
        rw [norm_inv, Complex.norm_conj]
        linarith [inv_pos.mpr (zero_lt_one.trans hα_gt)]

theorem measurable_sliceBlaschkeZeroDist {m : ℕ} (k : Fin (m + 1)) {d : Fin (m + 1) → ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0) :
    Measurable (sliceBlaschkeZeroDist k d p) := by
  refine measurable_of_Iio fun t ↦ ?_
  have hset : sliceBlaschkeZeroDist k d p ⁻¹' Iio t =
      (sliceGoodSet k d p ∩ {θ' | sliceBlaschkeZeroDist k d p θ' < t}) ∪
        (if 0 < t then (sliceGoodSet k d p)ᶜ else ∅) := by
    ext θ'; by_cases hθ' : θ' ∈ sliceGoodSet k d p
    · simp [hθ']
    · simp [hθ']
  rw [hset]
  refine (isOpen_sliceGoodSet_inter_lt k hd hp_nz t).measurableSet.union ?_
  split_ifs
  · exact (isOpen_sliceGoodSet k d p).measurableSet.compl
  · exact MeasurableSet.empty

theorem measurableSet_sliceSublevelSet {m : ℕ} (k : Fin (m + 1)) {d : Fin (m + 1) → ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0) (x : ℝ) :
    MeasurableSet (sliceSublevelSet k d p x) :=
  (measurable_sliceBlaschkeZeroDist k hd hp_nz) measurableSet_Iio

end SliceZeroDistDef

/-! ### Section 2: Resultant Lower Bound, $\log|F| \in L^1$, and $p = 1$ Level-Set Integrability -/

section LevelSetHardyOne

private lemma compact_torus_mvPoly_bound {ν : ℕ} (F : MvPolynomial (Fin ν) ℂ) :
    ∃ M : ℝ, 0 < M ∧ ∀ θ : Fin ν → AddCircle (1 : ℝ),
      ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) F‖ ≤ M := by
  have hcont : Continuous fun θ : Fin ν → AddCircle (1 : ℝ) ↦
      ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) F‖ :=
    (F.continuous_eval.comp (continuous_polydiscRadialPoint _)).norm
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun θ ↦ ?_⟩
  have h1 := hM₀ θ (mem_univ θ)
  rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
  exact h1.trans (le_max_left _ _)

private lemma norm_pow_sub_pow_le {x y : ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ∀ s : ℕ, ‖x ^ s - y ^ s‖ ≤ (s : ℝ) * R ^ s * ‖x - y‖
  | 0 => by simp
  | s + 1 => by
    have heq : x ^ (s + 1) - y ^ (s + 1) = (x ^ s - y ^ s) * x + y ^ s * (x - y) := by ring
    have ih := norm_pow_sub_pow_le hR hx hy s
    have hxR : ‖x‖ ≤ R := hx
    have hyR : ‖y ^ s‖ ≤ R ^ s := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hy s
    have hRs : R ^ s ≤ R ^ (s + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) s) hR
    calc ‖x ^ (s + 1) - y ^ (s + 1)‖
        ≤ ‖(x ^ s - y ^ s) * x‖ + ‖y ^ s * (x - y)‖ := heq ▸ norm_add_le _ _
      _ = ‖x ^ s - y ^ s‖ * ‖x‖ + ‖y ^ s‖ * ‖x - y‖ := by rw [norm_mul, norm_mul]
      _ ≤ ((s : ℝ) * R ^ s * ‖x - y‖) * R + R ^ s * ‖x - y‖ :=
          add_le_add (mul_le_mul ih hxR (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_right hyR (norm_nonneg _))
      _ = (s : ℝ) * R ^ (s + 1) * ‖x - y‖ + R ^ s * ‖x - y‖ := by rw [pow_succ]; ring
      _ ≤ (s : ℝ) * R ^ (s + 1) * ‖x - y‖ + R ^ (s + 1) * ‖x - y‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_right hRs (norm_nonneg _)) _
      _ = (((s + 1 : ℕ) : ℝ)) * R ^ (s + 1) * ‖x - y‖ := by push_cast; ring

/-- Uniform resultant upper bound in terms of the slice boundary zero-distance:
`|R_res(ζ')| ≤ C * ε_k(ϕ; ζ')` for all `θ' ∈ sliceGoodSet`. -/
theorem abs_eval_resultant_le_sliceBlaschkeZeroDist {m : ℕ} (k : Fin (m + 1))
    {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ' ∈ sliceGoodSet k d p,
      ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ')
        (Polynomial.resultant (mvPolySplit k p) (mvPolySplit k (mvPolyReflect d p)))‖ ≤
        C * sliceBlaschkeZeroDist k d p θ' := by
  let P := mvPolySplit k p
  let Q := mvPolySplit k (mvPolyReflect d p)
  let R_res := Polynomial.resultant P Q
  obtain ⟨M_R, hM_R_pos, hM_R⟩ := compact_torus_mvPoly_bound R_res
  obtain ⟨M_Q, hM_Q_pos, hM_Q⟩ := compact_torus_mvPoly_bound Q.leadingCoeff
  have hP_bd : ∃ M_c : ℝ, 0 < M_c ∧ ∀ s ∈ Finset.range (P.natDegree + 1),
      ∀ θ' : Fin m → AddCircle (1 : ℝ),
        ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ') (P.coeff s)‖ ≤ M_c := by
    choose M_s hM_s_pos hM_s using fun s : ℕ ↦ compact_torus_mvPoly_bound (P.coeff s)
    refine ⟨1 + ∑ s ∈ Finset.range (P.natDegree + 1), M_s s, by
      have : 0 ≤ ∑ s ∈ Finset.range (P.natDegree + 1), M_s s :=
        Finset.sum_nonneg fun s _ ↦ (hM_s_pos s).le
      linarith, fun s hs θ' ↦ ?_⟩
    exact (hM_s s θ').trans <| le_trans (Finset.single_le_sum (fun i _ ↦ (hM_s_pos i).le) hs)
      (by linarith)
  obtain ⟨M_c, hM_c_pos, hM_c⟩ := hP_bd
  let M_unif : ℝ := max 1 (((P.natDegree : ℝ) + 1) * M_c)
  let M_lip : ℝ := 1 + ∑ s ∈ Finset.range (P.natDegree + 1), M_c * (s : ℝ) * (2 : ℝ) ^ s
  have hM_unif_ge1 : 1 ≤ M_unif := le_max_left _ _
  have hM_lip_pos : 0 < M_lip := by
    have : 0 ≤ ∑ s ∈ Finset.range (P.natDegree + 1), M_c * (s : ℝ) * (2 : ℝ) ^ s :=
      Finset.sum_nonneg fun s _ ↦ by positivity
    dsimp [M_lip]; linarith
  let C : ℝ := max (2 * M_R) (M_Q ^ P.natDegree * M_unif ^ Q.natDegree * (4 * M_lip))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun θ' hθ' ↦ ?_⟩
  let ε := sliceBlaschkeZeroDist k d p θ'
  by_cases hhalf : 1 / 2 ≤ ε
  · calc ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ') R_res‖
        ≤ M_R := hM_R θ'
      _ ≤ (2 * M_R) * ε := by nlinarith
      _ ≤ C * ε := mul_le_mul_of_nonneg_right (le_max_left _ _)
          (sliceBlaschkeZeroDist_pos_of_mem k hd hp_nz hθ').le
  · push Not at hhalf
    have hε_pos : 0 < ε := sliceBlaschkeZeroDist_pos_of_mem k hd hp_nz hθ'
    have ⟨hf_deg, hf_ne, hf_closed⟩ :=
      slicePoly_nonvanishing_closedBall_of_mem_sliceGoodSet k hd hp_nz hθ'
    let ζ' := polydiscRadialPoint (fun _ ↦ 1) θ'
    have hζ' : ∀ j, ‖ζ' j‖ = 1 := norm_polydiscRadialPoint_one m θ'
    let f : Polynomial ℂ := slicePoly k p θ'
    let g : Polynomial ℂ := Polynomial.map (eval ζ') Q
    have hg_deg : g.natDegree = Q.natDegree := le_antisymm Polynomial.natDegree_map_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hθ'.2.1))
    have hg_lc : g.leadingCoeff = eval ζ' Q.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hg_deg, Polynomial.coeff_map]; rfl
    have hg_ne : g ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (hg_lc ▸ hθ'.2.1)
    have hne_fin : (sliceBlaschkeZeros k d p θ').toFinset.Nonempty := by
      by_contra hempty
      have heq1 : ε = 1 := by
        dsimp [ε]; rw [sliceBlaschkeZeroDist_of_mem k d p hθ']
        rw [blaschkeZeroDist_def]; split_ifs; rfl
      linarith
    obtain ⟨a₀, ha₀_mem, ha₀_min⟩ :=
      (sliceBlaschkeZeros k d p θ').toFinset.exists_mem_eq_inf' hne_fin (fun x ↦ 1 - ‖x‖)
    have hε_eq : ε = 1 - ‖a₀‖ := by
      dsimp [ε]; rw [sliceBlaschkeZeroDist_of_mem k d p hθ']
      rw [blaschkeZeroDist_def]; split_ifs; exact ha₀_min
    have ha₀_ne0 : a₀ ≠ 0 := by
      intro h0; rw [h0, norm_zero, sub_zero] at hε_eq; linarith
    obtain ⟨α₀, hα₀_mem, ha₀_eq⟩ : ∃ α₀ ∈ f.roots, (starRingEnd ℂ α₀)⁻¹ = a₀ := by
      rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ha₀_mem) with ha0 | har
      · exact absurd (Multiset.eq_of_mem_replicate ha0) ha₀_ne0
      · exact Multiset.mem_map.mp har
    have hα₀_rt : Polynomial.eval α₀ f = 0 := (Polynomial.mem_roots hf_ne).mp hα₀_mem
    have hα₀_gt : 1 < ‖α₀‖ := by
      by_contra! hle
      exact hf_closed α₀ (mem_closedBall_zero_iff.mpr hle) hα₀_rt
    have hnorm_a₀ : ‖a₀‖ = ‖α₀‖⁻¹ := by rw [← ha₀_eq, norm_inv, Complex.norm_conj]
    have hα₀_le2 : ‖α₀‖ ≤ 2 := by
      have : (1 / 2 : ℝ) < ‖a₀‖ := by linarith
      rw [hnorm_a₀, one_div] at this
      exact ((inv_lt_inv₀ two_pos (zero_lt_one.trans hα₀_gt)).mp this).le
    have hdiff_le : ‖a₀ - α₀‖ ≤ 4 * ε := by
      have hconj_ne : starRingEnd ℂ α₀ ≠ 0 :=
        (map_ne_zero _).mpr (norm_pos_iff.mp (zero_lt_one.trans hα₀_gt))
      have hmul : (a₀ - α₀) * starRingEnd ℂ α₀ = (1 : ℂ) - ((‖α₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [sub_mul, ← ha₀_eq, inv_mul_cancel₀ hconj_ne, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      have hnorm_mul := congrArg norm hmul
      rw [norm_mul, Complex.norm_conj,
        show (1 : ℂ) - ((‖α₀‖ ^ 2 : ℝ) : ℂ) = (-((‖α₀‖ ^ 2 - 1 : ℝ) : ℂ)) by push_cast; ring,
        norm_neg, Complex.norm_of_nonneg (by nlinarith)] at hnorm_mul
      have hdiv : ‖a₀ - α₀‖ = (‖α₀‖ ^ 2 - 1) / ‖α₀‖ := by
        rw [← hnorm_mul, mul_div_cancel_right₀ _ (zero_lt_one.trans hα₀_gt).ne']
      have hsub : (‖α₀‖ ^ 2 - 1) / ‖α₀‖ = (1 - ‖a₀‖) * (1 + ‖a₀‖) / ‖a₀‖ := by
        rw [hnorm_a₀]; field_simp [(zero_lt_one.trans hα₀_gt).ne']; ring
      have ha₀_half : 1 / 2 ≤ ‖a₀‖ := by linarith
      have ha₀_le1 : ‖a₀‖ ≤ 1 := by linarith
      rw [hdiv, hsub, ← hε_eq]
      calc ε * (1 + ‖a₀‖) / ‖a₀‖ ≤ ε * 2 / (1 / 2) := by
            gcongr; linarith
        _ = 4 * ε := by ring
    have hfa₀_le : ‖Polynomial.eval a₀ f‖ ≤ 4 * M_lip * ε := by
      have hdiff_f : Polynomial.eval a₀ f = Polynomial.eval a₀ f - Polynomial.eval α₀ f := by
        rw [hα₀_rt, sub_zero]
      rw [hdiff_f]
      have hsum_f (w : ℂ) : Polynomial.eval w f =
          ∑ s ∈ Finset.range (P.natDegree + 1), eval ζ' (P.coeff s) * w ^ s := by
        dsimp [f, slicePoly]
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Polynomial.coeff_map]
      rw [hsum_f a₀, hsum_f α₀, ← Finset.sum_sub_distrib]
      calc ‖∑ s ∈ Finset.range (P.natDegree + 1),
              (eval ζ' (P.coeff s) * a₀ ^ s - eval ζ' (P.coeff s) * α₀ ^ s)‖
          ≤ ∑ s ∈ Finset.range (P.natDegree + 1),
              ‖eval ζ' (P.coeff s) * (a₀ ^ s - α₀ ^ s)‖ := by
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun s _ ↦ ?_)
            rw [← mul_sub]
        _ ≤ ∑ s ∈ Finset.range (P.natDegree + 1), M_c * ((s : ℝ) * (2 : ℝ) ^ s * ‖a₀ - α₀‖) := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            rw [norm_mul]
            exact mul_le_mul (hM_c s hs θ')
              (norm_pow_sub_pow_le (by norm_num) (by linarith) hα₀_le2 s)
              (norm_nonneg _) hM_c_pos.le
        _ = (∑ s ∈ Finset.range (P.natDegree + 1), M_c * (s : ℝ) * (2 : ℝ) ^ s) * ‖a₀ - α₀‖ := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ by ring
        _ ≤ M_lip * (4 * ε) := mul_le_mul (by dsimp [M_lip]; linarith) hdiff_le
            (norm_nonneg _) hM_lip_pos.le
        _ = 4 * M_lip * ε := by ring
    have hf_unif : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖Polynomial.eval w f‖ ≤ M_unif := fun w hw ↦ by
      dsimp [f, slicePoly]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
      calc ‖∑ s ∈ Finset.range (P.natDegree + 1), (Polynomial.map (eval ζ') P).coeff s * w ^ s‖
          ≤ ∑ s ∈ Finset.range (P.natDegree + 1), ‖eval ζ' (P.coeff s)‖ * ‖w‖ ^ s := by
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun s _ ↦ ?_)
            rw [Polynomial.coeff_map, norm_mul, norm_pow]
        _ ≤ ∑ s ∈ Finset.range (P.natDegree + 1), M_c * 1 := by
            refine Finset.sum_le_sum fun s hs ↦ mul_le_mul (hM_c s hs θ')
              (pow_le_one₀ (norm_nonneg _) hw) (pow_nonneg (norm_nonneg _) _) hM_c_pos.le
        _ = ((P.natDegree : ℝ) + 1) * M_c := by simp
        _ ≤ M_unif := le_max_right _ _
    have hg_eval_nz (b : ℂ) (hb0 : b ≠ 0) :
        Polynomial.eval b g = 0 ↔ Polynomial.eval ((starRingEnd ℂ b)⁻¹) f = 0 := by
      dsimp [g, f, slicePoly, Q, P]
      rw [← eval_insertNth_eq_eval_map_mvPolySplit, ← eval_insertNth_eq_eval_map_mvPolySplit]
      have hnz : ∀ j : Fin (m + 1), Fin.insertNth (α := fun _ ↦ ℂ) k b ζ' j ≠ 0 := fun j ↦ by
        rcases eq_or_ne j k with rfl | hne
        · simpa using hb0
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
          rw [Fin.insertNth_apply_succAbove]
          exact norm_ne_zero_iff.mp (by rw [hζ' i]; exact one_ne_zero)
      have harg : (fun j ↦ (starRingEnd ℂ (Fin.insertNth (α := fun _ ↦ ℂ) k b ζ' j))⁻¹) =
          Fin.insertNth (α := fun _ ↦ ℂ) k ((starRingEnd ℂ b)⁻¹) ζ' := by
        ext j; rcases eq_or_ne j k with rfl | hne
        · simp
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
          simp only [Fin.insertNth_apply_succAbove]
          exact inv_eq_of_mul_eq_one_left
            (by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ' i]; norm_num)
      rw [eval_mvPolyReflect_eq hd hnz, harg]
      have hprod_ne : (∏ j : Fin (m + 1), Fin.insertNth (α := fun _ ↦ ℂ) k b ζ' j ^ d j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hnz j)
      simp [mul_eq_zero, hprod_ne, map_eq_zero, ζ']
    have ha₀_root_g : a₀ ∈ g.roots := (Polynomial.mem_roots hg_ne).mpr <|
      (hg_eval_nz a₀ ha₀_ne0).mpr
        (by rw [← ha₀_eq, map_inv₀, starRingEnd_self_apply, inv_inv]; exact hα₀_rt)
    have hg_roots_le1 : ∀ b ∈ g.roots, ‖b‖ ≤ 1 := fun b hb ↦ by
      by_cases hb0 : b = 0
      · rw [hb0, norm_zero]; exact zero_le_one
      · have hrt_f := (hg_eval_nz b hb0).mp ((Polynomial.mem_roots hg_ne).mp hb)
        have hgt1 : 1 < ‖(starRingEnd ℂ b)⁻¹‖ := by
          by_contra! hle
          exact hf_closed _ (mem_closedBall_zero_iff.mpr hle) hrt_f
        rw [norm_inv, Complex.norm_conj] at hgt1
        exact ((one_lt_inv₀ (norm_pos_iff.mpr hb0)).mp hgt1).le
    have hres_eq : ‖eval ζ' R_res‖ =
        ‖g.leadingCoeff‖ ^ P.natDegree * ‖(g.roots.map f.eval).prod‖ := by
      have hm := Polynomial.resultant_map_map (eval ζ') (f := P) (g := Q)
        (m := P.natDegree) (n := Q.natDegree)
      have hcomm := Polynomial.resultant_comm f g P.natDegree Q.natDegree
      have hprod := Polynomial.resultant_eq_prod_eval g f P.natDegree
        (hf_deg ▸ le_rfl) (IsAlgClosed.splits g)
      change ‖eval ζ' (Polynomial.resultant P Q P.natDegree Q.natDegree)‖ = _
      rw [← hm]
      change ‖Polynomial.resultant f g P.natDegree Q.natDegree‖ = _
      rw [hcomm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        ← hg_deg, hprod, norm_mul, norm_pow]
    have hprod_le : ‖(g.roots.map f.eval).prod‖ ≤ (4 * M_lip * ε) * M_unif ^ Q.natDegree := by
      rw [← Multiset.cons_erase ha₀_root_g, Multiset.map_cons, Multiset.prod_cons, norm_mul]
      have hrest_le : ‖((g.roots.erase a₀).map f.eval).prod‖ ≤ M_unif ^ Q.natDegree := by
        rw [Multiset.norm_prod]
        calc (((g.roots.erase a₀).map f.eval).map norm).prod
            ≤ ((g.roots.erase a₀).map (fun _ ↦ M_unif)).prod := by
              rw [Multiset.map_map]
              refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _) fun b hb ↦ ?_
              exact hf_unif b (hg_roots_le1 b (Multiset.mem_of_mem_erase hb))
          _ = M_unif ^ (g.roots.erase a₀).card := by simp
          _ ≤ M_unif ^ Q.natDegree := pow_le_pow_right₀ hM_unif_ge1
              ((Multiset.card_le_card (Multiset.erase_le a₀ g.roots)).trans
                (hg_deg ▸ Polynomial.card_roots' g))
      exact mul_le_mul hfa₀_le hrest_le (norm_nonneg _) (by positivity)
    dsimp only [ζ', R_res, P, Q] at hres_eq ⊢
    calc ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ')
            (Polynomial.resultant (mvPolySplit k p) (mvPolySplit k (mvPolyReflect d p)))‖
        = ‖g.leadingCoeff‖ ^ P.natDegree * ‖(g.roots.map f.eval).prod‖ := hres_eq
      _ ≤ M_Q ^ P.natDegree * ((4 * M_lip * ε) * M_unif ^ Q.natDegree) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hg_lc ▸ hM_Q θ') _) hprod_le
            (norm_nonneg _) (pow_nonneg hM_Q_pos.le _)
      _ = (M_Q ^ P.natDegree * M_unif ^ Q.natDegree * (4 * M_lip)) * ε := by ring
      _ ≤ C * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε_pos.le

private lemma lintegral_log_neg_mvPoly_torus_lt_top :
    ∀ (ν : ℕ) (F : MvPolynomial (Fin ν) ℂ), F ≠ 0 →
      (∫⁻ θ : Fin ν → AddCircle (1 : ℝ),
        ENNReal.ofReal (max (-Real.log ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) F‖) 0)
        ∂polydiscTorusMeasure ν) < ⊤
  | 0, F, _ => by
    have hconst : ∀ θ : Fin 0 → AddCircle (1 : ℝ),
        ENNReal.ofReal (max (-Real.log ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) F‖) 0) =
          ENNReal.ofReal (max (-Real.log ‖eval 0 F‖) 0) := fun θ ↦ by
      have h0 : polydiscRadialPoint (fun _ ↦ 1) θ = 0 := Subsingleton.elim _ _
      rw [h0]
    simp_rw [hconst, lintegral_const, measure_univ, mul_one, ENNReal.ofReal_lt_top]
  | ν + 1, F, hF => by
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let P := mvPolySplit 0 F
    have hP : P ≠ 0 := fun h ↦ hF ((mvPolySplit 0).injective (by simpa [P] using h))
    let r : ℕ := P.natTrailingDegree
    let G : Polynomial (MvPolynomial (Fin ν) ℂ) :=
      ∑ i ∈ Finset.range (P.natDegree + 1 - r), Polynomial.monomial i (P.coeff (i + r))
    have hr_le : r ≤ P.natDegree := P.natTrailingDegree_le_natDegree
    have hP_eq : P = Polynomial.X ^ r * G := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hm
      · dsimp [G]
        conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
        rw [Finset.sum_eq_single (m - r)]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Nat.sub_add_cancel hm]
        · intro i _ hi; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi
        · intro hnot; rw [Finset.mem_range] at hnot
          have hm_gt : P.natDegree < m := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Nat.sub_add_cancel hm]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hm_gt
      · have hlt : m < P.natTrailingDegree := by dsimp [r] at hm; omega
        exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt
    have hc₀_ne : G.coeff 0 ≠ 0 := by
      have h0_mem : 0 ∈ Finset.range (P.natDegree + 1 - r) :=
        Finset.mem_range.mpr (by omega)
      have hc0 : G.coeff 0 = P.coeff r := by
        dsimp [G]
        rw [← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
        rw [Finset.sum_eq_single 0 (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi)
          (fun h ↦ absurd h0_mem h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add]
      rw [hc0]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP
    obtain ⟨M_F, hM_F_pos, hM_F⟩ := compact_torus_mvPoly_bound F
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (ν + 1) ↦ AddCircle (1 : ℝ)) 0).symm
    have hmp : MeasurePreserving e
        ((@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩).prod (polydiscTorusMeasure ν))
        (polydiscTorusMeasure (ν + 1)) := by
      rw [polydiscTorusMeasure_def, polydiscTorusMeasure_def]
      exact (measurePreserving_piFinSuccAbove
        (fun _ : Fin (ν + 1) ↦ @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) 0).symm
    have hmeas_F : Measurable fun θ : Fin (ν + 1) → AddCircle (1 : ℝ) ↦
        ENNReal.ofReal (max (-Real.log ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) F‖) 0) :=
      (((F.continuous_eval.comp (continuous_polydiscRadialPoint _)).norm.measurable.log.neg.max
        measurable_const)).ennreal_ofReal
    rw [← hmp.lintegral_comp' hmeas_F.aemeasurable]
    have hvol1 : (volume : Measure (AddCircle (1 : ℝ))) =
        @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩ := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    have hslice_le : ∀ θ'' : Fin ν → AddCircle (1 : ℝ),
        eval (polydiscRadialPoint (fun _ ↦ 1) θ'') (G.coeff 0) ≠ 0 →
        (∫⁻ θ₁ : AddCircle (1 : ℝ),
          ENNReal.ofReal (max (-Real.log
            ‖eval (polydiscRadialPoint (fun _ ↦ 1) (e (θ₁, θ''))) F‖) 0)
          ∂@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ≤
          ENNReal.ofReal (max (Real.log M_F) 0) +
            ENNReal.ofReal (max (-Real.log
              ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ'') (G.coeff 0)‖) 0) :=
      fun θ'' hc0_ev ↦ by
      let ζ'' := polydiscRadialPoint (fun _ ↦ 1) θ''
      let f_poly : Polynomial ℂ := Polynomial.map (eval ζ'') P
      let g_poly : Polynomial ℂ := Polynomial.map (eval ζ'') G
      have hg0 : g_poly.eval 0 ≠ 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero]; dsimp [g_poly]; rw [Polynomial.coeff_map]
        exact hc0_ev
      have hg_ne : g_poly ≠ 0 := fun h0 ↦ hg0 (by simp [h0])
      have hg_an : AnalyticOnNhd ℂ (fun z ↦ Polynomial.eval z g_poly) (Metric.closedBall 0 |1|) :=
        fun z _ ↦ g_poly.differentiable.analyticAt z
      have hci : CircleIntegrable (fun z ↦ Real.log ‖Polynomial.eval z g_poly‖) 0 1 :=
        (hg_an.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
      have hjen := hg_an.circleAverage_log_norm hg0
      have hsum_nn : 0 ≤ ∑ᶠ u : ℂ,
          (MeromorphicOn.divisor (fun z ↦ Polynomial.eval z g_poly)
            (Metric.closedBall 0 |1|) u : ℝ) * Real.log (1 * ‖(0 : ℂ) - u‖⁻¹) := by
        refine finsum_nonneg fun u ↦ ?_
        by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |1|
        · by_cases hu0 : u = 0
          · subst hu0; simp
          · rw [hg_an.meromorphicOn.divisor_apply hu]
            refine mul_nonneg (Int.cast_nonneg
              (WithTop.untop₀_nonneg.mpr (hg_an u hu).meromorphicOrderAt_nonneg))
              (Real.log_nonneg ?_)
            rw [one_mul, zero_sub, norm_neg, one_le_inv_iff₀]
            refine ⟨norm_pos_iff.mpr hu0, ?_⟩
            simpa [mem_closedBall_zero_iff] using hu
        · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu, Int.cast_zero, zero_mul]
      have havg_ge : Real.log ‖g_poly.eval 0‖ ≤
          ∫ θ₁ : AddCircle (1 : ℝ),
            Real.log ‖Polynomial.eval (PolydiscHardyCore.circleChar θ₁) g_poly‖
            ∂@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩ := by
        have hcomp := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
          (fun z ↦ Real.log ‖Polynomial.eval z g_poly‖) 0 1
        have heq_f : (fun t : AddCircle (1 : ℝ) ↦
            Real.log ‖Polynomial.eval (((1 : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ) + 0) g_poly‖) =
            fun θ₁ ↦ Real.log ‖Polynomial.eval (PolydiscHardyCore.circleChar θ₁) g_poly‖ := by
          funext θ₁
          congr 3
          rw [PolydiscHardyCore.circleChar_def, fourier_apply]
          simp
        rw [heq_f] at hcomp
        rw [hcomp, hjen]
        linarith
      have hlog_int : Integrable
          (fun θ₁ : AddCircle (1 : ℝ) ↦
            Real.log ‖Polynomial.eval (PolydiscHardyCore.circleChar θ₁) g_poly‖)
          (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) := by
        have hcomp_mul : IntervalIntegrable
            (fun t : ℝ ↦ Real.log ‖Polynomial.eval (circleMap 0 1 (2 * π * t)) g_poly‖)
            volume 0 1 := by
          have h1 := hci.comp_mul_left (c := 2 * π)
          simpa [Real.two_pi_pos.ne', mul_zero, div_self Real.two_pi_pos.ne'] using h1
        have hIoc : IntegrableOn
            (fun t : ℝ ↦ Real.log
              ‖Polynomial.eval (PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ))) g_poly‖)
            (Set.Ioc 0 1) volume := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          refine hcomp_mul.congr fun t _ ↦ ?_
          congr 3
          rw [PolydiscHardyCore.circleChar_coe_real, circleMap_zero, Complex.ofReal_one, one_mul]
          congr 1; push_cast; ring
        have hmeas_g : Measurable fun θ₁ : AddCircle (1 : ℝ) ↦
            Real.log ‖Polynomial.eval (PolydiscHardyCore.circleChar θ₁) g_poly‖ :=
          (g_poly.continuous.comp PolydiscHardyCore.continuous_circleChar).norm.measurable.log
        refine ⟨hmeas_g.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_norm, ← hvol1, ← AddCircle.lintegral_preimage 1 0]
        simpa [hasFiniteIntegral_iff_norm] using hIoc.hasFiniteIntegral
      have hnorm_eq : ∀ θ₁ : AddCircle (1 : ℝ),
          ‖eval (polydiscRadialPoint (fun _ ↦ 1) (e (θ₁, θ''))) F‖ =
            ‖Polynomial.eval (PolydiscHardyCore.circleChar θ₁) g_poly‖ := fun θ₁ ↦ by
        have he_eq : polydiscRadialPoint (fun _ ↦ 1) (e (θ₁, θ'')) =
            Fin.insertNth 0 (PolydiscHardyCore.circleChar θ₁) ζ'' := by
          ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
          · have h0 : e (θ₁, θ'') 0 = θ₁ := by simp [e]
            rw [polydiscRadialPoint_apply, h0, Fin.insertNth_apply_same, Complex.ofReal_one,
              one_mul, PolydiscHardyCore.circleChar_def]
          · have hj : e (θ₁, θ'') j.succ = θ'' j := by simp [e]
            dsimp only [ζ'']
            rw [polydiscRadialPoint_apply, hj, show j.succ = (0 : Fin (ν + 1)).succAbove j from rfl,
              Fin.insertNth_apply_succAbove, polydiscRadialPoint_apply]
        rw [he_eq, eval_insertNth_eq_eval_map_mvPolySplit]
        change ‖Polynomial.eval (PolydiscHardyCore.circleChar θ₁) f_poly‖ = _
        have hf_eq : f_poly = Polynomial.X ^ r * g_poly := by
          dsimp [f_poly, g_poly]
          rw [hP_eq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
        rw [hf_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow,
          PolydiscHardyCore.norm_circleChar, one_pow, one_mul]
      have hae_le : ∀ᵐ θ₁ ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩),
          max (-Real.log ‖eval (polydiscRadialPoint (fun _ ↦ 1) (e (θ₁, θ''))) F‖) 0 ≤
            max (Real.log M_F) 0 -
              Real.log ‖Polynomial.eval (PolydiscHardyCore.circleChar θ₁) g_poly‖ := by
        have hinj : Function.Injective PolydiscHardyCore.circleChar := fun a b h ↦ by
          apply AddCircle.injective_toCircle (T := (1 : ℝ)) (by norm_num)
          rw [PolydiscHardyCore.circleChar_def, PolydiscHardyCore.circleChar_def,
            fourier_apply, fourier_apply, one_zsmul, one_zsmul] at h
          exact Subtype.ext h
        have hfin : (PolydiscHardyCore.circleChar ⁻¹' (g_poly.roots.toFinset : Set ℂ)).Finite :=
          (Finset.finite_toSet _).preimage hinj.injOn
        have hsing_zero : ∀ θ₀ : AddCircle (1 : ℝ),
            (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) {θ₀} = 0 := fun θ₀ ↦ by
          rw [← hvol1]
          simp
        have hfinset_zero : ∀ s : Finset (AddCircle (1 : ℝ)),
            (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) (s : Set _) = 0 := fun s ↦ by
          induction s using Finset.cons_induction_on with
          | empty => simp
          | cons a s _ ih =>
            rw [Finset.coe_cons, Set.insert_eq]
            exact measure_union_null (hsing_zero a) ih
        have hnull : (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)
            (PolydiscHardyCore.circleChar ⁻¹' (g_poly.roots.toFinset : Set ℂ)) = 0 := by
          rw [← hfin.coe_toFinset]
          exact hfinset_zero hfin.toFinset
        have hae_ne : ∀ᵐ θ₁ ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩),
            PolydiscHardyCore.circleChar θ₁ ∉ (g_poly.roots.toFinset : Set ℂ) := by
          rw [ae_iff]
          convert hnull using 2
          ext θ₁; simp
        filter_upwards [hae_ne] with θ₁ hθ₁
        have hne0 : Polynomial.eval (PolydiscHardyCore.circleChar θ₁) g_poly ≠ 0 := fun h0 ↦
          hθ₁ ((Polynomial.mem_roots hg_ne).mpr h0 |> Multiset.mem_toFinset.mpr)
        have hpos : 0 < ‖Polynomial.eval (PolydiscHardyCore.circleChar θ₁) g_poly‖ :=
          norm_pos_iff.mpr hne0
        have hle_MF : Real.log ‖Polynomial.eval (PolydiscHardyCore.circleChar θ₁) g_poly‖ ≤
            Real.log M_F := by
          rw [← hnorm_eq θ₁]
          exact Real.log_le_log (hnorm_eq θ₁ ▸ hpos) (hM_F _)
        rw [hnorm_eq θ₁]
        have h1 : -Real.log ‖Polynomial.eval (PolydiscHardyCore.circleChar θ₁) g_poly‖ ≤
            max (Real.log M_F) 0 -
              Real.log ‖Polynomial.eval (PolydiscHardyCore.circleChar θ₁) g_poly‖ := by
          linarith [le_max_right (Real.log M_F) 0]
        have h2 : 0 ≤ max (Real.log M_F) 0 -
            Real.log ‖Polynomial.eval (PolydiscHardyCore.circleChar θ₁) g_poly‖ := by
          linarith [hle_MF, le_max_left (Real.log M_F) 0]
        exact max_le h1 h2
      have hrhs_int : Integrable (fun θ₁ : AddCircle (1 : ℝ) ↦
          max (Real.log M_F) 0 -
            Real.log ‖Polynomial.eval (PolydiscHardyCore.circleChar θ₁) g_poly‖)
          (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) :=
        (integrable_const _).sub hlog_int
      have hlint : (∫⁻ θ₁ : AddCircle (1 : ℝ),
          ENNReal.ofReal (max (-Real.log
            ‖eval (polydiscRadialPoint (fun _ ↦ 1) (e (θ₁, θ''))) F‖) 0)
          ∂@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ≤
          ∫⁻ θ₁ : AddCircle (1 : ℝ),
            ENNReal.ofReal (max (Real.log M_F) 0 -
              Real.log ‖Polynomial.eval (PolydiscHardyCore.circleChar θ₁) g_poly‖)
            ∂@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩ :=
        lintegral_mono_ae (hae_le.mono fun θ₁ h ↦ ENNReal.ofReal_le_ofReal h)
      have hrhs_nonneg : 0 ≤ᵐ[@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩]
          fun θ₁ : AddCircle (1 : ℝ) ↦
            max (Real.log M_F) 0 -
              Real.log ‖Polynomial.eval (PolydiscHardyCore.circleChar θ₁) g_poly‖ :=
        hae_le.mono fun _ h ↦ (le_max_right _ _).trans h
      rw [← ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_nonneg] at hlint
      refine hlint.trans ?_
      rw [integral_sub (integrable_const _) hlog_int, integral_const, MeasureTheory.probReal_univ,
        one_smul]
      calc ENNReal.ofReal (max (Real.log M_F) 0 -
              ∫ θ₁ : AddCircle (1 : ℝ),
                Real.log ‖Polynomial.eval (PolydiscHardyCore.circleChar θ₁) g_poly‖
                ∂@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)
          ≤ ENNReal.ofReal (max (Real.log M_F) 0 + max (-Real.log ‖g_poly.eval 0‖) 0) :=
            ENNReal.ofReal_le_ofReal
              (by linarith [havg_ge, le_max_left (-Real.log ‖g_poly.eval 0‖) 0])
        _ = ENNReal.ofReal (max (Real.log M_F) 0) +
              ENNReal.ofReal (max (-Real.log ‖eval ζ'' (G.coeff 0)‖) 0) := by
            rw [ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
            congr 4
            dsimp [g_poly]
            rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    have hae_c0 : ∀ᵐ θ'' ∂polydiscTorusMeasure ν,
        eval (polydiscRadialPoint (fun _ ↦ 1) θ'') (G.coeff 0) ≠ 0 := by
      rw [ae_iff]
      convert polydiscTorusMeasure_setOf_eval_eq_zero hc₀_ne using 2
      ext θ''; simp
    have hcomp_meas : Measurable fun pair : AddCircle (1 : ℝ) × (Fin ν → AddCircle (1 : ℝ)) ↦
        ENNReal.ofReal (max (-Real.log
          ‖eval (polydiscRadialPoint (fun _ ↦ 1) (e pair)) F‖) 0) :=
      hmeas_F.comp e.measurable
    rw [lintegral_prod_symm _ hcomp_meas.aemeasurable]
    have hae_int : (fun θ'' : Fin ν → AddCircle (1 : ℝ) ↦
        ∫⁻ θ₁ : AddCircle (1 : ℝ),
          ENNReal.ofReal (max (-Real.log
            ‖eval (polydiscRadialPoint (fun _ ↦ 1) (e (θ₁, θ''))) F‖) 0)
          ∂@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ≤ᵐ[polydiscTorusMeasure ν]
        fun θ'' ↦ ENNReal.ofReal (max (Real.log M_F) 0) +
          ENNReal.ofReal (max (-Real.log
            ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ'') (G.coeff 0)‖) 0) :=
      hae_c0.mono hslice_le
    have hih := lintegral_log_neg_mvPoly_torus_lt_top ν (G.coeff 0) hc₀_ne
    calc ∫⁻ θ'' : Fin ν → AddCircle (1 : ℝ), ∫⁻ θ₁ : AddCircle (1 : ℝ),
            ENNReal.ofReal (max (-Real.log
              ‖eval (polydiscRadialPoint (fun _ ↦ 1) (e (θ₁, θ''))) F‖) 0)
            ∂@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩ ∂polydiscTorusMeasure ν
        ≤ ∫⁻ θ'' : Fin ν → AddCircle (1 : ℝ),
            (ENNReal.ofReal (max (Real.log M_F) 0) +
              ENNReal.ofReal (max (-Real.log
                ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ'') (G.coeff 0)‖) 0))
            ∂polydiscTorusMeasure ν := lintegral_mono_ae hae_int
      _ = ENNReal.ofReal (max (Real.log M_F) 0) +
            ∫⁻ θ'' : Fin ν → AddCircle (1 : ℝ),
              ENNReal.ofReal (max (-Real.log
                ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ'') (G.coeff 0)‖) 0)
              ∂polydiscTorusMeasure ν := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hih⟩

/-- Integrability of `log ‖eval ζ F‖` on `𝕋^ν` for any nonzero multivariate polynomial `F`. -/
theorem integrable_log_norm_mvPoly_torus {ν : ℕ} (F : MvPolynomial (Fin ν) ℂ) (hF : F ≠ 0) :
    Integrable (fun θ : Fin ν → AddCircle (1 : ℝ) ↦
      Real.log ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) F‖) (polydiscTorusMeasure ν) := by
  obtain ⟨M_F, _, hM_F⟩ := compact_torus_mvPoly_bound F
  have hmeas : Measurable fun θ : Fin ν → AddCircle (1 : ℝ) ↦
      Real.log ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) F‖ :=
    (F.continuous_eval.comp (continuous_polydiscRadialPoint _)).norm.measurable.log
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  change (∫⁻ θ : Fin ν → AddCircle (1 : ℝ),
    ‖Real.log ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) F‖‖ₑ ∂polydiscTorusMeasure ν) < ⊤
  have hneg := lintegral_log_neg_mvPoly_torus_lt_top ν F hF
  have hpt : ∀ θ : Fin ν → AddCircle (1 : ℝ),
      ‖Real.log ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) F‖‖ₑ ≤
        ENNReal.ofReal (max (Real.log M_F) 0) +
          ENNReal.ofReal (max (-Real.log ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) F‖) 0) :=
    fun θ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_le]; constructor
      · linarith [le_max_left (-Real.log ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) F‖) 0,
          le_max_right (Real.log M_F) 0]
      · by_cases h0 : eval (polydiscRadialPoint (fun _ ↦ 1) θ) F = 0
        · simp [h0]
        · have hlog : Real.log ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) F‖ ≤ Real.log M_F :=
            Real.log_le_log (norm_pos_iff.mpr h0) (hM_F θ)
          linarith [le_max_left (Real.log M_F) 0,
            le_max_right (-Real.log ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) F‖) 0]
  calc ∫⁻ θ : Fin ν → AddCircle (1 : ℝ),
          ‖Real.log ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) F‖‖ₑ ∂polydiscTorusMeasure ν
      ≤ ∫⁻ θ : Fin ν → AddCircle (1 : ℝ),
          (ENNReal.ofReal (max (Real.log M_F) 0) +
            ENNReal.ofReal (max (-Real.log ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) F‖) 0))
          ∂polydiscTorusMeasure ν := lintegral_mono hpt
    _ = ENNReal.ofReal (max (Real.log M_F) 0) +
          ∫⁻ θ : Fin ν → AddCircle (1 : ℝ),
            ENNReal.ofReal (max (-Real.log ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) F‖) 0)
            ∂polydiscTorusMeasure ν := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hneg⟩

theorem integrable_log_inv_sliceBlaschkeZeroDist {m : ℕ} (k : Fin (m + 1))
    {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) :
    Integrable (fun θ' : Fin m → AddCircle (1 : ℝ) ↦
      Real.log (1 / sliceBlaschkeZeroDist k d p θ')) (polydiscTorusMeasure m) := by
  let R_res := Polynomial.resultant (mvPolySplit k p) (mvPolySplit k (mvPolyReflect d p))
  have hR_ne : R_res ≠ 0 := resultant_mvPolySplit_ne_zero k hrel
  obtain ⟨C, hC_pos, hC_bd⟩ := abs_eval_resultant_le_sliceBlaschkeZeroDist k hd hp_nz
  have hlog_R := integrable_log_norm_mvPoly_torus R_res hR_ne
  have hmeas : Measurable fun θ' : Fin m → AddCircle (1 : ℝ) ↦
      Real.log (1 / sliceBlaschkeZeroDist k d p θ') :=
    ((measurable_const.div (measurable_sliceBlaschkeZeroDist k hd hp_nz)).log)
  have hdom := (integrable_const (Real.log C)).sub hlog_R
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  have hae_R : ∀ᵐ θ' ∂polydiscTorusMeasure m,
      eval (polydiscRadialPoint (fun _ ↦ 1) θ') R_res ≠ 0 := by
    rw [ae_iff]; convert polydiscTorusMeasure_setOf_eval_eq_zero hR_ne using 2; ext θ'; simp
  filter_upwards [ae_mem_sliceGoodSet k hd hp_nz hrel, hae_R] with θ' hθ' hR0
  have hε_pos : 0 < sliceBlaschkeZeroDist k d p θ' :=
    sliceBlaschkeZeroDist_pos_of_mem k hd hp_nz hθ'
  have hε_le1 : sliceBlaschkeZeroDist k d p θ' ≤ 1 := sliceBlaschkeZeroDist_le_one k d p θ'
  have hnn : 0 ≤ Real.log (1 / sliceBlaschkeZeroDist k d p θ') :=
    Real.log_nonneg ((one_le_div hε_pos).mpr hε_le1)
  have hbd := hC_bd θ' hθ'
  have hlog : Real.log ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ') R_res‖ ≤
      Real.log (C * sliceBlaschkeZeroDist k d p θ') :=
    Real.log_le_log (norm_pos_iff.mpr hR0) hbd
  rw [Real.log_mul hC_pos.ne' hε_pos.ne'] at hlog
  rw [Real.norm_of_nonneg hnn, one_div, Real.log_inv]
  dsimp only [Pi.sub_apply]
  linarith

/-- For `p = 1`, the level-set integral `∫_{1}^∞ x^{-1} m_m(Ω_{k, x}(ϕ)) dx` is finite. -/
theorem integrableOn_inv_mul_measure_sliceSublevelSet {m : ℕ} (k : Fin (m + 1))
    {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) :
    IntegrableOn (fun x : ℝ ↦
      x ^ (-1 : ℝ) * (polydiscTorusMeasure m).real (sliceSublevelSet k d p x))
      (Set.Ioi (1 : ℝ)) volume := by
  let φ_meas : ℝ → ℝ := fun x ↦ (polydiscTorusMeasure m).real (sliceSublevelSet k d p x)
  let ψ : ℝ → ℝ := fun x ↦ if 0 < x then φ_meas x else 1
  have hanti : Antitone ψ := fun x y hxy ↦ by
    dsimp [ψ]
    split_ifs with hy hx hx
    · refine measureReal_mono ?_ (measure_ne_top _ _)
      intro θ' hθ'
      exact hθ'.trans_le (one_div_le_one_div_of_le hx hxy)
    · exact measureReal_le_one
    · exact absurd (hx.trans_le hxy) hy
    · exact le_rfl
  have hmeas_φ : AEMeasurable φ_meas (volume.restrict (Set.Ioi (1 : ℝ))) :=
    hanti.measurable.aemeasurable.congr <|
      ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
        dsimp [ψ]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (zero_lt_one.trans hx) h
  have hmeas_int : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (-1 : ℝ) * φ_meas x)
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (measurable_id.pow_const _).aemeasurable.aestronglyMeasurable.mul hmeas_φ.aestronglyMeasurable
  refine ⟨hmeas_int, ?_⟩
  change (∫⁻ x : ℝ in Set.Ioi (1 : ℝ), ‖x ^ (-1 : ℝ) * φ_meas x‖ₑ) < ⊤
  have hint_log := integrable_log_inv_sliceBlaschkeZeroDist k hd hp_nz hrel
  let S : Set (ℝ × (Fin m → AddCircle (1 : ℝ))) :=
    {pair | pair.2 ∈ sliceSublevelSet k d p pair.1}
  have hS_meas : MeasurableSet S := by
    have hm1 : Measurable fun pair : ℝ × (Fin m → AddCircle (1 : ℝ)) ↦
        sliceBlaschkeZeroDist k d p pair.2 :=
      (measurable_sliceBlaschkeZeroDist k hd hp_nz).comp measurable_snd
    have hm2 : Measurable fun pair : ℝ × (Fin m → AddCircle (1 : ℝ)) ↦ 1 / pair.1 :=
      measurable_const.div measurable_fst
    exact measurableSet_lt hm1 hm2
  have htonelli : (∫⁻ x in Set.Ioi (1 : ℝ),
      ENNReal.ofReal (x ^ (-1 : ℝ)) * polydiscTorusMeasure m (sliceSublevelSet k d p x)) =
      ∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
        (∫⁻ x in Set.Ioi (1 : ℝ), S.indicator (fun pair ↦ ENNReal.ofReal (pair.1 ^ (-1 : ℝ)))
          (x, θ')) ∂polydiscTorusMeasure m := by
    have hL : (∫⁻ x in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (x ^ (-1 : ℝ)) * polydiscTorusMeasure m (sliceSublevelSet k d p x)) =
        ∫⁻ x in Set.Ioi (1 : ℝ), ∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
          S.indicator (fun pair ↦ ENNReal.ofReal (pair.1 ^ (-1 : ℝ))) (x, θ')
          ∂polydiscTorusMeasure m := by
      refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ ?_)
      dsimp only
      have hsec : (fun θ' ↦ S.indicator (fun pair ↦ ENNReal.ofReal (pair.1 ^ (-1 : ℝ))) (x, θ')) =
          (sliceSublevelSet k d p x).indicator (fun _ ↦ ENNReal.ofReal (x ^ (-1 : ℝ))) := by
        ext θ'
        by_cases h : θ' ∈ sliceSublevelSet k d p x
        · have hS : (x, θ') ∈ S := h
          rw [Set.indicator_of_mem hS, Set.indicator_of_mem h]
        · have hS : (x, θ') ∉ S := h
          rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem h]
      rw [hsec, lintegral_indicator (measurableSet_sliceSublevelSet k hd hp_nz x),
        lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rw [hL]
    exact lintegral_lintegral_swap
      ((measurable_fst.pow_const _).ennreal_ofReal.indicator hS_meas).aemeasurable
  have hae_slice : ∀ᵐ θ' ∂polydiscTorusMeasure m,
      (∫⁻ x in Set.Ioi (1 : ℝ), S.indicator (fun pair ↦ ENNReal.ofReal (pair.1 ^ (-1 : ℝ)))
        (x, θ')) ≤ ENNReal.ofReal (Real.log (1 / sliceBlaschkeZeroDist k d p θ')) := by
    filter_upwards [ae_mem_sliceGoodSet k hd hp_nz hrel] with θ' hθ'
    let ε := sliceBlaschkeZeroDist k d p θ'
    have hε_pos : 0 < ε := sliceBlaschkeZeroDist_pos_of_mem k hd hp_nz hθ'
    have hε_le1 : ε ≤ 1 := sliceBlaschkeZeroDist_le_one k d p θ'
    have hl_le : (∫⁻ x in Set.Ioi (1 : ℝ),
        S.indicator (fun pair ↦ ENNReal.ofReal (pair.1 ^ (-1 : ℝ))) (x, θ')) ≤
        ∫⁻ x in Set.Ioc (1 : ℝ) (1 / ε), ENNReal.ofReal x⁻¹ := by
      have hpt : ∀ x ∈ Set.Ioi (1 : ℝ),
          S.indicator (fun pair ↦ ENNReal.ofReal (pair.1 ^ (-1 : ℝ))) (x, θ') ≤
            (Set.Ioc (1 : ℝ) (1 / ε)).indicator (fun y ↦ ENNReal.ofReal y⁻¹) x := fun x hx ↦ by
        by_cases h1 : (x, θ') ∈ S
        · have hx_pos : 0 < x := zero_lt_one.trans hx
          have hxlt : x < 1 / ε := by
            have : ε < 1 / x := h1
            rw [lt_div_iff₀ hx_pos, mul_comm, ← lt_div_iff₀ hε_pos] at this
            exact this
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hxlt.le⟩),
            Real.rpow_neg_one]
        · rw [Set.indicator_of_notMem h1]; exact bot_le
      calc ∫⁻ x in Set.Ioi (1 : ℝ),
              S.indicator (fun pair ↦ ENNReal.ofReal (pair.1 ^ (-1 : ℝ))) (x, θ')
          ≤ ∫⁻ x in Set.Ioi (1 : ℝ),
              (Set.Ioc (1 : ℝ) (1 / ε)).indicator (fun y ↦ ENNReal.ofReal y⁻¹) x :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
        _ = ∫⁻ x in Set.Ioi (1 : ℝ) ∩ Set.Ioc (1 : ℝ) (1 / ε), ENNReal.ofReal x⁻¹ := by
            rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
              Set.inter_comm]
        _ = ∫⁻ x in Set.Ioc (1 : ℝ) (1 / ε), ENNReal.ofReal x⁻¹ := by
            rw [Set.inter_eq_right.mpr fun x hx ↦ (Set.mem_Ioc.mp hx).1]
    refine hl_le.trans ?_
    have hint_inv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 1 (1 / ε) :=
      intervalIntegral.intervalIntegrable_inv (fun x hx ↦ by
        rw [uIcc_of_le ((one_le_div hε_pos).mpr hε_le1)] at hx
        exact (zero_lt_one.trans_le hx.1).ne') continuousOn_id
    have hIoc_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioc (1 : ℝ) (1 / ε)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le
        ((one_le_div hε_pos).mpr hε_le1)).mp hint_inv
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (1 : ℝ) (1 / ε))] fun x : ℝ ↦ x⁻¹ :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        inv_nonneg.mpr (zero_lt_one.trans hx.1).le
    rw [← ofReal_integral_eq_lintegral_ofReal hIoc_int hnn,
      ← intervalIntegral.integral_of_le ((one_le_div hε_pos).mpr hε_le1),
      integral_inv_of_pos zero_lt_one (one_div_pos.mpr hε_pos), div_one]
  have hfin_enorm : (∫⁻ x in Set.Ioi (1 : ℝ),
      ‖x ^ (-1 : ℝ) * φ_meas x‖ₑ) < ⊤ := by
    have heq_enorm : ∀ x ∈ Set.Ioi (1 : ℝ),
        ‖x ^ (-1 : ℝ) * φ_meas x‖ₑ =
          ENNReal.ofReal (x ^ (-1 : ℝ)) * polydiscTorusMeasure m (sliceSublevelSet k d p x) :=
      fun x hx ↦ by
      have hx_nn : 0 ≤ x ^ (-1 : ℝ) := Real.rpow_nonneg (zero_lt_one.trans hx).le _
      have hφ_nn : 0 ≤ φ_meas x := measureReal_nonneg
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hx_nn hφ_nn),
        ENNReal.ofReal_mul hx_nn]
      congr 1
      dsimp [φ_meas]
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    calc ∫⁻ x in Set.Ioi (1 : ℝ), ‖x ^ (-1 : ℝ) * φ_meas x‖ₑ
        = ∫⁻ x in Set.Ioi (1 : ℝ),
            ENNReal.ofReal (x ^ (-1 : ℝ)) * polydiscTorusMeasure m (sliceSublevelSet k d p x) :=
          lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi heq_enorm)
      _ = ∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
            (∫⁻ x in Set.Ioi (1 : ℝ),
              S.indicator (fun pair ↦ ENNReal.ofReal (pair.1 ^ (-1 : ℝ))) (x, θ'))
            ∂polydiscTorusMeasure m := htonelli
      _ ≤ ∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
            ENNReal.ofReal (Real.log (1 / sliceBlaschkeZeroDist k d p θ'))
            ∂polydiscTorusMeasure m := lintegral_mono_ae hae_slice
      _ < ⊤ := by
          have h1 := hint_log.hasFiniteIntegral
          refine lt_of_le_of_lt (lintegral_mono fun θ' ↦ ?_) h1
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact hfin_enorm

/-- Characterization for `p = 1`: for any rational inner function `ϕ = u * p̃ / p` on `𝔻^{m+1}`
with `IsRelPrime p (mvPolyReflect d p)`, `∂_{z_k} ϕ ∈ H^1(𝔻^{m+1})` and
`∫_1^∞ x^{-1} m_m(Ω_{k, x}(ϕ)) dx < ∞`. -/
theorem levelset_hardy_char_one {m : ℕ} (k : Fin (m + 1)) {d : Fin (m + 1) → ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (u : Circle) :
    SatisfiesPolydiscHardyBound 1 (m + 1)
        (TauCeti.partialDeriv k (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p)) ∧
      IntegrableOn (fun x : ℝ ↦
        x ^ (-1 : ℝ) * (polydiscTorusMeasure m).real (sliceSublevelSet k d p x))
        (Set.Ioi (1 : ℝ)) volume :=
  ⟨satisfiesPolydiscHardyBound_partialDeriv_rationalInner k hd hp_nz hrel u,
    integrableOn_inv_mul_measure_sliceSublevelSet k hd hp_nz hrel⟩

end LevelSetHardyOne

end Complex

