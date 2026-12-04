module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.CollarDecomposition
public import PaperLib.Geometry.Hyperbolic.WeilPetersson.FrickeContinuity
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import PaperLib.Geometry.Hyperbolic.WeilPetersson.SpectrumContinuity
import PaperLib.Geometry.Riemannian.OrientationCoverEigenbasis
import PaperLib.Geometry.Riemannian.SpectralPerturbation

/-! # Selberg Pre-Trace & Trace Formula and Laplace Spectrum on Moduli Space

Develops finite support, Fuchsian primitive-sum equivalence, sub-systole vanishing, and parity
sharpness for the Selberg geometric orbital sum, pre-trace base-case and odd-parity refutation
witnesses, and standard-Lean-axiom proofs of spectral gap positivity, eigenvalue divergence,
moduli-space continuity, and Borel measurability for the Laplace–Beltrami spectrum on closed
hyperbolic surfaces, together with the two atomic published Selberg trace-formula pillars.
Short-geodesic collar geometry, Schottky doubles, convex-core hulls, and pants-gluing deformations
live in `PaperLib.Geometry.Hyperbolic.WeilPetersson.CollarDecomposition`.

## Main definitions

* `PaperLib.WeilPetersson.selbergGeometricTerm`: geometric orbital term in the Selberg trace
  formula.

## Main results

* Standard-axiom Selberg orbital sum, parity, and pre-trace witnesses:
  `PaperLib.WeilPetersson.summable_selbergGeometricTerm_of_hasCompactSupport`,
  `PaperLib.WeilPetersson.tsum_selbergGeometricTerm_eq_zero_of_support_lt_systole`,
  `PaperLib.WeilPetersson.exists_odd_compactSupport_selberg_trace_counterexample`,
  `PaperLib.WeilPetersson.selbergGeometricSum_eq_fuchsianPrimitiveSum`,
  `PaperLib.WeilPetersson.exists_selberg_pretrace_kernel_zero`,
  `PaperLib.WeilPetersson.not_selberg_pretrace_kernel_groundState_of_odd`,
  `PaperLib.WeilPetersson.not_selberg_pretrace_kernel_of_odd_of_finite_small`,
  `PaperLib.WeilPetersson.not_selberg_pretrace_kernel_of_odd`.
* Standard-axiom Laplace–Beltrami spectral theory on `ModuliSpace g`:
  `PaperLib.WeilPetersson.buser_firstEigenvalue_pos`,
  `PaperLib.WeilPetersson.buser_tendsto_laplaceEigenvalue_atTop`,
  `PaperLib.WeilPetersson.buser_continuous_laplaceEigenvalue`,
  `PaperLib.WeilPetersson.firstEigenvalue_pos`,
  `PaperLib.WeilPetersson.tendsto_laplaceEigenvalue_atTop`,
  `PaperLib.WeilPetersson.continuous_laplaceEigenvalue`,
  `PaperLib.WeilPetersson.measurable_laplaceEigenvalue`,
  `PaperLib.WeilPetersson.add_one_le_smallEigenvalueCount_iff`,
  `PaperLib.WeilPetersson.one_le_smallEigenvalueCount_iff`,
  `PaperLib.WeilPetersson.measurable_smallEigenvalueCount`.
* Published Selberg trace-formula `megatheorem`s (`selberg_compact_trace_formula`,
  `selberg_pretrace_kernel_expansion` through `\label{thm:wp-selberg-pretrace-kernel}`) and their
  `@[megatheorem_corollary]` projections (`PaperLib.WeilPetersson.selberg_trace_eq`,
  `PaperLib.WeilPetersson.exists_selberg_pretrace_kernel`).

## References

* A. Selberg, *J. Indian Math. Soc. (N.S.)* **20** (1956), 47–87; H. Iwaniec, *Spectral Methods of
  Automorphic Forms*, 2nd ed., GSM **53**, AMS, 2002.
* P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progr. Math. **106**, Birkhäuser,
  1992.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology UpperHalfPlane WeilPetersson
open scoped ContDiff Manifold MatrixGroups

namespace PaperLib.WeilPetersson

/-! ### 1. Selberg Geometric Orbital Sum, Pre-Trace Witnesses, and Parity Sharpness -/

/-- Definitional unfolding of `WeilPetersson.firstEigenvalue`. -/
theorem firstEigenvalue_def {g : ℕ} (X : ModuliSpace g) :
    firstEigenvalue X = laplaceEigenvalue X 1 := rfl

/-- Definitional unfolding of `WeilPetersson.spectralParam`. -/
theorem spectralParam_def {g : ℕ} (X : ModuliSpace g) (k : ℕ) :
    spectralParam X k =
      if 1 / 4 < laplaceEigenvalue X k then ↑(Real.sqrt (laplaceEigenvalue X k - 1 / 4))
      else Complex.I * ↑(Real.sqrt (1 / 4 - laplaceEigenvalue X k)) := rfl

/-- Definitional unfolding of `WeilPetersson.selbergTransform`. -/
theorem selbergTransform_def (φ : ℝ → ℝ) (z : ℂ) :
    selbergTransform φ z = ∫ x : ℝ, ↑(φ x) * Complex.exp (-Complex.I * ↑x * z) := rfl

/-- Orientation reversal preserves non-simplicity of primitive closed geodesics. -/
@[simp] theorem isNonsimple_rev {g : ℕ} {X : ModuliSpace g} (γ : PrimitiveGeodesic X) :
    IsNonsimple γ.rev ↔ IsNonsimple γ := not_congr (isSimple_rev γ)

/-- Single geometric orbital term `(ℓ_X(γ) / (2 sinh(k ℓ_X(γ) / 2))) φ(k ℓ_X(γ))` for `k ≥ 1`
(and `0` for `k = 0`) in the Selberg trace formula on `X : ModuliSpace g`. -/
@[expose] def selbergGeometricTerm {g : ℕ} (X : ModuliSpace g) (φ : ℝ → ℝ)
    (p : PrimitiveGeodesic X × ℕ) : ℝ :=
  if 1 ≤ p.2 then
    (geodesicLength p.1 / (2 * Real.sinh ((p.2 : ℝ) * geodesicLength p.1 / 2))) *
      φ ((p.2 : ℝ) * geodesicLength p.1)
  else 0

/-- Definitional unfolding of `PaperLib.WeilPetersson.selbergGeometricTerm`. -/
theorem selbergGeometricTerm_def {g : ℕ} (X : ModuliSpace g) (φ : ℝ → ℝ)
    (p : PrimitiveGeodesic X × ℕ) :
    selbergGeometricTerm X φ p =
      if 1 ≤ p.2 then
        (geodesicLength p.1 / (2 * Real.sinh ((p.2 : ℝ) * geodesicLength p.1 / 2))) *
          φ ((p.2 : ℝ) * geodesicLength p.1)
      else 0 := rfl

/-- Vanishing of `selbergGeometricTerm` at iterate index `0`. -/
@[simp] theorem selbergGeometricTerm_zero_right {g : ℕ} (X : ModuliSpace g) (φ : ℝ → ℝ)
    (γ : PrimitiveGeodesic X) : selbergGeometricTerm X φ (γ, 0) = 0 := by
  simp [selbergGeometricTerm]

/-- Evaluation of `selbergGeometricTerm` at positive iterate `1 ≤ k`. -/
theorem selbergGeometricTerm_of_one_le {g : ℕ} (X : ModuliSpace g) (φ : ℝ → ℝ)
    (γ : PrimitiveGeodesic X) {k : ℕ} (hk : 1 ≤ k) :
    selbergGeometricTerm X φ (γ, k) =
      (geodesicLength γ / (2 * Real.sinh ((k : ℝ) * geodesicLength γ / 2))) *
        φ ((k : ℝ) * geodesicLength γ) := by
  simp [selbergGeometricTerm, hk]

/-- Orientation-reversal invariance of `selbergGeometricTerm` along `γ ↦ γ.rev`. -/
@[simp] theorem selbergGeometricTerm_rev {g : ℕ} (X : ModuliSpace g) (φ : ℝ → ℝ)
    (γ : PrimitiveGeodesic X) (k : ℕ) :
    selbergGeometricTerm X φ (γ.rev, k) = selbergGeometricTerm X φ (γ, k) := by
  simp [selbergGeometricTerm, geodesicLength_rev]

private lemma unorientedClosedGeodesic_mk_length {g : ℕ} {X : ModuliSpace g}
    (γ : PrimitiveGeodesic X) (k : ℕ) (hk : 1 ≤ k) :
    (UnorientedClosedGeodesic.mk (Quotient.mk (unorientedPrimitiveSetoid X) γ) k hk).length =
      (k : ℝ) * geodesicLength γ := rfl

/-- For any compactly supported `φ : ℝ → ℝ`, `selbergGeometricTerm X φ` has finite support and is
unconditionally summable on `PrimitiveGeodesic X × ℕ`. -/
theorem summable_selbergGeometricTerm_of_hasCompactSupport {g : ℕ} (X : ModuliSpace g)
    {φ : ℝ → ℝ} (hsupp : HasCompactSupport φ) :
    Summable (selbergGeometricTerm X φ) := by
  obtain ⟨L, hL⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  set S : Set (UnorientedClosedGeodesic X) := {c | c.length ≤ L}
  let expand : UnorientedClosedGeodesic X × Bool → PrimitiveGeodesic X × ℕ := fun ⟨c, b⟩ ↦
    (if b then Quotient.out c.primitive else (Quotient.out c.primitive).rev, c.multiplicity)
  have hfin : {p : PrimitiveGeodesic X × ℕ | selbergGeometricTerm X φ p ≠ 0}.Finite := by
    refine (((finite_unorientedClosedGeodesic_length_le X L).prod finite_univ).image
      expand).subset fun ⟨γ, k⟩ hne ↦ ?_
    have hk : 1 ≤ k := by by_contra hnk; exact hne (by simp [selbergGeometricTerm, hnk])
    have hφ_ne : φ ((k : ℝ) * geodesicLength γ) ≠ 0 := fun h0 ↦
      hne (by simp [selbergGeometricTerm, hk, h0])
    have hmem := hL (subset_tsupport φ (Function.mem_support.mpr hφ_ne))
    have hlen : (k : ℝ) * geodesicLength γ ≤ L := by
      rwa [mem_closedBall, Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (geodesicLength_pos γ).le)] at hmem
    let c : UnorientedClosedGeodesic X := ⟨Quotient.mk (unorientedPrimitiveSetoid X) γ, k, hk⟩
    have hcS : c ∈ S := by change c.length ≤ L; rwa [unorientedClosedGeodesic_mk_length γ k hk]
    rcases Quotient.exact (Quotient.out_eq c.primitive) with heq | hrev
    · exact ⟨(c, true), ⟨hcS, trivial⟩, by simp [expand, c, heq]⟩
    · exact ⟨(c, false), ⟨hcS, trivial⟩, by simp [expand, c, hrev]⟩
  exact summable_of_ne_finset_zero (s := hfin.toFinset) fun p hp ↦ by
    simpa [hfin.mem_toFinset] using hp

/-- Fubini Rearrangement of `selbergGeometricTerm` from `PrimitiveGeodesic X × ℕ` to iterated
sums for compactly supported `φ`. -/
theorem tsum_prod_selbergGeometricTerm {g : ℕ} (X : ModuliSpace g) {φ : ℝ → ℝ}
    (hsupp : HasCompactSupport φ) :
    (∑' p : PrimitiveGeodesic X × ℕ, selbergGeometricTerm X φ p) =
      ∑' γ : PrimitiveGeodesic X, ∑' k : ℕ, selbergGeometricTerm X φ (γ, k) :=
  (summable_selbergGeometricTerm_of_hasCompactSupport X hsupp).tsum_prod' fun γ ↦
    (summable_selbergGeometricTerm_of_hasCompactSupport X hsupp).prod_factor γ

private lemma selbergGeometricTerm_eq_zero_of_support_lt_systole {g : ℕ} (X : ModuliSpace g)
    {φ : ℝ → ℝ} (hφ : ∀ x, systole X ≤ |x| → φ x = 0) (γ : PrimitiveGeodesic X) (k : ℕ) :
    selbergGeometricTerm X φ (γ, k) = 0 := by
  by_cases hk : 1 ≤ k
  · have habs : systole X ≤ |(k : ℝ) * geodesicLength γ| :=
      ((systole_le_geodesicLength γ).trans
        (le_mul_of_one_le_left (geodesicLength_pos γ).le (Nat.one_le_cast.mpr hk))).trans
        (le_abs_self _)
    simp [selbergGeometricTerm, hk, hφ _ habs]
  · simp [selbergGeometricTerm, hk]

/-- Special-case vanishing under standard Lean axioms: whenever `φ` vanishes on
`{|x| ≥ systole X}`, the Selberg geometric orbital sum over `PrimitiveGeodesic X × ℕ` is `0`. -/
theorem tsum_selbergGeometricTerm_eq_zero_of_support_lt_systole {g : ℕ} (X : ModuliSpace g)
    {φ : ℝ → ℝ} (hφ : ∀ x, systole X ≤ |x| → φ x = 0) :
    (∑' p : PrimitiveGeodesic X × ℕ, selbergGeometricTerm X φ p) = 0 := by
  simp [selbergGeometricTerm_eq_zero_of_support_lt_systole X hφ]

/-- Iterated form of `tsum_selbergGeometricTerm_eq_zero_of_support_lt_systole`. -/
theorem tsum_iterated_selbergGeometricTerm_eq_zero_of_support_lt_systole {g : ℕ}
    (X : ModuliSpace g) {φ : ℝ → ℝ} (hφ : ∀ x, systole X ≤ |x| → φ x = 0) :
    (∑' γ : PrimitiveGeodesic X, ∑' k : ℕ, selbergGeometricTerm X φ (γ, k)) = 0 := by
  simp [selbergGeometricTerm_eq_zero_of_support_lt_systole X hφ]

private lemma integral_eq_zero_of_odd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ x, f (-x) = -f x) : ∫ x : ℝ, f x = 0 := by
  have h1 : ∫ x : ℝ, f (-x) = ∫ x : ℝ, f x := MeasureTheory.integral_neg_eq_self f volume
  simp_rw [hf, MeasureTheory.integral_neg] at h1
  exact smul_right_injective E (two_ne_zero' ℝ)
    (by dsimp only; rw [smul_zero, two_smul ℝ]; exact add_eq_zero_iff_eq_neg.mpr h1.symm)

/-- For any odd function `φ : ℝ → ℝ`, `selbergTransform φ 0 = 0`. -/
theorem selbergTransform_zero_of_odd {φ : ℝ → ℝ} (hodd : Function.Odd φ) :
    selbergTransform φ 0 = 0 := by
  rw [selbergTransform_def]; simp only [mul_zero, Complex.exp_zero, mul_one]
  exact integral_eq_zero_of_odd fun x ↦ by simp [hodd x]

/-- For any odd function `φ : ℝ → ℝ` and real spectral parameter `r : ℝ`, `selbergTransform φ r`
has vanishing real part. -/
theorem selbergTransform_ofReal_re_of_odd {φ : ℝ → ℝ} (hodd : Function.Odd φ) (r : ℝ) :
    (selbergTransform φ r).re = 0 := by
  rw [selbergTransform_def]
  by_cases hint : Integrable (fun x : ℝ ↦ (φ x : ℂ) * Complex.exp (-Complex.I * ↑x * ↑r))
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    refine integral_eq_zero_of_odd fun x ↦ ?_
    change ((φ (-x) : ℂ) * Complex.exp (-Complex.I * ↑(-x) * ↑r)).re =
      -((φ x : ℂ) * Complex.exp (-Complex.I * ↑x * ↑r)).re
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, hodd x,
      show -Complex.I * ((-x : ℝ) : ℂ) * (r : ℂ) = ((x * r : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show -Complex.I * (x : ℂ) * (r : ℂ) = ((-(x * r) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring
  · rw [MeasureTheory.integral_undef hint, Complex.zero_re]

private lemma selbergTransform_mul_I_eq_of_odd {φ : ℝ → ℝ} (hodd : Function.Odd φ) (s : ℝ)
    (hint : Integrable (fun x : ℝ ↦ φ x * Real.exp (x * s))) :
    selbergTransform φ (Complex.I * ↑s) = ↑(∫ x : ℝ, φ x * Real.sinh (x * s)) := by
  rw [selbergTransform_def]
  have hexp : (fun x : ℝ ↦ (φ x : ℂ) * Complex.exp (-Complex.I * ↑x * (Complex.I * ↑s))) =
      fun x : ℝ ↦ Complex.ofRealCLM (φ x * Real.exp (x * s)) := by
    ext x
    have hi : -Complex.I * (x : ℂ) * (Complex.I * (s : ℂ)) = ((x * s : ℝ) : ℂ) := by
      push_cast; linear_combination -(x * s : ℂ) * Complex.I_sq
    rw [hi, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofRealCLM_apply]
  rw [hexp, Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply]; congr 1
  have hneg : ∫ x : ℝ, φ (-x) * Real.exp (-x * s) = ∫ x : ℝ, φ x * Real.exp (x * s) := by
    simpa only [neg_mul] using
      MeasureTheory.integral_neg_eq_self (fun x : ℝ ↦ φ x * Real.exp (x * s)) volume
  have hsum : (∫ x : ℝ, φ x * Real.exp (x * s)) + ∫ x : ℝ, φ (-x) * Real.exp (-x * s) =
      2 * ∫ x : ℝ, φ x * Real.sinh (x * s) := by
    rw [← MeasureTheory.integral_add hint (by simpa only [neg_mul] using hint.comp_neg),
      ← MeasureTheory.integral_const_mul]
    congr 1; ext x; rw [show -x * s = -(x * s) by ring, hodd x, Real.sinh_eq]; ring
  linarith

/-- For an odd function `φ : ℝ → ℝ` with `x ↦ φ x * exp (x / 2)` integrable,
`selbergTransform φ (I / 2)` equals the real integral `∫ x, φ x * sinh (x / 2)`. -/
theorem selbergTransform_I_div_two_eq_of_odd {φ : ℝ → ℝ} (hodd : Function.Odd φ)
    (hint : Integrable (fun x : ℝ ↦ φ x * Real.exp (x / 2))) :
    selbergTransform φ (Complex.I / 2) = ↑(∫ x : ℝ, φ x * Real.sinh (x / 2)) := by
  have hI : Complex.I / 2 = Complex.I * ((2⁻¹ : ℝ) : ℂ) := by
    push_cast; norm_num [div_eq_mul_inv]
  rw [hI, selbergTransform_mul_I_eq_of_odd hodd 2⁻¹ (by simpa only [div_eq_mul_inv] using hint)]
  simp only [div_eq_mul_inv]

private lemma exists_odd_smooth_support_Ioo {R : ℝ} (hR : 0 < R) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ Function.Odd φ ∧
      Function.support φ ⊆ Set.Ioo (-R) R ∧
      (∀ {s : ℝ}, 0 ≤ s → 0 ≤ (selbergTransform φ (Complex.I * ↑s)).re) ∧
      0 < (selbergTransform φ (Complex.I / 2)).re := by
  let B : ContDiffBump (0 : ℝ) := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let φ : ℝ → ℝ := fun x ↦ x * (B x + B (-x))
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
    contDiff_id.mul (B.contDiff.add (B.contDiff.comp contDiff_neg))
  have hφ_supp : HasCompactSupport φ :=
    (B.hasCompactSupport.add (B.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ))).mul_left
  have hφ_odd : Function.Odd φ := fun x ↦ by simp only [φ, neg_neg]; ring
  have hφ_Ioo : Function.support φ ⊆ Set.Ioo (-R) R := fun x hx ↦ by
    have hne : B x ≠ 0 ∨ B (-x) ≠ 0 := by
      by_contra h
      push Not at h
      exact Function.mem_support.mp hx (by simp [φ, h.1, h.2])
    have habs : |x| < R / 2 := by
      rcases hne with hbx | hbnx
      · simpa [B.support_eq, mem_ball, Real.dist_eq, sub_zero] using Function.mem_support.mpr hbx
      · simpa [B.support_eq, mem_ball, Real.dist_eq, sub_zero, abs_neg] using
          Function.mem_support.mpr hbnx
    exact abs_lt.mp (habs.trans (by linarith))
  have hφ_sinh_nn : ∀ {s : ℝ}, 0 ≤ s → ∀ x : ℝ, 0 ≤ φ x * Real.sinh (x * s) := fun {s} hs x ↦ by
    have hnn : ∀ y, 0 ≤ y → 0 ≤ φ y * Real.sinh (y * s) := fun y hy ↦ mul_nonneg
      (mul_nonneg hy (add_nonneg B.nonneg B.nonneg)) (Real.sinh_nonneg_iff.mpr (mul_nonneg hy hs))
    rcases le_or_gt 0 x with hx | hx
    · exact hnn x hx
    · rw [show φ x * Real.sinh (x * s) = φ (-x) * Real.sinh ((-x) * s) by
        rw [hφ_odd x, show (-x) * s = -(x * s) by ring, Real.sinh_neg]; ring]
      exact hnn (-x) (by linarith)
  have hint_exp : ∀ s : ℝ, Integrable (fun x : ℝ ↦ φ x * Real.exp (x * s)) := fun s ↦
    (hφ_smooth.continuous.mul (Real.continuous_exp.comp
      (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport hφ_supp.mul_right
  have hI_pos : 0 < (selbergTransform φ (Complex.I / 2)).re := by
    rw [selbergTransform_I_div_two_eq_of_odd hφ_odd
      (by simpa only [div_eq_mul_inv] using hint_exp 2⁻¹), Complex.ofReal_re]
    set F : ℝ → ℝ := fun x ↦ φ x * Real.sinh (x / 2)
    have hF_cont : Continuous F :=
      hφ_smooth.continuous.mul (Real.continuous_sinh.comp (continuous_id.div_const 2))
    have hF_nn : 0 ≤ᶠ[ae volume] F := Eventually.of_forall fun x ↦ by
      simpa only [F, div_eq_mul_inv, Pi.zero_apply] using hφ_sinh_nn (by norm_num) x
    set a₁ : ℝ := R / 8; set a₂ : ℝ := R / 4
    have ha₁ : 0 < a₁ := by positivity
    have ha₁₂ : a₁ ≤ a₂ := by dsimp [a₁, a₂]; linarith
    have hlow : ∀ x ∈ Icc a₁ a₂, a₁ * Real.sinh (a₁ / 2) ≤ F x := fun x hx ↦ by
      have hBx : B x = 1 := B.one_of_mem_closedBall (by
        rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (ha₁.le.trans hx.1)]; exact hx.2)
      have hφx : a₁ ≤ φ x := by dsimp only [φ]; rw [hBx]; nlinarith [hx.1, B.nonneg' (-x)]
      exact mul_le_mul hφx (Real.sinh_le_sinh.mpr (by linarith [hx.1]))
        (Real.sinh_pos_iff.mpr (half_pos ha₁)).le (ha₁.le.trans hφx)
    have hmono := intervalIntegral.integral_mono_on ha₁₂ (intervalIntegrable_const (μ := volume))
      (hF_cont.intervalIntegrable a₁ a₂) hlow
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_of_le ha₁₂] at hmono
    have hpos : 0 < (a₂ - a₁) * (a₁ * Real.sinh (a₁ / 2)) :=
      mul_pos (by dsimp [a₁, a₂]; linarith) (mul_pos ha₁ (Real.sinh_pos_iff.mpr (half_pos ha₁)))
    linarith [MeasureTheory.setIntegral_le_integral (s := Ioc a₁ a₂)
      (hF_cont.integrable_of_hasCompactSupport hφ_supp.mul_right) hF_nn]
  refine ⟨φ, hφ_smooth, hφ_supp, hφ_odd, hφ_Ioo, fun {s} hs ↦ ?_, hI_pos⟩
  rw [selbergTransform_mul_I_eq_of_odd hφ_odd s (hint_exp s), Complex.ofReal_re]
  exact MeasureTheory.integral_nonneg (hφ_sinh_nn hs)

/-- Hypothesis-sharpness counterexample under standard Lean axioms: on every closed hyperbolic
surface `X : ModuliSpace g`, there exists a smooth compactly supported odd test function `φ` for
which the Selberg trace identity fails, showing `Function.Even φ` cannot be omitted. -/
theorem exists_odd_compactSupport_selberg_trace_counterexample {g : ℕ} (X : ModuliSpace g) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ Function.Odd φ ∧
      0 < (selbergTransform φ (Complex.I / 2)).re ∧
      ¬ (Summable (fun k : ℕ ↦ ‖selbergTransform φ (spectralParam X k)‖) ∧
        ∑' k : ℕ, selbergTransform φ (spectralParam X k) =
          ↑(((g : ℝ) - 1) *
            ∫ r : ℝ, r * (selbergTransform φ r).re * Real.tanh (Real.pi * r)) +
          ↑(∑' γ : PrimitiveGeodesic X, ∑' k : ℕ, selbergGeometricTerm X φ (γ, k))) := by
  obtain ⟨φ, hφ_smooth, hφ_supp, hφ_odd, hφ_Ioo, hφ_Inn, hI_pos⟩ :=
    exists_odd_smooth_support_Ioo (systole_pos X)
  have hφ_lt_sys : ∀ x : ℝ, systole X ≤ |x| → φ x = 0 := fun x hx ↦
    Function.notMem_support.mp fun hs ↦ hx.not_gt (abs_lt.mpr (hφ_Ioo hs))
  refine ⟨φ, hφ_smooth, hφ_supp, hφ_odd, hI_pos, fun ⟨hsum_norm, htrace⟩ ↦ ?_⟩
  have hsum := hsum_norm.of_norm
  have hre_nonneg : ∀ k : ℕ, 0 ≤ (selbergTransform φ (spectralParam X k)).re := fun k ↦ by
    rw [spectralParam_def]; split_ifs
    · exact (selbergTransform_ofReal_re_of_odd hφ_odd _).symm.le
    · exact hφ_Inn (Real.sqrt_nonneg _)
  have hlhs_pos : 0 < (∑' k : ℕ, selbergTransform φ (spectralParam X k)).re := by
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum]
    have h0 := (Complex.reCLM.summable hsum).le_tsum 0 fun k _ ↦ hre_nonneg k
    rw [spectralParam_zero] at h0; exact hI_pos.trans_le h0
  have hrhs_re : (↑(((g : ℝ) - 1) *
        ∫ r : ℝ, r * (selbergTransform φ r).re * Real.tanh (Real.pi * r)) +
      ↑(∑' γ : PrimitiveGeodesic X, ∑' k : ℕ, selbergGeometricTerm X φ (γ, k)) : ℂ).re = 0 := by
    simp [selbergTransform_ofReal_re_of_odd hφ_odd,
      tsum_iterated_selbergGeometricTerm_eq_zero_of_support_lt_systole X hφ_lt_sys]
  linarith [congrArg Complex.re htrace]

example : let X := standardModuliPoint (g := 2) (by decide)
    ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ Function.Odd φ ∧
      0 < (selbergTransform φ (Complex.I / 2)).re ∧
      ¬ (Summable (fun k : ℕ ↦ ‖selbergTransform φ (spectralParam X k)‖) ∧
        ∑' k : ℕ, selbergTransform φ (spectralParam X k) =
          ↑(((2 : ℝ) - 1) *
            ∫ r : ℝ, r * (selbergTransform φ r).re * Real.tanh (Real.pi * r)) +
          ↑(∑' γ : PrimitiveGeodesic X, ∑' k : ℕ, selbergGeometricTerm X φ (γ, k))) := by
  simpa using exists_odd_compactSupport_selberg_trace_counterexample
    (standardModuliPoint (g := 2) (by decide))

/-- Carrier bridge under standard Lean axioms identifying the Selberg geometric orbital sum on
`X : ModuliSpace g` with the orbital sum over `TauCeti.Fuchsian.PrimitiveGeodesic (moduliGroup X)`
(equipped with `(moduliIsClosed X).toIsCocompactTorsionFree`). -/
theorem selbergGeometricSum_eq_fuchsianPrimitiveSum {g : ℕ} (X : ModuliSpace g) (φ : ℝ → ℝ) :
    TauCeti.Fuchsian.IsCocompactTorsionFree (moduliGroup X) ∧
    (∑' γ : PrimitiveGeodesic X, ∑' k : ℕ, selbergGeometricTerm X φ (γ, k)) =
      ∑' P : TauCeti.Fuchsian.PrimitiveGeodesic (moduliGroup X), ∑' k : ℕ,
        if 1 ≤ k then
          (P.length / (2 * Real.sinh ((k : ℝ) * P.length / 2))) * φ ((k : ℝ) * P.length)
        else 0 := by
  refine ⟨(moduliIsClosed X).toIsCocompactTorsionFree, ?_⟩
  rw [← (primitiveGeodesicEquivFuchsian X).tsum_eq]
  refine tsum_congr fun γ ↦ tsum_congr fun k ↦ ?_
  simp [selbergGeometricTerm_def, length_primitiveGeodesicEquivFuchsian]

private lemma moduliSurfaceArea_pos {g : ℕ} (X : ModuliSpace g) :
    0 < 4 * Real.pi * ((g : ℝ) - 1) := by
  have hg : (2 : ℝ) ≤ g := by exact_mod_cast nonempty_moduliSpace_iff.mp ⟨X⟩
  nlinarith [Real.pi_pos]

private lemma bessel_groundState {g : ℕ} (X : ModuliSpace g)
    {e : ℕ → QuotientSurface (moduliGroup X) → ℝ}
    (he0 : ∀ x, e 0 x = 1 / Real.sqrt (4 * Real.pi * ((g : ℝ) - 1)))
    (heS : ∀ k x, e (k + 1) x = 0)
    (f : QuotientSurface (moduliGroup X) → ℝ) (hf : Measurable f)
    (hB : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Summable (fun k : ℕ ↦ (∫ x, f x * e k x ∂quotientSurfaceMeasure X) ^ 2) ∧
      (∑' k : ℕ, (∫ x, f x * e k x ∂quotientSurfaceMeasure X) ^ 2) ≤
        ∫ x, (f x) ^ 2 ∂quotientSurfaceMeasure X := by
  let μ := quotientSurfaceMeasure X
  let A : ℝ := 4 * Real.pi * ((g : ℝ) - 1)
  have hA : 0 < A := moduliSurfaceArea_pos X
  have hμ_univ : μ.real Set.univ = A := by
    change (μ Set.univ).toReal = A
    rw [quotientSurfaceMeasure_univ_eq X, ENNReal.toReal_ofReal hA.le]
  have hzero : ∀ k : ℕ, k ≠ 0 → (∫ x, f x * e k x ∂μ) ^ 2 = 0 := fun k hk ↦ by
    rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨j, rfl⟩
    simp [heS j]
  have hsum : Summable (fun k : ℕ ↦ (∫ x, f x * e k x ∂μ) ^ 2) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ hzero k (Finset.notMem_singleton.mp hk)
  have htsum : (∑' k : ℕ, (∫ x, f x * e k x ∂μ) ^ 2) = (∫ x, f x * e 0 x ∂μ) ^ 2 :=
    tsum_eq_single 0 fun k hk ↦ hzero k hk
  refine ⟨hsum, ?_⟩
  rw [htsum]
  obtain ⟨B, hB⟩ := hB
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using hB x)
  have hf2_int : Integrable (fun x ↦ f x ^ 2) μ :=
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2)
  have he0_eq : (∫ x, f x * e 0 x ∂μ) = (∫ x, f x ∂μ) / Real.sqrt A := by
    have hfun : (fun x ↦ f x * e 0 x) = fun x ↦ f x * (1 / Real.sqrt A) :=
      funext fun x ↦ by rw [he0 x]
    rw [hfun, MeasureTheory.integral_mul_const, mul_one_div]
  rw [he0_eq, div_pow, Real.sq_sqrt hA.le]
  let m : ℝ := (∫ x, f x ∂μ) / A
  have hnn : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := MeasureTheory.integral_nonneg fun x ↦ sq_nonneg _
  have hexp : (fun x ↦ (f x - m) ^ 2) = fun x ↦ (f x ^ 2 - (2 * m) * f x) + m ^ 2 :=
    funext fun x ↦ by ring
  have hint_lin : Integrable (fun x ↦ f x ^ 2 - (2 * m) * f x) μ :=
    hf2_int.sub (hf_int.const_mul (2 * m))
  rw [hexp, MeasureTheory.integral_add hint_lin (integrable_const _),
    MeasureTheory.integral_sub hf2_int (hf_int.const_mul (2 * m)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const, smul_eq_mul, hμ_univ] at hnn
  have hbal : -(2 * m * ∫ x, f x ∂μ) + m ^ 2 * A = -((∫ x, f x ∂μ) ^ 2 / A) := by
    dsimp only [m]; field_simp [hA.ne']; ring
  linarith

/-- Base case under standard Lean axioms: the ground-state truncation `e 0 = (4π(g - 1))^{-1/2}`,
`e (k + 1) = 0` satisfies Bessel's inequality for every bounded measurable `f`, and for every
`R > 0`, `φ = 0` is smooth, even, and supported in `(-R, R)` with `K = 0` continuous, vanishing
for `R ≤ dist x y`, and satisfying absolute summability and the pre-trace bilinear expansion. -/
theorem exists_selberg_pretrace_kernel_zero (g : ℕ) (X : ModuliSpace g) :
    ∃ e : ℕ → QuotientSurface (moduliGroup X) → ℝ,
      (∀ x, e 0 x = 1 / Real.sqrt (4 * Real.pi * ((g : ℝ) - 1))) ∧
      (∀ k x, e (k + 1) x = 0) ∧
      (∀ f : QuotientSurface (moduliGroup X) → ℝ, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
        Summable (fun k : ℕ ↦ (∫ x, f x * e k x ∂quotientSurfaceMeasure X) ^ 2) ∧
        (∑' k : ℕ, (∫ x, f x * e k x ∂quotientSurfaceMeasure X) ^ 2) ≤
          ∫ x, (f x) ^ 2 ∂quotientSurfaceMeasure X) ∧
      ∀ (R : ℝ), 0 < R →
        ContDiff ℝ (⊤ : ℕ∞) (0 : ℝ → ℝ) ∧ Function.Even (0 : ℝ → ℝ) ∧
        Function.support (0 : ℝ → ℝ) ⊆ Set.Ioo (-R) R ∧
        ∃ K : QuotientSurface (moduliGroup X) → QuotientSurface (moduliGroup X) → ℂ,
          (∀ x y, K x y = 0) ∧
          Continuous (Function.uncurry K) ∧
          (∀ x y, R ≤ dist x y → K x y = 0) ∧
          ∀ f₁ f₂ : QuotientSurface (moduliGroup X) → ℝ,
            Measurable f₁ → (∃ B₁ : ℝ, ∀ x, |f₁ x| ≤ B₁) →
            Measurable f₂ → (∃ B₂ : ℝ, ∀ x, |f₂ x| ≤ B₂) →
            Summable (fun k : ℕ ↦ ‖selbergTransform (0 : ℝ → ℝ) (spectralParam X k) *
              ↑((∫ x, f₁ x * e k x ∂quotientSurfaceMeasure X) *
                (∫ y, f₂ y * e k y ∂quotientSurfaceMeasure X))‖) ∧
            ∫ x, (∫ y, K x y * ↑(f₁ x * f₂ y) ∂quotientSurfaceMeasure X)
                ∂quotientSurfaceMeasure X =
              ∑' k : ℕ, selbergTransform (0 : ℝ → ℝ) (spectralParam X k) *
                ↑((∫ x, f₁ x * e k x ∂quotientSurfaceMeasure X) *
                  (∫ y, f₂ y * e k y ∂quotientSurfaceMeasure X)) := by
  let e : ℕ → QuotientSurface (moduliGroup X) → ℝ := fun k _ ↦
    if k = 0 then 1 / Real.sqrt (4 * Real.pi * ((g : ℝ) - 1)) else 0
  have he0 : ∀ x, e 0 x = 1 / Real.sqrt (4 * Real.pi * ((g : ℝ) - 1)) := fun _ ↦ by simp [e]
  have heS : ∀ k x, e (k + 1) x = 0 := fun _ _ ↦ by simp [e]
  refine ⟨e, he0, heS, fun f hf hB ↦ bessel_groundState X he0 heS f hf hB, fun R _ ↦ ?_⟩
  refine ⟨contDiff_const, fun _ ↦ by simp, by simp, 0, fun _ _ ↦ rfl, continuous_zero,
    fun _ _ _ ↦ rfl, fun f₁ f₂ _ _ _ _ ↦ ?_⟩
  have htr0 : ∀ k, selbergTransform (0 : ℝ → ℝ) (spectralParam X k) = 0 := fun k ↦ by
    simp [selbergTransform_def]
  simp [htr0]

private lemma measurableSet_ball_quotient {g : ℕ} (X : ModuliSpace g)
    (q : QuotientSurface (moduliGroup X)) (r : ℝ) : MeasurableSet (Metric.ball q r) :=
  (isOpen_lt (continuous_id.dist continuous_const) continuous_const :
    IsOpen (Metric.ball q r)).measurableSet

private lemma integral_ball_mul_groundState_pos {g : ℕ} (X : ModuliSpace g)
    {e0 : QuotientSurface (moduliGroup X) → ℝ}
    (he0 : ∀ x, e0 x = 1 / Real.sqrt (4 * Real.pi * ((g : ℝ) - 1)))
    (q : QuotientSurface (moduliGroup X)) {r : ℝ} (hr_pos : 0 < r) (hr_inj : r ≤ injRad X) :
    0 < ∫ x, (Metric.ball q r).indicator (1 : QuotientSurface (moduliGroup X) → ℝ) x *
      e0 x ∂quotientSurfaceMeasure X := by
  let μ := quotientSurfaceMeasure X
  have hA : 0 < 4 * Real.pi * ((g : ℝ) - 1) := moduliSurfaceArea_pos X
  have hfun : (fun x ↦ (Metric.ball q r).indicator 1 x * e0 x) =
      fun x ↦ (Metric.ball q r).indicator 1 x *
        (1 / Real.sqrt (4 * Real.pi * ((g : ℝ) - 1))) := funext fun x ↦ by rw [he0 x]
  rw [hfun, MeasureTheory.integral_mul_const,
    MeasureTheory.integral_indicator_one (measurableSet_ball_quotient X q r)]
  have hball_eq : μ (Metric.ball q r) = ENNReal.ofReal (4 * Real.pi * Real.sinh (r / 2) ^ 2) :=
    quotientSurfaceMeasure_ball_eq X q hr_pos.le hr_inj
  have hs_pos : 0 < 4 * Real.pi * Real.sinh (r / 2) ^ 2 := by
    have : 0 < Real.sinh (r / 2) := Real.sinh_pos_iff.mpr (half_pos hr_pos)
    positivity
  have hreal_pos : 0 < μ.real (Metric.ball q r) := by
    change 0 < (μ (Metric.ball q r)).toReal
    rw [hball_eq, ENNReal.toReal_ofReal hs_pos.le]
    exact hs_pos
  exact mul_pos hreal_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hA))

private lemma dist_ge_of_three_mul_le_dist {α : Type*} [PseudoMetricSpace α]
    {R : ℝ} (hR : 0 < R) {p₁ p₂ x y : α} (hp : 3 * R ≤ dist p₁ p₂)
    (hx : x ∈ Metric.ball p₁ (R / 2)) (hy : y ∈ Metric.ball p₂ (R / 2)) : R ≤ dist x y := by
  have hx' : dist p₁ x < R / 2 := by rw [dist_comm]; exact mem_ball.mp hx
  have hy' : dist y p₂ < R / 2 := mem_ball.mp hy
  linarith [dist_triangle p₁ x p₂, dist_triangle x y p₂]

private lemma surfaceDiam_pos {g : ℕ} (X : ModuliSpace g) : 0 < surfaceDiam X := by
  have hg : (2 : ℝ) ≤ g := by exact_mod_cast nonempty_moduliSpace_iff.mp ⟨X⟩
  exact (Real.log_pos (by linarith)).trans_le (log_two_mul_sub_one_le_surfaceDiam X)

/-- Hypothesis-sharpness under standard Lean axioms on the ground-state truncation: for every
`e : ℕ → QuotientSurface (moduliGroup X) → ℝ` with `e 0 = (4π(g - 1))^{-1/2}` and `e (k + 1) = 0`,
`e` satisfies Bessel's inequality, yet there exist `R > 0` and a smooth odd `φ` supported in
`(-R, R)` with `0 < (selbergTransform φ (Complex.I / 2)).re` for which no continuous kernel `K`
vanishing on `R ≤ dist x y` satisfies the pre-trace bilinear expansion. -/
theorem not_selberg_pretrace_kernel_groundState_of_odd {g : ℕ} (X : ModuliSpace g) :
    ∀ e : ℕ → QuotientSurface (moduliGroup X) → ℝ,
      (∀ x, e 0 x = 1 / Real.sqrt (4 * Real.pi * ((g : ℝ) - 1))) →
      (∀ k x, e (k + 1) x = 0) →
      (∀ f : QuotientSurface (moduliGroup X) → ℝ, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
        Summable (fun k : ℕ ↦ (∫ x, f x * e k x ∂quotientSurfaceMeasure X) ^ 2) ∧
        (∑' k : ℕ, (∫ x, f x * e k x ∂quotientSurfaceMeasure X) ^ 2) ≤
          ∫ x, (f x) ^ 2 ∂quotientSurfaceMeasure X) ∧
      ∃ (R : ℝ) (φ : ℝ → ℝ),
        0 < R ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ Function.Odd φ ∧
        Function.support φ ⊆ Set.Ioo (-R) R ∧
        0 < (selbergTransform φ (Complex.I / 2)).re ∧
        ¬ ∃ K : QuotientSurface (moduliGroup X) → QuotientSurface (moduliGroup X) → ℂ,
          Continuous (Function.uncurry K) ∧
          (∀ x y, R ≤ dist x y → K x y = 0) ∧
          ∀ f₁ f₂ : QuotientSurface (moduliGroup X) → ℝ,
            Measurable f₁ → (∃ B₁ : ℝ, ∀ x, |f₁ x| ≤ B₁) →
            Measurable f₂ → (∃ B₂ : ℝ, ∀ x, |f₂ x| ≤ B₂) →
            Summable (fun k : ℕ ↦ ‖selbergTransform φ (spectralParam X k) *
              ↑((∫ x, f₁ x * e k x ∂quotientSurfaceMeasure X) *
                (∫ y, f₂ y * e k y ∂quotientSurfaceMeasure X))‖) ∧
            ∫ x, (∫ y, K x y * ↑(f₁ x * f₂ y) ∂quotientSurfaceMeasure X)
                ∂quotientSurfaceMeasure X =
              ∑' k : ℕ, selbergTransform φ (spectralParam X k) *
                ↑((∫ x, f₁ x * e k x ∂quotientSurfaceMeasure X) *
                  (∫ y, f₂ y * e k y ∂quotientSurfaceMeasure X)) := by
  intro e he0 heS
  refine ⟨fun f hf hB ↦ bessel_groundState X he0 heS f hf hB, ?_⟩
  let R : ℝ := min (injRad X) (surfaceDiam X / 3)
  have hdiam_pos : 0 < surfaceDiam X := surfaceDiam_pos X
  have hR_pos : 0 < R := lt_min (injRad_pos X) (by positivity)
  have hR_half_inj : R / 2 ≤ injRad X := by linarith [min_le_left (injRad X) (surfaceDiam X / 3)]
  have h3R : 3 * R ≤ surfaceDiam X := by linarith [min_le_right (injRad X) (surfaceDiam X / 3)]
  obtain ⟨φ, hφ_smooth, -, hφ_odd, hφ_Ioo, -, hI_pos⟩ := exists_odd_smooth_support_Ioo hR_pos
  refine ⟨R, φ, hR_pos, hφ_smooth, hφ_odd, hφ_Ioo, hI_pos, ?_⟩
  rintro ⟨K, -, hK_vanish, hK_bilin⟩
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_dist_eq_surfaceDiam X
  have h3R_dist : 3 * R ≤ dist x₀ y₀ := hxy₀ ▸ h3R
  let μ := quotientSurfaceMeasure X
  let f₁ : QuotientSurface (moduliGroup X) → ℝ := (Metric.ball x₀ (R / 2)).indicator 1
  let f₂ : QuotientSurface (moduliGroup X) → ℝ := (Metric.ball y₀ (R / 2)).indicator 1
  have hf₁_meas : Measurable f₁ :=
    measurable_const.indicator (measurableSet_ball_quotient X x₀ (R / 2))
  have hf₂_meas : Measurable f₂ :=
    measurable_const.indicator (measurableSet_ball_quotient X y₀ (R / 2))
  have hf₁_bnd : ∃ B₁ : ℝ, ∀ x, |f₁ x| ≤ B₁ := ⟨1, fun x ↦ by
    by_cases hx : x ∈ Metric.ball x₀ (R / 2) <;> simp [f₁, hx]⟩
  have hf₂_bnd : ∃ B₂ : ℝ, ∀ y, |f₂ y| ≤ B₂ := ⟨1, fun y ↦ by
    by_cases hy : y ∈ Metric.ball y₀ (R / 2) <;> simp [f₂, hy]⟩
  obtain ⟨-, heq⟩ := hK_bilin f₁ f₂ hf₁_meas hf₁_bnd hf₂_meas hf₂_bnd
  have hLHS : ∫ x, (∫ y, K x y * ↑(f₁ x * f₂ y) ∂μ) ∂μ = 0 := by
    have hpt : ∀ x y, K x y * ↑(f₁ x * f₂ y) = 0 := fun x y ↦ by
      by_cases hx : x ∈ Metric.ball x₀ (R / 2)
      · by_cases hy : y ∈ Metric.ball y₀ (R / 2)
        · rw [hK_vanish x y (dist_ge_of_three_mul_le_dist hR_pos h3R_dist hx hy), zero_mul]
        · simp [f₂, hy]
      · simp [f₁, hx]
    simp_rw [hpt, integral_zero]
  have hRHS_single :
      (∑' k : ℕ, selbergTransform φ (spectralParam X k) *
        ↑((∫ x, f₁ x * e k x ∂μ) * (∫ y, f₂ y * e k y ∂μ))) =
        selbergTransform φ (Complex.I / 2) *
          ↑((∫ x, f₁ x * e 0 x ∂μ) * (∫ y, f₂ y * e 0 y ∂μ)) := by
    rw [tsum_eq_single 0]
    · rw [spectralParam_zero]
    · intro k hk
      rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨j, rfl⟩
      simp [heS j]
  rw [hLHS, hRHS_single] at heq
  have h1_pos : 0 < ∫ x, f₁ x * e 0 x ∂μ :=
    integral_ball_mul_groundState_pos X he0 x₀ (half_pos hR_pos) hR_half_inj
  have h2_pos : 0 < ∫ y, f₂ y * e 0 y ∂μ :=
    integral_ball_mul_groundState_pos X he0 y₀ (half_pos hR_pos) hR_half_inj
  have hre := congrArg Complex.re heq
  simp only [Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] at hre
  linarith [mul_pos hI_pos (mul_pos h1_pos h2_pos)]

private lemma integrable_finset_sum_eq {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_eq {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfs : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [MeasureTheory.integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_eq s f hfs), ih hfs]

private lemma integrable_kernel_mul_outer {g : ℕ} (X : ModuliSpace g)
    {K : QuotientSurface (moduliGroup X) → QuotientSurface (moduliGroup X) → ℂ}
    (hK : Continuous (Function.uncurry K))
    {f₁ f₂ : QuotientSurface (moduliGroup X) → ℝ}
    (hf₁ : Measurable f₁) (hb₁ : ∃ B₁ : ℝ, ∀ x, |f₁ x| ≤ B₁)
    (hf₂ : Measurable f₂) (hb₂ : ∃ B₂ : ℝ, ∀ y, |f₂ y| ≤ B₂) :
    (∀ x, Integrable (fun y ↦ K x y * ↑(f₁ x * f₂ y)) (quotientSurfaceMeasure X)) ∧
      Integrable (fun x ↦ ∫ y, K x y * ↑(f₁ x * f₂ y) ∂quotientSurfaceMeasure X)
        (quotientSurfaceMeasure X) := by
  let μ := quotientSurfaceMeasure X
  obtain ⟨B₁, hB₁⟩ := hb₁
  obtain ⟨B₂, hB₂⟩ := hb₂
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  have hKC : ∀ x y, ‖K x y‖ ≤ C := fun x y ↦ hC (x, y) (Set.mem_univ _)
  have hf₂_meas : Measurable (fun y ↦ (f₂ y : ℂ)) := Complex.continuous_ofReal.measurable.comp hf₂
  have hint_y : ∀ x, Integrable (fun y ↦ K x y * ↑(f₁ x * f₂ y)) μ := fun x ↦ by
    have hcont : Continuous (fun y ↦ K x y) := hK.comp (continuous_const.prodMk continuous_id)
    have hm : AEStronglyMeasurable (fun y ↦ K x y * ↑(f₁ x * f₂ y)) μ :=
      (hcont.measurable.mul (Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul hf₂))).aestronglyMeasurable
    refine Integrable.of_bound hm (C * (|B₁| * |B₂|)) (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hKC x y) (mul_le_mul ((hB₁ x).trans (le_abs_self _))
      ((hB₂ y).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((norm_nonneg _).trans (hKC x y))
  have hint_y2 (x : QuotientSurface (moduliGroup X)) :
      Integrable (fun y ↦ K x y * (f₂ y : ℂ)) μ := by
    have hcont : Continuous (fun y ↦ K x y) := hK.comp (continuous_const.prodMk continuous_id)
    refine Integrable.of_bound (hcont.measurable.mul hf₂_meas).aestronglyMeasurable (C * |B₂|)
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hKC x y) ((hB₂ y).trans (le_abs_self _)) (abs_nonneg _)
      ((norm_nonneg _).trans (hKC x y))
  have hcont_int : Continuous (fun x ↦ ∫ y, K x y * (f₂ y : ℂ) ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    change Tendsto _ (𝓝 x₀) (𝓝 _)
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := |B₂| * μ.real Set.univ + 1
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := ε / M
    have hδ_pos : 0 < δ := div_pos hε hM_pos
    have hW_open : IsOpen {p : QuotientSurface (moduliGroup X) × QuotientSurface (moduliGroup X) |
        ‖K p.1 p.2 - K x₀ p.2‖ < δ} :=
      isOpen_lt ((hK.sub (hK.comp (continuous_const.prodMk continuous_snd))).norm) continuous_const
    have hW_sub : ({x₀} : Set _) ×ˢ Set.univ ⊆
        {p : QuotientSurface (moduliGroup X) × QuotientSurface (moduliGroup X) |
          ‖K p.1 p.2 - K x₀ p.2‖ < δ} := by
      rintro ⟨x, y⟩ ⟨hx, _⟩; obtain rfl : x = x₀ := hx; simpa using hδ_pos
    obtain ⟨u, v, hu_open, _, hxu, hvt, huv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hW_open hW_sub
    filter_upwards [hu_open.mem_nhds (hxu rfl)] with x hx
    rw [dist_eq_norm, ← MeasureTheory.integral_sub (hint_y2 x) (hint_y2 x₀)]
    simp_rw [show ∀ y, K x y * (f₂ y : ℂ) - K x₀ y * (f₂ y : ℂ) = (K x y - K x₀ y) * (f₂ y : ℂ)
      from fun y ↦ by ring]
    have hle1 : ‖∫ y, (K x y - K x₀ y) * (f₂ y : ℂ) ∂μ‖ ≤
        ∫ y, ‖(K x y - K x₀ y) * (f₂ y : ℂ)‖ ∂μ := MeasureTheory.norm_integral_le_integral_norm _
    have hle2 : ∫ y, ‖(K x y - K x₀ y) * (f₂ y : ℂ)‖ ∂μ ≤
        ∫ _ : QuotientSurface (moduliGroup X), δ * |B₂| ∂μ := by
      refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hW_xy : ‖K x y - K x₀ y‖ < δ := huv (Set.mk_mem_prod hx (hvt (Set.mem_univ y)))
      exact mul_le_mul hW_xy.le ((hB₂ y).trans (le_abs_self _)) (abs_nonneg _) hδ_pos.le
    rw [MeasureTheory.integral_const, smul_eq_mul] at hle2
    have hlt : μ.real Set.univ * (δ * |B₂|) < ε := by
      have hleM : |B₂| * μ.real Set.univ < M := by dsimp [M]; linarith
      calc μ.real Set.univ * (δ * |B₂|) = δ * (|B₂| * μ.real Set.univ) := by ring
        _ < δ * M := mul_lt_mul_of_pos_left hleM hδ_pos
        _ = ε := div_mul_cancel₀ ε hM_pos.ne'
    exact hle1.trans_lt (hle2.trans_lt hlt)
  have hint_x : Integrable (fun x ↦ ∫ y, K x y * ↑(f₁ x * f₂ y) ∂μ) μ := by
    have hrew : (fun x ↦ ∫ y, K x y * ↑(f₁ x * f₂ y) ∂μ) =
        fun x ↦ (f₁ x : ℂ) * ∫ y, K x y * (f₂ y : ℂ) ∂μ := funext fun x ↦ by
      have hpt : ∀ y, K x y * ↑(f₁ x * f₂ y) = (f₁ x : ℂ) * (K x y * (f₂ y : ℂ)) :=
        fun y ↦ by push_cast; ring
      simp_rw [hpt, MeasureTheory.integral_const_mul]
    rw [hrew]
    obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_int.continuousOn
    refine Integrable.of_bound ((Complex.continuous_ofReal.measurable.comp hf₁).mul
        hcont_int.measurable).aestronglyMeasurable (|B₁| * C₀) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ((hB₁ x).trans (le_abs_self _)) (hC₀ x (Set.mem_univ _)) (norm_nonneg _)
      (abs_nonneg _)
  exact ⟨hint_y, hint_x⟩

/-- Hypothesis-sharpness refutation under standard Lean axioms (assuming finitely many eigenvalues
`≤ 1 / 4`): replacing `Function.Even φ` by `Function.Odd φ` in
`selberg_pretrace_kernel_expansion` is false on every `X : ModuliSpace g`. -/
theorem not_selberg_pretrace_kernel_of_odd_of_finite_small {g : ℕ} (X : ModuliSpace g)
    (hfin : {k : ℕ | laplaceEigenvalue X k ≤ 1 / 4}.Finite) :
    ¬ ∃ e : ℕ → QuotientSurface (moduliGroup X) → ℝ,
      (∀ x, e 0 x = 1 / Real.sqrt (4 * Real.pi * ((g : ℝ) - 1))) ∧
      (∀ f : QuotientSurface (moduliGroup X) → ℝ, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
        Summable (fun k : ℕ ↦ (∫ x, f x * e k x ∂quotientSurfaceMeasure X) ^ 2) ∧
        (∑' k : ℕ, (∫ x, f x * e k x ∂quotientSurfaceMeasure X) ^ 2) ≤
          ∫ x, (f x) ^ 2 ∂quotientSurfaceMeasure X) ∧
      ∀ (R : ℝ), 0 < R → ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → Function.Odd φ →
        Function.support φ ⊆ Set.Ioo (-R) R →
        ∃ K : QuotientSurface (moduliGroup X) → QuotientSurface (moduliGroup X) → ℂ,
          Continuous (Function.uncurry K) ∧
          (∀ x y, R ≤ dist x y → K x y = 0) ∧
          ∀ f₁ f₂ : QuotientSurface (moduliGroup X) → ℝ,
            Measurable f₁ → (∃ B₁ : ℝ, ∀ x, |f₁ x| ≤ B₁) →
            Measurable f₂ → (∃ B₂ : ℝ, ∀ x, |f₂ x| ≤ B₂) →
            Summable (fun k : ℕ ↦ ‖selbergTransform φ (spectralParam X k) *
              ↑((∫ x, f₁ x * e k x ∂quotientSurfaceMeasure X) *
                (∫ y, f₂ y * e k y ∂quotientSurfaceMeasure X))‖) ∧
            ∫ x, (∫ y, K x y * ↑(f₁ x * f₂ y) ∂quotientSurfaceMeasure X)
                ∂quotientSurfaceMeasure X =
              ∑' k : ℕ, selbergTransform φ (spectralParam X k) *
                ↑((∫ x, f₁ x * e k x ∂quotientSurfaceMeasure X) *
                  (∫ y, f₂ y * e k y ∂quotientSurfaceMeasure X)) := by
  let μ := quotientSurfaceMeasure X
  let S₀ : Finset ℕ := hfin.toFinset
  have h0_mem : 0 ∈ S₀ := hfin.mem_toFinset.mpr (by
    change laplaceEigenvalue X 0 ≤ 1 / 4; rw [laplaceEigenvalue_zero]; norm_num)
  let m : ℕ := S₀.card + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hdiam_pos : 0 < surfaceDiam X := surfaceDiam_pos X
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_dist_eq_surfaceDiam X
  have hivt : Set.Icc (0 : ℝ) (surfaceDiam X) ⊆
      Set.range (fun z : QuotientSurface (moduliGroup X) ↦ dist x₀ z) := by
    let c₀ : QuotientSurface (moduliGroup X) → QuotientSurface (moduliGroup X) := fun _ ↦ x₀
    have h := intermediate_value_univ x₀ y₀ (Continuous.dist (continuous_const : Continuous c₀)
      continuous_id)
    simpa only [c₀, id_eq, dist_self, hxy₀] using h
  have hp_exists (i : Fin m) :
      ∃ z : QuotientSurface (moduliGroup X), dist x₀ z = ((i : ℝ) / (m : ℝ)) * surfaceDiam X := by
    refine hivt ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg i.1) hm_pos.le) hdiam_pos.le, ?_⟩
    have hi_le : (i : ℝ) / (m : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast i.2.le) hm_pos.le
    nlinarith
  let p : Fin m → QuotientSurface (moduliGroup X) := fun i ↦ (hp_exists i).choose
  have hp_dist (i : Fin m) : dist x₀ (p i) = ((i : ℝ) / (m : ℝ)) * surfaceDiam X :=
    (hp_exists i).choose_spec
  let R : ℝ := min (injRad X) (surfaceDiam X / (3 * (m : ℝ)))
  have hR_pos : 0 < R := lt_min (injRad_pos X) (div_pos hdiam_pos (by positivity))
  have hR_half_inj : R / 2 ≤ injRad X := by
    linarith [min_le_left (injRad X) (surfaceDiam X / (3 * (m : ℝ)))]
  have hp_sep {i j : Fin m} (hij : i ≠ j) : 3 * R ≤ dist (p i) (p j) := by
    have htri : |dist x₀ (p i) - dist x₀ (p j)| ≤ dist (p i) (p j) := by
      rw [abs_sub_le_iff]; constructor
      · linarith [dist_triangle x₀ (p j) (p i), dist_comm (p i) (p j)]
      · linarith [dist_triangle x₀ (p i) (p j)]
    have hij_nat : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hdiff : surfaceDiam X / (m : ℝ) ≤ |dist x₀ (p i) - dist x₀ (p j)| := by
      rw [hp_dist i, hp_dist j, ← sub_mul, ← sub_div, abs_mul, abs_div,
        abs_of_pos hdiam_pos, abs_of_pos hm_pos, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hdiam_pos.le hij_nat) hm_pos.le
    have h3R : 3 * R ≤ surfaceDiam X / (m : ℝ) := by
      have h1 : R ≤ surfaceDiam X / (3 * (m : ℝ)) := min_le_right _ _
      rw [le_div_iff₀ hm_pos]
      nlinarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (m : ℝ))).mp h1]
    linarith
  obtain ⟨φ, hφ_smooth, -, hφ_odd, hφ_Ioo, hφ_Inn, hI_pos⟩ := exists_odd_smooth_support_Ioo hR_pos
  have hre_nonneg : ∀ k : ℕ, 0 ≤ (selbergTransform φ (spectralParam X k)).re := fun k ↦ by
    rw [spectralParam_def]; split_ifs
    · exact (selbergTransform_ofReal_re_of_odd hφ_odd _).symm.le
    · exact hφ_Inn (Real.sqrt_nonneg _)
  have hre_out : ∀ k : ℕ, k ∉ S₀ → (selbergTransform φ (spectralParam X k)).re = 0 := fun k hk ↦ by
    have hgt : 1 / 4 < laplaceEigenvalue X k := by
      by_contra hle; exact hk (hfin.mem_toFinset.mpr (not_lt.mp hle))
    rw [spectralParam_def]; split_ifs
    exact selbergTransform_ofReal_re_of_odd hφ_odd _
  rintro ⟨e, he0, -, hexp⟩
  obtain ⟨K, hK_cont, hK_vanish, hK_bilin⟩ := hexp R hR_pos φ hφ_smooth hφ_odd hφ_Ioo
  let f : Fin m → QuotientSurface (moduliGroup X) → ℝ :=
    fun i ↦ (Metric.ball (p i) (R / 2)).indicator 1
  have hf_meas : ∀ i : Fin m, Measurable (f i) :=
    fun i ↦ measurable_const.indicator (measurableSet_ball_quotient X (p i) (R / 2))
  have hf_bnd : ∀ i : Fin m, ∀ x, |f i x| ≤ 1 := fun i x ↦ by
    by_cases hx : x ∈ Metric.ball (p i) (R / 2) <;> simp [f, hx]
  let T : (Fin m → ℝ) →ₗ[ℝ] (S₀ → ℝ) :=
    { toFun := fun c k ↦ ∑ i : Fin m, c i * ∫ x, f i x * e k.1 x ∂μ
      map_add' := fun c d ↦ by ext k; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          ← Finset.mul_sum] }
  have hnotinj : ¬ Function.Injective T := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
    omega
  obtain ⟨c₁, c₂, hTeq, hcne⟩ := Function.not_injective_iff.mp hnotinj
  let c : Fin m → ℝ := c₁ - c₂
  have hc0 : c ≠ 0 := sub_ne_zero.mpr hcne
  have hTc : T c = 0 := by dsimp [c]; rw [map_sub, hTeq, sub_self]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, c i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hc0 (funext h)
  let F : QuotientSurface (moduliGroup X) → ℝ := fun x ↦ ∑ i : Fin m, c i * f i x
  have hF_meas : Measurable F := Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hf_meas i)
  have hF_bnd : ∃ B : ℝ, ∀ x, |F x| ≤ B := ⟨∑ i : Fin m, |c i|, fun x ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hf_bnd i x))⟩
  have hF_ker : ∀ k ∈ S₀, ∫ x, F x * e k x ∂μ = 0 := fun k hk ↦ by
    by_cases hint : Integrable (fun x ↦ F x * e k x) μ
    · have hind : ∀ i : Fin m, (Metric.ball (p i) (R / 2)).indicator
          (fun x ↦ F x * e k x) = fun x ↦ c i * (f i x * e k x) := fun i ↦ funext fun x ↦ by
        by_cases hx : x ∈ Metric.ball (p i) (R / 2)
        · have hFj : ∀ j : Fin m, j ≠ i → f j x = 0 := fun j hji ↦ by
            have hnout : x ∉ Metric.ball (p j) (R / 2) := fun hjx ↦ by
              have hle := dist_ge_of_three_mul_le_dist hR_pos (hp_sep hji.symm) hx hjx
              rw [dist_self] at hle; linarith
            simp [f, hnout]
          have hFx : F x = c i := by
            dsimp only [F]
            rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hFj j hji]) (fun hi ↦ by simp at hi)]
            simp [f, hx]
          simp [hx, f, hFx]
        · simp [hx, f]
      have hint_term : ∀ i : Fin m, Integrable (fun x ↦ c i * (f i x * e k x)) μ := fun i ↦ by
        rw [← hind i]
        exact hint.indicator (measurableSet_ball_quotient X (p i) (R / 2))
      have hsum_eq : (fun x ↦ F x * e k x) = fun x ↦ ∑ i : Fin m, c i * (f i x * e k x) := by
        ext x; simp only [F, Finset.sum_mul, mul_assoc]
      rw [hsum_eq, integral_finset_sum_eq Finset.univ _ fun i _ ↦ hint_term i]
      simpa [T, MeasureTheory.integral_const_mul] using congrFun hTc ⟨k, hk⟩
    · exact MeasureTheory.integral_undef hint
  obtain ⟨hsumF, hbilinF⟩ := hK_bilin F F hF_meas hF_bnd hF_meas hF_bnd
  have hRHS_zero :
      (∫ x, (∫ y, K x y * ↑(F x * F y) ∂μ) ∂μ).re = 0 := by
    have hre := congrArg Complex.re hbilinF
    rw [← Complex.reCLM_apply, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumF.of_norm] at hre
    rw [← Complex.reCLM_apply, hre]
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    by_cases hk : k ∈ S₀
    · rw [hF_ker k hk, zero_mul, mul_zero]
    · rw [hre_out k hk, zero_mul]
  let M : Fin m → Fin m → ℝ := fun i j ↦ (∫ x, (∫ y, K x y * ↑(f i x * f j y) ∂μ) ∂μ).re
  have hM_off : ∀ i j : Fin m, i ≠ j → M i j = 0 := fun i j hij ↦ by
    have hpt : ∀ x y, K x y * ↑(f i x * f j y) = 0 := fun x y ↦ by
      by_cases hx : x ∈ Metric.ball (p i) (R / 2)
      · by_cases hy : y ∈ Metric.ball (p j) (R / 2)
        · rw [hK_vanish x y (dist_ge_of_three_mul_le_dist hR_pos (hp_sep hij) hx hy), zero_mul]
        · simp [f, hy]
      · simp [f, hx]
    simp only [M, hpt, integral_zero, Complex.zero_re]
  have hM_diag : ∀ i : Fin m, 0 < M i i := fun i ↦ by
    obtain ⟨hsum_ii, heq_ii⟩ := hK_bilin (f i) (f i) (hf_meas i) ⟨1, hf_bnd i⟩
      (hf_meas i) ⟨1, hf_bnd i⟩
    have hre := congrArg Complex.re heq_ii
    rw [← Complex.reCLM_apply, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum_ii.of_norm] at hre
    have hterm_nn : ∀ k : ℕ, 0 ≤ (Complex.reCLM (selbergTransform φ (spectralParam X k) *
        ↑((∫ x, f i x * e k x ∂μ) * (∫ y, f i y * e k y ∂μ)))) := fun k ↦ by
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      exact mul_nonneg (hre_nonneg k) (mul_self_nonneg _)
    have hle0 := (Complex.reCLM.summable hsum_ii.of_norm).le_tsum 0 fun k _ ↦ hterm_nn k
    rw [← hre, Complex.reCLM_apply] at hle0
    have hpos_i : 0 < ∫ x, f i x * e 0 x ∂μ :=
      integral_ball_mul_groundState_pos X he0 (p i) (half_pos hR_pos) hR_half_inj
    have h0_pos : 0 < Complex.reCLM (selbergTransform φ (spectralParam X 0) *
        ↑((∫ x, f i x * e 0 x ∂μ) * (∫ y, f i y * e 0 y ∂μ))) := by
      simp only [Complex.reCLM_apply, spectralParam_zero, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_pos hI_pos (mul_pos hpos_i hpos_i)
    exact h0_pos.trans_le hle0
  have hLHS_expand :
      (∫ x, (∫ y, K x y * ↑(F x * F y) ∂μ) ∂μ).re = ∑ i : Fin m, c i ^ 2 * M i i := by
    have hint_ij : ∀ i j : Fin m,
        (∀ x, Integrable (fun y ↦ K x y * ↑(f i x * f j y)) μ) ∧
        Integrable (fun x ↦ ∫ y, K x y * ↑(f i x * f j y) ∂μ) μ := fun i j ↦
      integrable_kernel_mul_outer X hK_cont (hf_meas i) ⟨1, hf_bnd i⟩
        (hf_meas j) ⟨1, hf_bnd j⟩
    have hinner : ∀ x, (∫ y, K x y * ↑(F x * F y) ∂μ) =
        ∑ i : Fin m, ∑ j : Fin m, ((c i * c j : ℝ) : ℂ) * ∫ y, K x y * ↑(f i x * f j y) ∂μ :=
      fun x ↦ by
        have hpt : (fun y ↦ K x y * ↑(F x * F y)) =
            fun y ↦ ∑ i : Fin m, ∑ j : Fin m,
              ((c i * c j : ℝ) : ℂ) * (K x y * ↑(f i x * f j y)) := funext fun y ↦ by
          dsimp only [F]
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          push_cast; ring
        rw [hpt, integral_finset_sum_eq Finset.univ _ fun i _ ↦
          integrable_finset_sum_eq Finset.univ _ fun j _ ↦ ((hint_ij i j).1 x).const_mul _]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finset_sum_eq Finset.univ _ fun j _ ↦ ((hint_ij i j).1 x).const_mul _]
        exact Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_const_mul _ _
    simp_rw [hinner]
    rw [integral_finset_sum_eq Finset.univ _ fun i _ ↦
      integrable_finset_sum_eq Finset.univ _ fun j _ ↦ (hint_ij i j).2.const_mul _]
    have hsum2 : (∑ i : Fin m, ∫ x, ∑ j : Fin m,
          ((c i * c j : ℝ) : ℂ) * ∫ y, K x y * ↑(f i x * f j y) ∂μ ∂μ) =
          ∑ i : Fin m, ∑ j : Fin m, ((c i * c j : ℝ) : ℂ) *
            ∫ x, ∫ y, K x y * ↑(f i x * f j y) ∂μ ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finset_sum_eq Finset.univ _ fun j _ ↦ (hint_ij i j).2.const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_const_mul _ _
    rw [hsum2, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum, Finset.sum_eq_single i]
    · simp [M, sq, mul_assoc]
    · intro j _ hji
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      change c i * c j * M i j = 0
      rw [hM_off i j hji.symm, mul_zero]
    · intro hi; simp at hi
  have hsum_pos : 0 < ∑ i : Fin m, c i ^ 2 * M i i := by
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (hM_diag i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos (sq_pos_of_ne_zero hi₀) (hM_diag i₀)⟩
  linarith

/-! ### 2. Laplace–Beltrami Spectral Theory on Moduli Space -/

private lemma connectedSpace_riemannianQuotient {g : ℕ} (S : MarkedClosedSurface g) :
    ConnectedSpace (RiemannianQuotientSurface S.isClosed) := by
  have : DiscreteTopology S.group := S.isClosed.discrete
  have : IsCancelSMul S.group ℍ := S.isClosed.cancelSMul
  have : ConnectedSpace (QuotientSurface S.group) :=
    (Quotient.mk''_surjective (s₁ := MulAction.orbitRel S.group ℍ)).connectedSpace
      continuous_quot_mk
  exact (TauCeti.WithMetric.homeomorph _).symm.surjective.connectedSpace
    (TauCeti.WithMetric.homeomorph _).symm.continuous

/-- **Positivity of the First Laplace–Beltrami Eigenvalue on Closed Hyperbolic Surfaces**
(P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in Mathematics **106**,
Birkhäuser, 1992, Theorems 7.1.1 and 7.2.1):

Every closed connected hyperbolic surface `X : ModuliSpace g` has strictly positive spectral gap
`0 < firstEigenvalue X`. -/
theorem buser_firstEigenvalue_pos (g : ℕ) (X : ModuliSpace g) :
    0 < firstEigenvalue X := by
  rw [firstEigenvalue_def, ← mkModuli_moduliMarkedRep X, laplaceEigenvalue_mkModuli]
  set S := moduliMarkedRep X
  have : DiscreteTopology S.group := S.isClosed.discrete
  have : IsCancelSMul S.group ℍ := S.isClosed.cancelSMul
  have : ConnectedSpace (RiemannianQuotientSurface S.isClosed) :=
    connectedSpace_riemannianQuotient S
  have : Nonempty (RiemannianQuotientSurface S.isClosed) :=
    ⟨TauCeti.WithMetric.toWithMetric _ (QuotientSurface.mk S.group UpperHalfPlane.I)⟩
  have hdim : 0 < Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
  exact PaperLib.Riemannian.firstEigenvalue_pos_of_connected
    (I := 𝓘(ℝ, ℂ)) (M := RiemannianQuotientSurface S.isClosed) hdim

/-- **Unbounded Divergence of the Laplace–Beltrami Spectrum on Closed Hyperbolic Surfaces**
(P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in Mathematics **106**,
Birkhäuser, 1992, Theorem 7.2.5):

On every closed hyperbolic surface `X : ModuliSpace g`, `laplaceEigenvalue X k → ∞` as `k → ∞`. -/
theorem buser_tendsto_laplaceEigenvalue_atTop (g : ℕ) (X : ModuliSpace g) :
    Filter.Tendsto (laplaceEigenvalue X) Filter.atTop Filter.atTop := by
  rw [← mkModuli_moduliMarkedRep X]
  set S := moduliMarkedRep X
  have : DiscreteTopology S.group := S.isClosed.discrete
  have : IsCancelSMul S.group ℍ := S.isClosed.cancelSMul
  have heq : laplaceEigenvalue (mkModuli S) =
      TauCeti.Manifold.laplaceEigenvalue 𝓘(ℝ, ℂ) (RiemannianQuotientSurface S.isClosed) :=
    funext (laplaceEigenvalue_mkModuli S)
  rw [heq]
  have : Nonempty (RiemannianQuotientSurface S.isClosed) :=
    ⟨TauCeti.WithMetric.toWithMetric _ (QuotientSurface.mk S.group UpperHalfPlane.I)⟩
  have hdim : 0 < Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
  obtain ⟨_, _, _, _, htend, _, _, _⟩ :=
    TauCeti.Manifold.exists_hilbertBasis_laplaceBeltrami
      (I := 𝓘(ℝ, ℂ)) (M := RiemannianQuotientSurface S.isClosed) hdim
  exact htend

/-- **Continuity of Laplace–Beltrami Eigenvalues Across Moduli Space**
(P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in Mathematics **106**,
Birkhäuser, 1992, §8.1 and Theorem 8.1.3):

For every `g, k : ℕ`, `Y ↦ laplaceEigenvalue Y k` is continuous across `ModuliSpace g`. -/
theorem buser_continuous_laplaceEigenvalue (g k : ℕ) :
    Continuous (fun Y : ModuliSpace g ↦ laplaceEigenvalue Y k) := by
  let q : TeichmullerSpace g → ModuliSpace g := Quotient.mk _
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  refine hq.continuous_iff.mpr ?_
  refine continuous_iff_continuousAt.mpr fun T ↦ ?_
  obtain ⟨S₀, rfl⟩ : ∃ S₀ : MarkedClosedSurface g, mkTeichmuller S₀ = T := Quotient.exists_rep T
  rw [Metric.continuousAt_iff']
  intro ε hε
  let lam₀ := laplaceEigenvalue (mkModuli S₀) k
  have hlim : Filter.Tendsto
      (fun δ : ℝ ↦ ((1 + δ) ^ 2 / (1 - δ) ^ 4 - 1) * lam₀) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun δ : ℝ ↦ ((1 + δ) ^ 2 / (1 - δ) ^ 4 - 1) * lam₀) 0 := by
      fun_prop (disch := norm_num)
    simpa using hcont.tendsto
  have hev_δ : ∀ᶠ δ in 𝓝 (0 : ℝ),
      ((1 + δ) ^ 2 / (1 - δ) ^ 4 - 1) * lam₀ < ε ∧ δ < 1 :=
    (hlim.eventually (Iio_mem_nhds hε)).and (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨η, hη0, hη⟩ := Metric.eventually_nhds_iff.mp hev_δ
  let δ : ℝ := min (η / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hη0) (by norm_num)
  have hδ_dist : dist δ 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact (min_le_left _ _).trans_lt (half_lt_self hη0)
  have ⟨hδ_ε, hδ1⟩ := hη hδ_dist
  obtain ⟨U_rep, hU_open, hρ₀, hU_spec⟩ := exists_fricke_nhds_diffeomorph S₀ hδ0 hδ1
  have : DiscreteTopology S₀.group := S₀.isClosed.discrete
  have : IsCancelSMul S₀.group ℍ := S₀.isClosed.cancelSMul
  have : Nonempty (RiemannianQuotientSurface S₀.isClosed) :=
    ⟨TauCeti.WithMetric.toWithMetric _ (QuotientSurface.mk S₀.group UpperHalfPlane.I)⟩
  have hdim : 0 < Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
  have hne₀ := PaperLib.Riemannian.courantFischerSet_smooth_nonempty
    (I := 𝓘(ℝ, ℂ)) (M := RiemannianQuotientSurface S₀.isClosed) hdim k
  refine eventually_moduli_of_fricke_open_lift S₀
    (P := fun Y : ModuliSpace g ↦ dist (laplaceEigenvalue Y k) lam₀ < ε) hU_open hρ₀ fun S hS ↦ ?_
  obtain ⟨Φ, hΦ⟩ := hU_spec S hS
  have : DiscreteTopology S.group := S.isClosed.discrete
  have : IsCancelSMul S.group ℍ := S.isClosed.cancelSMul
  have hdist := PaperLib.Riemannian.laplaceEigenvalue_dist_le_of_diffeomorph
    Φ hδ0 hδ1 hΦ k hne₀
  rw [Complex.finrank_real_complex, ← laplaceEigenvalue_mkModuli S k,
    ← laplaceEigenvalue_mkModuli S₀ k] at hdist
  rw [Real.dist_eq]
  exact hdist.trans_lt hδ_ε

/-! ### 3. Canonical Atomic Megatheorems: Selberg Trace and Pre-Trace Formulas -/

/-- **Selberg's Compact-Surface Trace Formula**
(A. Selberg, *J. Indian Math. Soc. (N.S.)* **20** (1956), 47–87, §2–3;
P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in Mathematics **106**,
Birkhäuser, 1992, Theorem 9.5.3; H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed.,
Graduate Studies in Mathematics **53**, AMS, 2002, Theorem 10.2):

For every closed hyperbolic surface `X : ModuliSpace g` and smooth compactly supported even test
function `φ : ℝ → ℝ`, the spectral series is absolutely summable and equals the identity integral
plus the primitive closed geodesic orbital sum. Registered as a `megatheorem` because full
Hilbert–Schmidt trace-class expansion, automorphic kernel periodization, and Harish-Chandra/Abel
orbital-integral evaluation on compact hyperbolic quotients require `> 5,000` lines of spectral
PDE and harmonic analysis machinery. -/
megatheorem selberg_compact_trace_formula (g : ℕ) (X : ModuliSpace g) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) (heven : Function.Even φ) :
    Summable (fun k : ℕ ↦ ‖selbergTransform φ (spectralParam X k)‖) ∧
    ∑' k : ℕ, selbergTransform φ (spectralParam X k) =
      ↑(((g : ℝ) - 1) *
        ∫ r : ℝ, r * (selbergTransform φ r).re * Real.tanh (Real.pi * r)) +
      ↑(∑' γ : PrimitiveGeodesic X, ∑' k : ℕ, selbergGeometricTerm X φ (γ, k))

/-- **Selberg's Compact-Surface Pre-Trace Point-Pair Kernel Expansion**
(A. Selberg, *J. Indian Math. Soc. (N.S.)* **20** (1956), 47–87, §2;
H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Graduate Studies in Mathematics
**53**, AMS, 2002, Theorem 1.14):

On every closed hyperbolic surface `X : ModuliSpace g`, there exists an `L²(X)`-orthonormal Laplace
eigenbasis `e : ℕ → QuotientSurface (moduliGroup X) → ℝ` with constant ground state
`e 0 = (4π(g - 1))^{-1/2}` satisfying Bessel's inequality such that for every `R > 0` and smooth
even `φ` supported in `(-R, R)`, the invariant point-pair operator has a continuous kernel `K`
vanishing for `dist x y ≥ R` whose bilinear form expands along `(e k)`. Registered as a
`megatheorem` because full spectral resolution of the hyperbolic Laplacian on compact quotients and
Selberg point-pair invariant Abel/Harish-Chandra inversion require `> 5,000` lines of elliptic
Sobolev PDE and automorphic kernel machinery. -/
megatheorem selberg_pretrace_kernel_expansion (g : ℕ) (X : ModuliSpace g) :
    ∃ e : ℕ → QuotientSurface (moduliGroup X) → ℝ,
      (∀ x, e 0 x = 1 / Real.sqrt (4 * Real.pi * ((g : ℝ) - 1))) ∧
      (∀ f : QuotientSurface (moduliGroup X) → ℝ, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
        Summable (fun k : ℕ ↦ (∫ x, f x * e k x ∂quotientSurfaceMeasure X) ^ 2) ∧
        (∑' k : ℕ, (∫ x, f x * e k x ∂quotientSurfaceMeasure X) ^ 2) ≤
          ∫ x, (f x) ^ 2 ∂quotientSurfaceMeasure X) ∧
      ∀ (R : ℝ), 0 < R → ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → Function.Even φ →
        Function.support φ ⊆ Set.Ioo (-R) R →
        ∃ K : QuotientSurface (moduliGroup X) → QuotientSurface (moduliGroup X) → ℂ,
          Continuous (Function.uncurry K) ∧
          (∀ x y, R ≤ dist x y → K x y = 0) ∧
          ∀ f₁ f₂ : QuotientSurface (moduliGroup X) → ℝ,
            Measurable f₁ → (∃ B₁ : ℝ, ∀ x, |f₁ x| ≤ B₁) →
            Measurable f₂ → (∃ B₂ : ℝ, ∀ x, |f₂ x| ≤ B₂) →
            Summable (fun k : ℕ ↦ ‖selbergTransform φ (spectralParam X k) *
              ↑((∫ x, f₁ x * e k x ∂quotientSurfaceMeasure X) *
                (∫ y, f₂ y * e k y ∂quotientSurfaceMeasure X))‖) ∧
            ∫ x, (∫ y, K x y * ↑(f₁ x * f₂ y) ∂quotientSurfaceMeasure X)
                ∂quotientSurfaceMeasure X =
              ∑' k : ℕ, selbergTransform φ (spectralParam X k) *
                ↑((∫ x, f₁ x * e k x ∂quotientSurfaceMeasure X) *
                  (∫ y, f₂ y * e k y ∂quotientSurfaceMeasure X))

/-! ### 4. Spectral, Measurability, and Trace-Formula Corollaries -/

/-- Strict positivity of the spectral gap `λ₁(X) > 0` on every `X : ModuliSpace g`. -/
theorem firstEigenvalue_pos {g : ℕ} (X : ModuliSpace g) :
    0 < firstEigenvalue X := buser_firstEigenvalue_pos g X

/-- Divergence `λ_k(X) → ∞` as `k → ∞` on every `X : ModuliSpace g`. -/
theorem tendsto_laplaceEigenvalue_atTop {g : ℕ} (X : ModuliSpace g) :
    Filter.Tendsto (laplaceEigenvalue X) Filter.atTop Filter.atTop :=
  buser_tendsto_laplaceEigenvalue_atTop g X

/-- Continuity of the `k`-th Laplace–Beltrami eigenvalue across `ModuliSpace g`. -/
@[fun_prop] theorem continuous_laplaceEigenvalue {g : ℕ} (k : ℕ) :
    Continuous (fun X : ModuliSpace g ↦ laplaceEigenvalue X k) :=
  buser_continuous_laplaceEigenvalue g k

/-- Borel measurability of the `k`-th Laplace–Beltrami eigenvalue on `ModuliSpace g`. -/
@[fun_prop] theorem measurable_laplaceEigenvalue {g : ℕ} (k : ℕ) :
    Measurable (fun X : ModuliSpace g ↦ laplaceEigenvalue X k) :=
  (continuous_laplaceEigenvalue k).measurable

/-- Monotone threshold characterization of `smallEigenvalueCount`:
`m + 1 ≤ smallEigenvalueCount σ X ↔ laplaceEigenvalue X (m + 1) < σ * (1 - σ)`. -/
theorem add_one_le_smallEigenvalueCount_iff {g : ℕ} (σ : ℝ)
    (X : ModuliSpace g) (m : ℕ) :
    m + 1 ≤ smallEigenvalueCount σ X ↔ laplaceEigenvalue X (m + 1) < σ * (1 - σ) := by
  set S : Set ℕ := {k : ℕ | 1 ≤ k ∧ laplaceEigenvalue X k < σ * (1 - σ)}
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((tendsto_laplaceEigenvalue_atTop X).eventually_ge_atTop (σ * (1 - σ)))
  have hS_fin : S.Finite := (Finset.finite_toSet (Finset.Icc 1 K)).subset fun k hk ↦
    Finset.mem_Icc.mpr ⟨hk.1, not_lt.mp fun hgt ↦ hk.2.not_ge (hK k (by omega))⟩
  refine ⟨fun hle ↦ by
    by_contra hge
    have hsub : S ⊆ Finset.Icc 1 m := fun k hk ↦ Finset.mem_Icc.mpr ⟨hk.1, not_lt.mp fun hkm ↦
      by linarith [hk.2, le_of_not_gt hge, laplaceEigenvalue_mono X (show m + 1 ≤ k by omega)]⟩
    have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Nat.card_Icc] at this; change m + 1 ≤ S.ncard at hle; omega,
  fun hlt ↦ by
    have hsub : ((Finset.Icc 1 (m + 1) : Finset ℕ) : Set ℕ) ⊆ S := fun k hk ↦
      ⟨(Finset.mem_Icc.mp hk).1, (laplaceEigenvalue_mono X (Finset.mem_Icc.mp hk).2).trans_lt hlt⟩
    have := Set.ncard_le_ncard hsub hS_fin
    rw [Set.ncard_coe_finset, Nat.card_Icc] at this; change _ ≤ S.ncard; omega⟩

/-- `1 ≤ smallEigenvalueCount σ X` holds iff `firstEigenvalue X < σ * (1 - σ)`. -/
theorem one_le_smallEigenvalueCount_iff {g : ℕ} (σ : ℝ)
    (X : ModuliSpace g) : 1 ≤ smallEigenvalueCount σ X ↔ firstEigenvalue X < σ * (1 - σ) := by
  simpa [firstEigenvalue_def] using add_one_le_smallEigenvalueCount_iff σ X 0

/-- Borel measurability of `smallEigenvalueCount σ` on `ModuliSpace g`. -/
@[fun_prop] theorem measurable_smallEigenvalueCount {g : ℕ} (σ : ℝ) :
    Measurable (smallEigenvalueCount (g := g) σ) := by
  refine measurable_to_countable' fun n ↦ ?_
  rcases n with _ | m
  · rw [show smallEigenvalueCount (g := g) σ ⁻¹' {0} = {X | σ * (1 - σ) ≤ firstEigenvalue X} by
      ext X; simp only [mem_preimage, mem_singleton_iff, Set.mem_ofPred_eq,
        ← not_lt (a := firstEigenvalue X), ← one_le_smallEigenvalueCount_iff]; omega]
    exact measurableSet_le measurable_const (measurable_laplaceEigenvalue 1)
  · rw [show smallEigenvalueCount (g := g) σ ⁻¹' {m + 1} =
        {X | laplaceEigenvalue X (m + 1) < σ * (1 - σ)} \
          {X | laplaceEigenvalue X (m + 2) < σ * (1 - σ)} by
      ext X; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
        ← add_one_le_smallEigenvalueCount_iff]; omega]
    exact (measurableSet_lt (measurable_laplaceEigenvalue (m + 1)) measurable_const).diff
      (measurableSet_lt (measurable_laplaceEigenvalue (m + 2)) measurable_const)

/-- Selberg trace formula for smooth compactly supported even test functions on `ModuliSpace g`. -/
@[megatheorem_corollary] theorem selberg_trace_eq {g : ℕ} (X : ModuliSpace g) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) (heven : Function.Even φ) :
    Summable (fun k : ℕ ↦ ‖selbergTransform φ (spectralParam X k)‖) ∧
      ∑' k : ℕ, selbergTransform φ (spectralParam X k) =
        ↑(((g : ℝ) - 1) *
          ∫ r : ℝ, r * (selbergTransform φ r).re * Real.tanh (Real.pi * r)) +
        ↑(∑' γ : PrimitiveGeodesic X, ∑' k : ℕ, selbergGeometricTerm X φ (γ, k)) :=
  selberg_compact_trace_formula g X φ hφ hsupp heven

/-- Existence of an orthonormal Laplace eigenbasis and Selberg pre-trace point-pair kernel on
`X : ModuliSpace g`. -/
@[megatheorem_corollary] theorem exists_selberg_pretrace_kernel {g : ℕ} (X : ModuliSpace g) :
    ∃ e : ℕ → QuotientSurface (moduliGroup X) → ℝ,
      (∀ x, e 0 x = 1 / Real.sqrt (4 * Real.pi * ((g : ℝ) - 1))) ∧
      (∀ f : QuotientSurface (moduliGroup X) → ℝ, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
        Summable (fun k : ℕ ↦ (∫ x, f x * e k x ∂quotientSurfaceMeasure X) ^ 2) ∧
        (∑' k : ℕ, (∫ x, f x * e k x ∂quotientSurfaceMeasure X) ^ 2) ≤
          ∫ x, (f x) ^ 2 ∂quotientSurfaceMeasure X) ∧
      ∀ (R : ℝ), 0 < R → ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → Function.Even φ →
        Function.support φ ⊆ Set.Ioo (-R) R →
        ∃ K : QuotientSurface (moduliGroup X) → QuotientSurface (moduliGroup X) → ℂ,
          Continuous (Function.uncurry K) ∧
          (∀ x y, R ≤ dist x y → K x y = 0) ∧
          ∀ f₁ f₂ : QuotientSurface (moduliGroup X) → ℝ,
            Measurable f₁ → (∃ B₁ : ℝ, ∀ x, |f₁ x| ≤ B₁) →
            Measurable f₂ → (∃ B₂ : ℝ, ∀ x, |f₂ x| ≤ B₂) →
            Summable (fun k : ℕ ↦ ‖selbergTransform φ (spectralParam X k) *
              ↑((∫ x, f₁ x * e k x ∂quotientSurfaceMeasure X) *
                (∫ y, f₂ y * e k y ∂quotientSurfaceMeasure X))‖) ∧
            ∫ x, (∫ y, K x y * ↑(f₁ x * f₂ y) ∂quotientSurfaceMeasure X)
                ∂quotientSurfaceMeasure X =
              ∑' k : ℕ, selbergTransform φ (spectralParam X k) *
                ↑((∫ x, f₁ x * e k x ∂quotientSurfaceMeasure X) *
                  (∫ y, f₂ y * e k y ∂quotientSurfaceMeasure X)) :=
  selberg_pretrace_kernel_expansion g X

/-- Hypothesis-sharpness refutation on every `X : ModuliSpace g`: replacing `Function.Even φ` by
`Function.Odd φ` in `selberg_pretrace_kernel_expansion` is false. -/
theorem not_selberg_pretrace_kernel_of_odd {g : ℕ} (X : ModuliSpace g) :
    ¬ ∃ e : ℕ → QuotientSurface (moduliGroup X) → ℝ,
      (∀ x, e 0 x = 1 / Real.sqrt (4 * Real.pi * ((g : ℝ) - 1))) ∧
      (∀ f : QuotientSurface (moduliGroup X) → ℝ, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
        Summable (fun k : ℕ ↦ (∫ x, f x * e k x ∂quotientSurfaceMeasure X) ^ 2) ∧
        (∑' k : ℕ, (∫ x, f x * e k x ∂quotientSurfaceMeasure X) ^ 2) ≤
          ∫ x, (f x) ^ 2 ∂quotientSurfaceMeasure X) ∧
      ∀ (R : ℝ), 0 < R → ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → Function.Odd φ →
        Function.support φ ⊆ Set.Ioo (-R) R →
        ∃ K : QuotientSurface (moduliGroup X) → QuotientSurface (moduliGroup X) → ℂ,
          Continuous (Function.uncurry K) ∧
          (∀ x y, R ≤ dist x y → K x y = 0) ∧
          ∀ f₁ f₂ : QuotientSurface (moduliGroup X) → ℝ,
            Measurable f₁ → (∃ B₁ : ℝ, ∀ x, |f₁ x| ≤ B₁) →
            Measurable f₂ → (∃ B₂ : ℝ, ∀ x, |f₂ x| ≤ B₂) →
            Summable (fun k : ℕ ↦ ‖selbergTransform φ (spectralParam X k) *
              ↑((∫ x, f₁ x * e k x ∂quotientSurfaceMeasure X) *
                (∫ y, f₂ y * e k y ∂quotientSurfaceMeasure X))‖) ∧
            ∫ x, (∫ y, K x y * ↑(f₁ x * f₂ y) ∂quotientSurfaceMeasure X)
                ∂quotientSurfaceMeasure X =
              ∑' k : ℕ, selbergTransform φ (spectralParam X k) *
                ↑((∫ x, f₁ x * e k x ∂quotientSurfaceMeasure X) *
                  (∫ y, f₂ y * e k y ∂quotientSurfaceMeasure X)) :=
  not_selberg_pretrace_kernel_of_odd_of_finite_small X <| by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_laplaceEigenvalue_atTop X).eventually_gt_atTop (1 / 4))
    exact (Finset.finite_toSet (Finset.range N)).subset fun k hk ↦
      Finset.mem_range.mpr (lt_of_not_ge fun hge ↦ hk.not_gt (hN k hge))

end PaperLib.WeilPetersson
