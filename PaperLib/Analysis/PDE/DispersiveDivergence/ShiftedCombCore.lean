module

public import PaperLib.Analysis.PDE.DispersiveDivergence.SingleScaleCantor

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Core Wave-Packet, Oscillatory, and Two-Scale Counting Primitives for Shifted-Comb Families

Reusable analytical and combinatorial primitives underlying base-$S$ shifted-comb product
wave-packet families on $\mathbb{R}^n$: the piecewise-linear Frostman decay exponent
`shiftedCombDecayExp` and its two-breakpoint characterization, a product wave-packet constructor
in `PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s`, one-dimensional coherent
oscillatory lower bounds on intervals and frequency combs, and separated/two-scale finite counting
bounds, all proved under standard Lean axioms.

## Main declarations

* `PaperLib.DispersiveDivergence.shiftedCombDecayExp`,
  `PaperLib.DispersiveDivergence.shiftedCombDecayExp_def`,
  `PaperLib.DispersiveDivergence.shiftedCombDecayExp_ge_iff`: piecewise-linear box-counting decay
  exponent and exact reduction of the all-scales inequality on $(0, 1]$ to $\theta = 1/2$ and
  $\theta = 1$.
* `PaperLib.DispersiveDivergence.exists_product_wavePacket`: product wave-packet constructor in
  `PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s` with explicit weighted $H^s$-norm
  upper bound and exact Fubini factorization of the Schrödinger oscillatory integral.
* `PaperLib.DispersiveDivergence.norm_integral_exp_Ioc_ge`,
  `PaperLib.DispersiveDivergence.norm_integral_comb_ge`: coherent lower bounds for one-dimensional
  oscillatory integrals on intervals and disjoint frequency combs.
* `PaperLib.DispersiveDivergence.card_separated_in_Icc_le`,
  `PaperLib.DispersiveDivergence.card_twoScale_in_Icc_le`,
  `PaperLib.DispersiveDivergence.baseS_sum_lt`: discrete counting bounds for separated sets,
  two-scale progressions, and base-$S$ digit expansions.
* `PaperLib.DispersiveDivergence.prod_le_prod_nonneg`,
  `PaperLib.DispersiveDivergence.shiftedCombSplitEquiv`,
  `PaperLib.DispersiveDivergence.comb_digit_sep`: nonnegative product monotonicity, coordinate
  partition equivalence, and base-$S$ comb-digit separation.

## References

* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015,
  DOI `10.1017/cbo9781316227619`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Pointwise convergence over fractals for dispersive
  equations with homogeneous symbol*, J. Math. Anal. Appl. **515** (2022), no. 1, 126385,
  DOI `10.1016/j.jmaa.2022.126385`.
* D. Eceizabarrena and F. Ponce-Vanegas, *Counterexamples for the fractal Schrödinger convergence
  problem with an intermediate space trick*, Commun. Pure Appl. Anal. **21** (2022), no. 11,
  3777–3812.
* R. Lucà and K. M. Rogers, *Coherence on fractals versus pointwise convergence for the
  Schrödinger equation*, Comm. Math. Phys. **351** (2017), no. 1, 341–359,
  DOI `10.1007/s00220-016-2722-8`.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace

namespace PaperLib.DispersiveDivergence

public section

noncomputable section

/-! ### Section 1: Piecewise-Linear Frostman Decay Exponent and Breakpoint Criterion -/

/-- Normalized box-counting decay exponent at radius $r = R^{-\theta}$ ($\theta \in [0, 1]$) for
the base-$S$ shifted-comb product wave-packet family on
$\mathbb{R}^n = \mathbb{R}^m \times \mathbb{R} \times \mathbb{R}^{n - m - 1}$. -/
def shiftedCombDecayExp (n m : ℕ) (c_m ρ κ θ : ℝ) : ℝ :=
  let d := n - m
  let u := if m = 0 then 0 else c_m / (m : ℝ)
  let p₁ := min (2 * ρ - 1 - ((d - 1 : ℕ) : ℝ) * κ) (1 / 2)
  (m : ℝ) * (min θ u + max 0 (θ - 1 / 2)) +
    (min θ p₁ + max 0 (θ - 1 / 2)) +
    ((d - 1 : ℕ) : ℝ) * min θ (ρ + κ)

/-- Unfolding lemma for `shiftedCombDecayExp`. -/
theorem shiftedCombDecayExp_def (n m : ℕ) (c_m ρ κ θ : ℝ) :
    shiftedCombDecayExp n m c_m ρ κ θ =
      (m : ℝ) * (min θ (if m = 0 then 0 else c_m / (m : ℝ)) + max 0 (θ - 1 / 2)) +
        (min θ (min (2 * ρ - 1 - ((n - m - 1 : ℕ) : ℝ) * κ) (1 / 2)) + max 0 (θ - 1 / 2)) +
        ((n - m - 1 : ℕ) : ℝ) * min θ (ρ + κ) := by
  unfold shiftedCombDecayExp; rfl

private lemma min_concave_zero_half {a θ : ℝ} (ha : 0 ≤ a) (hθ0 : 0 ≤ θ) (hθh : θ ≤ 1 / 2) :
    (2 * θ) * min (1 / 2) a ≤ min θ a := by
  rw [le_min_iff]
  refine ⟨?_, ?_⟩
  · calc (2 * θ) * min (1 / 2) a ≤ (2 * θ) * (1 / 2) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      _ = θ := by ring
  · calc (2 * θ) * min (1 / 2) a ≤ 1 * a :=
          mul_le_mul (by linarith) (min_le_right _ _) (le_min (by norm_num) ha) zero_le_one
      _ = a := one_mul a

private lemma min_concave_half_one {a θ : ℝ} (hθh : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) :
    (2 - 2 * θ) * min (1 / 2) a + (2 * θ - 1) * min 1 a ≤ min θ a := by
  have ht0 : 0 ≤ 2 - 2 * θ := by linarith
  have ht1 : 0 ≤ 2 * θ - 1 := by linarith
  rw [le_min_iff]
  refine ⟨?_, ?_⟩
  · calc (2 - 2 * θ) * min (1 / 2) a + (2 * θ - 1) * min 1 a
        ≤ (2 - 2 * θ) * (1 / 2) + (2 * θ - 1) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ht0)
            (mul_le_mul_of_nonneg_left (min_le_left _ _) ht1)
      _ = θ := by ring
  · calc (2 - 2 * θ) * min (1 / 2) a + (2 * θ - 1) * min 1 a
        ≤ (2 - 2 * θ) * a + (2 * θ - 1) * a :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ht0)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) ht1)
      _ = a := by ring

/-- Exact breakpoint reduction for `shiftedCombDecayExp`: because the decay exponent is concave
on both $[0, 1/2]$ and $[1/2, 1]$ and vanishes at $\theta = 0$, the all-scales inequality
$\alpha' \theta \le \mathrm{shiftedCombDecayExp}(\theta)$ on $(0, 1]$ holds if and only if it
holds at the two critical points $\theta = 1/2$ and $\theta = 1$. -/
theorem shiftedCombDecayExp_ge_iff {n m : ℕ} {c_m ρ κ α' : ℝ}
    (hcm0 : 0 ≤ c_m) (hρ0 : 0 ≤ ρ + κ)
    (hp₁0 : 0 ≤ 2 * ρ - 1 - ((n - m - 1 : ℕ) : ℝ) * κ) :
    (∀ θ ∈ Set.Ioc (0 : ℝ) 1, α' * θ ≤ shiftedCombDecayExp n m c_m ρ κ θ) ↔
      α' * (1 / 2) ≤ shiftedCombDecayExp n m c_m ρ κ (1 / 2) ∧
      α' ≤ shiftedCombDecayExp n m c_m ρ κ 1 := by
  refine ⟨fun h ↦ ⟨h (1 / 2) ⟨by norm_num, by norm_num⟩,
    by simpa using h 1 ⟨by norm_num, le_rfl⟩⟩, fun ⟨hh, h1⟩ θ hθ ↦ ?_⟩
  simp only [shiftedCombDecayExp_def] at hh h1 ⊢
  set u : ℝ := if m = 0 then 0 else c_m / (m : ℝ)
  set p₁ : ℝ := min (2 * ρ - 1 - ((n - m - 1 : ℕ) : ℝ) * κ) (1 / 2)
  have hu0 : 0 ≤ u := by
    dsimp only [u]; split_ifs
    · exact le_rfl
    · exact div_nonneg hcm0 (Nat.cast_nonneg _)
  have hp₁ : 0 ≤ p₁ := le_min hp₁0 (by norm_num)
  rcases le_or_gt θ (1 / 2) with hle | hgt
  · have hm0 : max (0 : ℝ) (θ - 1 / 2) = 0 := max_eq_left (by linarith)
    have hmh : max (0 : ℝ) ((1 / 2 : ℝ) - 1 / 2) = 0 := by norm_num
    rw [hm0]; rw [hmh] at hh
    have hmu := min_concave_zero_half hu0 hθ.1.le hle
    have hmp := min_concave_zero_half hp₁ hθ.1.le hle
    have hmq := min_concave_zero_half hρ0 hθ.1.le hle
    have hcomb : (2 * θ) * ((m : ℝ) * min (1 / 2) u + min (1 / 2) p₁ +
        ((n - m - 1 : ℕ) : ℝ) * min (1 / 2) (ρ + κ)) ≤
        (m : ℝ) * min θ u + min θ p₁ + ((n - m - 1 : ℕ) : ℝ) * min θ (ρ + κ) := by
      have h1' : (2 * θ) * ((m : ℝ) * min (1 / 2) u) ≤ (m : ℝ) * min θ u := by
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hmu (Nat.cast_nonneg _)
      have h2' : (2 * θ) * (((n - m - 1 : ℕ) : ℝ) * min (1 / 2) (ρ + κ)) ≤
          ((n - m - 1 : ℕ) : ℝ) * min θ (ρ + κ) := by
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hmq (Nat.cast_nonneg _)
      linarith
    have _hα : α' * θ = (2 * θ) * (α' * (1 / 2)) := by ring
    have hmul : (2 * θ) * (α' * (1 / 2)) ≤ (2 * θ) * ((m : ℝ) * min (1 / 2) u + min (1 / 2) p₁ +
        ((n - m - 1 : ℕ) : ℝ) * min (1 / 2) (ρ + κ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith [hθ.1])
    linarith
  · have hmθ : max (0 : ℝ) (θ - 1 / 2) = θ - 1 / 2 := max_eq_right (by linarith)
    have hmh : max (0 : ℝ) ((1 / 2 : ℝ) - 1 / 2) = 0 := by norm_num
    have hm1 : max (0 : ℝ) ((1 : ℝ) - 1 / 2) = 1 / 2 := by norm_num
    rw [hmθ]; rw [hmh] at hh; rw [hm1] at h1
    have hmu := min_concave_half_one (a := u) hgt.le hθ.2
    have hmp := min_concave_half_one (a := p₁) hgt.le hθ.2
    have hmq := min_concave_half_one (a := ρ + κ) hgt.le hθ.2
    have h1' : (m : ℝ) * ((2 - 2 * θ) * min (1 / 2) u + (2 * θ - 1) * min 1 u) ≤
        (m : ℝ) * min θ u := mul_le_mul_of_nonneg_left hmu (Nat.cast_nonneg _)
    have h2' : ((n - m - 1 : ℕ) : ℝ) *
        ((2 - 2 * θ) * min (1 / 2) (ρ + κ) + (2 * θ - 1) * min 1 (ρ + κ)) ≤
        ((n - m - 1 : ℕ) : ℝ) * min θ (ρ + κ) :=
      mul_le_mul_of_nonneg_left hmq (Nat.cast_nonneg _)
    have _hlin : α' * θ = (2 - 2 * θ) * (α' * (1 / 2)) + (2 * θ - 1) * α' := by ring
    have hbd : (2 - 2 * θ) * (α' * (1 / 2)) + (2 * θ - 1) * α' ≤
        (2 - 2 * θ) * ((m : ℝ) * (min (1 / 2) u + 0) + (min (1 / 2) p₁ + 0) +
          ((n - m - 1 : ℕ) : ℝ) * min (1 / 2) (ρ + κ)) +
        (2 * θ - 1) * ((m : ℝ) * (min 1 u + 1 / 2) + (min 1 p₁ + 1 / 2) +
          ((n - m - 1 : ℕ) : ℝ) * min 1 (ρ + κ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hh (by linarith [hθ.2]))
        (mul_le_mul_of_nonneg_left h1 (by linarith))
    have _hcomb : (2 - 2 * θ) * ((m : ℝ) * (min (1 / 2) u + 0) + (min (1 / 2) p₁ + 0) +
          ((n - m - 1 : ℕ) : ℝ) * min (1 / 2) (ρ + κ)) +
        (2 * θ - 1) * ((m : ℝ) * (min 1 u + 1 / 2) + (min 1 p₁ + 1 / 2) +
          ((n - m - 1 : ℕ) : ℝ) * min 1 (ρ + κ)) ≤
        (m : ℝ) * (min θ u + (θ - 1 / 2)) + (min θ p₁ + (θ - 1 / 2)) +
          ((n - m - 1 : ℕ) : ℝ) * min θ (ρ + κ) := by
      have _hid : (2 - 2 * θ) * ((m : ℝ) * (min (1 / 2) u + 0) + (min (1 / 2) p₁ + 0) +
            ((n - m - 1 : ℕ) : ℝ) * min (1 / 2) (ρ + κ)) +
          (2 * θ - 1) * ((m : ℝ) * (min 1 u + 1 / 2) + (min 1 p₁ + 1 / 2) +
            ((n - m - 1 : ℕ) : ℝ) * min 1 (ρ + κ)) =
          (m : ℝ) * ((2 - 2 * θ) * min (1 / 2) u + (2 * θ - 1) * min 1 u) +
            (m : ℝ) * (θ - 1 / 2) +
            ((2 - 2 * θ) * min (1 / 2) p₁ + (2 * θ - 1) * min 1 p₁) + (θ - 1 / 2) +
            ((n - m - 1 : ℕ) : ℝ) *
              ((2 - 2 * θ) * min (1 / 2) (ρ + κ) + (2 * θ - 1) * min 1 (ρ + κ)) := by ring
      linarith
    linarith

/-! ### Section 2: Product Wave Packets in `PaperLib.DispersiveDivergence.DispersiveSobolevSpace` -/

/-- Construct a tensor-product frequency wave packet $f(\xi) = A \prod_{i=1}^n g_i(\xi_i)$ in
`PaperLib.DispersiveDivergence.DispersiveSobolevSpace n s` from bounded measurable one-dimensional
profiles supported in $[-R_{\mathrm{bd}}, R_{\mathrm{bd}}]$, yielding integrability, an explicit
$H^s$-norm upper bound, and exact Fubini factorization of the Schrödinger oscillatory integral. -/
theorem exists_product_wavePacket {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {A R_bd : ℝ} (hA : 0 ≤ A) (hRbd : 0 ≤ R_bd)
    (g : Fin n → ℝ → ℂ) (S_g : Fin n → Set ℝ)
    (hS_meas : ∀ i, MeasurableSet (S_g i))
    (hS_fin : ∀ i, volume (S_g i) < ⊤)
    (hS_sub : ∀ i, S_g i ⊆ Set.Icc (-R_bd) R_bd)
    (hg_meas : ∀ i, Measurable (g i))
    (hg_bd : ∀ i y, ‖g i y‖ ≤ 1)
    (hg_supp : ∀ i y, y ∉ S_g i → g i y = 0) :
    ∃ f : DispersiveSobolevSpace n s,
      Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      ‖f‖ ^ 2 ≤ ((2 * Real.pi) ^ n)⁻¹ * (1 + (n : ℝ) * R_bd ^ 2) ^ s * A ^ 2 *
        ∏ i : Fin n, (volume (S_g i)).toReal ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * f ξ =
        (A : ℂ) * ∏ i : Fin n,
          ∫ y : ℝ, Complex.exp (Complex.I * ((x i * y + t * y ^ 2 : ℝ) : ℂ)) * g i y := by
  let μ := dispersiveSobolevWeightMeasure n s
  let w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n)
  have hμ_eq : μ = volume.withDensity w := rfl
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp
      (((continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun ξ ↦ Or.inl (by positivity : (1 + ‖ξ‖ ^ 2 : ℝ) ≠ 0))).div_const _).measurable
  have hw_pos : ∀ ξ, 0 < w ξ := fun ξ ↦
    ENNReal.ofReal_pos.mpr
      (div_pos (Real.rpow_pos_of_pos (by positivity) s) (by positivity [Real.pi_pos]))
  let fFun : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ (A : ℂ) * ∏ i : Fin n, g i (ξ i)
  let box : Set (Fin n → ℝ) := Set.univ.pi S_g
  let boxE : Set (EuclideanSpace ℝ (Fin n)) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' box
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi hS_meas
  have hboxE_meas : MeasurableSet boxE :=
    hbox_meas.preimage (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable
  have hboxE_vol : volume boxE = ∏ i : Fin n, volume (S_g i) := by
    rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
      hbox_meas.nullMeasurableSet]
    change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) box = _
    exact Measure.pi_pi _ S_g
  have hboxE_fin : volume boxE < ⊤ := by
    rw [hboxE_vol]
    exact ENNReal.prod_lt_top fun i _ ↦ hS_fin i
  have hfFun_meas : Measurable fFun :=
    measurable_const.mul <| Finset.measurable_prod Finset.univ fun i _ ↦
      (hg_meas i).comp (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable
  have hfFun_bd : ∀ ξ, ‖fFun ξ‖ ≤ A := fun ξ ↦ by
    dsimp only [fFun]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA, norm_prod]
    have hprod_le : ∏ i : Fin n, ‖g i (ξ i)‖ ≤ 1 :=
      (Finset.prod_induction (p := fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1) _
        (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
          (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans (by norm_num)⟩)
        ⟨zero_le_one, le_rfl⟩ (fun i _ ↦ ⟨norm_nonneg _, hg_bd i (ξ i)⟩)).2
    exact mul_le_of_le_one_right hA hprod_le
  have hfFun_supp : ∀ ξ, ξ ∉ boxE → fFun ξ = 0 := fun ξ hξ ↦ by
    have hnot : ¬ ∀ i : Fin n, ξ i ∈ S_g i := by
      simpa [boxE, box, Set.mem_univ_pi] using hξ
    push Not at hnot
    rcases hnot with ⟨i, hi⟩
    dsimp only [fFun]
    rw [Finset.prod_eq_zero (i := i) (Finset.mem_univ i) (hg_supp i (ξ i) hi), mul_zero]
  have hfFun_int : Integrable fFun volume := by
    refine Integrable.mono' ((integrable_indicator_iff hboxE_meas).mpr
      (integrableOn_const hboxE_fin.ne (C := A))) hfFun_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ boxE
    · simp [hξ, hfFun_bd ξ]
    · simp [hξ, hfFun_supp ξ hξ]
  have hboxE_norm_sq : ∀ ξ ∈ boxE, ‖ξ‖ ^ 2 ≤ (n : ℝ) * R_bd ^ 2 := fun ξ hξ ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖ξ i‖ ^ 2
        ≤ ∑ _i : Fin n, R_bd ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi : ξ i ∈ Set.Icc (-R_bd) R_bd := hS_sub i (by simpa [boxE, box] using hξ i)
          have habs : |ξ i| ≤ R_bd := abs_le.mpr hi
          simpa [Real.norm_eq_abs] using sq_le_sq.mpr (by rwa [abs_of_nonneg hRbd])
      _ = (n : ℝ) * R_bd ^ 2 := by simp
  let C_bd : ℝ := ((2 * Real.pi) ^ n)⁻¹ * (1 + (n : ℝ) * R_bd ^ 2) ^ s * A ^ 2
  have hC_nn : 0 ≤ C_bd := by positivity [Real.pi_pos]
  have hlintegral_bound : ∫⁻ ξ, ‖fFun ξ‖ₑ ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (C_bd * ∏ i : Fin n, (volume (S_g i)).toReal) := by
    rw [hμ_eq, lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
      ((hfFun_meas.aestronglyMeasurable.eNorm).pow_const 2)]
    have hpt : ∀ ξ, w ξ * ‖fFun ξ‖ₑ ^ (2 : ℝ) ≤
        boxE.indicator (fun _ ↦ ENNReal.ofReal C_bd) ξ := fun ξ ↦ by
      by_cases hξ : ξ ∈ boxE
      · simp only [Set.indicator_of_mem hξ]
        have hf2 : ‖fFun ξ‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (A ^ 2) := by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
            (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hA]; exact hfFun_bd ξ))
        have hw_le : w ξ ≤ ENNReal.ofReal (((2 * Real.pi) ^ n)⁻¹ *
            (1 + (n : ℝ) * R_bd ^ 2) ^ s) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by linarith [hboxE_norm_sq ξ hξ]) hs)
            (by positivity [Real.pi_pos])
        calc w ξ * ‖fFun ξ‖ₑ ^ (2 : ℝ)
            ≤ ENNReal.ofReal (((2 * Real.pi) ^ n)⁻¹ * (1 + (n : ℝ) * R_bd ^ 2) ^ s) *
              ENNReal.ofReal (A ^ 2) := mul_le_mul' hw_le hf2
          _ = ENNReal.ofReal C_bd := by rw [← ENNReal.ofReal_mul (by positivity [Real.pi_pos])]
      · simp [hξ, hfFun_supp ξ hξ]
    calc ∫⁻ ξ, w ξ * ‖fFun ξ‖ₑ ^ (2 : ℝ) ∂volume
        ≤ ∫⁻ ξ, boxE.indicator (fun _ ↦ ENNReal.ofReal C_bd) ξ ∂volume := lintegral_mono hpt
      _ = ENNReal.ofReal C_bd * volume boxE := by
          rw [lintegral_indicator hboxE_meas, setLIntegral_const]
      _ = ENNReal.ofReal (C_bd * ∏ i : Fin n, (volume (S_g i)).toReal) := by
          rw [hboxE_vol, ENNReal.ofReal_mul hC_nn,
            ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
          congr 1
          exact Finset.prod_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal (hS_fin i).ne).symm
  have hfFun_meas_μ : AEStronglyMeasurable fFun μ :=
    hμ_eq ▸ hfFun_meas.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous volume w)
  have hf_mem : MemLp fFun 2 μ := by
    rw [memLp_iff,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hfFun_meas_μ]
    simp only [ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (hlintegral_bound.trans_lt ENNReal.ofReal_lt_top).ne
  let f : DispersiveSobolevSpace n s := hf_mem.toLp fFun
  have hf_ae_μ : (f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[μ] fFun := hf_mem.coeFn_toLp
  have hf_ae_vol : (f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fFun :=
    ((ae_withDensity_iff hw_meas).mp hf_ae_μ).mono fun ξ hξ ↦ hξ (hw_pos ξ).ne'
  refine ⟨f, hfFun_int.congr hf_ae_vol.symm, ?_, ?_⟩
  · have hlt : ∫⁻ ξ, ‖fFun ξ‖ₑ ^ (2 : ℝ) ∂μ < ⊤ :=
      hlintegral_bound.trans_lt ENNReal.ofReal_lt_top
    have hnorm_sq : ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ ξ, ‖fFun ξ‖ₑ ^ (2 : ℝ) ∂μ := by
      rw [show ‖f‖ ^ 2 = (eLpNorm f 2 μ).toReal ^ 2 by rw [Lp.norm_def],
        eLpNorm_congr_ae hf_ae_μ,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hfFun_meas_μ]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
        show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
        ENNReal.ofReal_toReal hlt.ne]
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn
      (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)), hnorm_sq]
    exact hlintegral_bound
  · intro x t
    have hae : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * f ξ)
        =ᵐ[volume] fun ξ ↦
        (A : ℂ) * ∏ i : Fin n,
          (Complex.exp (Complex.I * ((x i * ξ i + t * (ξ i) ^ 2 : ℝ) : ℂ)) * g i (ξ i)) :=
      hf_ae_vol.mono fun ξ hξ ↦ by
        dsimp only; rw [hξ]; dsimp only [fFun]
        have hphase : Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) =
            ∏ i : Fin n, Complex.exp (Complex.I * ((x i * ξ i + t * (ξ i) ^ 2 : ℝ) : ℂ)) := by
          rw [← Complex.exp_sum]; congr 1
          rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
          simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
            Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          push_cast; ring
        rw [hphase, mul_left_comm, ← Finset.prod_mul_distrib]
    rw [integral_congr_ae hae, integral_const_mul]
    congr 1
    have hmp := (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n,
        (Complex.exp (Complex.I * ((x i * ξ i + t * (ξ i) ^ 2 : ℝ) : ℂ)) * g i (ξ i)))
    rw [← hmp]
    exact MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun i (y : ℝ) ↦ Complex.exp (Complex.I * ((x i * y + t * y ^ 2 : ℝ) : ℂ)) * g i y)

/-! ### Section 3: 1D Oscillatory Lower Bounds and Discrete Counting Bounds -/

private lemma cos_ge_half_of_abs_le {φ : ℝ} (hφ : |φ| ≤ 1 / 2) : (1 / 2 : ℝ) ≤ Real.cos φ := by
  have hle : |φ| ≤ Real.pi / 3 := hφ.trans (by linarith [Real.pi_gt_three])
  calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
    _ ≤ Real.cos |φ| := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) hle
    _ = Real.cos φ := Real.cos_abs φ

/-- Coherent lower bound for a one-dimensional oscillatory integral on $(a, b]$: if
$|\varphi(y) - c_0| \le 1/2$ throughout $(a, b]$, then
$\bigl\|\int_a^b e^{i \varphi(y)}\, dy\bigr\| \ge (b - a) / 2$. -/
theorem norm_integral_exp_Ioc_ge {a b c₀ : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ) (hφ_bd : ∀ y ∈ Set.Ioc a b, |φ y - c₀| ≤ 1 / 2) :
    (b - a) / 2 ≤ ‖∫ y in Set.Ioc a b, Complex.exp (Complex.I * (φ y : ℂ))‖ := by
  let rot : ℂ := Complex.exp (-(Complex.I * (c₀ : ℂ)))
  have hrot_norm : ‖rot‖ = 1 := by
    dsimp only [rot]
    rw [show -(Complex.I * (c₀ : ℂ)) = ((-c₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hint_exp : IntegrableOn (fun y : ℝ ↦ Complex.exp (Complex.I * ((φ y - c₀ : ℝ) : ℂ)))
      (Set.Ioc a b) volume := by
    refine Integrable.mono'
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (C := (1 : ℝ)))
      ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
    · exact (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.measurable_ofReal.comp
          (hφ_meas.sub measurable_const)))).aestronglyMeasurable
    · rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hre : (b - a) / 2 ≤
      (∫ y in Set.Ioc a b, Complex.exp (Complex.I * ((φ y - c₀ : ℝ) : ℂ))).re := by
    have hre_comm : (∫ y in Set.Ioc a b, Complex.exp (Complex.I * ((φ y - c₀ : ℝ) : ℂ))).re =
        ∫ y in Set.Ioc a b, (Complex.exp (Complex.I * ((φ y - c₀ : ℝ) : ℂ))).re :=
      (Complex.reCLM.integral_comp_comm hint_exp).symm
    rw [hre_comm]
    have hconst : (b - a) / 2 = ∫ _y in Set.Ioc a b, (1 / 2 : ℝ) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]; ring
    rw [hconst]
    refine setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (Complex.reCLM.integrable_comp hint_exp) measurableSet_Ioc fun y hy ↦ ?_
    have hexp_re : (Complex.exp (Complex.I * ((φ y - c₀ : ℝ) : ℂ))).re = Real.cos (φ y - c₀) := by
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    rw [hexp_re]
    exact cos_ge_half_of_abs_le (hφ_bd y hy)
  have heq : rot * ∫ y in Set.Ioc a b, Complex.exp (Complex.I * (φ y : ℂ)) =
      ∫ y in Set.Ioc a b, Complex.exp (Complex.I * ((φ y - c₀ : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    dsimp only [rot]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc (b - a) / 2
      ≤ (∫ y in Set.Ioc a b, Complex.exp (Complex.I * ((φ y - c₀ : ℝ) : ℂ))).re := hre
    _ ≤ ‖∫ y in Set.Ioc a b, Complex.exp (Complex.I * ((φ y - c₀ : ℝ) : ℂ))‖ :=
        Complex.re_le_norm _
    _ = ‖rot * ∫ y in Set.Ioc a b, Complex.exp (Complex.I * (φ y : ℂ))‖ := by rw [heq]
    _ = ‖∫ y in Set.Ioc a b, Complex.exp (Complex.I * (φ y : ℂ))‖ := by
        rw [norm_mul, hrot_norm, one_mul]

private lemma integral_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun y ↦ ∑ i ∈ s, f i y) volume ∧
      ∫ y : ℝ, (∑ i ∈ s, f i y) = ∑ i ∈ s, ∫ y : ℝ, f i y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs, hint_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
      ext y; simp [Finset.sum_insert ha]
    refine ⟨hfun ▸ hfa.add hfs, ?_⟩
    simp only [Finset.sum_insert ha]
    rw [integral_add hfa hfs, hint_s]

/-- Coherent lower bound for a one-dimensional quadratic oscillatory integral against a sum of
$M$ interval indicators of width $\delta > 0$: if on every tooth $(a_k, a_k + \delta]$ the phase
$x y + t y^2$ agrees with $c_0 \pmod{2\pi}$ up to error $1/2$, then the integral has modulus at
least $M \delta / 2$. -/
theorem norm_integral_comb_ge {M : ℕ} {a : ℕ → ℝ} {δ c₀ x t : ℝ} (hδ : 0 < δ)
    (m_k : ℕ → ℤ)
    (hphase : ∀ k ∈ Finset.Icc 1 M, ∀ v ∈ Set.Ioc (0 : ℝ) δ,
      |(x * (a k + v) + t * (a k + v) ^ 2) - c₀ - (m_k k : ℝ) * (2 * Real.pi)| ≤ 1 / 2) :
    (M : ℝ) * δ / 2 ≤ ‖∫ y : ℝ,
      Complex.exp (Complex.I * ((x * y + t * y ^ 2 : ℝ) : ℂ)) *
        ∑ k ∈ Finset.Icc 1 M,
          (Set.Ioc (a k) (a k + δ)).indicator (fun _ ↦ (1 : ℂ)) y‖ := by
  let rot : ℂ := Complex.exp (-(Complex.I * (c₀ : ℂ)))
  have hrot_norm : ‖rot‖ = 1 := by
    dsimp only [rot]
    rw [show -(Complex.I * (c₀ : ℂ)) = ((-c₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let h_term : ℕ → ℝ → ℂ := fun k y ↦
    (Set.Ioc (a k) (a k + δ)).indicator
      (fun y ↦ Complex.exp (Complex.I * ((x * y + t * y ^ 2 - c₀ : ℝ) : ℂ))) y
  have hterm_int : ∀ k ∈ Finset.Icc 1 M, Integrable (h_term k) volume := fun k _ ↦ by
    refine (integrable_indicator_iff measurableSet_Ioc).mpr ?_
    refine Integrable.mono'
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (C := (1 : ℝ)))
      ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
    · exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (((continuous_const.mul continuous_id).add
          (continuous_const.mul (continuous_id.pow 2))).sub
            continuous_const)))).aestronglyMeasurable
    · rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hrot_eq : rot * (∫ y : ℝ, Complex.exp (Complex.I * ((x * y + t * y ^ 2 : ℝ) : ℂ)) *
        ∑ k ∈ Finset.Icc 1 M, (Set.Ioc (a k) (a k + δ)).indicator (fun _ ↦ (1 : ℂ)) y) =
      ∑ k ∈ Finset.Icc 1 M, ∫ y : ℝ, h_term k y := by
    rw [← integral_const_mul, ← (integral_finset_sum_complex _ _ hterm_int).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hy : y ∈ Set.Ioc (a k) (a k + δ)
    · simp only [h_term, Set.indicator_of_mem hy, mul_one, rot]
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    · simp [h_term, hy]
  have hterm_re : ∀ k ∈ Finset.Icc 1 M, δ / 2 ≤ (∫ y : ℝ, h_term k y).re := fun k hk ↦ by
    rw [show ∫ y : ℝ, h_term k y = ∫ y in Set.Ioc (a k) (a k + δ),
      Complex.exp (Complex.I * ((x * y + t * y ^ 2 - c₀ : ℝ) : ℂ)) from
        integral_indicator measurableSet_Ioc]
    have hint_on : IntegrableOn
        (fun y ↦ Complex.exp (Complex.I * ((x * y + t * y ^ 2 - c₀ : ℝ) : ℂ)))
        (Set.Ioc (a k) (a k + δ)) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mp (hterm_int k hk)
    have hre_comm : (∫ y in Set.Ioc (a k) (a k + δ),
          Complex.exp (Complex.I * ((x * y + t * y ^ 2 - c₀ : ℝ) : ℂ))).re =
        ∫ y in Set.Ioc (a k) (a k + δ),
          (Complex.exp (Complex.I * ((x * y + t * y ^ 2 - c₀ : ℝ) : ℂ))).re :=
      (Complex.reCLM.integral_comp_comm hint_on).symm
    rw [hre_comm]
    have hconst : δ / 2 = ∫ _y in Set.Ioc (a k) (a k + δ), (1 / 2 : ℝ) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, add_sub_cancel_left,
        ENNReal.toReal_ofReal hδ.le, smul_eq_mul]; ring
    rw [hconst]
    refine setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (Complex.reCLM.integrable_comp hint_on) measurableSet_Ioc fun y hy ↦ ?_
    have hv : y - a k ∈ Set.Ioc (0 : ℝ) δ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hph := hphase k hk (y - a k) hv
    rw [add_sub_cancel] at hph
    have hexp_re : (Complex.exp (Complex.I * ((x * y + t * y ^ 2 - c₀ : ℝ) : ℂ))).re =
        Real.cos (x * y + t * y ^ 2 - c₀ - (m_k k : ℝ) * (2 * Real.pi)) := by
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      conv_lhs =>
        rw [show x * y + t * y ^ 2 - c₀ =
          (x * y + t * y ^ 2 - c₀ - (m_k k : ℝ) * (2 * Real.pi)) +
            (m_k k : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_add_int_mul_two_pi _ _
    rw [hexp_re]
    exact cos_ge_half_of_abs_le hph
  have hsum_re : (M : ℝ) * δ / 2 ≤ (∑ k ∈ Finset.Icc 1 M, ∫ y : ℝ, h_term k y).re := by
    rw [Complex.re_sum]
    calc (M : ℝ) * δ / 2 = ∑ _k ∈ Finset.Icc 1 M, δ / 2 := by
          simp [Nat.card_Icc]; ring
      _ ≤ ∑ k ∈ Finset.Icc 1 M, (∫ y : ℝ, h_term k y).re := Finset.sum_le_sum hterm_re
  calc (M : ℝ) * δ / 2
      ≤ (∑ k ∈ Finset.Icc 1 M, ∫ y : ℝ, h_term k y).re := hsum_re
    _ ≤ ‖∑ k ∈ Finset.Icc 1 M, ∫ y : ℝ, h_term k y‖ := Complex.re_le_norm _
    _ = ‖rot * ∫ y : ℝ, Complex.exp (Complex.I * ((x * y + t * y ^ 2 : ℝ) : ℂ)) *
          ∑ k ∈ Finset.Icc 1 M, (Set.Ioc (a k) (a k + δ)).indicator (fun _ ↦ (1 : ℂ)) y‖ := by
        rw [hrot_eq]
    _ = _ := by rw [norm_mul, hrot_norm, one_mul]

/-- A finite $\Delta$-separated real-valued family places at most $1 + 2 L / \Delta$ points in
any closed interval $[z - L, z + L]$. -/
theorem card_separated_in_Icc_le {α : Type*} [Fintype α]
    (f : α → ℝ) {Δ z L : ℝ} (hΔ : 0 < Δ) (hL : 0 ≤ L)
    (hsep : ∀ a₁ a₂ : α, a₁ ≠ a₂ → Δ ≤ |f a₁ - f a₂|) :
    ((@Finset.filter α (fun a ↦ |f a - z| ≤ L) (Classical.decPred _) Finset.univ).card : ℝ) ≤
      1 + 2 * L / Δ := by
  classical
  let S := @Finset.filter α (fun a ↦ |f a - z| ≤ L) (Classical.decPred _) Finset.univ
  let N : ℕ := Nat.floor (2 * L / Δ) + 1
  let idx : α → ℕ := fun a ↦ Nat.floor ((f a - (z - L)) / Δ)
  have hmap : ∀ a ∈ S, idx a ∈ Finset.range N := fun a ha ↦ by
    have hfz : |f a - z| ≤ L := (Finset.mem_filter.mp ha).2
    have hle : f a - (z - L) ≤ 2 * L := by linarith [(abs_le.mp hfz).2]
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hle hΔ.le))
  have hinj : Set.InjOn idx S := fun a₁ ha₁ a₂ ha₂ heq ↦ by
    by_contra hne
    have h1 := abs_le.mp (Finset.mem_filter.mp ha₁).2
    have h2 := abs_le.mp (Finset.mem_filter.mp ha₂).2
    have hnn1 : 0 ≤ (f a₁ - (z - L)) / Δ := div_nonneg (by linarith [h1.1]) hΔ.le
    have hnn2 : 0 ≤ (f a₂ - (z - L)) / Δ := div_nonneg (by linarith [h2.1]) hΔ.le
    have hf1_lo : (idx a₁ : ℝ) ≤ (f a₁ - (z - L)) / Δ := Nat.floor_le hnn1
    have hf1_hi : (f a₁ - (z - L)) / Δ < (idx a₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hf2_lo : (idx a₂ : ℝ) ≤ (f a₂ - (z - L)) / Δ := Nat.floor_le hnn2
    have hf2_hi : (f a₂ - (z - L)) / Δ < (idx a₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiff : |(f a₁ - (z - L)) / Δ - (f a₂ - (z - L)) / Δ| < 1 := by
      rw [heq] at hf1_lo hf1_hi
      rw [abs_lt]; constructor <;> linarith
    have hsep' : 1 ≤ |(f a₁ - (z - L)) / Δ - (f a₂ - (z - L)) / Δ| := by
      rw [show (f a₁ - (z - L)) / Δ - (f a₂ - (z - L)) / Δ = (f a₁ - f a₂) / Δ by ring,
        abs_div, abs_of_pos hΔ, one_le_div hΔ]
      exact hsep a₁ a₂ hne
    linarith
  have hcard_le : S.card ≤ N := by
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn idx hmap hinj
  calc (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard_le
    _ = (Nat.floor (2 * L / Δ) : ℝ) + 1 := by push_cast [N]; rfl
    _ ≤ 2 * L / Δ + 1 :=
        add_le_add (Nat.floor_le (div_nonneg (by linarith : 0 ≤ 2 * L) hΔ.le)) le_rfl
    _ = 1 + 2 * L / Δ := by ring

/-- Two-scale counting bound for a nested family $c(a, b) = y(a) + \text{offset}(a, b)$ with
coarse separation $\Delta_a$, offset bound $w$, and fine separation $\Delta_b$ within each
coarse cluster. -/
theorem card_twoScale_in_Icc_le {α β : Type*} [Fintype α] [Fintype β]
    (y : α → ℝ) (c : α → β → ℝ) {Δ_a Δ_b w z L : ℝ}
    (hΔa : 0 < Δ_a) (hΔb : 0 < Δ_b) (hw : 0 ≤ w) (hL : 0 ≤ L)
    (hoff : ∀ a b, |c a b - y a| ≤ w)
    (hsep_a : ∀ a₁ a₂ : α, a₁ ≠ a₂ → Δ_a ≤ |y a₁ - y a₂|)
    (hsep_b : ∀ (a : α) (b₁ b₂ : β), b₁ ≠ b₂ → Δ_b ≤ |c a b₁ - c a b₂|) :
    ((@Finset.filter (α × β) (fun p ↦ |c p.1 p.2 - z| ≤ L)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤
      min (Fintype.card α : ℝ) (1 + 2 * (L + w) / Δ_a) *
        min (Fintype.card β : ℝ) (1 + 2 * L / Δ_b) := by
  classical
  let S := @Finset.filter (α × β) (fun p ↦ |c p.1 p.2 - z| ≤ L)
    (Classical.decPred _) Finset.univ
  let Sa := @Finset.filter α (fun a ↦ |y a - z| ≤ L + w) (Classical.decPred _) Finset.univ
  let Sb : α → Finset β := fun a ↦
    @Finset.filter β (fun b ↦ |c a b - z| ≤ L) (Classical.decPred _) Finset.univ
  have hsub : S.card ≤ (Sa.sigma Sb).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ ⟨p.1, p.2⟩) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; simpa using h)
    have hcz : |c p.1 p.2 - z| ≤ L := (Finset.mem_filter.mp hp).2
    have hyz : |y p.1 - z| ≤ L + w := by
      have htri := abs_sub_le (y p.1) (c p.1 p.2) z
      rw [abs_sub_comm (y p.1) (c p.1 p.2)] at htri
      linarith [hoff p.1 p.2]
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcz⟩⟩
  have hSa_bd : (Sa.card : ℝ) ≤ min (Fintype.card α : ℝ) (1 + 2 * (L + w) / Δ_a) :=
    le_min (by exact_mod_cast Sa.card_le_univ)
      (card_separated_in_Icc_le y hΔa (add_nonneg hL hw) hsep_a)
  have hSb_bd : ∀ a : α, ((Sb a).card : ℝ) ≤ min (Fintype.card β : ℝ) (1 + 2 * L / Δ_b) :=
    fun a ↦ le_min (by exact_mod_cast (Sb a).card_le_univ)
      (card_separated_in_Icc_le (c a) hΔb hL (hsep_b a))
  have hcard_sigma : ((Sa.sigma Sb).card : ℝ) = ∑ a ∈ Sa, ((Sb a).card : ℝ) := by
    rw [Finset.card_sigma]; push_cast; rfl
  have hmin_nn : 0 ≤ min (Fintype.card β : ℝ) (1 + 2 * L / Δ_b) :=
    le_min (Nat.cast_nonneg _) (by positivity)
  calc (S.card : ℝ) ≤ ((Sa.sigma Sb).card : ℝ) := by exact_mod_cast hsub
    _ = ∑ a ∈ Sa, ((Sb a).card : ℝ) := hcard_sigma
    _ ≤ ∑ _a ∈ Sa, min (Fintype.card β : ℝ) (1 + 2 * L / Δ_b) :=
        Finset.sum_le_sum fun a _ ↦ hSb_bd a
    _ = (Sa.card : ℝ) * min (Fintype.card β : ℝ) (1 + 2 * L / Δ_b) := by simp
    _ ≤ min (Fintype.card α : ℝ) (1 + 2 * (L + w) / Δ_a) *
          min (Fintype.card β : ℝ) (1 + 2 * L / Δ_b) :=
        mul_le_mul_of_nonneg_right hSa_bd hmin_nn

/-- Strict upper bound for a base-$S$ digit expansion of length $k$. -/
theorem baseS_sum_lt {S k : ℕ} (b : Fin k → Fin S) :
    ∑ r : Fin k, (b r).1 * S ^ r.1 < S ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlt := ih (fun r ↦ b r.castSucc)
    have hlast : (b (Fin.last k)).1 + 1 ≤ S := (b (Fin.last k)).2
    have h1 : (b (Fin.last k)).1 * S ^ k + S ^ k ≤ S ^ (k + 1) := by
      calc (b (Fin.last k)).1 * S ^ k + S ^ k
          = ((b (Fin.last k)).1 + 1) * S ^ k := by ring
        _ ≤ S * S ^ k := Nat.mul_le_mul_right _ hlast
        _ = S ^ (k + 1) := by ring
    omega

/-- Monotonicity of finite products of nonnegative real functions. -/
theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (hfa.trans hga)

/-! ### Section 4: Coordinate Partition and Base-$S$ Digit Separation -/

/-- Coordinate partition $\mathrm{Fin}\, m \oplus \mathrm{Unit} \oplus \mathrm{Fin}(n - m - 1)
\simeq \mathrm{Fin}\, n$ for $m + 2 \le n$. -/
@[expose] def shiftedCombSplitEquiv {n m : ℕ} (hmn : m + 2 ≤ n) :
    Fin m ⊕ Unit ⊕ Fin (n - m - 1) ≃ Fin n where
  toFun
    | Sum.inl l => ⟨l.1, by omega⟩
    | Sum.inr (Sum.inl ()) => ⟨m, by omega⟩
    | Sum.inr (Sum.inr j) => ⟨m + 1 + j.1, by omega⟩
  invFun i :=
    if h1 : i.1 < m then Sum.inl ⟨i.1, h1⟩
    else if _h2 : i.1 = m then Sum.inr (Sum.inl ())
    else Sum.inr (Sum.inr ⟨i.1 - m - 1, by omega⟩)
  left_inv x := by
    rcases x with l | ⟨⟩ | j
    · simp [l.2]
    · simp
    · have h1 : ¬ m + 1 + j.1 < m := by omega
      have h2 : ¬ m + 1 + j.1 = m := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 2; ext; simp only; omega
  right_inv i := by
    by_cases h1 : i.1 < m
    · simp [h1]
    · by_cases h2 : i.1 = m
      · ext; simp [h2]
      · ext; simp only [h1, h2, ↓reduceDIte]; omega

/-- Separation bound for base-$S$ shifted comb digits $(q, b) \in \mathrm{Fin}\, Q \times
\mathrm{Fin}\, S$ at a fixed prefix shift $c_{\mathrm{pre}}$. -/
theorem comb_digit_sep {S Q : ℕ} {D₀ c_pre : ℝ} (hS : 1 ≤ S) (hD₀ : 0 < D₀)
    {q₁ q₂ : Fin Q} {b₁ b₂ : Fin S} (hne : (q₁, b₁) ≠ (q₂, b₂)) :
    2 * Real.pi / ((S : ℝ) * D₀) ≤
      |(2 * Real.pi / D₀) * ((q₁.1 : ℝ) - (c_pre + (b₁.1 : ℝ) / (S : ℝ))) -
        (2 * Real.pi / D₀) * ((q₂.1 : ℝ) - (c_pre + (b₂.1 : ℝ) / (S : ℝ)))| := by
  have hSp : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have heq : (2 * Real.pi / D₀) * ((q₁.1 : ℝ) - (c_pre + (b₁.1 : ℝ) / (S : ℝ))) -
      (2 * Real.pi / D₀) * ((q₂.1 : ℝ) - (c_pre + (b₂.1 : ℝ) / (S : ℝ))) =
      (2 * Real.pi / ((S : ℝ) * D₀)) *
        ((((S : ℤ) * (q₁.1 : ℤ) - (b₁.1 : ℤ)) - ((S : ℤ) * (q₂.1 : ℤ) - (b₂.1 : ℤ)) : ℤ) : ℝ) := by
    push_cast; field_simp [hSp.ne', hD₀.ne']; ring
  have hint_ne : ((S : ℤ) * (q₁.1 : ℤ) - (b₁.1 : ℤ)) - ((S : ℤ) * (q₂.1 : ℤ) - (b₂.1 : ℤ)) ≠ 0 := by
    intro h0
    have hb1 : (b₁.1 : ℤ) < (S : ℤ) := by exact_mod_cast b₁.2
    have hb2 : (b₂.1 : ℤ) < (S : ℤ) := by exact_mod_cast b₂.2
    have hSz : (0 : ℤ) < (S : ℤ) := by exact_mod_cast hS
    have hqeq : (q₁.1 : ℤ) = (q₂.1 : ℤ) := by
      by_contra hqne
      have habs : (1 : ℤ) ≤ |(q₁.1 : ℤ) - (q₂.1 : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hqne)
      have hmul : (S : ℤ) * ((q₁.1 : ℤ) - (q₂.1 : ℤ)) = (b₁.1 : ℤ) - (b₂.1 : ℤ) := by linarith
      have hlt : |(b₁.1 : ℤ) - (b₂.1 : ℤ)| < (S : ℤ) := by rw [abs_lt]; constructor <;> omega
      have hge : (S : ℤ) ≤ |(S : ℤ) * ((q₁.1 : ℤ) - (q₂.1 : ℤ))| := by
        rw [abs_mul, abs_of_nonneg hSz.le]
        exact le_mul_of_one_le_right hSz.le habs
      rw [hmul] at hge; linarith
    have hbeq : (b₁.1 : ℤ) = (b₂.1 : ℤ) := by rw [hqeq] at h0; linarith
    exact hne (Prod.ext (Fin.ext (by exact_mod_cast hqeq)) (Fin.ext (by exact_mod_cast hbeq)))
  have h1 : (1 : ℝ) ≤ |((((S : ℤ) * (q₁.1 : ℤ) - (b₁.1 : ℤ)) -
      ((S : ℤ) * (q₂.1 : ℤ) - (b₂.1 : ℤ)) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hint_ne
  rw [heq, abs_mul, abs_of_pos (div_pos (by positivity [Real.pi_pos]) (mul_pos hSp hD₀))]
  exact le_mul_of_one_le_right (by positivity [Real.pi_pos, hSp, hD₀]) h1

end

end

end PaperLib.DispersiveDivergence

