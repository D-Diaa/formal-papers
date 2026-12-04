module

public import PaperLib.NumberTheory.Analytic.GaussCircle.JacobiTwoSquares
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
import TauCeti.NumberTheory.Zsqrtd.GaussianInt

/-!
# Gauss's Lattice-Square Area Bounds, Circle Asymptotics, and Quotient Cardinality

Geometric lattice-square tiling bounds for the Gauss circle problem in $\mathbb{C}$, explicit
$O(r)$ error estimates, asymptotic equivalences $N(r) \sim \pi r^2$ and
$\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le x\} \sim \pi x$, scaled norm-annulus asymptotics,
and exact residue-ring cardinality $\#(\mathbb{Z}[i] / (z)) = \mathrm{Nm}(z)$ for nonzero
$z \in \mathbb{Z}[i]$.

## Main declarations

- `PaperLib.GaussianInt.gaussCircleCount_le_pi_mul_add_sqrt_two_sq`: upper area bound
  $N(r) \le \pi (r + \sqrt{2})^2$ for $0 \le r$.
- `PaperLib.GaussianInt.pi_mul_sub_sqrt_two_sq_le_gaussCircleCount`: lower area bound
  $\pi (r - \sqrt{2})^2 \le N(r)$ for $\sqrt{2} \le r$.
- `PaperLib.GaussianInt.abs_gaussCircleCount_sub_pi_mul_sq_le`: explicit error bound
  $|N(r) - \pi r^2| \le 2\pi\sqrt{2}\,r + 2\pi$ for all $0 \le r$.
- `PaperLib.GaussianInt.gaussCircleCount_sub_pi_mul_sq_isBigO`: big-$O$ error bound
  $N(r) - \pi r^2 = O(r)$ as $r \to \infty$.
- `PaperLib.GaussianInt.gaussCircleCount_isEquivalent`: **Gauss Circle Asymptotic**
  $N(r) \sim \pi r^2$ as $r \to \infty$.
- `PaperLib.GaussianInt.abs_card_normBallFinset_sub_pi_mul_le`,
  `PaperLib.GaussianInt.card_normBallFinset_isEquivalent`: norm-ball error bound
  $|\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le x\} - \pi x| \le 2\pi\sqrt{2}\sqrt{x} + 2\pi$
  and asymptotic $\sim \pi x$ as $x \to \infty$.
- `PaperLib.GaussianInt.card_normBallFinset_scaled_sub_isEquivalent`,
  `PaperLib.GaussianInt.card_normIocFinset_scaled_isEquivalent`: asymptotic equivalence
  $\#\{s \in \mathbb{Z}[i] \mid m_{\min} \le \mathrm{Nm}(s) < m_{\max}/4\} \sim
  \pi (m_{\max}/4 - m_{\min})$ as $m_{\max} \to \infty$.
- `PaperLib.GaussianInt.natCard_quotient_span_singleton`,
  `PaperLib.GaussianInt.finite_quotient_span_singleton`:
  $\mathrm{Nat.card}(\mathbb{Z}[i] / (z)) = |\mathrm{Nm}(z)|$ and finiteness of
  $\mathbb{Z}[i] / (z)$ for $z \ne 0$.

## References

- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, Oxford, 2008. DOI `10.1093/oso/9780199219858.001.0001`.
- E. Grosswald, *Representations of Integers as Sums of Squares*, Springer, New York, 1985.
  DOI `10.1007/978-1-4613-8566-0`.
-/

public section

namespace PaperLib.GaussianInt

open MeasureTheory Zsqrtd _root_.GaussianInt
open scoped Asymptotics ENNReal

/-! ### Half-open unit square lattice tiling of $\mathbb{C}$ -/

section LatticeTiling

/-- The half-open unit square
$Q_z = [\mathrm{Re}(z), \mathrm{Re}(z) + 1) \times [\mathrm{Im}(z), \mathrm{Im}(z) + 1)
\subseteq \mathbb{C}$ anchored at $z \in \mathbb{Z}[i]$. -/
private def unitSquare (z : GaussianInt) : Set ℂ :=
  Set.Ico (z.re : ℝ) ((z.re : ℝ) + 1) ×ℂ Set.Ico (z.im : ℝ) ((z.im : ℝ) + 1)

private lemma mem_unitSquare_iff_sub {z : GaussianInt} {w : ℂ} :
    w ∈ unitSquare z ↔ w - (z : ℂ) ∈ Set.Ico (0 : ℝ) 1 ×ℂ Set.Ico (0 : ℝ) 1 := by
  simp only [unitSquare, Complex.mem_reProdIm, Set.mem_Ico, Complex.sub_re, Complex.sub_im,
    ← intCast_re, ← intCast_im]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦
      ⟨⟨by linarith [h1], by linarith [h2]⟩, by linarith [h3], by linarith [h4]⟩,
    fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦
      ⟨⟨by linarith [h1], by linarith [h2]⟩, by linarith [h3], by linarith [h4]⟩⟩

private lemma mem_unitSquare_iff_floor {z : GaussianInt} {w : ℂ} :
    w ∈ unitSquare z ↔ ⌊w.re⌋ = z.re ∧ ⌊w.im⌋ = z.im := by
  simp only [unitSquare, Complex.mem_reProdIm, Set.mem_Ico, Int.floor_eq_iff]

private lemma pairwiseDisjoint_unitSquare (S : Set GaussianInt) :
    S.PairwiseDisjoint unitSquare := by
  intro z₁ _ z₂ _ hne
  refine Set.disjoint_left.mpr fun w hw1 hw2 ↦ hne ?_
  rw [mem_unitSquare_iff_floor] at hw1 hw2
  exact Zsqrtd.ext (hw1.1.symm.trans hw2.1) (hw1.2.symm.trans hw2.2)

private lemma measurableSet_unitSquare (z : GaussianInt) : MeasurableSet (unitSquare z) := by
  have hpre : unitSquare z = Complex.measurableEquivRealProd ⁻¹'
      (Set.Ico (z.re : ℝ) ((z.re : ℝ) + 1) ×ˢ Set.Ico (z.im : ℝ) ((z.im : ℝ) + 1)) := by
    ext w; simp [unitSquare, Complex.mem_reProdIm]
  rw [hpre]
  exact (measurableSet_Ico.prod measurableSet_Ico).preimage
    Complex.measurableEquivRealProd.measurable

private lemma volume_unitSquare (z : GaussianInt) : volume (unitSquare z) = 1 := by
  have hpre : unitSquare z = Complex.measurableEquivRealProd ⁻¹'
      (Set.Ico (z.re : ℝ) ((z.re : ℝ) + 1) ×ˢ Set.Ico (z.im : ℝ) ((z.im : ℝ) + 1)) := by
    ext w; simp [unitSquare, Complex.mem_reProdIm]
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    add_sub_cancel_left, add_sub_cancel_left, ENNReal.ofReal_one, one_mul]

private lemma volume_biUnion_unitSquare (F : Finset GaussianInt) :
    volume (⋃ z ∈ F, unitSquare z) = (F.card : ℝ≥0∞) := by
  rw [measure_biUnion_finset (pairwiseDisjoint_unitSquare ↑F)
    (fun z _ ↦ measurableSet_unitSquare z)]
  simp [volume_unitSquare]

private lemma norm_sub_le_sqrt_two_of_mem_unitSquare {z : GaussianInt} {w : ℂ}
    (hw : w ∈ unitSquare z) : ‖w - (z : ℂ)‖ ≤ Real.sqrt 2 := by
  rw [mem_unitSquare_iff_sub] at hw
  simp only [Complex.mem_reProdIm, Set.mem_Ico] at hw
  have hre_sq : (w - (z : ℂ)).re ^ 2 ≤ 1 := by nlinarith [hw.1.1, hw.1.2]
  have him_sq : (w - (z : ℂ)).im ^ 2 ≤ 1 := by nlinarith [hw.2.1, hw.2.2]
  have hsq : ‖w - (z : ℂ)‖ ^ 2 ≤ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma volume_closedBall_zero_of_nonneg {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : ℂ) R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [Complex.volume_closedBall, mul_comm, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), NNReal.coe_real_pi]

/-! ### Gauss's lattice-square area bounds -/

/-- **Gauss's Upper Area Bound**: for every $r \ge 0$,
$$N(r) \le \pi (r + \sqrt{2})^2.$$ -/
theorem gaussCircleCount_le_pi_mul_add_sqrt_two_sq {r : ℝ} (hr : 0 ≤ r) :
    (gaussCircleCount r : ℝ) ≤ Real.pi * (r + Real.sqrt 2) ^ 2 := by
  rw [gaussCircleCount_of_nonneg hr]
  have hsub : (⋃ z ∈ normBallFinset (r ^ 2), unitSquare z) ⊆
      Metric.closedBall (0 : ℂ) (r + Real.sqrt 2) := by
    intro w hw
    simp only [Set.mem_iUnion, exists_prop] at hw
    obtain ⟨z, hz, hwz⟩ := hw
    rw [mem_normBallFinset, norm_eq_norm_sq] at hz
    have hzn : ‖(z : ℂ)‖ ≤ r := by
      have h1 : 0 ≤ ‖(z : ℂ)‖ := _root_.norm_nonneg _
      nlinarith [h1]
    have hw_sub := norm_sub_le_sqrt_two_of_mem_unitSquare hwz
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖w‖ = ‖(z : ℂ) + (w - (z : ℂ))‖ := by ring_nf
      _ ≤ ‖(z : ℂ)‖ + ‖w - (z : ℂ)‖ := norm_add_le _ _
      _ ≤ r + Real.sqrt 2 := add_le_add hzn hw_sub
  have hvol : volume (⋃ z ∈ normBallFinset (r ^ 2), unitSquare z) ≤
      volume (Metric.closedBall (0 : ℂ) (r + Real.sqrt 2)) := measure_mono hsub
  rw [volume_biUnion_unitSquare,
    volume_closedBall_zero_of_nonneg (add_nonneg hr (Real.sqrt_nonneg 2))] at hvol
  have hnn : 0 ≤ Real.pi * (r + Real.sqrt 2) ^ 2 := by positivity
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hnn] at hvol
  exact hvol

/-- **Gauss's Lower Area Bound**: for every $r \ge \sqrt{2}$,
$$\pi (r - \sqrt{2})^2 \le N(r).$$ -/
theorem pi_mul_sub_sqrt_two_sq_le_gaussCircleCount {r : ℝ} (hr : Real.sqrt 2 ≤ r) :
    Real.pi * (r - Real.sqrt 2) ^ 2 ≤ (gaussCircleCount r : ℝ) := by
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg 2).trans hr
  rw [gaussCircleCount_of_nonneg hr0]
  have hsub : Metric.closedBall (0 : ℂ) (r - Real.sqrt 2) ⊆
      (⋃ z ∈ normBallFinset (r ^ 2), unitSquare z) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    obtain ⟨z, hz⟩ := exists_sub_mem_reProdIm_Ico w
    have hwz : w ∈ unitSquare z := mem_unitSquare_iff_sub.mpr hz
    have hw_sub := norm_sub_le_sqrt_two_of_mem_unitSquare hwz
    have hzn : ‖(z : ℂ)‖ ≤ r := by
      calc ‖(z : ℂ)‖ = ‖w - (w - (z : ℂ))‖ := by ring_nf
        _ ≤ ‖w‖ + ‖w - (z : ℂ)‖ := norm_sub_le _ _
        _ ≤ (r - Real.sqrt 2) + Real.sqrt 2 := add_le_add hw hw_sub
        _ = r := sub_add_cancel r (Real.sqrt 2)
    have hz_mem : z ∈ normBallFinset (r ^ 2) := by
      rw [mem_normBallFinset, norm_eq_norm_sq]
      exact pow_le_pow_left₀ (_root_.norm_nonneg _) hzn 2
    exact Set.mem_biUnion hz_mem hwz
  have hvol : volume (Metric.closedBall (0 : ℂ) (r - Real.sqrt 2)) ≤
      volume (⋃ z ∈ normBallFinset (r ^ 2), unitSquare z) := measure_mono hsub
  rw [volume_biUnion_unitSquare,
    volume_closedBall_zero_of_nonneg (sub_nonneg.mpr hr),
    ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at hvol
  exact hvol

/-- **Explicit Gauss Circle Error Bound**: for every $r \ge 0$,
$$|N(r) - \pi r^2| \le 2\pi\sqrt{2}\,r + 2\pi.$$ -/
theorem abs_gaussCircleCount_sub_pi_mul_sq_le {r : ℝ} (hr : 0 ≤ r) :
    |(gaussCircleCount r : ℝ) - Real.pi * r ^ 2| ≤
      2 * Real.pi * Real.sqrt 2 * r + 2 * Real.pi := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hup := gaussCircleCount_le_pi_mul_add_sqrt_two_sq hr
  have hright : (gaussCircleCount r : ℝ) - Real.pi * r ^ 2 ≤
      2 * Real.pi * Real.sqrt 2 * r + 2 * Real.pi := by
    calc (gaussCircleCount r : ℝ) - Real.pi * r ^ 2
        ≤ Real.pi * (r + Real.sqrt 2) ^ 2 - Real.pi * r ^ 2 := by linarith
      _ = 2 * Real.pi * Real.sqrt 2 * r + Real.pi * Real.sqrt 2 ^ 2 := by ring
      _ = 2 * Real.pi * Real.sqrt 2 * r + 2 * Real.pi := by rw [hsq2]; ring
  have hleft : -(2 * Real.pi * Real.sqrt 2 * r + 2 * Real.pi) ≤
      (gaussCircleCount r : ℝ) - Real.pi * r ^ 2 := by
    rcases le_or_gt (Real.sqrt 2) r with hge | hlt
    · have hlow := pi_mul_sub_sqrt_two_sq_le_gaussCircleCount hge
      have hexpand : Real.pi * (r - Real.sqrt 2) ^ 2 - Real.pi * r ^ 2 =
          -2 * Real.pi * Real.sqrt 2 * r + 2 * Real.pi := by
        calc Real.pi * (r - Real.sqrt 2) ^ 2 - Real.pi * r ^ 2
            = -2 * Real.pi * Real.sqrt 2 * r + Real.pi * Real.sqrt 2 ^ 2 := by ring
          _ = -2 * Real.pi * Real.sqrt 2 * r + 2 * Real.pi := by rw [hsq2]; ring
      linarith [Real.pi_pos]
    · have hlt_sq : r ^ 2 < 2 := by
        calc r ^ 2 < Real.sqrt 2 ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hr,
            abs_of_nonneg (Real.sqrt_nonneg 2)])
          _ = 2 := hsq2
      have hpi_nonneg : 0 ≤ Real.pi := Real.pi_nonneg
      have hterm_nonneg : 0 ≤ 2 * Real.pi * Real.sqrt 2 * r := by positivity
      have _hcount_nonneg : (0 : ℝ) ≤ (gaussCircleCount r : ℝ) := Nat.cast_nonneg _
      nlinarith
  exact abs_le.mpr ⟨hleft, hright⟩

end LatticeTiling

/-! ### Big-$O$ error bound and Gauss circle asymptotics -/

/-- **Gauss's Circle Error Estimate**: $N(r) - \pi r^2 = O(r)$ as $r \to \infty$. -/
theorem gaussCircleCount_sub_pi_mul_sq_isBigO :
    (fun r : ℝ ↦ (gaussCircleCount r : ℝ) - Real.pi * r ^ 2) =O[Filter.atTop] id := by
  refine Asymptotics.IsBigO.of_bound (2 * Real.pi * Real.sqrt 2 + 2 * Real.pi) ?_
  refine (Filter.eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ ?_
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  rw [Real.norm_eq_abs, id_eq, Real.norm_eq_abs, abs_of_nonneg hr0]
  calc |(gaussCircleCount r : ℝ) - Real.pi * r ^ 2|
      ≤ 2 * Real.pi * Real.sqrt 2 * r + 2 * Real.pi :=
        abs_gaussCircleCount_sub_pi_mul_sq_le hr0
    _ ≤ 2 * Real.pi * Real.sqrt 2 * r + 2 * Real.pi * r := by
        nlinarith [Real.pi_pos]
    _ = (2 * Real.pi * Real.sqrt 2 + 2 * Real.pi) * r := by ring

/-- The Gauss circle error $N(r) - \pi r^2$ is $o(\pi r^2)$ as $r \to \infty$. -/
theorem gaussCircleCount_sub_pi_mul_sq_isLittleO :
    (fun r : ℝ ↦ (gaussCircleCount r : ℝ) - Real.pi * r ^ 2) =o[Filter.atTop]
      fun r ↦ Real.pi * r ^ 2 := by
  have hid : (id : ℝ → ℝ) =o[Filter.atTop] fun r : ℝ ↦ Real.pi * r ^ 2 := by
    rw [Asymptotics.isLittleO_iff_tendsto'
      ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun r hr h0 ↦ by
        exfalso; have : 0 < Real.pi * r ^ 2 := by positivity
        linarith)]
    have hev : (fun r : ℝ ↦ r / (Real.pi * r ^ 2)) =ᶠ[Filter.atTop]
        fun r : ℝ ↦ (1 / Real.pi) * r⁻¹ :=
      (Filter.eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by
        have hr_ne : r ≠ 0 := by linarith
        field_simp
    simpa using (tendsto_const_nhds.mul tendsto_inv_atTop_zero).congr' hev.symm
  exact gaussCircleCount_sub_pi_mul_sq_isBigO.trans_isLittleO hid

/-- **Gauss Circle Problem Asymptotic**:
$$N(r) = \#\{z \in \mathbb{Z}[i] \mid |z| \le r\} \sim \pi r^2 \quad (r \to \infty).$$ -/
theorem gaussCircleCount_isEquivalent :
    (fun r : ℝ ↦ (gaussCircleCount r : ℝ)) ~[Filter.atTop] fun r ↦ Real.pi * r ^ 2 :=
  gaussCircleCount_sub_pi_mul_sq_isLittleO

/-- For $x \ge 0$, `(normBallFinset x).card` equals `gaussCircleCount (Real.sqrt x)`. -/
theorem card_normBallFinset_eq_gaussCircleCount_sqrt {x : ℝ} (hx : 0 ≤ x) :
    (normBallFinset x).card = gaussCircleCount (Real.sqrt x) := by
  rw [gaussCircleCount_of_nonneg (Real.sqrt_nonneg x), Real.sq_sqrt hx]

/-- **Explicit Norm-Ball Error Bound**: for every $x \ge 0$,
$$\left|\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le x\} - \pi x\right| \le
  2\pi\sqrt{2}\sqrt{x} + 2\pi.$$ -/
theorem abs_card_normBallFinset_sub_pi_mul_le {x : ℝ} (hx : 0 ≤ x) :
    |((normBallFinset x).card : ℝ) - Real.pi * x| ≤
      2 * Real.pi * Real.sqrt 2 * Real.sqrt x + 2 * Real.pi := by
  rw [card_normBallFinset_eq_gaussCircleCount_sqrt hx]
  have h := abs_gaussCircleCount_sub_pi_mul_sq_le (Real.sqrt_nonneg x)
  rwa [Real.sq_sqrt hx] at h

/-- The norm-ball counting error $\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le x\} - \pi x$ is
$O(\sqrt{x})$ as $x \to \infty$. -/
theorem card_normBallFinset_sub_pi_mul_isBigO :
    (fun x : ℝ ↦ ((normBallFinset x).card : ℝ) - Real.pi * x) =O[Filter.atTop] Real.sqrt := by
  refine Asymptotics.IsBigO.of_bound (2 * Real.pi * Real.sqrt 2 + 2 * Real.pi) ?_
  refine (Filter.eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hsqrt1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x)]
  calc |((normBallFinset x).card : ℝ) - Real.pi * x|
      ≤ 2 * Real.pi * Real.sqrt 2 * Real.sqrt x + 2 * Real.pi :=
        abs_card_normBallFinset_sub_pi_mul_le hx0
    _ ≤ 2 * Real.pi * Real.sqrt 2 * Real.sqrt x + 2 * Real.pi * Real.sqrt x := by
        nlinarith [Real.pi_pos]
    _ = (2 * Real.pi * Real.sqrt 2 + 2 * Real.pi) * Real.sqrt x := by ring

/-- **Gaussian Norm-Ball Asymptotic**:
$$\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le x\} \sim \pi x \quad (x \to \infty).$$ -/
theorem card_normBallFinset_isEquivalent :
    (fun x : ℝ ↦ ((normBallFinset x).card : ℝ)) ~[Filter.atTop] fun x ↦ Real.pi * x := by
  rw [Asymptotics.IsEquivalent]
  have hsqrt : Real.sqrt =o[Filter.atTop] fun x : ℝ ↦ Real.pi * x := by
    rw [Asymptotics.isLittleO_iff_tendsto'
      ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun x hx h0 ↦ by
        nlinarith [Real.pi_pos])]
    have hev : (fun x : ℝ ↦ Real.sqrt x / (Real.pi * x)) =ᶠ[Filter.atTop]
        fun x : ℝ ↦ (1 / Real.pi) * (Real.sqrt x)⁻¹ :=
      (Filter.eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
        have hx0 : 0 < x := zero_lt_one.trans_le hx
        have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
        calc Real.sqrt x / (Real.pi * x)
            = Real.sqrt x / (Real.pi * (Real.sqrt x * Real.sqrt x)) := by
              rw [Real.mul_self_sqrt hx0.le]
          _ = (1 / Real.pi) * (Real.sqrt x)⁻¹ := by
              field_simp
    have htend : Filter.Tendsto (fun x : ℝ ↦ (1 / Real.pi) * (Real.sqrt x)⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop))
    exact htend.congr' hev.symm
  exact card_normBallFinset_sub_pi_mul_isBigO.trans_isLittleO hsqrt

/-! ### Scaled norm-annulus asymptotics -/

/-- For fixed $m_{\min} \in \mathbb{N}$, the scaled norm-ball difference
$\#\{s \in \mathbb{Z}[i] \mid \mathrm{Nm}(s) \le (m_{\max} - 1) / 4\} -
\#\{s \in \mathbb{Z}[i] \mid \mathrm{Nm}(s) \le m_{\min} - 1\}$ is asymptotically equivalent to
$\pi (m_{\max} / 4 - m_{\min})$ as $m_{\max} \to \infty$. -/
theorem card_normBallFinset_scaled_sub_isEquivalent (mMin : ℕ) :
    (fun mMax : ℕ ↦
      (((normBallFinset (((mMax : ℝ) - 1) / 4)).card -
        gaussCircleCountNat (mMin - 1) : ℕ) : ℝ)) ~[Filter.atTop]
      fun mMax : ℕ ↦ Real.pi * ((mMax : ℝ) / 4 - (mMin : ℝ)) := by
  rw [Asymptotics.IsEquivalent]
  let C₀ : ℝ := |(gaussCircleCountNat (mMin - 1) : ℝ) - Real.pi * ((mMin : ℝ) - 1 / 4)| +
    2 * Real.pi
  have hbigO :
      (fun mMax : ℕ ↦
        (((normBallFinset (((mMax : ℝ) - 1) / 4)).card -
          gaussCircleCountNat (mMin - 1) : ℕ) : ℝ) -
        Real.pi * ((mMax : ℝ) / 4 - (mMin : ℝ))) =O[Filter.atTop]
      fun mMax : ℕ ↦ Real.sqrt (mMax : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (2 * Real.pi * Real.sqrt 2 + C₀) ?_
    refine (Filter.eventually_ge_atTop (4 * mMin + 1)).mono fun mMax hmMax ↦ ?_
    have hle_real : ((mMin - 1 : ℕ) : ℝ) ≤ ((mMax : ℝ) - 1) / 4 := by
      have h1 : ((mMin - 1 : ℕ) : ℝ) ≤ (mMin : ℝ) := by
        exact_mod_cast Nat.sub_le mMin 1
      have h2 : 4 * (mMin : ℝ) + 1 ≤ (mMax : ℝ) := by exact_mod_cast hmMax
      linarith
    have hcard_le : gaussCircleCountNat (mMin - 1) ≤
        (normBallFinset (((mMax : ℝ) - 1) / 4)).card := by
      rw [gaussCircleCountNat_def]
      exact Finset.card_le_card (normBallFinset_mono hle_real)
    have hx_nonneg : 0 ≤ ((mMax : ℝ) - 1) / 4 :=
      (Nat.cast_nonneg _).trans hle_real
    have hmMax1 : 1 ≤ (mMax : ℝ) := by
      have : 1 ≤ mMax := by omega
      exact_mod_cast this
    have hsqrt_ge1 : 1 ≤ Real.sqrt (mMax : ℝ) := Real.one_le_sqrt.mpr hmMax1
    have hsqrt_le : Real.sqrt (((mMax : ℝ) - 1) / 4) ≤ Real.sqrt (mMax : ℝ) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Nat.cast_sub hcard_le]
    have hsplit :
        ((normBallFinset (((mMax : ℝ) - 1) / 4)).card : ℝ) -
          (gaussCircleCountNat (mMin - 1) : ℝ) -
          Real.pi * ((mMax : ℝ) / 4 - (mMin : ℝ)) =
        (((normBallFinset (((mMax : ℝ) - 1) / 4)).card : ℝ) -
          Real.pi * (((mMax : ℝ) - 1) / 4)) -
        ((gaussCircleCountNat (mMin - 1) : ℝ) - Real.pi * ((mMin : ℝ) - 1 / 4)) := by ring
    rw [hsplit]
    have herr := abs_card_normBallFinset_sub_pi_mul_le hx_nonneg
    have htri := abs_sub (((normBallFinset (((mMax : ℝ) - 1) / 4)).card : ℝ) -
      Real.pi * (((mMax : ℝ) - 1) / 4))
      ((gaussCircleCountNat (mMin - 1) : ℝ) - Real.pi * ((mMin : ℝ) - 1 / 4))
    have hC₀_nonneg : 0 ≤ C₀ := by positivity
    calc |(((normBallFinset (((mMax : ℝ) - 1) / 4)).card : ℝ) -
            Real.pi * (((mMax : ℝ) - 1) / 4)) -
          ((gaussCircleCountNat (mMin - 1) : ℝ) - Real.pi * ((mMin : ℝ) - 1 / 4))|
        ≤ 2 * Real.pi * Real.sqrt 2 * Real.sqrt (((mMax : ℝ) - 1) / 4) + C₀ := by
          dsimp [C₀]; linarith
      _ ≤ 2 * Real.pi * Real.sqrt 2 * Real.sqrt (mMax : ℝ) + C₀ := by
          gcongr
      _ ≤ 2 * Real.pi * Real.sqrt 2 * Real.sqrt (mMax : ℝ) + C₀ * Real.sqrt (mMax : ℝ) := by
          nlinarith
      _ = (2 * Real.pi * Real.sqrt 2 + C₀) * Real.sqrt (mMax : ℝ) := by ring
  have hlittleO :
      (fun mMax : ℕ ↦ Real.sqrt (mMax : ℝ)) =o[Filter.atTop]
        fun mMax : ℕ ↦ Real.pi * ((mMax : ℝ) / 4 - (mMin : ℝ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto'
      ((Filter.eventually_ge_atTop (8 * mMin + 4)).mono fun mMax hmMax h0 ↦ by
        have h1 : 8 * (mMin : ℝ) + 4 ≤ (mMax : ℝ) := by exact_mod_cast hmMax
        nlinarith [Real.pi_pos])]
    refine squeeze_zero_norm'
      ((Filter.eventually_ge_atTop (8 * mMin + 4)).mono fun mMax hmMax ↦ ?_)
      (by
        simpa using (tendsto_const_nhds (x := (8 / Real.pi : ℝ))).mul
          (tendsto_inv_atTop_zero.comp
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
    have hm1 : 8 * (mMin : ℝ) + 4 ≤ (mMax : ℝ) := by exact_mod_cast hmMax
    have hden : (mMax : ℝ) / 8 ≤ (mMax : ℝ) / 4 - (mMin : ℝ) := by linarith
    have hm_pos : 0 < (mMax : ℝ) := by linarith
    have hsqrt_pos : 0 < Real.sqrt (mMax : ℝ) := Real.sqrt_pos.mpr hm_pos
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hsqrt_pos (by nlinarith [Real.pi_pos]))]
    calc Real.sqrt (mMax : ℝ) / (Real.pi * ((mMax : ℝ) / 4 - (mMin : ℝ)))
        ≤ Real.sqrt (mMax : ℝ) / (Real.pi * ((mMax : ℝ) / 8)) := by
          gcongr
      _ = 8 / Real.pi * (Real.sqrt (mMax : ℝ))⁻¹ := by
          have hne : Real.sqrt (mMax : ℝ) ≠ 0 := hsqrt_pos.ne'
          calc Real.sqrt (mMax : ℝ) / (Real.pi * ((mMax : ℝ) / 8))
              = Real.sqrt (mMax : ℝ) / (Real.pi * ((Real.sqrt (mMax : ℝ) *
                  Real.sqrt (mMax : ℝ)) / 8)) := by
                rw [Real.mul_self_sqrt hm_pos.le]
            _ = 8 / Real.pi * (Real.sqrt (mMax : ℝ))⁻¹ := by
                field_simp
  exact hbigO.trans_isLittleO hlittleO

/-- **Scaled Gaussian Norm-Annulus Asymptotic**: for fixed $m_{\min} \in \mathbb{N}$,
$$\#\{s \in \mathbb{Z}[i] \mid m_{\min} - 1 < \mathrm{Nm}(s) \le (m_{\max} - 1) / 4\} \sim
  \pi \left(\frac{m_{\max}}{4} - m_{\min}\right) \quad (m_{\max} \to \infty).$$ -/
theorem card_normIocFinset_scaled_isEquivalent (mMin : ℕ) :
    (fun mMax : ℕ ↦
      ((normIocFinset ((mMin - 1 : ℕ) : ℝ) (((mMax : ℝ) - 1) / 4)).card : ℝ)) ~[Filter.atTop]
      fun mMax : ℕ ↦ Real.pi * ((mMax : ℝ) / 4 - (mMin : ℝ)) := by
  have hev :
      (fun mMax : ℕ ↦
        ((normIocFinset ((mMin - 1 : ℕ) : ℝ) (((mMax : ℝ) - 1) / 4)).card : ℝ)) =ᶠ[Filter.atTop]
      fun mMax : ℕ ↦
        (((normBallFinset (((mMax : ℝ) - 1) / 4)).card -
          gaussCircleCountNat (mMin - 1) : ℕ) : ℝ) :=
    (Filter.eventually_ge_atTop (4 * mMin + 1)).mono fun mMax hmMax ↦ by
      dsimp only
      have hle : ((mMin - 1 : ℕ) : ℝ) ≤ ((mMax : ℝ) - 1) / 4 := by
        have h1 : ((mMin - 1 : ℕ) : ℝ) ≤ (mMin : ℝ) := by exact_mod_cast Nat.sub_le mMin 1
        have h2 : 4 * (mMin : ℝ) + 1 ≤ (mMax : ℝ) := by exact_mod_cast hmMax
        linarith
      rw [card_normIocFinset_of_le hle, gaussCircleCountNat_def]
  exact (card_normBallFinset_scaled_sub_isEquivalent mMin).congr_left hev.symm

/-! ### Cardinality and finiteness of Gaussian integer principal-ideal quotients -/

/-- For every $z \in \mathbb{Z}[i]$, the cardinality of the quotient ring
$\mathbb{Z}[i] / (z)$ equals $\mathrm{Nm}(z) = |z|^2$ (for $z = 0$ both `Nat.card` and the norm
equal $0$). -/
theorem natCard_quotient_span_singleton (z : GaussianInt) :
    Nat.card (GaussianInt ⧸ Ideal.span {z}) = z.norm.natAbs := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let e := gaussianIntEquivCyclotomicFour
  have hmap : Ideal.map e.toRingHom (Ideal.span {z}) = Ideal.span {e z} := by
    simp [Ideal.map_span]
  let qEquiv := Ideal.quotientEquiv (Ideal.span {z}) (Ideal.span {e z}) e hmap.symm
  rw [Nat.card_congr qEquiv.toEquiv, ← Ideal.absNorm_eq_natCard,
    Ideal.absNorm_span_singleton, algebraNorm_gaussianIntEquivCyclotomicFour]

/-- For every nonzero $z \in \mathbb{Z}[i]$, the quotient ring $\mathbb{Z}[i] / (z)$ is
finite. -/
theorem finite_quotient_span_singleton {z : GaussianInt} (hz : z ≠ 0) :
    Finite (GaussianInt ⧸ Ideal.span {z}) := by
  apply Nat.finite_of_card_ne_zero
  rw [natCard_quotient_span_singleton z, Int.natAbs_ne_zero]
  exact mt _root_.GaussianInt.norm_eq_zero.mp hz

/-- Non-vacuity benchmark: $\#(\mathbb{Z}[i] / (2 + i)) = 5$ and $\mathbb{Z}[i] / (2 + i)$ is
finite. -/
theorem natCard_quotient_two_add_i :
    Nat.card (GaussianInt ⧸ Ideal.span {(⟨2, 1⟩ : GaussianInt)}) = 5 := by
  rw [natCard_quotient_span_singleton]
  decide

end PaperLib.GaussianInt
