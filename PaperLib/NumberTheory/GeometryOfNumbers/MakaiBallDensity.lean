module

public import PaperLib.NumberTheory.GeometryOfNumbers.NonSeparableLattice
public import PaperLib.NumberTheory.GeometryOfNumbers.SellingSuperbase

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Analysis.InnerProductSpace.Nondegenerate

/-!
# Selling's Determinant Cut Inequality and Makai's Three-Dimensional Ball Bound

Selling's $16$-spanning-tree determinant lower bound under the seven vertex and matching cut
inequalities on $K_4$, the squared-covolume formula $\mathrm{covol}(L)^2 = D(\rho)$ for a
$3$-dimensional lattice superbase, Makai's 1978 lower bound $\frac{\pi}{6\sqrt{2}}$ for the
lattice translate density of any non-separable lattice of closed unit balls in a $3$-dimensional
real inner product space, explicit constructions of the unit-normalized face-centered cubic (FCC)
lattice $M_0$ (covolume $1 / \sqrt{2}$) and the $\sqrt{2}$-scaled body-centered cubic (BCC)
lattice $L_{\mathrm{BCC}} = 2 M_0^\vee$ (covolume $8\sqrt{2}$), and the exact sharp minimal
non-separable density $d_{3,2}(\overline{B}(0, 1)) = \frac{\pi}{6\sqrt{2}}$ in
$\mathbb{R}^3$.

## Main declarations

- **Selling's determinant cut inequality**: `ZLattice.one_half_le_sellingDet_of_cuts`.
- **Three-dimensional superbase covolume bridge**: `ZLattice.IsSuperbase.linearIndependent`,
  `ZLattice.IsSuperbase.covolume_sq_eq_sellingDet`.
- **Makai's three-dimensional ball lower bound**:
  `ZLattice.pi_div_six_sqrt_two_le_latticeTranslateDensity_closedBall`.
- **FCC and BCC extremal lattices and sharp equality**: `ZLattice.fccLattice`,
  `ZLattice.fccLattice_def`, `ZLattice.instDiscreteTopologyFccLattice`,
  `ZLattice.instIsZLatticeFccLattice`, `ZLattice.bccLattice`, `ZLattice.bccLattice_def`,
  `ZLattice.instDiscreteTopologyBccLattice`, `ZLattice.instIsZLatticeBccLattice`,
  `ZLattice.isObtuseSuperbase_bccLattice`, `ZLattice.bccLattice_eq_two_smul_dual_fccLattice`,
  `ZLattice.dual_bccLattice`, `ZLattice.covolume_fccLattice`, `ZLattice.covolume_bccLattice`,
  `ZLattice.isNonSeparable_bccLattice_closedBall`,
  `ZLattice.latticeTranslateDensity_bccLattice_closedBall`,
  `ZLattice.minNonSeparableDensity_closedBall_three`.
-/

public section

open MeasureTheory Module Set Submodule
open scoped Matrix Pointwise RealInnerProductSpace Topology

namespace ZLattice

/-! ### 1. Selling's Determinant Cut Inequality -/

section SellingDetCut

private def sellingDetPoly (x a p q b y : ℝ) : ℝ :=
  x * y * (a + b + p + q) + a * b * (x + y + p + q) + p * q * (x + y + a + b) +
    x * a * p + x * b * q + y * a * q + y * b * p

private lemma sellingDet_eq_sellingDetPoly (ρ : Fin 6 → ℝ) :
    sellingDet ρ = sellingDetPoly (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) := by
  rw [sellingDet_eq_sum_trees]
  simp only [sellingDetPoly]
  ring

private def IsSellingCut (x a p q b y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ a ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ b ∧ 0 ≤ y ∧
    1 ≤ x + a + p ∧ 1 ≤ x + b + q ∧ 1 ≤ y + a + q ∧ 1 ≤ y + b + p ∧
    1 ≤ a + b + p + q ∧ 1 ≤ x + y + p + q ∧ 1 ≤ x + y + a + b

private lemma sellingDetPoly_cycle (x a p q b y : ℝ) :
    sellingDetPoly a p x y q b = sellingDetPoly x a p q b y := by
  simp only [sellingDetPoly]; ring

private lemma sellingDetPoly_flip_xy (x a p q b y : ℝ) :
    sellingDetPoly y a q p b x = sellingDetPoly x a p q b y := by
  simp only [sellingDetPoly]; ring

private lemma sellingDetPoly_swap_ab (x a p q b y : ℝ) :
    sellingDetPoly x b q p a y = sellingDetPoly x a p q b y := by
  simp only [sellingDetPoly]; ring

private lemma IsSellingCut.cycle {x a p q b y : ℝ} (h : IsSellingCut x a p q b y) :
    IsSellingCut a p x y q b := by
  rcases h with ⟨hx, ha, hp, hq, hb, hy, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨ha, hp, hx, hy, hq, hb,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma IsSellingCut.flip_xy {x a p q b y : ℝ} (h : IsSellingCut x a p q b y) :
    IsSellingCut y a q p b x := by
  rcases h with ⟨hx, ha, hp, hq, hb, hy, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨hy, ha, hq, hp, hb, hx,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma IsSellingCut.swap_ab {x a p q b y : ℝ} (h : IsSellingCut x a p q b y) :
    IsSellingCut x b q p a y := by
  rcases h with ⟨hx, ha, hp, hq, hb, hy, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨hx, hb, hq, hp, ha, hy,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma one_half_le_sellingDetPoly_of_le_one_third {x a p q b y : ℝ}
    (hx : 0 ≤ x) (hx_third : x ≤ 1 / 3) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hxy : x ≤ y) (hab : a ≤ b) (hpq : p ≤ q)
    (hxap : 1 ≤ x + a + p) (hxypq : 1 ≤ x + y + p + q) (hxyab : 1 ≤ x + y + a + b) :
    (1 / 2 : ℝ) ≤ sellingDetPoly x a p q b y := by
  have hy : 0 ≤ y := hx.trans hxy
  have hb : 0 ≤ b := ha.trans hab
  have hq : 0 ≤ q := hp.trans hpq
  have h1 : 2 * x ^ 2 * (a + p) ≤ x * y * (a + b + p + q) :=
    calc 2 * x ^ 2 * (a + p) = x * x * (2 * (a + p)) := by ring
      _ ≤ x * y * (a + b + p + q) := mul_le_mul (mul_le_mul_of_nonneg_left hxy hx)
          (by linarith) (by positivity) (mul_nonneg hx hy)
  have h2 : a ^ 2 ≤ a * b * (x + y + p + q) :=
    calc a ^ 2 = a * a * 1 := by ring
      _ ≤ a * b * (x + y + p + q) := mul_le_mul (mul_le_mul_of_nonneg_left hab ha)
          hxypq zero_le_one (mul_nonneg ha hb)
  have h3 : p ^ 2 ≤ p * q * (x + y + a + b) :=
    calc p ^ 2 = p * p * 1 := by ring
      _ ≤ p * q * (x + y + a + b) := mul_le_mul (mul_le_mul_of_nonneg_left hpq hp)
          hxyab zero_le_one (mul_nonneg hp hq)
  have h4 : 4 * x * a * p ≤ x * a * p + x * b * q + y * a * q + y * b * p := by
    linarith [mul_le_mul (mul_le_mul_of_nonneg_left hab hx) hpq hp (mul_nonneg hx hb),
      mul_le_mul (mul_le_mul_of_nonneg_right hxy ha) hpq hp (mul_nonneg hy ha),
      mul_le_mul_of_nonneg_right (mul_le_mul hxy hab ha hy) hp]
  have hquad : ((1 + 2 * x) / 2) * (a + p) ^ 2 + 2 * x ^ 2 * (a + p) ≤
      a ^ 2 + p ^ 2 + 2 * x ^ 2 * (a + p) + 4 * x * a * p := by
    have hdiff : (a ^ 2 + p ^ 2 + 2 * x ^ 2 * (a + p) + 4 * x * a * p) -
        (((1 + 2 * x) / 2) * (a + p) ^ 2 + 2 * x ^ 2 * (a + p)) =
        ((1 - 2 * x) / 2) * (a - p) ^ 2 := by ring
    linarith [mul_nonneg (by linarith : 0 ≤ (1 - 2 * x) / 2) (sq_nonneg (a - p))]
  have hap_lb : 1 - x ≤ a + p := by linarith
  have hmono : ((1 + 2 * x) / 2) * (1 - x) ^ 2 + 2 * x ^ 2 * (1 - x) ≤
      ((1 + 2 * x) / 2) * (a + p) ^ 2 + 2 * x ^ 2 * (a + p) :=
    add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hap_lb 2) (by linarith))
      (mul_le_mul_of_nonneg_left hap_lb (by positivity))
  have hpoly : (1 / 2 : ℝ) ≤ ((1 + 2 * x) / 2) * (1 - x) ^ 2 + 2 * x ^ 2 * (1 - x) := by
    have hid : ((1 + 2 * x) / 2) * (1 - x) ^ 2 + 2 * x ^ 2 * (1 - x) - 1 / 2 =
        x ^ 2 * (1 - 2 * x) / 2 := by ring
    linarith [div_nonneg (mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1 - 2 * x)) zero_le_two]
  simp only [sellingDetPoly]
  linarith

private lemma one_half_le_sellingDetPoly_of_ordered {x a p q b y : ℝ}
    (h : IsSellingCut x a p q b y)
    (hxa : x ≤ a) (hxb : x ≤ b) (hxp : x ≤ p) (hxq : x ≤ q) (hxy : x ≤ y) (hab : a ≤ b) :
    (1 / 2 : ℝ) ≤ sellingDetPoly x a p q b y := by
  rcases h with ⟨hx, ha, hp, hq, hb, hy, hxap, hxbq, hyaq, _, habpq, hxypq, hxyab⟩
  rcases le_or_gt (1 / 3 : ℝ) x with hx_ge | hx_lt
  · simp only [sellingDetPoly]
    have hcube : ∀ u v w : ℝ, x ≤ u → x ≤ v → x ≤ w → (1 / 27 : ℝ) ≤ u * v * w :=
      fun u v w hu hv hw ↦ by
        calc (1 / 27 : ℝ) = (1 / 3) * (1 / 3) * (1 / 3) := by norm_num
          _ ≤ u * v * w := mul_le_mul
              (mul_le_mul (hx_ge.trans hu) (hx_ge.trans hv) (by norm_num) (by linarith))
              (hx_ge.trans hw) (by norm_num) (mul_nonneg (by linarith) (by linarith))
    have hexp : x * y * (a + b + p + q) + a * b * (x + y + p + q) + p * q * (x + y + a + b) +
        x * a * p + x * b * q + y * a * q + y * b * p =
        x * y * a + x * y * b + x * y * p + x * y * q +
        a * b * x + a * b * y + a * b * p + a * b * q +
        p * q * x + p * q * y + p * q * a + p * q * b +
        x * a * p + x * b * q + y * a * q + y * b * p := by ring
    rw [hexp]
    linarith [hcube x y a le_rfl hxy hxa, hcube x y b le_rfl hxy hxb,
      hcube x y p le_rfl hxy hxp, hcube x y q le_rfl hxy hxq,
      hcube a b x hxa hxb le_rfl, hcube a b y hxa hxb hxy,
      hcube a b p hxa hxb hxp, hcube a b q hxa hxb hxq,
      hcube p q x hxp hxq le_rfl, hcube p q y hxp hxq hxy,
      hcube p q a hxp hxq hxa, hcube p q b hxp hxq hxb,
      hcube x a p le_rfl hxa hxp, hcube x b q le_rfl hxb hxq,
      hcube y a q hxy hxa hxq, hcube y b p hxy hxb hxp]
  · rcases le_or_gt p q with hpq | hqp
    · exact one_half_le_sellingDetPoly_of_le_one_third hx hx_lt.le ha hp hxy hab hpq
        hxap hxypq hxyab
    · rcases le_or_gt 1 (x + a + q) with hxaq | hxaq
      · have hle : sellingDetPoly x a q p b y ≤ sellingDetPoly x a p q b y := by
          have hdiff : sellingDetPoly x a p q b y - sellingDetPoly x a q p b y =
              (x - y) * (a - b) * (p - q) := by simp only [sellingDetPoly]; ring
          linarith [mul_nonneg
            (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy) (sub_nonpos.mpr hab))
            (sub_nonneg.mpr hqp.le)]
        exact (one_half_le_sellingDetPoly_of_le_one_third hx hx_lt.le ha hq hxy hab
          hqp.le hxaq (by linarith) hxyab).trans hle
      · set u : ℝ := a - x
        set s : ℝ := q - x
        set d : ℝ := 1 - x - a - q
        have hu : 0 ≤ u := sub_nonneg.mpr hxa
        have hs : 0 ≤ s := sub_nonneg.mpr hxq
        have hd : 0 ≤ d := by linarith
        have h1xq : 0 ≤ 1 - x - q := by linarith
        have h1aq : 0 ≤ 1 - a - q := by linarith
        have h22x : 0 ≤ 2 - 2 * x := by linarith
        set F : ℝ := x * (1 - a - q) * (2 - 2 * x) + a * (1 - x - q) + (1 - x - a) * q +
          x * a * (1 - x - a) + x * (1 - x - q) * q + (1 - a - q) * a * q +
          (1 - a - q) * (1 - x - q) * (1 - x - a)
        have hF_le : F ≤ sellingDetPoly x a p q b y := by
          have hid : sellingDetPoly x a p q b y - F =
              x * y * ((a + b + p + q) - (2 - 2 * x)) +
              a * b * ((x + y + p + q) - 1) + p * q * ((x + y + a + b) - 1) +
              (y - (1 - a - q)) * (x * (2 - 2 * x) + a * q + b * p) +
              (b - (1 - x - q)) * (a + x * q + (1 - a - q) * p) +
              (p - (1 - x - a)) * (q + x * a + (1 - a - q) * (1 - x - q)) := by
            simp only [sellingDetPoly, F]; ring
          have ht1 : 0 ≤ x * y * ((a + b + p + q) - (2 - 2 * x)) :=
            mul_nonneg (mul_nonneg hx hy) (by linarith)
          have ht2 : 0 ≤ a * b * ((x + y + p + q) - 1) :=
            mul_nonneg (mul_nonneg ha hb) (by linarith)
          have ht3 : 0 ≤ p * q * ((x + y + a + b) - 1) :=
            mul_nonneg (mul_nonneg hp hq) (by linarith)
          have ht4 : 0 ≤ (y - (1 - a - q)) * (x * (2 - 2 * x) + a * q + b * p) :=
            mul_nonneg (by linarith) (by positivity)
          have ht5 : 0 ≤ (b - (1 - x - q)) * (a + x * q + (1 - a - q) * p) :=
            mul_nonneg (by linarith) (by positivity)
          have ht6 : 0 ≤ (p - (1 - x - a)) * (q + x * a + (1 - a - q) * (1 - x - q)) :=
            mul_nonneg (by linarith) (by positivity)
          linarith
        have hident : 2 * F - 1 =
            (u + s + x + d) * (u - s) ^ 2 + x ^ 3 + x ^ 2 * (u + s) + 13 * x ^ 2 * d +
              8 * x * d * (u + s) + 5 * x * d ^ 2 + d ^ 2 * (u + s) + 4 * d * u * s +
              d ^ 3 := by
          have h1_eq : (1 : ℝ) = 3 * x + u + s + d := by simp [u, s, d]; ring
          simp only [F]
          rw [show a = x + u by simp [u], show q = x + s by simp [s]]
          linear_combination (-2 * (x + u) ^ 2 - 2 * (x + s) ^ 2 - 2 * (x + u) * (x + s) +
            6 * x + 2 * u + 2 * s - 1) * h1_eq
        have hrhs : 0 ≤ (u + s + x + d) * (u - s) ^ 2 + x ^ 3 + x ^ 2 * (u + s) +
            13 * x ^ 2 * d + 8 * x * d * (u + s) + 5 * x * d ^ 2 + d ^ 2 * (u + s) +
            4 * d * u * s + d ^ 3 := by positivity
        linarith

/-- **Selling's Determinant Cut Inequality**: for nonnegative Selling parameters `ρ : Fin 6 → ℝ`
satisfying the four vertex-cut inequalities and the three matching-cut inequalities on $K_4$,
`1 / 2 ≤ sellingDet ρ`. -/
theorem one_half_le_sellingDet_of_cuts {ρ : Fin 6 → ℝ}
    (hnonneg : ∀ k : Fin 6, 0 ≤ ρ k)
    (hv0 : 1 ≤ ρ 0 + ρ 1 + ρ 2)
    (hv1 : 1 ≤ ρ 0 + ρ 3 + ρ 4)
    (hv2 : 1 ≤ ρ 1 + ρ 3 + ρ 5)
    (hv3 : 1 ≤ ρ 2 + ρ 4 + ρ 5)
    (hm01 : 1 ≤ ρ 1 + ρ 2 + ρ 3 + ρ 4)
    (hm02 : 1 ≤ ρ 0 + ρ 2 + ρ 3 + ρ 5)
    (hm03 : 1 ≤ ρ 0 + ρ 1 + ρ 4 + ρ 5) :
    (1 / 2 : ℝ) ≤ sellingDet ρ := by
  rw [sellingDet_eq_sellingDetPoly]
  have hcut : IsSellingCut (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) :=
    ⟨hnonneg 0, hnonneg 1, hnonneg 2, hnonneg 3, hnonneg 4, hnonneg 5,
      hv0, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩
  suffices hmin_xy : ∀ x' a' p' q' b' y' : ℝ, IsSellingCut x' a' p' q' b' y' →
      min x' y' ≤ min a' b' → min x' y' ≤ min p' q' →
      (1 / 2 : ℝ) ≤ sellingDetPoly x' a' p' q' b' y' by
    rcases le_total (min (ρ 0) (ρ 5)) (min (ρ 1) (ρ 4)) with h1 | h1
    · rcases le_total (min (ρ 0) (ρ 5)) (min (ρ 2) (ρ 3)) with h2 | h2
      · exact hmin_xy (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) hcut h1 h2
      · rw [← sellingDetPoly_cycle, ← sellingDetPoly_cycle]
        exact hmin_xy (ρ 2) (ρ 0) (ρ 1) (ρ 4) (ρ 5) (ρ 3) hcut.cycle.cycle h2 (h2.trans h1)
    · rcases le_total (min (ρ 1) (ρ 4)) (min (ρ 2) (ρ 3)) with h2 | h2
      · rw [← sellingDetPoly_cycle]
        exact hmin_xy (ρ 1) (ρ 2) (ρ 0) (ρ 5) (ρ 3) (ρ 4) hcut.cycle h2 h1
      · rw [← sellingDetPoly_cycle, ← sellingDetPoly_cycle]
        exact hmin_xy (ρ 2) (ρ 0) (ρ 1) (ρ 4) (ρ 5) (ρ 3)
          hcut.cycle.cycle (h2.trans h1) h2
  intro x' a' p' q' b' y' hcut' h1 h2
  suffices horder_x : ∀ x₁ a₁ p₁ q₁ b₁ y₁ : ℝ, IsSellingCut x₁ a₁ p₁ q₁ b₁ y₁ →
      x₁ ≤ a₁ → x₁ ≤ b₁ → x₁ ≤ p₁ → x₁ ≤ q₁ → x₁ ≤ y₁ →
      (1 / 2 : ℝ) ≤ sellingDetPoly x₁ a₁ p₁ q₁ b₁ y₁ by
    rcases le_total x' y' with hxy | hyx
    · rw [min_eq_left hxy] at h1 h2
      exact horder_x x' a' p' q' b' y' hcut'
        (h1.trans (min_le_left _ _)) (h1.trans (min_le_right _ _))
        (h2.trans (min_le_left _ _)) (h2.trans (min_le_right _ _)) hxy
    · rw [min_comm x' y', min_eq_left hyx] at h1 h2
      rw [← sellingDetPoly_flip_xy]
      exact horder_x y' a' q' p' b' x' hcut'.flip_xy
        (h1.trans (min_le_left _ _)) (h1.trans (min_le_right _ _))
        (h2.trans (min_le_right _ _)) (h2.trans (min_le_left _ _)) hyx
  intro x₁ a₁ p₁ q₁ b₁ y₁ hcut₁ hxa hxb hxp hxq hxy
  rcases le_total a₁ b₁ with hab | hba
  · exact one_half_le_sellingDetPoly_of_ordered hcut₁ hxa hxb hxp hxq hxy hab
  · rw [← sellingDetPoly_swap_ab]
    exact one_half_le_sellingDetPoly_of_ordered hcut₁.swap_ab hxb hxa hxq hxp hxy hba

end SellingDetCut

/-! ### 2. Superbase Covolume Bridge in Dimension Three -/

section CovolumeBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a superbase `v` of a full discrete `ℤ`-lattice `L` in a `3`-dimensional real inner
product space `E`, the three vectors `(v 1, v 2, v 3)` are linearly independent over `ℝ`. -/
theorem IsSuperbase.linearIndependent {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hE : Module.finrank ℝ E = 3) {v : Fin 4 → E} (hv : IsSuperbase L v) :
    LinearIndependent ℝ (fun a : Fin 3 ↦ v a.succ) := by
  have hspanZ : Submodule.span ℤ (Set.range fun a : Fin 3 ↦ v a.succ) = L :=
    (isSuperbase_iff.mp hv).2.2
  have hspanR : Submodule.span ℝ (Set.range fun a : Fin 3 ↦ v a.succ) = ⊤ := by
    have hL_le : (L : Set E) ⊆ Submodule.span ℝ (Set.range fun a : Fin 3 ↦ v a.succ) := by
      intro x hx
      rw [← hspanZ] at hx
      induction hx using Submodule.span_induction with
      | mem u hu => exact Submodule.subset_span hu
      | zero => exact Submodule.zero_mem _
      | add u₁ u₂ _ _ hu₁ hu₂ => exact Submodule.add_mem _ hu₁ hu₂
      | smul c u _ hu =>
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.smul_mem _ (c : ℝ) hu
    have htop : Submodule.span ℝ (L : Set E) ≤
        Submodule.span ℝ (Set.range fun a : Fin 3 ↦ v a.succ) :=
      Submodule.span_le.mpr hL_le
    rw [IsZLattice.span_top (K := ℝ) (L := L)] at htop
    exact top_le_iff.mp htop
  exact linearIndependent_of_top_le_span_of_card_eq_finrank hspanR.symm.le (by simp [hE])

/-- For a superbase `v` of a full discrete `ℤ`-lattice `L` in a `3`-dimensional real inner
product space `E`, the squared covolume of `L` equals `sellingDet (sellingParams v)`. -/
theorem IsSuperbase.covolume_sq_eq_sellingDet [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hE : Module.finrank ℝ E = 3) {v : Fin 4 → E} (hv : IsSuperbase L v) :
    ZLattice.covolume L ^ 2 = sellingDet (sellingParams v) := by
  have hli := hv.linearIndependent hE
  let b : Basis (Fin 3) ℝ E :=
    Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, Fintype.card_fin, hE])).ge
  have hb : ⇑b = fun a : Fin 3 ↦ v a.succ := Basis.coe_mk _ _
  have hspan : Submodule.span ℤ (Set.range b) = L := by
    rw [hb]; exact (isSuperbase_iff.mp hv).2.2
  rw [← hspan, ZLattice.covolume_span_sq_eq_det_gram b]
  have hgram : Matrix.gram ℝ b = Matrix.of (fun i j : Fin 3 ↦ ⟪v i.succ, v j.succ⟫) := by
    ext i j; simp [Matrix.gram_apply, hb]
  rw [hgram, hv.gram_eq_sellingGramMatrix, sellingDet_def]

end CovolumeBridge

/-! ### 3. Makai's Three-Dimensional Ball Lower Bound -/

section MakaiBallLower

private lemma volume_real_closedBall_three {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hE : Module.finrank ℝ E = 3) (x : E) :
    volume.real (Metric.closedBall x 1) = 4 * Real.pi / 3 := by
  rw [measureReal_def, InnerProductSpace.volume_closedBall_of_dim_odd (k := 1) (by omega) x 1,
    hE, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hdf : ((Nat.doubleFactorial 3 : ℕ) : ℝ) = 3 := by norm_num
  rw [hdf]; ring

private lemma superbase_cuts_from_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : Fin 4 → E} (hsum : v 0 + v 1 + v 2 + v 3 = 0)
    (hnorm : ∀ w : E, (w = v 0 ∨ w = v 1 ∨ w = v 2 ∨ w = v 3 ∨
      w = v 0 + v 1 ∨ w = v 0 + v 2 ∨ w = v 0 + v 3) → (1 : ℝ) ≤ ‖w‖ ^ 2) :
    1 ≤ sellingParams v 0 + sellingParams v 1 + sellingParams v 2 ∧
    1 ≤ sellingParams v 0 + sellingParams v 3 + sellingParams v 4 ∧
    1 ≤ sellingParams v 1 + sellingParams v 3 + sellingParams v 5 ∧
    1 ≤ sellingParams v 2 + sellingParams v 4 + sellingParams v 5 ∧
    1 ≤ sellingParams v 1 + sellingParams v 2 + sellingParams v 3 + sellingParams v 4 ∧
    1 ≤ sellingParams v 0 + sellingParams v 2 + sellingParams v 3 + sellingParams v 5 ∧
    1 ≤ sellingParams v 0 + sellingParams v 1 + sellingParams v 4 + sellingParams v 5 := by
  have hs : ∀ i : Fin 4, ⟪v i, v 0 + v 1 + v 2 + v 3⟫ = 0 := fun i ↦ by
    rw [hsum, inner_zero_right]
  have hs0 := hs 0; have hs1 := hs 1; have hs2 := hs 2; have hs3 := hs 3
  simp only [inner_add_right, real_inner_comm (v 1) (v 2), real_inner_comm (v 1) (v 3),
    real_inner_comm (v 2) (v 3), real_inner_comm (v 0) (v 1), real_inner_comm (v 0) (v 2),
    real_inner_comm (v 0) (v 3)] at hs0 hs1 hs2 hs3
  have hn0 := hnorm (v 0) (Or.inl rfl)
  have hn1 := hnorm (v 1) (Or.inr (Or.inl rfl))
  have hn2 := hnorm (v 2) (Or.inr (Or.inr (Or.inl rfl)))
  have hn3 := hnorm (v 3) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hn01 := hnorm (v 0 + v 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hn02 := hnorm (v 0 + v 2) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hn03 := hnorm (v 0 + v 3) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  rw [← real_inner_self_eq_norm_sq] at hn0 hn1 hn2 hn3 hn01 hn02 hn03
  simp only [inner_add_left, inner_add_right, real_inner_comm (v 0) (v 1),
    real_inner_comm (v 0) (v 2), real_inner_comm (v 0) (v 3)] at hn01 hn02 hn03
  simp only [sellingParams_zero, sellingParams_one, sellingParams_two, sellingParams_three,
    sellingParams_four, sellingParams_five]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Makai's Three-Dimensional Ball Bound (1978)**: for every full discrete lattice `L` in a
`3`-dimensional real inner product space `E` such that `L + Metric.closedBall 0 1` is
non-separable, `Real.pi / (6 * Real.sqrt 2) ≤ latticeTranslateDensity L (Metric.closedBall 0 1)`. -/
theorem pi_div_six_sqrt_two_le_latticeTranslateDensity_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hE : Module.finrank ℝ E = 3)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hns : IsNonSeparable L (Metric.closedBall (0 : E) 1)) :
    Real.pi / (6 * Real.sqrt 2) ≤ latticeTranslateDensity L (Metric.closedBall (0 : E) 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hB : Convex.IsConvexBody (Metric.closedBall (0 : E) 1) :=
    Convex.isConvexBody_closedBall 0 zero_lt_one
  have hw : 1 ≤ latticeWidth (Metric.closedBall (0 : E) 1) L :=
    (isNonSeparable_iff_one_le_latticeWidth hB L).mp hns
  let M : Submodule ℤ E := (2 : ℝ) • ZLattice.dual L
  have hM_norm : ∀ w ∈ M, w ≠ 0 → (1 : ℝ) ≤ ‖w‖ ^ 2 := by
    intro w hwM hw0
    obtain ⟨u, huL, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hwM
    have hu_w : 1 ≤ directionalWidth (Metric.closedBall (0 : E) 1) u :=
      hw.trans (latticeWidth_le_directionalWidth hB.nonempty huL (fun h ↦ hw0 (by simp [h])))
    rw [directionalWidth_closedBall_zero_one] at hu_w
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]; nlinarith
  obtain ⟨v, hv⟩ := exists_isObtuseSuperbase M hE
  have hv_super : IsSuperbase M v := (isObtuseSuperbase_iff.mp hv).1
  have hsuper_parts := isSuperbase_iff.mp hv_super
  have hli := hv_super.linearIndependent hE
  have hcovM := hv_super.covolume_sq_eq_sellingDet hE
  let b_v : Basis (Fin 3) ℝ E := Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hli, Fintype.card_fin, hE])).ge
  have hb_v : ∀ i : Fin 3, b_v i = v i.succ := congrFun (Basis.coe_mk _ _)
  have hsum4 : v 0 + v 1 + v 2 + v 3 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hsuper_parts.1
  have hv0_eq : v 0 = -(b_v 0 + b_v 1 + b_v 2) := by
    rw [hb_v 0, hb_v 1, hb_v 2, eq_neg_iff_add_eq_zero, ← add_assoc, ← add_assoc]; exact hsum4
  have hne_of_repr : ∀ (z : E) (k : Fin 3), b_v.repr z k ≠ 0 → z ≠ 0 :=
    fun z k hk hz ↦ hk (by rw [hz, map_zero]; rfl)
  have hv_ne : ∀ i : Fin 4, v i ≠ 0 := by
    intro i; fin_cases i
    · exact hne_of_repr (v 0) 0 (by rw [hv0_eq]; simp)
    · exact hli.ne_zero 0
    · exact hli.ne_zero 1
    · exact hli.ne_zero 2
  have hv0_ne : ∀ j : Fin 3, v 0 + v j.succ ≠ 0 := by
    intro j; fin_cases j
    · exact hne_of_repr (v 0 + v (0 : Fin 3).succ) 1 (by rw [← hb_v 0, hv0_eq]; simp)
    · exact hne_of_repr (v 0 + v (1 : Fin 3).succ) 0 (by rw [← hb_v 1, hv0_eq]; simp)
    · exact hne_of_repr (v 0 + v (2 : Fin 3).succ) 0 (by rw [← hb_v 2, hv0_eq]; simp)
  have hcuts := superbase_cuts_from_norm_sq hsum4 (by
    rintro w (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hM_norm _ (hsuper_parts.2.1 0) (hv_ne 0)
    · exact hM_norm _ (hsuper_parts.2.1 1) (hv_ne 1)
    · exact hM_norm _ (hsuper_parts.2.1 2) (hv_ne 2)
    · exact hM_norm _ (hsuper_parts.2.1 3) (hv_ne 3)
    · exact hM_norm _ (M.add_mem (hsuper_parts.2.1 0) (hsuper_parts.2.1 1)) (hv0_ne 0)
    · exact hM_norm _ (M.add_mem (hsuper_parts.2.1 0) (hsuper_parts.2.1 2)) (hv0_ne 1)
    · exact hM_norm _ (M.add_mem (hsuper_parts.2.1 0) (hsuper_parts.2.1 3)) (hv0_ne 2))
  have hdet_lb : (1 / 2 : ℝ) ≤ ZLattice.covolume M ^ 2 := by
    rw [hcovM]
    exact one_half_le_sellingDet_of_cuts hv.sellingParams_nonneg hcuts.1 hcuts.2.1 hcuts.2.2.1
      hcuts.2.2.2.1 hcuts.2.2.2.2.1 hcuts.2.2.2.2.2.1 hcuts.2.2.2.2.2.2
  have hcovM_eq : ZLattice.covolume M = 8 * (ZLattice.covolume L)⁻¹ := by
    simp only [M, ZLattice.covolume_smul (ZLattice.dual L) volume, hE,
      ZLattice.covolume_dual L, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    norm_num
  have hcovL_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  have hcovL_sq : ZLattice.covolume L ^ 2 ≤ (8 * Real.sqrt 2) ^ 2 := by
    rw [hcovM_eq] at hdet_lb
    have h64 : (1 / 2 : ℝ) ≤ 64 / ZLattice.covolume L ^ 2 := by convert hdet_lb using 1; ring
    have h128 : ZLattice.covolume L ^ 2 ≤ 128 := by
      rw [le_div_iff₀ (sq_pos_of_pos hcovL_pos)] at h64; linarith
    have hsq8 : (8 * Real.sqrt 2) ^ 2 = 128 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    linarith
  have hcovL_le : ZLattice.covolume L ≤ 8 * Real.sqrt 2 := le_of_sq_le_sq hcovL_sq (by positivity)
  rw [latticeTranslateDensity_def, volume_real_closedBall_three hE]
  have heq : Real.pi / (6 * Real.sqrt 2) = (4 * Real.pi / 3) / (8 * Real.sqrt 2) := by
    have : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    field_simp; ring
  have hdiv : (4 * Real.pi / 3) / (8 * Real.sqrt 2) ≤ (4 * Real.pi / 3) / ZLattice.covolume L := by
    gcongr
  exact heq.trans_le hdiv

end MakaiBallLower

/-! ### 4. FCC and BCC Lattices and Sharp Equality -/

section FCCAndBCC

private noncomputable def fccVec (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun k : Fin 3 ↦ if k.val + i.val = 2 then 0 else 1 / Real.sqrt 2)

private noncomputable def bccVec (j : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun k : Fin 3 ↦ if k.val + j.val = 2 then -Real.sqrt 2 else Real.sqrt 2)

private lemma ofLp_fccVec (i k : Fin 3) :
    WithLp.ofLp (fccVec i) k = if k.val + i.val = 2 then 0 else 1 / Real.sqrt 2 := rfl

private lemma ofLp_bccVec (j k : Fin 3) :
    WithLp.ofLp (bccVec j) k = if k.val + j.val = 2 then -Real.sqrt 2 else Real.sqrt 2 := rfl

private lemma bccVec_eq_col (j : Fin 3) :
    bccVec j = WithLp.toLp 2 ((Real.sqrt 2 •
      Matrix.of (fun i k : Fin 3 ↦ if i.val + k.val = 2 then (-1 : ℝ) else 1)).col j) := by
  ext k
  fin_cases j <;> fin_cases k <;> simp [bccVec, Matrix.of_apply]

private lemma bccVec_eq_sqrt_two_smul_bccSuperbase (j : Fin 3) :
    bccVec j = Real.sqrt 2 • bccSuperbase j.succ := by
  rw [bccSuperbase_def]
  ext k
  fin_cases j <;> fin_cases k <;> simp [bccVec]

private lemma inner_fccVec (i j : Fin 3) :
    ⟪fccVec i, fccVec j⟫ = if i = j then 1 else 1 / 2 := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  fin_cases i <;> fin_cases j <;>
    simp only [PiLp.inner_apply, Fin.sum_univ_three, ofLp_fccVec, RCLike.inner_apply,
      conj_trivial] <;>
    norm_num <;>
    field_simp [hsqrt] <;>
    linarith [Real.mul_self_sqrt zero_le_two]

private lemma inner_fccVec_bccVec (i j : Fin 3) :
    ⟪fccVec i, bccVec j⟫ = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [PiLp.inner_apply, Fin.sum_univ_three, ofLp_fccVec, ofLp_bccVec, RCLike.inner_apply,
      conj_trivial] <;>
    norm_num

private lemma linearIndependent_fccVec : LinearIndependent ℝ fccVec := by
  rw [Fintype.linearIndependent_iff]; intro g hg j
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪v, bccVec j⟫) hg
  rw [sum_inner, inner_zero_left] at h0
  simp only [inner_smul_left, RCLike.conj_to_real, inner_fccVec_bccVec, mul_ite, mul_zero] at h0
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
  exact (mul_eq_zero.mp h0).resolve_right two_ne_zero

private lemma linearIndependent_bccVec : LinearIndependent ℝ bccVec := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪fccVec i, v⟫) hg
  rw [inner_sum, inner_zero_right] at h0
  simp only [inner_smul_right, inner_fccVec_bccVec, mul_ite, mul_zero] at h0
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h0
  exact (mul_eq_zero.mp h0).resolve_right two_ne_zero

private noncomputable def fccBasis : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Basis.mk linearIndependent_fccVec (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card linearIndependent_fccVec, Fintype.card_fin,
      finrank_euclideanSpace_fin])).ge

private noncomputable def bccBasis : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Basis.mk linearIndependent_bccVec (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card linearIndependent_bccVec, Fintype.card_fin,
      finrank_euclideanSpace_fin])).ge

/-- The unit-normalized face-centered cubic (FCC) lattice `M₀ ⊆ ℝ³` spanned by
`(1 / √2)(1, 1, 0)`, `(1 / √2)(1, 0, 1)`, and `(1 / √2)(0, 1, 1)`, scaled to minimal nonzero
vector norm `1` and covolume `1 / √2`. -/
noncomputable def fccLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℤ (Set.range fun i : Fin 3 ↦
    WithLp.toLp 2 (fun k : Fin 3 ↦ if k.val + i.val = 2 then 0 else 1 / Real.sqrt 2))

/-- Definitional unfolding of `ZLattice.fccLattice`. -/
theorem fccLattice_def :
    fccLattice = Submodule.span ℤ (Set.range fun i : Fin 3 ↦
      WithLp.toLp 2 (fun k : Fin 3 ↦ if k.val + i.val = 2 then 0 else 1 / Real.sqrt 2)) := by
  rfl

private lemma fccLattice_eq_span_fccBasis :
    fccLattice = Submodule.span ℤ (Set.range fccBasis) := by
  have hcoe : (⇑fccBasis : Fin 3 → EuclideanSpace ℝ (Fin 3)) = fccVec := Basis.coe_mk _ _
  rw [fccLattice_def, hcoe]; rfl

/-- `ZLattice.fccLattice` is discrete. -/
instance instDiscreteTopologyFccLattice : DiscreteTopology fccLattice := by
  rw [fccLattice_eq_span_fccBasis]; infer_instance

/-- `ZLattice.fccLattice` is a full `ℤ`-lattice in `EuclideanSpace ℝ (Fin 3)`. -/
instance instIsZLatticeFccLattice : IsZLattice ℝ fccLattice := by
  refine ⟨?_⟩; rw [fccLattice_eq_span_fccBasis]; exact ZSpan.span_top fccBasis

/-- The `√2`-scaled body-centered cubic (BCC) lattice `L_BCC ⊆ ℝ³` generated by the columns of
`√2 • Matrix.of (fun i k : Fin 3 ↦ if i.val + k.val = 2 then (-1 : ℝ) else 1)`, namely
`√2(1, 1, -1)`, `√2(1, -1, 1)`, and `√2(-1, 1, 1)`. This lattice is `√2` times the integer BCC
lattice generated by `bccSuperbase` (covolume `8√2`), scaled specifically so that
`bccLattice + Metric.closedBall 0 1` attains Makai's sharp minimal non-separable density
`π / (6√2)`. -/
noncomputable def bccLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℤ (Set.range fun j : Fin 3 ↦
    WithLp.toLp 2 ((Real.sqrt 2 •
      Matrix.of (fun i k : Fin 3 ↦ if i.val + k.val = 2 then (-1 : ℝ) else 1)).col j))

/-- Definitional unfolding of `ZLattice.bccLattice`. -/
theorem bccLattice_def :
    bccLattice = Submodule.span ℤ (Set.range fun j : Fin 3 ↦
      WithLp.toLp 2 ((Real.sqrt 2 •
        Matrix.of (fun i k : Fin 3 ↦ if i.val + k.val = 2 then (-1 : ℝ) else 1)).col j)) := by
  rfl

private lemma bccLattice_eq_span_bccVec :
    bccLattice = Submodule.span ℤ (Set.range bccVec) := by
  rw [bccLattice_def]; congr 1; ext x; simp [bccVec_eq_col]

private lemma bccLattice_eq_span_bccBasis :
    bccLattice = Submodule.span ℤ (Set.range bccBasis) := by
  have hcoe : (⇑bccBasis : Fin 3 → EuclideanSpace ℝ (Fin 3)) = bccVec := Basis.coe_mk _ _
  rw [bccLattice_eq_span_bccVec, hcoe]

/-- `ZLattice.bccLattice` is discrete. -/
instance instDiscreteTopologyBccLattice : DiscreteTopology bccLattice := by
  rw [bccLattice_eq_span_bccBasis]; infer_instance

/-- `ZLattice.bccLattice` is a full `ℤ`-lattice in `EuclideanSpace ℝ (Fin 3)`. -/
instance instIsZLatticeBccLattice : IsZLattice ℝ bccLattice := by
  refine ⟨?_⟩; rw [bccLattice_eq_span_bccBasis]; exact ZSpan.span_top bccBasis

/-- `fun i ↦ √2 • bccSuperbase i` is an obtuse superbase of `ZLattice.bccLattice`. -/
theorem isObtuseSuperbase_bccLattice :
    IsObtuseSuperbase bccLattice (fun i ↦ Real.sqrt 2 • bccSuperbase i) := by
  have hmap : (Submodule.span ℤ (Set.range fun a : Fin 3 ↦ bccSuperbase a.succ)).map
      ((LinearMap.lsmul ℝ (EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)).restrictScalars ℤ) =
      bccLattice := by
    rw [Submodule.map_span, bccLattice_eq_span_bccVec]
    congr 1; ext x
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, LinearMap.coe_restrictScalars,
      LinearMap.lsmul_apply]
    exact exists_congr fun a ↦ by rw [bccVec_eq_sqrt_two_smul_bccSuperbase]
  rw [← hmap]
  exact isObtuseSuperbase_bccSuperbase.smul_pos (Real.sqrt_pos.mpr zero_lt_two)

/-- `bccLattice` equals `2 • fccLattice^∨`. -/
theorem bccLattice_eq_two_smul_dual_fccLattice :
    bccLattice = (2 : ℝ) • ZLattice.dual fccLattice := by
  have hdual_basis :
      LinearMap.BilinForm.dualBasis (innerₗ _) TauCeti.nondegenerate_inner fccBasis =
        fun j : Fin 3 ↦ (1 / 2 : ℝ) • bccVec j := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]; intro i j
    have hfcc : fccBasis j = fccVec j := congrFun (Basis.coe_mk _ _) j
    rw [innerₗ_apply_apply, hfcc, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm, inner_fccVec_bccVec]
    split_ifs <;> norm_num
  have hdual_fcc : ZLattice.dual fccLattice =
      Submodule.span ℤ (Set.range fun j : Fin 3 ↦ (1 / 2 : ℝ) • bccVec j) := by
    rw [fccLattice_eq_span_fccBasis, ZLattice.dual_span_basis, hdual_basis]
  rw [hdual_fcc, bccLattice_eq_span_bccVec]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨j, rfl⟩
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨(1 / 2 : ℝ) • bccVec j, Submodule.subset_span ⟨j, rfl⟩, ?_⟩
    rw [smul_smul, mul_one_div_cancel two_ne_zero, one_smul]
  · suffices h : ∀ y ∈ Submodule.span ℤ (Set.range fun j : Fin 3 ↦ (1 / 2 : ℝ) • bccVec j),
        (2 : ℝ) • y ∈ Submodule.span ℤ (Set.range bccVec) by
      rintro _ ⟨y, hy, rfl⟩; exact h y hy
    intro y hy
    induction hy using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨j, rfl⟩ := hu
      rw [smul_smul, mul_one_div_cancel two_ne_zero, one_smul]
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add u₁ u₂ _ _ hu₁ hu₂ => rw [smul_add]; exact Submodule.add_mem _ hu₁ hu₂
    | smul c u _ hu => rw [smul_comm]; exact Submodule.smul_mem _ c hu

/-- The dual of `bccLattice` is `(1 / 2) • fccLattice`. -/
theorem dual_bccLattice :
    ZLattice.dual bccLattice = (1 / 2 : ℝ) • fccLattice := by
  rw [bccLattice_eq_two_smul_dual_fccLattice, ZLattice.dual_smul _ two_ne_zero,
    ZLattice.dual_dual, one_div]

private lemma one_le_norm_sq_of_mem_fccLattice {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ fccLattice) (hw0 : w ≠ 0) : (1 : ℝ) ≤ ‖w‖ ^ 2 := by
  rw [fccLattice_eq_span_fccBasis] at hw
  choose z hz using (fccBasis.mem_span_iff_repr_mem ℤ w).mp hw
  let a : ℤ := z 0
  let b : ℤ := z 1
  let c : ℤ := z 2
  have hw_eq : w = (a : ℝ) • fccVec 0 + (b : ℝ) • fccVec 1 + (c : ℝ) • fccVec 2 := by
    have hsum := fccBasis.sum_repr w; rw [Fin.sum_univ_three] at hsum
    have hfcc : ∀ i : Fin 3, fccBasis i = fccVec i := congrFun (Basis.coe_mk _ _)
    rw [← hsum]
    simp only [hfcc, ← hz 0, ← hz 1, ← hz 2, algebraMap_int_eq, eq_intCast, a, b, c]
  have hnorm_sq : ‖w‖ ^ 2 = ((a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c : ℤ) : ℝ) := by
    rw [hw_eq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, inner_fccVec]
    norm_num; ring
  have habc_ne : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
    rintro ⟨ha, hb, hc⟩; apply hw0; rw [hw_eq, ha, hb, hc]; simp
  have htwo_pos : (0 : ℤ) < 2 * (a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c) := by
    rw [show 2 * (a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c) =
      (a + b) ^ 2 + (a + c) ^ 2 + (b + c) ^ 2 by ring]
    rcases eq_or_lt_of_le
      (by positivity : (0 : ℤ) ≤ (a + b) ^ 2 + (a + c) ^ 2 + (b + c) ^ 2) with h0 | hpos
    · exfalso
      have hab0 : a + b = 0 := by
        nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b + c)]
      have hac0 : a + c = 0 := by
        nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b + c)]
      have hbc0 : b + c = 0 := by
        nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b + c)]
      exact habc_ne ⟨by omega, by omega, by omega⟩
    · exact hpos
  rw [hnorm_sq]
  exact_mod_cast Int.add_one_le_iff.mpr
    (by omega : (0 : ℤ) < a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c)

/-- The covolume of `fccLattice` is `1 / √2`. -/
theorem covolume_fccLattice : ZLattice.covolume fccLattice = 1 / Real.sqrt 2 := by
  have hsq : ZLattice.covolume fccLattice ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    rw [fccLattice_eq_span_fccBasis, ZLattice.covolume_span_sq_eq_det_gram fccBasis,
      Matrix.det_fin_three]
    have hfcc : ∀ i : Fin 3, fccBasis i = fccVec i := congrFun (Basis.coe_mk _ _)
    simp only [Matrix.gram_apply, hfcc, inner_fccVec]
    norm_num [Real.sq_sqrt zero_le_two]
  exact (pow_left_inj₀ (ZLattice.covolume_pos fccLattice volume).le (by positivity)
    two_ne_zero).mp hsq

/-- The covolume of `bccLattice` is `8 * √2`. -/
theorem covolume_bccLattice : ZLattice.covolume bccLattice = 8 * Real.sqrt 2 := by
  rw [bccLattice_eq_two_smul_dual_fccLattice,
    ZLattice.covolume_smul (ZLattice.dual fccLattice) volume,
    finrank_euclideanSpace_fin, ZLattice.covolume_dual fccLattice, covolume_fccLattice,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  norm_num

/-- `bccLattice + Metric.closedBall 0 1` is non-separable in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isNonSeparable_bccLattice_closedBall :
    IsNonSeparable bccLattice (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have hB : Convex.IsConvexBody (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Convex.isConvexBody_closedBall 0 zero_lt_one
  rw [isNonSeparable_iff_one_le_latticeWidth hB bccLattice]
  obtain ⟨u₀, hu₀, hu₀_ne⟩ := exists_ne_zero_mem_dual bccLattice
  refine le_csInf ⟨directionalWidth (Metric.closedBall 0 1) u₀, u₀, hu₀, hu₀_ne, rfl⟩ ?_
  rintro w ⟨u, huL, hu0, rfl⟩
  rw [dual_bccLattice] at huL
  obtain ⟨x, hxL, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp huL
  have hx_norm : (1 : ℝ) ≤ ‖x‖ ^ 2 :=
    one_le_norm_sq_of_mem_fccLattice hxL (fun h ↦ hu0 (by simp [h]))
  have hx1 : (1 : ℝ) ≤ ‖x‖ := by nlinarith [norm_nonneg x]
  rw [directionalWidth_closedBall_zero_one, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

/-- The lattice translate density of `bccLattice` and `Metric.closedBall 0 1` equals
`π / (6 * √2)`. -/
theorem latticeTranslateDensity_bccLattice_closedBall :
    latticeTranslateDensity bccLattice (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      Real.pi / (6 * Real.sqrt 2) := by
  rw [latticeTranslateDensity_def, volume_real_closedBall_three (by simp), covolume_bccLattice]
  ring

/-- **Makai's Sharp Ball Bound in Dimension Three (1978)**: the minimal non-separable density of
the closed unit ball in `EuclideanSpace ℝ (Fin 3)` equals `π / (6 * √2)`. -/
theorem minNonSeparableDensity_closedBall_three :
    minNonSeparableDensity (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      Real.pi / (6 * Real.sqrt 2) := by
  refine le_antisymm ?_ ?_
  · exact (minNonSeparableDensity_le_latticeTranslateDensity bccLattice
      isNonSeparable_bccLattice_closedBall).trans_eq
      latticeTranslateDensity_bccLattice_closedBall
  · rw [minNonSeparableDensity_def]
    refine le_csInf ⟨Real.pi / (6 * Real.sqrt 2), bccLattice, inferInstance, inferInstance,
      isNonSeparable_bccLattice_closedBall, latticeTranslateDensity_bccLattice_closedBall.symm⟩ ?_
    rintro d ⟨L, hLd, hLz, hns, rfl⟩
    exact pi_div_six_sqrt_two_le_latticeTranslateDensity_closedBall (by simp) L hns

end FCCAndBCC

end ZLattice
