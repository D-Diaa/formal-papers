module

public import PaperLib.KnotTheory.Khovanov.LittleBox

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Disjoint Center Extensions on Cube Boundaries

This module constructs Lipschitz, fiberwise-disjoint extensions of center point families from the
cube boundary `∂([0, 1]^r)` to the closed cube `[0, 1]^r` inside `[δ, 1 - δ]^K` whenever
`1 ≤ r < K`, via radial cone extensions and a Baire category avoidance argument, working under
standard Lean axioms.

## Main definitions

* `PaperLib.KhovanovHomotopy.cubeToBall`, `PaperLib.KhovanovHomotopy.ballToCube`: inverse affine
  rescaling maps between the unit cube `[0, 1]^r` and the unit `ℓ^∞`-ball `[-1, 1]^r`.

## Main results

* `PaperLib.KhovanovHomotopy.ballToCube_cubeToBall`,
  `PaperLib.KhovanovHomotopy.cubeToBall_ballToCube`,
  `PaperLib.KhovanovHomotopy.lipschitzWith_cubeToBall`,
  `PaperLib.KhovanovHomotopy.lipschitzWith_ballToCube`: mutual inverse identities and global
  bi-Lipschitz bounds (`2` and `2⁻¹`) for `cubeToBall` and `ballToCube`.
* `PaperLib.KhovanovHomotopy.cubeToBall_mem_closedBall_iff`,
  `PaperLib.KhovanovHomotopy.cubeToBall_mem_sphere_iff`: identifications of
  `PaperLib.KhovanovHomotopy.unitCubeSet r` and `PaperLib.KhovanovHomotopy.cubeBoundarySet r`
  (`1 ≤ r`) with the closed unit `ℓ^∞`-ball and unit `ℓ^∞`-sphere.
* `PaperLib.KhovanovHomotopy.exists_center_extension`: Lipschitz, `src`-fiberwise disjoint
  extension of center families from `PaperLib.KhovanovHomotopy.cubeBoundarySet r` to
  `PaperLib.KhovanovHomotopy.unitCubeSet r` inside `[δ, 1 - δ]^K` whenever `1 ≤ r < K`.

## References

* T. Lawson, R. Lipshitz, and S. Sarkar, *Khovanov homotopy type, Burnside category and products*,
  Geom. Topol. 24 (2020), doi:10.2140/gt.2020.24.623.
* R. Lipshitz and S. Sarkar, *A Khovanov stable homotopy type*, J. Amer. Math. Soc. 27 (2014),
  983–1042.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal Topology unitInterval

namespace PaperLib.KhovanovHomotopy

/-- Affine rescaling `[0, 1]^r → [-1, 1]^r` mapping `unitCubeSet r` onto the unit `ℓ∞`-ball. -/
def cubeToBall (r : ℕ) (t : Fin r → ℝ) : Fin r → ℝ := fun j ↦ 2 * t j - 1

/-- Inverse affine rescaling `[-1, 1]^r → [0, 1]^r`. -/
def ballToCube (r : ℕ) (x : Fin r → ℝ) : Fin r → ℝ := fun j ↦ (x j + 1) / 2

/-- Coordinate evaluation of `cubeToBall`. -/
theorem cubeToBall_apply (r : ℕ) (t : Fin r → ℝ) (j : Fin r) :
    cubeToBall r t j = 2 * t j - 1 := by rfl

/-- Coordinate evaluation of `ballToCube`. -/
theorem ballToCube_apply (r : ℕ) (x : Fin r → ℝ) (j : Fin r) :
    ballToCube r x j = (x j + 1) / 2 := by rfl

/-- Left inverse identity `ballToCube r (cubeToBall r t) = t`. -/
@[simp] theorem ballToCube_cubeToBall (r : ℕ) (t : Fin r → ℝ) :
    ballToCube r (cubeToBall r t) = t := by ext j; simp [ballToCube, cubeToBall]

/-- Right inverse identity `cubeToBall r (ballToCube r x) = x`. -/
@[simp] theorem cubeToBall_ballToCube (r : ℕ) (x : Fin r → ℝ) :
    cubeToBall r (ballToCube r x) = x := by ext j; simp [ballToCube, cubeToBall]; ring

/-- Global `2`-Lipschitz bound for `cubeToBall r`. -/
theorem lipschitzWith_cubeToBall (r : ℕ) : LipschitzWith 2 (cubeToBall r) :=
  LipschitzWith.of_dist_le_mul fun t s ↦ (dist_pi_le_iff (by positivity)).2 fun j ↦ by
    rw [Real.dist_eq, show cubeToBall r t j - cubeToBall r s j = 2 * (t j - s j)
      from by simp [cubeToBall]; ring, abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist t s j) zero_le_two

/-- Global `(1/2)`-Lipschitz bound for `ballToCube r`. -/
theorem lipschitzWith_ballToCube (r : ℕ) : LipschitzWith (2⁻¹ : ℝ≥0) (ballToCube r) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ (dist_pi_le_iff (by positivity)).2 fun j ↦ by
    rw [Real.dist_eq, show ballToCube r x j - ballToCube r y j = (2 : ℝ)⁻¹ * (x j - y j)
      from by simp [ballToCube]; ring, abs_mul, abs_of_pos (by norm_num)]
    push_cast; exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (by norm_num)

/-- `cubeToBall r t` lies in `closedBall 0 1` iff `t ∈ unitCubeSet r`. -/
theorem cubeToBall_mem_closedBall_iff {r : ℕ} {t : Fin r → ℝ} :
    cubeToBall r t ∈ Metric.closedBall (0 : Fin r → ℝ) 1 ↔ t ∈ unitCubeSet r := by
  simp only [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one,
    Real.norm_eq_abs, cubeToBall_apply, mem_unitCubeSet_iff, Set.mem_Icc]
  exact forall_congr' fun j ↦ by
    rw [abs_le]; exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- `cubeToBall r t` lies on `sphere 0 1` iff `t ∈ cubeBoundarySet r` (for `1 ≤ r`). -/
theorem cubeToBall_mem_sphere_iff {r : ℕ} (hr : 1 ≤ r) {t : Fin r → ℝ} :
    cubeToBall r t ∈ Metric.sphere (0 : Fin r → ℝ) 1 ↔ t ∈ cubeBoundarySet r := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩; simp only [Metric.mem_sphere, dist_zero_right]
  have hnorm (x : Fin r → ℝ) : ‖x‖ = 1 ↔ (∀ j, |x j| ≤ 1) ∧ ∃ j, |x j| = 1 := by
    refine ⟨fun hx ↦ ⟨fun j ↦ by simpa using (norm_le_pi_norm x j).trans_eq hx, ?_⟩,
      fun ⟨hle, j, hj⟩ ↦ le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
        simpa using hle i) (by simpa [hj] using norm_le_pi_norm x j)⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin r)) (‖x ·‖₊)
    have hx1 : ‖x‖₊ = 1 := NNReal.coe_eq_one.mp hx
    rw [Pi.nnNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hj] at hx1
    exact ⟨j, by simpa using congrArg ((↑) : ℝ≥0 → ℝ) hx1⟩
  rw [hnorm (cubeToBall r t), mem_cubeBoundarySet_iff, mem_unitCubeSet_iff]
  refine and_congr (forall_congr' fun j ↦ by
    simp only [cubeToBall_apply, Set.mem_Icc, abs_le]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩)
    (exists_congr fun j ↦ by
      simp only [cubeToBall_apply, abs_eq zero_le_one]
      exact ⟨fun h ↦ h.elim (fun _ ↦ .inr (by linarith)) (fun _ ↦ .inl (by linarith)),
        fun h ↦ h.elim (fun _ ↦ .inr (by linarith)) (fun _ ↦ .inl (by linarith))⟩)

private lemma lipschitzOnWith_add' {α E : Type*} [PseudoMetricSpace α] [NormedAddCommGroup E]
    {Kf Kg : ℝ≥0} {f g : α → E} {s : Set α} (hf : LipschitzOnWith Kf f s)
    (hg : LipschitzOnWith Kg g s) : LipschitzOnWith (Kf + Kg) (fun x ↦ f x + g x) s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    have := hf.dist_le_mul x hx y hy; have := hg.dist_le_mul x hx y hy
    rw [dist_eq_norm] at *; rw [add_sub_add_comm]; push_cast
    exact (norm_add_le _ _).trans (by linarith)

private lemma lipschitzOnWith_sub' {α E : Type*} [PseudoMetricSpace α] [NormedAddCommGroup E]
    {Kf Kg : ℝ≥0} {f g : α → E} {s : Set α} (hf : LipschitzOnWith Kf f s)
    (hg : LipschitzOnWith Kg g s) : LipschitzOnWith (Kf + Kg) (fun x ↦ f x - g x) s := by
  simpa [sub_eq_add_neg] using lipschitzOnWith_add' hf hg.neg

private lemma lipschitzOnWith_smul_of_bounded' {α E : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ka Kf Ma Mf : ℝ≥0} {a : α → ℝ} {f : α → E}
    {s : Set α} (ha : LipschitzOnWith Ka a s) (hf : LipschitzOnWith Kf f s)
    (hba : ∀ x ∈ s, |a x| ≤ Ma) (hbf : ∀ x ∈ s, ‖f x‖ ≤ Mf) :
    LipschitzOnWith (Ka * Mf + Ma * Kf) (fun x ↦ a x • f x) s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [dist_eq_norm, show a x • f x - a y • f y = (a x - a y) • f x + a y • (f x - f y)
      from by rw [sub_smul, smul_sub]; abel]
    have h1 : ‖(a x - a y) • f x + a y • (f x - f y)‖ ≤
        |a x - a y| * ‖f x‖ + |a y| * ‖f x - f y‖ :=
      (norm_add_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])
    have h2 : |a x - a y| * ‖f x‖ + |a y| * ‖f x - f y‖ ≤
        ((Ka : ℝ) * dist x y) * (Mf : ℝ) + (Ma : ℝ) * ((Kf : ℝ) * dist x y) := by
      gcongr; exacts [by simpa [Real.dist_eq] using ha.dist_le_mul x hx y hy, hbf x hx,
        hba y hy, by simpa [dist_eq_norm] using hf.dist_le_mul x hx y hy]
    exact (h1.trans h2).trans_eq (by push_cast; ring)

private lemma lipschitzOnWith_inv_one_sub_norm {r : ℕ} {R : ℝ} (hR : R < 1) :
    LipschitzOnWith (Real.toNNReal ((1 - R) ^ 2)⁻¹)
      (fun x : Fin r → ℝ ↦ (1 - ‖x‖)⁻¹) (Metric.closedBall (0 : Fin r → ℝ) R) := by
  refine LipschitzOnWith.of_dist_le' fun x hx y hy ↦ ?_
  have h1R : 0 < 1 - R := sub_pos.mpr hR
  have h1x : 1 - R ≤ 1 - ‖x‖ := sub_le_sub_left (by simpa [dist_zero_right] using hx) 1
  have h1y : 1 - R ≤ 1 - ‖y‖ := sub_le_sub_left (by simpa [dist_zero_right] using hy) 1
  rw [Real.dist_eq, inv_sub_inv (h1R.trans_le h1x).ne' (h1R.trans_le h1y).ne', abs_div]
  refine (div_le_div₀ (dist_nonneg (x := x) (y := y)) ?_ (sq_pos_of_pos h1R) ?_).trans_eq
    (by simp [div_eq_inv_mul])
  · simpa [dist_eq_norm, show (1 - ‖y‖) - (1 - ‖x‖) = ‖x‖ - ‖y‖ from by ring] using
      abs_norm_sub_norm_le x y
  · rw [abs_of_pos (mul_pos (h1R.trans_le h1x) (h1R.trans_le h1y)), sq]
    exact mul_le_mul h1x h1y h1R.le (h1R.trans_le h1x).le

private lemma inv_norm_smul_mem_sphere {r : ℕ} {x : Fin r → ℝ} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin r → ℝ) 1 := by
  simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private def coneExtend {r K : ℕ} (p : Fin K → ℝ) (g : (Fin r → ℝ) → (Fin K → ℝ))
    (x : Fin r → ℝ) : Fin K → ℝ := if x = 0 then p else p + ‖x‖ • (g (‖x‖⁻¹ • x) - p)

private lemma coneExtend_of_mem_sphere {r K : ℕ} (p : Fin K → ℝ)
    (g : (Fin r → ℝ) → (Fin K → ℝ)) {x : Fin r → ℝ}
    (hx : x ∈ Metric.sphere (0 : Fin r → ℝ) 1) : coneExtend p g x = g x := by
  have hxnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  simp [coneExtend, show x ≠ 0 from fun h ↦ by simp [h] at hxnorm, hxnorm]

private lemma lipschitzWith_coneExtend {r K : ℕ} {p : Fin K → ℝ}
    {g : (Fin r → ℝ) → (Fin K → ℝ)} {Lg : ℝ≥0}
    (hg : LipschitzOnWith Lg g (Metric.sphere (0 : Fin r → ℝ) 1))
    (hbd : ∀ y ∈ Metric.sphere (0 : Fin r → ℝ) 1, ‖g y - p‖ ≤ 1) :
    LipschitzWith (1 + 2 * Lg) (coneExtend p g) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hzero (z : Fin r → ℝ) : ‖coneExtend p g z - p‖ ≤ ‖z‖ := by
    by_cases hz : z = 0
    · simp [coneExtend, hz]
    · simpa [coneExtend, hz, norm_smul] using
        mul_le_of_le_one_right (norm_nonneg z) (hbd _ (inv_norm_smul_mem_sphere hz))
  rw [show dist (coneExtend p g x) (coneExtend p g y) =
    ‖(coneExtend p g x - p) - (coneExtend p g y - p)‖ from by rw [dist_eq_norm]; congr 1; abel]
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · subst hx hy; simp
  · subst hx; rw [show coneExtend p g 0 = p from by simp [coneExtend], sub_self, zero_sub,
      norm_neg, dist_zero_left]
    push_cast; exact (hzero y).trans (by nlinarith [Lg.coe_nonneg, norm_nonneg y])
  · subst hy; rw [show coneExtend p g 0 = p from by simp [coneExtend], sub_self, sub_zero,
      dist_zero_right]
    push_cast; exact (hzero x).trans (by nlinarith [Lg.coe_nonneg, norm_nonneg x])
  · have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hynorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    let u := ‖x‖⁻¹ • x; let v := ‖y‖⁻¹ • y
    have huv : ‖y‖ * ‖u - v‖ ≤ 2 * ‖x - y‖ := by
      have hid : ‖y‖ • (u - v) = ((‖y‖ - ‖x‖) * ‖x‖⁻¹) • x + (x - y) := by
        simp only [u, v, smul_sub, smul_smul, mul_inv_cancel₀ hynorm, one_smul, sub_mul,
          mul_inv_cancel₀ hxnorm, sub_smul]; abel
      rw [show ‖y‖ * ‖u - v‖ = ‖‖y‖ • (u - v)‖ from by rw [norm_smul, norm_norm], hid]
      have htri := norm_add_le (((‖y‖ - ‖x‖) * ‖x‖⁻¹) • x) (x - y)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        mul_assoc, inv_mul_cancel₀ hxnorm, mul_one, abs_sub_comm] at htri
      linarith [abs_norm_sub_norm_le x y]
    rw [show (coneExtend p g x - p) - (coneExtend p g y - p) =
      (‖x‖ - ‖y‖) • (g u - p) + ‖y‖ • (g u - g v) from by
        simp only [coneExtend, hx, hy, ↓reduceIte, add_sub_cancel_left, u, v, sub_smul,
          smul_sub]; abel]
    have h1 : ‖(‖x‖ - ‖y‖) • (g u - p) + ‖y‖ • (g u - g v)‖ ≤
        |‖x‖ - ‖y‖| * ‖g u - p‖ + ‖y‖ * ‖g u - g v‖ :=
      (norm_add_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])
    have h2 : |‖x‖ - ‖y‖| * ‖g u - p‖ + ‖y‖ * ‖g u - g v‖ ≤
        ‖x - y‖ * 1 + ‖y‖ * ((Lg : ℝ) * ‖u - v‖) := by
      gcongr; exacts [abs_norm_sub_norm_le x y, hbd u (inv_norm_smul_mem_sphere hx), by
        simpa [dist_eq_norm] using
          hg.dist_le_mul u (inv_norm_smul_mem_sphere hx) v (inv_norm_smul_mem_sphere hy)]
    push_cast; exact (h1.trans h2).trans (by rw [dist_eq_norm]; nlinarith [Lg.coe_nonneg])

private lemma dense_compl_image_closedBall_of_lipschitzOn {r K : ℕ} (hrK : r < K)
    {R : ℝ} (hR : 0 ≤ R) {L : ℝ≥0} {f : (Fin r → ℝ) → (Fin K → ℝ)}
    (hf : LipschitzOnWith L f (Metric.closedBall (0 : Fin r → ℝ) R)) :
    Dense ((f '' Metric.closedBall (0 : Fin r → ℝ) R)ᶜ) := by
  rw [Metric.dense_iff]
  intro y ε hε
  by_contra hnone
  push Not at hnone
  have hcover : ∀ z ∈ Metric.ball y ε, z ∈ f '' Metric.closedBall (0 : Fin r → ℝ) R := by
    intro z hz
    by_contra hnot
    exact (Set.eq_empty_iff_forall_notMem.mp hnone z) ⟨hz, hnot⟩
  let D : ℝ := 2 * R + 1
  have hD : 0 < D := by dsimp [D]; linarith
  let C : ℕ := ⌈((L : ℝ) * D + 1) / ε⌉₊ + 1
  have hC_pos : 0 < C := Nat.succ_pos _
  have hC_gt : ((L : ℝ) * D + 1) / ε < (C : ℝ) := by
    have hle : ((L : ℝ) * D + 1) / ε ≤ (⌈((L : ℝ) * D + 1) / ε⌉₊ : ℝ) := Nat.le_ceil _
    dsimp [C]; push_cast; linarith
  have hLD_lt : (L : ℝ) * D < (C : ℝ) * ε := by
    have hmul := (div_lt_iff₀ hε).mp hC_gt
    linarith
  let M : ℕ := C ^ r + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let N : ℕ := C * M
  have hN_pos : 0 < N := Nat.mul_pos hC_pos hM_pos
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let g (a : Fin K → Fin M) : Fin K → ℝ :=
    fun k ↦ y k - ε / 2 + ε * ((a k : ℕ) : ℝ) / (M : ℝ)
  have hg_mem (a : Fin K → Fin M) : g a ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro k
    have ha1 : ((a k : ℕ) : ℝ) < (M : ℝ) := Nat.cast_lt.mpr (a k).isLt
    have hfrac0 : 0 ≤ ε * ((a k : ℕ) : ℝ) / (M : ℝ) := by positivity
    have hfrac1 : ε * ((a k : ℕ) : ℝ) / (M : ℝ) < ε := by
      rw [div_lt_iff₀ hM_posR]; nlinarith
    rw [Real.dist_eq, abs_lt]
    dsimp [g]; constructor <;> linarith
  have hg_sep {a b : Fin K → Fin M} (hab : a ≠ b) : ε / (M : ℝ) ≤ dist (g a) (g b) := by
    have hex : ∃ k : Fin K, a k ≠ b k := by
      by_contra h; push Not at h; exact hab (funext h)
    rcases hex with ⟨k, hk⟩
    have hdiff : (1 : ℝ) ≤ |((a k : ℕ) : ℝ) - ((b k : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt
      · have hle : ((a k : ℕ) : ℝ) + 1 ≤ ((b k : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : ((b k : ℕ) : ℝ) + 1 ≤ ((a k : ℕ) : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hk_eq : dist (g a k) (g b k) =
        (ε / (M : ℝ)) * |((a k : ℕ) : ℝ) - ((b k : ℕ) : ℝ)| := by
      rw [Real.dist_eq]; dsimp [g]
      rw [show y k - ε / 2 + ε * ((a k : ℕ) : ℝ) / (M : ℝ) -
          (y k - ε / 2 + ε * ((b k : ℕ) : ℝ) / (M : ℝ)) =
          (ε / (M : ℝ)) * (((a k : ℕ) : ℝ) - ((b k : ℕ) : ℝ)) from by ring,
        abs_mul, abs_of_pos (div_pos hε hM_posR)]
    exact (le_mul_of_one_le_right (div_pos hε hM_posR).le hdiff).trans
      (hk_eq.symm ▸ dist_le_pi_dist (g a) (g b) k)
  choose x hxB hfx using fun a ↦ hcover (g a) (hg_mem a)
  let idx (a : Fin K → Fin M) : Fin r → Fin N := fun j ↦
    ⟨⌊((x a j + R) / D) * (N : ℝ)⌋₊, by
      have hxj : |x a j| ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
          (norm_le_pi_norm (x a) j).trans
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hxB a)
      have hnum_lt : x a j + R < D := by dsimp [D]; linarith [(abs_le.mp hxj).2]
      have hdiv_lt : (x a j + R) / D < 1 := (div_lt_one hD).mpr hnum_lt
      exact (Nat.floor_lt' hN_pos.ne').mpr (by nlinarith)⟩
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    by_contra hne
    have hdist_x : dist (x a) (x b) ≤ D / (N : ℝ) := by
      rw [dist_pi_le_iff (div_nonneg hD.le hN_posR.le)]
      intro j
      have hj : ⌊((x a j + R) / D) * (N : ℝ)⌋₊ = ⌊((x b j + R) / D) * (N : ℝ)⌋₊ :=
        congrArg Fin.val (congrFun hab j)
      have ha_nn : 0 ≤ ((x a j + R) / D) * (N : ℝ) := by
        have hxj : |x a j| ≤ R := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm (x a) j).trans
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hxB a)
        exact mul_nonneg (div_nonneg (by linarith [(abs_le.mp hxj).1]) hD.le) hN_posR.le
      have hb_nn : 0 ≤ ((x b j + R) / D) * (N : ℝ) := by
        have hxj : |x b j| ≤ R := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm (x b) j).trans
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hxB b)
        exact mul_nonneg (div_nonneg (by linarith [(abs_le.mp hxj).1]) hD.le) hN_posR.le
      have ha1 := Nat.floor_le ha_nn
      have ha2 := Nat.lt_floor_add_one (((x a j + R) / D) * (N : ℝ))
      have hb1 := Nat.floor_le hb_nn
      have hb2 := Nat.lt_floor_add_one (((x b j + R) / D) * (N : ℝ))
      rw [hj] at ha1 ha2
      have habs : |((x a j + R) / D) * (N : ℝ) - ((x b j + R) / D) * (N : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      rw [show ((x a j + R) / D) * (N : ℝ) - ((x b j + R) / D) * (N : ℝ) =
          (x a j - x b j) * ((N : ℝ) / D) from by ring, abs_mul,
        abs_of_pos (div_pos hN_posR hD)] at habs
      rw [Real.dist_eq, le_div_iff₀ hN_posR]
      have hmul : |x a j - x b j| * ((N : ℝ) / D) * D ≤ 1 * D :=
        mul_le_mul_of_nonneg_right habs hD.le
      rw [mul_assoc, div_mul_cancel₀ _ hD.ne', one_mul] at hmul
      exact hmul
    have hfg : dist (g a) (g b) ≤ (L : ℝ) * (D / (N : ℝ)) := by
      rw [← hfx a, ← hfx b]
      exact (hf.dist_le_mul (x a) (hxB a) (x b) (hxB b)).trans
        (mul_le_mul_of_nonneg_left hdist_x L.coe_nonneg)
    have hsep := hg_sep hne
    have hlt : (L : ℝ) * (D / (N : ℝ)) < ε / (M : ℝ) := by
      rw [show (N : ℝ) = (C : ℝ) * (M : ℝ) from by dsimp [N]; push_cast; rfl,
        show (L : ℝ) * (D / ((C : ℝ) * (M : ℝ))) = ((L : ℝ) * D / (C : ℝ)) / (M : ℝ) from by ring]
      exact div_lt_div_of_pos_right ((div_lt_iff₀ (Nat.cast_pos.mpr hC_pos)).mpr
        (by linarith)) hM_posR
    linarith
  have hcard := Fintype.card_le_of_injective idx hidx_inj
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard
  have hgt : N ^ r < M ^ K := by
    calc N ^ r = C ^ r * M ^ r := by dsimp [N]; rw [mul_pow]
      _ < M * M ^ r := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hM_pos r)
      _ = M ^ (r + 1) := by rw [pow_succ']
      _ ≤ M ^ K := Nat.pow_le_pow_right hM_pos hrK
  exact (hcard.trans_lt hgt).false

private lemma exists_coneExtend_avoiding {r K : ℕ} (hrK : r < K) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) {Idx : Type*} [Finite Idx] {Lprev Lg : ℝ≥0}
    (prev : Idx → (Fin r → ℝ) → (Fin K → ℝ))
    (hprev : ∀ i, LipschitzOnWith Lprev (prev i) (Metric.closedBall (0 : Fin r → ℝ) 1))
    (g : (Fin r → ℝ) → (Fin K → ℝ))
    (hg_lip : LipschitzOnWith Lg g (Metric.sphere (0 : Fin r → ℝ) 1))
    (hg_box : ∀ y ∈ Metric.sphere (0 : Fin r → ℝ) 1, ∀ k, δ ≤ g y k ∧ g y k ≤ 1 - δ)
    (hg_ne : ∀ y ∈ Metric.sphere (0 : Fin r → ℝ) 1, ∀ i, g y ≠ prev i y) :
    ∃ (h : (Fin r → ℝ) → (Fin K → ℝ)) (Lh : ℝ≥0),
      (∀ y ∈ Metric.sphere (0 : Fin r → ℝ) 1, h y = g y) ∧
      (∀ x ∈ Metric.closedBall (0 : Fin r → ℝ) 1, ∀ k, δ ≤ h x k ∧ h x k ≤ 1 - δ) ∧
      LipschitzWith Lh h ∧ (∀ x ∈ Metric.closedBall (0 : Fin r → ℝ) 1, ∀ i, h x ≠ prev i x) := by
  let h0 := coneExtend 0 g
  have h0_lip : LipschitzWith (1 + 2 * Lg) h0 := lipschitzWith_coneExtend hg_lip fun y hy ↦ by
    rw [sub_zero, pi_norm_le_iff_of_nonneg zero_le_one]; intro k
    have := hg_box y hy k; rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  let B (n : ℕ) : Set (Fin r → ℝ) := Metric.closedBall 0 (1 - ((n : ℝ) + 2)⁻¹)
  let psi i x := (1 - ‖x‖)⁻¹ • (prev i x - h0 x)
  have hopen_dense (p : Idx × ℕ) :
      IsOpen ((psi p.1 '' B p.2)ᶜ) ∧ Dense ((psi p.1 '' B p.2)ᶜ) := by
    rcases p with ⟨i, n⟩
    let R : ℝ := 1 - ((n : ℝ) + 2)⁻¹; have hR_lt : R < 1 := sub_lt_self 1 (by positivity)
    have hR_nn : 0 ≤ R := sub_nonneg.mpr
      ((inv_le_one₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2 (by linarith))
    have hB_sub : B n ⊆ Metric.closedBall (0 : Fin r → ℝ) 1 :=
      Metric.closedBall_subset_closedBall hR_lt.le
    have hdiff_lip :=
      lipschitzOnWith_sub' ((hprev i).mono hB_sub) (h0_lip.lipschitzOnWith.mono hB_sub)
    have h01 : (0 : Fin r → ℝ) ∈ B n := Metric.mem_closedBall_self hR_nn
    have hdiff_bd x (hx : x ∈ B n) :
        ‖prev i x - h0 x‖ ≤ ((‖prev i 0 - h0 0‖₊ + (Lprev + (1 + 2 * Lg)) : ℝ≥0) : ℝ) := by
      have hx1 : dist x 0 ≤ 1 := hB_sub hx
      have hd := hdiff_lip.dist_le_mul x hx 0 h01; rw [dist_eq_norm] at hd; push_cast at hd
      have := norm_le_norm_sub_add (prev i x - h0 x) (prev i 0 - h0 0)
      push_cast; nlinarith [Lprev.coe_nonneg, Lg.coe_nonneg]
    have hinv_bd x (hx : x ∈ B n) : |(1 - ‖x‖)⁻¹| ≤ ((n + 2 : ℕ) : ℝ≥0) := by
      have hxR : ‖x‖ ≤ R := by simpa [B, R, dist_zero_right] using hx
      rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (sub_pos.mpr hR_lt) (sub_le_sub_left hxR 1)))]
      exact (inv_anti₀ (sub_pos.mpr hR_lt) (sub_le_sub_left hxR 1)).trans_eq
        (by dsimp [R]; ring_nf; rw [inv_inv]; push_cast; ring)
    have hpsi_lip := lipschitzOnWith_smul_of_bounded' (lipschitzOnWith_inv_one_sub_norm hR_lt)
      hdiff_lip hinv_bd hdiff_bd
    have hclosed : IsClosed (psi i '' B n) :=
      ((isCompact_closedBall (0 : Fin r → ℝ) R).image_of_continuousOn
        hpsi_lip.continuousOn).isClosed
    exact ⟨hclosed.isOpen_compl,
      dense_compl_image_closedBall_of_lipschitzOn hrK hR_nn hpsi_lip⟩
  have hdense : Dense (⋂ p : Idx × ℕ, (psi p.1 '' B p.2)ᶜ) :=
    dense_iInter_of_isOpen (fun p ↦ (hopen_dense p).1) (fun p ↦ (hopen_dense p).2)
  have hU_open : IsOpen (Set.pi Set.univ fun _ : Fin K ↦ Set.Ioo δ (1 - δ)) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hU_ne : (Set.pi Set.univ fun _ : Fin K ↦ Set.Ioo δ (1 - δ)).Nonempty :=
    ⟨fun _ ↦ 1 / 2, fun _ _ ↦ ⟨hδ1, by linarith⟩⟩
  obtain ⟨p, hpU, hp_good⟩ := hdense.inter_open_nonempty _ hU_open hU_ne
  have hpbad : p ∉ ⋃ i : Idx, ⋃ n : ℕ, psi i '' B n := by
    simp only [Set.mem_iUnion, not_exists]
    intro i n hmem
    exact (Set.mem_iInter.mp hp_good (i, n)) hmem
  have hp_box k : δ ≤ p k ∧ p k ≤ 1 - δ :=
    ⟨(hpU k (Set.mem_univ k)).1.le, (hpU k (Set.mem_univ k)).2.le⟩
  refine ⟨coneExtend p g, 1 + 2 * Lg, fun y hy ↦ coneExtend_of_mem_sphere p g hy,
    fun x hx k ↦ ?_, lipschitzWith_coneExtend hg_lip fun y hy ↦ ?_, fun x hx i ↦ ?_⟩
  · by_cases hx0 : x = 0
    · subst hx0; simpa [coneExtend] using hp_box k
    · have hnorm_le : ‖x‖ ≤ 1 := by simpa [dist_zero_right] using hx
      have := hg_box _ (inv_norm_smul_mem_sphere hx0) k; have := hp_box k
      rw [show coneExtend p g x k = (1 - ‖x‖) * p k + ‖x‖ * g (‖x‖⁻¹ • x) k
        from by simp [coneExtend, hx0]; ring]
      exact ⟨by nlinarith [norm_nonneg x], by nlinarith [norm_nonneg x]⟩
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k
    have := hg_box y hy k; have := hp_box k
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  · rcases lt_or_eq_of_le (by simpa [dist_zero_right] using hx : ‖x‖ ≤ 1) with hx_lt | hx_eq
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx_lt)
      have hxBn : x ∈ B n := by
        have hinv : ((n : ℝ) + 2)⁻¹ ≤ 1 / ((n : ℝ) + 1) :=
          one_div ((n : ℝ) + 1) ▸ inv_anti₀ (by positivity) (by linarith)
        simp only [B, Metric.mem_closedBall, dist_zero_right]; linarith
      intro heq
      have hp_eq : psi i x = p := by
        have hsub : coneExtend p g x - h0 x = (1 - ‖x‖) • p := by
          by_cases hx0 : x = 0
          · subst hx0; simp [coneExtend, h0]
          · simp only [coneExtend, h0, hx0, ↓reduceIte, sub_zero, zero_add, smul_sub, sub_smul,
              one_smul]; abel
        simp only [psi]; rw [← heq, hsub, smul_smul, inv_mul_cancel₀ (sub_pos.mpr hx_lt).ne',
          one_smul]
      exact hpbad (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨n, x, hxBn, hp_eq⟩⟩)
    · have hxsph : x ∈ Metric.sphere (0 : Fin r → ℝ) 1 := by simpa [dist_zero_right] using hx_eq
      rw [coneExtend_of_mem_sphere p g hxsph]; exact hg_ne x hxsph i

/-- Extension of a `src`-fiberwise disjoint Lipschitz center family from `cubeBoundarySet r` to
`unitCubeSet r` inside `[δ, 1 - δ]^K` whenever `1 ≤ r < K`. -/
theorem exists_center_extension {r K : ℕ} (hrK : r < K) (hr : 1 ≤ r)
    {A X : Type*} [Finite A] (src : A → X) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {L : ℝ≥0} (c_bdry : A → (Fin r → ℝ) → (Fin K → ℝ))
    (hc_lip : ∀ a, LipschitzOnWith L (c_bdry a) (cubeBoundarySet r))
    (hc_box : ∀ t ∈ cubeBoundarySet r, ∀ a k, δ ≤ c_bdry a t k ∧ c_bdry a t k ≤ 1 - δ)
    (hc_ne : ∀ t ∈ cubeBoundarySet r, ∀ a₁ a₂,
      a₁ ≠ a₂ → src a₁ = src a₂ → c_bdry a₁ t ≠ c_bdry a₂ t) :
    ∃ (c : A → (Fin r → ℝ) → (Fin K → ℝ)) (Lc : ℝ≥0),
      (∀ t ∈ cubeBoundarySet r, ∀ a, c a t = c_bdry a t) ∧
      (∀ t ∈ unitCubeSet r, ∀ a k, δ ≤ c a t k ∧ c a t k ≤ 1 - δ) ∧
      (∀ a, LipschitzOnWith Lc (c a) (unitCubeSet r)) ∧
      (∀ t ∈ unitCubeSet r, ∀ a₁ a₂, a₁ ≠ a₂ → src a₁ = src a₂ → c a₁ t ≠ c a₂ t) := by
  classical
  cases nonempty_fintype A
  suffices hS : ∀ S : Finset A, ∃ (c : A → (Fin r → ℝ) → (Fin K → ℝ)) (Lc : ℝ≥0),
      (∀ a ∈ S, ∀ t ∈ cubeBoundarySet r, c a t = c_bdry a t) ∧
      (∀ a ∈ S, ∀ t ∈ unitCubeSet r, ∀ k, δ ≤ c a t k ∧ c a t k ≤ 1 - δ) ∧
      (∀ a ∈ S, LipschitzOnWith Lc (c a) (unitCubeSet r)) ∧
      (∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ ≠ a₂ → src a₁ = src a₂ →
        ∀ t ∈ unitCubeSet r, c a₁ t ≠ c a₂ t) by
    obtain ⟨c, Lc, h1, h2, h3, h4⟩ := hS Finset.univ
    exact ⟨c, Lc, fun t ht a ↦ h1 a (Finset.mem_univ a) t ht,
      fun t ht a k ↦ h2 a (Finset.mem_univ a) t ht k, fun a ↦ h3 a (Finset.mem_univ a),
      fun t ht a₁ a₂ hne hsrc ↦ h4 a₁ (Finset.mem_univ a₁) a₂ (Finset.mem_univ a₂) hne hsrc t ht⟩
  intro S; induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ _ ↦ 0, 0, by simp, by simp, by simp, by simp⟩
  | @insert a S ha ih =>
    rcases ih with ⟨c, Lc, hc1, hc2, hc3, hc4⟩
    have hneS : ∀ b ∈ S, b ≠ a := fun b hb heq ↦ ha (heq ▸ hb)
    let Idx := {b : S // src b.1 = src a}; let prev (i : Idx) x := c i.1.1 (ballToCube r x)
    have hb2c_cube {x} (hx : x ∈ Metric.closedBall (0 : Fin r → ℝ) 1) :
        ballToCube r x ∈ unitCubeSet r := by
      rwa [← cubeToBall_mem_closedBall_iff, cubeToBall_ballToCube]
    have hb2c_bd {y} (hy : y ∈ Metric.sphere (0 : Fin r → ℝ) 1) :
        ballToCube r y ∈ cubeBoundarySet r := by
      rwa [← cubeToBall_mem_sphere_iff hr, cubeToBall_ballToCube]
    have hprev (i : Idx) : LipschitzOnWith (Lc * 2⁻¹) (prev i) (Metric.closedBall 0 1) :=
      (hc3 i.1.1 i.1.2).comp (lipschitzWith_ballToCube r).lipschitzOnWith fun _ hx ↦ hb2c_cube hx
    let g y := c_bdry a (ballToCube r y)
    have hg_lip : LipschitzOnWith (L * 2⁻¹) g (Metric.sphere 0 1) :=
      (hc_lip a).comp (lipschitzWith_ballToCube r).lipschitzOnWith fun _ hy ↦ hb2c_bd hy
    have hg_ne y (hy : y ∈ Metric.sphere (0 : Fin r → ℝ) 1) (i : Idx) : g y ≠ prev i y := by
      have hmem := hb2c_bd hy
      rw [show prev i y = c i.1.1 (ballToCube r y) from rfl, hc1 i.1.1 i.1.2 _ hmem]
      exact hc_ne _ hmem a i.1.1 (hneS i.1.1 i.1.2).symm i.2.symm
    obtain ⟨h, Lh, hh_sph, hh_box, hh_lip, hh_ne⟩ := exists_coneExtend_avoiding hrK hδ0 hδ1
      prev hprev g hg_lip (fun y hy k ↦ hc_box (ballToCube r y) (hb2c_bd hy) a k) hg_ne
    let cnew t := h (cubeToBall r t)
    refine ⟨Function.update c a cnew, max Lc (Lh * 2), ?_, ?_, ?_, ?_⟩
    · intro b hb t ht; rcases Finset.mem_insert.mp hb with rfl | hbS
      · simp [cnew, hh_sph _ ((cubeToBall_mem_sphere_iff hr).mpr ht), g, ballToCube_cubeToBall]
      · simp [hneS b hbS, hc1 b hbS t ht]
    · intro b hb t ht k; rcases Finset.mem_insert.mp hb with rfl | hbS
      · simpa [cnew] using hh_box (cubeToBall r t) (cubeToBall_mem_closedBall_iff.mpr ht) k
      · simpa [hneS b hbS] using hc2 b hbS t ht k
    · intro b hb; rcases Finset.mem_insert.mp hb with rfl | hbS
      · simp only [Function.update_self]
        change LipschitzOnWith (max Lc (Lh * 2)) (h ∘ cubeToBall r) (unitCubeSet r)
        exact ((hh_lip.comp (lipschitzWith_cubeToBall r)).lipschitzOnWith).weaken (le_max_right _ _)
      · simpa [hneS b hbS] using (hc3 b hbS).weaken (le_max_left _ (Lh * 2))
    · intro a₁ ha₁ a₂ ha₂ hne hsrc t ht
      rcases Finset.mem_insert.mp ha₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp ha₂ with rfl | h2
      · exact absurd rfl hne
      · simpa [hne.symm, cnew, prev, ballToCube_cubeToBall] using
          hh_ne (cubeToBall r t) (cubeToBall_mem_closedBall_iff.mpr ht) ⟨⟨a₂, h2⟩, hsrc.symm⟩
      · have hneq :=
          hh_ne (cubeToBall r t) (cubeToBall_mem_closedBall_iff.mpr ht) ⟨⟨a₁, h1⟩, hsrc⟩
        simpa [hne, cnew, prev, ballToCube_cubeToBall] using hneq.symm
      · simpa [hneS a₁ h1, hneS a₂ h2] using hc4 a₁ h1 a₂ h2 hne hsrc t ht

end PaperLib.KhovanovHomotopy

end
