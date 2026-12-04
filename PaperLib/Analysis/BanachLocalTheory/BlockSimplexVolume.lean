module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Volume of Block $\ell_1 / \ell_\infty$ Simplices

For integers $m, n \ge 0$ and radius $R \ge 0$, the **block $\ell_1$-of-$\ell_\infty$ simplex** in
$(\mathbb{R}^n)^m \cong \mathrm{Fin}\, m \to \mathrm{Fin}\, n \to \mathbb{R}$ is the convex
polytope
\[
  \Delta_{m, n}(R) \coloneqq \Bigl\{ x = (x_1, \dots, x_m) \in (\mathbb{R}^n)^m :
    \sum_{a=1}^m \|x_a\|_{\infty} \le R \Bigr\}.
\]
Under standard Lean axioms, this module computes its exact Lebesgue volume by induction on $m$ via
Fubini's theorem and the polynomial Beta integral
$\int_0^1 t^a (1 - t)^b \, dt = a! \, b! / (a + b + 1)!$, yielding
$R^{mn} (2^n n!)^m / (mn)!$. For all integers $m, n \ge 1$ and $R \ge 0$, combining
$n! \ge (n / e)^n$ with $(mn)! \le (mn)^{mn}$ and canceling $n$ yields the general normalized
volume-radius lower bound $\mathrm{vol}(\Delta_{m, n}(R))^{1 / (mn)} \ge \frac{2}{e m} R$.

## Main definitions

- `PaperLib.MeasureTheory.blockSupSimplex`: the block $\ell_1$-of-$\ell_\infty$ simplex
  `{x : Fin m → Fin n → ℝ | ∑ a : Fin m, ‖x a‖ ≤ R}`.

## Main results

- `PaperLib.MeasureTheory.blockSupSimplex_def`, `PaperLib.MeasureTheory.mem_blockSupSimplex`,
  `PaperLib.MeasureTheory.mem_blockSupSimplex_iff_piLp_top`,
  `PaperLib.MeasureTheory.zero_mem_blockSupSimplex`,
  `PaperLib.MeasureTheory.isClosed_blockSupSimplex`,
  `PaperLib.MeasureTheory.measurableSet_blockSupSimplex`: unfolding, `PiLp ⊤` norm compatibility,
  nonemptiness, closedness, and measurability API.
- `PaperLib.MeasureTheory.volume_blockSupSimplex`,
  `PaperLib.MeasureTheory.volume_real_blockSupSimplex`,
  `PaperLib.MeasureTheory.volume_real_sum_supNorm_le`: exact Lebesgue measure and real volume
  formulas for `PaperLib.MeasureTheory.blockSupSimplex m n R`.
- `PaperLib.MeasureTheory.volume_real_blockSupSimplex_rpow_lower_bound`: the normalized
  $1 / (m * n)$-power volume lower bound `(2 / (Real.exp 1 * (m : ℝ))) * R ≤`
  `(volume.real (blockSupSimplex m n R)) ^ (1 / ((m * n : ℕ) : ℝ))` for `m ≥ 1`, `n ≥ 1`, and
  `R ≥ 0`.

## References

* K. Ball, *Volume ratios and a reverse isoperimetric inequality*, J. London Math. Soc. (1991),
  doi:10.1112/jlms/s2-44.2.351.
* J. Bourgain and V. D. Milman, *New volume ratio properties for convex symmetric bodies in
  $\mathbb{R}^n$*, Invent. Math. (1987), doi:10.1007/bf01388911.
* G. Pisier, *The Volume of Convex Bodies and Banach Space Geometry*, Cambridge University Press,
  1989, doi:10.1017/cbo9780511662454.
* R. Schneider, *Convex Bodies: The Brunn--Minkowski Theory*, Cambridge University Press, 2013,
  doi:10.1017/cbo9781139003858.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLib.MeasureTheory

section Definition

/-- The block $\ell_1$-of-$\ell_\infty$ simplex of radius `R` in `Fin m → Fin n → ℝ`,
consisting of all `m`-tuples of `n`-vectors whose $\ell_\infty$ norms sum to at most `R`. -/
noncomputable def blockSupSimplex (m n : ℕ) (R : ℝ) : Set (Fin m → Fin n → ℝ) :=
  {x | ∑ a : Fin m, ‖x a‖ ≤ R}

/-- Unfolding identity for `PaperLib.MeasureTheory.blockSupSimplex`. -/
theorem blockSupSimplex_def (m n : ℕ) (R : ℝ) :
    blockSupSimplex m n R = {x : Fin m → Fin n → ℝ | ∑ a : Fin m, ‖x a‖ ≤ R} := by
  rfl

/-- Membership criterion for `PaperLib.MeasureTheory.blockSupSimplex`. -/
@[simp, grind =]
theorem mem_blockSupSimplex {m n : ℕ} {R : ℝ} {x : Fin m → Fin n → ℝ} :
    x ∈ blockSupSimplex m n R ↔ ∑ a : Fin m, ‖x a‖ ≤ R := by
  rfl

/-- Compatibility of `PaperLib.MeasureTheory.blockSupSimplex` membership with the `PiLp ⊤` norm
on each `n`-dimensional block. -/
theorem mem_blockSupSimplex_iff_piLp_top {m n : ℕ} {R : ℝ} {x : Fin m → Fin n → ℝ} :
    x ∈ blockSupSimplex m n R ↔
      ∑ a : Fin m, ‖(WithLp.toLp ⊤ (x a) : PiLp ⊤ (fun _ : Fin n ↦ ℝ))‖ ≤ R := by
  have hnorm : ∀ u : Fin n → ℝ,
      ‖(WithLp.toLp ⊤ u : PiLp ⊤ (fun _ : Fin n ↦ ℝ))‖ = ‖u‖ :=
    fun u ↦ (PiLp.equivₗᵢ (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ)).symm.norm_map u
  simp only [mem_blockSupSimplex]
  simp_rw [hnorm]

/-- For nonnegative `R`, the origin belongs to
`PaperLib.MeasureTheory.blockSupSimplex m n R`. -/
theorem zero_mem_blockSupSimplex {m n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (0 : Fin m → Fin n → ℝ) ∈ blockSupSimplex m n R := by
  simpa [mem_blockSupSimplex] using hR

/-- `PaperLib.MeasureTheory.blockSupSimplex m n R` is closed in `Fin m → Fin n → ℝ`. -/
theorem isClosed_blockSupSimplex (m n : ℕ) (R : ℝ) : IsClosed (blockSupSimplex m n R) := by
  rw [blockSupSimplex_def]
  exact isClosed_le (by fun_prop) continuous_const

/-- `PaperLib.MeasureTheory.blockSupSimplex m n R` is measurable. -/
theorem measurableSet_blockSupSimplex (m n : ℕ) (R : ℝ) :
    MeasurableSet (blockSupSimplex m n R) :=
  (isClosed_blockSupSimplex m n R).measurableSet

end Definition

section Helpers

private theorem intervalIntegral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      ((a.factorial : ℝ) * (b.factorial : ℝ)) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero,
      Nat.factorial_zero, Nat.cast_one, add_zero, Nat.factorial_succ, Nat.cast_mul]
    push_cast; field_simp
  | succ b ih =>
    let u : ℝ → ℝ := fun t ↦ t ^ (a + 1) / ((a + 1 : ℕ) : ℝ)
    let v : ℝ → ℝ := fun t ↦ (1 - t) ^ (b + 1)
    let v' : ℝ → ℝ := fun t ↦ -(((b + 1 : ℕ) : ℝ) * (1 - t) ^ b)
    have ha_ne : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero a)
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (t ^ a) t := fun t _ ↦ by
      convert (hasDerivAt_pow (a + 1) t).div_const ((a + 1 : ℕ) : ℝ) using 1
      push_cast; field_simp
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := fun t _ ↦ by
      refine ((hasDerivAt_pow (b + 1) (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)).congr_deriv
        ?_
      dsimp only [v']; push_cast; ring
    have hu' : IntervalIntegrable (fun t : ℝ ↦ t ^ a) volume 0 1 :=
      (continuous_pow a).intervalIntegrable 0 1
    have hv' : IntervalIntegrable v' volume 0 1 :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow b)).neg.intervalIntegrable
        0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hbdry : u 1 * v 1 - u 0 * v 0 = 0 := by
      simp [u, v, zero_pow (Nat.succ_ne_zero a), zero_pow (Nat.succ_ne_zero b)]
    have hleft :
        ∫ t in (0 : ℝ)..1, u t * v' t =
          -(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) *
            ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b) := by
      have hfn : (fun t ↦ u t * v' t) =
          fun t ↦ -((((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * (t ^ (a + 1) * (1 - t) ^ b)) := by
        ext t; simp only [u, v']; ring
      rw [hfn, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    have hstep :
        ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1) =
          (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) *
            ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b := by
      change ∫ t in (0 : ℝ)..1, t ^ a * v t = _
      rw [hbdry, hleft, zero_sub] at hibp; linarith
    rw [hstep, ih (a + 1), show a + 1 + b + 1 = a + (b + 1) + 1 by ring,
      Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have hf1 : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)
    have hf2 : ((a + (b + 1) + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp

private theorem intervalIntegral_pow_mul_sub_pow (a b : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ s in (0 : ℝ)..R, s ^ a * (R - s) ^ b =
      R ^ (a + b + 1) *
        (((a.factorial : ℝ) * (b.factorial : ℝ)) / ((a + b + 1).factorial : ℝ)) := by
  rcases hR.eq_or_lt with rfl | hRpos
  · simp [zero_pow (Nat.succ_ne_zero (a + b))]
  · have hcomp := intervalIntegral.integral_comp_mul_left
      (fun s : ℝ ↦ s ^ a * (R - s) ^ b) (a := (0 : ℝ)) (b := 1) hRpos.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hfac :
        (fun t : ℝ ↦ (R * t) ^ a * (R - R * t) ^ b) =
          fun t : ℝ ↦ R ^ (a + b) * (t ^ a * (1 - t) ^ b) := by
      ext t
      rw [show R - R * t = R * (1 - t) by ring, mul_pow, mul_pow, pow_add]
      ring
    rw [hfac, intervalIntegral.integral_const_mul, intervalIntegral_pow_mul_one_sub_pow] at hcomp
    have hmul := congrArg (R * ·) hcomp.symm
    have hcancel :
        R * (R⁻¹ * ∫ s in (0 : ℝ)..R, s ^ a * (R - s) ^ b) =
          ∫ s in (0 : ℝ)..R, s ^ a * (R - s) ^ b := by field_simp [hRpos.ne']
    rw [hcancel] at hmul
    rw [hmul, pow_succ']
    ring

private theorem volume_supNorm_closedBall (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    volume {u : Fin n → ℝ | ‖u‖ ≤ R} = ENNReal.ofReal ((2 * R) ^ n) := by
  have hset :
      {u : Fin n → ℝ | ‖u‖ ≤ R} = Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-R) R) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
      pi_norm_le_iff_of_nonneg hR, Real.norm_eq_abs, abs_le]
  rw [hset, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * R)]

private theorem setLIntegral_ofReal_sub_norm_pow (n k : ℕ) (hk : 1 ≤ k) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ u in {u : Fin n → ℝ | ‖u‖ ≤ R}, ENNReal.ofReal ((R - ‖u‖) ^ k) =
      ENNReal.ofReal ((2 : ℝ) ^ n * (k : ℝ) *
        (R ^ (k + n) * (((k - 1).factorial : ℝ) * (n.factorial : ℝ) /
          ((k + n).factorial : ℝ)))) := by
  let B : Set (Fin n → ℝ) := {u | ‖u‖ ≤ R}
  have hB_meas : MeasurableSet B := (isClosed_le continuous_norm continuous_const).measurableSet
  let μB : Measure (Fin n → ℝ) := volume.restrict B
  let νR : Measure ℝ := volume.restrict (Set.Ioc 0 R)
  let F : (Fin n → ℝ) × ℝ → ℝ≥0∞ :=
    fun p ↦ if p.2 ≤ R - ‖p.1‖ then ENNReal.ofReal ((k : ℝ) * p.2 ^ (k - 1)) else 0
  have hF_meas : Measurable F := Measurable.ite
    (measurableSet_le measurable_snd (continuous_const.sub continuous_fst.norm).measurable)
    (ENNReal.continuous_ofReal.comp
      (continuous_const.mul (continuous_snd.pow (k - 1)))).measurable
    measurable_const
  have hlhs :
      (∫⁻ u, ∫⁻ s, F (u, s) ∂νR ∂μB) = ∫⁻ u in B, ENNReal.ofReal ((R - ‖u‖) ^ k) := by
    refine setLIntegral_congr_fun hB_meas fun u hu ↦ ?_
    have hsub_meas : MeasurableSet {s : ℝ | s ≤ R - ‖u‖} :=
      measurableSet_le measurable_id measurable_const
    have hF_ind : (fun s : ℝ ↦ F (u, s)) =
        {s : ℝ | s ≤ R - ‖u‖}.indicator (fun s ↦ ENNReal.ofReal ((k : ℝ) * s ^ (k - 1))) := by
      ext s; simp [F, Set.indicator]
    have hinter : {s : ℝ | s ≤ R - ‖u‖} ∩ Set.Ioc 0 R = Set.Ioc 0 (R - ‖u‖) := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans (sub_le_self R (norm_nonneg u))⟩⟩
    rw [hF_ind, lintegral_indicator hsub_meas]
    dsimp only [νR]
    rw [Measure.restrict_restrict hsub_meas, hinter]
    have hint_on : IntegrableOn (fun s : ℝ ↦ (k : ℝ) * s ^ (k - 1)) (Set.Ioc 0 (R - ‖u‖)) :=
      (continuous_const.mul (continuous_pow (k - 1))).integrableOn_Ioc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 (R - ‖u‖))] fun s : ℝ ↦ (k : ℝ) * s ^ (k - 1) :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hs.1.le _)
    have hkm : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
    have hk_ne_nat : k ≠ 0 := Nat.one_le_iff_ne_zero.1 hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk_ne_nat
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
      ← intervalIntegral.integral_of_le (sub_nonneg.2 hu), intervalIntegral.integral_const_mul,
      integral_pow, Nat.sub_add_cancel hk, zero_pow hk_ne_nat, sub_zero, hkm]
    congr 1; field_simp
  have hrhs : (∫⁻ s, ∫⁻ u, F (u, s) ∂μB ∂νR) =
      ENNReal.ofReal ((2 : ℝ) ^ n * (k : ℝ) *
        ∫ s in (0 : ℝ)..R, s ^ (k - 1) * (R - s) ^ n) := by
    have hinner : (∫⁻ s, ∫⁻ u, F (u, s) ∂μB ∂νR) =
        ∫⁻ s in Set.Ioc 0 R,
          ENNReal.ofReal ((2 : ℝ) ^ n * (k : ℝ) * (s ^ (k - 1) * (R - s) ^ n)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hset_meas : MeasurableSet {u : Fin n → ℝ | s ≤ R - ‖u‖} :=
        measurableSet_le measurable_const (continuous_const.sub continuous_norm).measurable
      have hF_ind : (fun u : Fin n → ℝ ↦ F (u, s)) =
          {u : Fin n → ℝ | s ≤ R - ‖u‖}.indicator
            (fun _ ↦ ENNReal.ofReal ((k : ℝ) * s ^ (k - 1))) := by
        ext u; simp [F, Set.indicator]
      have hinter : {u : Fin n → ℝ | s ≤ R - ‖u‖} ∩ B = {u : Fin n → ℝ | ‖u‖ ≤ R - s} := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B]
        exact ⟨fun ⟨h1, _⟩ ↦ by linarith, fun h1 ↦ ⟨by linarith, by linarith [hs.1]⟩⟩
      rw [hF_ind, lintegral_indicator hset_meas]
      dsimp only [μB]
      rw [Measure.restrict_restrict hset_meas, hinter, setLIntegral_const,
        volume_supNorm_closedBall n (sub_nonneg.2 hs.2),
        ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hs.1.le _)), mul_pow]
      congr 1; ring
    rw [hinner]
    have hint_on : IntegrableOn
        (fun s : ℝ ↦ (2 : ℝ) ^ n * (k : ℝ) * (s ^ (k - 1) * (R - s) ^ n)) (Set.Ioc 0 R) :=
      (continuous_const.mul ((continuous_pow (k - 1)).mul
        ((continuous_const.sub continuous_id).pow n))).integrableOn_Ioc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 R)]
        fun s : ℝ ↦ (2 : ℝ) ^ n * (k : ℝ) * (s ^ (k - 1) * (R - s) ^ n) :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ mul_nonneg (by positivity)
        (mul_nonneg (pow_nonneg hs.1.le _) (pow_nonneg (sub_nonneg.2 hs.2) _))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
      ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const_mul]
  rw [← hlhs, ← lintegral_prod (μ := μB) (ν := νR) F hF_meas.aemeasurable,
    lintegral_prod_symm (μ := μB) (ν := νR) F hF_meas.aemeasurable, hrhs,
    intervalIntegral_pow_mul_sub_pow (k - 1) n hR, show k - 1 + n + 1 = k + n by omega]

end Helpers

section VolumeFormula

/-- Exact Lebesgue measure of `PaperLib.MeasureTheory.blockSupSimplex m n R` for `0 ≤ R`:
`volume (blockSupSimplex m n R) =`
`ENNReal.ofReal (R ^ (m * n) * ((2 ^ n * n!) ^ m / (m * n)!))`. -/
theorem volume_blockSupSimplex (m n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    volume (blockSupSimplex m n R) =
      ENNReal.ofReal
        (R ^ (m * n) * (((2 : ℝ) ^ n * (n.factorial : ℝ)) ^ m / ((m * n).factorial : ℝ))) := by
  induction m generalizing R with
  | zero =>
    have huniv : blockSupSimplex 0 n R = Set.univ := by
      ext x; simpa [mem_blockSupSimplex] using hR
    have hpi : (Set.univ : Set (Fin 0 → Fin n → ℝ)) = Set.pi Set.univ (fun _ ↦ Set.univ) := by
      ext x; simp
    rw [huniv, hpi, volume_pi, Measure.pi_pi]; simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have huniv : blockSupSimplex (m + 1) 0 R = Set.univ := by
        ext x
        have hx : ∀ a : Fin (m + 1), ‖x a‖ = 0 := fun a ↦ by simp [Subsingleton.elim (x a) 0]
        simp [mem_blockSupSimplex, hx, hR]
      have hvol0 : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
        have hball := volume_supNorm_closedBall 0 (R := 0) le_rfl
        simp only [pow_zero, ENNReal.ofReal_one] at hball
        rwa [show {u : Fin 0 → ℝ | ‖u‖ ≤ 0} = Set.univ from by
          ext u; simp [Subsingleton.elim u 0]] at hball
      have hpi :
          (Set.univ : Set (Fin (m + 1) → Fin 0 → ℝ)) = Set.pi Set.univ (fun _ ↦ Set.univ) := by
        ext x; simp
      rw [huniv, hpi, volume_pi, Measure.pi_pi]; simp [hvol0]
    · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ (Fin n → ℝ)) 0
      let S : Set ((Fin n → ℝ) × (Fin m → Fin n → ℝ)) :=
        {p | ‖p.1‖ ≤ R ∧ p.2 ∈ blockSupSimplex m n (R - ‖p.1‖)}
      have hS_eq :
          S = {p : (Fin n → ℝ) × (Fin m → Fin n → ℝ) | ‖p.1‖ + ∑ a : Fin m, ‖p.2 a‖ ≤ R} := by
        ext ⟨u, y⟩; simp only [S, Set.mem_ofPred_eq, mem_blockSupSimplex]
        exact ⟨fun ⟨_, h2⟩ ↦ by linarith, fun hsum ↦
          have hy : 0 ≤ ∑ a : Fin m, ‖y a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          ⟨by linarith, by linarith⟩⟩
      have hS_meas : MeasurableSet S := by
        rw [hS_eq]; exact (isClosed_le (by fun_prop) continuous_const).measurableSet
      have hpre : e ⁻¹' S = blockSupSimplex (m + 1) n R := by
        ext x
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, mem_blockSupSimplex, e,
          MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, Fin.removeNth_zero,
          Fin.tail_def, Fin.sum_univ_succ]
        exact ⟨fun ⟨_, h2⟩ ↦ by linarith, fun hsum ↦
          have hy : 0 ≤ ∑ a : Fin m, ‖x a.succ‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          ⟨by linarith, by linarith⟩⟩
      have hvolS :
          volume (blockSupSimplex (m + 1) n R) = ∫⁻ u : Fin n → ℝ, volume (Prod.mk u ⁻¹' S) := by
        rw [← hpre,
          (volume_preserving_piFinSuccAbove _ 0).measure_preimage hS_meas.nullMeasurableSet]
        exact Measure.prod_apply hS_meas
      let B : Set (Fin n → ℝ) := {u | ‖u‖ ≤ R}
      have hB_meas : MeasurableSet B :=
        (isClosed_le continuous_norm continuous_const).measurableSet
      let C : ℝ := ((2 : ℝ) ^ n * (n.factorial : ℝ)) ^ m / ((m * n).factorial : ℝ)
      have hslice :
          volume (blockSupSimplex (m + 1) n R) =
            ∫⁻ u in B, ENNReal.ofReal ((R - ‖u‖) ^ (m * n) * C) := by
        rw [hvolS, ← lintegral_indicator hB_meas]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ B
        · have hpreu : Prod.mk u ⁻¹' S = blockSupSimplex m n (R - ‖u‖) := by
            ext y; simp [S, show ‖u‖ ≤ R from hu]
          rw [Set.indicator_of_mem hu, hpreu, ih (sub_nonneg.2 hu)]
        · have hpreu : Prod.mk u ⁻¹' S = ∅ := by ext y; simp [S, show ¬ ‖u‖ ≤ R from hu]
          rw [Set.indicator_of_notMem hu, hpreu, measure_empty]
      rw [hslice]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hC0 : C = 1 := by simp [C]
        simp only [zero_mul, pow_zero, one_mul, hC0, ENNReal.ofReal_one, setLIntegral_one]
        rw [volume_supNorm_closedBall n hR]; congr 1
        simp only [zero_add, one_mul, pow_one]
        have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
        field_simp; ring
      · let k : ℕ := m * n
        have hk : 1 ≤ k := Nat.mul_pos hm hn
        have hcongr :
            ∫⁻ u in B, ENNReal.ofReal ((R - ‖u‖) ^ k * C) =
              (∫⁻ u in B, ENNReal.ofReal ((R - ‖u‖) ^ k)) * ENNReal.ofReal C := by
          rw [setLIntegral_congr_fun hB_meas fun u hu ↦
            ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.2 hu) k)]
          exact lintegral_mul_const (ENNReal.ofReal C)
            (ENNReal.continuous_ofReal.comp
              ((continuous_const.sub continuous_norm).pow k)).measurable
        rw [hcongr, setLIntegral_ofReal_sub_norm_pow n k hk hR,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hidx : k + n = (m + 1) * n := by dsimp only [k]; ring
        have hk_fact : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
          rw [← Nat.cast_mul, Nat.mul_factorial_pred (Nat.one_le_iff_ne_zero.1 hk)]
        have hf_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
        rw [hidx]; dsimp only [C]
        rw [show (2 : ℝ) ^ n * (k : ℝ) * (R ^ ((m + 1) * n) * (((k - 1).factorial : ℝ) *
              (n.factorial : ℝ) / (((m + 1) * n).factorial : ℝ))) *
            (((2 : ℝ) ^ n * (n.factorial : ℝ)) ^ m / (k.factorial : ℝ)) =
          R ^ ((m + 1) * n) * ((((k : ℝ) * ((k - 1).factorial : ℝ)) / (k.factorial : ℝ)) *
            (((2 : ℝ) ^ n * (n.factorial : ℝ)) * ((2 : ℝ) ^ n * (n.factorial : ℝ)) ^ m /
              (((m + 1) * n).factorial : ℝ))) by ring,
          hk_fact, div_self hf_k, one_mul, ← pow_succ']

/-- Exact real Lebesgue volume of `PaperLib.MeasureTheory.blockSupSimplex m n R` for `0 ≤ R`:
`volume.real (blockSupSimplex m n R) = R ^ (m * n) * ((2 ^ n * n!) ^ m / (m * n)!)`. -/
theorem volume_real_blockSupSimplex (m n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (blockSupSimplex m n R) =
      R ^ (m * n) * (((2 : ℝ) ^ n * (n.factorial : ℝ)) ^ m / ((m * n).factorial : ℝ)) := by
  rw [measureReal_def, volume_blockSupSimplex m n hR, ENNReal.toReal_ofReal (by positivity)]

/-- Exact real Lebesgue volume of `{x : Fin m → Fin n → ℝ | ∑ a : Fin m, ‖x a‖ ≤ R}` for
`0 ≤ R`. -/
theorem volume_real_sum_supNorm_le (m n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    volume.real {x : Fin m → Fin n → ℝ | ∑ a : Fin m, ‖x a‖ ≤ R} =
      R ^ (m * n) * (((2 : ℝ) ^ n * (n.factorial : ℝ)) ^ m / ((m * n).factorial : ℝ)) := by
  rw [← blockSupSimplex_def]
  exact volume_real_blockSupSimplex m n hR

end VolumeFormula

section LowerBound

/-- For `m ≥ 1`, `n ≥ 1`, and `R ≥ 0`, the normalized `(m * n)`-dimensional volume radius of the
block $\ell_1$-of-$\ell_\infty$ simplex `PaperLib.MeasureTheory.blockSupSimplex m n R` satisfies
`(2 / (Real.exp 1 * (m : ℝ))) * R ≤`
`(volume.real (blockSupSimplex m n R)) ^ (1 / ((m * n : ℕ) : ℝ))`. -/
theorem volume_real_blockSupSimplex_rpow_lower_bound
    (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    (2 / (Real.exp 1 * (m : ℝ))) * R ≤
      (volume.real (blockSupSimplex m n R)) ^ (1 / ((m * n : ℕ) : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmn_ne : m * n ≠ 0 :=
    Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.1 hm) (Nat.one_le_iff_ne_zero.1 hn)
  have hfact_n : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
    have hexp := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
    rw [← Real.exp_one_pow n, div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos n))] at hexp
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) n)]; linarith
  have hnum : (2 * (n : ℝ) / Real.exp 1) ^ (m * n) ≤
      ((2 : ℝ) ^ n * (n.factorial : ℝ)) ^ m := by
    have h1 : (2 * ((n : ℝ) / Real.exp 1)) ^ n ≤ (2 : ℝ) ^ n * (n.factorial : ℝ) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hfact_n (by positivity)
    have h2 := pow_le_pow_left₀ (by positivity) h1 m
    rwa [← pow_mul, show 2 * ((n : ℝ) / Real.exp 1) = 2 * (n : ℝ) / Real.exp 1 by ring,
      mul_comm n m] at h2
  have hden : (((m * n).factorial : ℝ)) ≤ ((m * n : ℕ) : ℝ) ^ (m * n) := by
    exact_mod_cast Nat.factorial_le_pow (m * n)
  have hquot : ((2 * (n : ℝ) / Real.exp 1) / ((m * n : ℕ) : ℝ)) ^ (m * n) ≤
      ((2 : ℝ) ^ n * (n.factorial : ℝ)) ^ m / ((m * n).factorial : ℝ) := by
    rw [div_pow]
    exact div_le_div₀ (by positivity) hnum (Nat.cast_pos.2 (Nat.factorial_pos (m * n))) hden
  have hbase :
      (2 * (n : ℝ) / Real.exp 1) / ((m * n : ℕ) : ℝ) = 2 / (Real.exp 1 * (m : ℝ)) := by
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    push_cast
    field_simp
  have hvol_ge : ((2 / (Real.exp 1 * (m : ℝ))) * R) ^ (m * n) ≤
      volume.real (blockSupSimplex m n R) := by
    rw [volume_real_blockSupSimplex m n hR, mul_pow, mul_comm _ (R ^ (m * n)), ← hbase]
    exact mul_le_mul_of_nonneg_left hquot (by positivity)
  have hrpow := Real.rpow_le_rpow (by positivity) hvol_ge
    (by positivity : 0 ≤ 1 / ((m * n : ℕ) : ℝ))
  have hcast : (1 / ((m * n : ℕ) : ℝ)) = ((m * n : ℕ) : ℝ)⁻¹ := one_div _
  rwa [hcast, Real.pow_rpow_inv_natCast (by positivity) hmn_ne, ← hcast] at hrpow

end LowerBound

end PaperLib.MeasureTheory
