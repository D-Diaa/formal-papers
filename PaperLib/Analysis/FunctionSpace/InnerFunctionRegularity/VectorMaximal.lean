/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

/-!
# One-Dimensional Fefferman–Stein Vector-Valued Maximal Inequality for `1 / 2 < p < 1`

This module proves the one-dimensional Fefferman–Stein vector-valued Hardy–Littlewood maximal
inequality for the $\ell^2$-square function in the range $1 < 2 p < 2$ (equivalently
$1 / 2 < p < 1$): for any countable family of measurable functions
$g_k : \mathbb{R} \to [0, \infty]$,
$$\int_{\mathbb{R}} \Bigl(\sum_k M(g_k)(x)^2\Bigr)^p \, dx \le
  C(p) \int_{\mathbb{R}} \Bigl(\sum_k g_k(x)^2\Bigr)^p \, dx.$$

## Proof outline

1. For finite vectors $v : (\mathrm{Unit} \to \mathbb{R}) \to \ell^2(\mathrm{Fin}\ N)$, define
   the subadditive operator
   $T_N(v)(x) = \bigl(\sum_{i < N} M(\|v(\cdot)_i\|_e)(x)^2\bigr)^{1/2}$.
2. Establish the strong/weak $(2, 2)$ bound for $T_N$ with an $N$-independent constant from the
   scalar $L^2$ maximal inequality `TauCeti.lintegral_rpow_maximalFunction_le`.
3. Establish the weak $(1, 1)$ bound for $T_N$ with an $N$-independent constant via the
   Calderón–Zygmund decomposition `TauCeti.calderonZygmundCubes` of $\|v\|_e$ at height $r$:
   on the union $\Omega$ of Calderón–Zygmund cubes, average each coordinate over each cube;
   outside the threefold enlargement $\Omega^*$, the maximal function of the bad part is dominated
   by twice the maximal function of the averaged part, whose $\ell^2$-energy is controlled via
   Cauchy–Schwarz by $2 r \int \|v\|_e$.
4. Apply operator-level Marcinkiewicz interpolation
   (`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le`) between $p_0 = 1$ and $p_1 = 2$ at
   exponent $2 p \in (1, 2)$.
5. Transfer from `Unit → ℝ` to `ℝ` via `volume_preserving_funUnique Unit ℝ`, remove finiteness
   bounds by truncation + monotone convergence, and pass from finite families to countable families
   by monotone convergence.

## Main results

- `PaperLib.Analysis.InnerFunctionRegularity.lintegral_tsum_maximalFunction_sq_rpow_le`:
  the one-dimensional Fefferman–Stein $\ell^2$-maximal inequality for $1 / 2 < p < 1$.

## References

- C. Fefferman and E. M. Stein, *Some maximal inequalities*, Amer. J. Math. 93 (1971), 107–115.
  DOI: `10.2307/2373450`.
- L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249,
  Springer, 2014, Theorem 5.6.6. DOI: `10.1007/978-1-4939-1194-3`.
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal

section FiniteVector

/-! ### 1. Finite-dimensional vector maximal operator on `Unit → ℝ` -/

private noncomputable def vecMaxOp (N : ℕ) (v : (Unit → ℝ) → EuclideanSpace ℝ (Fin N))
    (x : Unit → ℝ) : ℝ≥0∞ :=
  (∑ i : Fin N, TauCeti.maximalFunction volume (fun y ↦ ‖v y i‖ₑ) x ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

private lemma measurable_vecMaxOp (N : ℕ) (v : (Unit → ℝ) → EuclideanSpace ℝ (Fin N)) :
    Measurable (vecMaxOp N v) := by
  refine Measurable.pow_const ?_ (1 / 2 : ℝ)
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (TauCeti.measurable_maximalFunction volume (fun y ↦ ‖v y i‖ₑ)).pow_const (2 : ℝ)

private lemma enorm_euclidean_sq {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    ‖u‖ₑ ^ (2 : ℝ) = ∑ i : Fin N, ‖u i‖ₑ ^ (2 : ℝ) := by
  have h1 : ‖u‖ ^ (2 : ℝ) = ∑ i : Fin N, ‖u i‖ ^ (2 : ℝ) := by
    simpa only [Real.rpow_two] using EuclideanSpace.norm_sq_eq u
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg u) (by norm_num), h1,
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]

private lemma enorm_coord_le_enorm {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ‖u i‖ₑ ≤ ‖u‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u i)

private lemma ennreal_l2_add_le {N : ℕ} (a b : Fin N → ℝ≥0∞) :
    (∑ i : Fin N, (a i + b i) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (∑ i : Fin N, a i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        (∑ i : Fin N, b i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  by_cases ha : ∃ i, a i = ⊤
  · obtain ⟨i, hi⟩ := ha
    have htop : (∑ j : Fin N, a j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ⊤ := by
      have h1 : a i ^ (2 : ℝ) ≤ ∑ j : Fin N, a j ^ (2 : ℝ) :=
        Finset.single_le_sum (f := fun j ↦ a j ^ (2 : ℝ)) (fun _ _ ↦ bot_le) (Finset.mem_univ i)
      rw [hi, ENNReal.top_rpow_of_pos (by norm_num)] at h1
      rw [top_le_iff.mp h1, ENNReal.top_rpow_of_pos (by norm_num)]
    rw [htop, top_add]
    exact le_top
  · by_cases hb : ∃ i, b i = ⊤
    · obtain ⟨i, hi⟩ := hb
      have htop : (∑ j : Fin N, b j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ⊤ := by
        have h1 : b i ^ (2 : ℝ) ≤ ∑ j : Fin N, b j ^ (2 : ℝ) :=
          Finset.single_le_sum (f := fun j ↦ b j ^ (2 : ℝ)) (fun _ _ ↦ bot_le)
            (Finset.mem_univ i)
        rw [hi, ENNReal.top_rpow_of_pos (by norm_num)] at h1
        rw [top_le_iff.mp h1, ENNReal.top_rpow_of_pos (by norm_num)]
      rw [htop, add_top]
      exact le_top
    · push Not at ha hb
      let u : EuclideanSpace ℝ (Fin N) :=
        (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i ↦ (a i).toReal)
      let w : EuclideanSpace ℝ (Fin N) :=
        (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i ↦ (b i).toReal)
      have hu : ∀ i, ‖u i‖ₑ = a i := fun i ↦ by
        simp [u, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ha i)]
      have hw : ∀ i, ‖w i‖ₑ = b i := fun i ↦ by
        simp [w, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (hb i)]
      have huw : ∀ i, ‖(u + w) i‖ₑ = a i + b i := fun i ↦ by
        have hnn : 0 ≤ (a i).toReal + (b i).toReal :=
          add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        simp [u, w, ← ofReal_norm, Real.norm_of_nonneg hnn,
          ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ha i), ENNReal.ofReal_toReal (hb i)]
      have hnorm : ∀ z : EuclideanSpace ℝ (Fin N),
          (∑ i : Fin N, ‖z i‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖z‖ₑ := fun z ↦ by
        rw [← enorm_euclidean_sq z, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
          ENNReal.rpow_one]
      have h1 : (∑ i : Fin N, (a i + b i) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖u + w‖ₑ := by
        simpa only [huw] using hnorm (u + w)
      have h2 : (∑ i : Fin N, a i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖u‖ₑ := by
        simpa only [hu] using hnorm u
      have h3 : (∑ i : Fin N, b i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖w‖ₑ := by
        simpa only [hw] using hnorm w
      rw [h1, h2, h3]
      exact eNorm_add_le u w

private lemma vecMaxOp_add_le {N : ℕ} {g h : (Unit → ℝ) → EuclideanSpace ℝ (Fin N)}
    (hg : AEMeasurable g volume) (x : Unit → ℝ) :
    vecMaxOp N (g + h) x ≤ vecMaxOp N g x + vecMaxOp N h x := by
  have hcoord : ∀ i : Fin N,
      TauCeti.maximalFunction volume (fun y ↦ ‖(g + h) y i‖ₑ) x ≤
        TauCeti.maximalFunction volume (fun y ↦ ‖g y i‖ₑ) x +
          TauCeti.maximalFunction volume (fun y ↦ ‖h y i‖ₑ) x := fun i ↦ by
    have hgi : AEMeasurable (fun y ↦ ‖‖g y i‖ₑ‖ₑ) volume := by
      have h1 : AEMeasurable (fun y ↦ ‖g y i‖ₑ) volume :=
        ((EuclideanSpace.proj i).continuous.measurable.comp_aemeasurable hg).eNorm
      simpa only [eNorm_eq_self] using h1
    have hle : TauCeti.maximalFunction volume (fun y ↦ ‖(g + h) y i‖ₑ) x ≤
        TauCeti.maximalFunction volume ((fun y ↦ ‖g y i‖ₑ) + (fun y ↦ ‖h y i‖ₑ)) x := by
      refine TauCeti.maximalFunction_mono_ae (ae_of_all _ fun y ↦ ?_)
      simpa only [eNorm_eq_self, Pi.add_apply, PiLp.add_apply] using eNorm_add_le (g y i) (h y i)
    exact hle.trans (TauCeti.maximalFunction_add_le hgi x)
  calc vecMaxOp N (g + h) x
      ≤ (∑ i : Fin N, (TauCeti.maximalFunction volume (fun y ↦ ‖g y i‖ₑ) x +
          TauCeti.maximalFunction volume (fun y ↦ ‖h y i‖ₑ) x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
        exact ENNReal.rpow_le_rpow (hcoord i) (by norm_num)
    _ ≤ vecMaxOp N g x + vecMaxOp N h x := ennreal_l2_add_le _ _

/-! ### 2. Strong and weak `(2, 2)` bounds for `vecMaxOp` -/

private noncomputable def maxConstTwo : ℝ≥0∞ :=
  TauCeti.maximalFunctionConst (Module.finrank ℝ (Unit → ℝ)) 2

private lemma maxConstTwo_ne_top : maxConstTwo ≠ ⊤ :=
  TauCeti.maximalFunctionConst_ne_top _ _

private lemma lintegral_sq_vecMaxOp_le {N : ℕ} (g : (Unit → ℝ) → EuclideanSpace ℝ (Fin N))
    (hg : AEMeasurable g volume) :
    ∫⁻ x, vecMaxOp N g x ^ (2 : ℝ) ≤ maxConstTwo * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) := by
  have hsq : ∀ x, vecMaxOp N g x ^ (2 : ℝ) =
      ∑ i : Fin N, TauCeti.maximalFunction volume (fun y ↦ ‖g y i‖ₑ) x ^ (2 : ℝ) := fun x ↦ by
    dsimp only [vecMaxOp]
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  simp_rw [hsq]
  rw [lintegral_finsetSum _ fun i _ ↦
    (TauCeti.measurable_maximalFunction volume _).pow_const (2 : ℝ)]
  have hcoord : ∀ i : Fin N,
      ∫⁻ x, TauCeti.maximalFunction volume (fun y ↦ ‖g y i‖ₑ) x ^ (2 : ℝ) ≤
        maxConstTwo * ∫⁻ x, ‖g x i‖ₑ ^ (2 : ℝ) := fun i ↦ by
    have hgi : AEMeasurable (fun y ↦ ‖g y i‖ₑ) volume :=
      ((EuclideanSpace.proj i).continuous.measurable.comp_aemeasurable hg).eNorm
    have hmax := TauCeti.lintegral_rpow_maximalFunction_le volume (f := fun y ↦ ‖g y i‖ₑ)
      (by simpa only [eNorm_eq_self] using hgi) one_lt_two
    simpa only [eNorm_eq_self, maxConstTwo] using hmax
  calc ∑ i : Fin N, ∫⁻ x, TauCeti.maximalFunction volume (fun y ↦ ‖g y i‖ₑ) x ^ (2 : ℝ)
      ≤ ∑ i : Fin N, maxConstTwo * ∫⁻ x, ‖g x i‖ₑ ^ (2 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = maxConstTwo * ∑ i : Fin N, ∫⁻ x, ‖g x i‖ₑ ^ (2 : ℝ) := (Finset.mul_sum _ _ _).symm
    _ = maxConstTwo * ∫⁻ x, ∑ i : Fin N, ‖g x i‖ₑ ^ (2 : ℝ) := by
        congr 1
        refine (lintegral_finsetSum' _ fun i _ ↦ ?_).symm
        exact (((EuclideanSpace.proj i).continuous.measurable.comp_aemeasurable hg).eNorm).pow_const
          (2 : ℝ)
    _ = maxConstTwo * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) := by
        simp_rw [enorm_euclidean_sq]

private lemma weak_two_vecMaxOp {N : ℕ} (g : (Unit → ℝ) → EuclideanSpace ℝ (Fin N))
    (hg : AEMeasurable g volume) (r : ℝ≥0∞) :
    r ^ (2 : ℝ) * volume {x | r < vecMaxOp N g x} ≤
      maxConstTwo * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) := by
  have hsub : {x | r < vecMaxOp N g x} ⊆ {x | r ^ (2 : ℝ) ≤ vecMaxOp N g x ^ (2 : ℝ)} :=
    fun x hx ↦ ENNReal.rpow_le_rpow (le_of_lt hx) (by norm_num)
  calc r ^ (2 : ℝ) * volume {x | r < vecMaxOp N g x}
      ≤ r ^ (2 : ℝ) * volume {x | r ^ (2 : ℝ) ≤ vecMaxOp N g x ^ (2 : ℝ)} :=
        mul_le_mul_right (measure_mono hsub) _
    _ ≤ ∫⁻ x, vecMaxOp N g x ^ (2 : ℝ) :=
        mul_meas_ge_le_lintegral₀ ((measurable_vecMaxOp N g).pow_const (2 : ℝ)).aemeasurable _
    _ ≤ maxConstTwo * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) := lintegral_sq_vecMaxOp_le g hg

/-! ### 3. Weak `(1, 1)` bound for `vecMaxOp` via Calderón–Zygmund decomposition -/

/-- Threefold enlargement of a 1D dyadic cube `Q(k, m)` in `Unit → ℝ`. -/
private noncomputable def dyadicTriple (k : ℤ) (m : Unit → ℤ) : Set (Unit → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ico (((m i : ℝ) - 1) * 2 ^ k) (((m i : ℝ) + 2) * 2 ^ k)

private lemma measurableSet_dyadicTriple (k : ℤ) (m : Unit → ℤ) :
    MeasurableSet (dyadicTriple k m) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma volume_dyadicTriple (k : ℤ) (m : Unit → ℤ) :
    volume (dyadicTriple k m) = 3 * volume (TauCeti.dyadicCube k m) := by
  rw [dyadicTriple, volume_pi_pi, TauCeti.dyadicCube_eq_pi, volume_pi_pi]
  simp only [Fintype.prod_unique, Real.volume_Ico]
  have h1 : (((m () : ℝ) + 2) * 2 ^ k - ((m () : ℝ) - 1) * 2 ^ k) =
      3 * (((m () : ℝ) + 1) * 2 ^ k - (m () : ℝ) * 2 ^ k) := by ring
  rw [h1, ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 3 = 3 by norm_num]

private lemma dyadicCube_subset_ball_two_mul_of_notMem_dyadicTriple {k : ℤ} {m : Unit → ℤ}
    {x : Unit → ℝ} {ρ : ℝ} (hx : x ∉ dyadicTriple k m)
    (hne : (TauCeti.dyadicCube k m ∩ Metric.ball x ρ).Nonempty) :
    TauCeti.dyadicCube k m ⊆ Metric.ball x (2 * ρ) := by
  obtain ⟨y, hyQ, hyB⟩ := hne
  rw [TauCeti.dyadicCube_eq_pi] at hyQ
  have hyI : (m () : ℝ) * 2 ^ k ≤ y () ∧ y () < ((m () : ℝ) + 1) * 2 ^ k := hyQ () trivial
  have h2pos : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hx_out : x () < ((m () : ℝ) - 1) * 2 ^ k ∨ ((m () : ℝ) + 2) * 2 ^ k ≤ x () := by
    by_contra h
    push Not at h
    apply hx
    intro i _
    have hi : i = () := Subsingleton.elim i ()
    subst hi
    exact h
  have hyx_lt : |y () - x ()| < ρ := by
    have hdist : dist y x < ρ := Metric.mem_ball.mp hyB
    have h1 : ‖y () - x ()‖ ≤ dist y x := by
      rw [dist_eq_norm]
      exact norm_le_pi_norm (y - x) ()
    exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using h1) hdist
  have hside_lt : 2 ^ k < ρ := by
    rcases hx_out with hlt | hge
    · have : 2 ^ k ≤ |y () - x ()| := by
        rw [abs_of_pos (by linarith)]
        linarith
      linarith
    · have : 2 ^ k ≤ |y () - x ()| := by
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        linarith
      linarith
  intro z hzQ
  rw [TauCeti.dyadicCube_eq_pi] at hzQ
  have hzI : (m () : ℝ) * 2 ^ k ≤ z () ∧ z () < ((m () : ℝ) + 1) * 2 ^ k := hzQ () trivial
  rw [Metric.mem_ball, dist_pi_lt_iff (by linarith)]
  intro i
  have hi : i = () := Subsingleton.elim i ()
  subst hi
  rw [Real.dist_eq]
  have hzy : |z () - y ()| ≤ 2 ^ k := by
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have htri : |z () - x ()| ≤ |z () - y ()| + |y () - x ()| := by
    simpa [sub_add_sub_cancel] using abs_add_le (z () - y ()) (y () - x ())
  linarith

private lemma sum_sq_setLAverage_le_sq_setLAverage {N : ℕ} {Q : Set (Unit → ℝ)}
    {g : (Unit → ℝ) → EuclideanSpace ℝ (Fin N)} (hg : AEMeasurable g volume)
    (hQ_meas : MeasurableSet Q)
    (havg_ne : ⨍⁻ y in Q, ‖g y‖ₑ ∂volume ≠ ⊤) :
    ∑ i : Fin N, (⨍⁻ y in Q, ‖g y i‖ₑ ∂volume) ^ (2 : ℝ) ≤
      (⨍⁻ y in Q, ‖g y‖ₑ ∂volume) ^ (2 : ℝ) := by
  let u : Fin N → ℝ≥0∞ := fun i ↦ ⨍⁻ y in Q, ‖g y i‖ₑ ∂volume
  have hu_ne : ∀ i, u i ≠ ⊤ := fun i ↦ by
    have hle : u i ≤ ⨍⁻ y in Q, ‖g y‖ₑ ∂volume := by
      dsimp only [u]
      rw [setLAverage_eq, setLAverage_eq]
      exact ENNReal.div_le_div_right (setLIntegral_mono' hQ_meas fun y _ ↦
        enorm_coord_le_enorm (g y) i) _
    exact ne_top_of_le_ne_top havg_ne hle
  let S : ℝ≥0∞ := ∑ i : Fin N, u i ^ (2 : ℝ)
  have hS_ne : S ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hu_ne i)
  by_cases hS0 : S = 0
  · rw [show ∑ i : Fin N, (⨍⁻ y in Q, ‖g y i‖ₑ ∂volume) ^ (2 : ℝ) = S from rfl, hS0]
    exact bot_le
  · have hcs : ∀ y : Unit → ℝ, ∑ i : Fin N, u i * ‖g y i‖ₑ ≤ S ^ (1 / 2 : ℝ) * ‖g y‖ₑ := fun y ↦ by
      let a : EuclideanSpace ℝ (Fin N) :=
        (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i ↦ (u i).toReal)
      let b : EuclideanSpace ℝ (Fin N) :=
        (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i ↦ ‖g y i‖)
      have hinner : ∑ i : Fin N, (u i).toReal * ‖g y i‖ ≤ ‖a‖ * ‖b‖ := by
        have h1 : @inner ℝ _ _ a b = ∑ i : Fin N, (u i).toReal * ‖g y i‖ := by
          simp [a, b, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        rw [← h1]
        exact (le_abs_self _).trans (abs_real_inner_le_norm a b)
      have ha_norm : ENNReal.ofReal ‖a‖ = S ^ (1 / 2 : ℝ) := by
        have hsq : ‖a‖ ^ (2 : ℝ) = ∑ i : Fin N, (u i).toReal ^ (2 : ℝ) := by
          rw [Real.rpow_two, EuclideanSpace.norm_sq_eq a]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [a, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        have hsq' : ENNReal.ofReal ‖a‖ ^ (2 : ℝ) = S := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg a) (by norm_num), hsq,
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
            ENNReal.ofReal_toReal (hu_ne i)]
        have hhalf := congrArg (fun t : ℝ≥0∞ ↦ t ^ (1 / 2 : ℝ)) hsq'
        rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hhalf
      have hb_norm : ENNReal.ofReal ‖b‖ = ‖g y‖ₑ := by
        have hsq : ‖b‖ ^ 2 = ‖g y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [b]
        have hnb : ‖b‖ = ‖g y‖ := by
          nlinarith [norm_nonneg b, norm_nonneg (g y)]
        rw [hnb, ofReal_norm]
      have hlhs : ∑ i : Fin N, u i * ‖g y i‖ₑ =
          ENNReal.ofReal (∑ i : Fin N, (u i).toReal * ‖g y i‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg
          (fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hu_ne i),
          ofReal_norm]
      rw [hlhs, ← ha_norm, ← hb_norm, ← ENNReal.ofReal_mul (norm_nonneg a)]
      exact ENNReal.ofReal_le_ofReal hinner
    have hmain : S ≤ S ^ (1 / 2 : ℝ) * ⨍⁻ y in Q, ‖g y‖ₑ ∂volume := by
      have h1 : S = ∑ i : Fin N, u i * (⨍⁻ y in Q, ‖g y i‖ₑ ∂volume) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ENNReal.rpow_two, sq]
      have h2 : ∑ i : Fin N, u i * (⨍⁻ y in Q, ‖g y i‖ₑ ∂volume) =
          (volume Q)⁻¹ * ∑ i : Fin N, ∫⁻ y in Q, u i * ‖g y i‖ₑ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [lintegral_const_mul' _ _ (hu_ne i), setLAverage_eq, ENNReal.div_eq_inv_mul]
        ring
      conv_lhs => rw [h1, h2]
      by_cases hQ0 : volume Q = 0
      · rw [Measure.restrict_eq_zero.mpr hQ0]
        simp
      · have hsum_le : ∑ i : Fin N, ∫⁻ y in Q, u i * ‖g y i‖ₑ ≤
            ∫⁻ y in Q, S ^ (1 / 2 : ℝ) * ‖g y‖ₑ := by
          calc ∑ i : Fin N, ∫⁻ y in Q, u i * ‖g y i‖ₑ
              = ∫⁻ y in Q, ∑ i : Fin N, u i * ‖g y i‖ₑ := by
                refine (lintegral_finsetSum' _ fun i _ ↦ ?_).symm
                exact (((EuclideanSpace.proj i).continuous.measurable.comp_aemeasurable hg).eNorm
                  |>.mono_measure Measure.restrict_le_self).const_mul (u i)
            _ ≤ ∫⁻ y in Q, S ^ (1 / 2 : ℝ) * ‖g y‖ₑ :=
                setLIntegral_mono' hQ_meas fun y _ ↦ hcs y
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hS_ne)] at hsum_le
        calc (volume Q)⁻¹ * ∑ i : Fin N, ∫⁻ y in Q, u i * ‖g y i‖ₑ
            ≤ (volume Q)⁻¹ * (S ^ (1 / 2 : ℝ) * ∫⁻ y in Q, ‖g y‖ₑ) :=
              mul_le_mul_right hsum_le _
          _ = S ^ (1 / 2 : ℝ) * (⨍⁻ y in Q, ‖g y‖ₑ ∂volume) := by
              rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
              ring
    have hhalf_pos : S ^ (1 / 2 : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hS0) hS_ne).ne'
    have hhalf_ne : S ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hS_ne
    have hS_split : S = S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_add _ _ hS0 hS_ne]
      norm_num
    conv_lhs at hmain => rw [hS_split]
    have hhalf_le : S ^ (1 / 2 : ℝ) ≤ ⨍⁻ y in Q, ‖g y‖ₑ ∂volume :=
      (ENNReal.mul_le_mul_iff_right hhalf_pos hhalf_ne).mp hmain
    have hsq := ENNReal.rpow_le_rpow hhalf_le (show (0 : ℝ) ≤ 2 by norm_num)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq

private lemma weak_one_vecMaxOp {N : ℕ} (g : (Unit → ℝ) → EuclideanSpace ℝ (Fin N))
    (hg : AEMeasurable g volume) (r : ℝ≥0∞) :
    r ^ (1 : ℝ) * volume {x | r < vecMaxOp N g x} ≤
      (3 + 36 * maxConstTwo) * ∫⁻ x, ‖g x‖ₑ ^ (1 : ℝ) := by
  simp only [ENNReal.rpow_one]
  by_cases hr0 : r = 0
  · simp [hr0]
  by_cases hrtop : r = ⊤
  · subst hrtop
    have hempty : {x : Unit → ℝ | (⊤ : ℝ≥0∞) < vecMaxOp N g x} = ∅ := by
      ext x; simp
    rw [hempty, measure_empty, mul_zero]
    exact bot_le
  by_cases hgtop : ∫⁻ x, ‖g x‖ₑ = ⊤
  · rw [hgtop, ENNReal.mul_top]
    · exact le_top
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 3) le_self_add)
  -- Set up Calderón–Zygmund cubes of `‖g ·‖ₑ` at height `r`.
  let 𝒬 := TauCeti.calderonZygmundCubes (fun x ↦ ‖g x‖ₑ) r
  let Ω : Set (Unit → ℝ) := ⋃ q ∈ 𝒬, TauCeti.dyadicCube q.1 q.2
  have hΩ_meas : MeasurableSet Ω :=
    TauCeti.measurableSet_biUnion_calderonZygmundCubes _ _
  have h𝒬_count : 𝒬.Countable := Set.to_countable 𝒬
  have h𝒬_disj : 𝒬.PairwiseDisjoint fun q ↦ TauCeti.dyadicCube q.1 q.2 :=
    TauCeti.pairwiseDisjoint_calderonZygmundCubes
  -- Split `g = g₁ + g₂` into the good part off `Ω` and bad part on `Ω`.
  let g₁ : (Unit → ℝ) → EuclideanSpace ℝ (Fin N) := Ωᶜ.indicator g
  let g₂ : (Unit → ℝ) → EuclideanSpace ℝ (Fin N) := Ω.indicator g
  have hg₁_meas : AEMeasurable g₁ volume := hg.indicator hΩ_meas.compl
  have hg₂_meas : AEMeasurable g₂ volume := hg.indicator hΩ_meas
  have hsplit_eq : g = g₁ + g₂ := by
    ext x i
    by_cases hx : x ∈ Ω
    · simp [g₁, g₂, hx]
    · simp [g₁, g₂, hx]
  have hsub_union : {x | r < vecMaxOp N g x} ⊆
      {x | r / 2 < vecMaxOp N g₁ x} ∪ {x | r / 2 < vecMaxOp N g₂ x} := by
    intro x hx
    have hle : vecMaxOp N g x ≤ vecMaxOp N g₁ x + vecMaxOp N g₂ x := by
      rw [hsplit_eq]; exact vecMaxOp_add_le hg₁_meas x
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hsum : vecMaxOp N g₁ x + vecMaxOp N g₂ x ≤ r := by
      calc vecMaxOp N g₁ x + vecMaxOp N g₂ x
          ≤ r / 2 + r / 2 := add_le_add hnot.1 hnot.2
        _ = r := ENNReal.add_halves r
    exact not_lt_of_ge (hle.trans hsum) hx
  -- Step A: Good part `g₁` satisfies `‖g₁ x‖ₑ ≤ r` a.e., giving `L²` control.
  have hgood_bound : r * volume {x | r / 2 < vecMaxOp N g₁ x} ≤
      4 * maxConstTwo * ∫⁻ x, ‖g x‖ₑ := by
    have hae_le : ∀ᵐ x ∂volume, ‖g₁ x‖ₑ ≤ r := by
      have hcz := TauCeti.ae_le_of_forall_notMem_calderonZygmundCubes (g := fun x ↦ ‖g x‖ₑ)
        hg.eNorm (p := 1) le_rfl (by simpa only [ENNReal.rpow_one] using hgtop) hr0
      filter_upwards [hcz] with x hx
      by_cases hxΩ : x ∈ Ω
      · simp [g₁, hxΩ]
      · have hnot : ∀ q ∈ 𝒬, x ∉ TauCeti.dyadicCube q.1 q.2 := by
          intro q hq hxq
          exact hxΩ (Set.mem_biUnion hq hxq)
        simpa [g₁, hxΩ] using hx hnot
    have hg₁_sq : ∫⁻ x, ‖g₁ x‖ₑ ^ (2 : ℝ) ≤ r * ∫⁻ x, ‖g x‖ₑ := by
      calc ∫⁻ x, ‖g₁ x‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ x, r * ‖g x‖ₑ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae_le] with x hx
            rw [ENNReal.rpow_two, sq]
            have hle_g : ‖g₁ x‖ₑ ≤ ‖g x‖ₑ := by
              by_cases hxΩ : x ∈ Ω
              · simp [g₁, hxΩ]
              · simp [g₁, hxΩ]
            exact mul_le_mul' hx hle_g
        _ = r * ∫⁻ x, ‖g x‖ₑ := lintegral_const_mul' _ _ hrtop
    have hw2 := weak_two_vecMaxOp g₁ hg₁_meas (r / 2)
    have hmul : (r / 2) ^ (2 : ℝ) * volume {x | r / 2 < vecMaxOp N g₁ x} ≤
        maxConstTwo * (r * ∫⁻ x, ‖g x‖ₑ) :=
      hw2.trans (mul_le_mul_right hg₁_sq _)
    have hr2_eq : (r / 2) ^ (2 : ℝ) = r * r / 4 := by
      rw [ENNReal.rpow_two, sq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        show (2 : ℝ≥0∞)⁻¹ * r * ((2 : ℝ≥0∞)⁻¹ * r) = ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) * (r * r) by
          ring,
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    rw [hr2_eq] at hmul
    have h4mul : r * r * volume {x | r / 2 < vecMaxOp N g₁ x} ≤
        4 * maxConstTwo * r * ∫⁻ x, ‖g x‖ₑ := by
      have h1 := mul_le_mul_right hmul 4
      have hl : 4 * (r * r / 4 * volume {x | r / 2 < vecMaxOp N g₁ x}) =
          r * r * volume {x | r / 2 < vecMaxOp N g₁ x} := by
        rw [← mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      rw [hl] at h1
      exact h1.trans_eq (by ring)
    have hr_cancel : r * (r * volume {x | r / 2 < vecMaxOp N g₁ x}) ≤
        r * (4 * maxConstTwo * ∫⁻ x, ‖g x‖ₑ) := by
      calc r * (r * volume {x | r / 2 < vecMaxOp N g₁ x})
          = r * r * volume {x | r / 2 < vecMaxOp N g₁ x} := by ring
        _ ≤ 4 * maxConstTwo * r * ∫⁻ x, ‖g x‖ₑ := h4mul
        _ = r * (4 * maxConstTwo * ∫⁻ x, ‖g x‖ₑ) := by ring
    exact (ENNReal.mul_le_mul_iff_right hr0 hrtop).mp hr_cancel
  -- Step B: Measure of the threefold enlargement `Ω*`.
  let Ωstar : Set (Unit → ℝ) := ⋃ q ∈ 𝒬, dyadicTriple q.1 q.2
  have hΩstar_bound : r * volume Ωstar ≤ 3 * ∫⁻ x, ‖g x‖ₑ := by
    have hvol_le : volume Ωstar ≤ 3 * volume Ω := by
      calc volume Ωstar
          ≤ ∑' q : 𝒬, volume (dyadicTriple q.1.1 q.1.2) := by
            rw [show Ωstar = ⋃ q : 𝒬, dyadicTriple q.1.1 q.1.2 by simp [Ωstar]]
            exact measure_iUnion_le _
        _ = ∑' q : 𝒬, 3 * volume (TauCeti.dyadicCube q.1.1 q.1.2) := by
            congr 1; ext q; exact volume_dyadicTriple q.1.1 q.1.2
        _ = 3 * ∑' q : 𝒬, volume (TauCeti.dyadicCube q.1.1 q.1.2) := ENNReal.tsum_mul_left
        _ = 3 * volume Ω := by
            congr 1
            rw [measure_biUnion h𝒬_count h𝒬_disj fun q _ ↦ TauCeti.measurableSet_dyadicCube _ _]
    calc r * volume Ωstar
        ≤ r * (3 * volume Ω) := mul_le_mul_right hvol_le _
      _ = 3 * (r * volume Ω) := by ring
      _ ≤ 3 * ∫⁻ x in Ω, ‖g x‖ₑ :=
          mul_le_mul_right TauCeti.mul_volume_biUnion_calderonZygmundCubes_le _
      _ ≤ 3 * ∫⁻ x, ‖g x‖ₑ := mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  -- Step C: Averaged coordinate functions `g̃ i` on `𝒬`.
  let gTilde : Fin N → (Unit → ℝ) → ℝ≥0∞ := fun i x ↦
    ∑' q : 𝒬, (TauCeti.dyadicCube q.1.1 q.1.2).indicator
      (fun _ ↦ ⨍⁻ y in TauCeti.dyadicCube q.1.1 q.1.2, ‖g y i‖ₑ ∂volume) x
  have hgTilde_meas : ∀ i, Measurable (gTilde i) := fun i ↦ by
    have hfun : gTilde i = fun x ↦ ⨆ s : Finset 𝒬,
        ∑ q ∈ s, (TauCeti.dyadicCube q.1.1 q.1.2).indicator
          (fun _ ↦ ⨍⁻ y in TauCeti.dyadicCube q.1.1 q.1.2, ‖g y i‖ₑ ∂volume) x :=
      funext fun x ↦ tsum_eq_iSup_sum
    rw [hfun]
    have : Countable 𝒬 := h𝒬_count.to_subtype
    exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun q _ ↦
      measurable_const.indicator (TauCeti.measurableSet_dyadicCube q.1.1 q.1.2)
  have hgTilde_on_cube : ∀ i (q : 𝒬), ∀ x ∈ TauCeti.dyadicCube q.1.1 q.1.2,
      gTilde i x = ⨍⁻ y in TauCeti.dyadicCube q.1.1 q.1.2, ‖g y i‖ₑ ∂volume := by
    intro i q x hx
    dsimp only [gTilde]
    rw [tsum_eq_single q]
    · exact Set.indicator_of_mem hx _
    · intro q' hne
      refine Set.indicator_of_notMem (fun hx' ↦ ?_) _
      exact Set.disjoint_left.mp
        (h𝒬_disj q'.2 q.2 (fun h ↦ hne (Subtype.ext h))) hx' hx
  have hgTilde_off : ∀ i, ∀ x ∉ Ω, gTilde i x = 0 := by
    intro i x hx
    dsimp only [gTilde]
    exact tsum_eq_zero_iff.mpr fun q ↦
      Set.indicator_of_notMem (fun hxq ↦ hx (Set.mem_biUnion q.2 hxq)) _
  have hgTilde_int_cube : ∀ i (q : 𝒬),
      ∫⁻ y in TauCeti.dyadicCube q.1.1 q.1.2, gTilde i y =
        ∫⁻ y in TauCeti.dyadicCube q.1.1 q.1.2, ‖g y i‖ₑ := by
    intro i q
    calc ∫⁻ y in TauCeti.dyadicCube q.1.1 q.1.2, gTilde i y
        = ∫⁻ _ in TauCeti.dyadicCube q.1.1 q.1.2,
            ⨍⁻ z in TauCeti.dyadicCube q.1.1 q.1.2, ‖g z i‖ₑ ∂volume :=
          setLIntegral_congr_fun (TauCeti.measurableSet_dyadicCube _ _) (hgTilde_on_cube i q)
      _ = (⨍⁻ z in TauCeti.dyadicCube q.1.1 q.1.2, ‖g z i‖ₑ ∂volume) *
            volume (TauCeti.dyadicCube q.1.1 q.1.2) := setLIntegral_const _ _
      _ = ∫⁻ y in TauCeti.dyadicCube q.1.1 q.1.2, ‖g y i‖ₑ := by
          rw [mul_comm]
          exact measure_mul_setLAverage _ (TauCeti.volume_dyadicCube_ne_top _ _)
  -- Step D: Pointwise maximal domination of `g₂` by `2 * M(g̃)` off `Ω*`.
  have hbad_dom : ∀ x ∉ Ωstar, ∀ i : Fin N,
      TauCeti.maximalFunction volume (fun y ↦ ‖g₂ y i‖ₑ) x ≤
        2 * TauCeti.maximalFunction volume (gTilde i) x := by
    intro x hx i
    rw [TauCeti.maximalFunction_def]
    refine iSup₂_le fun ρ hρ ↦ ?_
    let 𝒬ρ : Set (ℤ × (Unit → ℤ)) :=
      {q ∈ 𝒬 | (TauCeti.dyadicCube q.1 q.2 ∩ Metric.ball x ρ).Nonempty}
    have h𝒬ρ_sub : 𝒬ρ ⊆ 𝒬 := Set.sep_subset _ _
    have h𝒬ρ_count : 𝒬ρ.Countable := h𝒬_count.mono h𝒬ρ_sub
    have h𝒬ρ_disj : 𝒬ρ.PairwiseDisjoint fun q ↦ TauCeti.dyadicCube q.1 q.2 :=
      h𝒬_disj.subset h𝒬ρ_sub
    have hball_int : ∫⁻ y in Metric.ball x ρ, ‖g₂ y i‖ₑ ≤
        ∫⁻ y in Metric.ball x (2 * ρ), gTilde i y := by
      have h1 : ∫⁻ y in Metric.ball x ρ, ‖g₂ y i‖ₑ =
          ∫⁻ y in Metric.ball x ρ ∩ Ω, ‖g y i‖ₑ := by
        have hfun : (fun y ↦ ‖g₂ y i‖ₑ) = Ω.indicator (fun y ↦ ‖g y i‖ₑ) := by
          ext y
          by_cases hy : y ∈ Ω
          · simp [g₂, hy]
          · simp [g₂, hy]
        rw [hfun, lintegral_indicator hΩ_meas, Measure.restrict_restrict hΩ_meas, Set.inter_comm]
      have h2 : Metric.ball x ρ ∩ Ω ⊆ ⋃ q ∈ 𝒬ρ, TauCeti.dyadicCube q.1 q.2 := by
        intro y ⟨hyB, hyΩ⟩
        rcases Set.mem_iUnion₂.mp hyΩ with ⟨q, hq, hyQ⟩
        exact Set.mem_biUnion ⟨hq, ⟨y, hyQ, hyB⟩⟩ hyQ
      have h3 : ⋃ q ∈ 𝒬ρ, TauCeti.dyadicCube q.1 q.2 ⊆ Metric.ball x (2 * ρ) := by
        refine Set.iUnion₂_subset fun q hq ↦ ?_
        have hx_not : x ∉ dyadicTriple q.1 q.2 := fun hxt ↦ hx (Set.mem_biUnion hq.1 hxt)
        exact dyadicCube_subset_ball_two_mul_of_notMem_dyadicTriple hx_not hq.2
      calc ∫⁻ y in Metric.ball x ρ, ‖g₂ y i‖ₑ
          = ∫⁻ y in Metric.ball x ρ ∩ Ω, ‖g y i‖ₑ := h1
        _ ≤ ∫⁻ y in ⋃ q ∈ 𝒬ρ, TauCeti.dyadicCube q.1 q.2, ‖g y i‖ₑ := lintegral_mono_set h2
        _ = ∑' q : 𝒬ρ, ∫⁻ y in TauCeti.dyadicCube q.1.1 q.1.2, ‖g y i‖ₑ :=
            lintegral_biUnion h𝒬ρ_count (fun q _ ↦ TauCeti.measurableSet_dyadicCube _ _) h𝒬ρ_disj _
        _ = ∑' q : 𝒬ρ, ∫⁻ y in TauCeti.dyadicCube q.1.1 q.1.2, gTilde i y := by
            congr 1; ext q
            exact (hgTilde_int_cube i ⟨q.1, q.2.1⟩).symm
        _ = ∫⁻ y in ⋃ q ∈ 𝒬ρ, TauCeti.dyadicCube q.1 q.2, gTilde i y :=
            (lintegral_biUnion h𝒬ρ_count (fun q _ ↦ TauCeti.measurableSet_dyadicCube _ _)
              h𝒬ρ_disj _).symm
        _ ≤ ∫⁻ y in Metric.ball x (2 * ρ), gTilde i y := lintegral_mono_set h3
    have hvol_ball : ∀ s : ℝ, 0 < s → volume (Metric.ball x s) = ENNReal.ofReal (2 * s) := by
      intro s hs
      have hpi : Metric.ball x s = Set.univ.pi fun i : Unit ↦ Metric.ball (x i) s := by
        ext z
        simp [Metric.mem_ball, dist_pi_lt_iff hs]
      rw [hpi, volume_pi_pi]
      simp [Real.volume_ball]
    have hvol_two : volume (Metric.ball x (2 * ρ)) = 2 * volume (Metric.ball x ρ) := by
      rw [hvol_ball (2 * ρ) (by positivity), hvol_ball ρ hρ,
        show 2 * (2 * ρ) = 2 * (2 * ρ) from rfl,
        ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by norm_num]
    calc ⨍⁻ y in Metric.ball x ρ, ‖(‖g₂ y i‖ₑ)‖ₑ ∂volume
        = (∫⁻ y in Metric.ball x ρ, ‖g₂ y i‖ₑ) / volume (Metric.ball x ρ) := by
          simp only [eNorm_eq_self, setLAverage_eq]
      _ ≤ (∫⁻ y in Metric.ball x (2 * ρ), gTilde i y) / volume (Metric.ball x ρ) :=
          ENNReal.div_le_div_right hball_int _
      _ = 2 * ((∫⁻ y in Metric.ball x (2 * ρ), gTilde i y) / volume (Metric.ball x (2 * ρ))) := by
          rw [hvol_two, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          have h2inv : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
          calc (volume (Metric.ball x ρ))⁻¹ * ∫⁻ y in Metric.ball x (2 * ρ), gTilde i y
              = (2 * (2 : ℝ≥0∞)⁻¹) * (volume (Metric.ball x ρ))⁻¹ *
                  ∫⁻ y in Metric.ball x (2 * ρ), gTilde i y := by rw [h2inv, one_mul]
            _ = 2 * ((2 : ℝ≥0∞)⁻¹ * (volume (Metric.ball x ρ))⁻¹ *
                  ∫⁻ y in Metric.ball x (2 * ρ), gTilde i y) := by ring
      _ ≤ 2 * TauCeti.maximalFunction volume (gTilde i) x := by
          refine mul_le_mul_right ?_ _
          have hle := TauCeti.setLAverage_le_maximalFunction (μ := volume) (f := gTilde i)
            (x := x) (by positivity : (0 : ℝ) < 2 * ρ)
          simpa only [eNorm_eq_self, setLAverage_eq] using hle
  -- Step E: `L²`-energy of `g̃`.
  have hgTilde_sq : ∑ i : Fin N, ∫⁻ x, gTilde i x ^ (2 : ℝ) ≤ 2 * r * ∫⁻ x, ‖g x‖ₑ := by
    rw [← lintegral_finsetSum _ fun i _ ↦ (hgTilde_meas i).pow_const (2 : ℝ)]
    have hoff : ∀ x ∉ Ω, ∑ i : Fin N, gTilde i x ^ (2 : ℝ) = 0 := fun x hx ↦
      Finset.sum_eq_zero fun i _ ↦ by
        rw [hgTilde_off i x hx, ENNReal.zero_rpow_of_pos (by norm_num)]
    have hrest : ∫⁻ x, ∑ i : Fin N, gTilde i x ^ (2 : ℝ) =
        ∫⁻ x in Ω, ∑ i : Fin N, gTilde i x ^ (2 : ℝ) := by
      rw [← lintegral_indicator hΩ_meas]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hoff x hx]
    rw [hrest, lintegral_biUnion h𝒬_count (fun q _ ↦ TauCeti.measurableSet_dyadicCube _ _) h𝒬_disj]
    have hcube_bound : ∀ q : 𝒬,
        ∫⁻ x in TauCeti.dyadicCube q.1.1 q.1.2, ∑ i : Fin N, gTilde i x ^ (2 : ℝ) ≤
          2 * r * ∫⁻ x in TauCeti.dyadicCube q.1.1 q.1.2, ‖g x‖ₑ := by
      intro q
      have havg_le : ⨍⁻ y in TauCeti.dyadicCube q.1.1 q.1.2, ‖g y‖ₑ ∂volume ≤ 2 * r := by
        simpa only [Fintype.card_unique, pow_one] using
          TauCeti.setLAverage_le_of_mem_calderonZygmundCubes q.2
      have havg_ne : ⨍⁻ y in TauCeti.dyadicCube q.1.1 q.1.2, ‖g y‖ₑ ∂volume ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hrtop) havg_le
      have hcongr : ∫⁻ x in TauCeti.dyadicCube q.1.1 q.1.2, ∑ i : Fin N, gTilde i x ^ (2 : ℝ) =
          volume (TauCeti.dyadicCube q.1.1 q.1.2) *
            ∑ i : Fin N, (⨍⁻ y in TauCeti.dyadicCube q.1.1 q.1.2, ‖g y i‖ₑ ∂volume) ^ (2 : ℝ) := by
        rw [setLIntegral_congr_fun (TauCeti.measurableSet_dyadicCube _ _) fun x hx ↦
          Finset.sum_congr rfl fun i _ ↦ by rw [hgTilde_on_cube i q x hx],
          setLIntegral_const, mul_comm]
      rw [hcongr]
      have hcs := sum_sq_setLAverage_le_sq_setLAverage hg
        (TauCeti.measurableSet_dyadicCube _ _) havg_ne
      calc volume (TauCeti.dyadicCube q.1.1 q.1.2) *
            ∑ i : Fin N, (⨍⁻ y in TauCeti.dyadicCube q.1.1 q.1.2, ‖g y i‖ₑ ∂volume) ^ (2 : ℝ)
          ≤ volume (TauCeti.dyadicCube q.1.1 q.1.2) *
              (⨍⁻ y in TauCeti.dyadicCube q.1.1 q.1.2, ‖g y‖ₑ ∂volume) ^ (2 : ℝ) :=
            mul_le_mul_right hcs _
        _ ≤ volume (TauCeti.dyadicCube q.1.1 q.1.2) *
              ((2 * r) * ⨍⁻ y in TauCeti.dyadicCube q.1.1 q.1.2, ‖g y‖ₑ ∂volume) := by
            refine mul_le_mul_right ?_ _
            rw [ENNReal.rpow_two, sq]
            exact mul_le_mul_left havg_le _
        _ = 2 * r * (volume (TauCeti.dyadicCube q.1.1 q.1.2) *
              ⨍⁻ y in TauCeti.dyadicCube q.1.1 q.1.2, ‖g y‖ₑ ∂volume) := by ring
        _ = 2 * r * ∫⁻ x in TauCeti.dyadicCube q.1.1 q.1.2, ‖g x‖ₑ := by
            rw [measure_mul_setLAverage _ (TauCeti.volume_dyadicCube_ne_top _ _)]
    calc ∑' q : 𝒬, ∫⁻ x in TauCeti.dyadicCube q.1.1 q.1.2, ∑ i : Fin N, gTilde i x ^ (2 : ℝ)
        ≤ ∑' q : 𝒬, 2 * r * ∫⁻ x in TauCeti.dyadicCube q.1.1 q.1.2, ‖g x‖ₑ :=
          tsum_le_tsum hcube_bound
      _ = 2 * r * ∑' q : 𝒬, ∫⁻ x in TauCeti.dyadicCube q.1.1 q.1.2, ‖g x‖ₑ := ENNReal.tsum_mul_left
      _ = 2 * r * ∫⁻ x in Ω, ‖g x‖ₑ := by
          rw [lintegral_biUnion h𝒬_count (fun q _ ↦ TauCeti.measurableSet_dyadicCube _ _) h𝒬_disj]
      _ ≤ 2 * r * ∫⁻ x, ‖g x‖ₑ := mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  -- Step F: Bad part off `Ω*` via Chebyshev + `L²` bound on `g̃`.
  have hbad_off_bound : r * volume ({x | r / 2 < vecMaxOp N g₂ x} \ Ωstar) ≤
      32 * maxConstTwo * ∫⁻ x, ‖g x‖ₑ := by
    let S : (Unit → ℝ) → ℝ≥0∞ := fun x ↦
      ∑ i : Fin N, TauCeti.maximalFunction volume (gTilde i) x ^ (2 : ℝ)
    have hS_meas : Measurable S :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        (TauCeti.measurable_maximalFunction volume (gTilde i)).pow_const (2 : ℝ)
    have hsub_S : {x | r / 2 < vecMaxOp N g₂ x} \ Ωstar ⊆ {x | (r / 4) ^ (2 : ℝ) ≤ S x} := by
      intro x ⟨hx2, hx_not⟩
      have hdom : vecMaxOp N g₂ x ≤ 2 * S x ^ (1 / 2 : ℝ) := by
        dsimp only [vecMaxOp, S]
        calc (∑ i : Fin N, TauCeti.maximalFunction volume (fun y ↦ ‖g₂ y i‖ₑ) x ^ (2 : ℝ)) ^
              (1 / 2 : ℝ)
            ≤ (∑ i : Fin N, (2 * TauCeti.maximalFunction volume (gTilde i) x) ^ (2 : ℝ)) ^
                (1 / 2 : ℝ) := by
              refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
              exact ENNReal.rpow_le_rpow (hbad_dom x hx_not i) (by norm_num)
          _ = (2 ^ (2 : ℝ) * ∑ i : Fin N, TauCeti.maximalFunction volume (gTilde i) x ^ (2 : ℝ)) ^
                (1 / 2 : ℝ) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
          _ = 2 * (∑ i : Fin N, TauCeti.maximalFunction volume (gTilde i) x ^ (2 : ℝ)) ^
                (1 / 2 : ℝ) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
                show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
      have hlt : r / 2 < 2 * S x ^ (1 / 2 : ℝ) := lt_of_lt_of_le hx2 hdom
      have h4 : r / 4 ≤ S x ^ (1 / 2 : ℝ) := by
        have h1 : 2 * (r / 4) ≤ 2 * S x ^ (1 / 2 : ℝ) := by
          calc 2 * (r / 4) = r / 2 := by
                rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc,
                  show (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ by
                    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
                      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
                      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]]
            _ ≤ 2 * S x ^ (1 / 2 : ℝ) := le_of_lt hlt
        exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h1
      have hsq := ENNReal.rpow_le_rpow h4 (show (0 : ℝ) ≤ 2 by norm_num)
      rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
    have hS_int : ∫⁻ x, S x ≤ maxConstTwo * (2 * r * ∫⁻ x, ‖g x‖ₑ) := by
      calc ∫⁻ x, S x
          = ∑ i : Fin N, ∫⁻ x, TauCeti.maximalFunction volume (gTilde i) x ^ (2 : ℝ) :=
            lintegral_finsetSum _ fun i _ ↦
              (TauCeti.measurable_maximalFunction volume _).pow_const (2 : ℝ)
        _ ≤ ∑ i : Fin N, maxConstTwo * ∫⁻ x, gTilde i x ^ (2 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hmax := TauCeti.lintegral_rpow_maximalFunction_le volume (f := gTilde i)
              (by simpa only [eNorm_eq_self] using (hgTilde_meas i).aemeasurable) one_lt_two
            simpa only [eNorm_eq_self, maxConstTwo] using hmax
        _ = maxConstTwo * ∑ i : Fin N, ∫⁻ x, gTilde i x ^ (2 : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ maxConstTwo * (2 * r * ∫⁻ x, ‖g x‖ₑ) := mul_le_mul_right hgTilde_sq _
    have hcheb : (r / 4) ^ (2 : ℝ) * volume ({x | r / 2 < vecMaxOp N g₂ x} \ Ωstar) ≤
        maxConstTwo * (2 * r * ∫⁻ x, ‖g x‖ₑ) :=
      calc (r / 4) ^ (2 : ℝ) * volume ({x | r / 2 < vecMaxOp N g₂ x} \ Ωstar)
          ≤ (r / 4) ^ (2 : ℝ) * volume {x | (r / 4) ^ (2 : ℝ) ≤ S x} :=
            mul_le_mul_right (measure_mono hsub_S) _
        _ ≤ ∫⁻ x, S x := mul_meas_ge_le_lintegral₀ hS_meas.aemeasurable _
        _ ≤ maxConstTwo * (2 * r * ∫⁻ x, ‖g x‖ₑ) := hS_int
    have hr4_eq : (r / 4) ^ (2 : ℝ) = r * r / 16 := by
      rw [ENNReal.rpow_two, sq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        show (16 : ℝ≥0∞) = 4 * 4 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      ring
    rw [hr4_eq] at hcheb
    have h16mul : r * r * volume ({x | r / 2 < vecMaxOp N g₂ x} \ Ωstar) ≤
        32 * maxConstTwo * r * ∫⁻ x, ‖g x‖ₑ := by
      have h1 := mul_le_mul_right hcheb 16
      have hl : 16 * (r * r / 16 * volume ({x | r / 2 < vecMaxOp N g₂ x} \ Ωstar)) =
          r * r * volume ({x | r / 2 < vecMaxOp N g₂ x} \ Ωstar) := by
        rw [← mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      rw [hl] at h1
      exact h1.trans_eq (by ring)
    have hr_cancel : r * (r * volume ({x | r / 2 < vecMaxOp N g₂ x} \ Ωstar)) ≤
        r * (32 * maxConstTwo * ∫⁻ x, ‖g x‖ₑ) := by
      calc r * (r * volume ({x | r / 2 < vecMaxOp N g₂ x} \ Ωstar))
          = r * r * volume ({x | r / 2 < vecMaxOp N g₂ x} \ Ωstar) := by ring
        _ ≤ 32 * maxConstTwo * r * ∫⁻ x, ‖g x‖ₑ := h16mul
        _ = r * (32 * maxConstTwo * ∫⁻ x, ‖g x‖ₑ) := by ring
    exact (ENNReal.mul_le_mul_iff_right hr0 hrtop).mp hr_cancel
  -- Step G: Combine all three pieces.
  have hmeas_split : volume {x | r < vecMaxOp N g x} ≤
      volume {x | r / 2 < vecMaxOp N g₁ x} + volume Ωstar +
        volume ({x | r / 2 < vecMaxOp N g₂ x} \ Ωstar) := by
    have hsub2 : {x | r / 2 < vecMaxOp N g₂ x} ⊆
        Ωstar ∪ ({x | r / 2 < vecMaxOp N g₂ x} \ Ωstar) := fun x hx ↦ by
      by_cases h : x ∈ Ωstar
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    calc volume {x | r < vecMaxOp N g x}
        ≤ volume ({x | r / 2 < vecMaxOp N g₁ x} ∪ {x | r / 2 < vecMaxOp N g₂ x}) :=
          measure_mono hsub_union
      _ ≤ volume {x | r / 2 < vecMaxOp N g₁ x} + volume {x | r / 2 < vecMaxOp N g₂ x} :=
          measure_union_le _ _
      _ ≤ volume {x | r / 2 < vecMaxOp N g₁ x} +
            (volume Ωstar + volume ({x | r / 2 < vecMaxOp N g₂ x} \ Ωstar)) :=
          add_le_add le_rfl ((measure_mono hsub2).trans (measure_union_le _ _))
      _ = volume {x | r / 2 < vecMaxOp N g₁ x} + volume Ωstar +
            volume ({x | r / 2 < vecMaxOp N g₂ x} \ Ωstar) := (add_assoc _ _ _).symm
  calc r * volume {x | r < vecMaxOp N g x}
      ≤ r * (volume {x | r / 2 < vecMaxOp N g₁ x} + volume Ωstar +
          volume ({x | r / 2 < vecMaxOp N g₂ x} \ Ωstar)) :=
        mul_le_mul_right hmeas_split _
    _ = r * volume {x | r / 2 < vecMaxOp N g₁ x} + r * volume Ωstar +
          r * volume ({x | r / 2 < vecMaxOp N g₂ x} \ Ωstar) := by ring
    _ ≤ 4 * maxConstTwo * (∫⁻ x, ‖g x‖ₑ) + 3 * (∫⁻ x, ‖g x‖ₑ) +
          32 * maxConstTwo * (∫⁻ x, ‖g x‖ₑ) :=
        add_le_add (add_le_add hgood_bound hΩstar_bound) hbad_off_bound
    _ = (3 + 36 * maxConstTwo) * (∫⁻ x, ‖g x‖ₑ) := by ring

/-! ### 4. Marcinkiewicz interpolation for `1 / 2 < p < 1` -/

private noncomputable def vecMaxConst (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * p * (1 : ℝ) ^ (1 - 2 * p) / (2 * p - 1)) *
      ((3 + 36 * maxConstTwo) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-(1 : ℝ)))) +
    ENNReal.ofReal (2 * p * (1 : ℝ) ^ (2 - 2 * p) / (2 - 2 * p)) *
      (maxConstTwo * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-(2 : ℝ))))

private lemma vecMaxConst_ne_top (p : ℝ) : vecMaxConst p ≠ ⊤ := by
  dsimp only [vecMaxConst]
  refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top)
    exact ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.mul_ne_top (by norm_num) maxConstTwo_ne_top⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top maxConstTwo_ne_top ENNReal.ofReal_ne_top)

private lemma lintegral_vecMaxOp_rpow_le {N : ℕ} {p : ℝ} (hp₁ : 1 / 2 < p) (hp₂ : p < 1)
    (v : (Unit → ℝ) → EuclideanSpace ℝ (Fin N)) (hv : AEMeasurable v volume) :
    ∫⁻ x, (∑ i : Fin N, TauCeti.maximalFunction volume (fun y ↦ ‖v y i‖ₑ) x ^ (2 : ℝ)) ^ p ≤
      vecMaxConst p * ∫⁻ x, (∑ i : Fin N, ‖v x i‖ₑ ^ (2 : ℝ)) ^ p := by
  have h1lt : (1 : ℝ) < 2 * p := by linarith
  have hlt2 : 2 * p < 2 := by linarith
  have hinterp := TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le
    (T := vecMaxOp N) (μ := volume) (ν := volume)
    (p₀ := 1) (p := 2 * p) (p₁ := 2) (c := 1) (d := 1 / 2) (e := 1 / 2)
    (A₀ := 3 + 36 * maxConstTwo) (A₁ := maxConstTwo)
    hv (measurable_vecMaxOp N v).aemeasurable zero_lt_one h1lt hlt2
    zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    (fun g h hg _ ↦ ae_of_all _ (vecMaxOp_add_le hg))
    (fun g hg r ↦ weak_one_vecMaxOp g hg r)
    (fun g hg r ↦ weak_two_vecMaxOp g hg r)
  have hlhs : ∀ x, vecMaxOp N v x ^ (2 * p) =
      (∑ i : Fin N, TauCeti.maximalFunction volume (fun y ↦ ‖v y i‖ₑ) x ^ (2 : ℝ)) ^ p := fun x ↦ by
    dsimp only [vecMaxOp]
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (2 * p) = p by ring]
  have hrhs : ∀ x, ‖v x‖ₑ ^ (2 * p) = (∑ i : Fin N, ‖v x i‖ₑ ^ (2 : ℝ)) ^ p := fun x ↦ by
    rw [← enorm_euclidean_sq (v x), ← ENNReal.rpow_mul]
  dsimp only [vecMaxConst]
  simpa only [hlhs, hrhs] using hinterp

/-! ### 5. Extension to `ℝ≥0∞`-valued functions, `ℝ`, and countable families -/

private lemma ennreal_iSup_rpow {α : Type*} (f : α → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (⨆ a, f a) ^ r = ⨆ a, f a ^ r := by
  refine le_antisymm ?_ (iSup_le fun a ↦ ENNReal.rpow_le_rpow (le_iSup f a) hr.le)
  have h1 : ⨆ a, f a ≤ (⨆ a, f a ^ r) ^ r⁻¹ := by
    refine iSup_le fun a ↦ ?_
    have hle := ENNReal.rpow_le_rpow (le_iSup (fun b ↦ f b ^ r) a) (inv_nonneg.mpr hr.le)
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one] at hle
  have h2 := ENNReal.rpow_le_rpow h1 hr.le
  rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one] at h2

private lemma ennreal_finset_sum_iSup_nat {α : Type*} (s : Finset α) {f : α → ℕ → ℝ≥0∞}
    (hf : ∀ i ∈ s, Monotone (f i)) :
    ∑ i ∈ s, ⨆ n : ℕ, f i n = ⨆ n : ℕ, ∑ i ∈ s, f i n := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))]
    simp_rw [Finset.sum_cons]
    refine le_antisymm ?_ (iSup_le fun n ↦ add_le_add (le_iSup (f a) n)
      (le_iSup (fun m ↦ ∑ i ∈ s, f i m) n))
    rw [ENNReal.iSup_add, iSup_le_iff]
    intro m
    rw [ENNReal.add_iSup, iSup_le_iff]
    intro n
    have hm : f a m ≤ f a (max m n) := hf a (Finset.mem_cons_self a s) (le_max_left m n)
    have hn : ∑ i ∈ s, f i n ≤ ∑ i ∈ s, f i (max m n) :=
      Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_cons_of_mem hi) (le_max_right m n)
    exact (add_le_add hm hn).trans (le_iSup (fun k ↦ f a k + ∑ i ∈ s, f i k) (max m n))

private lemma lintegral_fin_unit_rpow_le {N : ℕ} {p : ℝ} (hp₁ : 1 / 2 < p) (hp₂ : p < 1)
    {h : Fin N → (Unit → ℝ) → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    ∫⁻ x, (∑ i : Fin N, TauCeti.maximalFunction volume (h i) x ^ (2 : ℝ)) ^ p ≤
      vecMaxConst p * ∫⁻ x, (∑ i : Fin N, h i x ^ (2 : ℝ)) ^ p := by
  have hp0 : 0 < p := by linarith
  -- Truncate `h i x` at `n : ℕ` so it becomes `ℝ`-valued.
  let htrunc : ℕ → Fin N → (Unit → ℝ) → ℝ≥0∞ := fun n i x ↦ min (h i x) (ENNReal.ofReal (n : ℝ))
  let v : ℕ → (Unit → ℝ) → EuclideanSpace ℝ (Fin N) := fun n x ↦
    (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i ↦ (htrunc n i x).toReal)
  have hv_meas : ∀ n, Measurable (v n) := fun n ↦ by
    refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.measurable.comp ?_
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact ((hh i).min measurable_const).ennreal_toReal
  have hv_coord : ∀ n x i, ‖v n x i‖ₑ = htrunc n i x := fun n x i ↦ by
    have hne : htrunc n i x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
    simp [v, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hne]
  have htrunc_mono : ∀ i, Monotone (fun n x ↦ htrunc n i x) := fun i m n hmn x ↦
    min_le_min le_rfl (ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hmn))
  have htrunc_iSup : ∀ i x, ⨆ n : ℕ, htrunc n i x = h i x := fun i x ↦ by
    refine le_antisymm (iSup_le fun n ↦ min_le_left _ _) ?_
    by_cases htop : h i x = ⊤
    · rw [htop]
      refine le_of_forall_lt fun c hc ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt c.toReal
      refine lt_of_lt_of_le ?_ (le_iSup (fun m ↦ htrunc m i x) n)
      simp only [htrunc, htop, min_eq_right le_top]
      rw [← ENNReal.ofReal_toReal hc.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hn)).mpr hn
    · obtain ⟨n, hn⟩ := exists_nat_gt (h i x).toReal
      refine le_trans ?_ (le_iSup (fun m ↦ htrunc m i x) n)
      have hle : h i x ≤ ENNReal.ofReal (n : ℝ) := by
        rw [← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal hn.le
      dsimp only [htrunc]
      rw [min_eq_left hle]
  have hmax_iSup : ∀ i x,
      TauCeti.maximalFunction volume (h i) x =
        ⨆ n : ℕ, TauCeti.maximalFunction volume (htrunc n i) x := fun i x ↦ by
    rw [TauCeti.maximalFunction_def]
    simp_rw [TauCeti.maximalFunction_def, eNorm_eq_self, setLAverage_eq]
    rw [iSup_comm]
    refine iSup_congr fun ρ ↦ ?_
    rw [iSup_comm]
    refine iSup_congr fun _ ↦ ?_
    have hfun : h i = fun y ↦ ⨆ n : ℕ, htrunc n i y := funext fun y ↦ (htrunc_iSup i y).symm
    rw [hfun, lintegral_iSup (fun n ↦ (hh i).min measurable_const) (htrunc_mono i),
      ENNReal.iSup_div]
  let F : ℕ → (Unit → ℝ) → ℝ≥0∞ := fun n x ↦
    (∑ i : Fin N, TauCeti.maximalFunction volume (htrunc n i) x ^ (2 : ℝ)) ^ p
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (TauCeti.measurable_maximalFunction volume _).pow_const (2 : ℝ)).pow_const p
  have hF_mono : Monotone F := fun m n hmn x ↦ by
    refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ ?_) hp0.le
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    exact TauCeti.maximalFunction_mono_ae (ae_of_all _ fun y ↦ by
      simpa only [eNorm_eq_self] using htrunc_mono i hmn y)
  have hF_iSup : ∀ x,
      (∑ i : Fin N, TauCeti.maximalFunction volume (h i) x ^ (2 : ℝ)) ^ p = ⨆ n : ℕ, F n x := by
    intro x
    have hsum_iSup : ∑ i : Fin N, TauCeti.maximalFunction volume (h i) x ^ (2 : ℝ) =
        ⨆ n : ℕ, ∑ i : Fin N, TauCeti.maximalFunction volume (htrunc n i) x ^ (2 : ℝ) := by
      have hterm : ∀ i : Fin N,
          TauCeti.maximalFunction volume (h i) x ^ (2 : ℝ) =
            ⨆ n : ℕ, TauCeti.maximalFunction volume (htrunc n i) x ^ (2 : ℝ) := fun i ↦ by
        rw [hmax_iSup i x]
        exact ennreal_iSup_rpow _ (by norm_num)
      simp_rw [hterm]
      have hmono_i : ∀ i : Fin N,
          Monotone (fun n ↦ TauCeti.maximalFunction volume (htrunc n i) x ^ (2 : ℝ)) :=
        fun i m n hmn ↦ ENNReal.rpow_le_rpow
          (TauCeti.maximalFunction_mono_ae (ae_of_all _ fun y ↦ by
            simpa only [eNorm_eq_self] using htrunc_mono i hmn y)) (by norm_num)
      exact ennreal_finset_sum_iSup_nat Finset.univ (fun i _ ↦ hmono_i i)
    rw [hsum_iSup, ennreal_iSup_rpow _ hp0]
  have hF_eq : (fun x ↦ (∑ i : Fin N, TauCeti.maximalFunction volume (h i) x ^ (2 : ℝ)) ^ p) =
      fun x ↦ ⨆ n : ℕ, F n x := funext hF_iSup
  rw [hF_eq, lintegral_iSup hF_meas hF_mono]
  refine iSup_le fun n ↦ ?_
  have hn := lintegral_vecMaxOp_rpow_le hp₁ hp₂ (v n) (hv_meas n).aemeasurable
  simp_rw [hv_coord] at hn
  refine hn.trans (mul_le_mul_right (lintegral_mono fun x ↦ ?_) _)
  refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ ?_) hp0.le
  exact ENNReal.rpow_le_rpow (min_le_left _ _) (by norm_num)

private lemma lintegral_fin_real_rpow_le {N : ℕ} {p : ℝ} (hp₁ : 1 / 2 < p) (hp₂ : p < 1)
    {g : Fin N → ℝ → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : ℝ, (∑ i : Fin N, TauCeti.maximalFunction volume (g i) x ^ (2 : ℝ)) ^ p ≤
      vecMaxConst p * ∫⁻ x : ℝ, (∑ i : Fin N, g i x ^ (2 : ℝ)) ^ p := by
  let e : (Unit → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique Unit ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique Unit ℝ
  let h : Fin N → (Unit → ℝ) → ℝ≥0∞ := fun i y ↦ g i (e y)
  have hh : ∀ i, Measurable (h i) := fun i ↦ (hg i).comp e.measurable
  have hmax_eq : ∀ i (y : Unit → ℝ),
      TauCeti.maximalFunction volume (h i) y = TauCeti.maximalFunction volume (g i) (e y) := by
    intro i y
    rw [TauCeti.maximalFunction_def, TauCeti.maximalFunction_def]
    refine iSup_congr fun ρ ↦ iSup_congr fun hρ ↦ ?_
    simp only [eNorm_eq_self, setLAverage_eq]
    have hpre : e ⁻¹' Metric.ball (e y) ρ = Metric.ball y ρ := by
      ext z
      simp only [Set.mem_preimage, Metric.mem_ball, dist_pi_lt_iff hρ, e,
        MeasurableEquiv.funUnique_apply]
      constructor
      · intro hlt u
        have hu : u = () := Subsingleton.elim u ()
        subst hu
        exact hlt
      · intro hlt
        exact hlt ()
    have hvol : volume (Metric.ball (e y) ρ) = volume (Metric.ball y ρ) := by
      rw [← hpre, hmp.measure_preimage measurableSet_ball.nullMeasurableSet]
    have hint : ∫⁻ t in Metric.ball (e y) ρ, g i t = ∫⁻ z in Metric.ball y ρ, h i z := by
      rw [← hpre]
      exact (hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding (g i)
        (Metric.ball (e y) ρ)).symm
    rw [hvol, hint]
  have h1 := lintegral_fin_unit_rpow_le hp₁ hp₂ hh
  have hlhs : ∫⁻ y : Unit → ℝ, (∑ i : Fin N, TauCeti.maximalFunction volume (h i) y ^ (2 : ℝ)) ^ p =
      ∫⁻ x : ℝ, (∑ i : Fin N, TauCeti.maximalFunction volume (g i) x ^ (2 : ℝ)) ^ p := by
    simp_rw [hmax_eq]
    exact hmp.lintegral_comp_emb e.measurableEmbedding
      (fun x : ℝ ↦ (∑ i : Fin N, TauCeti.maximalFunction volume (g i) x ^ (2 : ℝ)) ^ p)
  have hrhs : ∫⁻ y : Unit → ℝ, (∑ i : Fin N, h i y ^ (2 : ℝ)) ^ p =
      ∫⁻ x : ℝ, (∑ i : Fin N, g i x ^ (2 : ℝ)) ^ p :=
    hmp.lintegral_comp_emb e.measurableEmbedding
      (fun x : ℝ ↦ (∑ i : Fin N, g i x ^ (2 : ℝ)) ^ p)
  rwa [hlhs, hrhs] at h1

end FiniteVector

/-! ### 6. Main Theorem: Countable 1D Fefferman–Stein Inequality for `1 / 2 < p < 1` -/

/-- **One-dimensional Fefferman–Stein vector-valued maximal inequality** for $r = 2$ and
$1 / 2 < p < 1$: for every countable family of measurable functions
$g_k : \mathbb{R} \to [0, \infty]$,
$$\int_{\mathbb{R}} \Bigl(\sum_k M(g_k)(x)^2\Bigr)^p \, dx \le
  C(p) \int_{\mathbb{R}} \Bigl(\sum_k g_k(x)^2\Bigr)^p \, dx$$
for a finite constant $C(p) < \infty$ independent of the family. -/
theorem lintegral_tsum_maximalFunction_sq_rpow_le {ι : Type*} [Countable ι]
    {g : ι → ℝ → ℝ≥0∞} (hg : ∀ k, Measurable (g k)) {p : ℝ} (hp₁ : 1 / 2 < p) (hp₂ : p < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∫⁻ x : ℝ, (∑' k, TauCeti.maximalFunction volume (g k) x ^ (2 : ℝ)) ^ p ≤
        C * ∫⁻ x : ℝ, (∑' k, g k x ^ (2 : ℝ)) ^ p := by
  refine ⟨vecMaxConst p, vecMaxConst_ne_top p, ?_⟩
  have hp0 : 0 < p := by linarith
  -- Embed `ι` into `ℕ` so we only ever sum over `Fin N`.
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let f : ℕ → ℝ → ℝ≥0∞ := fun n x ↦ ⨆ (k : ι) (_ : e k = n), g k x
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    Measurable.iSup fun k ↦ Measurable.iSup fun _ ↦ hg k
  have hf_eq : ∀ k : ι, f (e k) = g k := fun k ↦ by
    ext x
    dsimp only [f]
    refine le_antisymm ?_ (le_iSup₂_of_le k rfl le_rfl)
    refine iSup₂_le fun k' hk' ↦ ?_
    rw [he hk']
  have hf_zero : ∀ n : ℕ, n ∉ Set.range e → f n = 0 := fun n hn ↦ by
    ext x
    dsimp only [f, Pi.zero_apply]
    refine le_antisymm ?_ bot_le
    refine iSup₂_le fun k hk ↦ False.elim (hn ⟨k, hk⟩)
  have htsum_eq : ∀ (Φ : (ℝ → ℝ≥0∞) → ℝ≥0∞), Φ 0 = 0 →
      (∑' k : ι, Φ (g k)) = ∑' n : ℕ, Φ (f n) := by
    intro Φ hΦ0
    have h1 : (∑' k : ι, Φ (f (e k))) = ∑' n : ℕ, Φ (f n) := by
      refine he.tsum_eq (f := fun n ↦ Φ (f n)) ?_
      intro n hn
      by_contra hnot
      have hfn : f n = 0 := hf_zero n hnot
      exact hn (by dsimp only; rw [hfn, hΦ0])
    simpa only [hf_eq] using h1
  have hlhs_eq : ∀ x : ℝ,
      (∑' k : ι, TauCeti.maximalFunction volume (g k) x ^ (2 : ℝ)) =
        ∑' n : ℕ, TauCeti.maximalFunction volume (f n) x ^ (2 : ℝ) := fun x ↦
    htsum_eq (fun u ↦ TauCeti.maximalFunction volume u x ^ (2 : ℝ)) (by
      rw [TauCeti.maximalFunction_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hrhs_eq : ∀ x : ℝ, (∑' k : ι, g k x ^ (2 : ℝ)) = ∑' n : ℕ, f n x ^ (2 : ℝ) := fun x ↦
    htsum_eq (fun u ↦ u x ^ (2 : ℝ)) (by
      simp [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)])
  simp_rw [hlhs_eq, hrhs_eq]
  -- Pass from `Fin N` to `ℕ` via monotone convergence.
  let U : ℕ → ℝ → ℝ≥0∞ := fun N x ↦
    (∑ i : Fin N, TauCeti.maximalFunction volume (f i) x ^ (2 : ℝ)) ^ p
  have hU_meas : ∀ N, Measurable (U N) := fun N ↦
    (Finset.measurable_sum (Finset.univ : Finset (Fin N)) fun i _ ↦
      (TauCeti.measurable_maximalFunction volume (f i)).pow_const (2 : ℝ)).pow_const p
  have hU_mono : Monotone U := fun M N hMN x ↦ by
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ TauCeti.maximalFunction volume (f n) x ^ (2 : ℝ)),
      Fin.sum_univ_eq_sum_range (fun n ↦ TauCeti.maximalFunction volume (f n) x ^ (2 : ℝ))]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hMN)
  have hU_iSup : ∀ x : ℝ,
      (∑' n : ℕ, TauCeti.maximalFunction volume (f n) x ^ (2 : ℝ)) ^ p = ⨆ N : ℕ, U N x := by
    intro x
    have htsum : (∑' n : ℕ, TauCeti.maximalFunction volume (f n) x ^ (2 : ℝ)) =
        ⨆ N : ℕ, ∑ i : Fin N, TauCeti.maximalFunction volume (f i) x ^ (2 : ℝ) := by
      simp_rw [Fin.sum_univ_eq_sum_range (fun n ↦ TauCeti.maximalFunction volume (f n) x ^ (2 : ℝ))]
      exact ENNReal.tsum_eq_iSup_nat
    rw [htsum, ennreal_iSup_rpow _ hp0]
  have hU_fun : (fun x : ℝ ↦ (∑' n : ℕ, TauCeti.maximalFunction volume (f n) x ^ (2 : ℝ)) ^ p) =
      fun x : ℝ ↦ ⨆ N : ℕ, U N x := funext hU_iSup
  rw [hU_fun, lintegral_iSup hU_meas hU_mono]
  refine iSup_le fun N ↦ ?_
  have hN := lintegral_fin_real_rpow_le hp₁ hp₂ (g := fun i : Fin N ↦ f i) (fun i ↦ hf_meas i)
  refine hN.trans (mul_le_mul_right (lintegral_mono fun x ↦ ?_) _)
  refine ENNReal.rpow_le_rpow ?_ hp0.le
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ f n x ^ (2 : ℝ))]
  exact sum_le_tsum (Finset.range N)

end PaperLib.Analysis.InnerFunctionRegularity
