module

public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import PaperLib.Probability.RoughPath.Sewing
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Young Integration by Parts, Bochner Identification, and Associativity

This module develops integration by parts for Young integrals against continuous bilinear pairings
(Friz and Hairer 2020, Exercise 7.4), $1$-variation regularity and Young-integral identification
for indefinite Bochner interval integrals, associativity of Young integration with Lipschitz left
integrands, right continuous linear postcomposition, affine time rescaling, and a concrete
polynomial non-vacuity witness.

## Main declarations

- `RoughPath.youngIntegral_bilinear_product_rule`: bilinear Young integration by parts
  $B(f(t), g(t)) - B(f(s), g(s)) = \int_s^t B(f)\,\mathrm{d}g +
  \int_s^t B^{\mathrm{flip}}(g)\,\mathrm{d}f$
  for $\beta$-Hölder $f$ and $\alpha$-Hölder $g$ with $\alpha + \beta > 1$.
- `RoughPath.hasFinitePVariationOn_one_intervalIntegral`: finite $1$-variation on $[a, b]$ and
  subinterval $1$-variation bound by $\int_s^t \|g(r)\|\,\mathrm{d}r$ for indefinite Bochner
  integrals $t \mapsto x_0 + \int_a^t g(r)\,\mathrm{d}r$.
- `RoughPath.youngIntegral_intervalIntegral_right`: exact identification
  $\int_s^t \Phi\,\mathrm{d}(x_0 + \int_a^\cdot g) = \int_s^t \Phi(r)(g(r))\,\mathrm{d}r$ for
  continuous $\Phi$ on $[a, b]$ and interval integrable $g$.
- `RoughPath.youngIntegral_assoc_left_lipschitz`: associativity
  $\int_s^t \Phi\,\mathrm{d}(z_0 + \int_a^\cdot H\,\mathrm{d}X) =
  \int_s^t (\Phi \circ H)\,\mathrm{d}X$
  for Lipschitz $\Phi$, $\beta$-Hölder $H$, and $\alpha$-Hölder $X$ ($\alpha + \beta > 1$).
- `RoughPath.youngIntegral_linearMap_comp_right`: right postcomposition
  $\int_s^t H\,\mathrm{d}(A \circ X) = \int_s^t (H \circ A)\,\mathrm{d}X$.
- `RoughPath.youngIntegral_affineTime_rescale`: affine time rescaling
  $\int_s^t H(\cdot\, T)\,\mathrm{d}X = \int_{sT}^{tT} H\,\mathrm{d}(X(\cdot / T))$ for $T > 0$.
- `RoughPath.youngProduct_polynomial_witness`: non-vacuity witness with $f(t) = t$ and
  $g(t) = t^2$ on $[0, 1]$, giving $\int_0^1 t\,\mathrm{d}(t^2) = 2/3$ and
  $\int_0^1 t^2\,\mathrm{d}t = 1/3$.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace RoughPath

/-! ### Private dyadic decay and scaling helpers -/

private lemma tendsto_two_pow_mul_div_rpow {C d θ : ℝ} (hd : 0 ≤ d) (hθ : 1 < θ) :
    Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ) * (C * (d / (2 : ℝ) ^ n) ^ θ)) atTop (𝓝 0) := by
  have hrew : (fun n : ℕ ↦ (2 ^ n : ℝ) * (C * (d / (2 : ℝ) ^ n) ^ θ)) =
      fun n : ℕ ↦ (C * d ^ θ) * ((2 : ℝ) ^ (1 - θ)) ^ n := by
    ext n
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [Real.div_rpow hd h2.le]
    have hpow : (2 : ℝ) ^ n / ((2 : ℝ) ^ n) ^ θ = ((2 : ℝ) ^ (1 - θ)) ^ n := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_sub zero_lt_two, ← Real.rpow_natCast ((2 : ℝ) ^ (1 - θ)) n,
        ← Real.rpow_mul zero_le_two]
      exact congrArg ((2 : ℝ) ^ ·) (by ring)
    calc (2 ^ n : ℝ) * (C * (d ^ θ / ((2 : ℝ) ^ n) ^ θ))
        = (C * d ^ θ) * ((2 : ℝ) ^ n / ((2 : ℝ) ^ n) ^ θ) := by ring
      _ = (C * d ^ θ) * ((2 : ℝ) ^ (1 - θ)) ^ n := by rw [hpow]
  rw [hrew]
  have hbase_lt : (2 : ℝ) ^ (1 - θ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.rpow_nonneg zero_le_two _) hbase_lt).const_mul (C * d ^ θ)

private lemma rpow_le_mul_rpow_of_le {d D p q : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D)
    (hq : 0 < q) (hqp : q ≤ p) : d ^ p ≤ D ^ (p - q) * d ^ q := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · have hp : p ≠ 0 := (hq.trans_le hqp).ne'
    simp [Real.zero_rpow hp, Real.zero_rpow hq.ne']
  · calc d ^ p = d ^ ((p - q) + q) := congrArg (d ^ ·) (by ring)
      _ = d ^ (p - q) * d ^ q := Real.rpow_add hd_pos _ _
      _ ≤ D ^ (p - q) * d ^ q :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hd_pos.le hdD (sub_nonneg.mpr hqp))
            (Real.rpow_nonneg hd_pos.le q)

/-! ### Bilinear Young integration by parts -/

section BilinearProductRule

/-- **Bilinear Young integration by parts** (Friz and Hairer 2020, Exercise 7.4). If
$B : E_1 \to_{\mathbb{R}} E_2 \to_{\mathbb{R}} F$ is a continuous bilinear map, $f$ is
$\beta$-Hölder on $[a, b]$, and $g$ is $\alpha$-Hölder on $[a, b]$ with $\alpha, \beta > 0$ and
$\alpha + \beta > 1$, then for all $s, t \in [a, b]$,
$$B(f(t), g(t)) - B(f(s), g(s)) = \int_s^t B(f)\,\mathrm{d}g +
  \int_s^t B^{\mathrm{flip}}(g)\,\mathrm{d}f.$$ -/
theorem youngIntegral_bilinear_product_rule
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {a b α β C_f C_g : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 < α + β) (hCf : 0 ≤ C_f) (hCg : 0 ≤ C_g)
    {f : ℝ → E₁} {g : ℝ → E₂}
    (hf : ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → ‖f t - f s‖ ≤ C_f * |t - s| ^ β)
    (hg : ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → ‖g t - g s‖ ≤ C_g * |t - s| ^ α)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    B (f t) (g t) - B (f s) (g s) =
      youngIntegral (fun u ↦ B (f u)) g (s, t) +
        youngIntegral (fun u ↦ B.flip (g u)) f (s, t) := by
  have hBf : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b →
      ‖B (f v) - B (f u)‖ ≤ (‖B‖ * C_f) * |v - u| ^ β := fun u v hu hv ↦ by
    rw [← map_sub]
    exact (B.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hf hu hv) (norm_nonneg B)).trans_eq (by ring))
  have hBg : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b →
      ‖B.flip (g v) - B.flip (g u)‖ ≤ (‖B‖ * C_g) * |v - u| ^ α := fun u v hu hv ↦ by
    rw [← map_sub]
    exact ((B.flip.le_opNorm _).trans_eq (by rw [B.opNorm_flip])).trans
      ((mul_le_mul_of_nonneg_left (hg hu hv) (norm_nonneg B)).trans_eq (by ring))
  have hle : ∀ ⦃p q : ℝ⦄, p ∈ Icc a b → q ∈ Icc a b → p ≤ q →
      B (f q) (g q) - B (f p) (g p) =
        youngIntegral (fun u ↦ B (f u)) g (p, q) +
          youngIntegral (fun u ↦ B.flip (g u)) f (p, q) := by
    intro p q hp hq hpq
    have hpq_sub : Icc p q ⊆ Icc a b := Icc_subset_Icc hp.1 hq.2
    have hcob₁ : ∀ ⦃u v w : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → w ∈ Icc a b → u ≤ v → v ≤ w →
        ‖germCoboundary (youngGerm (fun x ↦ B (f x)) g) (u, v, w)‖ ≤
          (‖B‖ * C_f) * C_g * (timeControl (u, w) : ℝ) ^ (α + β) := by
      intro u v w hu hv hw huv hvw
      rw [timeControl_of_le (huv.trans hvw)]
      exact norm_germCoboundary_youngGerm_le hα.le hβ.le hCg
        (mul_nonneg (norm_nonneg B) hCf) hg hBf hu hv hw huv hvw
    have hcob₂ : ∀ ⦃u v w : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → w ∈ Icc a b → u ≤ v → v ≤ w →
        ‖germCoboundary (youngGerm (fun x ↦ B.flip (g x)) f) (u, v, w)‖ ≤
          (‖B‖ * C_g) * C_f * (timeControl (u, w) : ℝ) ^ (β + α) := by
      intro u v w hu hv hw huv hvw
      rw [timeControl_of_le (huv.trans hvw)]
      exact norm_germCoboundary_youngGerm_le hβ.le hα.le hCf
        (mul_nonneg (norm_nonneg B) hCg) hf hBg hu hv hw huv hvw
    have htend₁ : Tendsto (fun n ↦ dyadicGermSum n (youngGerm (fun u ↦ B (f u)) g) (p, q))
        atTop (𝓝 (youngIntegral (fun u ↦ B (f u)) g (p, q))) := by
      rw [youngIntegral_apply]
      exact tendsto_dyadicGermSum_sewingMap (isControlOn_timeControl (Icc a b))
        continuous_timeControl.continuousOn hαβ (by positivity) hcob₁ hp hq hpq
    have htend₂ : Tendsto (fun n ↦ dyadicGermSum n (youngGerm (fun u ↦ B.flip (g u)) f) (p, q))
        atTop (𝓝 (youngIntegral (fun u ↦ B.flip (g u)) f (p, q))) := by
      rw [youngIntegral_apply]
      exact tendsto_dyadicGermSum_sewingMap (isControlOn_timeControl (Icc a b))
        continuous_timeControl.continuousOn (by linarith) (by positivity) hcob₂ hp hq hpq
    have hdiff_tend : Tendsto
        (fun n ↦ (B (f q) (g q) - B (f p) (g p)) -
          (dyadicGermSum n (youngGerm (fun u ↦ B (f u)) g) (p, q) +
            dyadicGermSum n (youngGerm (fun u ↦ B.flip (g u)) f) (p, q)))
        atTop (𝓝 ((B (f q) (g q) - B (f p) (g p)) -
          (youngIntegral (fun u ↦ B (f u)) g (p, q) +
            youngIntegral (fun u ↦ B.flip (g u)) f (p, q)))) :=
      tendsto_const_nhds.sub (htend₁.add htend₂)
    have hbound : ∀ n : ℕ,
        ‖(B (f q) (g q) - B (f p) (g p)) -
          (dyadicGermSum n (youngGerm (fun u ↦ B (f u)) g) (p, q) +
            dyadicGermSum n (youngGerm (fun u ↦ B.flip (g u)) f) (p, q))‖ ≤
          (2 ^ n : ℝ) * ((‖B‖ * C_f * C_g) * ((q - p) / (2 : ℝ) ^ n) ^ (α + β)) := by
      intro n
      have htel : B (f q) (g q) - B (f p) (g p) =
          dyadicGermSum n (chordalIncrement (fun u ↦ B (f u) (g u))) (p, q) := by
        rw [dyadicGermSum_chordalIncrement]
      rw [htel]
      simp only [dyadicGermSum_apply, partitionGermSum_def]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      have hcross : ∀ k : Fin (2 ^ n),
          chordalIncrement (fun u ↦ B (f u) (g u))
              (dyadicInterpNode n p q k.castSucc, dyadicInterpNode n p q k.succ) -
            (youngGerm (fun u ↦ B (f u)) g
              (dyadicInterpNode n p q k.castSucc, dyadicInterpNode n p q k.succ) +
              youngGerm (fun u ↦ B.flip (g u)) f
                (dyadicInterpNode n p q k.castSucc, dyadicInterpNode n p q k.succ)) =
            B (f (dyadicInterpNode n p q k.succ) - f (dyadicInterpNode n p q k.castSucc))
              (g (dyadicInterpNode n p q k.succ) - g (dyadicInterpNode n p q k.castSucc)) := by
        intro k
        simp only [chordalIncrement_apply, youngGerm_apply, ContinuousLinearMap.flip_apply,
          map_sub, sub_apply]
        abel
      simp_rw [hcross]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k : Fin (2 ^ n),
          ‖B (f (dyadicInterpNode n p q k.succ) - f (dyadicInterpNode n p q k.castSucc))
              (g (dyadicInterpNode n p q k.succ) - g (dyadicInterpNode n p q k.castSucc))‖ ≤
            (‖B‖ * C_f * C_g) * ((q - p) / (2 : ℝ) ^ n) ^ (α + β) := by
        intro k
        let u := dyadicInterpNode n p q k.castSucc
        let v := dyadicInterpNode n p q k.succ
        have hu : u ∈ Icc a b := hpq_sub (dyadicInterpNode_mem_Icc n hpq k.castSucc)
        have hv : v ∈ Icc a b := hpq_sub (dyadicInterpNode_mem_Icc n hpq k.succ)
        have hstep : |v - u| = (q - p) / (2 : ℝ) ^ n := by
          rw [show v - u = (q - p) / (2 : ℝ) ^ n from
              dyadicInterpNode_succ_sub_castSucc n p q k,
            abs_of_nonneg (div_nonneg (sub_nonneg.mpr hpq) (by positivity))]
        calc ‖B (f v - f u) (g v - g u)‖
            ≤ ‖B (f v - f u)‖ * ‖g v - g u‖ := (B _).le_opNorm _
          _ ≤ (‖B‖ * ‖f v - f u‖) * ‖g v - g u‖ :=
              mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
          _ ≤ (‖B‖ * (C_f * |v - u| ^ β)) * (C_g * |v - u| ^ α) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (hf hu hv) (norm_nonneg B))
                (hg hu hv) (norm_nonneg _) (by positivity)
          _ = (‖B‖ * C_f * C_g) * (|v - u| ^ α * |v - u| ^ β) := by ring
          _ = (‖B‖ * C_f * C_g) * ((q - p) / (2 : ℝ) ^ n) ^ (α + β) := by
              rw [hstep]
              congr 1
              rcases eq_or_lt_of_le (div_nonneg (sub_nonneg.mpr hpq) (by positivity :
                  (0 : ℝ) ≤ (2 : ℝ) ^ n)) with hd0 | hd_pos
              · rw [← hd0, Real.zero_rpow hα.ne', Real.zero_rpow hβ.ne',
                  Real.zero_rpow (by linarith), zero_mul]
              · rw [← Real.rpow_add hd_pos]
      calc ∑ k : Fin (2 ^ n),
            ‖B (f (dyadicInterpNode n p q k.succ) - f (dyadicInterpNode n p q k.castSucc))
                (g (dyadicInterpNode n p q k.succ) - g (dyadicInterpNode n p q k.castSucc))‖
          ≤ ∑ _k : Fin (2 ^ n), (‖B‖ * C_f * C_g) * ((q - p) / (2 : ℝ) ^ n) ^ (α + β) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (2 ^ n : ℝ) * ((‖B‖ * C_f * C_g) * ((q - p) / (2 : ℝ) ^ n) ^ (α + β)) := by
            simp
    have hnorm0 : Tendsto (fun n ↦ ‖(B (f q) (g q) - B (f p) (g p)) -
        (dyadicGermSum n (youngGerm (fun u ↦ B (f u)) g) (p, q) +
          dyadicGermSum n (youngGerm (fun u ↦ B.flip (g u)) f) (p, q))‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_two_pow_mul_div_rpow (sub_nonneg.mpr hpq) hαβ)
        (fun _ ↦ norm_nonneg _) hbound
    have hnorm_lim : ‖(B (f q) (g q) - B (f p) (g p)) -
        (youngIntegral (fun u ↦ B (f u)) g (p, q) +
          youngIntegral (fun u ↦ B.flip (g u)) f (p, q))‖ = 0 :=
      tendsto_nhds_unique hdiff_tend.norm hnorm0
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_lim)
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · have hswap := hle ht hs hts.le
    rw [youngIntegral_apply, youngIntegral_apply, sewingMap_swap_of_lt _ hts,
      sewingMap_swap_of_lt _ hts, ← youngIntegral_apply, ← youngIntegral_apply]
    have hneg : B (f t) (g t) - B (f s) (g s) = -(B (f s) (g s) - B (f t) (g t)) := by abel
    rw [hneg, hswap]
    abel

end BilinearProductRule

/-! ### Finite 1-variation and Young integration against Bochner integrals -/

section IntervalIntegral

private lemma sum_dist_intervalIntegral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s t : ℝ} (hab : a ≤ b) {g : ℝ → E}
    (hg : IntervalIntegrable g volume a b) (x₀ : E)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {n : ℕ} {u : ℕ → ℝ} (hu : MonotoneOn u (Iic n)) (hus : ∀ i ≤ n, u i ∈ Icc s t) :
    ∑ i ∈ Finset.range n,
        dist (x₀ + ∫ r in a..u (i + 1), g r) (x₀ + ∫ r in a..u i, g r) ^ (1 : ℝ) ≤
      ∫ r in s..t, ‖g r‖ := by
  have hg_sub : ∀ {p q : ℝ}, p ∈ Icc a b → q ∈ Icc a b → IntervalIntegrable g volume p q :=
    fun hp hq ↦ hg.mono_set ((uIcc_of_le hab).symm ▸ uIcc_subset_Icc hp hq)
  have hg_norm : IntervalIntegrable (fun r ↦ ‖g r‖) volume a b := hg.norm
  have hgn_sub : ∀ {p q : ℝ}, p ∈ Icc a b → q ∈ Icc a b →
      IntervalIntegrable (fun r ↦ ‖g r‖) volume p q :=
    fun hp hq ↦ hg_norm.mono_set ((uIcc_of_le hab).symm ▸ uIcc_subset_Icc hp hq)
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hu_ab : ∀ i ≤ n, u i ∈ Icc a b := fun i hi ↦ Icc_subset_Icc hs.1 ht.2 (hus i hi)
  have hterm : ∀ i ∈ Finset.range n,
      dist (x₀ + ∫ r in a..u (i + 1), g r) (x₀ + ∫ r in a..u i, g r) ^ (1 : ℝ) ≤
        ∫ r in u i..u (i + 1), ‖g r‖ := fun i hi ↦ by
    have hi' : i < n := Finset.mem_range.mp hi
    rw [Real.rpow_one, dist_eq_norm, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hg_sub ha_mem (hu_ab (i + 1) hi'))
        (hg_sub ha_mem (hu_ab i hi'.le))]
    exact intervalIntegral.norm_integral_le_integral_norm (hu hi'.le hi' (Nat.le_succ i))
  have hsum_adj : ∑ i ∈ Finset.range n, ∫ r in u i..u (i + 1), ‖g r‖ =
      ∫ r in u 0..u n, ‖g r‖ :=
    intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
      hgn_sub (hu_ab k hk.le) (hu_ab (k + 1) hk)
  have hu0_mem : u 0 ∈ Icc s t := hus 0 (Nat.zero_le n)
  have hun_mem : u n ∈ Icc s t := hus n le_rfl
  have hsplit : (∫ r in s..u 0, ‖g r‖) + (∫ r in u 0..u n, ‖g r‖) +
      (∫ r in u n..t, ‖g r‖) = ∫ r in s..t, ‖g r‖ := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hgn_sub hs (hu_ab 0 (Nat.zero_le n)))
        (hgn_sub (hu_ab 0 (Nat.zero_le n)) (hu_ab n le_rfl)),
      intervalIntegral.integral_add_adjacent_intervals
        (hgn_sub hs (hu_ab n le_rfl)) (hgn_sub (hu_ab n le_rfl) ht)]
  have hnonneg1 : 0 ≤ ∫ r in s..u 0, ‖g r‖ :=
    intervalIntegral.integral_nonneg hu0_mem.1 fun _ _ ↦ norm_nonneg _
  have hnonneg2 : 0 ≤ ∫ r in u n..t, ‖g r‖ :=
    intervalIntegral.integral_nonneg hun_mem.2 fun _ _ ↦ norm_nonneg _
  calc ∑ i ∈ Finset.range n,
        dist (x₀ + ∫ r in a..u (i + 1), g r) (x₀ + ∫ r in a..u i, g r) ^ (1 : ℝ)
      ≤ ∑ i ∈ Finset.range n, ∫ r in u i..u (i + 1), ‖g r‖ := Finset.sum_le_sum hterm
    _ = ∫ r in u 0..u n, ‖g r‖ := hsum_adj
    _ ≤ ∫ r in s..t, ‖g r‖ := by linarith

/-- **Finite $1$-variation of indefinite Bochner integrals.** For any interval integrable map
$g : \mathbb{R} \to E$ on $[a, b]$ ($a \le b$) into a real normed space $E$ and basepoint
$x_0 \in E$, the indefinite integral $t \mapsto x_0 + \int_a^t g(r)\,\mathrm{d}r$ has finite
$1$-variation on $[a, b]$, and its $1$-variation seminorm on every subinterval $[s, t] \subseteq
[a, b]$ is bounded by $\int_s^t \|g(r)\|\,\mathrm{d}r$. -/
theorem hasFinitePVariationOn_one_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → E} (hg : IntervalIntegrable g volume a b) (x₀ : E) :
    HasFinitePVariationOn 1 (fun t ↦ x₀ + ∫ r in a..t, g r) (Icc a b) ∧
      ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
        pVariationSeminorm 1 (fun t ↦ x₀ + ∫ r in a..t, g r) (Icc s t) ≤ ∫ r in s..t, ‖g r‖ := by
  refine ⟨hasFinitePVariationOn_of_sum_dist_rpow_le zero_lt_one fun n u hu hus ↦
      sum_dist_intervalIntegral_le hab hg x₀ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
        hu hus,
    fun s t hs ht hst ↦ ?_⟩
  have hnonneg : 0 ≤ ∫ r in s..t, ‖g r‖ :=
    intervalIntegral.integral_nonneg hst fun _ _ ↦ norm_nonneg _
  refine pVariationSeminorm_le_of_sum_dist_rpow_le zero_lt_one hnonneg fun n u hu hus ↦ ?_
  rw [Real.rpow_one]
  exact sum_dist_intervalIntegral_le hab hg x₀ hs ht hu hus

private lemma intervalIntegrable_clm_apply_of_continuousOn
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a ≤ b) {Φ : ℝ → V →L[ℝ] F} (hΦ : ContinuousOn Φ (Icc a b))
    {g : ℝ → V} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun r ↦ Φ r (g r)) volume a b := by
  have hΦ_meas : AEStronglyMeasurable Φ (volume.restrict (Ioc a b)) :=
    (hΦ.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
  have hmeas : AEStronglyMeasurable (fun r ↦ Φ r (g r)) (volume.restrict (uIoc a b)) := by
    rw [uIoc_of_le hab]
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V)
      (F := F)).continuous.comp_aestronglyMeasurable (hΦ_meas.prodMk hg.aestronglyMeasurable)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ
  refine hg.norm.const_mul M |>.mono_fun' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [uIoc_of_le hab] at hr
  exact ((Φ r).le_opNorm (g r)).trans (mul_le_mul_of_nonneg_right (hM r (Ioc_subset_Icc_self hr))
    (norm_nonneg _))

/-- **Young integration against an indefinite Bochner integral.** If $V$ and $F$ are Banach spaces,
$\Phi : \mathbb{R} \to \mathcal{L}(V, F)$ is continuous on $[a, b]$ ($a \le b$),
$g : \mathbb{R} \to V$ is interval integrable on $[a, b]$, and $x_0 \in V$, then for all
$s, t \in [a, b]$,
$$\int_s^t \Phi\,\mathrm{d}\Bigl(x_0 + \int_a^\cdot g(r)\,\mathrm{d}r\Bigr) =
  \int_s^t \Phi(r)(g(r))\,\mathrm{d}r.$$ -/
theorem youngIntegral_intervalIntegral_right
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} (hab : a ≤ b) {Φ : ℝ → V →L[ℝ] F} (hΦ : ContinuousOn Φ (Icc a b))
    {g : ℝ → V} (hg : IntervalIntegrable g volume a b) (x₀ : V)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    youngIntegral Φ (fun u ↦ x₀ + ∫ r in a..u, g r) (s, t) = ∫ r in s..t, Φ r (g r) := by
  let Z : ℝ → V := fun u ↦ x₀ + ∫ r in a..u, g r
  have hΦg : IntervalIntegrable (fun r ↦ Φ r (g r)) volume a b :=
    intervalIntegrable_clm_apply_of_continuousOn hab hΦ hg
  have hg_sub : ∀ {p q : ℝ}, p ∈ Icc a b → q ∈ Icc a b → IntervalIntegrable g volume p q :=
    fun hp hq ↦ hg.mono_set ((uIcc_of_le hab).symm ▸ uIcc_subset_Icc hp hq)
  have hΦg_sub : ∀ {p q : ℝ}, p ∈ Icc a b → q ∈ Icc a b →
      IntervalIntegrable (fun r ↦ Φ r (g r)) volume p q :=
    fun hp hq ↦ hΦg.mono_set ((uIcc_of_le hab).symm ▸ uIcc_subset_Icc hp hq)
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hle : ∀ ⦃p q : ℝ⦄, p ∈ Icc a b → q ∈ Icc a b → p ≤ q →
      youngIntegral Φ Z (p, q) = ∫ r in p..q, Φ r (g r) := by
    intro p q hp hq hpq
    have hpq_sub : Icc p q ⊆ Icc a b := Icc_subset_Icc hp.1 hq.2
    have htend : Tendsto (fun n ↦ dyadicGermSum n (youngGerm Φ Z) (p, q)) atTop
        (𝓝 (∫ r in p..q, Φ r (g r))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let I : ℝ := ∫ r in p..q, ‖g r‖
      have hI : 0 ≤ I := intervalIntegral.integral_nonneg hpq fun _ _ ↦ norm_nonneg _
      let η : ℝ := ε / (2 * (I + 1))
      have hη : 0 < η := div_pos hε (by linarith)
      obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hΦ) η hη
      have hmesh : Tendsto (fun n : ℕ ↦ (q - p) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hmesh.eventually (gt_mem_nhds hδ))
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      let u : ℕ → ℝ := fun k ↦ p + (k : ℝ) * ((q - p) / (2 : ℝ) ^ n)
      have hu_eq : ∀ k : Fin (2 ^ n + 1), dyadicInterpNode n p q k = u k := fun _ ↦ rfl
      have hu_mem : ∀ k ≤ 2 ^ n, u k ∈ Icc a b := fun k hk ↦
        hpq_sub (dyadicInterpNode_mem_Icc n hpq ⟨k, Nat.lt_succ_of_le hk⟩)
      have hu_le : ∀ k < 2 ^ n, u k ≤ u (k + 1) := fun k hk ↦
        show dyadicInterpNode n p q ⟨k, Nat.lt_succ_of_le hk.le⟩ ≤
            dyadicInterpNode n p q ⟨k + 1, Nat.lt_succ_of_le hk⟩ from
          monotone_dyadicInterpNode n hpq (Fin.castSucc_le_succ ⟨k, hk⟩)
      have hu_zero : u 0 = p := dyadicInterpNode_zero n p q
      have hu_last : u (2 ^ n) = q := dyadicInterpNode_last n p q
      have hdyad_sum : dyadicGermSum n (youngGerm Φ Z) (p, q) =
          ∑ k ∈ Finset.range (2 ^ n), ∫ r in u k..u (k + 1), Φ (u k) (g r) := by
        rw [dyadicGermSum_apply, partitionGermSum_def, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk' : (k : ℕ) < 2 ^ n := k.isLt
        have hmem_k := hu_mem k hk'.le
        have hmem_succ := hu_mem (k + 1) hk'
        simp only [youngGerm_apply, Z, Fin.val_castSucc, Fin.val_succ, hu_eq]
        rw [add_sub_add_left_eq_sub,
          intervalIntegral.integral_interval_sub_left (hg_sub ha_mem hmem_succ)
            (hg_sub ha_mem hmem_k),
          ← (Φ (u k)).intervalIntegral_comp_comm (hg_sub hmem_k hmem_succ)]
      have hint_sum : ∫ r in p..q, Φ r (g r) =
          ∑ k ∈ Finset.range (2 ^ n), ∫ r in u k..u (k + 1), Φ r (g r) := by
        rw [← hu_zero, ← hu_last]
        exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
          hΦg_sub (hu_mem k hk.le) (hu_mem (k + 1) hk)).symm
      have hnorm_sum : ∫ r in p..q, ‖g r‖ =
          ∑ k ∈ Finset.range (2 ^ n), ∫ r in u k..u (k + 1), ‖g r‖ := by
        rw [← hu_zero, ← hu_last]
        exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
          (hg_sub (hu_mem k hk.le) (hu_mem (k + 1) hk)).norm).symm
      have hΦk_int : ∀ k < 2 ^ n,
          IntervalIntegrable (fun r ↦ Φ (u k) (g r)) volume (u k) (u (k + 1)) := fun k hk' ↦
        intervalIntegrable_clm_apply_of_continuousOn (hu_le k hk') continuousOn_const
          (hg_sub (hu_mem k hk'.le) (hu_mem (k + 1) hk'))
      rw [dist_eq_norm, hdyad_sum, hint_sum, ← Finset.sum_sub_distrib]
      have hterm_sub : ∀ k ∈ Finset.range (2 ^ n),
          (∫ r in u k..u (k + 1), Φ (u k) (g r)) - (∫ r in u k..u (k + 1), Φ r (g r)) =
            ∫ r in u k..u (k + 1), (Φ (u k) - Φ r) (g r) := fun k hk ↦ by
        have hk' : k < 2 ^ n := Finset.mem_range.mp hk
        rw [← intervalIntegral.integral_sub (hΦk_int k hk')
          (hΦg_sub (hu_mem k hk'.le) (hu_mem (k + 1) hk'))]
        rfl
      rw [Finset.sum_congr rfl hterm_sub]
      have hterm_bound : ∀ k ∈ Finset.range (2 ^ n),
          ‖∫ r in u k..u (k + 1), (Φ (u k) - Φ r) (g r)‖ ≤
            η * ∫ r in u k..u (k + 1), ‖g r‖ := fun k hk ↦ by
        have hk' : k < 2 ^ n := Finset.mem_range.mp hk
        have hmem_k := hu_mem k hk'.le
        have hmem_succ := hu_mem (k + 1) hk'
        have hle_k := hu_le k hk'
        have hsub_int :
            IntervalIntegrable (fun r ↦ (Φ (u k) - Φ r) (g r)) volume (u k) (u (k + 1)) :=
          (hΦk_int k hk').sub (hΦg_sub hmem_k hmem_succ)
        refine (intervalIntegral.norm_integral_le_integral_norm hle_k).trans ?_
        refine (intervalIntegral.integral_mono_on hle_k hsub_int.norm
          ((hg_sub hmem_k hmem_succ).norm.const_mul η) fun r hr ↦ ?_).trans_eq
          (intervalIntegral.integral_const_mul η fun r ↦ ‖g r‖)
        have hr_ab : r ∈ Icc a b := Icc_subset_Icc hmem_k.1 hmem_succ.2 hr
        have hstep_len : u (k + 1) - u k = (q - p) / (2 : ℝ) ^ n := by
          dsimp only [u]
          push_cast
          ring
        have hdist_r : dist (u k) r < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.1)]
          linarith [hr.2, hstep_len, hN n hn]
        have hΦ_le : ‖Φ (u k) - Φ r‖ ≤ η :=
          (dist_eq_norm (Φ (u k)) (Φ r) ▸ hdist (u k) hmem_k r hr_ab hdist_r).le
        exact ((Φ (u k) - Φ r).le_opNorm (g r)).trans (mul_le_mul_of_nonneg_right hΦ_le
          (norm_nonneg _))
      calc ‖∑ k ∈ Finset.range (2 ^ n), ∫ r in u k..u (k + 1), (Φ (u k) - Φ r) (g r)‖
          ≤ ∑ k ∈ Finset.range (2 ^ n), ‖∫ r in u k..u (k + 1), (Φ (u k) - Φ r) (g r)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (2 ^ n), η * ∫ r in u k..u (k + 1), ‖g r‖ :=
            Finset.sum_le_sum hterm_bound
        _ = η * I := by rw [← Finset.mul_sum, ← hnorm_sum]
        _ < ε := by
            have hlt : I < 2 * (I + 1) := by linarith
            calc η * I = ε * (I / (2 * (I + 1))) := by dsimp [η]; ring
              _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr hlt) hε
              _ = ε := mul_one ε
    rw [youngIntegral_apply]
    exact sewingMap_of_tendsto_of_le hpq htend
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · rw [youngIntegral_apply, sewingMap_swap_of_lt _ hts, ← youngIntegral_apply,
      hle ht hs hts.le, intervalIntegral.integral_symm, neg_neg]

end IntervalIntegral

/-! ### Associativity with Lipschitz left integrands -/

section Associativity

/-- **Associativity of Young integration with Lipschitz left integrand.** If
$\Phi : \mathbb{R} \to \mathcal{L}(F, G)$ is Lipschitz on $[a, b]$,
$H : \mathbb{R} \to \mathcal{L}(V, F)$ is $\beta$-Hölder on $[a, b]$, and $X : \mathbb{R} \to V$
is $\alpha$-Hölder on $[a, b]$ ($\alpha, \beta > 0$, $\alpha + \beta > 1$), then for every
basepoint $z_0 \in F$ and all $s, t \in [a, b]$,
$$\int_s^t \Phi\,\mathrm{d}\Bigl(z_0 + \int_a^\cdot H\,\mathrm{d}X\Bigr) =
  \int_s^t (\Phi \circ H)\,\mathrm{d}X.$$ -/
theorem youngIntegral_assoc_left_lipschitz
    {V F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {a b α β C_Φ C_H C_X : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 < α + β)
    (hCΦ : 0 ≤ C_Φ) (hCH : 0 ≤ C_H) (hCX : 0 ≤ C_X)
    {Φ : ℝ → F →L[ℝ] G} {H : ℝ → V →L[ℝ] F} {X : ℝ → V}
    (hΦ : ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → ‖Φ t - Φ s‖ ≤ C_Φ * |t - s|)
    (hH : ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → ‖H t - H s‖ ≤ C_H * |t - s| ^ β)
    (hX : ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → ‖X t - X s‖ ≤ C_X * |t - s| ^ α)
    (z₀ : F) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    youngIntegral Φ (fun u ↦ z₀ + youngIntegral H X (a, u)) (s, t) =
      youngIntegral (fun r ↦ (Φ r).comp (H r)) X (s, t) := by
  have hab : a ≤ b := hs.1.trans hs.2
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
  let Z : ℝ → F := fun u ↦ z₀ + youngIntegral H X (a, u)
  let M_Φ : ℝ := ‖Φ a‖ + C_Φ * (b - a)
  let M_H : ℝ := ‖H a‖ + C_H * (b - a) ^ β
  have hMΦ0 : 0 ≤ M_Φ := add_nonneg (norm_nonneg _) (mul_nonneg hCΦ hba0)
  have hMH0 : 0 ≤ M_H := add_nonneg (norm_nonneg _) (mul_nonneg hCH (Real.rpow_nonneg hba0 β))
  have hΦ_bound : ∀ r ∈ Icc a b, ‖Φ r‖ ≤ M_Φ := fun r hr ↦ by
    have h1 : ‖Φ r‖ ≤ ‖Φ r - Φ a‖ + ‖Φ a‖ := norm_le_norm_sub_add _ _
    have h2 : |r - a| ≤ b - a := by rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith [hr.2]
    calc ‖Φ r‖ ≤ ‖Φ r - Φ a‖ + ‖Φ a‖ := h1
      _ ≤ C_Φ * |r - a| + ‖Φ a‖ := add_le_add (hΦ ha_mem hr) le_rfl
      _ ≤ C_Φ * (b - a) + ‖Φ a‖ := add_le_add (mul_le_mul_of_nonneg_left h2 hCΦ) le_rfl
      _ = M_Φ := by dsimp [M_Φ]; ring
  have hH_bound : ∀ r ∈ Icc a b, ‖H r‖ ≤ M_H := fun r hr ↦ by
    have h1 : ‖H r‖ ≤ ‖H r - H a‖ + ‖H a‖ := norm_le_norm_sub_add _ _
    have h2 : |r - a| ^ β ≤ (b - a) ^ β :=
      Real.rpow_le_rpow (abs_nonneg _)
        (by rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith [hr.2]) hβ.le
    calc ‖H r‖ ≤ ‖H r - H a‖ + ‖H a‖ := h1
      _ ≤ C_H * |r - a| ^ β + ‖H a‖ := add_le_add (hH ha_mem hr) le_rfl
      _ ≤ C_H * (b - a) ^ β + ‖H a‖ := add_le_add (mul_le_mul_of_nonneg_left h2 hCH) le_rfl
      _ = M_H := by dsimp [M_H]; ring
  have hchasles := isChaslesAdditiveOn_youngIntegral hα hβ hαβ hCX hCH hX hH
  have hZ_diff : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b →
      Z v - Z u = youngIntegral H X (u, v) := fun hu hv ↦ by
    dsimp only [Z]
    rw [add_sub_add_left_eq_sub, ← hchasles.eq_sub_of_basepoint ha_mem hu hv]
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (1 - α - β) := by
    rw [sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let K_rem : ℝ := C_H * C_X / (1 - (2 : ℝ) ^ (1 - α - β))
  have hKrem0 : 0 ≤ K_rem := div_nonneg (mul_nonneg hCH hCX) hden_pos.le
  let C_Z : ℝ := M_H * C_X + K_rem * (b - a) ^ β
  have hCZ0 : 0 ≤ C_Z := add_nonneg (mul_nonneg hMH0 hCX)
    (mul_nonneg hKrem0 (Real.rpow_nonneg hba0 β))
  have hZ_holder : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b →
      ‖Z v - Z u‖ ≤ C_Z * |v - u| ^ α := by
    have hZ_le : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
        ‖Z v - Z u‖ ≤ C_Z * |v - u| ^ α := fun u v hu hv huv ↦ by
      rw [hZ_diff hu hv, abs_of_nonneg (sub_nonneg.mpr huv)]
      have hnb := norm_youngIntegral_le hα hβ hαβ hCX hCH hX hH hu hv huv
      have hpow : (v - u) ^ (α + β) ≤ (b - a) ^ β * (v - u) ^ α := by
        simpa [add_sub_cancel_left] using rpow_le_mul_rpow_of_le (D := b - a) (p := α + β)
          (q := α) (sub_nonneg.mpr huv) (by linarith [hu.1, hv.2]) hα (by linarith)
      calc ‖youngIntegral H X (u, v)‖
          ≤ ‖H u‖ * C_X * (v - u) ^ α + K_rem * (v - u) ^ (α + β) := hnb
        _ ≤ M_H * C_X * (v - u) ^ α + K_rem * ((b - a) ^ β * (v - u) ^ α) :=
            add_le_add (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hH_bound u hu) hCX) (Real.rpow_nonneg (by linarith) _))
              (mul_le_mul_of_nonneg_left hpow hKrem0)
        _ = C_Z * (v - u) ^ α := by dsimp [C_Z]; ring
    intro u v hu hv
    rcases le_or_gt u v with huv | hvu
    · exact hZ_le hu hv huv
    · rw [norm_sub_rev, abs_sub_comm]
      exact hZ_le hv hu hvu.le
  let β' : ℝ := min β 1
  have hβ' : 0 < β' := lt_min hβ zero_lt_one
  have hαβ' : 1 < α + β' := by
    rcases le_or_gt β 1 with h | h
    · simpa [β', min_eq_left h] using hαβ
    · simp only [β', min_eq_right h.le]; linarith
  have hβ'_le_one : β' ≤ 1 := min_le_right _ _
  have hβ'_le_β : β' ≤ β := min_le_left _ _
  let C_comp : ℝ := C_Φ * M_H * (b - a) ^ (1 - β') + M_Φ * C_H * (b - a) ^ (β - β')
  have hCcomp0 : 0 ≤ C_comp := add_nonneg
    (mul_nonneg (mul_nonneg hCΦ hMH0) (Real.rpow_nonneg hba0 _))
    (mul_nonneg (mul_nonneg hMΦ0 hCH) (Real.rpow_nonneg hba0 _))
  have hcomp_holder : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b →
      ‖(Φ v).comp (H v) - (Φ u).comp (H u)‖ ≤ C_comp * |v - u| ^ β' := fun u v hu hv ↦ by
    have hsplit : (Φ v).comp (H v) - (Φ u).comp (H u) =
        (Φ v - Φ u).comp (H v) + (Φ u).comp (H v - H u) := by
      ext x; simp [sub_apply]
    have hd_le : |v - u| ≤ b - a :=
      abs_sub_le_iff.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    have hp1 : |v - u| ≤ (b - a) ^ (1 - β') * |v - u| ^ β' := by
      simpa [Real.rpow_one] using rpow_le_mul_rpow_of_le (D := b - a) (p := 1) (q := β')
        (abs_nonneg _) hd_le hβ' hβ'_le_one
    have hp2 : |v - u| ^ β ≤ (b - a) ^ (β - β') * |v - u| ^ β' :=
      rpow_le_mul_rpow_of_le (abs_nonneg _) hd_le hβ' hβ'_le_β
    rw [hsplit]
    calc ‖(Φ v - Φ u).comp (H v) + (Φ u).comp (H v - H u)‖
        ≤ ‖(Φ v - Φ u).comp (H v)‖ + ‖(Φ u).comp (H v - H u)‖ := norm_add_le _ _
      _ ≤ ‖Φ v - Φ u‖ * ‖H v‖ + ‖Φ u‖ * ‖H v - H u‖ :=
          add_le_add ((Φ v - Φ u).opNorm_comp_le _) ((Φ u).opNorm_comp_le _)
      _ ≤ (C_Φ * |v - u|) * M_H + M_Φ * (C_H * |v - u| ^ β) :=
          add_le_add (mul_le_mul (hΦ hu hv) (hH_bound v hv) (norm_nonneg _) (by positivity))
            (mul_le_mul (hΦ_bound u hu) (hH hu hv) (norm_nonneg _) hMΦ0)
      _ ≤ (C_Φ * ((b - a) ^ (1 - β') * |v - u| ^ β')) * M_H +
            M_Φ * (C_H * ((b - a) ^ (β - β') * |v - u| ^ β')) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 hCΦ) hMH0)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp2 hCH) hMΦ0)
      _ = C_comp * |v - u| ^ β' := by dsimp [C_comp]; ring
  have hΦ₁ : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b →
      ‖Φ v - Φ u‖ ≤ C_Φ * |v - u| ^ (1 : ℝ) := fun u v hu hv ↦ by
    simpa [Real.rpow_one] using hΦ hu hv
  have hle : ∀ ⦃p q : ℝ⦄, p ∈ Icc a b → q ∈ Icc a b → p ≤ q →
      youngIntegral Φ Z (p, q) = youngIntegral (fun r ↦ (Φ r).comp (H r)) X (p, q) := by
    intro p q hp hq hpq
    have hpq_sub : Icc p q ⊆ Icc a b := Icc_subset_Icc hp.1 hq.2
    have hcob₁ : ∀ ⦃u v w : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → w ∈ Icc a b → u ≤ v → v ≤ w →
        ‖germCoboundary (youngGerm Φ Z) (u, v, w)‖ ≤
          C_Φ * C_Z * (timeControl (u, w) : ℝ) ^ (α + 1) := fun u v w hu hv hw huv hvw ↦ by
      rw [timeControl_of_le (huv.trans hvw)]
      exact norm_germCoboundary_youngGerm_le hα.le zero_le_one hCZ0 hCΦ hZ_holder hΦ₁
        hu hv hw huv hvw
    have hcob₂ : ∀ ⦃u v w : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → w ∈ Icc a b → u ≤ v → v ≤ w →
        ‖germCoboundary (youngGerm (fun r ↦ (Φ r).comp (H r)) X) (u, v, w)‖ ≤
          C_comp * C_X * (timeControl (u, w) : ℝ) ^ (α + β') := fun u v w hu hv hw huv hvw ↦ by
      rw [timeControl_of_le (huv.trans hvw)]
      exact norm_germCoboundary_youngGerm_le hα.le hβ'.le hCX hCcomp0 hX hcomp_holder
        hu hv hw huv hvw
    have htend₁ : Tendsto (fun n ↦ dyadicGermSum n (youngGerm Φ Z) (p, q)) atTop
        (𝓝 (youngIntegral Φ Z (p, q))) := by
      rw [youngIntegral_apply]
      exact tendsto_dyadicGermSum_sewingMap (isControlOn_timeControl (Icc a b))
        continuous_timeControl.continuousOn (by linarith) (by positivity) hcob₁ hp hq hpq
    have htend₂ : Tendsto
        (fun n ↦ dyadicGermSum n (youngGerm (fun r ↦ (Φ r).comp (H r)) X) (p, q))
        atTop (𝓝 (youngIntegral (fun r ↦ (Φ r).comp (H r)) X (p, q))) := by
      rw [youngIntegral_apply]
      exact tendsto_dyadicGermSum_sewingMap (isControlOn_timeControl (Icc a b))
        continuous_timeControl.continuousOn hαβ' (by positivity) hcob₂ hp hq hpq
    have hdiff_tend := htend₁.sub htend₂
    have hbound : ∀ n : ℕ,
        ‖dyadicGermSum n (youngGerm Φ Z) (p, q) -
            dyadicGermSum n (youngGerm (fun r ↦ (Φ r).comp (H r)) X) (p, q)‖ ≤
          (2 ^ n : ℝ) * ((M_Φ * K_rem) * ((q - p) / (2 : ℝ) ^ n) ^ (α + β)) := by
      intro n
      simp only [dyadicGermSum_apply, partitionGermSum_def, ← Finset.sum_sub_distrib]
      have hterm_eq : ∀ k : Fin (2 ^ n),
          youngGerm Φ Z (dyadicInterpNode n p q k.castSucc, dyadicInterpNode n p q k.succ) -
              youngGerm (fun r ↦ (Φ r).comp (H r)) X
                (dyadicInterpNode n p q k.castSucc, dyadicInterpNode n p q k.succ) =
            Φ (dyadicInterpNode n p q k.castSucc)
              (youngIntegral H X
                (dyadicInterpNode n p q k.castSucc, dyadicInterpNode n p q k.succ) -
                H (dyadicInterpNode n p q k.castSucc)
                  (X (dyadicInterpNode n p q k.succ) - X (dyadicInterpNode n p q k.castSucc))) := by
        intro k
        have hk₀ : dyadicInterpNode n p q k.castSucc ∈ Icc a b :=
          hpq_sub (dyadicInterpNode_mem_Icc n hpq k.castSucc)
        have hk₁ : dyadicInterpNode n p q k.succ ∈ Icc a b :=
          hpq_sub (dyadicInterpNode_mem_Icc n hpq k.succ)
        simp only [youngGerm_apply, hZ_diff hk₀ hk₁, ContinuousLinearMap.comp_apply, map_sub]
      simp_rw [hterm_eq]
      refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ k : Fin (2 ^ n),
          ‖Φ (dyadicInterpNode n p q k.castSucc)
              (youngIntegral H X
                (dyadicInterpNode n p q k.castSucc, dyadicInterpNode n p q k.succ) -
                H (dyadicInterpNode n p q k.castSucc)
                  (X (dyadicInterpNode n p q k.succ) - X (dyadicInterpNode n p q k.castSucc)))‖ ≤
            (M_Φ * K_rem) * ((q - p) / (2 : ℝ) ^ n) ^ (α + β) := by
        intro k
        have hk₀ : dyadicInterpNode n p q k.castSucc ∈ Icc a b :=
          hpq_sub (dyadicInterpNode_mem_Icc n hpq k.castSucc)
        have hk₁ : dyadicInterpNode n p q k.succ ∈ Icc a b :=
          hpq_sub (dyadicInterpNode_mem_Icc n hpq k.succ)
        have hle_k : dyadicInterpNode n p q k.castSucc ≤ dyadicInterpNode n p q k.succ :=
          monotone_dyadicInterpNode n hpq (Fin.castSucc_le_succ k)
        have hrem := norm_youngIntegral_sub_youngGerm_le hα hβ hαβ hCX hCH hX hH hk₀ hk₁ hle_k
        rw [dyadicInterpNode_succ_sub_castSucc] at hrem
        calc ‖Φ (dyadicInterpNode n p q k.castSucc) _‖
            ≤ ‖Φ (dyadicInterpNode n p q k.castSucc)‖ * ‖_‖ := (Φ _).le_opNorm _
          _ ≤ M_Φ * (K_rem * ((q - p) / (2 : ℝ) ^ n) ^ (α + β)) :=
              mul_le_mul (hΦ_bound _ hk₀) hrem (norm_nonneg _) hMΦ0
          _ = (M_Φ * K_rem) * ((q - p) / (2 : ℝ) ^ n) ^ (α + β) := by ring
      calc ∑ k : Fin (2 ^ n), ‖Φ (dyadicInterpNode n p q k.castSucc) _‖
          ≤ ∑ _k : Fin (2 ^ n), (M_Φ * K_rem) * ((q - p) / (2 : ℝ) ^ n) ^ (α + β) :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = (2 ^ n : ℝ) * ((M_Φ * K_rem) * ((q - p) / (2 : ℝ) ^ n) ^ (α + β)) := by simp
    have hnorm0 : Tendsto (fun n ↦ ‖dyadicGermSum n (youngGerm Φ Z) (p, q) -
        dyadicGermSum n (youngGerm (fun r ↦ (Φ r).comp (H r)) X) (p, q)‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_two_pow_mul_div_rpow (sub_nonneg.mpr hpq) hαβ)
        (fun _ ↦ norm_nonneg _) hbound
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hdiff_tend.norm hnorm0))
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · rw [youngIntegral_apply, youngIntegral_apply, sewingMap_swap_of_lt _ hts,
      sewingMap_swap_of_lt _ hts, ← youngIntegral_apply, ← youngIntegral_apply, hle ht hs hts.le]

end Associativity

/-! ### Right linear postcomposition, affine time rescaling, and polynomial witness -/

section CompositionRescalingAndWitness

/-- Right continuous linear postcomposition of a Young integral:
$\int_s^t H\,\mathrm{d}(A \circ X) = \int_s^t (H \circ A)\,\mathrm{d}X$. -/
theorem youngIntegral_linearMap_comp_right
    {V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : V →L[ℝ] W) (H : ℝ → W →L[ℝ] F) (X : ℝ → V) (s t : ℝ) :
    youngIntegral H (fun u ↦ A (X u)) (s, t) =
      youngIntegral (fun r ↦ (H r).comp A) X (s, t) := by
  have hgerm : youngGerm H (fun u ↦ A (X u)) = youngGerm (fun r ↦ (H r).comp A) X := by
    ext ⟨u, v⟩
    simp [youngGerm_apply, ← map_sub]
  rw [youngIntegral_apply, youngIntegral_apply, hgerm]

/-- Affine time rescaling of a Young integral for any $T > 0$:
$$\int_s^t H(r T)\,\mathrm{d}X(r) = \int_{s T}^{t T} H(u)\,\mathrm{d}X(u / T).$$ -/
theorem youngIntegral_affineTime_rescale
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} (hT : 0 < T) (H : ℝ → V →L[ℝ] F) (X : ℝ → V) (s t : ℝ) :
    youngIntegral (fun r ↦ H (r * T)) X (s, t) =
      youngIntegral H (fun u ↦ X (u / T)) (s * T, t * T) := by
  have hdyad : ∀ (n : ℕ) (p q : ℝ),
      dyadicGermSum n (youngGerm (fun r ↦ H (r * T)) X) (p, q) =
        dyadicGermSum n (youngGerm H (fun u ↦ X (u / T))) (p * T, q * T) := by
    intro n p q
    simp only [dyadicGermSum_apply, partitionGermSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnode : ∀ j : Fin (2 ^ n + 1),
        dyadicInterpNode n (p * T) (q * T) j = dyadicInterpNode n p q j * T := fun j ↦ by
      simp only [dyadicInterpNode_apply]
      ring
    simp only [youngGerm_apply, hnode, mul_div_cancel_right₀ _ hT.ne']
  have hseq₁ : (fun n ↦ dyadicGermSum n (youngGerm (fun r ↦ H (r * T)) X) (s, t)) =
      fun n ↦ dyadicGermSum n (youngGerm H (fun u ↦ X (u / T))) (s * T, t * T) :=
    funext fun n ↦ hdyad n s t
  have hseq₂ : (fun n ↦ dyadicGermSum n (youngGerm (fun r ↦ H (r * T)) X) (t, s)) =
      fun n ↦ dyadicGermSum n (youngGerm H (fun u ↦ X (u / T))) (t * T, s * T) :=
    funext fun n ↦ hdyad n t s
  simp only [youngIntegral_apply, sewingMap_def]
  rcases le_or_gt s t with hst | hts
  · have hstT : s * T ≤ t * T := mul_le_mul_of_nonneg_right hst hT.le
    rw [ite_eq_left_iff.mpr fun h ↦ (h hst).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hstT).elim, hseq₁]
  · have htsT : ¬ s * T ≤ t * T := not_le.mpr (mul_lt_mul_of_pos_right hts hT)
    have hnot : ¬ s ≤ t := not_le.mpr hts
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
      ite_eq_right_iff.mpr fun h ↦ (htsT h).elim, hseq₂]

/-- Non-vacuity witness on $[0, 1]$ with $f(t) = t$, $g(t) = t^2$, and scalar multiplication
$B = \mathrm{ContinuousLinearMap.mul}\ \mathbb{R}\ \mathbb{R}$, verifying
$\int_0^1 t\,\mathrm{d}(t^2) = 2/3$, $\int_0^1 t^2\,\mathrm{d}t = 1/3$, and the bilinear
integration-by-parts identity $1 \cdot 1^2 - 0 \cdot 0^2 = 2/3 + 1/3$. -/
theorem youngProduct_polynomial_witness :
    let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    let f : ℝ → ℝ := fun t ↦ t
    let g : ℝ → ℝ := fun t ↦ t ^ 2
    youngIntegral (fun u ↦ B (f u)) g (0, 1) = 2 / 3 ∧
      youngIntegral (fun u ↦ B.flip (g u)) f (0, 1) = 1 / 3 ∧
      B (f 1) (g 1) - B (f 0) (g 0) =
        youngIntegral (fun u ↦ B (f u)) g (0, 1) +
          youngIntegral (fun u ↦ B.flip (g u)) f (0, 1) := by
  intro B f g
  have hf_int : ∀ u : ℝ, f u = 0 + ∫ _r in (0 : ℝ)..u, (1 : ℝ) := fun u ↦ by
    simp [f]
  have hg_int : ∀ u : ℝ, g u = 0 + ∫ r in (0 : ℝ)..u, 2 * r := fun u ↦ by
    have hpow : ∫ r in (0 : ℝ)..u, (2 : ℝ) * r = 2 * ∫ r in (0 : ℝ)..u, r ^ 1 := by
      simp only [pow_one]
      exact intervalIntegral.integral_const_mul (2 : ℝ) (fun r : ℝ ↦ r)
    rw [zero_add, hpow, integral_pow]
    dsimp only [g]
    ring
  have h1 : youngIntegral (fun u ↦ B (f u)) g (0, 1) = 2 / 3 := by
    have hge : g = fun u ↦ 0 + ∫ r in (0 : ℝ)..u, 2 * r := funext hg_int
    rw [hge]
    have hcont : ContinuousOn (fun u ↦ B (f u)) (Icc (0 : ℝ) 1) :=
      (B.continuous.comp continuous_id).continuousOn
    have hint : IntervalIntegrable (fun r : ℝ ↦ 2 * r) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    rw [youngIntegral_intervalIntegral_right (by norm_num) hcont hint 0
      (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))]
    have hcalc : ∫ r in (0 : ℝ)..1, B (f r) (2 * r) = 2 * ∫ r in (0 : ℝ)..1, r ^ 2 := by
      have hfn : (fun r : ℝ ↦ B (f r) (2 * r)) = fun r : ℝ ↦ (2 : ℝ) * r ^ 2 := by
        ext r; simp [B, f]; ring
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [hcalc, integral_pow]
    norm_num
  have h2 : youngIntegral (fun u ↦ B.flip (g u)) f (0, 1) = 1 / 3 := by
    have hfe : f = fun u ↦ 0 + ∫ _r in (0 : ℝ)..u, (1 : ℝ) := funext hf_int
    rw [hfe]
    have hcont : ContinuousOn (fun u ↦ B.flip (g u)) (Icc (0 : ℝ) 1) :=
      (B.flip.continuous.comp (continuous_pow 2)).continuousOn
    have hint : IntervalIntegrable (fun _r : ℝ ↦ (1 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    rw [youngIntegral_intervalIntegral_right (by norm_num) hcont hint 0
      (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))]
    have hfn : (fun r : ℝ ↦ B.flip (g r) 1) = fun r : ℝ ↦ r ^ 2 := by
      ext r; simp [B, g]
    rw [hfn, integral_pow]
    norm_num
  have hf_lip : ∀ ⦃s t : ℝ⦄, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ‖f t - f s‖ ≤ 1 * |t - s| ^ (1 : ℝ) := fun s t _ _ ↦ by
    simp [f, Real.norm_eq_abs]
  have hg_lip : ∀ ⦃s t : ℝ⦄, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ‖g t - g s‖ ≤ 2 * |t - s| ^ (1 : ℝ) := fun s t hs ht ↦ by
    rw [Real.rpow_one, Real.norm_eq_abs, show g t - g s = (t + s) * (t - s) by dsimp [g]; ring,
      abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le t s).trans (by
      rw [abs_of_nonneg hs.1, abs_of_nonneg ht.1]; linarith [hs.2, ht.2])) (abs_nonneg _)
  have h3 := youngIntegral_bilinear_product_rule B zero_lt_one zero_lt_one (by norm_num)
    zero_le_one (by norm_num) hf_lip hg_lip
    (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
  exact ⟨h1, h2, h3⟩

end CompositionRescalingAndWitness

end RoughPath
