module

public import PaperLib.Analysis.Polynomial.ChebyshevRemez
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Multivariate Brudnyi–Ganzburg Remez Inequalities

This module proves under standard Lean axioms the multivariate Brudnyi–Ganzburg Remez
inequality on bounded convex bodies and convex hulls in $\mathbb{R}^m$ ($m \ge 1$) via spherical
polar slicing (`Measure.measurePreserving_homeomorphUnitSphereProd`), radial weighted measure
averaging, and the one-dimensional quarter-loss Chebyshev–Remez inequality
(`Polynomial.abs_eval_zero_le_exp_remez_quarter`):

1. **Compact convex bodies** (`MvPolynomial.abs_eval_le_brudnyi_ganzburg_of_isCompact`):
   for $m \ge 1$, $P \in \mathbb{R}[X_0, \dots, X_{m-1}]$ of total degree $\le k$, a compact
   convex set $V \subset \mathbb{R}^m$ of positive volume, and measurable $E \subseteq V$ with
   $\mathrm{vol}(V \setminus E) \le 2^{-2m} \mathrm{vol}(V)$ and $|P| \le \delta$ on $E$,
   $$|P(x)| \le \exp\!\left(4k\left(\frac{\mathrm{vol}(V \setminus E)}
     {\mathrm{vol}(V)}\right)^{1/(2m)}\right)\delta$$
   for all $x \in V$.
2. **General bounded convex sets & convex hulls** (`MvPolynomial.abs_eval_le_brudnyi_ganzburg`,
   `MvPolynomial.abs_eval_le_brudnyi_ganzburg_hull`, `MvPolynomial.abs_eval_le_brudnyi_ganzburg_pi`,
   `MvPolynomial.abs_eval_le_brudnyi_ganzburg_hull_pi`): removing compactness via nullity of
   convex boundaries (`Convex.addHaar_frontier`) and inner regularity, and extending to arbitrary
   bounded subsets $\omega \subseteq \mathbb{R}^m$ inside $\mathrm{conv}(\omega)$.
3. **Superlevel measure lower bound** (`MvPolynomial.volume_real_superlevel_ge_of_brudnyi_ganzburg`,
   `MvPolynomial.volume_real_superlevel_ge_of_brudnyi_ganzburg_pi`): quantitative lower bound on
   $\mathrm{vol}(\{y \in \Omega : |P(y)| > \delta\})$ from interior supremum amplification on a
   possibly non-convex measurable domain $\Omega \subseteq \mathbb{R}^m$.

## Main declarations

* `MvPolynomial.abs_eval_le_brudnyi_ganzburg_of_isCompact`
* `MvPolynomial.abs_eval_le_brudnyi_ganzburg`
* `MvPolynomial.abs_eval_le_brudnyi_ganzburg_hull`
* `MvPolynomial.abs_eval_le_brudnyi_ganzburg_pi`
* `MvPolynomial.abs_eval_le_brudnyi_ganzburg_hull_pi`
* `MvPolynomial.volume_real_superlevel_ge_of_brudnyi_ganzburg`
* `MvPolynomial.volume_real_superlevel_ge_of_brudnyi_ganzburg_pi`
* `MvPolynomial.brudnyi_ganzburg_fin_two_unitSquare_witness`
* `MvPolynomial.brudnyi_ganzburg_fin_two_zero_volume_witness`
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Polynomial

namespace MvPolynomial

section MultivariateBrudnyiGanzburg

private lemma continuous_eval_pi {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    Continuous (fun x : Fin m → ℝ ↦ eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const (y := a)
  | add p q hp hq =>
      have h : (fun x : Fin m → ℝ ↦ eval x (p + q)) =
          (fun x ↦ eval x p) + (fun x ↦ eval x q) := by
        ext x; exact map_add (eval x) p q
      rw [h]
      exact hp.add hq
  | mul_X p i hp =>
      have h : (fun x : Fin m → ℝ ↦ eval x (p * X i)) =
          (fun x ↦ eval x p) * (fun x : Fin m → ℝ ↦ x i) := by
        ext x; simp [eval_mul, eval_X]
      rw [h]
      exact hp.mul (continuous_apply i)

private lemma continuous_eval_euclidean {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ eval x P) :=
  (continuous_eval_pi P).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous

private lemma rayLength_spec {m : ℕ} {V : Set (EuclideanSpace ℝ (Fin m))}
    (hV_comp : IsCompact V) (hV_conv : Convex ℝ V) {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ V)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    let R := sSup {r : ℝ | 0 ≤ r ∧ x₀ + r • u.1 ∈ V}
    0 ≤ R ∧
      (∀ r : ℝ, 0 ≤ r → r < R → x₀ + r • u.1 ∈ V) ∧
      (∀ r : ℝ, R < r → x₀ + r • u.1 ∉ V) ∧
      (0 < R → x₀ + R • u.1 ∈ V) := by
  intro R
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ x₀ + r • u.1 ∈ V}
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using hx₀⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_bdd : BddAbove S := by
    obtain ⟨B, hB⟩ := hV_comp.isBounded.subset_closedBall x₀
    refine ⟨B, fun r hr ↦ ?_⟩
    have hmem : x₀ + r • u.1 ∈ Metric.closedBall x₀ B := hB hr.2
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.1, mem_sphere_zero_iff_norm.mp u.2, mul_one] at hmem
    exact hmem
  have hR_nn : 0 ≤ R := le_csSup hS_bdd h0S
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (hV_comp.isClosed.preimage
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hR_mem : R ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  refine ⟨hR_nn, fun r hr0 hrR ↦ ?_, fun r hRr hrV ↦ ?_, fun _ ↦ hR_mem.2⟩
  · have hR_pos : 0 < R := lt_of_le_of_lt hr0 hrR
    have ht0 : 0 ≤ r / R := div_nonneg hr0 hR_pos.le
    have hcomb := hV_conv hx₀ hR_mem.2 (show 0 ≤ 1 - r / R by
      have : r / R ≤ 1 := (div_le_one hR_pos).mpr hrR.le
      linarith) ht0 (by ring)
    have heq : (1 - r / R) • x₀ + (r / R) • (x₀ + R • u.1) = x₀ + r • u.1 := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hR_pos.ne', ← add_assoc, ← add_smul]
      simp
    rwa [heq] at hcomb
  · have hrS : r ∈ S := ⟨hR_nn.trans hRr.le, hrV⟩
    exact not_lt_of_ge (le_csSup hS_bdd hrS) hRr

private lemma lintegral_indicator_radial {m : ℕ} (hm : 1 ≤ m)
    {A : Set (EuclideanSpace ℝ (Fin m))} (hA : MeasurableSet A) (x₀ : EuclideanSpace ℝ (Fin m)) :
    volume A = ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (m - 1)) * (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))
        ∂(volume : Measure ℝ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by simp
  let A' : Set (EuclideanSpace ℝ (Fin m)) := (fun y ↦ x₀ + y) ⁻¹' A
  have hA'_meas : MeasurableSet A' := hA.preimage (measurable_const.add measurable_id)
  have hshift : volume A = volume A' :=
    (measure_preimage_add (μ := (volume : Measure (EuclideanSpace ℝ (Fin m)))) x₀ A).symm
  have hvol_eq : volume A' = ∫⁻ y : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin m))),
      A'.indicator (fun _ ↦ (1 : ℝ≥0∞)) y.1
      ∂((volume : Measure (EuclideanSpace ℝ (Fin m))).comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    exact (lintegral_indicator_one hA'_meas).symm
  have hmp :=
    (volume : Measure (EuclideanSpace ℝ (Fin m))).measurePreserving_homeomorphUnitSphereProd
  have hcomp := hmp.lintegral_comp_emb
    (Homeomorph.measurableEmbedding (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin m))))
    (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × Set.Ioi (0 : ℝ) ↦
      A'.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.1 • p.1.1))
  have hcomp' : ∫⁻ y : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin m))),
      A'.indicator (fun _ ↦ (1 : ℝ≥0∞)) y.1
      ∂((volume : Measure (EuclideanSpace ℝ (Fin m))).comap Subtype.val) =
      ∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × Set.Ioi (0 : ℝ),
        A'.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.1 • p.1.1)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.prod
          (Measure.volumeIoiPow (m - 1))) := by
    rw [hdim] at hcomp
    rw [← hcomp]
    refine lintegral_congr fun y ↦ ?_
    have hy0 : ‖y.1‖ ≠ 0 := norm_ne_zero_iff.mpr y.2
    have hsm : ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin m)) y).2 : ℝ) •
        ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin m)) y).1 : EuclideanSpace ℝ (Fin m)) =
        y.1 := by
      simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
        smul_smul, mul_inv_cancel₀ hy0, one_smul]
    rw [hsm]
  have hmeas_prod : Measurable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × Set.Ioi (0 : ℝ) ↦
        A'.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.1 • p.1.1)) := by
    have hcont : Continuous
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × Set.Ioi (0 : ℝ) ↦
          p.2.1 • p.1.1) :=
      (continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)
    exact (measurable_const.indicator hA'_meas).comp hcont.measurable
  rw [hshift, hvol_eq, hcomp', lintegral_prod _ hmeas_prod.aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  have hmeas_r : Measurable (fun r : Set.Ioi (0 : ℝ) ↦
      A'.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.1 • u.1)) :=
    (measurable_const.indicator hA'_meas).comp
      (continuous_subtype_val.smul continuous_const).measurable
  change ∫⁻ y : Set.Ioi (0 : ℝ), A'.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y.1 • u.1)
      ∂Measure.volumeIoiPow (m - 1) = _
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀
    (by fun_prop : Measurable fun r : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.1 ^ (m - 1))).aemeasurable
    hmeas_r.aemeasurable]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ ↦ ENNReal.ofReal (r ^ (m - 1)) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))

private lemma measurable_radial_slice {m : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA : MeasurableSet A) (x₀ : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (m - 1)) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1)
        ∂(volume : Measure ℝ)) := by
  have hcont : Continuous
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × ℝ ↦ x₀ + p.2 • p.1.1) :=
    continuous_const.add (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))
  have hmeas : Measurable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × ℝ ↦
        ENNReal.ofReal (p.2 ^ (m - 1)) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + p.2 • p.1.1)) :=
    ((ENNReal.measurable_ofReal.comp ((continuous_pow (m - 1)).measurable.comp measurable_snd))).mul
      ((measurable_const.indicator hA).comp hcont.measurable)
  exact hmeas.lintegral_prod_right'

private lemma radial_slice_convex_eq {m : ℕ} (hm : 1 ≤ m)
    {V : Set (EuclideanSpace ℝ (Fin m))} (hV_comp : IsCompact V) (hV_conv : Convex ℝ V)
    {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ V)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    let R := sSup {r : ℝ | 0 ≤ r ∧ x₀ + r • u.1 ∈ V}
    ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (m - 1)) * (V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))
        ∂(volume : Measure ℝ) = ENNReal.ofReal (R ^ m / (m : ℝ)) := by
  intro R
  obtain ⟨hR_nn, hR_in, hR_out, _⟩ := rayLength_spec hV_comp hV_conv hx₀ u
  change 0 ≤ R at hR_nn
  change ∀ r : ℝ, 0 ≤ r → r < R → x₀ + r • u.1 ∈ V at hR_in
  change ∀ r : ℝ, R < r → x₀ + r • u.1 ∉ V at hR_out
  have hm_pos : 0 < m := by omega
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · have hzero : ∀ r ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (m - 1)) * (V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1)) = 0 := by
      intro r hr
      rw [Set.indicator_of_notMem (hR_out r (hR0 ▸ hr)), mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero, ← hR0,
      zero_pow hm_pos.ne', zero_div, ENNReal.ofReal_zero]
  · have hV_Ioo : ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (m - 1)) ∂volume ≤
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (m - 1)) * (V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))
          ∂volume := by
      refine le_trans ?_ (lintegral_mono_set (μ := (volume : Measure ℝ))
        (f := fun r ↦
          ENNReal.ofReal (r ^ (m - 1)) * (V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1)))
        (Set.Ioo_subset_Ioi_self : Set.Ioo (0 : ℝ) R ⊆ Set.Ioi (0 : ℝ)))
      refine le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_)
      rw [Set.indicator_of_mem (hR_in r hr.1.le hr.2), mul_one]
    have hV_Ioc : ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (m - 1)) * (V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))
          ∂volume ≤
        ∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ (m - 1)) ∂volume := by
      have hsub : ∀ r ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (m - 1)) * (V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1)) ≤
            (Set.Ioc (0 : ℝ) R).indicator (fun r ↦ ENNReal.ofReal (r ^ (m - 1))) r := by
        intro r hr
        by_cases hrR : r ≤ R
        · have hrIoc : r ∈ Set.Ioc (0 : ℝ) R := ⟨hr, hrR⟩
          rw [Set.indicator_of_mem hrIoc]
          by_cases hmem : x₀ + r • u.1 ∈ V <;> simp [hmem]
        · push Not at hrR
          have hrNot : r ∉ Set.Ioc (0 : ℝ) R := fun h ↦ not_le_of_gt hrR h.2
          rw [Set.indicator_of_notMem hrNot, Set.indicator_of_notMem (hR_out r hrR), mul_zero]
      calc ∫⁻ r in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (r ^ (m - 1)) * (V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))
              ∂volume
          ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
              (Set.Ioc (0 : ℝ) R).indicator (fun r ↦ ENNReal.ofReal (r ^ (m - 1))) r ∂volume :=
            setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall hsub)
        _ = ∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ (m - 1))
              ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) :=
            lintegral_indicator measurableSet_Ioc _
        _ = ∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ (m - 1)) ∂volume := by
            rw [Measure.restrict_restrict measurableSet_Ioc,
              Set.inter_eq_left.mpr (fun (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) R) ↦ hr.1)]
    have hpow_int : ∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ (m - 1)) ∂volume =
        ENNReal.ofReal (R ^ m / (m : ℝ)) := by
      have hsub1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm_pos
      have hsub1R : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hsub1
      have hint : IntegrableOn (fun r : ℝ ↦ r ^ (m - 1)) (Set.Ioc (0 : ℝ) R) volume :=
        (continuous_pow (m - 1)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            exact pow_nonneg hr.1.le _),
        ← intervalIntegral.integral_of_le hR_pos.le, integral_pow]
      simp only [hsub1, hsub1R, zero_pow hm_pos.ne', sub_zero]
    have hIoo_eq : ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (m - 1)) ∂volume =
        ∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ (m - 1)) ∂volume :=
      setLIntegral_congr Ioo_ae_eq_Ioc
    exact le_antisymm (hV_Ioc.trans_eq hpow_int) (hpow_int.symm.trans_le (hIoo_eq ▸ hV_Ioo))

private lemma radial_bad_slice_lower {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {S : Set ℝ} (hS_sub : S ⊆ Set.Icc 0 R) (hS_meas : MeasurableSet S) :
    ENNReal.ofReal ((volume.real S) ^ m / (m : ℝ)) ≤
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) r
        ∂(volume : Measure ℝ) := by
  set a : ℝ := volume.real S
  have ha_nn : 0 ≤ a := measureReal_nonneg
  have hm_pos : 0 < m := by omega
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · rw [← ha0, zero_pow hm_pos.ne', zero_div, ENNReal.ofReal_zero]
    exact zero_le
  · have ha_le_R : a ≤ R := by
      have hmono := measureReal_mono hS_sub (by simp : volume (Set.Icc (0 : ℝ) R) ≠ ⊤)
      simpa [a, Real.volume_real_Icc_of_le hR.le] using hmono
    have hS_fin : volume S ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Set.Icc (0 : ℝ) R) ≠ ⊤) (measure_mono hS_sub)
    let A : Set ℝ := S ∩ Set.Ioo 0 a
    let B : Set ℝ := Set.Ioo 0 a \ S
    let C : Set ℝ := S ∩ Set.Ici a
    have _hA_meas : MeasurableSet A := hS_meas.inter measurableSet_Ioo
    have hB_meas : MeasurableSet B := measurableSet_Ioo.diff hS_meas
    have hC_meas : MeasurableSet C := hS_meas.inter measurableSet_Ici
    have hS_pos_eq : S ∩ Set.Ioi 0 = A ∪ C := by
      ext r
      simp only [A, C, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · rintro ⟨hrS, hr0⟩
        rcases lt_or_ge r a with hra | har
        · exact Or.inl ⟨hrS, hr0, hra⟩
        · exact Or.inr ⟨hrS, har⟩
      · rintro (⟨hrS, hr0, _⟩ | ⟨hrS, har⟩)
        · exact ⟨hrS, hr0⟩
        · exact ⟨hrS, ha_pos.trans_le har⟩
    have hIoo_eq_AB : Set.Ioo 0 a = A ∪ B := by
      ext r
      simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
      tauto
    have hdisj_AB : Disjoint A B :=
      Set.disjoint_left.mpr fun _ hxA hxB ↦ hxB.2 hxA.1
    have hdisj_AC : Disjoint A C :=
      Set.disjoint_left.mpr fun _ hxA hxC ↦ not_lt_of_ge hxC.2 hxA.2.2
    have hvol_S_pos : volume (S ∩ Set.Ioi 0) = volume S := by
      have hdiff_sub : S \ (S ∩ Set.Ioi 0) ⊆ {0} := fun r hr ↦ by
        rcases hr with ⟨hrS, hnot⟩
        have hr0 : 0 ≤ r := (hS_sub hrS).1
        have hle0 : r ≤ 0 := by
          by_contra hgt
          push Not at hgt
          exact hnot ⟨hrS, hgt⟩
        exact Set.mem_singleton_iff.mpr (le_antisymm hle0 hr0)
      have hnull : volume (S \ (S ∩ Set.Ioi 0)) = 0 :=
        measure_mono_null hdiff_sub (measure_singleton 0)
      have hunion : S = (S ∩ Set.Ioi 0) ∪ (S \ (S ∩ Set.Ioi 0)) := by
        ext r; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
      conv_rhs => rw [hunion]
      rw [measure_union (Set.disjoint_sdiff_right)
        (hS_meas.diff (hS_meas.inter measurableSet_Ioi)), hnull, add_zero]
    have hvol_AC : volume A + volume C = ENNReal.ofReal a := by
      rw [← measure_union hdisj_AC hC_meas, ← hS_pos_eq, hvol_S_pos]
      dsimp [a]
      rw [Measure.real, ENNReal.ofReal_toReal hS_fin]
    have hvol_AB : volume A + volume B = ENNReal.ofReal a := by
      rw [← measure_union hdisj_AB hB_meas, ← hIoo_eq_AB, Real.volume_Ioo, sub_zero]
    have hA_fin : volume A ≠ ⊤ :=
      ne_top_of_le_ne_top hS_fin (measure_mono Set.inter_subset_left)
    have hvol_BC : volume B = volume C := by
      have heq : volume A + volume B = volume A + volume C := hvol_AB.trans hvol_AC.symm
      exact (ENNReal.add_right_inj hA_fin).mp heq
    have hB_le : ∫⁻ r in B, ENNReal.ofReal (r ^ (m - 1)) ∂volume ≤
        ENNReal.ofReal (a ^ (m - 1)) * volume B := by
      calc
        ∫⁻ r in B, ENNReal.ofReal (r ^ (m - 1)) ∂volume
            ≤ ∫⁻ _r in B, ENNReal.ofReal (a ^ (m - 1)) ∂volume := by
              refine setLIntegral_mono_ae' hB_meas (Filter.Eventually.of_forall fun r hr ↦ ?_)
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.1.1.le hr.1.2.le (m - 1))
        _ = ENNReal.ofReal (a ^ (m - 1)) * volume B := setLIntegral_const B _
    have hC_ge : ENNReal.ofReal (a ^ (m - 1)) * volume C ≤
        ∫⁻ r in C, ENNReal.ofReal (r ^ (m - 1)) ∂volume := by
      calc
        ENNReal.ofReal (a ^ (m - 1)) * volume C
            = ∫⁻ _r in C, ENNReal.ofReal (a ^ (m - 1)) ∂volume := (setLIntegral_const C _).symm
        _ ≤ ∫⁻ r in C, ENNReal.ofReal (r ^ (m - 1)) ∂volume := by
              refine setLIntegral_mono_ae' hC_meas (Filter.Eventually.of_forall fun r hr ↦ ?_)
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha_pos.le hr.2 (m - 1))
    have hIoo_val : ∫⁻ r in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (r ^ (m - 1)) ∂volume =
        ENNReal.ofReal (a ^ m / (m : ℝ)) := by
      rw [setLIntegral_congr Ioo_ae_eq_Ioc]
      have hsub1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm_pos
      have hsub1R : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hsub1
      have hint : IntegrableOn (fun r : ℝ ↦ r ^ (m - 1)) (Set.Ioc (0 : ℝ) a) volume :=
        (continuous_pow (m - 1)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            exact pow_nonneg hr.1.le _),
        ← intervalIntegral.integral_of_le ha_pos.le, integral_pow]
      simp only [hsub1, hsub1R, zero_pow hm_pos.ne', sub_zero]
    have hS_int_eq :
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) r
          ∂volume =
        ∫⁻ r in S ∩ Set.Ioi 0, ENNReal.ofReal (r ^ (m - 1)) ∂volume := by
      have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (m - 1)) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) r =
            S.indicator (fun r ↦ ENNReal.ofReal (r ^ (m - 1))) r := fun r _ ↦ by
        by_cases hrS : r ∈ S <;> simp [hrS]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_indicator hS_meas,
        Measure.restrict_restrict hS_meas]
    rw [hS_int_eq, ← hIoo_val, hIoo_eq_AB, hS_pos_eq,
      lintegral_union hB_meas hdisj_AB, lintegral_union hC_meas hdisj_AC]
    exact add_le_add_right (hB_le.trans (hvol_BC ▸ hC_ge)) _

/-- **Multivariate Brudnyi–Ganzburg Remez inequality on compact convex bodies**: for $m \ge 1$,
$P \in \mathbb{R}[X_0, \dots, X_{m-1}]$ of total degree $\le k$, a compact convex set
$V \subset \mathbb{R}^m$ of positive volume, and a measurable subset $E \subseteq V$ satisfying
$\mathrm{vol}(V \setminus E) \le 2^{-2m} \mathrm{vol}(V)$ and $|P(y)| \le \delta$ for all
$y \in E$ ($\delta \ge 0$),
$$|P(x)| \le \exp\!\left(4k\left(\frac{\mathrm{vol}(V \setminus E)}
  {\mathrm{vol}(V)}\right)^{1/(2m)}\right)\delta$$
for every $x \in V$. -/
theorem abs_eval_le_brudnyi_ganzburg_of_isCompact {m k : ℕ} (hm : 1 ≤ m)
    {P : MvPolynomial (Fin m) ℝ} (hdeg : P.totalDegree ≤ k)
    {V E : Set (EuclideanSpace ℝ (Fin m))} (hV_comp : IsCompact V) (hV_conv : Convex ℝ V)
    (hV_pos : 0 < volume.real V) (hE_sub : E ⊆ V) (hE_meas : MeasurableSet E)
    (hloss : volume.real (V \ E) ≤ (2 : ℝ) ^ (-(2 * (m : ℝ))) * volume.real V)
    {δ : ℝ} (hδ : 0 ≤ δ) (hP_le : ∀ y ∈ E, |eval y P| ≤ δ)
    {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ V) :
    |eval x₀ P| ≤
      Real.exp (4 * (k : ℝ) *
        (volume.real (V \ E) / volume.real V) ^ ((1 : ℝ) / (2 * (m : ℝ)))) * δ := by
  have hm_pos : 0 < m := by omega
  have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have _hE_fin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top hV_comp.measure_lt_top.ne (measure_mono hE_sub)
  let α : ℝ := volume.real (V \ E) / volume.real V
  have hα_nn : 0 ≤ α := div_nonneg measureReal_nonneg hV_pos.le
  have h2pow_eq : (2 : ℝ) ^ (-(2 * (m : ℝ))) = ((4 : ℝ) ^ m)⁻¹ := by
    have h1 : (2 : ℝ) ^ (2 * (m : ℝ)) = (4 : ℝ) ^ m := by
      calc
        (2 : ℝ) ^ (2 * (m : ℝ)) = ((2 : ℝ) ^ (2 : ℝ)) ^ (m : ℝ) :=
          Real.rpow_mul (by norm_num) 2 (m : ℝ)
        _ = (4 : ℝ) ^ (m : ℝ) := by norm_num
        _ = (4 : ℝ) ^ m := Real.rpow_natCast 4 m
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), h1]
  have hα_le : α ≤ ((4 : ℝ) ^ m)⁻¹ := by
    dsimp [α]
    rw [div_le_iff₀ hV_pos, ← h2pow_eq]
    exact hloss
  have hV_fin : volume V ≠ ⊤ := hV_comp.measure_lt_top.ne
  let B : Set (EuclideanSpace ℝ (Fin m)) := V \ E
  have hB_meas : MeasurableSet B := hV_comp.measurableSet.diff hE_meas
  have hB_fin : volume B ≠ ⊤ := ne_top_of_le_ne_top hV_fin (measure_mono sdiff_subset)
  let fB : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → ℝ≥0∞ := fun u ↦
    ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (m - 1)) * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1) ∂volume
  let fV : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → ℝ≥0∞ := fun u ↦
    ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (m - 1)) * V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1) ∂volume
  have hfB_meas : Measurable fB := measurable_radial_slice hB_meas x₀
  have hfV_meas : Measurable fV := measurable_radial_slice hV_comp.measurableSet x₀
  have hint_B : ∫⁻ u, fB u ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere = volume B :=
    (lintegral_indicator_radial hm hB_meas x₀).symm
  have hint_V : ∫⁻ u, fV u ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere = volume V :=
    (lintegral_indicator_radial hm hV_comp.measurableSet x₀).symm
  have hvolB_eq : volume B = ENNReal.ofReal α * volume V := by
    dsimp [α, B]
    rw [ENNReal.ofReal_div_of_pos hV_pos, Measure.real, Measure.real,
      ENNReal.ofReal_toReal hB_fin, ENNReal.ofReal_toReal hV_fin,
      ENNReal.div_mul_cancel (by
        intro h0
        simp [Measure.real, h0] at hV_pos) hV_fin]
  obtain ⟨u, hu_pos, hu_le⟩ :
      ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        0 < fV u ∧ fB u ≤ ENNReal.ofReal α * fV u := by
    by_contra hno
    push Not at hno
    let Spos := {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 | 0 < fV u}
    have _hSpos_meas : MeasurableSet Spos := measurableSet_lt measurable_const hfV_meas
    have hμSpos : (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere Spos ≠ 0 := by
      intro h0
      have hfV_ae0 : fV =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere] fun _ ↦ 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun u hu ↦ ?_) h0
        exact pos_iff_ne_zero.mpr hu
      have hV0 : volume V = 0 := by
        rw [← hint_V, lintegral_congr_ae hfV_ae0, lintegral_zero]
      simp [Measure.real, hV0] at hV_pos
    rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
    · have hB0 : volume B = 0 := by rw [hvolB_eq, ← hα0, ENNReal.ofReal_zero, zero_mul]
      have hfB_ae0 : fB =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere] 0 :=
        (lintegral_eq_zero_iff hfB_meas).mp (hint_B.trans hB0)
      have hexists : ∃ u ∈ Spos, fB u = 0 := by
        by_contra hall
        push Not at hall
        have hsub : Spos ⊆ {u | fB u ≠ 0} := fun u hu ↦ hall u hu
        exact hμSpos (measure_mono_null hsub hfB_ae0)
      rcases hexists with ⟨u, huS, huB0⟩
      have hlt := hno u huS
      rw [huB0, ← hα0, ENNReal.ofReal_zero, zero_mul] at hlt
      exact lt_irrefl _ hlt
    · let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → ℝ≥0∞ :=
        fun u ↦ ENNReal.ofReal α * fV u
      have _hg_meas : Measurable g := hfV_meas.const_mul _
      have hg_int :
          ∫⁻ u, g u ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere = volume B := by
        dsimp [g]
        rw [lintegral_const_mul _ hfV_meas, hint_V, hvolB_eq]
      have hg_fin :
          ∫⁻ u, g u ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere ≠ ⊤ :=
        hg_int ▸ hB_fin
      have hg_le_fB : ∀ u, g u ≤ fB u := fun u ↦ by
        rcases eq_or_lt_of_le (zero_le : 0 ≤ fV u) with hfV0 | hfV_pos
        · dsimp [g]; rw [← hfV0, mul_zero]; exact zero_le
        · exact (hno u hfV_pos).le
      have hstrict := lintegral_strict_mono_of_ae_le_of_ae_lt_on hfB_meas.aemeasurable hg_fin
        (Filter.Eventually.of_forall hg_le_fB) hμSpos
        (Filter.Eventually.of_forall fun u hu ↦ hno u hu)
      rw [hg_int, hint_B] at hstrict
      exact lt_irrefl _ hstrict
  let R : ℝ := sSup {r : ℝ | 0 ≤ r ∧ x₀ + r • u.1 ∈ V}
  obtain ⟨hR_nn, hR_in, _, hR_end⟩ := rayLength_spec hV_comp hV_conv hx₀ u
  change 0 ≤ R at hR_nn
  change ∀ r : ℝ, 0 ≤ r → r < R → x₀ + r • u.1 ∈ V at hR_in
  change 0 < R → x₀ + R • u.1 ∈ V at hR_end
  have hfV_eq : fV u = ENNReal.ofReal (R ^ m / (m : ℝ)) :=
    radial_slice_convex_eq hm hV_comp hV_conv hx₀ u
  have hR_pos : 0 < R := by
    rcases eq_or_lt_of_le hR_nn with hR0 | hpos
    · rw [hfV_eq, ← hR0, zero_pow hm_pos.ne', zero_div, ENNReal.ofReal_zero] at hu_pos
      exact (lt_irrefl _ hu_pos).elim
    · exact hpos
  have hray_sub_V : ∀ r ∈ Set.Icc 0 R, x₀ + r • u.1 ∈ V := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · exact hR_end hR_pos
    · exact hR_in r hr.1 hlt
  let Eu : Set ℝ := {r ∈ Set.Icc 0 R | x₀ + r • u.1 ∈ E}
  let Bu : Set ℝ := Set.Icc 0 R \ Eu
  have hEu_sub : Eu ⊆ Set.Icc 0 R := fun _ hr ↦ hr.1
  have hBu_sub : Bu ⊆ Set.Icc 0 R := sdiff_subset
  have hray_meas : Measurable (fun r : ℝ ↦ x₀ + r • u.1) :=
    (continuous_const.add (continuous_id.smul continuous_const)).measurable
  have hEu_meas : MeasurableSet Eu := measurableSet_Icc.inter (hE_meas.preimage hray_meas)
  have hBu_meas : MeasurableSet Bu := measurableSet_Icc.diff hEu_meas
  have hBu_le_B :
      ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (m - 1)) * Bu.indicator (fun _ ↦ (1 : ℝ≥0∞)) r ∂volume ≤
        fB u := by
    refine setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall fun r _hr ↦ ?_)
    by_cases hrBu : r ∈ Bu
    · have hrB : x₀ + r • u.1 ∈ B := ⟨hray_sub_V r hrBu.1, fun hE ↦ hrBu.2 ⟨hrBu.1, hE⟩⟩
      rw [Set.indicator_of_mem hrBu, Set.indicator_of_mem hrB]
    · rw [Set.indicator_of_notMem hrBu, mul_zero]
      exact zero_le
  have hBu_pow_enn :
      ENNReal.ofReal ((volume.real Bu) ^ m / (m : ℝ)) ≤
        ENNReal.ofReal (α * (R ^ m / (m : ℝ))) := by
    calc
      ENNReal.ofReal ((volume.real Bu) ^ m / (m : ℝ))
          ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (r ^ (m - 1)) * Bu.indicator (fun _ ↦ (1 : ℝ≥0∞)) r ∂volume :=
            radial_bad_slice_lower hm hR_pos hBu_sub hBu_meas
      _ ≤ fB u := hBu_le_B
      _ ≤ ENNReal.ofReal α * fV u := hu_le
      _ = ENNReal.ofReal (α * (R ^ m / (m : ℝ))) := by
            rw [hfV_eq, ← ENNReal.ofReal_mul hα_nn]
  have hBu_pow : (volume.real Bu) ^ m ≤ α * R ^ m := by
    have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hBu_pow_enn
    have h2 : (volume.real Bu) ^ m / (m : ℝ) ≤ (α * R ^ m) / (m : ℝ) := by
      simpa [mul_div_assoc] using h1
    exact (div_le_div_iff_of_pos_right hmR_pos).mp h2
  have h1m_nn : (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ) := by positivity
  have hBu_le : volume.real Bu ≤ α ^ ((1 : ℝ) / (m : ℝ)) * R := by
    have hlhs : ((volume.real Bu) ^ m) ^ ((1 : ℝ) / (m : ℝ)) = volume.real Bu := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg,
        mul_one_div_cancel hmR_pos.ne', Real.rpow_one]
    have hrhs : (α * R ^ m) ^ ((1 : ℝ) / (m : ℝ)) = α ^ ((1 : ℝ) / (m : ℝ)) * R := by
      rw [Real.mul_rpow hα_nn (pow_nonneg hR_pos.le m), ← Real.rpow_natCast R m,
        ← Real.rpow_mul hR_pos.le, mul_one_div_cancel hmR_pos.ne', Real.rpow_one]
    have hrpow := Real.rpow_le_rpow (pow_nonneg measureReal_nonneg m) hBu_pow h1m_nn
    rwa [hlhs, hrhs] at hrpow
  have hα_m_le_quarter : α ^ ((1 : ℝ) / (m : ℝ)) ≤ (4 : ℝ)⁻¹ := by
    have hrhs : (((4 : ℝ) ^ m)⁻¹) ^ ((1 : ℝ) / (m : ℝ)) = (4 : ℝ)⁻¹ := by
      rw [← inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hmR_pos.ne', Real.rpow_one]
    exact (Real.rpow_le_rpow hα_nn hα_le h1m_nn).trans_eq hrhs
  set L : ℝ := R - volume.real Bu
  have hBu_le_quarter : volume.real Bu ≤ R / 4 := by
    calc
      volume.real Bu ≤ α ^ ((1 : ℝ) / (m : ℝ)) * R := hBu_le
      _ ≤ (4 : ℝ)⁻¹ * R := mul_le_mul_of_nonneg_right hα_m_le_quarter hR_pos.le
      _ = R / 4 := by ring
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hL_eq : L = volume.real Eu := by
    have hdiff : volume.real Bu = volume.real (Set.Icc 0 R) - volume.real Eu :=
      measureReal_sdiff hEu_sub hEu_meas (by simp : volume (Set.Icc (0 : ℝ) R) ≠ ⊤)
    rw [Real.volume_real_Icc_of_le hR_pos.le] at hdiff
    dsimp [L]
    linarith
  have hquarter : R - L ≤ R / 4 := by
    have : R - L = volume.real Bu := by dsimp [L]; ring
    rwa [this]
  let Q : ℝ[X] := aeval (fun i ↦ Polynomial.C (x₀ i) + Polynomial.C (u.1 i) * Polynomial.X) P
  have hQ_eval : ∀ r : ℝ, Q.eval r = eval (x₀ + r • u.1) P := fun r ↦
    eval_aeval_C_add_C_mul_X P (fun i ↦ x₀ i) (fun i ↦ u.1 i) r
  have hQ_deg : Q.natDegree ≤ k := by
    have h1 : Q.natDegree ≤ P.totalDegree := by
      simpa [Q, aeval_def, Polynomial.algebraMap_eq] using
        natDegree_eval₂_C_add_C_mul_X_le P (RingHom.id ℝ) (fun i ↦ x₀ i) (fun i ↦ u.1 i)
    exact h1.trans hdeg
  have hQ_0 : Q.eval 0 = eval x₀ P := by simpa using hQ_eval 0
  have hQ_Eu : ∀ r ∈ Eu, |Q.eval r| ≤ δ := fun r hr ↦ by
    rw [hQ_eval]
    exact hP_le _ hr.2
  have h1d := Polynomial.abs_eval_zero_le_exp_remez_quarter hQ_deg hR_pos hEu_sub hEu_meas
    hL_pos hL_eq.le hquarter hδ hQ_Eu
  rw [hQ_0] at h1d
  have hsqrt_le : Real.sqrt ((R - L) / R) ≤ α ^ ((1 : ℝ) / (2 * (m : ℝ))) := by
    have hRL : (R - L) / R ≤ α ^ ((1 : ℝ) / (m : ℝ)) := by
      have hsub : R - L = volume.real Bu := by dsimp [L]; ring
      rw [hsub, div_le_iff₀ hR_pos]
      exact hBu_le
    calc
      Real.sqrt ((R - L) / R) ≤ Real.sqrt (α ^ ((1 : ℝ) / (m : ℝ))) := Real.sqrt_le_sqrt hRL
      _ = (α ^ ((1 : ℝ) / (m : ℝ))) ^ (1 / (2 : ℝ)) := Real.sqrt_eq_rpow _
      _ = α ^ ((1 : ℝ) / (2 * (m : ℝ))) := by
            rw [← Real.rpow_mul hα_nn]
            congr 1
            field_simp [hmR_pos.ne']
  have hexp_le :
      Real.exp (4 * (k : ℝ) * Real.sqrt ((R - L) / R)) ≤
        Real.exp (4 * (k : ℝ) * α ^ ((1 : ℝ) / (2 * (m : ℝ)))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
  exact h1d.trans (mul_le_mul_of_nonneg_right hexp_le hδ)

/-- **Multivariate Brudnyi–Ganzburg Remez inequality on bounded convex sets**: for $m \ge 1$,
$P \in \mathbb{R}[X_0, \dots, X_{m-1}]$ of total degree $\le k$, a bounded convex set
$\Omega \subset \mathbb{R}^m$ of positive volume, and a measurable subset $\omega \subseteq \Omega$
satisfying $\mathrm{vol}(\Omega \setminus \omega) \le 2^{-2m} \mathrm{vol}(\Omega)$ and
$|P(y)| \le \delta$ for all $y \in \omega$ ($\delta \ge 0$),
$$|P(x)| \le \exp\!\left(4k\left(\frac{\mathrm{vol}(\Omega \setminus \omega)}
  {\mathrm{vol}(\Omega)}\right)^{1/(2m)}\right)\delta$$
for every $x \in \Omega$. -/
theorem abs_eval_le_brudnyi_ganzburg {m k : ℕ} (hm : 1 ≤ m)
    {P : MvPolynomial (Fin m) ℝ} (hdeg : P.totalDegree ≤ k)
    {Ω ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_conv : Convex ℝ Ω) (hΩ_pos : 0 < volume.real Ω)
    (hω_sub : ω ⊆ Ω) (hω_meas : MeasurableSet ω)
    (hloss : volume.real (Ω \ ω) ≤ (2 : ℝ) ^ (-(2 * (m : ℝ))) * volume.real Ω)
    {δ : ℝ} (hδ : 0 ≤ δ) (hP_le : ∀ y ∈ ω, |eval y P| ≤ δ)
    {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ Ω) :
    |eval x₀ P| ≤
      Real.exp (4 * (k : ℝ) *
        (volume.real (Ω \ ω) / volume.real Ω) ^ ((1 : ℝ) / (2 * (m : ℝ)))) * δ := by
  let V : Set (EuclideanSpace ℝ (Fin m)) := closure Ω
  have hV_comp : IsCompact V := hΩ_bdd.isCompact_closure
  have hV_conv : Convex ℝ V := hΩ_conv.closure
  have hfront0 : volume (frontier Ω) = 0 := hΩ_conv.addHaar_frontier volume
  have hV_diff_Ω_sub : V \ Ω ⊆ frontier Ω := by
    intro y hy
    rw [← closure_sdiff_interior]
    exact ⟨hy.1, fun hyi ↦ hy.2 (interior_subset hyi)⟩
  have hV_diff_Ω_null : volume (V \ Ω) = 0 := measure_mono_null hV_diff_Ω_sub hfront0
  have hΩ_nm : NullMeasurableSet Ω volume := hΩ_conv.nullMeasurableSet volume
  have hV_eq_union : V = Ω ∪ (V \ Ω) := by
    ext y
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · intro hyV
      by_cases hyΩ : y ∈ Ω
      · exact Or.inl hyΩ
      · exact Or.inr ⟨hyV, hyΩ⟩
    · rintro (hyΩ | ⟨hyV, _⟩)
      · exact subset_closure hyΩ
      · exact hyV
  have hvol_V : volume V = volume Ω := by
    conv_lhs => rw [hV_eq_union]
    rw [measure_union₀ (hV_comp.measurableSet.nullMeasurableSet.diff hΩ_nm)
      Set.disjoint_sdiff_right.aedisjoint, hV_diff_Ω_null, add_zero]
  have hreal_V : volume.real V = volume.real Ω := by simp [Measure.real, hvol_V]
  have hdiff_eq : V \ ω = (Ω \ ω) ∪ (V \ Ω) := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨hyV, hyω⟩
      by_cases hyΩ : y ∈ Ω
      · exact Or.inl ⟨hyΩ, hyω⟩
      · exact Or.inr ⟨hyV, hyΩ⟩
    · rintro (⟨hyΩ, hyω⟩ | ⟨hyV, hyΩ⟩)
      · exact ⟨subset_closure hyΩ, hyω⟩
      · exact ⟨hyV, fun hω ↦ hyΩ (hω_sub hω)⟩
  have hdisj_diff : Disjoint (Ω \ ω) (V \ Ω) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
  have hvol_diff : volume (V \ ω) = volume (Ω \ ω) := by
    rw [hdiff_eq, measure_union₀ (hV_comp.measurableSet.nullMeasurableSet.diff hΩ_nm)
      hdisj_diff.aedisjoint, hV_diff_Ω_null, add_zero]
  have hreal_diff : volume.real (V \ ω) = volume.real (Ω \ ω) := by
    simp [Measure.real, hvol_diff]
  have hbound := abs_eval_le_brudnyi_ganzburg_of_isCompact hm hdeg hV_comp hV_conv
    (hreal_V ▸ hΩ_pos) (hω_sub.trans subset_closure) hω_meas
    (by rw [hreal_diff, hreal_V]; exact hloss) hδ hP_le (subset_closure hx₀)
  rwa [hreal_diff, hreal_V] at hbound

/-- **Convex-hull Brudnyi–Ganzburg Remez inequality**: for $m \ge 1$,
$P \in \mathbb{R}[X_0, \dots, X_{m-1}]$ of total degree $\le k$, and a bounded measurable set
$\omega \subset \mathbb{R}^m$ with $\mathrm{vol}(\mathrm{conv}(\omega)) > 0$,
$\mathrm{vol}(\mathrm{conv}(\omega) \setminus \omega) \le 2^{-2m}
\mathrm{vol}(\mathrm{conv}(\omega))$, and $|P| \le \delta$ on $\omega$ ($\delta \ge 0$),
$$|P(x)| \le \exp\!\left(4k\left(\frac{\mathrm{vol}(\mathrm{conv}(\omega) \setminus \omega)}
  {\mathrm{vol}(\mathrm{conv}(\omega))}\right)^{1/(2m)}\right)\delta$$
for every $x \in \mathrm{conv}(\omega)$. -/
theorem abs_eval_le_brudnyi_ganzburg_hull {m k : ℕ} (hm : 1 ≤ m)
    {P : MvPolynomial (Fin m) ℝ} (hdeg : P.totalDegree ≤ k)
    {ω : Set (EuclideanSpace ℝ (Fin m))} (hω_bdd : Bornology.IsBounded ω)
    (hω_meas : MeasurableSet ω) (hconv_pos : 0 < volume.real (convexHull ℝ ω))
    (hloss : volume.real (convexHull ℝ ω \ ω) ≤
      (2 : ℝ) ^ (-(2 * (m : ℝ))) * volume.real (convexHull ℝ ω))
    {δ : ℝ} (hδ : 0 ≤ δ) (hP_le : ∀ y ∈ ω, |eval y P| ≤ δ)
    {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ convexHull ℝ ω) :
    |eval x₀ P| ≤
      Real.exp (4 * (k : ℝ) *
        (volume.real (convexHull ℝ ω \ ω) / volume.real (convexHull ℝ ω)) ^
          ((1 : ℝ) / (2 * (m : ℝ)))) * δ :=
  abs_eval_le_brudnyi_ganzburg hm hdeg (isBounded_convexHull.mpr hω_bdd)
    (convex_convexHull ℝ ω) hconv_pos (subset_convexHull ℝ ω) hω_meas hloss hδ hP_le hx₀

private lemma volume_real_toLp_image {m : ℕ} (s : Set (Fin m → ℝ)) :
    volume.real ((EuclideanSpace.equiv (Fin m) ℝ).symm '' s) = volume.real s := by
  have hpre : ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm : EuclideanSpace ℝ (Fin m) → Fin m → ℝ)
      ⁻¹' s = (EuclideanSpace.equiv (Fin m) ℝ).symm '' s := by
    ext y
    constructor
    · intro hy; exact ⟨y.ofLp, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  rw [← hpre, Measure.real, Measure.real,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).measure_preimage_equiv s]

/-- Coordinate-space (`Fin m → ℝ`) version of `MvPolynomial.abs_eval_le_brudnyi_ganzburg`. -/
theorem abs_eval_le_brudnyi_ganzburg_pi {m k : ℕ} (hm : 1 ≤ m)
    {P : MvPolynomial (Fin m) ℝ} (hdeg : P.totalDegree ≤ k)
    {Ω ω : Set (Fin m → ℝ)} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_conv : Convex ℝ Ω) (hΩ_pos : 0 < volume.real Ω)
    (hω_sub : ω ⊆ Ω) (hω_meas : MeasurableSet ω)
    (hloss : volume.real (Ω \ ω) ≤ (2 : ℝ) ^ (-(2 * (m : ℝ))) * volume.real Ω)
    {δ : ℝ} (hδ : 0 ≤ δ) (hP_le : ∀ y ∈ ω, |eval y P| ≤ δ)
    {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ Ω) :
    |eval x₀ P| ≤
      Real.exp (4 * (k : ℝ) *
        (volume.real (Ω \ ω) / volume.real Ω) ^ ((1 : ℝ) / (2 * (m : ℝ)))) * δ := by
  let e := (EuclideanSpace.equiv (Fin m) ℝ).symm
  let Ωe : Set (EuclideanSpace ℝ (Fin m)) := e '' Ω
  let ωe : Set (EuclideanSpace ℝ (Fin m)) := e '' ω
  have hΩe_bdd : Bornology.IsBounded Ωe :=
    (ContinuousLinearMap.lipschitzWith e.toContinuousLinearMap).isBounded_image hΩ_bdd
  have hΩe_conv : Convex ℝ Ωe := hΩ_conv.linear_image e.toLinearMap
  have hωe_meas : MeasurableSet ωe := by
    have heq : ωe = EuclideanSpace.equiv (Fin m) ℝ ⁻¹' ω := by
      ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, fun hy ↦ ⟨y.ofLp, hy, rfl⟩⟩
    rw [heq]
    exact hω_meas.preimage (EuclideanSpace.equiv (Fin m) ℝ).continuous.measurable
  have hdiff_eq : Ωe \ ωe = e '' (Ω \ ω) := (Set.image_sdiff e.injective Ω ω).symm
  have hvol_Ω : volume.real Ωe = volume.real Ω := volume_real_toLp_image Ω
  have hvol_diff : volume.real (Ωe \ ωe) = volume.real (Ω \ ω) := by
    rw [hdiff_eq, volume_real_toLp_image]
  have hbound := abs_eval_le_brudnyi_ganzburg hm hdeg hΩe_bdd hΩe_conv (hvol_Ω ▸ hΩ_pos)
    (Set.image_mono hω_sub) hωe_meas (by rw [hvol_diff, hvol_Ω]; exact hloss) hδ
    (by rintro _ ⟨y, hy, rfl⟩; simpa [e] using hP_le y hy) (Set.mem_image_of_mem e hx₀)
  rw [hvol_diff, hvol_Ω] at hbound
  simpa [e] using hbound

/-- Coordinate-space (`Fin m → ℝ`) version of `MvPolynomial.abs_eval_le_brudnyi_ganzburg_hull`. -/
theorem abs_eval_le_brudnyi_ganzburg_hull_pi {m k : ℕ} (hm : 1 ≤ m)
    {P : MvPolynomial (Fin m) ℝ} (hdeg : P.totalDegree ≤ k)
    {ω : Set (Fin m → ℝ)} (hω_bdd : Bornology.IsBounded ω)
    (hω_meas : MeasurableSet ω) (hconv_pos : 0 < volume.real (convexHull ℝ ω))
    (hloss : volume.real (convexHull ℝ ω \ ω) ≤
      (2 : ℝ) ^ (-(2 * (m : ℝ))) * volume.real (convexHull ℝ ω))
    {δ : ℝ} (hδ : 0 ≤ δ) (hP_le : ∀ y ∈ ω, |eval y P| ≤ δ)
    {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ convexHull ℝ ω) :
    |eval x₀ P| ≤
      Real.exp (4 * (k : ℝ) *
        (volume.real (convexHull ℝ ω \ ω) / volume.real (convexHull ℝ ω)) ^
          ((1 : ℝ) / (2 * (m : ℝ)))) * δ :=
  abs_eval_le_brudnyi_ganzburg_pi hm hdeg (isBounded_convexHull.mpr hω_bdd)
    (convex_convexHull ℝ ω) hconv_pos (subset_convexHull ℝ ω) hω_meas hloss hδ hP_le hx₀

/-- **Non-convex superlevel measure lower bound from Brudnyi–Ganzburg**: for $m \ge 1$, $k \ge 1$,
$P \in \mathbb{R}[X_0, \dots, X_{m-1}]$ of total degree $\le k$, a bounded measurable domain
$\Omega \subseteq \mathbb{R}^m$ of positive volume, $x_0 \in \mathrm{conv}(\Omega)$, and
$0 < \delta < |P(x_0)|$, the superlevel set $\{y \in \Omega : |P(y)| > \delta\}$ satisfies
$$\mathrm{vol}(\{y \in \Omega : |P(y)| > \delta\}) \ge
  \mathrm{vol}(\mathrm{conv}(\Omega)) \cdot
    \min\!\left(2^{-2m},\,
      \left(\frac{\log(|P(x_0)| / \delta)}{4k}\right)^{2m}\right)
    - \mathrm{vol}(\mathrm{conv}(\Omega) \setminus \Omega).$$
In particular, when $\Omega$ is convex ($\mathrm{conv}(\Omega) = \Omega$), the subtracted defect
term vanishes. -/
theorem volume_real_superlevel_ge_of_brudnyi_ganzburg {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {P : MvPolynomial (Fin m) ℝ} (hdeg : P.totalDegree ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < volume.real Ω)
    {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ convexHull ℝ Ω)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < |eval x₀ P|) :
    volume.real (convexHull ℝ Ω) *
        min ((2 : ℝ) ^ (-(2 * (m : ℝ))))
          ((Real.log (|eval x₀ P| / δ) / (4 * (k : ℝ))) ^ (2 * m)) -
      volume.real (convexHull ℝ Ω \ Ω) ≤
      volume.real {y ∈ Ω | δ < |eval y P|} := by
  let H : Set (EuclideanSpace ℝ (Fin m)) := convexHull ℝ Ω
  let ω : Set (EuclideanSpace ℝ (Fin m)) := {y ∈ Ω | |eval y P| ≤ δ}
  let S : Set (EuclideanSpace ℝ (Fin m)) := {y ∈ Ω | δ < |eval y P|}
  have hH_bdd : Bornology.IsBounded H := isBounded_convexHull.mpr hΩ_bdd
  have hH_fin : volume H ≠ ⊤ := hH_bdd.measure_lt_top.ne
  have hΩ_fin : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  have hH_pos : 0 < volume.real H :=
    hΩ_pos.trans_le (measureReal_mono (subset_convexHull ℝ Ω) hH_fin)
  have hω_meas : MeasurableSet ω :=
    hΩ_meas.inter (isClosed_Iic.preimage (continuous_eval_euclidean P).abs).measurableSet
  have hS_meas : MeasurableSet S :=
    hΩ_meas.inter (isOpen_Ioi.preimage (continuous_eval_euclidean P).abs).measurableSet
  have hdecomp : H \ ω = (H \ Ω) ∪ S := by
    ext y
    simp only [H, ω, S, Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨hyH, hnot⟩
      by_cases hyΩ : y ∈ Ω
      · refine Or.inr ⟨hyΩ, ?_⟩
        by_contra hle
        push Not at hle
        exact hnot ⟨hyΩ, hle⟩
      · exact Or.inl ⟨hyH, hyΩ⟩
    · rintro (⟨hyH, hyΩ⟩ | ⟨hyΩ, hgt⟩)
      · exact ⟨hyH, fun h ↦ hyΩ h.1⟩
      · exact ⟨subset_convexHull ℝ Ω hyΩ, fun h ↦ not_lt_of_ge h.2 hgt⟩
  have hdisj : Disjoint (H \ Ω) S := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
  have hvol_decomp : volume.real (H \ ω) = volume.real (H \ Ω) + volume.real S := by
    have hfin1 : volume (H \ Ω) ≠ ⊤ := ne_top_of_le_ne_top hH_fin (measure_mono sdiff_subset)
    have hfin2 : volume S ≠ ⊤ := ne_top_of_le_ne_top hΩ_fin (measure_mono fun _ hy ↦ hy.1)
    rw [hdecomp, Measure.real, measure_union₀ hS_meas.nullMeasurableSet hdisj.aedisjoint,
      ENNReal.toReal_add hfin1 hfin2, ← Measure.real, ← Measure.real]
  suffices hmin :
      volume.real H * min ((2 : ℝ) ^ (-(2 * (m : ℝ))))
        ((Real.log (|eval x₀ P| / δ) / (4 * (k : ℝ))) ^ (2 * m)) ≤ volume.real (H \ ω) by
    linarith
  by_cases hloss : volume.real (H \ ω) ≤ (2 : ℝ) ^ (-(2 * (m : ℝ))) * volume.real H
  · have hω_sub_H : ω ⊆ H := fun _ hy ↦ subset_convexHull ℝ Ω hy.1
    have hbg := abs_eval_le_brudnyi_ganzburg hm hdeg hH_bdd (convex_convexHull ℝ Ω) hH_pos
      hω_sub_H hω_meas hloss hδ_pos.le (fun _ hy ↦ hy.2) hx₀
    have hdiv_le : |eval x₀ P| / δ ≤
        Real.exp (4 * (k : ℝ) * (volume.real (H \ ω) / volume.real H) ^
          ((1 : ℝ) / (2 * (m : ℝ)))) :=
      (div_le_iff₀ hδ_pos).mpr hbg
    have hdiv_gt1 : 1 < |eval x₀ P| / δ := (one_lt_div hδ_pos).mpr hδ_lt
    have hlog_pos : 0 < Real.log (|eval x₀ P| / δ) := Real.log_pos hdiv_gt1
    have hlog_le : Real.log (|eval x₀ P| / δ) ≤
        4 * (k : ℝ) * (volume.real (H \ ω) / volume.real H) ^ ((1 : ℝ) / (2 * (m : ℝ))) := by
      have h := Real.log_le_log (by positivity) hdiv_le
      rwa [Real.log_exp] at h
    have hk_pos : (0 : ℝ) < 4 * (k : ℝ) := by
      have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      positivity
    have hbase_le :
        Real.log (|eval x₀ P| / δ) / (4 * (k : ℝ)) ≤
          (volume.real (H \ ω) / volume.real H) ^ ((1 : ℝ) / (2 * (m : ℝ))) :=
      (div_le_iff₀ hk_pos).mpr (by linarith)
    have hm_pos : 0 < m := by omega
    have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by
      have : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      positivity
    have hpow_le :
        (Real.log (|eval x₀ P| / δ) / (4 * (k : ℝ))) ^ (2 * m) ≤
          volume.real (H \ ω) / volume.real H := by
      have h1 := pow_le_pow_left₀ (by positivity) hbase_le (2 * m)
      have hrhs :
          ((volume.real (H \ ω) / volume.real H) ^ ((1 : ℝ) / (2 * (m : ℝ)))) ^ (2 * m) =
            volume.real (H \ ω) / volume.real H := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg measureReal_nonneg hH_pos.le),
          Nat.cast_mul, Nat.cast_ofNat, one_div_mul_cancel h2m_pos.ne', Real.rpow_one]
      rwa [hrhs] at h1
    have hmul_le :
        volume.real H * (Real.log (|eval x₀ P| / δ) / (4 * (k : ℝ))) ^ (2 * m) ≤
          volume.real (H \ ω) := by
      have := (le_div_iff₀ hH_pos).mp hpow_le
      linarith
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hH_pos.le).trans hmul_le
  · push Not at hloss
    have hmul_le : volume.real H * (2 : ℝ) ^ (-(2 * (m : ℝ))) ≤ volume.real (H \ ω) := by
      linarith
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hH_pos.le).trans hmul_le

/-- Coordinate-space (`Fin m → ℝ`) version of
`MvPolynomial.volume_real_superlevel_ge_of_brudnyi_ganzburg`. -/
theorem volume_real_superlevel_ge_of_brudnyi_ganzburg_pi {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {P : MvPolynomial (Fin m) ℝ} (hdeg : P.totalDegree ≤ k)
    {Ω : Set (Fin m → ℝ)} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < volume.real Ω)
    {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ convexHull ℝ Ω)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < |eval x₀ P|) :
    volume.real (convexHull ℝ Ω) *
        min ((2 : ℝ) ^ (-(2 * (m : ℝ))))
          ((Real.log (|eval x₀ P| / δ) / (4 * (k : ℝ))) ^ (2 * m)) -
      volume.real (convexHull ℝ Ω \ Ω) ≤
      volume.real {y ∈ Ω | δ < |eval y P|} := by
  let e := (EuclideanSpace.equiv (Fin m) ℝ).symm
  let Ωe : Set (EuclideanSpace ℝ (Fin m)) := e '' Ω
  have hΩe_bdd : Bornology.IsBounded Ωe :=
    (ContinuousLinearMap.lipschitzWith e.toContinuousLinearMap).isBounded_image hΩ_bdd
  have hΩe_meas : MeasurableSet Ωe := by
    have heq : Ωe = EuclideanSpace.equiv (Fin m) ℝ ⁻¹' Ω := by
      ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, fun hy ↦ ⟨y.ofLp, hy, rfl⟩⟩
    rw [heq]
    exact hΩ_meas.preimage (EuclideanSpace.equiv (Fin m) ℝ).continuous.measurable
  have hvol_Ω : volume.real Ωe = volume.real Ω := volume_real_toLp_image Ω
  have hhull_eq : convexHull ℝ Ωe = e '' convexHull ℝ Ω :=
    (e.toLinearMap.toAffineMap.image_convexHull Ω).symm
  have hvol_hull : volume.real (convexHull ℝ Ωe) = volume.real (convexHull ℝ Ω) := by
    rw [hhull_eq, volume_real_toLp_image]
  have hvol_diff : volume.real (convexHull ℝ Ωe \ Ωe) = volume.real (convexHull ℝ Ω \ Ω) := by
    rw [hhull_eq, ← Set.image_sdiff e.injective, volume_real_toLp_image]
  have hsup_eq : {y ∈ Ωe | δ < |eval y P|} = e '' {y ∈ Ω | δ < |eval y P|} := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hgt⟩
      exact ⟨x, ⟨hx, by simpa [e] using hgt⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hgt⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by simpa [e] using hgt⟩
  have hvol_sup :
      volume.real {y ∈ Ωe | δ < |eval y P|} = volume.real {y ∈ Ω | δ < |eval y P|} := by
    rw [hsup_eq, volume_real_toLp_image]
  have hx₀e : e x₀ ∈ convexHull ℝ Ωe := by
    rw [hhull_eq]
    exact Set.mem_image_of_mem e hx₀
  have hbound := volume_real_superlevel_ge_of_brudnyi_ganzburg hm hk hdeg hΩe_bdd hΩe_meas
    (hvol_Ω ▸ hΩ_pos) hx₀e hδ_pos (by simpa [e] using hδ_lt)
  rw [hvol_hull, hvol_diff, hvol_sup] at hbound
  simpa [e] using hbound

/-- **Nontrivial 2D positive witness for Brudnyi–Ganzburg**: on the unit square
$\Omega = [0, 1]^2 \subset \mathbb{R}^2$ ($m = 2$, $2^{-2m} = 1/16$) and the subset
$\omega = \{y \in [0, 1]^2 : y_0 \le 15/16\}$ of complement measure
$\mathrm{vol}(\Omega \setminus \omega) = 1/16$, the degree-$1$ coordinate polynomial $P = X_0$
satisfies $|P| \le 15/16$ on $\omega$ and $|P(1, 0)| = 1 \le \exp(4 \cdot (1/16)^{1/4}) \cdot
(15/16) = \mathrm{e}^2 \cdot (15/16)$. -/
theorem brudnyi_ganzburg_fin_two_unitSquare_witness :
    let Ω : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1
    let ω : Set (Fin 2 → ℝ) := {x ∈ Ω | x 0 ≤ 15 / 16}
    volume.real Ω = 1 ∧ volume.real (Ω \ ω) = 1 / 16 ∧
      |eval (![1, 0] : Fin 2 → ℝ) (X 0 : MvPolynomial (Fin 2) ℝ)| = 1 ∧
      |eval (![1, 0] : Fin 2 → ℝ) (X 0 : MvPolynomial (Fin 2) ℝ)| ≤
        Real.exp (4 * (1 : ℝ) * (volume.real (Ω \ ω) / volume.real Ω) ^
          ((1 : ℝ) / (2 * (2 : ℝ)))) * (15 / 16 : ℝ) := by
  intro Ω ω
  have hΩ_comp : IsCompact Ω := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hΩ_conv : Convex ℝ Ω := convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1
  have hΩ_vol : volume.real Ω = 1 := by
    rw [Measure.real, volume_pi_pi, Fin.prod_univ_two]
    simp
  have hdiff_eq : Ω \ ω = Set.pi Set.univ ![Set.Ioc (15 / 16 : ℝ) 1, Set.Icc (0 : ℝ) 1] := by
    ext x
    simp only [Ω, ω, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h0l, h0u⟩, h1⟩, hnot⟩
      refine ⟨⟨?_, h0u⟩, h1⟩
      by_contra hle
      push Not at hle
      exact hnot ⟨⟨⟨h0l, h0u⟩, h1⟩, hle⟩
    · rintro ⟨⟨h0l, h0u⟩, h1⟩
      exact ⟨⟨⟨by linarith, h0u⟩, h1⟩, fun h ↦ by linarith [h.2]⟩
  have hdiff_vol : volume.real (Ω \ ω) = 1 / 16 := by
    rw [hdiff_eq, Measure.real, volume_pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Ioc, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one, mul_one]
    norm_num
  have hω_eq : ω = Set.pi Set.univ ![Set.Icc (0 : ℝ) (15 / 16), Set.Icc (0 : ℝ) 1] := by
    ext x
    simp only [Ω, ω, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc]
    exact ⟨fun ⟨⟨⟨h0l, _⟩, h1⟩, h0u⟩ ↦ ⟨⟨h0l, h0u⟩, h1⟩,
      fun ⟨⟨h0l, h0u⟩, h1⟩ ↦ ⟨⟨⟨h0l, by linarith⟩, h1⟩, h0u⟩⟩
  have hω_meas : MeasurableSet ω := by
    rw [hω_eq]
    exact MeasurableSet.univ_pi (Fin.forall_fin_two.mpr ⟨measurableSet_Icc, measurableSet_Icc⟩)
  have hdeg : (X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by rw [totalDegree_X]
  have hω_sub : ω ⊆ Ω := fun _ hx ↦ hx.1
  have hloss : volume.real (Ω \ ω) ≤ (2 : ℝ) ^ (-(2 * ((2 : ℕ) : ℝ))) * volume.real Ω := by
    rw [hdiff_vol, hΩ_vol, Nat.cast_ofNat, Real.rpow_neg (by norm_num)]
    norm_num
  have h10 : (![1, 0] : Fin 2 → ℝ) ∈ Ω := by intro i _; fin_cases i <;> simp
  have hbg := abs_eval_le_brudnyi_ganzburg_pi (m := 2) (k := 1) (by omega) hdeg hΩ_comp.isBounded
    hΩ_conv (by rw [hΩ_vol]; norm_num) hω_sub hω_meas hloss (by norm_num : (0 : ℝ) ≤ 15 / 16)
    (fun y (hy : y ∈ ω) ↦ by
      rw [eval_X, abs_of_nonneg (hy.1 0 (Set.mem_univ 0)).1]
      exact hy.2) h10
  exact ⟨hΩ_vol, hdiff_vol, by simp, by simpa using hbg⟩

/-- **Necessity of positive ambient measure in Brudnyi–Ganzburg**: on $\mathbb{R}^2$, the compact
subset $\Omega' = ([-1, 1] \times \{0\}) \cup \{(0, 1)\}$ and its slice
$\omega = [-1, 1] \times \{0\}$ satisfy $\mathrm{vol}(\Omega') = 0$ and
$\mathrm{vol}(\Omega' \setminus \omega) = 0$, while the degree-$1$ polynomial $P = X_1$ vanishes
identically on $\omega$ ($\delta = 0$) yet takes value $|P(0, 1)| = 1 > 0$ at $(0, 1) \in \Omega'$,
showing that `0 < volume.real Ω` (and convexity / the convex-hull loss bound) cannot be dropped. -/
theorem brudnyi_ganzburg_fin_two_zero_volume_witness :
    let ω : Set (Fin 2 → ℝ) := Set.pi Set.univ ![Set.Icc (-1 : ℝ) 1, {(0 : ℝ)}]
    let Ω' : Set (Fin 2 → ℝ) := ω ∪ {(![0, 1] : Fin 2 → ℝ)}
    MeasurableSet ω ∧ MeasurableSet Ω' ∧
      volume.real Ω' = 0 ∧ volume.real (Ω' \ ω) = 0 ∧
      (∀ y ∈ ω, |eval y (X 1 : MvPolynomial (Fin 2) ℝ)| ≤ 0) ∧
      |eval (![0, 1] : Fin 2 → ℝ) (X 1 : MvPolynomial (Fin 2) ℝ)| = 1 := by
  intro ω Ω'
  have hω_meas : MeasurableSet ω :=
    MeasurableSet.univ_pi
      (Fin.forall_fin_two.mpr ⟨measurableSet_Icc, measurableSet_singleton (0 : ℝ)⟩)
  have hΩ'_meas : MeasurableSet Ω' := hω_meas.union (measurableSet_singleton _)
  have hω_null : volume ω = 0 := by
    rw [volume_pi_pi, Fin.prod_univ_two]
    simp [measure_singleton]
  have hpt_null : volume {(![0, 1] : Fin 2 → ℝ)} = 0 := measure_singleton _
  have hΩ'_null : volume Ω' = 0 := measure_union_null hω_null hpt_null
  have hdiff_null : volume (Ω' \ ω) = 0 := measure_mono_null sdiff_subset hΩ'_null
  refine ⟨hω_meas, hΩ'_meas, ?_, ?_, ?_, by simp⟩
  · simp [Measure.real, hΩ'_null]
  · simp [Measure.real, hdiff_null]
  · intro y hy
    have hy1 : y 1 = 0 := by
      have := hy 1 (Set.mem_univ 1)
      simpa using this
    simp [hy1]

end MultivariateBrudnyiGanzburg

end MvPolynomial
