module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.RingTheory.MvPolynomial.Basic

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.PolynomialGoodness
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Multivariate Remez Inequality on Compact Convex Bodies and Parallelepiped Volume

This module proves the (under standard Lean axioms) multivariate Remez and small-value measure
inequalities for real
polynomials on compact convex bodies of positive Lebesgue measure, together with the affine
parallelepiped volume formula:

1. **Multivariate small-value measure inequality on compact convex bodies**: using polar
   coordinates centered at a witness point $x_0 \in V$
   (`Measure.measurePreserving_homeomorphUnitSphereProd`), Fubini–Tonelli integration, and the
   one-dimensional polynomial $(C, \alpha)$-goodness theorem `Dynamics.volume_real_poly_lt_le`, we
   prove that for $P \in \mathbb{R}[X_0, \dots, X_{N-1}]$ of total degree at most $m \ge 1$
   ($N \ge 1$) with $|P(x_0)| \ge M > 0$, any measurable subset $E \subseteq V$ on which
   $|P| \le \delta$ (or $|P| < \delta$) satisfies
   $$\mathrm{vol}(E) \le (m + 1)(2 m + 1) N (\delta / M)^{1 / m} \mathrm{vol}(V)$$
   (`MvPolynomial.volume_real_le_of_abs_eval_lt`, `MvPolynomial.volume_real_le_of_abs_eval_le`,
   and `MvPolynomial.volume_real_le_of_abs_eval_le_pi`).
2. **Multivariate Remez inequality** (on both `EuclideanSpace ℝ (Fin N)` and `Fin N → ℝ`):
   inverting the small-value measure bound yields, for any measurable $E \subseteq V$ with
   $\mathrm{vol}(E) > 0$ and $|P| \le \delta$ on $E$,
   $$|P(x)| \le \Bigl(\frac{(m + 1)(2 m + 1) N \mathrm{vol}(V)}{\mathrm{vol}(E)}\Bigr)^m \delta$$
   for all $x \in V$ (`MvPolynomial.abs_eval_le_remez` and `MvPolynomial.abs_eval_le_remez_pi`).
3. **Sublevel probability bound on compact convex bodies**: normalizing by
   $\|P\|_K = \sup_{x \in K} |P(x)|$ gives
   $$\frac{\mathrm{vol}(\{y \in K : |P(y)| \le t \|P\|_K\})}{\mathrm{vol}(K)}
   \le (m + 1)(2 m + 1) N t^{1 / m}$$
   for every $t > 0$ whenever $P$ does not vanish identically on $K$
   (`MvPolynomial.volume_real_sublevel_div_le` and `MvPolynomial.volume_real_sublevel_div_le_pi`).
4. **Parallelepiped volume formula**: the affine image
   $K = \{a + B v : v \in [-1, 1]^N\}$ of the symmetric unit cube under $B \in M_N(\mathbb{R})$
   is compact, convex, measurable, and satisfies $\mathrm{vol}(K) = 2^N |\det B|$
   (`Matrix.isCompact_image_mulVec_unitCube`, `Matrix.convex_image_mulVec_unitCube`,
   `Matrix.measurableSet_image_mulVec_unitCube`, `Matrix.volume_real_image_mulVec_unitCube`).
5. **Nontrivial 2D positive and negative witnesses** on `Fin 2`.

## Main declarations

* `MvPolynomial.volume_real_le_of_abs_eval_lt`, `MvPolynomial.volume_real_le_of_abs_eval_le`,
  `MvPolynomial.volume_real_le_of_abs_eval_le_pi`.
* `MvPolynomial.abs_eval_le_remez`, `MvPolynomial.abs_eval_le_remez_pi`.
* `MvPolynomial.volume_real_sublevel_div_le`, `MvPolynomial.volume_real_sublevel_div_le_pi`.
* `Matrix.isCompact_image_mulVec_unitCube`, `Matrix.convex_image_mulVec_unitCube`,
  `Matrix.measurableSet_image_mulVec_unitCube`, `Matrix.volume_real_image_mulVec_unitCube`.
* `MvPolynomial.remez_fin_two_unitSquare_witness`,
  `Matrix.volume_real_image_mulVec_fin_two_singular_witness`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Polynomial

/-! ### Section 1: Multivariate Small-Value Measure & Remez Inequalities on Compact Convex Bodies -/

namespace MvPolynomial

section RadialSmallValue

private lemma continuous_eval_pi {N : ℕ} (P : MvPolynomial (Fin N) ℝ) :
    Continuous (fun x : Fin N → ℝ ↦ eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const (y := a)
  | add p q hp hq =>
      have h : (fun x : Fin N → ℝ ↦ eval x (p + q)) =
          (fun x ↦ eval x p) + (fun x ↦ eval x q) := by
        ext x; exact map_add (eval x) p q
      rw [h]
      exact hp.add hq
  | mul_X p i hp =>
      have h : (fun x : Fin N → ℝ ↦ eval x (p * X i)) =
          (fun x ↦ eval x p) * (fun x : Fin N → ℝ ↦ x i) := by
        ext x; simp [eval_mul, eval_X]
      rw [h]
      exact hp.mul (continuous_apply i)

private lemma continuous_eval_euclidean {N : ℕ} (P : MvPolynomial (Fin N) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ eval x P) :=
  (continuous_eval_pi P).comp (EuclideanSpace.equiv (Fin N) ℝ).continuous

private lemma rayLength_spec {N : ℕ} {V : Set (EuclideanSpace ℝ (Fin N))}
    (hV_comp : IsCompact V) (hV_conv : Convex ℝ V) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ V)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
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
    have ht1 : r / R ≤ 1 := (div_le_one hR_pos).mpr hrR.le
    have hcomb := hV_conv hx₀ hR_mem.2 (show 0 ≤ 1 - r / R by linarith) ht0 (by ring)
    have heq : (1 - r / R) • x₀ + (r / R) • (x₀ + R • u.1) = x₀ + r • u.1 := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hR_pos.ne', ← add_assoc, ← add_smul]
      simp
    rwa [heq] at hcomb
  · have hrS : r ∈ S := ⟨hR_nn.trans hRr.le, hrV⟩
    exact not_lt_of_ge (le_csSup hS_bdd hrS) hRr

private lemma lintegral_indicator_radial {N : ℕ} (hN : 1 ≤ N)
    {A : Set (EuclideanSpace ℝ (Fin N))} (hA : MeasurableSet A) (x₀ : EuclideanSpace ℝ (Fin N)) :
    volume A = ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (N - 1)) * (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))
        ∂(volume : Measure ℝ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp
  let A' : Set (EuclideanSpace ℝ (Fin N)) := (fun y ↦ x₀ + y) ⁻¹' A
  have hA'_meas : MeasurableSet A' := hA.preimage (measurable_const.add measurable_id)
  have hshift : volume A = volume A' :=
    (measure_preimage_add (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) x₀ A).symm
  have hvol_eq : volume A' = ∫⁻ y : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))),
      A'.indicator (fun _ ↦ (1 : ℝ≥0∞)) y.1
      ∂((volume : Measure (EuclideanSpace ℝ (Fin N))).comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    exact (lintegral_indicator_one hA'_meas).symm
  have hmp :=
    (volume : Measure (EuclideanSpace ℝ (Fin N))).measurePreserving_homeomorphUnitSphereProd
  have hcomp := hmp.lintegral_comp_emb
    (Homeomorph.measurableEmbedding (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin N))))
    (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 × Set.Ioi (0 : ℝ) ↦
      A'.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.1 • p.1.1))
  have hcomp' : ∫⁻ y : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))),
      A'.indicator (fun _ ↦ (1 : ℝ≥0∞)) y.1
      ∂((volume : Measure (EuclideanSpace ℝ (Fin N))).comap Subtype.val) =
      ∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 × Set.Ioi (0 : ℝ),
        A'.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.1 • p.1.1)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.prod
          (Measure.volumeIoiPow (N - 1))) := by
    rw [hdim] at hcomp
    rw [← hcomp]
    refine lintegral_congr fun y ↦ ?_
    have hy0 : ‖y.1‖ ≠ 0 := norm_ne_zero_iff.mpr y.2
    have hsm : ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin N)) y).2 : ℝ) •
        ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin N)) y).1 : EuclideanSpace ℝ (Fin N)) =
        y.1 := by
      simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
        smul_smul, mul_inv_cancel₀ hy0, one_smul]
    rw [hsm]
  have hmeas_prod : Measurable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 × Set.Ioi (0 : ℝ) ↦
        A'.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.1 • p.1.1)) := by
    have hcont : Continuous
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 × Set.Ioi (0 : ℝ) ↦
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
      ∂Measure.volumeIoiPow (N - 1) = _
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀
    (by fun_prop : Measurable fun r : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.1 ^ (N - 1))).aemeasurable
    hmeas_r.aemeasurable]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ ↦ ENNReal.ofReal (r ^ (N - 1)) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))

private lemma radial_poly_slice_bound {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {P : MvPolynomial (Fin N) ℝ} (hdeg : P.totalDegree ≤ m)
    {V E : Set (EuclideanSpace ℝ (Fin N))} (hV_comp : IsCompact V) (hV_conv : Convex ℝ V)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ V)
    {M δ : ℝ} (hM_pos : 0 < M) (hM_le : M ≤ |eval x₀ P|) (hδ : 0 < δ)
    (hE_sub : E ⊆ V) (hE_lt : ∀ x ∈ E, |eval x P| < δ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (N - 1)) * (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))
        ∂(volume : Measure ℝ) ≤
      ENNReal.ofReal
          (((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (N : ℝ) * (δ / M) ^ ((1 : ℝ) / (m : ℝ))) *
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (N - 1)) * (V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))
          ∂(volume : Measure ℝ) := by
  let R : ℝ := sSup {r : ℝ | 0 ≤ r ∧ x₀ + r • u.1 ∈ V}
  obtain ⟨hR_nn, hR_in, hR_out, _⟩ := rayLength_spec hV_comp hV_conv hx₀ u
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · have hE_zero : ∀ r ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (N - 1)) * (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1)) = 0 := by
      intro r hr
      have hr_out : x₀ + r • u.1 ∉ V := hR_out r (hR0 ▸ hr)
      have hr_notE : x₀ + r • u.1 ∉ E := fun h ↦ hr_out (hE_sub h)
      simp [hr_notE]
    rw [setLIntegral_congr_fun measurableSet_Ioi hE_zero, lintegral_zero]
    exact _root_.zero_le
  · have hN_pos : 0 < N := by omega
    have hV_eval : ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (N - 1)) * (V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))
        ∂(volume : Measure ℝ) = ENNReal.ofReal (R ^ N / (N : ℝ)) := by
      have hV_Ioo : ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (N - 1)) ∂volume ≤
          ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (N - 1)) * (V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))
            ∂volume := by
        refine le_trans ?_ (lintegral_mono_set (μ := (volume : Measure ℝ))
          (f := fun r ↦
            ENNReal.ofReal (r ^ (N - 1)) * (V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1)))
          (Set.Ioo_subset_Ioi_self : Set.Ioo (0 : ℝ) R ⊆ Set.Ioi (0 : ℝ)))
        refine le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_)
        rw [Set.indicator_of_mem (hR_in r hr.1.le hr.2), mul_one]
      have hV_Ioc : ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (N - 1)) * (V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))
            ∂volume ≤
          ∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ (N - 1)) ∂volume := by
        have hsub : ∀ r ∈ Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (N - 1)) * (V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1)) ≤
              (Set.Ioc (0 : ℝ) R).indicator (fun r ↦ ENNReal.ofReal (r ^ (N - 1))) r := by
          intro r hr
          by_cases hrR : r ≤ R
          · have hrIoc : r ∈ Set.Ioc (0 : ℝ) R := ⟨hr, hrR⟩
            rw [Set.indicator_of_mem hrIoc]
            by_cases hmem : x₀ + r • u.1 ∈ V <;> simp [hmem]
          · push Not at hrR
            have hrNot : r ∉ Set.Ioc (0 : ℝ) R := fun h ↦ not_le_of_gt hrR h.2
            rw [Set.indicator_of_notMem hrNot, Set.indicator_of_notMem (hR_out r hrR), mul_zero]
        calc ∫⁻ r in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (r ^ (N - 1)) * (V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))
                ∂volume
            ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
                (Set.Ioc (0 : ℝ) R).indicator (fun r ↦ ENNReal.ofReal (r ^ (N - 1))) r ∂volume :=
              setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall hsub)
          _ = ∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ (N - 1))
                ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) :=
              lintegral_indicator measurableSet_Ioc _
          _ = ∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ (N - 1)) ∂volume := by
              rw [Measure.restrict_restrict measurableSet_Ioc,
                Set.inter_eq_left.mpr (fun (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) R) ↦ hr.1)]
      have hpow_int : ∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ (N - 1)) ∂volume =
          ENNReal.ofReal (R ^ N / (N : ℝ)) := by
        have hsub1 : (N - 1) + 1 = N := Nat.sub_add_cancel hN_pos
        have hsub1R : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hsub1
        have hint : IntegrableOn (fun r : ℝ ↦ r ^ (N - 1)) (Set.Ioc (0 : ℝ) R) volume :=
          (continuous_pow (N - 1)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
              exact pow_nonneg hr.1.le _),
          ← intervalIntegral.integral_of_le hR_pos.le, integral_pow]
        simp only [hsub1, hsub1R, zero_pow hN_pos.ne', sub_zero]
        rfl
      have hIoo_eq : ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (N - 1)) ∂volume =
          ∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ (N - 1)) ∂volume :=
        setLIntegral_congr Ioo_ae_eq_Ioc
      exact le_antisymm (hV_Ioc.trans_eq hpow_int) (hpow_int.symm.trans_le (hIoo_eq ▸ hV_Ioo))
    have hE_le : ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (N - 1)) * (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))
          ∂(volume : Measure ℝ) ≤
        ENNReal.ofReal (R ^ (N - 1)) *
          volume {r : ℝ | r ∈ Set.Icc (0 : ℝ) R ∧ |eval (x₀ + r • u.1) P| < δ} := by
      let S_E : Set ℝ := {r : ℝ | r ∈ Set.Icc (0 : ℝ) R ∧ |eval (x₀ + r • u.1) P| < δ}
      have hpt : ∀ r ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (N - 1)) * (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1)) ≤
            ENNReal.ofReal (R ^ (N - 1)) * S_E.indicator (fun _ ↦ (1 : ℝ≥0∞)) r := by
        intro r hr
        by_cases hmem : x₀ + r • u.1 ∈ E
        · have hrR : r ≤ R := by
            by_contra hgt; push Not at hgt
            exact hR_out r hgt (hE_sub hmem)
          have hrS : r ∈ S_E := ⟨⟨hr.out.le, hrR⟩, hE_lt _ hmem⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hrS, mul_one, mul_one]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.out.le hrR (N - 1))
        · rw [Set.indicator_of_notMem hmem, mul_zero]; exact _root_.zero_le
      have hSE_meas : MeasurableSet S_E := by
        have hcont : Continuous (fun r : ℝ ↦ |eval (x₀ + r • u.1) P|) :=
          ((continuous_eval_euclidean P).comp
            (continuous_const.add (continuous_id.smul continuous_const))).abs
        exact measurableSet_Icc.inter (isOpen_Iio.preimage hcont).measurableSet
      calc ∫⁻ r in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (r ^ (N - 1)) * (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))
              ∂volume
          ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (R ^ (N - 1)) * S_E.indicator (fun _ ↦ (1 : ℝ≥0∞)) r ∂volume :=
            setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall hpt)
        _ ≤ ∫⁻ r : ℝ, ENNReal.ofReal (R ^ (N - 1)) * S_E.indicator (fun _ ↦ (1 : ℝ≥0∞)) r
              ∂volume := by
            simpa only [Measure.restrict_univ] using
              (lintegral_mono_set (μ := (volume : Measure ℝ))
                (f := fun r ↦ ENNReal.ofReal (R ^ (N - 1)) * S_E.indicator (fun _ ↦ (1 : ℝ≥0∞)) r)
                (Set.subset_univ (Set.Ioi (0 : ℝ))))
        _ = ENNReal.ofReal (R ^ (N - 1)) * volume S_E := by
            rw [lintegral_const_mul _ (measurable_const.indicator hSE_meas)]
            congr 1
            exact lintegral_indicator_one (μ := (volume : Measure ℝ)) hSE_meas
    let Q : ℝ[X] := aeval (fun i ↦ Polynomial.C (x₀ i) + Polynomial.C (u.1 i) * Polynomial.X) P
    have hQ_eval : ∀ r : ℝ, Q.eval r = eval (x₀ + r • u.1) P := fun r ↦
      eval_aeval_C_add_C_mul_X P (fun i ↦ x₀ i) (fun i ↦ u.1 i) r
    have hQ_deg : Q.natDegree ≤ m := by
      have h1 : Q.natDegree ≤ P.totalDegree := by
        simpa [Q, aeval_def, Polynomial.algebraMap_eq] using
          natDegree_eval₂_C_add_C_mul_X_le P (RingHom.id ℝ) (fun i ↦ x₀ i) (fun i ↦ u.1 i)
      exact h1.trans hdeg
    have hQ_sup : M ≤ sSup ((fun t : ℝ ↦ |Q.eval t|) '' Set.Icc (0 : ℝ) R) := by
      have hbdd : BddAbove ((fun t : ℝ ↦ |Q.eval t|) '' Set.Icc (0 : ℝ) R) :=
        isCompact_Icc.bddAbove_image Q.continuous.abs.continuousOn
      have h0 : Q.eval 0 = eval x₀ P := by simpa using hQ_eval 0
      exact hM_le.trans (h0 ▸ le_csSup hbdd ⟨0, ⟨le_rfl, hR_pos.le⟩, rfl⟩)
    have h1d := Dynamics.volume_real_poly_lt_le hm hQ_deg hR_pos hM_pos hQ_sup hδ
    rw [sub_zero] at h1d
    have hset_eq : {r : ℝ | r ∈ Set.Icc (0 : ℝ) R ∧ |eval (x₀ + r • u.1) P| < δ} =
        {r : ℝ | r ∈ Set.Icc (0 : ℝ) R ∧ |Q.eval r| < δ} := by
      ext r; simp [hQ_eval]
    have hfin : volume {r : ℝ | r ∈ Set.Icc (0 : ℝ) R ∧ |Q.eval r| < δ} ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Set.Icc (0 : ℝ) R) ≠ ⊤)
        (measure_mono fun _ hr ↦ hr.1)
    have hvol_enn : volume {r : ℝ | r ∈ Set.Icc (0 : ℝ) R ∧ |eval (x₀ + r • u.1) P| < δ} ≤
        ENNReal.ofReal (((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (δ / M) ^ ((1 : ℝ) / (m : ℝ)) * R) := by
      rw [hset_eq, ← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal h1d
    rw [hV_eval]
    calc ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (N - 1)) * (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ + r • u.1))
            ∂volume
        ≤ ENNReal.ofReal (R ^ (N - 1)) *
            ENNReal.ofReal
              (((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (δ / M) ^ ((1 : ℝ) / (m : ℝ)) * R) :=
          hE_le.trans (mul_le_mul_right hvol_enn _)
      _ = ENNReal.ofReal
              (((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (N : ℝ) * (δ / M) ^ ((1 : ℝ) / (m : ℝ))) *
            ENNReal.ofReal (R ^ N / (N : ℝ)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hR_pos.le _),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
          have hpow : R ^ (N - 1) * R = R ^ N := by
            rw [← pow_succ, Nat.sub_add_cancel hN_pos]
          have hmul : R ^ (N - 1) * (((m : ℝ) + 1) * (2 * (m : ℝ) + 1) *
              (δ / M) ^ ((1 : ℝ) / (m : ℝ)) * R) =
              ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (δ / M) ^ ((1 : ℝ) / (m : ℝ)) * R ^ N := by
            linear_combination ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) *
              (δ / M) ^ ((1 : ℝ) / (m : ℝ)) * hpow
          rw [hmul]
          field_simp [hN_ne]

/-- **Multivariate small-value measure inequality on compact convex bodies (strict `< δ` form)**:
for $N \ge 1$, $m \ge 1$, a real polynomial $P$ of total degree at most $m$, a compact convex set
$V \subseteq \mathbb{R}^N$ containing $x_0$ with $|P(x_0)| \ge M > 0$, and a measurable subset
$E \subseteq V$ on which $|P| < \delta$ ($\delta > 0$),
$\mathrm{vol}(E) \le (m + 1)(2 m + 1) N (\delta / M)^{1 / m} \mathrm{vol}(V)$. -/
theorem volume_real_le_of_abs_eval_lt {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {P : MvPolynomial (Fin N) ℝ} (hdeg : P.totalDegree ≤ m)
    {V E : Set (EuclideanSpace ℝ (Fin N))} (hV_comp : IsCompact V) (hV_conv : Convex ℝ V)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ V)
    {M δ : ℝ} (hM_pos : 0 < M) (hM_le : M ≤ |eval x₀ P|) (hδ : 0 < δ)
    (hE_sub : E ⊆ V) (hE_meas : MeasurableSet E) (hE_lt : ∀ x ∈ E, |eval x P| < δ) :
    volume.real E ≤
      ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (N : ℝ) * (δ / M) ^ ((1 : ℝ) / (m : ℝ)) *
        volume.real V := by
  have hV_fin : volume V ≠ ⊤ := hV_comp.measure_lt_top.ne
  have hE_fin : volume E ≠ ⊤ := ne_top_of_le_ne_top hV_fin (measure_mono hE_sub)
  let C : ℝ := ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (N : ℝ) * (δ / M) ^ ((1 : ℝ) / (m : ℝ))
  have hC_nn : 0 ≤ C := by positivity
  have henn : volume E ≤ ENNReal.ofReal C * volume V := by
    rw [lintegral_indicator_radial hN hE_meas x₀,
      lintegral_indicator_radial hN hV_comp.measurableSet x₀,
      ← lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun u ↦
      radial_poly_slice_bound hN hm hdeg hV_comp hV_conv hx₀ hM_pos hM_le hδ hE_sub hE_lt u
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn measureReal_nonneg),
    ENNReal.ofReal_mul hC_nn, Measure.real, Measure.real,
    ENNReal.ofReal_toReal hE_fin, ENNReal.ofReal_toReal hV_fin]
  exact henn

/-- **Multivariate small-value measure inequality on compact convex bodies (`≤ δ` form)**:
for $N \ge 1$, $m \ge 1$, a real polynomial $P$ of total degree at most $m$, a compact convex set
$V \subseteq \mathbb{R}^N$ containing $x_0$ with $|P(x_0)| \ge M > 0$, and a measurable subset
$E \subseteq V$ on which $|P| \le \delta$ ($\delta > 0$),
$\mathrm{vol}(E) \le (m + 1)(2 m + 1) N (\delta / M)^{1 / m} \mathrm{vol}(V)$. -/
theorem volume_real_le_of_abs_eval_le {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {P : MvPolynomial (Fin N) ℝ} (hdeg : P.totalDegree ≤ m)
    {V E : Set (EuclideanSpace ℝ (Fin N))} (hV_comp : IsCompact V) (hV_conv : Convex ℝ V)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ V)
    {M δ : ℝ} (hM_pos : 0 < M) (hM_le : M ≤ |eval x₀ P|) (hδ : 0 < δ)
    (hE_sub : E ⊆ V) (hE_meas : MeasurableSet E) (hE_le : ∀ x ∈ E, |eval x P| ≤ δ) :
    volume.real E ≤
      ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (N : ℝ) * (δ / M) ^ ((1 : ℝ) / (m : ℝ)) *
        volume.real V := by
  have hcont : ContinuousAt
      (fun t : ℝ ↦ ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (N : ℝ) *
        (t / M) ^ ((1 : ℝ) / (m : ℝ)) * volume.real V) δ := by
    have hdiv : ContinuousAt (fun t : ℝ ↦ t / M) δ := continuousAt_id.div_const M
    have hrpow : ContinuousAt (fun t : ℝ ↦ (t / M) ^ ((1 : ℝ) / (m : ℝ))) δ :=
      ContinuousAt.rpow hdiv continuousAt_const (Or.inl (div_pos hδ hM_pos).ne')
    exact (continuousAt_const.mul hrpow).mul continuousAt_const
  have _ : Filter.NeBot (nhdsWithin δ (Set.Ioi δ)) := nhdsGT_neBot δ
  refine le_of_tendsto_of_tendsto (b := nhdsWithin δ (Set.Ioi δ)) tendsto_const_nhds
    (hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi δ)] with t ht
  exact volume_real_le_of_abs_eval_lt hN hm hdeg hV_comp hV_conv hx₀ hM_pos hM_le
    (hδ.trans ht) hE_sub hE_meas fun x hx ↦ (hE_le x hx).trans_lt ht

private lemma volume_real_toLp_image {N : ℕ} (s : Set (Fin N → ℝ)) :
    volume.real ((EuclideanSpace.equiv (Fin N) ℝ).symm '' s) = volume.real s := by
  have hpre : ((MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm : EuclideanSpace ℝ (Fin N) → Fin N → ℝ)
      ⁻¹' s = (EuclideanSpace.equiv (Fin N) ℝ).symm '' s := by
    ext y
    constructor
    · intro hy; exact ⟨y.ofLp, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  rw [← hpre, Measure.real, Measure.real,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).measure_preimage_equiv s]

/-- Coordinate-space (`Fin N → ℝ`) version of `MvPolynomial.volume_real_le_of_abs_eval_le`. -/
theorem volume_real_le_of_abs_eval_le_pi {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {P : MvPolynomial (Fin N) ℝ} (hdeg : P.totalDegree ≤ m)
    {V E : Set (Fin N → ℝ)} (hV_comp : IsCompact V) (hV_conv : Convex ℝ V)
    {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ V)
    {M δ : ℝ} (hM_pos : 0 < M) (hM_le : M ≤ |eval x₀ P|) (hδ : 0 < δ)
    (hE_sub : E ⊆ V) (hE_meas : MeasurableSet E) (hE_le : ∀ x ∈ E, |eval x P| ≤ δ) :
    volume.real E ≤
      ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (N : ℝ) * (δ / M) ^ ((1 : ℝ) / (m : ℝ)) *
        volume.real V := by
  let e := (EuclideanSpace.equiv (Fin N) ℝ).symm
  let Ve : Set (EuclideanSpace ℝ (Fin N)) := e '' V
  let Ee : Set (EuclideanSpace ℝ (Fin N)) := e '' E
  have hVe_comp : IsCompact Ve := hV_comp.image e.continuous
  have hVe_conv : Convex ℝ Ve := hV_conv.linear_image e.toLinearMap
  have hEe_sub : Ee ⊆ Ve := Set.image_mono hE_sub
  have hEe_meas : MeasurableSet Ee := by
    have heq : Ee = EuclideanSpace.equiv (Fin N) ℝ ⁻¹' E := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy; exact ⟨y.ofLp, hy, rfl⟩
    rw [heq]
    exact hE_meas.preimage (EuclideanSpace.equiv (Fin N) ℝ).continuous.measurable
  have hbound := volume_real_le_of_abs_eval_le hN hm hdeg hVe_comp hVe_conv
    (Set.mem_image_of_mem e hx₀) hM_pos (by simpa [e] using hM_le) hδ hEe_sub hEe_meas
    (by rintro _ ⟨x, hx, rfl⟩; simpa [e] using hE_le x hx)
  rwa [volume_real_toLp_image E, volume_real_toLp_image V] at hbound

/-- **Multivariate Remez inequality on compact convex bodies in `EuclideanSpace ℝ (Fin N)`**:
for $N \ge 1$, $m \ge 1$, a real polynomial $P$ of total degree at most $m$, a compact convex set
$V \subseteq \mathbb{R}^N$, and a measurable subset $E \subseteq V$ of positive measure with
$|P| \le \delta$ on $E$ ($\delta \ge 0$), every $x \in V$ satisfies
$|P(x)| \le (((m + 1)(2 m + 1) N \mathrm{vol}(V)) / \mathrm{vol}(E))^m \delta$. -/
theorem abs_eval_le_remez {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {P : MvPolynomial (Fin N) ℝ} (hdeg : P.totalDegree ≤ m)
    {V E : Set (EuclideanSpace ℝ (Fin N))} (hV_comp : IsCompact V) (hV_conv : Convex ℝ V)
    (hE_sub : E ⊆ V) (hE_meas : MeasurableSet E) (hE_pos : 0 < volume.real E)
    {δ : ℝ} (hδ : 0 ≤ δ) (hE_le : ∀ y ∈ E, |eval y P| ≤ δ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ V) :
    |eval x P| ≤
      (((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (N : ℝ) * volume.real V / volume.real E) ^ m * δ := by
  let K : ℝ := ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (N : ℝ) * volume.real V / volume.real E
  have hV_pos : 0 < volume.real V :=
    hE_pos.trans_le (measureReal_mono hE_sub hV_comp.measure_lt_top.ne)
  have hK_pos : 0 < K := by positivity
  by_cases hx0 : |eval x P| = 0
  · rw [hx0]; positivity
  have hM_pos : 0 < |eval x P| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx0)
  have hstep : ∀ ε : ℝ, 0 < ε → |eval x P| ≤ K ^ m * (δ + ε) := fun ε hε ↦ by
    have hδε : 0 < δ + ε := by linarith
    have hvol := volume_real_le_of_abs_eval_le hN hm hdeg hV_comp hV_conv hx hM_pos le_rfl hδε
      hE_sub hE_meas fun y hy ↦ (hE_le y hy).trans (by linarith)
    have hdiv : 1 ≤ K * ((δ + ε) / |eval x P|) ^ ((1 : ℝ) / (m : ℝ)) := by
      have h1 : volume.real E / volume.real E ≤
          (((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (N : ℝ) *
            ((δ + ε) / |eval x P|) ^ ((1 : ℝ) / (m : ℝ)) * volume.real V) / volume.real E :=
        div_le_div_of_nonneg_right hvol hE_pos.le
      rw [div_self hE_pos.ne'] at h1
      calc (1 : ℝ) ≤ _ := h1
        _ = K * ((δ + ε) / |eval x P|) ^ ((1 : ℝ) / (m : ℝ)) := by dsimp [K]; ring
    have hpow := pow_le_pow_left₀ zero_le_one hdiv m
    rw [one_pow, mul_pow, ← Real.rpow_natCast (((δ + ε) / |eval x P|) ^ ((1 : ℝ) / (m : ℝ))),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : (m : ℝ) ≠ 0),
      Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow hM_pos.le
    rw [one_mul, mul_assoc, div_mul_cancel₀ _ hM_pos.ne'] at hmul
    exact hmul
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε' : 0 < ε / K ^ m := div_pos hε (pow_pos hK_pos m)
  have hb := hstep (ε / K ^ m) hε'
  rwa [mul_add, mul_div_cancel₀ _ (pow_pos hK_pos m).ne'] at hb

/-- Coordinate-space (`Fin N → ℝ`) version of `MvPolynomial.abs_eval_le_remez`. -/
theorem abs_eval_le_remez_pi {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {P : MvPolynomial (Fin N) ℝ} (hdeg : P.totalDegree ≤ m)
    {V E : Set (Fin N → ℝ)} (hV_comp : IsCompact V) (hV_conv : Convex ℝ V)
    (hE_sub : E ⊆ V) (hE_meas : MeasurableSet E) (hE_pos : 0 < volume.real E)
    {δ : ℝ} (hδ : 0 ≤ δ) (hE_le : ∀ y ∈ E, |eval y P| ≤ δ)
    {x : Fin N → ℝ} (hx : x ∈ V) :
    |eval x P| ≤
      (((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (N : ℝ) * volume.real V / volume.real E) ^ m * δ := by
  let e := (EuclideanSpace.equiv (Fin N) ℝ).symm
  let Ve : Set (EuclideanSpace ℝ (Fin N)) := e '' V
  let Ee : Set (EuclideanSpace ℝ (Fin N)) := e '' E
  have hVe_comp : IsCompact Ve := hV_comp.image e.continuous
  have hVe_conv : Convex ℝ Ve := hV_conv.linear_image e.toLinearMap
  have hEe_sub : Ee ⊆ Ve := Set.image_mono hE_sub
  have hEe_meas : MeasurableSet Ee := by
    have heq : Ee = EuclideanSpace.equiv (Fin N) ℝ ⁻¹' E := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy; exact ⟨y.ofLp, hy, rfl⟩
    rw [heq]
    exact hE_meas.preimage (EuclideanSpace.equiv (Fin N) ℝ).continuous.measurable
  have hbound := abs_eval_le_remez hN hm hdeg hVe_comp hVe_conv hEe_sub hEe_meas
    (by rwa [volume_real_toLp_image E]) hδ (by rintro _ ⟨y, hy, rfl⟩; simpa [e] using hE_le y hy)
    (Set.mem_image_of_mem e hx)
  rwa [volume_real_toLp_image E, volume_real_toLp_image V] at hbound

/-- **Sublevel probability bound on compact convex bodies in `EuclideanSpace ℝ (Fin N)`**:
for $N \ge 1$, $m \ge 1$, a real polynomial $P$ of total degree at most $m$ not identically zero on
a compact convex set $K$ with $\mathrm{vol}(K) > 0$, and every $t > 0$,
$\mathrm{vol}(\{y \in K : |P(y)| \le t \|P\|_K\}) / \mathrm{vol}(K) \le
(m + 1)(2 m + 1) N t^{1 / m}$. -/
theorem volume_real_sublevel_div_le {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {P : MvPolynomial (Fin N) ℝ} (hdeg : P.totalDegree ≤ m)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_pos : 0 < volume.real K) (hP_ne : ∃ x ∈ K, eval x P ≠ 0) {t : ℝ} (ht : 0 < t) :
    volume.real
        {y ∈ K | |eval y P| ≤ t * sSup ((fun x : EuclideanSpace ℝ (Fin N) ↦ |eval x P|) '' K)} /
        volume.real K ≤
      ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (N : ℝ) * t ^ ((1 : ℝ) / (m : ℝ)) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ |eval x P|) :=
    (continuous_eval_euclidean P).abs
  obtain ⟨x₁, hx₁, hPx₁⟩ := hP_ne
  obtain ⟨x₀, hx₀, hx₀_max⟩ := hK_comp.exists_isMaxOn ⟨x₁, hx₁⟩ hcont.continuousOn
  let M : ℝ := sSup ((fun x : EuclideanSpace ℝ (Fin N) ↦ |eval x P|) '' K)
  have hM_eq : M = |eval x₀ P| := by
    refine le_antisymm ?_ (le_csSup (hK_comp.bddAbove_image hcont.continuousOn) ⟨x₀, hx₀, rfl⟩)
    exact csSup_le (Set.Nonempty.image _ ⟨x₁, hx₁⟩) (by rintro _ ⟨y, hy, rfl⟩; exact hx₀_max hy)
  have hM_pos : 0 < M := by
    rw [hM_eq]
    exact lt_of_lt_of_le (abs_pos.mpr hPx₁) (hx₀_max hx₁)
  let E : Set (EuclideanSpace ℝ (Fin N)) := {y ∈ K | |eval y P| ≤ t * M}
  have hE_meas : MeasurableSet E :=
    hK_comp.measurableSet.inter (isClosed_Iic.preimage hcont).measurableSet
  have hvol := volume_real_le_of_abs_eval_le hN hm hdeg hK_comp hK_conv hx₀ hM_pos hM_eq.le
    (mul_pos ht hM_pos) (fun (_ : EuclideanSpace ℝ (Fin N)) (hy : _ ∈ E) ↦ hy.1) hE_meas
    (fun (_ : EuclideanSpace ℝ (Fin N)) (hy : _ ∈ E) ↦ hy.2)
  rw [mul_div_cancel_right₀ t hM_pos.ne'] at hvol
  exact (div_le_iff₀ hK_pos).mpr hvol

/-- Coordinate-space (`Fin N → ℝ`) version of `MvPolynomial.volume_real_sublevel_div_le`. -/
theorem volume_real_sublevel_div_le_pi {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {P : MvPolynomial (Fin N) ℝ} (hdeg : P.totalDegree ≤ m)
    {K : Set (Fin N → ℝ)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_pos : 0 < volume.real K) (hP_ne : ∃ x ∈ K, eval x P ≠ 0) {t : ℝ} (ht : 0 < t) :
    volume.real {y ∈ K | |eval y P| ≤ t * sSup ((fun x : Fin N → ℝ ↦ |eval x P|) '' K)} /
        volume.real K ≤
      ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (N : ℝ) * t ^ ((1 : ℝ) / (m : ℝ)) := by
  have hcont : Continuous (fun x : Fin N → ℝ ↦ |eval x P|) := (continuous_eval_pi P).abs
  obtain ⟨x₁, hx₁, hPx₁⟩ := hP_ne
  obtain ⟨x₀, hx₀, hx₀_max⟩ := hK_comp.exists_isMaxOn ⟨x₁, hx₁⟩ hcont.continuousOn
  let M : ℝ := sSup ((fun x : Fin N → ℝ ↦ |eval x P|) '' K)
  have hM_eq : M = |eval x₀ P| := by
    refine le_antisymm ?_ (le_csSup (hK_comp.bddAbove_image hcont.continuousOn) ⟨x₀, hx₀, rfl⟩)
    exact csSup_le (Set.Nonempty.image _ ⟨x₁, hx₁⟩) (by rintro _ ⟨y, hy, rfl⟩; exact hx₀_max hy)
  have hM_pos : 0 < M := by
    rw [hM_eq]
    exact lt_of_lt_of_le (abs_pos.mpr hPx₁) (hx₀_max hx₁)
  let E : Set (Fin N → ℝ) := {y ∈ K | |eval y P| ≤ t * M}
  have hE_meas : MeasurableSet E :=
    hK_comp.measurableSet.inter (isClosed_Iic.preimage hcont).measurableSet
  have hvol := volume_real_le_of_abs_eval_le_pi hN hm hdeg hK_comp hK_conv hx₀ hM_pos hM_eq.le
    (mul_pos ht hM_pos) (fun (_ : Fin N → ℝ) (hy : _ ∈ E) ↦ hy.1) hE_meas
    (fun (_ : Fin N → ℝ) (hy : _ ∈ E) ↦ hy.2)
  rw [mul_div_cancel_right₀ t hM_pos.ne'] at hvol
  exact (div_le_iff₀ hK_pos).mpr hvol

end RadialSmallValue

end MvPolynomial

/-! ### Section 2: Parallelepiped Geometry and Volume Formula -/

namespace Matrix

section ParallelepipedVolume

/-- The affine image `(fun v ↦ a + B.mulVec v) '' [-1, 1]^N` is compact. -/
theorem isCompact_image_mulVec_unitCube {N : ℕ} (a : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ) :
    IsCompact ((fun v : Fin N → ℝ ↦ a + B.mulVec v) ''
      Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1) := by
  have hcube : IsCompact (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont : Continuous (fun v : Fin N → ℝ ↦ a + B.mulVec v) :=
    continuous_const.add (Matrix.mulVecLin B).continuous_of_finiteDimensional
  exact hcube.image hcont

/-- The affine image `(fun v ↦ a + B.mulVec v) '' [-1, 1]^N` is convex. -/
theorem convex_image_mulVec_unitCube {N : ℕ} (a : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ) :
    Convex ℝ ((fun v : Fin N → ℝ ↦ a + B.mulVec v) ''
      Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1) := by
  have hcube : Convex ℝ (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1) :=
    convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1
  have hlin : Convex ℝ (B.mulVecLin '' Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1) :=
    hcube.linear_image B.mulVecLin
  have himg : (fun v : Fin N → ℝ ↦ a + B.mulVec v) ''
        (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1) =
      (fun y : Fin N → ℝ ↦ a + y) ''
        (B.mulVecLin '' Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1) := by
    rw [← Set.image_comp]; rfl
  rw [himg]
  exact hlin.translate a

/-- The affine image `(fun v ↦ a + B.mulVec v) '' [-1, 1]^N` is Borel measurable. -/
theorem measurableSet_image_mulVec_unitCube {N : ℕ} (a : Fin N → ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) :
    MeasurableSet ((fun v : Fin N → ℝ ↦ a + B.mulVec v) ''
      Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1) :=
  (isCompact_image_mulVec_unitCube a B).measurableSet

/-- **Parallelepiped volume formula**: the Lebesgue volume of the affine parallelepiped
$K = \{a + B v : v \in [-1, 1]^N\}$ equals $2^N |\det B|$. -/
theorem volume_real_image_mulVec_unitCube {N : ℕ} (a : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ) :
    volume.real ((fun v : Fin N → ℝ ↦ a + B.mulVec v) ''
      Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1) = 2 ^ N * |B.det| := by
  let Q : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1
  have hQ_vol : volume Q = ENNReal.ofReal (2 ^ N) := by
    rw [volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  have himg : (fun v : Fin N → ℝ ↦ a + B.mulVec v) '' Q =
      (fun y : Fin N → ℝ ↦ a + y) '' (B.mulVecLin '' Q) := by
    rw [← Set.image_comp]; rfl
  have hdet : LinearMap.det B.mulVecLin = B.det := LinearMap.det_toLin' B
  have hvol_enn : volume ((fun v : Fin N → ℝ ↦ a + B.mulVec v) '' Q) =
      ENNReal.ofReal (2 ^ N * |B.det|) := by
    rw [himg, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
      hdet, hQ_vol, ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
  rw [Measure.real, hvol_enn, ENNReal.toReal_ofReal (by positivity)]

end ParallelepipedVolume

end Matrix

/-! ### Section 3: Nontrivial Two-Dimensional Positive and Negative Witnesses -/

section Witnesses

namespace MvPolynomial

/-- Positive 2D Remez/small-value witness on the unit square $[0, 1]^2$: for the linear polynomial
$P(X_0, X_1) = X_0$ on $[0, 1]^2$ with sublevel set $[0, 1/2] \times [0, 1]$ of measure $1/2$, the
multivariate Remez bound holds with $m = 1$, $N = 2$, $\delta = 1/2$, and $|P(1, 0)| = 1$. -/
theorem remez_fin_two_unitSquare_witness :
    let V : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1
    let E : Set (Fin 2 → ℝ) := {x ∈ V | x 0 ≤ 1 / 2}
    0 < volume.real E ∧ volume.real E = 1 / 2 ∧
      |eval (![1, 0] : Fin 2 → ℝ) (X 0 : MvPolynomial (Fin 2) ℝ)| = 1 ∧
      |eval (![1, 0] : Fin 2 → ℝ) (X 0 : MvPolynomial (Fin 2) ℝ)| ≤
        (((1 : ℝ) + 1) * (2 * (1 : ℝ) + 1) * (2 : ℝ) * volume.real V / volume.real E) ^ 1 *
          (1 / 2 : ℝ) := by
  intro V E
  have hV_comp : IsCompact V := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hV_conv : Convex ℝ V := convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1
  have hE_eq : E = Set.pi Set.univ ![Set.Icc (0 : ℝ) (1 / 2), Set.Icc (0 : ℝ) 1] := by
    ext x
    simp only [E, V, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h0l, _⟩, h1⟩, h0u⟩; exact ⟨⟨h0l, h0u⟩, h1⟩
    · rintro ⟨⟨h0l, h0u⟩, h1⟩; exact ⟨⟨⟨h0l, by linarith⟩, h1⟩, h0u⟩
  have hE_vol : volume.real E = 1 / 2 := by
    rw [hE_eq, Measure.real, volume_pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, mul_one, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hE_pos : 0 < volume.real E := by rw [hE_vol]; norm_num
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact MeasurableSet.univ_pi (Fin.forall_fin_two.mpr ⟨measurableSet_Icc, measurableSet_Icc⟩)
  have hdeg : (X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    rw [totalDegree_X]
  have h10_mem : (![1, 0] : Fin 2 → ℝ) ∈ V := by
    intro i _
    fin_cases i <;> simp
  have hremez := abs_eval_le_remez_pi (N := 2) (m := 1) (by omega) (by omega) hdeg hV_comp hV_conv
    (fun (_ : Fin 2 → ℝ) (hx : _ ∈ E) ↦ hx.1) hE_meas hE_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun y (hy : y ∈ E) ↦ by
      rw [eval_X, abs_of_nonneg (hy.1 0 (Set.mem_univ 0)).1]
      exact hy.2)
    h10_mem
  refine ⟨hE_pos, hE_vol, by simp, ?_⟩
  simpa using hremez

end MvPolynomial

namespace Matrix

/-- Negative/degenerate 2D witness: a singular $2 \times 2$ matrix maps $[-1, 1]^2$ to a
one-dimensional segment of Lebesgue measure $0$, matching `volume_real_image_mulVec_unitCube` with
$\det B = 0$. -/
theorem volume_real_image_mulVec_fin_two_singular_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    B.det = 0 ∧
      volume.real ((fun v : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ) + B.mulVec v) ''
        Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) = 0 := by
  intro B
  have hdet : B.det = 0 := by
    rw [Matrix.det_fin_two]
    simp [B]
  exact ⟨hdet, by rw [volume_real_image_mulVec_unitCube, hdet, abs_zero, mul_zero]⟩

end Matrix

end Witnesses
