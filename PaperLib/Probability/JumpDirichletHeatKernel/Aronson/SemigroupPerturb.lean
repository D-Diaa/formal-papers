module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.SemigroupResolvent

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bounded Symmetric Semigroup Perturbations via Dyson–Phillips

Dyson–Phillips series construction of bounded symmetric perturbations $T_t^V$ of a strongly
continuous symmetric contraction semigroup $T_t$ on a real Hilbert space, combining the resolvent
variational calculus and shifted Post–Widder inversion from `SemigroupResolvent` to prove
symmetry, contractivity, left and right Duhamel equations, and exact quadratic/bilinear form
identification $\mathcal{E}_{T^V}(u) = \mathcal{E}_T(u) - \langle u, V u \rangle$.

## Main declarations

* `ProbabilityTheory.continuousOn_duhamelIntegral`: continuity of Duhamel integrals on
  $[0, \infty)$.
* `ProbabilityTheory.dysonOp`, `ProbabilityTheory.perturbedOp`,
  `ProbabilityTheory.perturbedOp_add`, `ProbabilityTheory.continuousOn_perturbedOp`,
  `ProbabilityTheory.perturbedOp_duhamel_left`, `ProbabilityTheory.perturbedOp_duhamel_right`:
  Dyson–Phillips semigroup and both Duhamel identities.
* `ProbabilityTheory.opResolventCLM_perturbedOp_eq`,
  `ProbabilityTheory.opResolventCLM_perturbedOp_variational`: perturbed resolvent identity and
  variational characterization.
* `ProbabilityTheory.perturbedSemigroup`, `ProbabilityTheory.perturbedSemigroup_form_ident`:
  perturbed symmetric contraction semigroup $T^V$ and exact form domain and energy identification.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace ProbabilityTheory

section DysonPhillips

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma integrableOn_const_Ioc {E : Type*} [NormedAddCommGroup E] (a b : ℝ) (c : E) :
    IntegrableOn (fun _ : ℝ ↦ c) (Ioc a b) volume :=
  integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    (hC := eNorm_ne_top)

private lemma hasSum_pow_div_factorial_exp (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- Continuity of the Duhamel integral $t \mapsto \int_0^t T_{t-s} f(s)\,ds$ on $[0, \infty)$ for
every continuous $f : [0, \infty) \to H$. -/
lemma continuousOn_duhamelIntegral (T : SymmetricContractionSemigroup H) {f : ℝ → H}
    (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in Ioc 0 t, T.op (t - s) (f s)) (Ici 0) := by
  intro t₀ ht₀
  let R : ℝ := t₀ + 1
  have hcomp : IsCompact (Icc (0 : ℝ) R) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hf.mono fun s hs ↦ hs.1)
  let M' : ℝ := max M 0
  have hf_bdd : ∀ s ∈ Icc (0 : ℝ) R, ‖f s‖ ≤ M' :=
    fun s hs ↦ (hM s hs).trans (le_max_left M 0)
  have hint_t : ∀ t ∈ Icc (0 : ℝ) R,
      IntegrableOn (fun s ↦ T.op (t - s) (f s)) (Ioc 0 t) volume := fun t _ ↦ by
    have hc := T.continuousOn_op_comp (S := Icc 0 t)
      (continuous_const.sub continuous_id).continuousOn
      (fun s hs ↦ sub_nonneg.mpr hs.2) (hf.mono fun s hs ↦ hs.1)
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hdom_lim : Tendsto (fun t : ℝ ↦ ∫ s in Ioc 0 R, ‖T.op |t - t₀| (f s) - f s‖)
      (nhdsWithin t₀ (Ici 0)) (nhds 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ ∫ s in Ioc 0 R, ‖T.op |t - t₀| (f s) - f s‖)
        (nhdsWithin t₀ (Ici 0)) (nhds (∫ _ in Ioc 0 R, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (F := fun t s ↦ ‖T.op |t - t₀| (f s) - f s‖) (f := fun _ ↦ (0 : ℝ))
        (l := nhdsWithin t₀ (Ici 0)) (fun _ ↦ 2 * M') ?_ ?_
        (integrableOn_const_Ioc 0 R (2 * M')) ?_
      · refine Eventually.of_forall fun t ↦ ?_
        have hc : ContinuousOn (fun s ↦ ‖T.op |t - t₀| (f s) - f s‖) (Ioc 0 R) :=
          continuous_norm.comp_continuousOn
            (((T.op |t - t₀|).continuous.comp_continuousOn
              (hf.mono fun s (hs : s ∈ Ioc 0 R) ↦ le_of_lt hs.1)).sub
              (hf.mono fun s (hs : s ∈ Ioc 0 R) ↦ le_of_lt hs.1))
        exact hc.aestronglyMeasurable measurableSet_Ioc
      · refine Eventually.of_forall fun t ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖T.op |t - t₀| (f s) - f s‖
            ≤ ‖T.op |t - t₀| (f s)‖ + ‖f s‖ := norm_sub_le _ _
          _ ≤ ‖f s‖ + ‖f s‖ := add_le_add (T.norm_op_le (abs_nonneg _) _) le_rfl
          _ ≤ 2 * M' := by linarith [hf_bdd s ⟨le_of_lt hs.1, hs.2⟩]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
        have habs :
            Tendsto (fun t : ℝ ↦ |t - t₀|) (nhdsWithin t₀ (Ici 0))
              (nhdsWithin 0 (Ici 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall fun t ↦ mem_Ici.mpr (abs_nonneg _))
          have hc : Continuous (fun t : ℝ ↦ |t - t₀|) := by fun_prop
          simpa only [sub_self, abs_zero] using (hc.tendsto t₀).mono_left nhdsWithin_le_nhds
        have h1 := ((T.tendsto_zero (f s)).comp habs).sub (tendsto_const_nhds (x := f s))
        simpa only [Function.comp_def, sub_self, norm_zero] using h1.norm
    simpa only [integral_zero] using hlim
  have hlin_lim : Tendsto (fun t : ℝ ↦ |t - t₀| * M') (nhdsWithin t₀ (Ici 0)) (nhds 0) := by
    have hc : Continuous (fun t : ℝ ↦ |t - t₀| * M') := by fun_prop
    simpa only [sub_self, abs_zero, zero_mul] using (hc.tendsto t₀).mono_left nhdsWithin_le_nhds
  have hsum_lim : Tendsto (fun t : ℝ ↦
      (∫ s in Ioc 0 R, ‖T.op |t - t₀| (f s) - f s‖) + |t - t₀| * M')
      (nhdsWithin t₀ (Ici 0)) (nhds 0) := by
    simpa only [add_zero] using hdom_lim.add hlin_lim
  have hnorm_bound : ∀ t ∈ Icc (0 : ℝ) R,
      ‖(∫ s in Ioc 0 t, T.op (t - s) (f s)) - ∫ s in Ioc 0 t₀, T.op (t₀ - s) (f s)‖ ≤
        (∫ s in Ioc 0 R, ‖T.op |t - t₀| (f s) - f s‖) + |t - t₀| * M' := by
    intro t ht
    have hstep : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ R →
        ‖(∫ s in Ioc 0 b, T.op (b - s) (f s)) - ∫ s in Ioc 0 a, T.op (a - s) (f s)‖ ≤
          (∫ s in Ioc 0 R, ‖T.op (b - a) (f s) - f s‖) + (b - a) * M' := by
      intro a b ha hab hbR
      have haR : a ∈ Icc 0 R := ⟨ha, hab.trans hbR⟩
      have hb_mem : b ∈ Icc 0 R := ⟨ha.trans hab, hbR⟩
      have hunion : Ioc 0 b = Ioc 0 a ∪ Ioc a b := (Ioc_union_Ioc_eq_Ioc ha hab).symm
      have hdisj : Disjoint (Ioc 0 a) (Ioc a b) := Ioc_disjoint_Ioc_of_le le_rfl
      have hsplit : (∫ s in Ioc 0 b, T.op (b - s) (f s)) =
          (∫ s in Ioc 0 a, T.op (b - s) (f s)) + ∫ s in Ioc a b, T.op (b - s) (f s) := by
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc
          ((hint_t b hb_mem).mono_set (Ioc_subset_Ioc_right hab))
          ((hint_t b hb_mem).mono_set (Ioc_subset_Ioc_left ha))]
      rw [hsplit, add_sub_right_comm, ← integral_sub
        ((hint_t b hb_mem).mono_set (Ioc_subset_Ioc_right hab)) (hint_t a haR)]
      have h1 : ‖∫ s in Ioc 0 a, (T.op (b - s) (f s) - T.op (a - s) (f s))‖ ≤
          ∫ s in Ioc 0 R, ‖T.op (b - a) (f s) - f s‖ := by
        have hi_R : IntegrableOn (fun s ↦ ‖T.op (b - a) (f s) - f s‖) (Ioc 0 R) volume := by
          have hc : ContinuousOn (fun s ↦ ‖T.op (b - a) (f s) - f s‖) (Icc 0 R) :=
            continuous_norm.comp_continuousOn
              (((T.op (b - a)).continuous.comp_continuousOn
                (hf.mono fun s (hs : s ∈ Icc 0 R) ↦ hs.1)).sub
                (hf.mono fun s (hs : s ∈ Icc 0 R) ↦ hs.1))
          exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
        calc ‖∫ s in Ioc 0 a, (T.op (b - s) (f s) - T.op (a - s) (f s))‖
            ≤ ∫ s in Ioc 0 a, ‖T.op (b - s) (f s) - T.op (a - s) (f s)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ s in Ioc 0 a, ‖T.op (b - a) (f s) - f s‖ := by
              refine setIntegral_mono_on
                (((hint_t b hb_mem).mono_set (Ioc_subset_Ioc_right hab)).sub
                  (hint_t a haR)).norm
                (hi_R.mono_set (Ioc_subset_Ioc_right (hab.trans hbR)))
                measurableSet_Ioc fun s hs ↦ ?_
              have hrew : T.op (b - s) (f s) - T.op (a - s) (f s) =
                  T.op (a - s) (T.op (b - a) (f s) - f s) := by
                rw [map_sub, ← T.op_add_apply (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hab),
                  show a - s + (b - a) = b - s by ring]
              rw [hrew]
              exact T.norm_op_le (sub_nonneg.mpr hs.2) _
          _ ≤ ∫ s in Ioc 0 R, ‖T.op (b - a) (f s) - f s‖ :=
              setIntegral_mono_set hi_R (ae_of_all _ fun _ ↦ norm_nonneg _)
                (Eventually.of_forall (Ioc_subset_Ioc_right (hab.trans hbR)))
      have h2 : ‖∫ s in Ioc a b, T.op (b - s) (f s)‖ ≤ (b - a) * M' := by
        calc ‖∫ s in Ioc a b, T.op (b - s) (f s)‖
            ≤ ∫ s in Ioc a b, ‖T.op (b - s) (f s)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Ioc a b, M' := by
              refine setIntegral_mono_on
                ((hint_t b hb_mem).mono_set (Ioc_subset_Ioc_left ha)).norm
                (integrableOn_const_Ioc a b M') measurableSet_Ioc fun s hs ↦
                (T.norm_op_le (sub_nonneg.mpr hs.2) _).trans
                  (hf_bdd s ⟨ha.trans (le_of_lt hs.1), hs.2.trans hbR⟩)
          _ = (b - a) * M' := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    rcases le_total t₀ t with hle | hle
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using hstep (mem_Ici.mp ht₀) hle ht.2
    · rw [norm_sub_rev]
      simpa only [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] using
        hstep ht.1 hle (by linarith : t₀ ≤ R)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_lim
  have hlt_R : Iio R ∈ nhds t₀ := Iio_mem_nhds (by linarith : t₀ < R)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt_R] with t ht0 htR
  exact hnorm_bound t ⟨mem_Ici.mp ht0, le_of_lt htR⟩

/-- Recursive Dyson–Phillips series terms applied to $u \in H$ at time $t \in \mathbb{R}$. -/
noncomputable def dysonApply (T : SymmetricContractionSemigroup H) (V : H →L[ℝ] H) :
    ℕ → ℝ → H → H
  | 0, t, u => T.op (max t 0) u
  | n + 1, t, u => ∫ s in Ioc 0 (max t 0), T.op (max t 0 - s) (V (dysonApply T V n s u))

/-- Simultaneous linearity, factorial norm bound, and strong continuity of `dysonApply`. -/
lemma dysonApply_spec (T : SymmetricContractionSemigroup H) (V : H →L[ℝ] H) (n : ℕ) :
    (∀ t u v, dysonApply T V n t (u + v) = dysonApply T V n t u + dysonApply T V n t v) ∧
    (∀ t (c : ℝ) u, dysonApply T V n t (c • u) = c • dysonApply T V n t u) ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ u,
      ‖dysonApply T V n t u‖ ≤ (‖V‖ * t) ^ n / (n.factorial : ℝ) * ‖u‖) ∧
    (∀ u, ContinuousOn (fun t ↦ dysonApply T V n t u) (Ici 0)) := by
  induction n with
  | zero =>
    refine ⟨fun t u v ↦ map_add _ u v, fun t c u ↦ map_smul _ c u, fun ht u ↦ ?_,
      fun u ↦ ?_⟩
    · simp only [dysonApply, max_eq_left ht, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        one_mul]
      exact T.norm_op_le ht u
    · refine (T.continuousOn_orbit u).congr fun t ht ↦ ?_
      simp only [dysonApply, max_eq_left (mem_Ici.mp ht)]
  | succ n ih =>
    rcases ih with ⟨hadd, hsmul, hnorm, hcont⟩
    have hint_n : ∀ {t : ℝ}, 0 ≤ t → ∀ u,
        IntegrableOn (fun s ↦ T.op (t - s) (V (dysonApply T V n s u))) (Ioc 0 t) volume := by
      intro t ht u
      have hc := T.continuousOn_op_comp (S := Icc 0 t)
        (continuous_const.sub continuous_id).continuousOn
        (fun s hs ↦ sub_nonneg.mpr hs.2)
        (V.continuous.comp_continuousOn ((hcont u).mono fun s hs ↦ hs.1))
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t u v
      simp only [dysonApply, hadd, map_add]
      exact integral_add (hint_n (le_max_right t 0) u) (hint_n (le_max_right t 0) v)
    · intro t c u
      simp only [dysonApply, hsmul, map_smul, integral_smul]
    · intro t ht u
      simp only [dysonApply, max_eq_left ht]
      have hpow_int : IntegrableOn (fun s : ℝ ↦ s ^ n) (Ioc 0 t) volume :=
        ((continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      calc ‖∫ s in Ioc 0 t, T.op (t - s) (V (dysonApply T V n s u))‖
          ≤ ∫ s in Ioc 0 t, ‖T.op (t - s) (V (dysonApply T V n s u))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioc 0 t, (‖V‖ ^ (n + 1) / (n.factorial : ℝ) * ‖u‖) * s ^ n := by
            refine setIntegral_mono_on (hint_n ht u).norm (hpow_int.const_mul _)
              measurableSet_Ioc fun s hs ↦ ?_
            calc ‖T.op (t - s) (V (dysonApply T V n s u))‖
                ≤ ‖V (dysonApply T V n s u)‖ := T.norm_op_le (sub_nonneg.mpr hs.2) _
              _ ≤ ‖V‖ * ‖dysonApply T V n s u‖ := V.le_opNorm _
              _ ≤ ‖V‖ * ((‖V‖ * s) ^ n / (n.factorial : ℝ) * ‖u‖) :=
                  mul_le_mul_of_nonneg_left (hnorm (le_of_lt hs.1) u) (norm_nonneg V)
              _ = (‖V‖ ^ (n + 1) / (n.factorial : ℝ) * ‖u‖) * s ^ n := by
                  rw [mul_pow, pow_succ]; ring
        _ = (‖V‖ ^ (n + 1) / (n.factorial : ℝ) * ‖u‖) *
              (t ^ (n + 1) / ((n : ℝ) + 1)) := by
            rw [integral_const_mul, ← intervalIntegral.integral_of_le ht, integral_pow,
              zero_pow (Nat.succ_ne_zero n), sub_zero]
        _ = (‖V‖ * t) ^ (n + 1) / ((n + 1).factorial : ℝ) * ‖u‖ := by
            rw [mul_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
            have h2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            field_simp [h1, h2]
    · intro u
      have hVcont : ContinuousOn (fun s ↦ V (dysonApply T V n s u)) (Ici 0) :=
        V.continuous.comp_continuousOn (hcont u)
      refine (continuousOn_duhamelIntegral T hVcont).congr fun t ht ↦ ?_
      simp only [dysonApply, max_eq_left (mem_Ici.mp ht)]

/-- Bounded linear Dyson–Phillips $n$-th term $D_n(t) \in \mathcal{B}(H)$. -/
noncomputable def dysonOp (T : SymmetricContractionSemigroup H) (V : H →L[ℝ] H)
    (n : ℕ) (t : ℝ) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := dysonApply T V n t
      map_add' := (dysonApply_spec T V n).1 t
      map_smul' := (dysonApply_spec T V n).2.1 t }
    ((‖V‖ * max t 0) ^ n / (n.factorial : ℝ)) fun u ↦ by
      have h := (dysonApply_spec T V n).2.2.1 (le_max_right t 0) u
      have heq : dysonApply T V n (max t 0) u = dysonApply T V n t u := by
        cases n with
        | zero => simp [dysonApply]
        | succ m => simp [dysonApply]
      rwa [heq] at h

/-- Evaluation of `dysonOp` on $u \in H$. -/
lemma dysonOp_apply (T : SymmetricContractionSemigroup H) (V : H →L[ℝ] H) (n : ℕ) (t : ℝ)
    (u : H) : dysonOp T V n t u = dysonApply T V n t u := rfl

/-- Operator norm bound $\|D_n(t)\| \le (\|V\| t)^n / n!$ for $t \ge 0$. -/
lemma norm_dysonOp_le (T : SymmetricContractionSemigroup H) (V : H →L[ℝ] H) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖dysonOp T V n t‖ ≤ (‖V‖ * t) ^ n / (n.factorial : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  exact (dysonApply_spec T V n).2.2.1 ht u

/-- Evaluation of $D_n(0)$: $D_0(0) = I$ and $D_{n+1}(0) = 0$. -/
lemma dysonOp_zero (T : SymmetricContractionSemigroup H) (V : H →L[ℝ] H) (n : ℕ) :
    dysonOp T V n 0 = if n = 0 then ContinuousLinearMap.id ℝ H else 0 := by
  cases n with
  | zero =>
    ext u; simp [dysonOp_apply, dysonApply, T.op_zero_apply]
  | succ m =>
    ext u; simp [dysonOp_apply, dysonApply]

/-- Convolution (Chapman–Kolmogorov) identity for Dyson–Phillips terms:
$D_n(s + t) = \sum_{k=0}^n D_k(s) \circ D_{n-k}(t)$ for all $s, t \ge 0$. -/
lemma dysonOp_add (T : SymmetricContractionSemigroup H) (V : H →L[ℝ] H) (n : ℕ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dysonOp T V n (s + t) =
      ∑ k ∈ Finset.range (n + 1), (dysonOp T V k s).comp (dysonOp T V (n - k) t) := by
  induction n generalizing s t with
  | zero =>
    ext u
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
      ContinuousLinearMap.comp_apply, dysonOp_apply, dysonApply,
      max_eq_left (add_nonneg hs ht), max_eq_left hs, max_eq_left ht]
    exact T.op_add_apply hs ht u
  | succ n ih =>
    ext u
    rw [sum_apply, Finset.sum_range_succ']
    simp only [Nat.sub_zero, ContinuousLinearMap.comp_apply, dysonOp_apply,
      dysonApply, max_eq_left (add_nonneg hs ht), max_eq_left hs, max_eq_left ht]
    have hint : IntegrableOn
        (fun r ↦ T.op (s + t - r) (V (dysonApply T V n r u))) (Ioc 0 (s + t)) volume := by
      have hc := T.continuousOn_op_comp (S := Icc 0 (s + t))
        (continuous_const.sub continuous_id).continuousOn
        (fun r hr ↦ sub_nonneg.mpr hr.2)
        (V.continuous.comp_continuousOn
          (((dysonApply_spec T V n).2.2.2 u).mono fun r hr ↦ hr.1))
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hunion : Ioc 0 (s + t) = Ioc 0 t ∪ Ioc t (s + t) :=
      (Ioc_union_Ioc_eq_Ioc ht (by linarith)).symm
    have hdisj : Disjoint (Ioc 0 t) (Ioc t (s + t)) := Ioc_disjoint_Ioc_of_le le_rfl
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (hint.mono_set (Ioc_subset_Ioc_right (by linarith)))
      (hint.mono_set (Ioc_subset_Ioc_left ht))]
    have hfirst : (∫ r in Ioc 0 t, T.op (s + t - r) (V (dysonApply T V n r u))) =
        T.op s (∫ r in Ioc 0 t, T.op (t - r) (V (dysonApply T V n r u))) := by
      have hint_t : IntegrableOn
          (fun r ↦ T.op (t - r) (V (dysonApply T V n r u))) (Ioc 0 t) volume := by
        have hc := T.continuousOn_op_comp (S := Icc 0 t)
          (continuous_const.sub continuous_id).continuousOn
          (fun r hr ↦ sub_nonneg.mpr hr.2)
          (V.continuous.comp_continuousOn
            (((dysonApply_spec T V n).2.2.2 u).mono fun r hr ↦ hr.1))
        exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      rw [← (T.op s).integral_comp_comm hint_t]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [← T.op_add_apply hs (sub_nonneg.mpr hr.2), show s + (t - r) = s + t - r by ring]
    have hsecond : (∫ r in Ioc t (s + t), T.op (s + t - r) (V (dysonApply T V n r u))) =
        ∑ k ∈ Finset.range (n + 1),
          ∫ τ in Ioc 0 s,
            T.op (s - τ) (V (dysonApply T V k τ (dysonApply T V (n - k) t u))) := by
      have hshift : (∫ r in Ioc t (s + t), T.op (s + t - r) (V (dysonApply T V n r u))) =
          ∫ τ in Ioc 0 s, T.op (s - τ) (V (dysonApply T V n (τ + t) u)) := by
        let G : ℝ → H := fun τ ↦ T.op (s - τ) (V (dysonApply T V n (τ + t) u))
        have hpt :
            (Ioc t (s + t)).indicator (fun r ↦ T.op (s + t - r) (V (dysonApply T V n r u))) =
              fun r ↦ (Ioc 0 s).indicator G (r - t) := by
          ext r
          by_cases hr : r ∈ Ioc t (s + t)
          · have hsub : r - t ∈ Ioc 0 s := ⟨sub_pos.mpr hr.1, by linarith [hr.2]⟩
            simp only [Set.indicator_of_mem hr, Set.indicator_of_mem hsub, G, sub_add_cancel,
              show s - (r - t) = s + t - r by ring]
          · have hsub : r - t ∉ Ioc 0 s :=
              fun h ↦ hr ⟨by linarith [h.1], by linarith [h.2]⟩
            simp only [Set.indicator_of_notMem hr, Set.indicator_of_notMem hsub]
        rw [← integral_indicator measurableSet_Ioc, hpt,
          integral_sub_right_eq_self (fun τ ↦ (Ioc 0 s).indicator G τ) t,
          integral_indicator measurableSet_Ioc]
      rw [hshift]
      have hpt_ih : ∀ τ ∈ Ioc 0 s,
          T.op (s - τ) (V (dysonApply T V n (τ + t) u)) =
            ∑ k ∈ Finset.range (n + 1),
              T.op (s - τ) (V (dysonApply T V k τ (dysonApply T V (n - k) t u))) := by
        intro τ hτ
        have hih := congrFun (congrArg DFunLike.coe (ih (le_of_lt hτ.1) ht)) u
        rw [dysonOp_apply, sum_apply] at hih
        rw [hih, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ rfl
      rw [setIntegral_congr_fun measurableSet_Ioc hpt_ih, integral_finsetSum]
      intro k _
      have hc := T.continuousOn_op_comp (S := Icc 0 s)
        (continuous_const.sub continuous_id).continuousOn
        (fun τ hτ ↦ sub_nonneg.mpr hτ.2)
        (V.continuous.comp_continuousOn
          (((dysonApply_spec T V k).2.2.2 (dysonApply T V (n - k) t u)).mono
            fun τ hτ ↦ hτ.1))
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [hfirst, hsecond, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.succ_sub_succ_eq_sub]

/-- Dyson–Phillips perturbed operator family
$T_t^V = \sum_{n=0}^\infty D_n(t) \in \mathcal{B}(H)$. -/
noncomputable def perturbedOp (T : SymmetricContractionSemigroup H) (V : H →L[ℝ] H) (t : ℝ) :
    H →L[ℝ] H :=
  ∑' n : ℕ, dysonOp T V n t

/-- Absolute summability of the Dyson–Phillips operator series. -/
lemma summable_norm_dysonOp (T : SymmetricContractionSemigroup H) (V : H →L[ℝ] H) (t : ℝ) :
    Summable fun n : ℕ ↦ ‖dysonOp T V n t‖ := by
  have hexp := (hasSum_pow_div_factorial_exp (‖V‖ * max t 0)).summable
  refine hexp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have h1 := norm_dysonOp_le T V n (le_max_right t 0)
  have heq : dysonOp T V n (max t 0) = dysonOp T V n t := by
    ext u; cases n <;> simp [dysonOp_apply, dysonApply]
  rwa [heq] at h1

/-- Evaluation of `perturbedOp` as a norm-convergent series in $H$. -/
lemma perturbedOp_apply (T : SymmetricContractionSemigroup H) (V : H →L[ℝ] H) (t : ℝ)
    (u : H) : perturbedOp T V t u = ∑' n : ℕ, dysonOp T V n t u := by
  have hsum := (summable_norm_dysonOp T V t).of_norm
  let ev : (H →L[ℝ] H) →L[ℝ] H := ContinuousLinearMap.apply ℝ H u
  exact ev.map_tsum hsum

/-- Exponential operator-norm bound $\|T_t^V\| \le e^{\|V\| t}$ for $t \ge 0$. -/
lemma norm_perturbedOp_le (T : SymmetricContractionSemigroup H) (V : H →L[ℝ] H)
    {t : ℝ} (ht : 0 ≤ t) : ‖perturbedOp T V t‖ ≤ Real.exp (‖V‖ * t) := by
  have hsum := summable_norm_dysonOp T V t
  have hexp := hasSum_pow_div_factorial_exp (‖V‖ * t)
  calc ‖perturbedOp T V t‖
      ≤ ∑' n : ℕ, ‖dysonOp T V n t‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, (‖V‖ * t) ^ n / (n.factorial : ℝ) :=
        hsum.tsum_le_tsum (fun n ↦ norm_dysonOp_le T V n ht) hexp.summable
    _ = Real.exp (‖V‖ * t) := hexp.tsum_eq

/-- Identity at $t = 0$: $T_0^V = I$. -/
lemma perturbedOp_zero (T : SymmetricContractionSemigroup H) (V : H →L[ℝ] H) :
    perturbedOp T V 0 = ContinuousLinearMap.id ℝ H := by
  dsimp only [perturbedOp]
  rw [tsum_eq_single 0 fun n hn ↦ by simp [dysonOp_zero, hn]]
  simp [dysonOp_zero]

/-- Semigroup law $T_{s+t}^V = T_s^V \circ T_t^V$ for $s, t \ge 0$. -/
theorem perturbedOp_add (T : SymmetricContractionSemigroup H) (V : H →L[ℝ] H)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    perturbedOp T V (s + t) = (perturbedOp T V s).comp (perturbedOp T V t) := by
  change ∑' n : ℕ, dysonOp T V n (s + t) =
    (∑' n : ℕ, dysonOp T V n s) * (∑' n : ℕ, dysonOp T V n t)
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (summable_norm_dysonOp T V s) (summable_norm_dysonOp T V t)]
  refine tsum_congr fun n ↦ dysonOp_add T V n hs ht

/-- Strong continuity of $t \mapsto T_t^V u$ on $[0, \infty)$. -/
theorem continuousOn_perturbedOp (T : SymmetricContractionSemigroup H) (V : H →L[ℝ] H)
    (u : H) : ContinuousOn (fun t ↦ perturbedOp T V t u) (Ici 0) := by
  intro t₀ ht₀
  let R : ℝ := t₀ + 1
  have hunif : TendstoUniformlyOn
      (fun N t ↦ ∑ n ∈ Finset.range N, dysonOp T V n t u)
      (fun t ↦ perturbedOp T V t u) atTop (Icc 0 R) := by
    have hM : Summable fun n : ℕ ↦ (‖V‖ * R) ^ n / (n.factorial : ℝ) * ‖u‖ :=
      (hasSum_pow_div_factorial_exp (‖V‖ * R)).summable.mul_right ‖u‖
    have h1 := tendstoUniformlyOn_tsum_nat hM (s := Icc 0 R)
      (f := fun n t ↦ dysonOp T V n t u) fun n t ht ↦ by
        calc ‖dysonOp T V n t u‖
            ≤ (‖V‖ * t) ^ n / (n.factorial : ℝ) * ‖u‖ :=
              (dysonApply_spec T V n).2.2.1 ht.1 u
          _ ≤ (‖V‖ * R) ^ n / (n.factorial : ℝ) * ‖u‖ :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (pow_le_pow_left₀ (mul_nonneg (norm_nonneg V) ht.1)
                    (mul_le_mul_of_nonneg_left ht.2 (norm_nonneg V)) n)
                  (Nat.cast_nonneg _))
                (norm_nonneg u)
    refine h1.congr_right fun t _ ↦ (perturbedOp_apply T V t u).symm
  have hcont_N : ∀ N : ℕ,
      ContinuousOn (fun t ↦ ∑ n ∈ Finset.range N, dysonOp T V n t u) (Icc 0 R) := by
    intro N
    induction N with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty] using continuousOn_const
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (((dysonApply_spec T V N).2.2.2 u).mono fun t ht ↦ ht.1)
  have hcont_Icc : ContinuousOn (fun t ↦ perturbedOp T V t u) (Icc 0 R) :=
    hunif.continuousOn (Eventually.of_forall hcont_N).frequently
  have hmem : Icc 0 R ∈ nhdsWithin t₀ (Ici 0) :=
    inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds (by linarith : t₀ < R))
  exact (hcont_Icc t₀ ⟨mem_Ici.mp ht₀, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Left Duhamel equation $T_t^V u = T_t u + \int_0^t T_{t-s} V T_s^V u\,ds$ for $t \ge 0$. -/
theorem perturbedOp_duhamel_left (T : SymmetricContractionSemigroup H) (V : H →L[ℝ] H)
    {t : ℝ} (ht : 0 ≤ t) (u : H) :
    perturbedOp T V t u =
      T.op t u + ∫ s in Ioc 0 t, T.op (t - s) (V (perturbedOp T V s u)) := by
  let F : ℕ → ℝ → H := fun n s ↦ T.op (t - s) (V (dysonOp T V n s u))
  have hF_int : ∀ n, IntegrableOn (F n) (Ioc 0 t) volume := fun n ↦ by
    have hc := T.continuousOn_op_comp (S := Icc 0 t)
      (continuous_const.sub continuous_id).continuousOn
      (fun s hs ↦ sub_nonneg.mpr hs.2)
      (V.continuous.comp_continuousOn
        (((dysonApply_spec T V n).2.2.2 u).mono fun s hs ↦ hs.1))
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hF_sum : Summable fun n ↦ ∫ s in Ioc 0 t, ‖F n s‖ := by
    have hM : Summable fun n : ℕ ↦
        (‖V‖ * t) ^ (n + 1) / ((n + 1).factorial : ℝ) * ‖u‖ := by
      have h1 := ((hasSum_pow_div_factorial_exp (‖V‖ * t)).summable.mul_right ‖u‖)
      exact h1.comp_injective Nat.succ_injective
    refine hM.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hpow_int : IntegrableOn (fun s : ℝ ↦ s ^ n) (Ioc 0 t) volume :=
      ((continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    calc ∫ s in Ioc 0 t, ‖F n s‖
        ≤ ∫ s in Ioc 0 t, (‖V‖ ^ (n + 1) / (n.factorial : ℝ) * ‖u‖) * s ^ n := by
          refine setIntegral_mono_on (hF_int n).norm (hpow_int.const_mul _)
            measurableSet_Ioc fun s hs ↦ ?_
          calc ‖T.op (t - s) (V (dysonOp T V n s u))‖
              ≤ ‖V (dysonOp T V n s u)‖ := T.norm_op_le (sub_nonneg.mpr hs.2) _
            _ ≤ ‖V‖ * ‖dysonOp T V n s u‖ := V.le_opNorm _
            _ ≤ ‖V‖ * ((‖V‖ * s) ^ n / (n.factorial : ℝ) * ‖u‖) :=
                mul_le_mul_of_nonneg_left ((dysonApply_spec T V n).2.2.1 (le_of_lt hs.1) u)
                  (norm_nonneg V)
            _ = (‖V‖ ^ (n + 1) / (n.factorial : ℝ) * ‖u‖) * s ^ n := by
                rw [mul_pow, pow_succ]; ring
      _ = (‖V‖ * t) ^ (n + 1) / ((n + 1).factorial : ℝ) * ‖u‖ := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le ht, integral_pow,
            zero_pow (Nat.succ_ne_zero n), sub_zero, mul_pow, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one]
          have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          field_simp [h1, h2]
  have hhasSum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpt : ∀ s ∈ Ioc 0 t,
      T.op (t - s) (V (perturbedOp T V s u)) = ∑' n : ℕ, F n s := by
    intro s _
    have hsum_u : Summable fun n ↦ dysonOp T V n s u :=
      ((summable_norm_dysonOp T V s).mul_right ‖u‖).of_norm_bounded
        fun n ↦ (dysonOp T V n s).le_opNorm u
    rw [perturbedOp_apply]
    exact ((T.op (t - s)).comp V).map_tsum hsum_u
  rw [setIntegral_congr_fun measurableSet_Ioc hpt, ← hhasSum.tsum_eq]
  have hsum_t : Summable fun n ↦ dysonOp T V n t u :=
    ((summable_norm_dysonOp T V t).mul_right ‖u‖).of_norm_bounded
      fun n ↦ (dysonOp T V n t).le_opNorm u
  rw [perturbedOp_apply, hsum_t.tsum_eq_zero_add]
  congr 1
  · simp [dysonOp_apply, dysonApply, max_eq_left ht]
  · refine tsum_congr fun n ↦ ?_
    simp only [dysonOp_apply, dysonApply, max_eq_left ht, F]

/-- Resolvent perturbation identity $R_\lambda^V u = R_\lambda^T (u + V R_\lambda^V u)$ for
$\lambda > \|V\|$. -/
theorem opResolventCLM_perturbedOp_eq (T : SymmetricContractionSemigroup H) (V : H →L[ℝ] H)
    {lam : ℝ} (hlam : ‖V‖ < lam) (u : H) :
    opResolventCLM (U := perturbedOp T V) hlam (norm_perturbedOp_le T V)
      (continuousOn_perturbedOp T V) u =
      T.resolvent lam (u + V (opResolventCLM (U := perturbedOp T V) hlam
        (norm_perturbedOp_le T V) (continuousOn_perturbedOp T V) u)) := by
  have hlam0 : 0 < lam := (norm_nonneg V).trans_lt hlam
  let R := opResolventCLM (U := perturbedOp T V) hlam (norm_perturbedOp_le T V)
    (continuousOn_perturbedOp T V)
  have hgap : 0 < lam - ‖V‖ := sub_pos.mpr hlam
  have hpt : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-lam * t) • perturbedOp T V t u =
      Real.exp (-lam * t) • T.op t u +
        ∫ s in Ioc 0 t, Real.exp (-lam * t) • T.op (t - s) (V (perturbedOp T V s u)) := by
    intro t ht
    rw [perturbedOp_duhamel_left T V (le_of_lt ht) u, smul_add, integral_smul]
  have hint_T : IntegrableOn (fun t ↦ Real.exp (-lam * t) • T.op t u) (Ioi 0) volume :=
    T.integrableOn_exp_smul_op hlam0 u
  have hint_U :
      IntegrableOn (fun t ↦ Real.exp (-lam * t) • perturbedOp T V t u) (Ioi 0) volume := by
    simpa only [pow_zero, one_mul] using
      integrableOn_pow_exp_smul_op hlam (norm_perturbedOp_le T V)
        (continuousOn_perturbedOp T V) 0 u
  have hint_duhamel : IntegrableOn
      (fun t ↦ ∫ s in Ioc 0 t, Real.exp (-lam * t) • T.op (t - s) (V (perturbedOp T V s u)))
      (Ioi 0) volume := by
    refine IntegrableOn.congr_fun (hint_U.sub hint_T) (fun t ht ↦ ?_) measurableSet_Ioi
    exact (eq_sub_of_add_eq' (hpt t ht).symm).symm
  have hstep1 : R u = T.resolvent lam u +
      ∫ t in Ioi (0 : ℝ),
        ∫ s in Ioc 0 t, Real.exp (-lam * t) • T.op (t - s) (V (perturbedOp T V s u)) := by
    rw [opResolventCLM_apply, setIntegral_congr_fun measurableSet_Ioi hpt,
      integral_add hint_T hint_duhamel]
    rfl
  let F : ℝ → ℝ → H := fun r s ↦
    Real.exp (-lam * (r + s)) • T.op r (V (perturbedOp T V s u))
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
    have hscal : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-lam * (p.1 + p.2))) := by fun_prop
    have hVcont : ContinuousOn (fun s ↦ V (perturbedOp T V s u)) (Ici 0) :=
      V.continuous.comp_continuousOn (continuousOn_perturbedOp T V u)
    have hop : ContinuousOn (fun p : ℝ × ℝ ↦ T.op p.1 (V (perturbedOp T V p.2 u)))
        (Ici 0 ×ˢ Ici 0) := by
      intro p₀ hp₀
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hVcont p₀.2 hp₀.2)
        (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (T.continuousOn_orbit (V (perturbedOp T V p₀.2 u)) p₀.1 hp₀.1) (ε / 2) (half_pos hε)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hdist ↦ ?_⟩
      rw [Prod.dist_eq] at hdist
      have hd1 : dist p.1 p₀.1 < δ₂ :=
        (le_max_left _ _).trans_lt (hdist.trans_le (min_le_right _ _))
      have hd2 : dist p.2 p₀.2 < δ₁ :=
        (le_max_right _ _).trans_lt (hdist.trans_le (min_le_left _ _))
      rw [dist_eq_norm]
      have hsplit :
          T.op p.1 (V (perturbedOp T V p.2 u)) - T.op p₀.1 (V (perturbedOp T V p₀.2 u)) =
            T.op p.1 (V (perturbedOp T V p.2 u) - V (perturbedOp T V p₀.2 u)) +
              (T.op p.1 (V (perturbedOp T V p₀.2 u)) -
                T.op p₀.1 (V (perturbedOp T V p₀.2 u))) := by
        rw [map_sub]; abel
      rw [hsplit]
      have ha :
          ‖T.op p.1 (V (perturbedOp T V p.2 u) - V (perturbedOp T V p₀.2 u))‖ < ε / 2 :=
        (T.norm_op_le hp.1 _).trans_lt (by simpa only [dist_eq_norm] using h1 hp.2 hd2)
      have hb : ‖T.op p.1 (V (perturbedOp T V p₀.2 u)) -
          T.op p₀.1 (V (perturbedOp T V p₀.2 u))‖ < ε / 2 := by
        simpa only [dist_eq_norm] using h2 hp.1 hd1
      exact (norm_add_le _ _).trans_lt (by linarith)
    exact hscal.continuousOn.smul hop
  have hF_int : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) := by
    let g1 : ℝ → ℝ := fun r ↦ Real.exp (-lam * r)
    let g2 : ℝ → ℝ := fun s ↦ Real.exp (-(lam - ‖V‖) * s) * (‖V‖ * ‖u‖)
    have hprod_g : IntegrableOn (fun p : ℝ × ℝ ↦ g1 p.1 * g2 p.2)
        (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam0) 0).mul_prod
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hgap) 0).mul_const _)
    refine hprod_g.mono'
      ((hF_cont.mono (prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self)).aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    dsimp only [F, g1, g2]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-lam * (p.1 + p.2)) * ‖T.op p.1 (V (perturbedOp T V p.2 u))‖
        ≤ Real.exp (-lam * (p.1 + p.2)) * (‖V‖ * (Real.exp (‖V‖ * p.2) * ‖u‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          calc ‖T.op p.1 (V (perturbedOp T V p.2 u))‖
              ≤ ‖V (perturbedOp T V p.2 u)‖ := T.norm_op_le (le_of_lt hp.1) _
            _ ≤ ‖V‖ * ‖perturbedOp T V p.2 u‖ := V.le_opNorm _
            _ ≤ ‖V‖ * (Real.exp (‖V‖ * p.2) * ‖u‖) :=
                mul_le_mul_of_nonneg_left
                  (((perturbedOp T V p.2).le_opNorm u).trans
                    (mul_le_mul_of_nonneg_right (norm_perturbedOp_le T V (le_of_lt hp.2))
                      (norm_nonneg u)))
                  (norm_nonneg V)
      _ = Real.exp (-lam * p.1) * (Real.exp (-(lam - ‖V‖) * p.2) * (‖V‖ * ‖u‖)) := by
          have hexp : Real.exp (-lam * (p.1 + p.2)) * Real.exp (‖V‖ * p.2) =
              Real.exp (-lam * p.1) * Real.exp (-(lam - ‖V‖) * p.2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp (-lam * (p.1 + p.2)) * (‖V‖ * (Real.exp (‖V‖ * p.2) * ‖u‖))
              = (Real.exp (-lam * (p.1 + p.2)) * Real.exp (‖V‖ * p.2)) *
                  (‖V‖ * ‖u‖) := by ring
            _ = (Real.exp (-lam * p.1) * Real.exp (-(lam - ‖V‖) * p.2)) *
                  (‖V‖ * ‖u‖) := by rw [hexp]
            _ = Real.exp (-lam * p.1) *
                  (Real.exp (-(lam - ‖V‖) * p.2) * (‖V‖ * ‖u‖)) := by ring
  have hshear := integral_Ioi_integral_Ioc_eq_integral_Ioi_Ioi hF_cont hF_int
  have hLHS_eq : (∫ t in Ioi (0 : ℝ),
      ∫ s in Ioc 0 t, Real.exp (-lam * t) • T.op (t - s) (V (perturbedOp T V s u))) =
      ∫ t in Ioi (0 : ℝ), ∫ s in Ioc 0 t, F (t - s) s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only [F]; rw [sub_add_cancel]
  have hRHS_eq : (∫ s in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), F r s) =
      T.resolvent lam (V (R u)) := by
    have hinner : ∀ s : ℝ, (∫ r in Ioi (0 : ℝ), F r s) =
        T.resolvent lam (V (Real.exp (-lam * s) • perturbedOp T V s u)) := fun s ↦ by
      dsimp only [F]
      rw [SymmetricContractionSemigroup.resolvent_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [map_smul, map_smul, smul_smul, ← Real.exp_add]
      congr 2; ring
    simp_rw [hinner]
    let RT : H →L[ℝ] H := LinearMap.mkContinuous
      { toFun := T.resolvent lam
        map_add' := fun x y ↦ by
          simpa only [SymmetricContractionSemigroup.resolvent_def, map_add, smul_add] using
            integral_add (T.integrableOn_exp_smul_op hlam0 x)
              (T.integrableOn_exp_smul_op hlam0 y)
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, SymmetricContractionSemigroup.resolvent_def, map_smul,
            smul_comm (Real.exp _) c, integral_smul] }
      lam⁻¹ (T.norm_resolvent_le hlam0)
    change ∫ s in Ioi (0 : ℝ), (RT.comp V) (Real.exp (-lam * s) • perturbedOp T V s u) =
      (RT.comp V) (R u)
    exact (RT.comp V).integral_comp_comm hint_U
  conv_lhs => rw [hstep1, hLHS_eq, hshear, hRHS_eq]
  simpa only [SymmetricContractionSemigroup.resolvent_def, map_add, smul_add] using
    (integral_add (T.integrableOn_exp_smul_op hlam0 u)
      (T.integrableOn_exp_smul_op hlam0 (V (R u)))).symm

/-- Variational identity for the perturbed resolvent $R_\lambda^V$ ($\lambda > \|V\|$). -/
theorem opResolventCLM_perturbedOp_variational (T : SymmetricContractionSemigroup H)
    (V : H →L[ℝ] H) {lam : ℝ} (hlam : ‖V‖ < lam) (u : H) :
    let w := opResolventCLM (U := perturbedOp T V) hlam (norm_perturbedOp_le T V)
      (continuousOn_perturbedOp T V) u
    w ∈ T.formDomain ∧
      ∀ {v : H}, v ∈ T.formDomain →
        lam * ⟪v, w⟫ + T.bilinearForm v w - ⟪v, V w⟫ = ⟪v, u⟫ := by
  have hlam0 : 0 < lam := (norm_nonneg V).trans_lt hlam
  let w := opResolventCLM (U := perturbedOp T V) hlam (norm_perturbedOp_le T V)
    (continuousOn_perturbedOp T V) u
  have heq : w = T.resolvent lam (u + V w) := opResolventCLM_perturbedOp_eq T V hlam u
  have hres := T.resolvent_mem_formDomain_and_bilinearForm hlam0 (u + V w)
  rw [← heq] at hres
  refine ⟨hres.1, fun {v} hv ↦ ?_⟩
  have h1 := hres.2 hv
  rw [inner_add_right] at h1
  linarith

/-- Symmetry of the perturbed resolvent $R_\lambda^V$ when $V$ is symmetric. -/
lemma opResolventCLM_perturbedOp_symm (T : SymmetricContractionSemigroup H) {V : H →L[ℝ] H}
    (hV_symm : ∀ x y : H, ⟪V x, y⟫ = ⟪x, V y⟫) {lam : ℝ} (hlam : ‖V‖ < lam)
    (u v : H) :
    let R := opResolventCLM (U := perturbedOp T V) hlam (norm_perturbedOp_le T V)
      (continuousOn_perturbedOp T V)
    ⟪R u, v⟫ = ⟪u, R v⟫ := by
  let R := opResolventCLM (U := perturbedOp T V) hlam (norm_perturbedOp_le T V)
    (continuousOn_perturbedOp T V)
  have hu := opResolventCLM_perturbedOp_variational T V hlam u
  have hv := opResolventCLM_perturbedOp_variational T V hlam v
  have h1 : lam * ⟪R v, R u⟫ + T.bilinearForm (R v) (R u) - ⟪R v, V (R u)⟫ = ⟪R v, u⟫ :=
    hu.2 hv.1
  have h2 : lam * ⟪R u, R v⟫ + T.bilinearForm (R u) (R v) - ⟪R u, V (R v)⟫ = ⟪R u, v⟫ :=
    hv.2 hu.1
  have hbf_symm : T.bilinearForm (R v) (R u) = T.bilinearForm (R u) (R v) := by
    have hneg : ∀ x : H, T.form (-x) = T.form x := fun x ↦ by
      have h1 : ∀ t, T.formQuotient t (-x) = T.formQuotient t x := fun t ↦ by
        simpa only [neg_one_smul, neg_sq, one_pow, one_mul] using T.formQuotient_smul t (-1) x
      simp only [SymmetricContractionSemigroup.form_def, h1]
    simp only [SymmetricContractionSemigroup.bilinearForm_def]
    rw [add_comm (R v) (R u), ← neg_sub (R u) (R v), hneg]
  have hcomm1 : ⟪R v, R u⟫ = ⟪R u, R v⟫ := real_inner_comm (R u) (R v)
  have hcomm2 : ⟪R v, V (R u)⟫ = ⟪R u, V (R v)⟫ := by
    rw [← hV_symm (R v) (R u), real_inner_comm (V (R v)) (R u)]
  have hcomm3 : ⟪R v, u⟫ = ⟪u, R v⟫ := real_inner_comm u (R v)
  rw [hcomm1, hbf_symm, hcomm2, hcomm3] at h1
  change ⟪R u, v⟫ = ⟪u, R v⟫
  rw [← h1, ← h2]

/-- Contraction bound $\|\lambda R_\lambda^V u\| \le \|u\|$ when $\langle w, V w \rangle \le
\mathcal{E}_T(w)$ on $\mathcal{D}(\mathcal{E}_T)$. -/
lemma norm_smul_opResolventCLM_perturbedOp_le (T : SymmetricContractionSemigroup H)
    {V : H →L[ℝ] H} (hpos : ∀ {w : H}, w ∈ T.formDomain → ⟪w, V w⟫ ≤ T.form w)
    {lam : ℝ} (hlam : ‖V‖ < lam) (u : H) :
    ‖(lam • opResolventCLM (U := perturbedOp T V) hlam (norm_perturbedOp_le T V)
      (continuousOn_perturbedOp T V)) u‖ ≤ ‖u‖ := by
  have hlam0 : 0 < lam := (norm_nonneg V).trans_lt hlam
  let w := opResolventCLM (U := perturbedOp T V) hlam (norm_perturbedOp_le T V)
    (continuousOn_perturbedOp T V) u
  have hvar := opResolventCLM_perturbedOp_variational T V hlam u
  have h1 := hvar.2 hvar.1
  have hdiag : T.bilinearForm w w = T.form w := by
    have hlim1 := T.tendsto_bilinearFormQuotient hvar.1 hvar.1
    have hlim2 := T.tendsto_formQuotient hvar.1
    exact tendsto_nhds_unique hlim1 hlim2
  rw [hdiag] at h1
  have hge : 0 ≤ T.form w - ⟪w, V w⟫ := sub_nonneg.mpr (hpos hvar.1)
  have hlam_sq : lam * ‖w‖ ^ 2 ≤ ‖w‖ * ‖u‖ := by
    calc lam * ‖w‖ ^ 2 = lam * ⟪w, w⟫ := by rw [real_inner_self_eq_norm_sq]
      _ ≤ lam * ⟪w, w⟫ + T.form w - ⟪w, V w⟫ := by linarith
      _ = ⟪w, u⟫ := h1
      _ ≤ ‖w‖ * ‖u‖ := real_inner_le_norm w u
  rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hlam0.le]
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0, mul_zero]; exact norm_nonneg u
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    nlinarith

/-- Symmetry of $T_t^V$ via Post–Widder inversion. -/
theorem perturbedOp_symm (T : SymmetricContractionSemigroup H) {V : H →L[ℝ] H}
    (hV_symm : ∀ x y : H, ⟪V x, y⟫ = ⟪x, V y⟫) {t : ℝ} (ht : 0 ≤ t) (u v : H) :
    ⟪perturbedOp T V t u, v⟫ = ⟪u, perturbedOp T V t v⟫ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [perturbedOp_zero]
  · let N₀ : ℕ := Nat.ceil (2 * ‖V‖ * t) + 1
    have hN₀ : 2 * ‖V‖ * t < (N₀ : ℝ) := by
      dsimp only [N₀]; push_cast; linarith [Nat.le_ceil (2 * ‖V‖ * t)]
    have hN₀_pos : 1 ≤ N₀ := Nat.succ_le_succ (Nat.zero_le _)
    have hlim_u := tendsto_postWidder_shifted (norm_nonneg V) (perturbedOp_add T V)
      (norm_perturbedOp_le T V) (continuousOn_perturbedOp T V) ht_pos u hN₀ hN₀_pos
    have hlim_v := tendsto_postWidder_shifted (norm_nonneg V) (perturbedOp_add T V)
      (norm_perturbedOp_le T V) (continuousOn_perturbedOp T V) ht_pos v hN₀ hN₀_pos
    have h1 : Tendsto (fun k : ℕ ↦
        ⟪((((k + N₀ : ℝ) / t) • opResolventCLM (U := perturbedOp T V) (ω := ‖V‖)
          (lam := (k + N₀ : ℝ) / t)
          (by rw [lt_div_iff₀ ht_pos]; linarith [Nat.cast_nonneg (α := ℝ) k, norm_nonneg V])
          (norm_perturbedOp_le T V) (continuousOn_perturbedOp T V)) ^ (k + N₀)) u, v⟫)
        atTop (nhds ⟪perturbedOp T V t u, v⟫) :=
      hlim_u.inner (𝕜 := ℝ) tendsto_const_nhds
    have h2 : Tendsto (fun k : ℕ ↦
        ⟪u, ((((k + N₀ : ℝ) / t) • opResolventCLM (U := perturbedOp T V) (ω := ‖V‖)
          (lam := (k + N₀ : ℝ) / t)
          (by rw [lt_div_iff₀ ht_pos]; linarith [Nat.cast_nonneg (α := ℝ) k, norm_nonneg V])
          (norm_perturbedOp_le T V) (continuousOn_perturbedOp T V)) ^ (k + N₀)) v⟫)
        atTop (nhds ⟪u, perturbedOp T V t v⟫) :=
      tendsto_const_nhds.inner (𝕜 := ℝ) hlim_v
    have hpow_symm : ∀ (A : H →L[ℝ] H), (∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) →
        ∀ m : ℕ, ∀ x y, ⟪(A ^ m) x, y⟫ = ⟪x, (A ^ m) y⟫ := by
      intro A hA m
      induction m with
      | zero => intro x y; rfl
      | succ m ihm =>
        intro x y
        rw [pow_succ', mul_apply_eq_comp, hA, ihm, ← mul_apply_eq_comp, ← pow_succ, pow_succ']
    have heq_k : ∀ k : ℕ,
        ⟪((((k + N₀ : ℝ) / t) • opResolventCLM (U := perturbedOp T V) (ω := ‖V‖)
          (lam := (k + N₀ : ℝ) / t)
          (by rw [lt_div_iff₀ ht_pos]; linarith [Nat.cast_nonneg (α := ℝ) k, norm_nonneg V])
          (norm_perturbedOp_le T V) (continuousOn_perturbedOp T V)) ^ (k + N₀)) u, v⟫ =
        ⟪u, ((((k + N₀ : ℝ) / t) • opResolventCLM (U := perturbedOp T V) (ω := ‖V‖)
          (lam := (k + N₀ : ℝ) / t)
          (by rw [lt_div_iff₀ ht_pos]; linarith [Nat.cast_nonneg (α := ℝ) k, norm_nonneg V])
          (norm_perturbedOp_le T V) (continuousOn_perturbedOp T V)) ^ (k + N₀)) v⟫ :=
      fun k ↦ by
        refine hpow_symm _ (fun x y ↦ ?_) (k + N₀) u v
        simp only [FunLike.coe_smul, Pi.smul_apply, inner_smul_left,
          inner_smul_right, conj_trivial]
        rw [opResolventCLM_perturbedOp_symm T hV_symm]
    exact tendsto_nhds_unique h1 (h2.congr fun k ↦ (heq_k k).symm)

/-- Contraction bound $\|T_t^V\| \le 1$ via Post–Widder inversion when $\langle w, V w \rangle \le
\mathcal{E}_T(w)$ on $\mathcal{D}(\mathcal{E}_T)$. -/
theorem opNorm_perturbedOp_le_one (T : SymmetricContractionSemigroup H) {V : H →L[ℝ] H}
    (hpos : ∀ {w : H}, w ∈ T.formDomain → ⟪w, V w⟫ ≤ T.form w)
    {t : ℝ} (ht : 0 ≤ t) : ‖perturbedOp T V t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [perturbedOp_zero]
  · let N₀ : ℕ := Nat.ceil (2 * ‖V‖ * t) + 1
    have hN₀ : 2 * ‖V‖ * t < (N₀ : ℝ) := by
      dsimp only [N₀]; push_cast; linarith [Nat.le_ceil (2 * ‖V‖ * t)]
    have hN₀_pos : 1 ≤ N₀ := Nat.succ_le_succ (Nat.zero_le _)
    have hlim := tendsto_postWidder_shifted (norm_nonneg V) (perturbedOp_add T V)
      (norm_perturbedOp_le T V) (continuousOn_perturbedOp T V) ht_pos u hN₀ hN₀_pos
    have hpow_le : ∀ (A : H →L[ℝ] H), (∀ x, ‖A x‖ ≤ ‖x‖) →
        ∀ m : ℕ, ∀ x, ‖(A ^ m) x‖ ≤ ‖x‖ := by
      intro A hA m
      induction m with
      | zero => intro x; exact le_rfl
      | succ m ihm =>
        intro x; rw [pow_succ', mul_apply_eq_comp]; exact (hA _).trans (ihm x)
    exact le_of_tendsto hlim.norm (Eventually.of_forall fun k ↦
      hpow_le _ (norm_smul_opResolventCLM_perturbedOp_le T hpos _) (k + N₀) u)

/-- Perturbed symmetric contraction semigroup $T^V$ associated with a bounded symmetric perturbation
$V$ satisfying $\langle w, V w \rangle \le \mathcal{E}_T(w)$ on $\mathcal{D}(\mathcal{E}_T)$. -/
noncomputable def perturbedSemigroup (T : SymmetricContractionSemigroup H) {V : H →L[ℝ] H}
    (hV_symm : ∀ x y : H, ⟪V x, y⟫ = ⟪x, V y⟫)
    (hpos : ∀ {w : H}, w ∈ T.formDomain → ⟪w, V w⟫ ≤ T.form w) :
    SymmetricContractionSemigroup H where
  op := perturbedOp T V
  op_zero := perturbedOp_zero T V
  op_add := perturbedOp_add T V
  opNorm_le_one := opNorm_perturbedOp_le_one T hpos
  symm := perturbedOp_symm T hV_symm
  tendsto_zero := fun u ↦ by
    simpa only [ContinuousWithinAt, perturbedOp_zero, ContinuousLinearMap.id_apply] using
      continuousOn_perturbedOp T V u 0 (mem_Ici.mpr le_rfl)

/-- Evaluation of the semigroup operator of `perturbedSemigroup`. -/
@[simp] lemma perturbedSemigroup_op (T : SymmetricContractionSemigroup H) {V : H →L[ℝ] H}
    (hV_symm : ∀ x y : H, ⟪V x, y⟫ = ⟪x, V y⟫)
    (hpos : ∀ {w : H}, w ∈ T.formDomain → ⟪w, V w⟫ ≤ T.form w) (t : ℝ) :
    (perturbedSemigroup T hV_symm hpos).op t = perturbedOp T V t := rfl

/-- Right Duhamel equation $T_t^V u = T_t u + \int_0^t T_{t-s}^V V T_s u\,ds$ for $t \ge 0$. -/
theorem perturbedOp_duhamel_right (T : SymmetricContractionSemigroup H) {V : H →L[ℝ] H}
    (hV_symm : ∀ x y : H, ⟪V x, y⟫ = ⟪x, V y⟫) {t : ℝ} (ht : 0 ≤ t) (u : H) :
    perturbedOp T V t u =
      T.op t u + ∫ s in Ioc 0 t, perturbedOp T V (t - s) (V (T.op s u)) := by
  have hint_r : IntegrableOn
      (fun s ↦ perturbedOp T V (t - s) (V (T.op s u))) (Ioc 0 t) volume := by
    have hVcont : ContinuousOn (fun s ↦ V (T.op s u)) (Icc 0 t) :=
      V.continuous.comp_continuousOn ((T.continuousOn_orbit u).mono fun s hs ↦ hs.1)
    have hcont_r : ContinuousOn (fun s ↦ perturbedOp T V (t - s) (V (T.op s u))) (Icc 0 t) := by
      intro s₀ hs₀
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let M : ℝ := Real.exp (‖V‖ * t)
      have hM_pos : 0 < M := Real.exp_pos _
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hVcont s₀ hs₀)
        (ε / (2 * M)) (div_pos hε (mul_pos two_pos hM_pos))
      have horb : ContinuousWithinAt
          (fun s ↦ perturbedOp T V (t - s) (V (T.op s₀ u))) (Icc 0 t) s₀ :=
        (continuousOn_perturbedOp T V (V (T.op s₀ u)) (t - s₀) (sub_nonneg.mpr hs₀.2)).comp
          ((continuous_const.sub continuous_id).continuousWithinAt)
          (fun s hs ↦ sub_nonneg.mpr hs.2)
      obtain ⟨δ₂, hδ₂, h2⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp horb (ε / 2) (half_pos hε)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist ↦ ?_⟩
      rw [dist_eq_norm]
      have hsplit : perturbedOp T V (t - s) (V (T.op s u)) -
          perturbedOp T V (t - s₀) (V (T.op s₀ u)) =
          perturbedOp T V (t - s) (V (T.op s u) - V (T.op s₀ u)) +
            (perturbedOp T V (t - s) (V (T.op s₀ u)) -
              perturbedOp T V (t - s₀) (V (T.op s₀ u))) := by rw [map_sub]; abel
      rw [hsplit]
      have ha : ‖perturbedOp T V (t - s) (V (T.op s u) - V (T.op s₀ u))‖ < ε / 2 := by
        have hbd1 : ‖perturbedOp T V (t - s)‖ ≤ M :=
          (norm_perturbedOp_le T V (sub_nonneg.mpr hs.2)).trans
            (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (by linarith [hs.1]) (norm_nonneg V)))
        have hbd2 : ‖V (T.op s u) - V (T.op s₀ u)‖ < ε / (2 * M) := by
          simpa only [dist_eq_norm] using h1 hs (hdist.trans_le (min_le_left _ _))
        calc ‖perturbedOp T V (t - s) (V (T.op s u) - V (T.op s₀ u))‖
            ≤ ‖perturbedOp T V (t - s)‖ * ‖V (T.op s u) - V (T.op s₀ u)‖ :=
              (perturbedOp T V (t - s)).le_opNorm _
          _ ≤ M * ‖V (T.op s u) - V (T.op s₀ u)‖ :=
              mul_le_mul_of_nonneg_right hbd1 (norm_nonneg _)
          _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hbd2 hM_pos
          _ = ε / 2 := by field_simp [hM_pos.ne']
      have hb : ‖perturbedOp T V (t - s) (V (T.op s₀ u)) -
          perturbedOp T V (t - s₀) (V (T.op s₀ u))‖ < ε / 2 := by
        simpa only [dist_eq_norm] using h2 hs (hdist.trans_le (min_le_right _ _))
      exact (norm_add_le _ _).trans_lt (by linarith)
    exact (hcont_r.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [perturbedOp_symm T hV_symm ht u v, perturbedOp_duhamel_left T V ht v, inner_add_right,
    ← T.symm ht]
  have hint_l : IntegrableOn
      (fun s ↦ T.op (t - s) (V (perturbedOp T V s v))) (Ioc 0 t) volume := by
    have hc := T.continuousOn_op_comp (S := Icc 0 t)
      (continuous_const.sub continuous_id).continuousOn
      (fun s hs ↦ sub_nonneg.mpr hs.2)
      (V.continuous.comp_continuousOn ((continuousOn_perturbedOp T V v).mono fun s hs ↦ hs.1))
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [inner_add_left]
  congr 1
  have h1 : ⟪u, ∫ s in Ioc 0 t, T.op (t - s) (V (perturbedOp T V s v))⟫ =
      ∫ s in Ioc 0 t, ⟪u, T.op (t - s) (V (perturbedOp T V s v))⟫ :=
    ((innerSL ℝ u).integral_comp_comm hint_l).symm
  have h2 : ⟪∫ s in Ioc 0 t, perturbedOp T V (t - s) (V (T.op s u)), v⟫ =
      ∫ s in Ioc 0 t, ⟪perturbedOp T V (t - s) (V (T.op s u)), v⟫ := by
    have h2' : ⟪v, ∫ s in Ioc 0 t, perturbedOp T V (t - s) (V (T.op s u))⟫ =
        ∫ s in Ioc 0 t, ⟪v, perturbedOp T V (t - s) (V (T.op s u))⟫ :=
      ((innerSL ℝ v).integral_comp_comm hint_r).symm
    rw [real_inner_comm, h2']
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ real_inner_comm _ _
  rw [h1, h2]
  have hpt : ∀ s ∈ Ioc 0 t,
      ⟪u, T.op (t - s) (V (perturbedOp T V s v))⟫ =
        ⟪perturbedOp T V s (V (T.op (t - s) u)), v⟫ := fun s hs ↦ by
    rw [← T.symm (sub_nonneg.mpr hs.2), ← hV_symm,
      ← perturbedOp_symm T hV_symm (le_of_lt hs.1)]
  rw [setIntegral_congr_fun measurableSet_Ioc hpt, ← intervalIntegral.integral_of_le ht,
    ← intervalIntegral.integral_of_le ht]
  have hrev := intervalIntegral.integral_comp_sub_left
    (fun s ↦ ⟪perturbedOp T V s (V (T.op (t - s) u)), v⟫) t (a := 0) (b := t)
  simp only [sub_zero, sub_self, sub_sub_cancel] at hrev
  exact hrev.symm

/-- Exact form domain equality and quadratic/bilinear form identification for `perturbedSemigroup`:
$\mathcal{D}(\mathcal{E}_{T^V}) = \mathcal{D}(\mathcal{E}_T)$,
$\mathcal{E}_{T^V}(u) = \mathcal{E}_T(u) - \langle u, V u \rangle$, and
$\mathcal{E}_{T^V}(u, v) = \mathcal{E}_T(u, v) - \langle u, V v \rangle$. -/
theorem perturbedSemigroup_form_ident (T : SymmetricContractionSemigroup H) {V : H →L[ℝ] H}
    (hV_symm : ∀ x y : H, ⟪V x, y⟫ = ⟪x, V y⟫)
    (hpos : ∀ {w : H}, w ∈ T.formDomain → ⟪w, V w⟫ ≤ T.form w) :
    let U := perturbedSemigroup T hV_symm hpos
    (∀ u : H, u ∈ U.formDomain ↔ u ∈ T.formDomain) ∧
    (∀ {u : H}, u ∈ T.formDomain → U.form u = T.form u - ⟪u, V u⟫) ∧
    (∀ {u v : H}, u ∈ T.formDomain → v ∈ T.formDomain →
      U.bilinearForm u v = T.bilinearForm u v - ⟪u, V v⟫) := by
  let U := perturbedSemigroup T hV_symm hpos
  have hdiff_lim : ∀ u : H,
      Tendsto (fun t : ℝ ↦ U.formQuotient t u - T.formQuotient t u)
        (nhdsWithin 0 (Ioi 0)) (nhds (-⟪u, V u⟫)) := by
    intro u
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont_V : ContinuousOn (fun s ↦ V (perturbedOp T V s u)) (Ici 0) :=
      V.continuous.comp_continuousOn (continuousOn_perturbedOp T V u)
    have hzero_V : V (perturbedOp T V 0 u) = V u := by simp [perturbedOp_zero]
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (T.tendsto_zero u)
      (ε / (4 * (‖V u‖ + 1))) (by positivity)
    obtain ⟨δ₂, hδ₂, h2⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hcont_V 0 (mem_Ici.mpr le_rfl))
        (ε / (4 * (‖u‖ + 1))) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
    have ht0 : 0 < t := ht
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at hdist
    have hint_l : IntegrableOn
        (fun s ↦ T.op (t - s) (V (perturbedOp T V s u))) (Ioc 0 t) volume := by
      have hc := T.continuousOn_op_comp (S := Icc 0 t)
        (continuous_const.sub continuous_id).continuousOn
        (fun s hs ↦ sub_nonneg.mpr hs.2) (hcont_V.mono fun s hs ↦ hs.1)
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hrew : U.formQuotient t u - T.formQuotient t u - (-⟪u, V u⟫) =
        -(t⁻¹ *
          ∫ s in Ioc 0 t, (⟪T.op (t - s) u, V (perturbedOp T V s u)⟫ - ⟪u, V u⟫)) := by
      have hfq : U.formQuotient t u - T.formQuotient t u =
          -(t⁻¹ * ⟪u, ∫ s in Ioc 0 t, T.op (t - s) (V (perturbedOp T V s u))⟫) := by
        simp only [SymmetricContractionSemigroup.formQuotient_def, U, perturbedSemigroup_op]
        rw [perturbedOp_duhamel_left T V ht0.le u]
        simp only [inner_sub_right, inner_add_right]
        ring
      have hinner : ⟪u, ∫ s in Ioc 0 t, T.op (t - s) (V (perturbedOp T V s u))⟫ =
          ∫ s in Ioc 0 t, ⟪T.op (t - s) u, V (perturbedOp T V s u)⟫ := by
        have h1' : ⟪u, ∫ s in Ioc 0 t, T.op (t - s) (V (perturbedOp T V s u))⟫ =
            ∫ s in Ioc 0 t, ⟪u, T.op (t - s) (V (perturbedOp T V s u))⟫ :=
          ((innerSL ℝ u).integral_comp_comm hint_l).symm
        rw [h1']
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
          (T.symm (sub_nonneg.mpr hs.2) u _).symm
      have hconst : ∫ _ in Ioc 0 t, ⟪u, V u⟫ = t * ⟪u, V u⟫ := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal ht0.le, smul_eq_mul]
      have hint_symm : IntegrableOn
          (fun s ↦ ⟪T.op (t - s) u, V (perturbedOp T V s u)⟫) (Ioc 0 t) volume :=
        IntegrableOn.congr_fun ((innerSL ℝ u).integrable_comp hint_l)
          (fun s hs ↦ by
            change ⟪u, T.op (t - s) (V (perturbedOp T V s u))⟫ = _
            exact (T.symm (sub_nonneg.mpr hs.2) u _).symm) measurableSet_Ioc
      rw [hfq, hinner, integral_sub hint_symm (integrableOn_const_Ioc 0 t ⟪u, V u⟫), hconst]
      field_simp [ht0.ne']; ring
    rw [Real.dist_eq, hrew, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
    have hpt_err : ∀ s ∈ Ioc 0 t,
        |⟪T.op (t - s) u, V (perturbedOp T V s u)⟫ - ⟪u, V u⟫| ≤ ε / 2 := by
      intro s hs
      have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hts_lt : dist (t - s) 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hts_nn]
        exact (by linarith [hs.1] : t - s < t).trans (hdist.trans_le (min_le_left _ _))
      have hs_lt : dist s 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        exact hs.2.trans_lt (hdist.trans_le (min_le_right _ _))
      have hb1 : ‖T.op (t - s) u - u‖ < ε / (4 * (‖V u‖ + 1)) := by
        simpa only [dist_eq_norm] using h1 hts_nn hts_lt
      have hb2 : ‖V (perturbedOp T V s u) - V u‖ < ε / (4 * (‖u‖ + 1)) := by
        simpa only [dist_eq_norm, hzero_V] using h2 (le_of_lt hs.1) hs_lt
      have hdecomp : ⟪T.op (t - s) u, V (perturbedOp T V s u)⟫ - ⟪u, V u⟫ =
          ⟪T.op (t - s) u, V (perturbedOp T V s u) - V u⟫ + ⟪T.op (t - s) u - u, V u⟫ := by
        rw [inner_sub_right, inner_sub_left]; ring
      rw [hdecomp]
      calc |⟪T.op (t - s) u, V (perturbedOp T V s u) - V u⟫ + ⟪T.op (t - s) u - u, V u⟫|
          ≤ |⟪T.op (t - s) u, V (perturbedOp T V s u) - V u⟫| +
              |⟪T.op (t - s) u - u, V u⟫| := abs_add_le _ _
        _ ≤ ‖T.op (t - s) u‖ * ‖V (perturbedOp T V s u) - V u‖ +
              ‖T.op (t - s) u - u‖ * ‖V u‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ ‖u‖ * (ε / (4 * (‖u‖ + 1))) + (ε / (4 * (‖V u‖ + 1))) * ‖V u‖ :=
            add_le_add
              (mul_le_mul (T.norm_op_le hts_nn u) hb2.le (norm_nonneg _) (norm_nonneg u))
              (mul_le_mul_of_nonneg_right hb1.le (norm_nonneg _))
        _ ≤ ε / 4 + ε / 4 := by
            have hA : ‖u‖ * (ε / (4 * (‖u‖ + 1))) ≤ ε / 4 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [norm_nonneg u]
            have hB : (ε / (4 * (‖V u‖ + 1))) * ‖V u‖ ≤ ε / 4 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [norm_nonneg (V u)]
            linarith
        _ = ε / 2 := by ring
    have hint_diff : IntegrableOn
        (fun s ↦ ⟪T.op (t - s) u, V (perturbedOp T V s u)⟫ - ⟪u, V u⟫) (Ioc 0 t) volume :=
      (IntegrableOn.congr_fun ((innerSL ℝ u).integrable_comp hint_l) (fun s hs ↦ by
        change ⟪u, T.op (t - s) (V (perturbedOp T V s u))⟫ = _
        exact (T.symm (sub_nonneg.mpr hs.2) u _).symm) measurableSet_Ioc).sub
        (integrableOn_const_Ioc 0 t ⟪u, V u⟫)
    have hint_le :
        |∫ s in Ioc 0 t, (⟪T.op (t - s) u, V (perturbedOp T V s u)⟫ - ⟪u, V u⟫)| ≤
          t * (ε / 2) := by
      calc |∫ s in Ioc 0 t, (⟪T.op (t - s) u, V (perturbedOp T V s u)⟫ - ⟪u, V u⟫)|
          ≤ ∫ s in Ioc 0 t, |⟪T.op (t - s) u, V (perturbedOp T V s u)⟫ - ⟪u, V u⟫| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ in Ioc 0 t, (ε / 2) :=
            setIntegral_mono_on hint_diff.abs (integrableOn_const_Ioc 0 t (ε / 2))
              measurableSet_Ioc hpt_err
        _ = t * (ε / 2) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal ht0.le, smul_eq_mul]
    calc t⁻¹ * |∫ s in Ioc 0 t, (⟪T.op (t - s) u, V (perturbedOp T V s u)⟫ - ⟪u, V u⟫)|
        ≤ t⁻¹ * (t * (ε / 2)) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr ht0.le)
      _ = ε / 2 := by field_simp [ht0.ne']
      _ < ε := half_lt_self hε
  have hdom_iff : ∀ u : H, u ∈ U.formDomain ↔ u ∈ T.formDomain := fun u ↦ by
    constructor
    · intro hu
      have hlim : Tendsto (fun t ↦ T.formQuotient t u) (nhdsWithin 0 (Ioi 0))
          (nhds (U.form u - (-⟪u, V u⟫))) := by
        have h1 := (U.tendsto_formQuotient hu).sub (hdiff_lim u)
        exact h1.congr fun t ↦ by ring
      exact (T.mem_formDomain_and_form_eq_of_tendsto hlim).1
    · intro hu
      have hlim : Tendsto (fun t ↦ U.formQuotient t u) (nhdsWithin 0 (Ioi 0))
          (nhds (T.form u + (-⟪u, V u⟫))) := by
        have h1 := (T.tendsto_formQuotient hu).add (hdiff_lim u)
        exact h1.congr fun t ↦ by ring
      exact (U.mem_formDomain_and_form_eq_of_tendsto hlim).1
  have hform_eq :
      ∀ {u : H}, u ∈ T.formDomain → U.form u = T.form u - ⟪u, V u⟫ := fun {u} hu ↦ by
    have hlim : Tendsto (fun t ↦ U.formQuotient t u) (nhdsWithin 0 (Ioi 0))
        (nhds (T.form u - ⟪u, V u⟫)) := by
      have h1 := (T.tendsto_formQuotient hu).add (hdiff_lim u)
      exact h1.congr fun t ↦ by ring
    exact (U.mem_formDomain_and_form_eq_of_tendsto hlim).2
  refine ⟨hdom_iff, hform_eq, fun {u v} hu hv ↦ ?_⟩
  simp only [SymmetricContractionSemigroup.bilinearForm_def]
  have hsym : ⟪v, V u⟫ = ⟪u, V v⟫ := by
    rw [← hV_symm v u, real_inner_comm (V v) u]
  rw [hform_eq (T.add_mem_formDomain hu hv), hform_eq (T.sub_mem_formDomain hu hv),
    map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
    inner_sub_left, inner_sub_right, inner_sub_right, hsym]
  ring

end DysonPhillips

end ProbabilityTheory
