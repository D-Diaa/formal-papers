module

public import PaperLib.Analysis.Approximation.Jackson.Basic
public import PaperLib.Analysis.Approximation.Jackson.Bernstein
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Univariate and Multivariate Trigonometric Nikolskii Inequalities

Uniform-to-$L^q$ and $L^p$-to-$L^q$ ($1 \le p \le q \le \infty$) Nikolskii inequalities on
`AddCircle T` and on the $d$-torus `Fin d → AddCircle T` (`[Fact (0 < T)]`) for trigonometric
polynomials of coordinate degree at most $n$:

1. **Univariate trigonometric Nikolskii inequalities**:
   - `AddCircle.norm_le_nikolskii_of_mem_trigPolySubspace`:
     $\|P\|_\infty \le 2 (2\pi(2n + 1))^{1/q} \|P\|_{L^q(\mathrm{haarAddCircle})}$ for
     $P \in \mathrm{trigPolySubspace}\ T\ n$ and $1 \le q < \infty$.
   - `AddCircle.eLpNorm_le_nikolskii_of_mem_trigPolySubspace`:
     $\|P\|_{L^q} \le 2 (2\pi(2n + 1))^{1/p - 1/q} \|P\|_{L^p}$ for $1 \le p \le q \le \infty$.
2. **Multivariate trigonometric Nikolskii inequalities**:
   - `AddCircle.mvTrigPolySubspace`: subspace of continuous complex trigonometric polynomials on
     `Fin d → AddCircle T` of coordinate degree at most $n$.
   - `AddCircle.norm_le_nikolskii_pi` and `AddCircle.eLpNorm_le_nikolskii_pi`: product-torus
     Nikolskii inequalities with factor $(2 (2\pi(2n + 1))^{1/p - 1/q})^d$.

## Main declarations

* `AddCircle.norm_le_nikolskii_of_mem_trigPolySubspace`,
  `AddCircle.eLpNorm_le_nikolskii_of_mem_trigPolySubspace`: univariate Nikolskii inequalities on
  `AddCircle T`.
* `AddCircle.mvTrigPolySubspace`, `AddCircle.mvTrigPolySubspace_def`,
  `AddCircle.prod_fourier_mem_mvTrigPolySubspace`: multivariate trigonometric polynomial subspace.
* `AddCircle.norm_le_nikolskii_pi`, `AddCircle.eLpNorm_le_nikolskii_pi`: multivariate Nikolskii
  inequalities on `Fin d → AddCircle T`.
-/

public section
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Finset Real

namespace AddCircle

section Helpers

private lemma haarAddCircle_coe_image_Ioc {T : ℝ} [hT : Fact (0 < T)] {a b : ℝ}
    (hbT : b ≤ a + T) :
    haarAddCircle (((↑) : ℝ → AddCircle T) '' Set.Ioc a b) = ENNReal.ofReal ((b - a) / T) := by
  let S : Set (AddCircle T) := ((↑) : ℝ → AddCircle T) '' Set.Ioc a b
  let E : Set (Set.Ioc a (a + T)) := Subtype.val ⁻¹' Set.Ioc a b
  have hE_meas : MeasurableSet E := measurableSet_Ioc.preimage measurable_subtype_coe
  have hpre : (equivIoc T a) ⁻¹' E = S := by
    ext x; constructor
    · intro hx; exact ⟨(equivIoc T a x : ℝ), hx, coe_equivIoc⟩
    · rintro ⟨t, ht, rfl⟩
      have ht' : t ∈ Set.Ioc a (a + T) := ⟨ht.1, ht.2.trans hbT⟩
      change ((equivIoc T a (t : AddCircle T) : ℝ)) ∈ Set.Ioc a b
      rw [equivIoc_coe_eq ht']; exact ht
  have himg : Subtype.val '' E = Set.Ioc a b := by
    ext t; constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro ht; exact ⟨⟨t, ⟨ht.1, ht.2.trans hbT⟩⟩, ht, rfl⟩
  have hvol_S : (volume : Measure (AddCircle T)) S = ENNReal.ofReal (b - a) := by
    rw [← hpre,
      (measurePreserving_equivIoc (T := T) (a := a)).measure_preimage hE_meas.nullMeasurableSet,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurableSet_image.mpr hs)
        volume hE_meas, himg, Real.volume_Ioc]
  rw [volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul] at hvol_S
  have hT_pos : 0 < T := hT.out
  have hT_ne : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT_pos).ne'
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hT_pos.le),
    ENNReal.ofReal_inv_of_pos hT_pos]
  refine (ENNReal.mul_left_inj hT_ne ENNReal.ofReal_ne_top).mp ?_
  rw [mul_comm (haarAddCircle _) _, hvol_S, mul_comm (ENNReal.ofReal T)⁻¹ _, mul_assoc,
    ENNReal.inv_mul_cancel hT_ne ENNReal.ofReal_ne_top, mul_one]

private lemma toReal_eLpNorm_ofReal_eq_integral_rpow {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (P : C(X, ℂ)) {q : ℝ} (hq : 0 < q) :
    (eLpNorm P (ENNReal.ofReal q) μ).toReal = (∫ x, ‖P x‖ ^ q ∂μ) ^ (1 / q) := by
  have hmem : MemLp P (ENNReal.ofReal q) μ :=
    MemLp.of_bound P.continuous.aestronglyMeasurable ‖P‖
      (Filter.Eventually.of_forall P.norm_coe_le_norm)
  rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x ↦
      Real.rpow_nonneg (norm_nonneg _) _) _), ENNReal.toReal_ofReal hq.le, inv_eq_one_div]

private lemma eLpNorm_le_of_norm_le_rpow {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (P : C(X, ℂ)) {C B : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hNik : ∀ r : ℝ, 1 ≤ r → ‖P‖ ≤ C * B ^ (1 / r) * (eLpNorm P (ENNReal.ofReal r) μ).toReal)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    (eLpNorm P q μ).toReal ≤ C * B ^ (p.toReal⁻¹ - q.toReal⁻¹) * (eLpNorm P p μ).toReal := by
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp only [ENNReal.toReal_top, inv_zero, sub_self, Real.rpow_zero, mul_one]
      exact le_mul_of_one_le_left ENNReal.toReal_nonneg hC
    · have hp1 : 1 ≤ p.toReal := by
        simpa [ENNReal.toReal_one] using (ENNReal.toReal_mono hp_top hp)
      have hp_ofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
      have htop_le : (eLpNorm P ⊤ μ).toReal ≤ ‖P‖ := by
        have h1 : eLpNorm P ⊤ μ ≤ ENNReal.ofReal ‖P‖ := by
          simpa using eLpNorm_le_of_ae_bound (p := ⊤) P.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall P.norm_coe_le_norm)
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
          (ENNReal.toReal_ofReal (norm_nonneg P))
      simpa [ENNReal.toReal_top, inv_zero, sub_zero, one_div, hp_ofReal] using
        htop_le.trans (hNik p.toReal hp1)
  · have hp_top : p ≠ ⊤ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hq_top)).ne
    set p₀ : ℝ := p.toReal
    set q₀ : ℝ := q.toReal
    have hp1 : 1 ≤ p₀ := by simpa [p₀, ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp
    have hpq0 : p₀ ≤ q₀ := ENNReal.toReal_mono hq_top hpq
    have hp0_pos : 0 < p₀ := zero_lt_one.trans_le hp1
    have hq0_pos : 0 < q₀ := hp0_pos.trans_le hpq0
    have hp_ofReal : ENNReal.ofReal p₀ = p := ENNReal.ofReal_toReal hp_top
    have hq_ofReal : ENNReal.ofReal q₀ = q := ENNReal.ofReal_toReal hq_top
    have hint_p : Integrable (fun x ↦ ‖P x‖ ^ p₀) μ :=
      (P.continuous.norm.rpow_const fun _ ↦ Or.inr hp0_pos.le).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint_q : Integrable (fun x ↦ ‖P x‖ ^ q₀) μ :=
      (P.continuous.norm.rpow_const fun _ ↦ Or.inr hq0_pos.le).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint_le : ∫ x, ‖P x‖ ^ q₀ ∂μ ≤ ‖P‖ ^ (q₀ - p₀) * ∫ x, ‖P x‖ ^ p₀ ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono hint_q (hint_p.const_mul _) fun x ↦ ?_
      have hsplit : q₀ = (q₀ - p₀) + p₀ := (sub_add_cancel q₀ p₀).symm
      conv_lhs => rw [hsplit, Real.rpow_add' (norm_nonneg _) (by linarith)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (P.norm_coe_le_norm x) (sub_nonneg.mpr hpq0))
        (Real.rpow_nonneg (norm_nonneg _) _)
    set θ : ℝ := 1 - p₀ / q₀
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr ((div_le_one hq0_pos).mpr hpq0)
    have hθ1 : θ ≤ 1 := sub_le_self 1 (div_nonneg hp0_pos.le hq0_pos.le)
    have hq_norm : (eLpNorm P q μ).toReal ≤ ‖P‖ ^ θ * (eLpNorm P p μ).toReal ^ (p₀ / q₀) := by
      rw [← hq_ofReal, toReal_eLpNorm_ofReal_eq_integral_rpow μ P hq0_pos,
        ← hp_ofReal, toReal_eLpNorm_ofReal_eq_integral_rpow μ P hp0_pos]
      refine (Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hint_le (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
        (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul
        (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      congr 2
      · change (q₀ - p₀) * (1 / q₀) = 1 - p₀ / q₀; field_simp [hq0_pos.ne']
      · field_simp [hp0_pos.ne', hq0_pos.ne']
    have hP_θ : ‖P‖ ^ θ ≤ C * B ^ (p₀⁻¹ - q₀⁻¹) * (eLpNorm P p μ).toReal ^ θ := by
      have h1 := Real.rpow_le_rpow (norm_nonneg P)
        (by simpa [hp_ofReal] using hNik p₀ hp1) hθ0
      rw [Real.mul_rpow (mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg hB_pos.le _))
        ENNReal.toReal_nonneg, Real.mul_rpow (zero_le_one.trans hC) (Real.rpow_nonneg hB_pos.le _),
        ← Real.rpow_mul hB_pos.le] at h1
      have hC_θ : C ^ θ ≤ C := by
        simpa using Real.rpow_le_rpow_of_exponent_le hC hθ1
      have hexp : p₀⁻¹ * θ = p₀⁻¹ - q₀⁻¹ := by
        change p₀⁻¹ * (1 - p₀ / q₀) = p₀⁻¹ - q₀⁻¹; field_simp [hp0_pos.ne', hq0_pos.ne']
      rw [hexp] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_θ (Real.rpow_nonneg hB_pos.le _))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    calc (eLpNorm P q μ).toReal
        ≤ ‖P‖ ^ θ * (eLpNorm P p μ).toReal ^ (p₀ / q₀) := hq_norm
      _ ≤ (C * B ^ (p₀⁻¹ - q₀⁻¹) * (eLpNorm P p μ).toReal ^ θ) *
            (eLpNorm P p μ).toReal ^ (p₀ / q₀) :=
          mul_le_mul_of_nonneg_right hP_θ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      _ = C * B ^ (p₀⁻¹ - q₀⁻¹) *
            ((eLpNorm P p μ).toReal ^ θ * (eLpNorm P p μ).toReal ^ (p₀ / q₀)) := by ring
      _ = C * B ^ (p₀⁻¹ - q₀⁻¹) * (eLpNorm P p μ).toReal := by
          rw [← Real.rpow_add' ENNReal.toReal_nonneg
            (by linarith [div_pos hp0_pos hq0_pos] : θ + p₀ / q₀ ≠ 0),
            show θ + p₀ / q₀ = 1 by dsimp only [θ]; ring, Real.rpow_one]

end Helpers

section Univariate

variable {T : ℝ} [hT : Fact (0 < T)]

/-- **Univariate trigonometric Nikolskii inequality** (`L^∞` vs `L^q`, `1 ≤ q < ∞`) on
`AddCircle T`: for every `P ∈ trigPolySubspace T n` and `1 ≤ q`, `‖P‖ ≤ 2 * (2 * Real.pi *
(2 * n + 1)) ^ (1 / q) * (eLpNorm P (ENNReal.ofReal q) haarAddCircle).toReal`. -/
theorem norm_le_nikolskii_of_mem_trigPolySubspace {n : ℕ} {P : C(AddCircle T, ℂ)}
    (hP : P ∈ trigPolySubspace T n) {q : ℝ} (hq : 1 ≤ q) :
    ‖P‖ ≤ 2 * (2 * Real.pi * (2 * (n : ℝ) + 1)) ^ (1 / q) *
      (eLpNorm P (ENNReal.ofReal q) haarAddCircle).toReal := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hbase_ge : 1 ≤ 2 * Real.pi * (2 * (n : ℝ) + 1) := by
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [Real.two_le_pi]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [trigPolySubspace_def] at hP
    have hex_const : ∃ c : ℂ, ∀ x : AddCircle T, P x = c := by
      induction hP using Submodule.span_induction with
      | mem _ hf =>
        rcases hf with ⟨k, hk, rfl⟩
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        have hk0 : k = 0 := by omega
        subst hk0; exact ⟨1, fun x ↦ by simp⟩
      | zero => exact ⟨0, fun _ ↦ rfl⟩
      | add _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨c₁, hc₁⟩; rcases ih₂ with ⟨c₂, hc₂⟩
        exact ⟨c₁ + c₂, fun x ↦ by simp [hc₁ x, hc₂ x]⟩
      | smul a _ _ ih =>
        rcases ih with ⟨c, hc⟩
        exact ⟨a * c, fun x ↦ by simp [hc x]⟩
    rcases hex_const with ⟨c, hP_const⟩
    have hP_norm : ‖P‖ = ‖c‖ := by
      refine le_antisymm ?_ ?_
      · rw [ContinuousMap.norm_le _ (norm_nonneg c)]; intro x; rw [hP_const x]
      · simpa [hP_const 0] using P.norm_coe_le_norm 0
    have hLp_norm : (eLpNorm P (ENNReal.ofReal q) haarAddCircle).toReal = ‖c‖ := by
      rw [toReal_eLpNorm_ofReal_eq_integral_rpow haarAddCircle P hq_pos]
      simp_rw [hP_const]
      rw [integral_const, probReal_univ, one_smul, one_div,
        Real.rpow_rpow_inv (norm_nonneg c) hq_pos.ne']
    rw [hP_norm, hLp_norm]
    have hpow_ge : 1 ≤ (2 * Real.pi * (2 * ((0 : ℕ) : ℝ) + 1)) ^ (1 / q) :=
      Real.one_le_rpow (by simpa using hbase_ge) (by positivity)
    calc ‖c‖ = 1 * 1 * ‖c‖ := by ring
      _ ≤ 2 * (2 * Real.pi * (2 * ((0 : ℕ) : ℝ) + 1)) ^ (1 / q) * ‖c‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) hpow_ge zero_le_one (by norm_num))
            (norm_nonneg c)
  · rcases eq_or_ne ‖P‖ 0 with hM0 | hM_ne
    · rw [hM0]
      exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (by positivity) _))
        ENNReal.toReal_nonneg
    · have hM_pos : 0 < ‖P‖ := lt_of_le_of_ne (norm_nonneg P) hM_ne.symm
      have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hT_pos : 0 < T := hT.out
      obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        P.continuous.norm.continuousOn
      have hP_x₀ : ‖P x₀‖ = ‖P‖ := by
        refine le_antisymm (P.norm_coe_le_norm x₀) ?_
        rw [ContinuousMap.norm_le _ (norm_nonneg (P x₀))]
        intro x; exact hx₀_max (Set.mem_univ x)
      obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk'_surjective _ x₀
      change ‖P (t₀ : AddCircle T)‖ = ‖P‖ at hP_x₀
      set δ : ℝ := T / (4 * Real.pi * (n : ℝ))
      have hδ_pos : 0 < δ := by positivity
      have h2δ_le : t₀ + δ ≤ (t₀ - δ) + T := by
        have h1 : 1 ≤ 2 * Real.pi * (n : ℝ) := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith [Real.two_le_pi]
        have hdiv : T / (2 * Real.pi * (n : ℝ)) ≤ T :=
          div_le_self hT_pos.le h1
        have h2δ : (t₀ + δ) - (t₀ - δ) = T / (2 * Real.pi * (n : ℝ)) := by
          dsimp only [δ]; field_simp [Real.pi_ne_zero, hn_pos.ne']; ring
        linarith
      have hhalf_le : ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), ‖P‖ / 2 ≤ ‖P (t : AddCircle T)‖ := by
        intro t ht
        have hderiv_bound : ∀ s ∈ Set.Icc (t₀ - δ) (t₀ + δ),
            ‖(trigPolyDeriv (T := T) n ⟨P, hP⟩ : C(AddCircle T, ℂ)) (s : AddCircle T)‖ ≤
              (2 * Real.pi * (n : ℝ) / T) * ‖P‖ := fun s _ ↦
          ((trigPolyDeriv (T := T) n ⟨P, hP⟩ : C(AddCircle T, ℂ)).norm_coe_le_norm _).trans
            (norm_trigPolyDeriv_le n ⟨P, hP⟩)
        have ht₀_mem : t₀ ∈ Set.Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
        have hmvt := (convex_Icc (t₀ - δ) (t₀ + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s _ ↦ (hasDerivAt_coe_trigPoly ⟨P, hP⟩ s).hasDerivWithinAt) hderiv_bound
          ht₀_mem ht
        have hdist : ‖t - t₀‖ ≤ δ := by
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
        have hdiff : ‖P (t : AddCircle T) - P (t₀ : AddCircle T)‖ ≤ ‖P‖ / 2 := by
          refine hmvt.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq ?_)
          dsimp only [δ]; field_simp [hT_pos.ne', Real.pi_ne_zero, hn_pos.ne']; ring
        have hsplit : P (t₀ : AddCircle T) =
            P (t : AddCircle T) - (P (t : AddCircle T) - P (t₀ : AddCircle T)) := by ring
        have htri : ‖P (t₀ : AddCircle T)‖ ≤
            ‖P (t : AddCircle T)‖ + ‖P (t : AddCircle T) - P (t₀ : AddCircle T)‖ := by
          calc ‖P (t₀ : AddCircle T)‖
              = ‖P (t : AddCircle T) - (P (t : AddCircle T) - P (t₀ : AddCircle T))‖ :=
                congrArg norm hsplit
            _ ≤ ‖P (t : AddCircle T)‖ + ‖P (t : AddCircle T) - P (t₀ : AddCircle T)‖ :=
                norm_sub_le _ _
        linarith [hP_x₀]
      set S : Set (AddCircle T) := ((↑) : ℝ → AddCircle T) '' Set.Ioc (t₀ - δ) (t₀ + δ)
      have hS_meas : MeasurableSet S := by
        let E : Set (Set.Ioc (t₀ - δ) ((t₀ - δ) + T)) := Subtype.val ⁻¹' Set.Ioc (t₀ - δ) (t₀ + δ)
        have hE : MeasurableSet E := measurableSet_Ioc.preimage measurable_subtype_coe
        have hpre : (equivIoc T (t₀ - δ)) ⁻¹' E = S := by
          ext x; constructor
          · intro hx; exact ⟨(equivIoc T (t₀ - δ) x : ℝ), hx, coe_equivIoc⟩
          · rintro ⟨t, ht, rfl⟩
            change ((equivIoc T (t₀ - δ) (t : AddCircle T) : ℝ)) ∈ Set.Ioc (t₀ - δ) (t₀ + δ)
            rw [equivIoc_coe_eq ⟨ht.1, ht.2.trans h2δ_le⟩]; exact ht
        rw [← hpre]; exact (measurableEquivIoc (T := T) (t₀ - δ)).measurable hE
      have hS_haar : haarAddCircle S = ENNReal.ofReal (1 / (2 * Real.pi * (n : ℝ))) := by
        rw [haarAddCircle_coe_image_Ioc h2δ_le]
        congr 1; dsimp only [δ]; field_simp [hT_pos.ne', Real.pi_ne_zero, hn_pos.ne']; ring
      have hint_P : Integrable (fun x : AddCircle T ↦ ‖P x‖ ^ q) haarAddCircle :=
        (P.continuous.norm.rpow_const fun _ ↦ Or.inr hq_pos.le).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hset_int : (‖P‖ / 2) ^ q * (1 / (2 * Real.pi * (n : ℝ))) ≤
          ∫ x : AddCircle T, ‖P x‖ ^ q ∂haarAddCircle := by
        have hconst_int : ∫ _ in S, (‖P‖ / 2) ^ q ∂haarAddCircle =
            (‖P‖ / 2) ^ q * (1 / (2 * Real.pi * (n : ℝ))) := by
          rw [setIntegral_const, Measure.real, hS_haar,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
        rw [← hconst_int]
        refine (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top haarAddCircle S))
          hint_P.integrableOn hS_meas ?_).trans
          (setIntegral_le_integral hint_P (Filter.Eventually.of_forall fun x ↦
            Real.rpow_nonneg (norm_nonneg _) _))
        rintro x ⟨t, ht, rfl⟩
        exact Real.rpow_le_rpow (by positivity) (hhalf_le t (Set.Ioc_subset_Icc_self ht)) hq_pos.le
      have hmul_int : (‖P‖ / 2) ^ q ≤
          (2 * Real.pi * (n : ℝ)) * ∫ x : AddCircle T, ‖P x‖ ^ q ∂haarAddCircle := by
        have h1 := mul_le_mul_of_nonneg_left hset_int (by positivity : 0 ≤ 2 * Real.pi * (n : ℝ))
        refine le_trans ?_ h1
        have hcancel : (2 * Real.pi * (n : ℝ)) * ((‖P‖ / 2) ^ q * (1 / (2 * Real.pi * (n : ℝ)))) =
            (‖P‖ / 2) ^ q := by field_simp [Real.pi_ne_zero, hn_pos.ne']
        exact hcancel.ge
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hmul_int
        (by positivity : 0 ≤ 1 / q)
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
        Real.mul_rpow (by positivity) (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← toReal_eLpNorm_ofReal_eq_integral_rpow haarAddCircle P hq_pos] at hrpow
      have hmono_n : (2 * Real.pi * (n : ℝ)) ^ (1 / q) ≤
          (2 * Real.pi * (2 * (n : ℝ) + 1)) ^ (1 / q) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by positivity)
      calc ‖P‖ = 2 * (‖P‖ / 2) := by ring
        _ ≤ 2 * ((2 * Real.pi * (n : ℝ)) ^ (1 / q) *
              (eLpNorm P (ENNReal.ofReal q) haarAddCircle).toReal) :=
            mul_le_mul_of_nonneg_left hrpow zero_le_two
        _ ≤ 2 * ((2 * Real.pi * (2 * (n : ℝ) + 1)) ^ (1 / q) *
              (eLpNorm P (ENNReal.ofReal q) haarAddCircle).toReal) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hmono_n ENNReal.toReal_nonneg) zero_le_two
        _ = 2 * (2 * Real.pi * (2 * (n : ℝ) + 1)) ^ (1 / q) *
              (eLpNorm P (ENNReal.ofReal q) haarAddCircle).toReal := by ring

/-- **General `(p, q)` univariate trigonometric Nikolskii inequality** (`1 ≤ p ≤ q ≤ ∞`) on
`AddCircle T`: for every `P ∈ trigPolySubspace T n` and `1 ≤ p ≤ q`, `(eLpNorm P q
haarAddCircle).toReal ≤ 2 * (2 * Real.pi * (2 * n + 1)) ^ (p.toReal⁻¹ - q.toReal⁻¹) *
(eLpNorm P p haarAddCircle).toReal`. -/
theorem eLpNorm_le_nikolskii_of_mem_trigPolySubspace {n : ℕ} {P : C(AddCircle T, ℂ)}
    (hP : P ∈ trigPolySubspace T n) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    (eLpNorm P q haarAddCircle).toReal ≤
      2 * (2 * Real.pi * (2 * (n : ℝ) + 1)) ^ (p.toReal⁻¹ - q.toReal⁻¹) *
        (eLpNorm P p haarAddCircle).toReal :=
  eLpNorm_le_of_norm_le_rpow haarAddCircle P one_le_two
    (by have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith [Real.two_le_pi])
    (fun _ hr ↦ norm_le_nikolskii_of_mem_trigPolySubspace hP hr) hp hpq

end Univariate

section Multivariate

/-- Multivariate trigonometric polynomial subspace of coordinate degree at most `n` on
`Fin d → AddCircle T`. -/
def mvTrigPolySubspace (T : ℝ) (d n : ℕ) : Submodule ℂ C(Fin d → AddCircle T, ℂ) :=
  Submodule.span ℂ
    ((fun k : Fin d → Finset.Icc (-(n : ℤ)) n ↦
        (⟨fun x : Fin d → AddCircle T ↦ ∏ i : Fin d, fourier (T := T) (k i).1 (x i),
          by fun_prop⟩ : C(Fin d → AddCircle T, ℂ))) '' Set.univ)

/-- Definitional equation for `AddCircle.mvTrigPolySubspace`. -/
theorem mvTrigPolySubspace_def (T : ℝ) (d n : ℕ) : mvTrigPolySubspace T d n =
    Submodule.span ℂ
      ((fun k : Fin d → Finset.Icc (-(n : ℤ)) n ↦
          (⟨fun x : Fin d → AddCircle T ↦ ∏ i : Fin d, fourier (T := T) (k i).1 (x i),
            by fun_prop⟩ : C(Fin d → AddCircle T, ℂ))) '' Set.univ) := by rfl

/-- Every tensor product of Fourier modes `∏ i, fourier (k i) (x i)` with `|k i| ≤ n` belongs to
`mvTrigPolySubspace T d n`. -/
theorem prod_fourier_mem_mvTrigPolySubspace {T : ℝ} {d n : ℕ} {k : Fin d → ℤ}
    (hk : ∀ i : Fin d, |k i| ≤ (n : ℤ)) :
    (⟨fun x : Fin d → AddCircle T ↦ ∏ i : Fin d, fourier (T := T) (k i) (x i),
      by fun_prop⟩ : C(Fin d → AddCircle T, ℂ)) ∈ mvTrigPolySubspace T d n :=
  Submodule.subset_span
    ⟨fun i ↦ ⟨k i, Finset.mem_Icc.mpr (abs_le.mp (hk i))⟩, Set.mem_univ _, rfl⟩

private lemma sliceHead_mem_trigPolySubspace {T : ℝ} {d n : ℕ}
    {P : C(Fin (d + 1) → AddCircle T, ℂ)} (hP : P ∈ mvTrigPolySubspace T (d + 1) n)
    (y : Fin d → AddCircle T) :
    (⟨fun t : AddCircle T ↦ P (Fin.cons t y), by fun_prop⟩ : C(AddCircle T, ℂ)) ∈
      trigPolySubspace T n := by
  induction hP using Submodule.span_induction with
  | mem _ hf =>
    rcases hf with ⟨k, _, rfl⟩
    simp only [ContinuousMap.coe_mk]
    have heq : (⟨fun t : AddCircle T ↦
        ∏ i : Fin (d + 1), fourier (T := T) (k i).1 ((Fin.cons t y : Fin (d + 1) → AddCircle T) i),
          by fun_prop⟩ : C(AddCircle T, ℂ)) =
        (∏ j : Fin d, fourier (T := T) (k j.succ).1 (y j)) • fourier (T := T) (k 0).1 := by
      ext t; simp [Fin.prod_univ_succ, mul_comm]
    rw [heq]
    exact Submodule.smul_mem _ _
      (fourier_mem_trigPolySubspace (abs_le.mpr (Finset.mem_Icc.mp (k 0).2)))
  | zero => convert (trigPolySubspace T n).zero_mem using 1; ext t; rfl
  | add f g _ _ ihf ihg => convert Submodule.add_mem _ ihf ihg
  | smul c f _ ihf => convert Submodule.smul_mem _ c ihf

private lemma sliceTail_mem_mvTrigPolySubspace {T : ℝ} {d n : ℕ}
    {P : C(Fin (d + 1) → AddCircle T, ℂ)} (hP : P ∈ mvTrigPolySubspace T (d + 1) n)
    (t : AddCircle T) :
    (⟨fun y : Fin d → AddCircle T ↦ P (Fin.cons t y), by fun_prop⟩ :
      C(Fin d → AddCircle T, ℂ)) ∈ mvTrigPolySubspace T d n := by
  induction hP using Submodule.span_induction with
  | mem _ hf =>
    rcases hf with ⟨k, _, rfl⟩
    simp only [ContinuousMap.coe_mk]
    have heq : (⟨fun y : Fin d → AddCircle T ↦
        ∏ i : Fin (d + 1), fourier (T := T) (k i).1 ((Fin.cons t y : Fin (d + 1) → AddCircle T) i),
          by fun_prop⟩ : C(Fin d → AddCircle T, ℂ)) =
        fourier (T := T) (k 0).1 t •
          ⟨fun y : Fin d → AddCircle T ↦ ∏ j : Fin d, fourier (T := T) (k j.succ).1 (y j),
            by fun_prop⟩ := by
      ext y; simp [Fin.prod_univ_succ]
    rw [heq]
    exact Submodule.smul_mem _ _
      (prod_fourier_mem_mvTrigPolySubspace fun j ↦ abs_le.mpr (Finset.mem_Icc.mp (k j.succ).2))
  | zero => convert (mvTrigPolySubspace T d n).zero_mem using 1; ext y; rfl
  | add f g _ _ ihf ihg => convert Submodule.add_mem _ ihf ihg
  | smul c f _ ihf => convert Submodule.smul_mem _ c ihf

private lemma norm_rpow_le_nikolskii_pi {T : ℝ} [hT : Fact (0 < T)] (d n : ℕ)
    {P : C(Fin d → AddCircle T, ℂ)} (hP : P ∈ mvTrigPolySubspace T d n)
    {q : ℝ} (hq : 1 ≤ q) :
    ‖P‖ ^ q ≤ (2 ^ q * (2 * Real.pi * (2 * (n : ℝ) + 1))) ^ d *
      ∫ x, ‖P x‖ ^ q ∂(Measure.pi fun _ : Fin d ↦ haarAddCircle) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  set A : ℝ := 2 ^ q * (2 * Real.pi * (2 * (n : ℝ) + 1))
  have hA_nonneg : 0 ≤ A := by positivity
  induction d with
  | zero =>
    have hP_norm : ‖P‖ = ‖P default‖ := by
      refine le_antisymm ?_ (P.norm_coe_le_norm default)
      rw [ContinuousMap.norm_le _ (norm_nonneg (P default))]
      intro x; rw [Subsingleton.elim x default]
    have hint_eq :
        ∫ x, ‖P x‖ ^ q ∂(Measure.pi fun _ : Fin 0 ↦ haarAddCircle) = ‖P default‖ ^ q := by
      simp_rw [show ∀ x : Fin 0 → AddCircle T, ‖P x‖ ^ q = ‖P default‖ ^ q from
        fun x ↦ by rw [Subsingleton.elim x default]]
      rw [integral_const, probReal_univ, one_smul]
    rw [hP_norm, hint_eq, pow_zero, one_mul]
  | succ r ih =>
    let μr : Measure (Fin r → AddCircle T) := Measure.pi fun _ : Fin r ↦ haarAddCircle
    let μr1 : Measure (Fin (r + 1) → AddCircle T) :=
      Measure.pi fun _ : Fin (r + 1) ↦ haarAddCircle
    have hint_full : Integrable (fun w ↦ ‖P w‖ ^ q) μr1 :=
      (P.continuous.norm.rpow_const fun _ ↦ Or.inr hq_pos.le).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hpt : ∀ w : Fin (r + 1) → AddCircle T,
        ‖P w‖ ^ q ≤ A ^ (r + 1) * ∫ z, ‖P z‖ ^ q ∂μr1 := by
      intro w
      set t₀ : AddCircle T := w 0
      set y₀ : Fin r → AddCircle T := Fin.tail w
      have hw_eq : Fin.cons t₀ y₀ = w := Fin.cons_self_tail w
      let gHead : C(AddCircle T, ℂ) := ⟨fun t ↦ P (Fin.cons t y₀), by fun_prop⟩
      have h1d_norm := norm_le_nikolskii_of_mem_trigPolySubspace
        (sliceHead_mem_trigPolySubspace hP y₀) hq
      have h1d_pow := Real.rpow_le_rpow (norm_nonneg gHead) h1d_norm hq_pos.le
      rw [Real.mul_rpow (mul_nonneg zero_le_two (Real.rpow_nonneg (by positivity) _))
        ENNReal.toReal_nonneg, Real.mul_rpow zero_le_two (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one,
        toReal_eLpNorm_ofReal_eq_integral_rpow haarAddCircle gHead hq_pos,
        ← Real.rpow_mul (integral_nonneg fun s ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel hq_pos.ne', Real.rpow_one] at h1d_pow
      have h_pt_slice (s : AddCircle T) :
          ‖P (Fin.cons s y₀)‖ ^ q ≤ A ^ r * ∫ z, ‖P (Fin.cons s z)‖ ^ q ∂μr := by
        let gTail : C(Fin r → AddCircle T, ℂ) := ⟨fun z ↦ P (Fin.cons s z), by fun_prop⟩
        have hsub : ‖P (Fin.cons s y₀)‖ ^ q ≤ ‖gTail‖ ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) (gTail.norm_coe_le_norm y₀) hq_pos.le
        exact hsub.trans (ih (sliceTail_mem_mvTrigPolySubspace hP s))
      have hint_lhs : Integrable (fun s : AddCircle T ↦ ‖P (Fin.cons s y₀)‖ ^ q) haarAddCircle :=
        (gHead.continuous.norm.rpow_const fun _ ↦ Or.inr hq_pos.le).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hprod_int : Integrable
          (fun p : AddCircle T × (Fin r → AddCircle T) ↦ ‖P (Fin.cons p.1 p.2)‖ ^ q)
          (haarAddCircle.prod μr) := by
        have hmp := measurePreserving_piFinSuccAbove
          (fun _ : Fin (r + 1) ↦ (haarAddCircle : Measure (AddCircle T))) 0
        have hint_symm := (hmp.symm.integrable_comp_emb
          (MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (r + 1) ↦ AddCircle T) 0).symm.measurableEmbedding).mpr hint_full
        simpa [Function.comp_def,
          MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons] using hint_symm
      have hint_rhs : Integrable
          (fun s : AddCircle T ↦ A ^ r * ∫ z, ‖P (Fin.cons s z)‖ ^ q ∂μr) haarAddCircle :=
        (hprod_int.integral_prod_left).const_mul (A ^ r)
      have h_int_s : ∫ s : AddCircle T, ‖P (Fin.cons s y₀)‖ ^ q ∂haarAddCircle ≤
          A ^ r * ∫ s : AddCircle T, ∫ z, ‖P (Fin.cons s z)‖ ^ q ∂μr ∂haarAddCircle := by
        simpa only [integral_const_mul] using integral_mono hint_lhs hint_rhs h_pt_slice
      have h_fubini : ∫ s : AddCircle T, ∫ z, ‖P (Fin.cons s z)‖ ^ q ∂μr ∂haarAddCircle =
          ∫ z, ‖P z‖ ^ q ∂μr1 := by
        rw [← integral_prod _ hprod_int]
        have hmp := measurePreserving_piFinSuccAbove
          (fun _ : Fin (r + 1) ↦ (haarAddCircle : Measure (AddCircle T))) 0
        simpa [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons] using
          hmp.symm.integral_comp' (fun w ↦ ‖P w‖ ^ q)
      have h0 : ‖P w‖ ^ q ≤ ‖gHead‖ ^ q := by
        rw [← hw_eq]
        exact Real.rpow_le_rpow (norm_nonneg _) (gHead.norm_coe_le_norm t₀) hq_pos.le
      calc ‖P w‖ ^ q
          ≤ ‖gHead‖ ^ q := h0
        _ ≤ A * ∫ s : AddCircle T, ‖P (Fin.cons s y₀)‖ ^ q ∂haarAddCircle := h1d_pow
        _ ≤ A * (A ^ r * ∫ s : AddCircle T, ∫ z, ‖P (Fin.cons s z)‖ ^ q ∂μr ∂haarAddCircle) :=
            mul_le_mul_of_nonneg_left h_int_s hA_nonneg
        _ = A ^ (r + 1) * ∫ z, ‖P z‖ ^ q ∂μr1 := by
            rw [h_fubini]; dsimp only [A]; rw [pow_succ']; ring
    set R : ℝ := (A ^ (r + 1) * ∫ z, ‖P z‖ ^ q ∂μr1) ^ (1 / q)
    have hP_le_R : ‖P‖ ≤ R := by
      rw [ContinuousMap.norm_le _ (Real.rpow_nonneg (mul_nonneg (pow_nonneg hA_nonneg _)
        (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)) _)]
      intro w
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hpt w)
        (by positivity : 0 ≤ 1 / q)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h1
    exact (Real.rpow_le_rpow (norm_nonneg P) hP_le_R hq_pos.le).trans_eq
      (by rw [← Real.rpow_mul (mul_nonneg (pow_nonneg hA_nonneg _)
        (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)),
        one_div_mul_cancel hq_pos.ne', Real.rpow_one])

/-- **Multivariate trigonometric Nikolskii inequality** (`L^∞` vs `L^q`, `1 ≤ q < ∞`) on
`Fin d → AddCircle T`: for every `P ∈ mvTrigPolySubspace T d n` and `1 ≤ q`, `‖P‖ ≤ (2 * (2 *
Real.pi * (2 * n + 1)) ^ (1 / q)) ^ d * (eLpNorm P (ENNReal.ofReal q) (Measure.pi fun _ : Fin d ↦
haarAddCircle)).toReal`. -/
theorem norm_le_nikolskii_pi {T : ℝ} [hT : Fact (0 < T)] {d n : ℕ}
    {P : C(Fin d → AddCircle T, ℂ)} (hP : P ∈ mvTrigPolySubspace T d n)
    {q : ℝ} (hq : 1 ≤ q) :
    ‖P‖ ≤ (2 * (2 * Real.pi * (2 * (n : ℝ) + 1)) ^ (1 / q)) ^ d *
      (eLpNorm P (ENNReal.ofReal q) (Measure.pi fun _ : Fin d ↦ haarAddCircle)).toReal := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let μ : Measure (Fin d → AddCircle T) := Measure.pi fun _ : Fin d ↦ haarAddCircle
  set B : ℝ := 2 * Real.pi * (2 * (n : ℝ) + 1)
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg P) _)
    (norm_rpow_le_nikolskii_pi d n hP hq) (by positivity : 0 ≤ 1 / q)
  have hconst : ((2 ^ q * B) ^ d) ^ (1 / q) = (2 * B ^ (1 / q)) ^ d := by
    calc ((2 ^ q * B) ^ d) ^ (1 / q)
        = ((2 ^ q * B) ^ (d : ℝ)) ^ (1 / q) := by rw [Real.rpow_natCast]
      _ = (2 ^ q * B) ^ ((d : ℝ) * (1 / q)) := by rw [← Real.rpow_mul (by positivity)]
      _ = (2 ^ q * B) ^ ((1 / q) * (d : ℝ)) := by rw [mul_comm (d : ℝ) (1 / q)]
      _ = ((2 ^ q * B) ^ (1 / q)) ^ (d : ℝ) := by rw [Real.rpow_mul (by positivity)]
      _ = ((2 ^ q * B) ^ (1 / q)) ^ d := by rw [Real.rpow_natCast]
      _ = ((2 ^ q) ^ (1 / q) * B ^ (1 / q)) ^ d := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = (2 * B ^ (1 / q)) ^ d := by
          rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  rw [← Real.rpow_mul (norm_nonneg P), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _),
    hconst, ← toReal_eLpNorm_ofReal_eq_integral_rpow μ P hq_pos] at h1
  exact h1

/-- **General `(p, q)` multivariate trigonometric Nikolskii inequality** (`1 ≤ p ≤ q ≤ ∞`) on
`Fin d → AddCircle T`: for every `P ∈ mvTrigPolySubspace T d n` and `1 ≤ p ≤ q`, `(eLpNorm P q
μ).toReal ≤ (2 * (2 * Real.pi * (2 * n + 1)) ^ (p.toReal⁻¹ - q.toReal⁻¹)) ^ d * (eLpNorm P p
μ).toReal`. -/
theorem eLpNorm_le_nikolskii_pi {T : ℝ} [hT : Fact (0 < T)] {d n : ℕ}
    {P : C(Fin d → AddCircle T, ℂ)} (hP : P ∈ mvTrigPolySubspace T d n)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    (eLpNorm P q (Measure.pi fun _ : Fin d ↦ haarAddCircle)).toReal ≤
      (2 * (2 * Real.pi * (2 * (n : ℝ) + 1)) ^ (p.toReal⁻¹ - q.toReal⁻¹)) ^ d *
        (eLpNorm P p (Measure.pi fun _ : Fin d ↦ haarAddCircle)).toReal := by
  set B : ℝ := 2 * Real.pi * (2 * (n : ℝ) + 1)
  have hB : 1 ≤ B := by have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith [Real.two_le_pi]
  have h := eLpNorm_le_of_norm_le_rpow (Measure.pi fun _ : Fin d ↦ haarAddCircle) P
    (one_le_pow₀ one_le_two) (one_le_pow₀ hB)
    (fun r hr ↦ by
      have hnik := norm_le_nikolskii_pi hP hr
      have hconst : (2 * B ^ (1 / r)) ^ d = 2 ^ d * (B ^ d) ^ (1 / r) := by
        rw [mul_pow, ← Real.rpow_natCast (B ^ (1 / r)) d, ← Real.rpow_mul (by positivity),
          mul_comm (1 / r) (d : ℝ), Real.rpow_natCast_mul (by positivity)]
      rwa [hconst] at hnik) hp hpq
  have hconst2 : (2 * B ^ (p.toReal⁻¹ - q.toReal⁻¹)) ^ d =
      2 ^ d * (B ^ d) ^ (p.toReal⁻¹ - q.toReal⁻¹) := by
    rw [mul_pow, ← Real.rpow_natCast (B ^ _) d, ← Real.rpow_mul (by positivity),
      mul_comm _ (d : ℝ), Real.rpow_natCast_mul (by positivity)]
  rwa [hconst2]

end Multivariate

end AddCircle
