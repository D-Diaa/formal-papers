module

public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleProdTree

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Uniform Laplace Tail Bounds for Product Ruelle Cascades

Establishes the uniform power-law decay bound `ruelleProd_exp_neg_le` for vector-valued
product Ruelle cascades `ruelleTreeZProd`.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Uniform large-`t` Laplace tail decay for `ruelleTreeZProd` -/

section ProdLaplaceTailBound

private lemma exp_neg_le_rpow' {p u : ℝ} (hp : 0 ≤ p) (hu : 0 < u) :
    Real.exp (-u) ≤ ((Nat.ceil p + 1 : ℕ) : ℝ) ^ (Nat.ceil p + 1) * u ^ (-p) := by
  set n : ℕ := Nat.ceil p + 1
  have hn1 : 1 ≤ n := by omega
  have hnp_cast : p ≤ (n : ℝ) := (Nat.le_ceil p).trans (by exact_mod_cast Nat.le_succ _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hnn_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hn1)
  rcases lt_or_ge u 1 with hu1 | hu1
  · have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hup : 1 ≤ u ^ (-p) := by
      have := Real.rpow_le_rpow_of_exponent_ge hu hu1.le (neg_nonpos.mpr hp)
      simpa using this
    exact hexp.trans (by nlinarith)
  · have hadd : 1 + u / (n : ℝ) ≤ Real.exp (u / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (u / (n : ℝ))]
    have hpow : (u / (n : ℝ)) ^ n ≤ Real.exp u := by
      have h1 : u / (n : ℝ) ≤ 1 + u / (n : ℝ) := by linarith
      have hpow1 := pow_le_pow_left₀ (by positivity) (h1.trans hadd) n
      rw [← Real.exp_nat_mul] at hpow1
      have harg : (n : ℝ) * (u / (n : ℝ)) = u := by field_simp [hn_pos.ne']
      rwa [harg] at hpow1
    have hexp_le : Real.exp (-u) ≤ ((u / (n : ℝ)) ^ n)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (pow_pos (div_pos hu hn_pos) n) hpow
    have hinv : ((u / (n : ℝ)) ^ n)⁻¹ = (n : ℝ) ^ n * u ^ (-(n : ℝ)) := by
      rw [div_pow, inv_div, div_eq_mul_inv, Real.rpow_neg hu.le, Real.rpow_natCast]
    have hup_le : u ^ (-(n : ℝ)) ≤ u ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    exact hexp_le.trans (hinv ▸ mul_le_mul_of_nonneg_left hup_le (by positivity))

private lemma gaussianReal_box_pos (N : ℕ) :
    0 < (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).real
      (Set.univ.pi fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1) := by
  have h1 : (gaussianReal 0 1) (Set.Icc (-1 : ℝ) 1) ≠ 0 := by
    intro h0
    have hv := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    rw [Real.volume_Icc] at hv
    norm_num at hv
  have h1_pos : 0 < (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos h1 (measure_ne_top _ _)
  rw [Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_pos (by simpa [Measure.real_def] using h1_pos) N

/-- Uniform large-`t` power-law decay of `𝔼[exp (-t * ruelleTreeZProd)]` across all branching
vectors `B` with `PosBranching B`, for every exponent `p ≥ 0`. -/
theorem ruelleProd_exp_neg_le (N : ℕ) :
    ∀ {k : ℕ} (m a : Fin k → ℝ) {G : ℝ → ℝ} {A C : ℝ},
      StrictRuelleWeights m → AdmissibleLeaf G A C →
      ∀ p : ℝ, 0 ≤ p →
        ∃ K M : ℝ, 0 ≤ K ∧ 0 ≤ M ∧
          ∀ (B : Fin k → ℕ), PosBranching B → ∀ (x : Fin N → ℝ) (t : ℝ), 0 < t →
            (∫ ω : RuelleProdState N k B,
                Real.exp (-t * ruelleTreeZProd N m a B G x ω.1 ω.2)
                ∂ruelleProdMeasure N k B) ≤
              K * Real.exp (M * ∑ i : Fin N, |x i|) * t ^ (-p)
  | 0, _, _, G, A, C, _, hG, p, hp => by
      set C_exp : ℝ := ((Nat.ceil p + 1 : ℕ) : ℝ) ^ (Nat.ceil p + 1)
      refine ⟨C_exp * Real.exp ((N : ℝ) * p * max A 0), p * C,
        mul_nonneg (by positivity) (Real.exp_pos _).le, mul_nonneg hp hG.2.1,
        fun B _ x t ht ↦ ?_⟩
      simp_rw [ruelleTreeZProd_zero]
      rw [integral_const_ruelleProd]
      have hprod_pos : 0 < ∏ i : Fin N, G (x i) :=
        Finset.prod_pos fun i _ ↦ admissibleLeaf_pos hG (x i)
      have hexp := exp_neg_le_rpow' hp (mul_pos ht hprod_pos)
      rw [Real.mul_rpow ht.le hprod_pos.le] at hexp
      have hG_low :
          Real.exp (-((N : ℝ) * A + C * ∑ i : Fin N, |x i|)) ≤ ∏ i : Fin N, G (x i) := by
        calc Real.exp (-((N : ℝ) * A + C * ∑ i : Fin N, |x i|))
            = Real.exp (∑ i : Fin N, (-A - C * |x i|)) := by
              congr 1
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.mul_sum]
              ring
          _ = ∏ i : Fin N, Real.exp (-A - C * |x i|) := Real.exp_sum _ _
          _ ≤ ∏ i : Fin N, G (x i) :=
              Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le) fun i _ ↦ (hG.2.2 (x i)).1
      have hG_rpow : (∏ i : Fin N, G (x i)) ^ (-p) ≤
          Real.exp ((N : ℝ) * p * max A 0) * Real.exp (p * C * ∑ i : Fin N, |x i|) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hG_low (neg_nonpos.mpr hp)
        rw [← Real.exp_mul] at h1
        have hex : (-((N : ℝ) * A + C * ∑ i : Fin N, |x i|)) * (-p) ≤
            (N : ℝ) * p * max A 0 + p * C * ∑ i : Fin N, |x i| := by
          have hA : A ≤ max A 0 := le_max_left _ _
          have hpN : 0 ≤ (N : ℝ) * p := mul_nonneg (Nat.cast_nonneg N) hp
          nlinarith
        exact h1.trans ((Real.exp_le_exp.mpr hex).trans_eq (Real.exp_add _ _))
      calc Real.exp (-t * ∏ i : Fin N, G (x i))
          = Real.exp (-(t * ∏ i : Fin N, G (x i))) := by ring_nf
        _ ≤ C_exp * (t ^ (-p) * (∏ i : Fin N, G (x i)) ^ (-p)) := hexp
        _ ≤ C_exp * (t ^ (-p) *
              (Real.exp ((N : ℝ) * p * max A 0) * Real.exp (p * C * ∑ i : Fin N, |x i|))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_rpow (by positivity))
              (by positivity)
        _ = (C_exp * Real.exp ((N : ℝ) * p * max A 0)) *
              Real.exp (p * C * ∑ i : Fin N, |x i|) * t ^ (-p) := by ring
  | k + 1, m, a, G, A, C, hm, hG, p, hp => by
      let m' : Fin k → ℝ := fun r ↦ m r.succ
      let a' : Fin k → ℝ := fun r ↦ a r.succ
      have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
      have hm0 : 0 < m 0 := (hm.1 0).1
      set q : ℝ := max (2 * p) 1
      have hq_nn : 0 ≤ q := le_trans zero_le_one (le_max_right _ _)
      have h2p_le_q : 2 * p ≤ q := le_max_left _ _
      obtain ⟨K_sub, M_sub, hK_nn, hM_nn, hsub⟩ := ruelleProd_exp_neg_le N m' a' hm' hG q hq_nn
      let μG : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
      let S_box : Set (Fin N → ℝ) := Set.univ.pi fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1
      have hS_box_meas : MeasurableSet S_box :=
        MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      set I₁ : ℝ :=
        ∫ z : Fin N → ℝ, Real.exp (M_sub * |a 0| * ∑ i : Fin N, |z i|) ∂μG
      have hI₁_int : Integrable (fun z : Fin N → ℝ ↦
          Real.exp (M_sub * |a 0| * ∑ i : Fin N, |z i|)) μG :=
        prod_exp_abs_integrable N (M_sub * |a 0|)
      have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
      set c₀ : ℝ := (1 / 2 : ℝ) * μG.real S_box
      have hc₀_pos : 0 < c₀ := mul_pos (by norm_num) (gaussianReal_box_pos N)
      set r : ℝ := 2 * p / m 0
      have hr_nn : 0 ≤ r := div_nonneg (by positivity) hm0.le
      set C_exp : ℝ := ((Nat.ceil r + 1 : ℕ) : ℝ) ^ (Nat.ceil r + 1)
      set K : ℝ := max 1 (max (K_sub * I₁)
        (max (2 * K_sub * Real.exp (M_sub * |a 0| * (N : ℝ))) (C_exp * c₀ ^ (-r))))
      have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨K, M_sub, hK_pos.le, hM_nn, fun B hB x t ht ↦ ?_⟩
      have hLHS_le_one :
          (∫ ω : RuelleProdState N (k + 1) B,
              Real.exp (-t * ruelleTreeZProd N m a B G x ω.1 ω.2)
              ∂ruelleProdMeasure N (k + 1) B) ≤ 1 := by
        have hint := integrable_ruelleTreeZProd_exp_neg m a B hG.1
          (admissibleLeaf_pos hG) hB x ht.le
        refine (integral_mono_ae hint (integrable_const_ruelleProd N B 1) ?_).trans_eq ?_
        · filter_upwards [ae_ruelleTreeZProd_pos N m a B (admissibleLeaf_pos hG) hB x] with ω hω
          rw [Real.exp_le_one_iff]
          nlinarith
        · exact integral_const_ruelleProd N B 1
      rcases le_or_gt t 1 with ht1 | ht1
      · have htp : 1 ≤ t ^ (-p) := by
          simpa using Real.rpow_le_rpow_of_exponent_ge ht ht1 (neg_nonpos.mpr hp)
        have hexp_ge : 1 ≤ Real.exp (M_sub * ∑ i : Fin N, |x i|) :=
          Real.one_le_exp (mul_nonneg hM_nn (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)))
        have h1_le_K : 1 ≤ K := le_max_left _ _
        calc (∫ ω : RuelleProdState N (k + 1) B,
                Real.exp (-t * ruelleTreeZProd N m a B G x ω.1 ω.2)
                ∂ruelleProdMeasure N (k + 1) B)
            ≤ 1 := hLHS_le_one
          _ ≤ K * Real.exp (M_sub * ∑ i : Fin N, |x i|) * t ^ (-p) := by
              have h12 : 1 ≤ K * Real.exp (M_sub * ∑ i : Fin N, |x i|) :=
                one_le_mul_of_one_le_of_one_le h1_le_K hexp_ge
              exact one_le_mul_of_one_le_of_one_le h12 htp
      · let B' := B ∘ Fin.succ
        have hB' : PosBranching B' := posBranching_succ hB
        have hsucc := ruelleProd_exp_neg_succ_eq m a B hG.1 (admissibleLeaf_pos hG) hB x ht.le
        let inner : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦
          ∫ ω' : RuelleProdState N k B', Real.exp (-t * paretoWeight (m 0) (B 0) u *
            ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * z i) ω'.1 ω'.2)
            ∂ruelleProdMeasure N k B'
        let I_val : ℝ :=
          ∫ u : ℝ, (∫ z : Fin N → ℝ, inner u z ∂μG) ∂unitIntervalMeasure
        have hI_nonneg : 0 ≤ I_val :=
          integral_nonneg fun u ↦ integral_nonneg fun z ↦
            integral_nonneg fun ω' ↦ (Real.exp_pos _).le
        have hf_child :=
          integrable_ruelleTreeZProd_exp_neg_child m a B hG.1 (admissibleLeaf_pos hG) hB x ht.le
        let e := MeasurableEquiv.prodAssoc
          (α := ℝ) (β := Fin N → ℝ) (γ := RuelleProdState N k B')
        have hmp := measurePreserving_prodAssoc unitIntervalMeasure μG (ruelleProdMeasure N k B')
        have hf_assoc : Integrable
            (fun q : ℝ × (Fin N → ℝ) × RuelleProdState N k B' ↦
              Real.exp (-t * paretoWeight (m 0) (B 0) q.1 *
                ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * q.2.1 i) q.2.2.1 q.2.2.2))
            (unitIntervalMeasure.prod (μG.prod (ruelleProdMeasure N k B'))) := by
          refine (hmp.integrable_comp_emb e.measurableEmbedding).mp ?_
          exact hf_child.congr (ae_of_all _ fun q ↦ by rcases q with ⟨⟨_, _⟩, _⟩; rfl)
        have hu_joint_int : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
            Integrable (fun p : (Fin N → ℝ) × RuelleProdState N k B' ↦
              Real.exp (-t * paretoWeight (m 0) (B 0) u *
                ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * p.1 i) p.2.1 p.2.2))
              (μG.prod (ruelleProdMeasure N k B')) := by
          intro u hu
          have hsub_m := measurable_ruelleTreeZProd_pair N m' a' B' hG.1
          have harg : Measurable (fun p : (Fin N → ℝ) × RuelleProdState N k B' ↦
              ((fun i : Fin N ↦ x i + a 0 * p.1 i), p.2)) := by
            refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk measurable_snd
            exact measurable_const.add
              (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))
          have hu_meas : Measurable (fun p : (Fin N → ℝ) × RuelleProdState N k B' ↦
              Real.exp (-t * paretoWeight (m 0) (B 0) u *
                ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * p.1 i) p.2.1 p.2.2)) :=
            Real.measurable_exp.comp (measurable_const.mul (hsub_m.comp harg))
          refine Integrable.of_bound hu_meas.aestronglyMeasurable 1
            ((Measure.quasiMeasurePreserving_snd.ae (ae_ruelleProdGood N B')).mono fun p hp ↦ ?_)
          have hz := ruelleTreeZProd_pos_of_good N m' a' B' (admissibleLeaf_pos hG) hB'
            (fun i ↦ x i + a 0 * p.1 i) hp p.2.2
          have hw := paretoWeight_pos (α := m 0) (hB 0) hu.1
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          nlinarith [mul_pos hw hz]
        have hI_le_one : I_val ≤ 1 := by
          have hprod : I_val =
              ∫ q : ℝ × (Fin N → ℝ) × RuelleProdState N k B',
                Real.exp (-t * paretoWeight (m 0) (B 0) q.1 *
                  ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * q.2.1 i) q.2.2.1 q.2.2.2)
                ∂(unitIntervalMeasure.prod (μG.prod (ruelleProdMeasure N k B'))) := by
            rw [integral_prod _ hf_assoc]
            dsimp only [I_val, inner]
            refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
            exact (integral_prod _ (hu_joint_int u hu)).symm
          rw [hprod]
          refine (integral_mono_ae hf_assoc (integrable_const 1) ?_).trans_eq (by simp)
          have h1 : ∀ᵐ q ∂(unitIntervalMeasure.prod (μG.prod (ruelleProdMeasure N k B'))),
              q.1 ∈ Set.Ioo (0 : ℝ) 1 :=
            Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
          have h2 : ∀ᵐ q ∂(unitIntervalMeasure.prod (μG.prod (ruelleProdMeasure N k B'))),
              RuelleProdGood q.2.2 :=
            Measure.quasiMeasurePreserving_snd.ae
              (Measure.quasiMeasurePreserving_snd.ae (ae_ruelleProdGood N B'))
          filter_upwards [h1, h2] with q hq1 hq2
          have hw := paretoWeight_pos (α := m 0) (hB 0) hq1.1
          have hz := ruelleTreeZProd_pos_of_good N m' a' B' (admissibleLeaf_pos hG) hB'
            (fun i ↦ x i + a 0 * q.2.1 i) hq2 q.2.2.2
          rw [Real.exp_le_one_iff]
          nlinarith [mul_pos hw hz]
        have hu_int_fn : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
            Integrable (fun z : Fin N → ℝ ↦ inner u z) μG :=
          fun u hu ↦ (hu_joint_int u hu).integral_prod_left
        have hI_int : Integrable (fun u : ℝ ↦ ∫ z : Fin N → ℝ, inner u z ∂μG)
            unitIntervalMeasure := by
          have hmeas : AEStronglyMeasurable
              (fun u : ℝ ↦ ∫ z : Fin N → ℝ, inner u z ∂μG) unitIntervalMeasure := by
            have h1 := hf_assoc.integral_prod_left.aestronglyMeasurable
            refine h1.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
            dsimp only [inner]
            exact integral_prod _ (hu_joint_int u hu)
          refine Integrable.of_bound hmeas 1
            (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z ↦
            integral_nonneg fun ω' ↦ (Real.exp_pos _).le)]
          refine (integral_mono_ae (hu_int_fn u hu) (integrable_const 1)
            (ae_of_all _ fun z ↦ ?_)).trans_eq (by simp)
          have heq : inner u z =
              ∫ ω' : RuelleProdState N k B', Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * z i) ω'.1 ω'.2)
                ∂ruelleProdMeasure N k B' := by
            dsimp only [inner]; simp only [neg_mul]
          dsimp only
          rw [heq]
          have hint_ω := integrable_ruelleTreeZProd_exp_neg m' a' B' hG.1 (admissibleLeaf_pos hG)
            hB' (fun i ↦ x i + a 0 * z i)
            (mul_nonneg ht.le (paretoWeight_pos (α := m 0) (hB 0) hu.1).le)
          refine (integral_mono_ae hint_ω (integrable_const_ruelleProd N B' 1) ?_).trans_eq ?_
          · filter_upwards [ae_ruelleTreeZProd_pos N m' a' B' (admissibleLeaf_pos hG) hB'
              (fun i ↦ x i + a 0 * z i)] with ω' hω'
            rw [Real.exp_le_one_iff]
            have hw := paretoWeight_pos (α := m 0) (hB 0) hu.1
            nlinarith [mul_pos hw hω']
          · exact integral_const_ruelleProd N B' 1
        have hsum_tri (z : Fin N → ℝ) :
            ∑ i : Fin N, |x i + a 0 * z i| ≤
              ∑ i : Fin N, |x i| + |a 0| * ∑ i : Fin N, |z i| := by
          calc ∑ i : Fin N, |x i + a 0 * z i|
              ≤ ∑ i : Fin N, (|x i| + |a 0| * |z i|) :=
                Finset.sum_le_sum fun i _ ↦ (abs_add_le _ _).trans (by rw [abs_mul])
            _ = ∑ i : Fin N, |x i| + |a 0| * ∑ i : Fin N, |z i| := by
                rw [Finset.sum_add_distrib, Finset.mul_sum]
        have hBp : (0 : ℝ) < B 0 := Nat.cast_pos.mpr (hB 0)
        rcases le_or_gt (B 0 : ℝ) (t ^ (m 0 / 2)) with hBt | hBt
        · have hI_pow : I_val ^ B 0 ≤ I_val :=
            pow_le_of_le_one hI_nonneg hI_le_one (Nat.ne_of_gt (hB 0))
          have hbound_uz : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ z : Fin N → ℝ,
              inner u z ≤ K_sub * Real.exp (M_sub * ∑ i : Fin N, |x i|) * t ^ (-p) *
                Real.exp (M_sub * |a 0| * ∑ i : Fin N, |z i|) := by
            intro u hu z
            have hw_ge : t ^ (-(1 / 2 : ℝ)) ≤ paretoWeight (m 0) (B 0) u := by
              have hBu : (B 0 : ℝ) * u ≤ t ^ (m 0 / 2) := by nlinarith [hu.2]
              have hrpow := Real.rpow_le_rpow_of_nonpos (mul_pos hBp hu.1) hBu
                (by rw [neg_div, neg_nonpos]; positivity : -1 / m 0 ≤ 0)
              have hexp : (t ^ (m 0 / 2)) ^ (-1 / m 0) = t ^ (-(1 / 2 : ℝ)) := by
                rw [← Real.rpow_mul ht.le]; congr 1; field_simp [hm0.ne']
              simpa [paretoWeight_def, hexp] using hrpow
            have htw_ge : t ^ (1 / 2 : ℝ) ≤ t * paretoWeight (m 0) (B 0) u := by
              have hexp : t ^ (1 / 2 : ℝ) = t * t ^ (-(1 / 2 : ℝ)) := by
                nth_rw 2 [← Real.rpow_one t]
                rw [← Real.rpow_add ht]; congr 1; norm_num
              rw [hexp]
              exact mul_le_mul_of_nonneg_left hw_ge ht.le
            have htw_pos : 0 < t * paretoWeight (m 0) (B 0) u :=
              mul_pos ht (paretoWeight_pos (hB 0) hu.1)
            have hsub_yz := hsub B' hB' (fun i ↦ x i + a 0 * z i)
              (t * paretoWeight (m 0) (B 0) u) htw_pos
            have hpow_le : (t * paretoWeight (m 0) (B 0) u) ^ (-q) ≤ t ^ (-p) := by
              have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht _) htw_ge
                (neg_nonpos.mpr hq_nn)
              have h2 : (t ^ (1 / 2 : ℝ)) ^ (-q) = t ^ (-q / 2) := by
                rw [← Real.rpow_mul ht.le]; congr 1; ring
              have h3 : t ^ (-q / 2) ≤ t ^ (-p) :=
                Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
              exact h1.trans (h2 ▸ h3)
            have hexp_tri : Real.exp (M_sub * ∑ i : Fin N, |x i + a 0 * z i|) ≤
                Real.exp (M_sub * ∑ i : Fin N, |x i|) *
                  Real.exp (M_sub * |a 0| * ∑ i : Fin N, |z i|) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have := mul_le_mul_of_nonneg_left (hsum_tri z) hM_nn
              linarith
            have heq : inner u z =
                ∫ ω' : RuelleProdState N k B', Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                  ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * z i) ω'.1 ω'.2)
                  ∂ruelleProdMeasure N k B' := by
              dsimp only [inner]; simp only [neg_mul]
            rw [heq]
            calc (∫ ω', Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                  ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * z i) ω'.1 ω'.2)
                  ∂ruelleProdMeasure N k B')
                ≤ K_sub * Real.exp (M_sub * ∑ i : Fin N, |x i + a 0 * z i|) *
                    (t * paretoWeight (m 0) (B 0) u) ^ (-q) := hsub_yz
              _ ≤ K_sub * (Real.exp (M_sub * ∑ i : Fin N, |x i|) *
                    Real.exp (M_sub * |a 0| * ∑ i : Fin N, |z i|)) * t ^ (-p) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hexp_tri hK_nn) hpow_le
                    (by positivity) (by positivity)
              _ = K_sub * Real.exp (M_sub * ∑ i : Fin N, |x i|) * t ^ (-p) *
                    Real.exp (M_sub * |a 0| * ∑ i : Fin N, |z i|) := by ring
          have hI_bound : I_val ≤
              (K_sub * I₁) * Real.exp (M_sub * ∑ i : Fin N, |x i|) * t ^ (-p) := by
            have hu_le : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
                ∫ z : Fin N → ℝ, inner u z ∂μG ≤
                  (K_sub * I₁) * Real.exp (M_sub * ∑ i : Fin N, |x i|) * t ^ (-p) := by
              intro u hu
              have hm := integral_mono (hu_int_fn u hu) (hI₁_int.const_mul _) (hbound_uz u hu)
              rw [integral_const_mul] at hm
              exact hm.trans_eq (by dsimp only [I₁]; ring)
            refine (integral_mono_ae hI_int (integrable_const _)
              (ae_restrict_of_forall_mem measurableSet_Ioo hu_le)).trans_eq ?_
            simp
          have hKI_le : K_sub * I₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
          have hK_mul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hKI_le
              (Real.exp_pos (M_sub * ∑ i : Fin N, |x i|)).le)
            (by positivity : 0 ≤ t ^ (-p))
          exact hsucc.symm ▸ hI_pow.trans (hI_bound.trans hK_mul)
        · rcases le_or_gt (t ^ (q / 2))
              (2 * K_sub * Real.exp (M_sub * (∑ i : Fin N, |x i| + |a 0| * (N : ℝ)))) with
              htq | htq
          · have htp_le : t ^ p ≤ t ^ (q / 2) :=
              Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
            have h1_eq : (1 : ℝ) = t ^ p * t ^ (-p) := by
              rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
            have hK2_le : 2 * K_sub * Real.exp (M_sub * |a 0| * (N : ℝ)) ≤ K :=
              (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
            have hrearr :
                2 * K_sub * Real.exp (M_sub * (∑ i : Fin N, |x i| + |a 0| * (N : ℝ))) =
                (2 * K_sub * Real.exp (M_sub * |a 0| * (N : ℝ))) *
                  Real.exp (M_sub * ∑ i : Fin N, |x i|) := by
              rw [mul_add, Real.exp_add]; ring_nf
            calc (∫ ω : RuelleProdState N (k + 1) B,
                    Real.exp (-t * ruelleTreeZProd N m a B G x ω.1 ω.2)
                    ∂ruelleProdMeasure N (k + 1) B)
                ≤ 1 := hLHS_le_one
              _ = t ^ p * t ^ (-p) := h1_eq
              _ ≤ (t ^ (q / 2)) * t ^ (-p) :=
                  mul_le_mul_of_nonneg_right htp_le (by positivity)
              _ ≤ ((2 * K_sub * Real.exp (M_sub * |a 0| * (N : ℝ))) *
                    Real.exp (M_sub * ∑ i : Fin N, |x i|)) * t ^ (-p) :=
                  mul_le_mul_of_nonneg_right (htq.trans_eq hrearr) (by positivity)
              _ ≤ K * Real.exp (M_sub * ∑ i : Fin N, |x i|) * t ^ (-p) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hK2_le (Real.exp_pos _).le) (by positivity)
          · set δ : ℝ := t ^ (m 0 / 2) / (B 0 : ℝ)
            have hδ_pos : 0 < δ := div_pos (Real.rpow_pos_of_pos ht _) hBp
            have hδ_lt_one : δ < 1 := (div_lt_one hBp).mpr hBt
            have hinner_half : ∀ u ∈ Set.Ioo (0 : ℝ) δ, ∀ z ∈ S_box,
                inner u z ≤ 1 / 2 := by
              intro u hu z hz
              have hw_ge : t ^ (-(1 / 2 : ℝ)) ≤ paretoWeight (m 0) (B 0) u := by
                have hBu : (B 0 : ℝ) * u < t ^ (m 0 / 2) := by
                  have h1 := hu.2
                  dsimp only [δ] at h1
                  rwa [lt_div_iff₀ hBp, mul_comm] at h1
                have hrpow := Real.rpow_le_rpow_of_nonpos (mul_pos hBp hu.1) hBu.le
                  (by rw [neg_div, neg_nonpos]; positivity : -1 / m 0 ≤ 0)
                have hexp : (t ^ (m 0 / 2)) ^ (-1 / m 0) = t ^ (-(1 / 2 : ℝ)) := by
                  rw [← Real.rpow_mul ht.le]; congr 1; field_simp [hm0.ne']
                simpa [paretoWeight_def, hexp] using hrpow
              have htw_ge : t ^ (1 / 2 : ℝ) ≤ t * paretoWeight (m 0) (B 0) u := by
                have hexp : t ^ (1 / 2 : ℝ) = t * t ^ (-(1 / 2 : ℝ)) := by
                  nth_rw 2 [← Real.rpow_one t]
                  rw [← Real.rpow_add ht]; congr 1; norm_num
                rw [hexp]
                exact mul_le_mul_of_nonneg_left hw_ge ht.le
              have htw_pos : 0 < t * paretoWeight (m 0) (B 0) u :=
                mul_pos ht (paretoWeight_pos (hB 0) hu.1)
              have hsub_yz := hsub B' hB' (fun i ↦ x i + a 0 * z i)
                (t * paretoWeight (m 0) (B 0) u) htw_pos
              have hpow_le : (t * paretoWeight (m 0) (B 0) u) ^ (-q) ≤ t ^ (-(q / 2)) := by
                have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht _) htw_ge
                  (neg_nonpos.mpr hq_nn)
                have h2 : (t ^ (1 / 2 : ℝ)) ^ (-q) = t ^ (-(q / 2)) := by
                  rw [← Real.rpow_mul ht.le]; congr 1; ring
                exact h1.trans_eq h2
              have hz_sum : ∑ i : Fin N, |z i| ≤ (N : ℝ) := by
                have hle1 : ∀ i ∈ Finset.univ, |z i| ≤ (1 : ℝ) := fun i _ ↦
                  abs_le.mpr (hz i (Set.mem_univ i))
                exact (Finset.sum_le_sum hle1).trans_eq (by simp)
              have hexp_le : Real.exp (M_sub * ∑ i : Fin N, |x i + a 0 * z i|) ≤
                  Real.exp (M_sub * (∑ i : Fin N, |x i| + |a 0| * (N : ℝ))) := by
                apply Real.exp_le_exp.mpr
                have htri' : ∑ i : Fin N, |x i + a 0 * z i| ≤
                    ∑ i : Fin N, |x i| + |a 0| * (N : ℝ) :=
                  (hsum_tri z).trans (by nlinarith [abs_nonneg (a 0)])
                exact mul_le_mul_of_nonneg_left htri' hM_nn
              have heq : inner u z =
                  ∫ ω' : RuelleProdState N k B', Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                    ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * z i) ω'.1 ω'.2)
                    ∂ruelleProdMeasure N k B' := by
                dsimp only [inner]; simp only [neg_mul]
              rw [heq]
              have hq2_pos : 0 < t ^ (q / 2) := Real.rpow_pos_of_pos ht _
              calc (∫ ω', Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                    ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * z i) ω'.1 ω'.2)
                    ∂ruelleProdMeasure N k B')
                  ≤ K_sub * Real.exp (M_sub * ∑ i : Fin N, |x i + a 0 * z i|) *
                      (t * paretoWeight (m 0) (B 0) u) ^ (-q) := hsub_yz
                _ ≤ K_sub * Real.exp (M_sub * (∑ i : Fin N, |x i| + |a 0| * (N : ℝ))) *
                      t ^ (-(q / 2)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hK_nn) hpow_le
                      (by positivity) (by positivity)
                _ = K_sub * Real.exp (M_sub * (∑ i : Fin N, |x i| + |a 0| * (N : ℝ))) /
                      t ^ (q / 2) := by
                    rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
                _ ≤ 1 / 2 := by
                    rw [div_le_iff₀ hq2_pos]
                    linarith
            have hz_le_one :
                ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ z : Fin N → ℝ, inner u z ≤ 1 := by
              intro u hu z
              have heq : inner u z =
                  ∫ ω' : RuelleProdState N k B', Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                    ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * z i) ω'.1 ω'.2)
                    ∂ruelleProdMeasure N k B' := by
                dsimp only [inner]; simp only [neg_mul]
              rw [heq]
              have hint_ω := integrable_ruelleTreeZProd_exp_neg m' a' B' hG.1
                (admissibleLeaf_pos hG) hB' (fun i ↦ x i + a 0 * z i)
                (mul_nonneg ht.le (paretoWeight_pos (α := m 0) (hB 0) hu.1).le)
              refine (integral_mono_ae hint_ω (integrable_const_ruelleProd N B' 1) ?_).trans_eq ?_
              · filter_upwards [ae_ruelleTreeZProd_pos N m' a' B' (admissibleLeaf_pos hG) hB'
                  (fun i ↦ x i + a 0 * z i)] with ω' hω'
                rw [Real.exp_le_one_iff]
                have hw := paretoWeight_pos (α := m 0) (hB 0) hu.1
                nlinarith [mul_pos hw hω']
              · exact integral_const_ruelleProd N B' 1
            have hu_c0 : ∀ u ∈ Set.Ioo (0 : ℝ) δ,
                ∫ z : Fin N → ℝ, inner u z ∂μG ≤ 1 - c₀ := by
              intro u hu
              have hu1 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hδ_lt_one⟩
              let g_z : (Fin N → ℝ) → ℝ :=
                fun z ↦ 1 - (1 / 2 : ℝ) * S_box.indicator (fun _ ↦ 1) z
              have hg_int : Integrable g_z μG :=
                (integrable_const 1).sub
                  (((integrable_const (1 : ℝ)).indicator hS_box_meas).const_mul (1 / 2))
              have hmono := integral_mono (hu_int_fn u hu1) hg_int (fun z ↦ by
                dsimp only [g_z]
                by_cases hz : z ∈ S_box
                · simp only [Set.indicator_of_mem hz, mul_one]
                  linarith [hinner_half u hu z hz]
                · simp only [Set.indicator_of_notMem hz, mul_zero, sub_zero]
                  exact hz_le_one u hu1 z)
              refine hmono.trans_eq ?_
              dsimp only [g_z]
              rw [integral_sub (integrable_const 1)
                  (((integrable_const (1 : ℝ)).indicator hS_box_meas).const_mul _),
                integral_const, probReal_univ, one_smul, integral_const_mul,
                integral_indicator hS_box_meas]
              simp [c₀, Measure.real_def]
            have hu_one : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
                ∫ z : Fin N → ℝ, inner u z ∂μG ≤ 1 := by
              intro u hu
              exact (integral_mono (hu_int_fn u hu) (integrable_const 1)
                (hz_le_one u hu)).trans_eq (by simp)
            have hI_c0 : I_val ≤ 1 - c₀ * δ := by
              let g_u : ℝ → ℝ :=
                fun u ↦ 1 - c₀ * (Set.Ioo (0 : ℝ) δ).indicator (fun _ ↦ 1) u
              have hg_int : Integrable g_u unitIntervalMeasure :=
                (integrable_const 1).sub
                  (((integrable_const (1 : ℝ)).indicator measurableSet_Ioo).const_mul c₀)
              have hmono := integral_mono_ae hI_int hg_int
                (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ by
                  dsimp only [g_u]
                  by_cases hud : u ∈ Set.Ioo (0 : ℝ) δ
                  · simp only [Set.indicator_of_mem hud, mul_one]
                    exact hu_c0 u hud
                  · simp only [Set.indicator_of_notMem hud, mul_zero, sub_zero]
                    exact hu_one u hu)
              refine hmono.trans_eq ?_
              dsimp only [g_u]
              rw [integral_sub (integrable_const 1)
                  (((integrable_const (1 : ℝ)).indicator measurableSet_Ioo).const_mul _),
                integral_const, probReal_univ, one_smul, integral_const_mul,
                integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
                Measure.real_def, unitIntervalMeasure_def,
                Measure.restrict_apply measurableSet_Ioo,
                Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hδ_lt_one.le), Real.volume_Ioo,
                sub_zero, ENNReal.toReal_ofReal hδ_pos.le]
            have hI_exp : I_val ≤ Real.exp (-(c₀ * δ)) :=
              hI_c0.trans (by linarith [Real.add_one_le_exp (-(c₀ * δ))])
            have hI_pow : I_val ^ B 0 ≤ Real.exp (-(c₀ * t ^ (m 0 / 2))) := by
              have hpow := pow_le_pow_left₀ hI_nonneg hI_exp (B 0)
              rw [← Real.exp_nat_mul] at hpow
              refine hpow.trans_eq ?_
              congr 1
              dsimp only [δ]
              field_simp [hBp.ne']
            have hexp_tail := exp_neg_le_rpow' hr_nn
              (mul_pos hc₀_pos (Real.rpow_pos_of_pos ht (m 0 / 2)))
            have hexp_t : (c₀ * t ^ (m 0 / 2)) ^ (-r) = c₀ ^ (-r) * t ^ (-p) := by
              rw [Real.mul_rpow hc₀_pos.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
              congr 2
              dsimp only [r]
              field_simp [hm0.ne']
            have hexp_x : 1 ≤ Real.exp (M_sub * ∑ i : Fin N, |x i|) :=
              Real.one_le_exp (mul_nonneg hM_nn (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)))
            have hKc_le : C_exp * c₀ ^ (-r) ≤ K :=
              (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
            calc (∫ ω : RuelleProdState N (k + 1) B,
                    Real.exp (-t * ruelleTreeZProd N m a B G x ω.1 ω.2)
                    ∂ruelleProdMeasure N (k + 1) B)
                = I_val ^ B 0 := hsucc
              _ ≤ Real.exp (-(c₀ * t ^ (m 0 / 2))) := hI_pow
              _ ≤ C_exp * (c₀ * t ^ (m 0 / 2)) ^ (-r) := hexp_tail
              _ = (C_exp * c₀ ^ (-r)) * t ^ (-p) := by rw [hexp_t]; ring
              _ ≤ (C_exp * c₀ ^ (-r)) * Real.exp (M_sub * ∑ i : Fin N, |x i|) * t ^ (-p) := by
                  have h1 : C_exp * c₀ ^ (-r) ≤
                      C_exp * c₀ ^ (-r) * Real.exp (M_sub * ∑ i : Fin N, |x i|) := by
                    have := mul_le_mul_of_nonneg_left hexp_x
                      (by positivity : 0 ≤ C_exp * c₀ ^ (-r))
                    linarith
                  exact mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ t ^ (-p))
              _ ≤ K * Real.exp (M_sub * ∑ i : Fin N, |x i|) * t ^ (-p) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hKc_le (Real.exp_pos _).le) (by positivity)

end ProdLaplaceTailBound


end ProbabilityTheory
