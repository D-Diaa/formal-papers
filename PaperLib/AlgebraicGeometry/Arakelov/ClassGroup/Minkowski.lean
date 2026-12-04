module

public import PaperLib.AlgebraicGeometry.Arakelov.Divisor.Principal
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Minkowski's Effective Arakelov Divisor Theorem

Over a number field $K$ with discriminant $\Delta_K$ and $r_2$ complex places, this module proves
Minkowski's effective Arakelov divisor theorem: every Arakelov divisor $D \in
\mathrm{Div}_{\mathrm{Ar}}(K)$ satisfying the sharp threshold
\[
  \frac{1}{2}\log\lvert\Delta_K\rvert + r_2 \log(2/\pi) \le \widehat{\deg}(D)
\]
admits a nonzero global section $f \in H^0_{\mathrm{Ar}}(D) \setminus \{0\}$, equivalently is
linearly equivalent to an effective Arakelov divisor $\widehat{\mathrm{div}}(f) + D \ge 0$.

The strict-inequality step applies Minkowski's convex body theorem in the mixed space to the
ideal lattice $\sigma(\mathcal{O}_K(D))$ and the box of archimedean radii $\exp(D_\infty(w))$,
and the sharp boundary equality follows by shrinking archimedean perturbations $D + (0,
(m+1)^{-1})$ together with finiteness of $H^0_{\mathrm{Ar}}(D + (0, 1))$.

## Main declarations

- `NumberField.ArakelovDivisor.exists_unit_mem_globalSections_of_lt_degree`: strict-inequality step
  yielding a nonzero global section via Minkowski's convex body theorem.
- `NumberField.ArakelovDivisor.exists_unit_mem_globalSections_of_le_degree`: sharp boundary
  Minkowski theorem yielding $f \in K^\times$ with $f \in H^0_{\mathrm{Ar}}(D)$.
- `NumberField.ArakelovDivisor.exists_isEffective_principalDivisor_add_of_le_degree`:
  linear-equivalence form producing $f \in K^\times$ with $\widehat{\mathrm{div}}(f) + D \ge 0$.
-/

@[expose] public section

open IsDedekindDomain NumberField MeasureTheory
open scoped nonZeroDivisors NNReal ENNReal Real

namespace NumberField

namespace ArakelovDivisor

section MinkowskiEffectivity

variable {K : Type*} [Field K] [NumberField K]

/-- Strict-inequality step of Minkowski's effective Arakelov divisor theorem: if
$\widehat{\deg}(D) > \frac{1}{2}\log\lvert\Delta_K\rvert + r_2 \log(2/\pi)$, then $D$ admits a
nonzero global section $f \in H^0_{\mathrm{Ar}}(D) \setminus \{0\}$. -/
theorem exists_unit_mem_globalSections_of_lt_degree {D : ArakelovDivisor K}
    (hdeg : (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| +
      (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log (2 / Real.pi) < D.degree) :
    ∃ f : Kˣ, (f : K) ∈ D.globalSections := by
  classical
  let g : InfinitePlace K → ℝ≥0 := fun w ↦ ⟨Real.exp (D.infPart w), (Real.exp_pos _).le⟩
  have hvol : mixedEmbedding.minkowskiBound K D.fractionalIdeal <
      volume (mixedEmbedding.convexBodyLT K g) := by
    rw [mixedEmbedding.minkowskiBound,
      mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
      mixedEmbedding.volume_fundamentalDomain_latticeBasis,
      mixedEmbedding.convexBodyLT_volume]
    have hprod_pos : 0 <
        (FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * D.norm := by
      rw [absNorm_fractionalIdeal_mul_norm D]; exact Real.exp_pos _
    have hI_pos : (0 : ℝ) <
        (FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) :=
      ((mul_pos_iff.mp hprod_pos).resolve_right fun h ↦ by linarith [norm_pos D]).1
    have hdiscr_pos : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by
      rw [← Int.cast_abs, Int.cast_pos, abs_pos]; exact NumberField.discr_ne_zero K
    have hleft_real :
        ENNReal.ofReal
          ((FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
            ((2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)|) *
            (2 : ℝ) ^ Module.finrank ℚ K) =
          ENNReal.ofReal
            (FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
            ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K *
              ENNReal.ofNNReal (NNReal.sqrt ‖NumberField.discr K‖₊)) *
            (2 : ℝ≥0∞) ^ Module.finrank ℝ (mixedEmbedding.mixedSpace K) := by
      rw [mixedEmbedding.finrank, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hI_pos.le, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      congr 3
      have hsq : Real.sqrt |(NumberField.discr K : ℝ)| =
          ((NNReal.sqrt ‖NumberField.discr K‖₊ : ℝ≥0) : ℝ) := by
        rw [Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
      rw [hsq, ENNReal.ofReal_coe_nnreal]
    have hright_real :
        ENNReal.ofReal
          (((2 : ℝ) ^ InfinitePlace.nrRealPlaces K * Real.pi ^ InfinitePlace.nrComplexPlaces K) *
            Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w)) =
          ↑(mixedEmbedding.convexBodyLTFactor K) * ↑(∏ w, g w ^ w.mult) := by
      rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
      congr 1
      rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow, NNReal.coe_ofNat,
        NNReal.coe_real_pi, NNReal.coe_prod, Real.exp_sum]
      congr 1
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [NNReal.coe_pow, mul_comm (w.mult : ℝ), Real.exp_mul, Real.rpow_natCast]
      rfl
    rw [← hleft_real, ← hright_real, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hexp_deg := Real.exp_lt_exp.mpr hdeg
    have hexp_lhs :
        Real.exp ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| +
          (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log (2 / Real.pi)) =
        Real.sqrt |(NumberField.discr K : ℝ)| *
          ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K /
            Real.pi ^ InfinitePlace.nrComplexPlaces K) := by
      rw [Real.exp_add, mul_comm (1 / 2 : ℝ), Real.exp_mul, Real.exp_log hdiscr_pos,
        ← Real.sqrt_eq_rpow, mul_comm (InfinitePlace.nrComplexPlaces K : ℝ), Real.exp_mul,
        Real.exp_log (div_pos zero_lt_two Real.pi_pos), Real.rpow_natCast, div_pow]
    rw [hexp_lhs] at hexp_deg
    have h2pow : (2 : ℝ) ^ Module.finrank ℚ K * (2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K =
        (2 : ℝ) ^ InfinitePlace.nrRealPlaces K * (2 : ℝ) ^ InfinitePlace.nrComplexPlaces K := by
      rw [← InfinitePlace.card_add_two_mul_card_eq_rank (K := K), pow_add, pow_mul, sq, mul_pow,
        mul_assoc]
      congr 1
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
    have habs_id := absNorm_fractionalIdeal_mul_norm D
    rw [norm_def] at habs_id
    have hmul := mul_lt_mul_of_pos_left hexp_deg hI_pos
    rw [habs_id] at hmul
    have hpi_pos : 0 < Real.pi ^ InfinitePlace.nrComplexPlaces K := pow_pos Real.pi_pos _
    have h2r_pos : 0 < (2 : ℝ) ^ InfinitePlace.nrRealPlaces K := pow_pos zero_lt_two _
    have hmul2 := mul_lt_mul_of_pos_left hmul (mul_pos h2r_pos hpi_pos)
    calc (FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
          ((2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)|) *
          (2 : ℝ) ^ Module.finrank ℚ K
        = (FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
          Real.sqrt |(NumberField.discr K : ℝ)| *
          ((2 : ℝ) ^ Module.finrank ℚ K * (2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K) := by ring
      _ = (FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
          Real.sqrt |(NumberField.discr K : ℝ)| *
          ((2 : ℝ) ^ InfinitePlace.nrRealPlaces K *
            (2 : ℝ) ^ InfinitePlace.nrComplexPlaces K) := by rw [h2pow]
      _ = ((2 : ℝ) ^ InfinitePlace.nrRealPlaces K * Real.pi ^ InfinitePlace.nrComplexPlaces K) *
          ((FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
            (Real.sqrt |(NumberField.discr K : ℝ)| *
              ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K /
                Real.pi ^ InfinitePlace.nrComplexPlaces K))) := by field_simp [hpi_pos.ne']
      _ < ((2 : ℝ) ^ InfinitePlace.nrRealPlaces K * Real.pi ^ InfinitePlace.nrComplexPlaces K) *
          Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w) := hmul2
  obtain ⟨a, ha_mem, ha_nz, ha_lt⟩ :=
    mixedEmbedding.exists_ne_zero_mem_ideal_lt K D.fractionalIdeal hvol
  refine ⟨Units.mk0 a ha_nz, ha_mem, fun w ↦ ?_⟩
  rw [archNormAt_def]
  have hw : w a ≤ Real.exp (D.infPart w) := (ha_lt w).le
  simpa [← Real.exp_add] using mul_le_mul_of_nonneg_right hw (Real.exp_nonneg (-D.infPart w))

/-- Minkowski's effective Arakelov divisor theorem: for every Arakelov divisor $D$ satisfying
$\frac{1}{2}\log\lvert\Delta_K\rvert + r_2 \log(2/\pi) \le \widehat{\deg}(D)$, there exists a
nonzero element $f \in K^\times$ in $H^0_{\mathrm{Ar}}(D)$. -/
theorem exists_unit_mem_globalSections_of_le_degree {D : ArakelovDivisor K}
    (hdeg : (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| +
      (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log (2 / Real.pi) ≤ D.degree) :
    ∃ f : Kˣ, (f : K) ∈ D.globalSections := by
  let Dm : ℕ → ArakelovDivisor K := fun m ↦ D + ofInfinite fun _ ↦ 1 / ((m : ℝ) + 1)
  have hDm_lt : ∀ m : ℕ,
      (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| +
        (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log (2 / Real.pi) < (Dm m).degree := fun m ↦ by
    have hpos : 0 < (Module.finrank ℚ K : ℝ) / ((m : ℝ) + 1) :=
      div_pos (Nat.cast_pos.mpr Module.finrank_pos) (by positivity)
    have hdeg_m : (Dm m).degree = D.degree + (Module.finrank ℚ K : ℝ) / ((m : ℝ) + 1) := by
      rw [map_add, degree_ofInfinite, ← Finset.sum_mul, ← Nat.cast_sum,
        InfinitePlace.sum_mult_eq, mul_one_div]
    linarith
  choose fm hfm using fun m ↦ exists_unit_mem_globalSections_of_lt_degree (hDm_lt m)
  have hDm_le : ∀ m : ℕ, Dm m ≤ Dm 0 := fun m ↦
    le_def.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ add_le_add_right
      (one_div_le_one_div_of_le (by positivity) (by simp [Nat.cast_nonneg])) _⟩
  let S : Set K := (Dm 0).globalSections
  have hS_fin : Finite S := (finite_globalSections (Dm 0)).to_subtype
  let seq : ℕ → S := fun m ↦ ⟨(fm m : K), globalSections_mono (hDm_le m) (hfm m)⟩
  obtain ⟨y, hy_inf⟩ := Finite.exists_infinite_fiber seq
  have hy_set_inf : (seq ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy_inf
  obtain ⟨m₀, hm₀⟩ := hy_set_inf.nonempty
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hm₀
  let f : Kˣ := fm m₀
  have hy_eq : (y : K) = (f : K) := congrArg Subtype.val hm₀.symm
  refine ⟨f, mem_globalSections.mpr ⟨?_, fun w ↦ ?_⟩⟩
  · have hmem0 := (mem_globalSections.mp (hfm m₀)).1
    rwa [fractionalIdeal_add, fractionalIdeal_ofInfinite, mul_one] at hmem0
  · rw [archNormAt_def]
    by_contra! hgt
    have hwf_pos : 0 < w (f : K) := InfinitePlace.pos_iff.mpr f.ne_zero
    have hlog_gt : D.infPart w < Real.log (w (f : K)) := by
      have hexp : Real.exp (D.infPart w) < w (f : K) := by
        simpa [mul_assoc, ← Real.exp_add] using
          mul_lt_mul_of_pos_right hgt (Real.exp_pos (D.infPart w))
      simpa using Real.log_lt_log (Real.exp_pos _) hexp
    set δ : ℝ := Real.log (w (f : K)) - D.infPart w
    have hδ_pos : 0 < δ := sub_pos.mpr hlog_gt
    refine hy_set_inf ((Set.finite_le_nat ⌊1 / δ⌋₊).subset fun m hm ↦ ?_)
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hm
    have hfm_eq : (fm m : K) = (f : K) := (congrArg Subtype.val hm).trans hy_eq
    have harch := (mem_globalSections.mp (hfm m)).2 w
    rw [hfm_eq, archNormAt_def] at harch
    have hwf_le : w (f : K) ≤ Real.exp ((Dm m).infPart w) := by
      simpa [mul_assoc, ← Real.exp_add] using
        mul_le_mul_of_nonneg_right harch (Real.exp_nonneg ((Dm m).infPart w))
    have hlog_le := (Real.log_le_log_iff hwf_pos (Real.exp_pos _)).mpr hwf_le
    rw [Real.log_exp, show (Dm m).infPart w = D.infPart w + 1 / ((m : ℝ) + 1) from rfl] at hlog_le
    have hδ_le : δ ≤ 1 / ((m : ℝ) + 1) := by linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm1_le : (m : ℝ) + 1 ≤ 1 / δ :=
      (le_div_iff₀ hδ_pos).mpr (mul_comm ((m : ℝ) + 1) δ ▸ (le_div_iff₀ hm1_pos).mp hδ_le)
    exact Nat.le_floor (by linarith)

/-- Linear-equivalence form of Minkowski's effective Arakelov divisor theorem: every Arakelov
divisor $D$ satisfying $\frac{1}{2}\log\lvert\Delta_K\rvert + r_2 \log(2/\pi) \le \widehat{\deg}(D)$
is linearly equivalent to an effective Arakelov divisor $\widehat{\mathrm{div}}(f) + D \ge 0$. -/
theorem exists_isEffective_principalDivisor_add_of_le_degree {D : ArakelovDivisor K}
    (hdeg : (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| +
      (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log (2 / Real.pi) ≤ D.degree) :
    ∃ f : Kˣ, (principalDivisor f + D).IsEffective := by
  obtain ⟨f, hf⟩ := exists_unit_mem_globalSections_of_le_degree hdeg
  exact ⟨f, (isEffective_iff_nonneg _).mpr ((coe_mem_globalSections_iff D f).mp hf)⟩

end MinkowskiEffectivity

end ArakelovDivisor

end NumberField
