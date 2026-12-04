module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.Homothetic
public import Mathlib.Analysis.Convex.Gauge

import PaperLib.Geometry.IsotropicConvex.Covariogram
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Equality in the Rogers–Shephard Inequality

Layer-cake evaluation of the radial gauge integral
$\int_\Omega (1 - \mathrm{gauge}_\Omega(x))^n\,dx$
for a compact convex body $\Omega$ containing $0$ in its interior, together with the complete
equality characterization in the Rogers–Shephard inequality (Rogers–Shephard 1957): a
full-dimensional compact convex body $K$ in an $n$-dimensional real inner product space satisfies
$\mathrm{vol}(K - K) = \binom{2n}{n}\mathrm{vol}(K)$ if and only if $K$ is a simplex.

## Main declarations

- **Radial gauge integral**: `Convex.setIntegral_one_sub_gauge_pow`.
- **Rogers–Shephard equality for simplices**:
  `Convex.volumeReal_sub_self_eq_choose_mul_of_isSimplex`,
  `Convex.volume_sub_self_eq_choose_mul_of_isSimplex`.
- **Rogers–Shephard equality characterization**:
  `Convex.volumeReal_sub_self_eq_choose_mul_iff_isSimplex`,
  `Convex.volume_sub_self_eq_choose_mul_iff_isSimplex`.
- **Nontriviality and sharpness witnesses**:
  `Convex.volumeReal_sub_self_fullSimplex`, `Convex.volumeReal_sub_self_Icc_zero_one`,
  `Convex.symmUnitCube_two_rogersShephard_strict`,
  `Convex.singleton_zero_euclideanTwo_rogersShephard_sharp`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Layer-cake radial integral of `(1 - gauge Ω x) ^ finrank ℝ E` -/

section GaugeRadialIntegral

private lemma mem_smul_iff_gauge_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ_conv : Convex ℝ Ω) (hΩ_cpt : IsCompact Ω)
    (hΩ_int : (0 : E) ∈ interior Ω) {r : ℝ} (hr : 0 ≤ r) (x : E) :
    x ∈ r • Ω ↔ gauge Ω x ≤ r := by
  have hΩ_nhds : Ω ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp hΩ_int
  have hmem1 : ∀ y : E, y ∈ Ω ↔ gauge Ω y ≤ 1 := fun y ↦ by
    simpa [hΩ_cpt.isClosed.closure_eq] using
      (gauge_le_one_iff_mem_closure hΩ_conv hΩ_nhds (x := y)).symm
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hΩ_ne : Ω.Nonempty := ⟨0, interior_subset hΩ_int⟩
    have hΩ_abs : Absorbent ℝ Ω := absorbent_nhds_zero hΩ_nhds
    have hΩ_bdd : Bornology.IsVonNBounded ℝ Ω :=
      (NormedSpace.isVonNBounded_iff ℝ).mpr hΩ_cpt.isBounded
    rw [zero_smul_set hΩ_ne]
    change x ∈ ({0} : Set E) ↔ gauge Ω x ≤ 0
    rw [mem_singleton_iff]
    exact ⟨fun hx ↦ by simp [hx],
      fun h ↦ (gauge_eq_zero hΩ_abs hΩ_bdd).mp (le_antisymm h (gauge_nonneg x))⟩
  · rw [mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne', hmem1,
      gauge_smul_of_nonneg (inv_nonneg.mpr hr_pos.le), smul_eq_mul, inv_mul_le_one₀ hr_pos]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Layer-cake radial gauge integral**: for any compact convex set `Ω` with `0 ∈ interior Ω` in
an `n`-dimensional real normed space equipped with an additive Haar measure,
$$\int_\Omega (1 - \mathrm{gauge}_\Omega(x))^n\,dx
  = \frac{\mathrm{vol}(\Omega)}{\binom{2n}{n}}.$$ -/
theorem setIntegral_one_sub_gauge_pow {Ω : Set E} (hΩ_conv : Convex ℝ Ω) (hΩ_cpt : IsCompact Ω)
    (hΩ_int : (0 : E) ∈ interior Ω) :
    ∫ x in Ω, (1 - gauge Ω x) ^ Module.finrank ℝ E =
      volume.real Ω / (Nat.choose (2 * Module.finrank ℝ E) (Module.finrank ℝ E) : ℝ) := by
  set n : ℕ := Module.finrank ℝ E
  rcases eq_or_ne n 0 with hn | hn
  · simp [hn]
  have hΩ_nhds : Ω ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp hΩ_int
  let f : E → ℝ := fun x ↦ (1 - gauge Ω x) ^ n
  have hf_cont : Continuous f := (continuous_const.sub (continuous_gauge hΩ_conv hΩ_nhds)).pow n
  have hf_int : Integrable f (volume.restrict Ω) := hf_cont.continuousOn.integrableOn_compact hΩ_cpt
  have hf_nn : 0 ≤ᵐ[volume.restrict Ω] f :=
    ae_restrict_of_forall_mem hΩ_cpt.isClosed.measurableSet fun x hx ↦
      pow_nonneg (sub_nonneg.mpr (gauge_le_one_of_mem hx)) n
  have hf_bdd : f ≤ᵐ[volume.restrict Ω] fun _ ↦ (1 : ℝ) :=
    ae_restrict_of_forall_mem hΩ_cpt.isClosed.measurableSet fun x hx ↦
      pow_le_one₀ (sub_nonneg.mpr (gauge_le_one_of_mem hx)) (sub_le_self 1 (gauge_nonneg x))
  rw [hf_int.integral_eq_integral_Ioc_meas_le hf_nn hf_bdd]
  have hslice : ∀ t ∈ Ioc (0 : ℝ) 1,
      (volume.restrict Ω).real {x : E | t ≤ f x} = (1 - t ^ (n : ℝ)⁻¹) ^ n * volume.real Ω := by
    intro t ht
    set r : ℝ := 1 - t ^ (n : ℝ)⁻¹
    have hr_nn : 0 ≤ r := sub_nonneg.mpr (Real.rpow_le_one ht.1.le ht.2 (by positivity))
    have hset : {x : E | t ≤ f x} ∩ Ω = r • Ω := by
      ext x
      rw [mem_inter_iff, mem_ofPred_eq, mem_smul_iff_gauge_le hΩ_conv hΩ_cpt hΩ_int hr_nn]
      constructor
      · rintro ⟨htf, hxΩ⟩
        have h1g : 0 ≤ 1 - gauge Ω x := sub_nonneg.mpr (gauge_le_one_of_mem hxΩ)
        have hpow := Real.rpow_le_rpow ht.1.le htf (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
        rw [Real.pow_rpow_inv_natCast h1g hn] at hpow
        linarith
      · intro hgx
        have hgx1 : gauge Ω x ≤ 1 := hgx.trans (sub_le_self 1 (Real.rpow_nonneg ht.1.le _))
        have hxΩ : x ∈ Ω := by
          simpa [hΩ_cpt.isClosed.closure_eq] using
            (gauge_le_one_iff_mem_closure hΩ_conv hΩ_nhds).mp hgx1
        refine ⟨?_, hxΩ⟩
        have hpow := pow_le_pow_left₀ (Real.rpow_nonneg ht.1.le _) (by linarith :
          t ^ (n : ℝ)⁻¹ ≤ 1 - gauge Ω x) n
        rwa [Real.rpow_inv_natCast_pow ht.1.le hn] at hpow
    have hmeas : MeasurableSet {x : E | t ≤ f x} :=
      (isClosed_le continuous_const hf_cont).measurableSet
    rw [measureReal_def, Measure.restrict_apply hmeas, hset,
      Measure.addHaar_smul_of_nonneg volume hr_nn Ω, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr_nn n), ← measureReal_def]
  rw [setIntegral_congr_fun measurableSet_Ioc hslice, integral_mul_const,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_one_sub_rpow_inv_pow n,
    inv_mul_eq_div]

end GaugeRadialIntegral

/-! ### 2. Equality characterization in the Rogers–Shephard inequality -/

section RogersShephardEquality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma setIntegral_covariogram_sub_lower {K : Set E} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) :
    ∫ x in K - K,
        (covariogram K x - volume.real K * (1 - gauge (K - K) x) ^ Module.finrank ℝ E) =
      volume.real K *
        (volume.real K -
          volume.real (K - K) /
            (Nat.choose (2 * Module.finrank ℝ E) (Module.finrank ℝ E) : ℝ)) := by
  have hΩ := isCenteredSymmetricConvexBody_sub_self hK_cpt hK_conv hK_int
  have hsub_cpt : IsCompact (K - K) := by rw [sub_eq_add_neg]; exact hK_cpt.add hK_cpt.neg
  have hcov_int : IntegrableOn (covariogram K) (K - K) volume :=
    (integrable_covariogram hK_cpt.isClosed.measurableSet hK_cpt.measure_lt_top.ne).integrableOn
  have hlow_cont : Continuous
      (fun x : E ↦ volume.real K * (1 - gauge (K - K) x) ^ Module.finrank ℝ E) :=
    continuous_const.mul
      ((continuous_const.sub (continuous_gauge hΩ.convex hΩ.mem_nhds_zero)).pow _)
  have hlow_int : IntegrableOn
      (fun x : E ↦ volume.real K * (1 - gauge (K - K) x) ^ Module.finrank ℝ E) (K - K) volume :=
    hlow_cont.continuousOn.integrableOn_compact hsub_cpt
  have hcov_set : ∫ x in K - K, covariogram K x = (volume.real K) ^ 2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun _ hx ↦ covariogram_eq_zero_of_notMem_sub hx),
      integral_covariogram hK_cpt.isClosed.measurableSet hK_cpt.measure_lt_top.ne]
  rw [integral_sub hcov_int hlow_int, hcov_set, integral_const_mul,
    setIntegral_one_sub_gauge_pow hΩ.convex hsub_cpt hΩ.zero_mem_interior]
  ring

private lemma eq_zero_on_of_continuous_of_setIntegral_eq_zero {Ω : Set E} (hΩ_conv : Convex ℝ Ω)
    (hΩ_cpt : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty) {d : E → ℝ} (hd_cont : Continuous d)
    (hd_nn : ∀ x ∈ Ω, 0 ≤ d x) (hd_int : ∫ x in Ω, d x = 0) :
    ∀ x ∈ Ω, d x = 0 := by
  have hd_int_zero : ∀ x ∈ interior Ω, d x = 0 := by
    intro x hx_int
    by_contra hne
    have hpos : 0 < d x := lt_of_le_of_ne (hd_nn x (interior_subset hx_int)) (Ne.symm hne)
    let U : Set E := interior Ω ∩ d ⁻¹' Ioi (d x / 2)
    have hU_open : IsOpen U := isOpen_interior.inter (isOpen_Ioi.preimage hd_cont)
    have hU_ne : U.Nonempty := ⟨x, hx_int, half_lt_self hpos⟩
    have hU_sub : U ⊆ Ω := inter_subset_left.trans interior_subset
    have hU_fin : volume U ≠ ∞ := ne_top_of_le_ne_top hΩ_cpt.measure_lt_top.ne (measure_mono hU_sub)
    have hU_vol_pos : 0 < volume.real U :=
      ENNReal.toReal_pos (hU_open.measure_pos volume hU_ne).ne' hU_fin
    have h_int_pos : 0 < ∫ y in U, d y := by
      have hconst : 0 < ∫ _y in U, (d x / 2) := by
        rw [setIntegral_const, smul_eq_mul]; exact mul_pos hU_vol_pos (half_pos hpos)
      refine hconst.trans_le (setIntegral_mono_on (integrableOn_const hU_fin)
        ((hd_cont.continuousOn.integrableOn_compact hΩ_cpt).mono_set hU_sub)
        hU_open.measurableSet fun y hy ↦ (mem_Ioi.mp hy.2).le)
    have h_le : ∫ y in U, d y ≤ ∫ y in Ω, d y :=
      setIntegral_mono_set (hd_cont.continuousOn.integrableOn_compact hΩ_cpt)
        (ae_restrict_of_forall_mem hΩ_cpt.isClosed.measurableSet hd_nn)
        (Eventually.of_forall hU_sub)
    linarith
  have hcl : closure (interior Ω) = Ω := by
    rw [hΩ_conv.closure_interior_eq_closure_of_nonempty_interior hΩ_int, hΩ_cpt.isClosed.closure_eq]
  intro x hx
  have hmem : x ∈ closure (interior Ω) := hcl.symm ▸ hx
  exact closure_minimal (show interior Ω ⊆ {y : E | d y = 0} from hd_int_zero)
    (isClosed_eq hd_cont continuous_const) hmem

/-- **Rogers–Shephard equality characterization** (Rogers–Shephard 1957): a compact convex body `K`
with nonempty interior in an `n`-dimensional real inner product space satisfies
$\mathrm{vol}(K - K) = \binom{2n}{n}\mathrm{vol}(K)$ if and only if `K` is a simplex. -/
theorem volumeReal_sub_self_eq_choose_mul_iff_isSimplex {K : Set E} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) :
    volume.real (K - K) =
        (Nat.choose (2 * Module.finrank ℝ E) (Module.finrank ℝ E) : ℝ) * volume.real K ↔
      IsSimplex K := by
  set n : ℕ := Module.finrank ℝ E
  set c : ℝ := (Nat.choose (2 * n) n : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hvol_pos : 0 < volume.real K := IsConvexBody.volumeReal_pos ⟨hK_conv, hK_cpt, hK_int⟩
  have hΩ := isCenteredSymmetricConvexBody_sub_self hK_cpt hK_conv hK_int
  have hsub_cpt : IsCompact (K - K) := by rw [sub_eq_add_neg]; exact hK_cpt.add hK_cpt.neg
  have hdiff := setIntegral_covariogram_sub_lower hK_cpt hK_conv hK_int
  rw [isSimplex_iff_covariogram_eq hK_cpt hK_conv hK_int]
  constructor
  · intro heq
    have hint_zero : ∫ x in K - K,
        (covariogram K x - volume.real K * (1 - gauge (K - K) x) ^ n) = 0 := by
      rw [hdiff, heq, mul_div_cancel_left₀ _ hc_pos.ne', sub_self, mul_zero]
    have hd_cont : Continuous
        (fun x : E ↦ covariogram K x - volume.real K * (1 - gauge (K - K) x) ^ n) :=
      (continuous_covariogram hK_cpt.isClosed.nullMeasurableSet hK_cpt.measure_lt_top.ne).sub
        (continuous_const.mul
          ((continuous_const.sub (continuous_gauge hΩ.convex hΩ.mem_nhds_zero)).pow n))
    have hd_nn : ∀ x ∈ K - K,
        0 ≤ covariogram K x - volume.real K * (1 - gauge (K - K) x) ^ n := fun x hx ↦
      sub_nonneg.mpr (volume_real_mul_one_sub_gauge_pow_le_covariogram hK_cpt hK_conv hK_int hx)
    have hd_zero := eq_zero_on_of_continuous_of_setIntegral_eq_zero hΩ.convex hsub_cpt
      ⟨0, hΩ.zero_mem_interior⟩ hd_cont hd_nn hint_zero
    exact fun x hx ↦ sub_eq_zero.mp (hd_zero x hx)
  · intro hcov
    have hint_zero : ∫ x in K - K,
        (covariogram K x - volume.real K * (1 - gauge (K - K) x) ^ n) = 0 := by
      rw [setIntegral_congr_fun hsub_cpt.isClosed.measurableSet
          (fun x hx ↦ by rw [hcov x hx, sub_self]), integral_zero]
    rw [hint_zero] at hdiff
    have hsub_zero : volume.real K - volume.real (K - K) / c = 0 :=
      (mul_eq_zero.mp hdiff.symm).resolve_left hvol_pos.ne'
    have hdiv : volume.real (K - K) / c = volume.real K := (sub_eq_zero.mp hsub_zero).symm
    exact (div_eq_iff hc_pos.ne').mp hdiv |>.trans (mul_comm _ _)

/-- **Rogers–Shephard equality for simplices** (`volume.real` form): every full-dimensional simplex
`K` in an `n`-dimensional real inner product space satisfies
$\mathrm{vol}(K - K) = \binom{2n}{n}\mathrm{vol}(K)$. -/
theorem volumeReal_sub_self_eq_choose_mul_of_isSimplex {K : Set E} (hK : IsSimplex K) :
    volume.real (K - K) =
      (Nat.choose (2 * Module.finrank ℝ E) (Module.finrank ℝ E) : ℝ) * volume.real K :=
  (volumeReal_sub_self_eq_choose_mul_iff_isSimplex hK.isCompact hK.convex
    hK.nonempty_interior).mpr hK

/-- **Rogers–Shephard equality characterization** (`ENNReal` form): a compact convex body `K` with
nonempty interior in an `n`-dimensional real inner product space satisfies
$\mathrm{vol}(K - K) = \binom{2n}{n}\mathrm{vol}(K)$ in `ℝ≥0∞` if and only if `K` is a simplex. -/
theorem volume_sub_self_eq_choose_mul_iff_isSimplex {K : Set E} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) :
    volume (K - K) =
        (Nat.choose (2 * Module.finrank ℝ E) (Module.finrank ℝ E) : ℝ≥0∞) * volume K ↔
      IsSimplex K := by
  have hsub_cpt : IsCompact (K - K) := by rw [sub_eq_add_neg]; exact hK_cpt.add hK_cpt.neg
  have hfin_lhs : volume (K - K) ≠ ∞ := hsub_cpt.measure_lt_top.ne
  have hfin_rhs :
      (Nat.choose (2 * Module.finrank ℝ E) (Module.finrank ℝ E) : ℝ≥0∞) * volume K ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK_cpt.measure_lt_top.ne
  rw [← ENNReal.toReal_eq_toReal_iff' hfin_lhs hfin_rhs, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ← measureReal_def, ← measureReal_def]
  exact volumeReal_sub_self_eq_choose_mul_iff_isSimplex hK_cpt hK_conv hK_int

/-- **Rogers–Shephard equality for simplices** (`ENNReal` form): every full-dimensional simplex
`K` in an `n`-dimensional real inner product space satisfies
$\mathrm{vol}(K - K) = \binom{2n}{n}\mathrm{vol}(K)$ in `ℝ≥0∞`. -/
theorem volume_sub_self_eq_choose_mul_of_isSimplex {K : Set E} (hK : IsSimplex K) :
    volume (K - K) =
      (Nat.choose (2 * Module.finrank ℝ E) (Module.finrank ℝ E) : ℝ≥0∞) * volume K :=
  (volume_sub_self_eq_choose_mul_iff_isSimplex hK.isCompact hK.convex hK.nonempty_interior).mpr hK

end RogersShephardEquality

/-! ### 3. Nontriviality and sharpness witnesses -/

section Witnesses

/-- Equality witness in every dimension `n`: the standard simplex `TauCeti.fullSimplex n` attains
equality in the Rogers–Shephard inequality. -/
theorem volumeReal_sub_self_fullSimplex (n : ℕ) :
    volume.real (TauCeti.fullSimplex n - TauCeti.fullSimplex n) =
      (Nat.choose (2 * n) n : ℝ) * volume.real (TauCeti.fullSimplex n) := by
  simpa [finrank_euclideanSpace_fin] using
    volumeReal_sub_self_eq_choose_mul_of_isSimplex
      (by simpa using isSimplex_stdEuclideanSimplex n : IsSimplex (TauCeti.fullSimplex n))

/-- Equality witness in dimension `1`: the unit interval `[0, 1] ⊂ ℝ` attains Rogers–Shephard
equality with difference-body volume `2`. -/
theorem volumeReal_sub_self_Icc_zero_one :
    volume.real (Icc (0 : ℝ) 1 - Icc (0 : ℝ) 1) =
        (Nat.choose (2 * Module.finrank ℝ ℝ) (Module.finrank ℝ ℝ) : ℝ) *
          volume.real (Icc (0 : ℝ) 1) ∧
      volume.real (Icc (0 : ℝ) 1 - Icc (0 : ℝ) 1) = 2 := by
  have heq := volumeReal_sub_self_eq_choose_mul_of_isSimplex (isSimplex_Icc zero_lt_one)
  refine ⟨heq, ?_⟩
  rw [heq, Module.finrank_self ℝ, measureReal_def, Real.volume_Icc]
  norm_num

/-- Strict-inequality witness in `ℝ²`: the symmetric unit square `[-1, 1]²` has volume `4` and
difference-body volume `16 < 24 = C(4, 2) * 4`, and is therefore not a simplex. -/
theorem symmUnitCube_two_rogersShephard_strict :
    IsCompact (symmUnitCube 2) ∧ Convex ℝ (symmUnitCube 2) ∧
      (interior (symmUnitCube 2)).Nonempty ∧
      volume.real (symmUnitCube 2) = 4 ∧
      volume.real (symmUnitCube 2 - symmUnitCube 2) = 16 ∧
      volume.real (symmUnitCube 2 - symmUnitCube 2) <
        (Nat.choose (2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ) *
          volume.real (symmUnitCube 2) ∧
      ¬ IsSimplex (symmUnitCube 2) := by
  have hbody := isConvexBody_symmUnitCube 2
  have hvol : volume.real (symmUnitCube 2) = 4 := by
    rw [volumeReal_symmUnitCube 2]; norm_num
  have hsub : volume.real (symmUnitCube 2 - symmUnitCube 2) = 16 := by
    rw [volumeReal_sub_self_eq_two_pow_mul_of_neg_eq hbody.convex (neg_symmUnitCube 2),
      finrank_euclideanSpace_fin, hvol]
    norm_num
  have hlt : volume.real (symmUnitCube 2 - symmUnitCube 2) <
      (Nat.choose (2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ) *
        volume.real (symmUnitCube 2) := by
    have hch : Nat.choose 4 2 = 6 := by decide
    rw [hsub, hvol, finrank_euclideanSpace_fin]
    norm_num [hch]
  have hnot : ¬ IsSimplex (symmUnitCube 2) := fun hsimp ↦
    hlt.ne ((volumeReal_sub_self_eq_choose_mul_iff_isSimplex hbody.isCompact hbody.convex
      hbody.nonempty_interior).mpr hsimp)
  exact ⟨hbody.isCompact, hbody.convex, hbody.nonempty_interior, hvol, hsub, hlt, hnot⟩

/-- Empty-interior sharpness witness in `ℝ²`: the singleton `{0}` is compact and convex and
satisfies `volume.real ({0} - {0}) = 0 = C(4, 2) * volume.real {0}`, yet has empty interior and is
not a simplex. -/
theorem singleton_zero_euclideanTwo_rogersShephard_sharp :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {0}
    IsCompact K ∧ Convex ℝ K ∧ ¬ (interior K).Nonempty ∧
      volume.real (K - K) =
        (Nat.choose (2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ) *
          volume.real K ∧
      ¬ IsSimplex K := by
  intro K
  have hnot_int : ¬ (interior K).Nonempty := fun hint ↦
    not_isConvexBody_singleton_zero_euclideanSpace 2 ⟨convex_singleton 0, isCompact_singleton, hint⟩
  have hsub_eq : K - K = K := by simp [K]
  have hvol : volume.real K = 0 := by simp [K, measureReal_def]
  have heq : volume.real (K - K) =
      (Nat.choose (2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ) *
        volume.real K := by
    rw [hsub_eq, hvol, mul_zero]
  exact ⟨isCompact_singleton, convex_singleton 0, hnot_int, heq,
    fun h ↦ hnot_int h.nonempty_interior⟩

end Witnesses

end Convex
