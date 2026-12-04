module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.LpMinkowski.Simplex
public import PaperLib.Geometry.Convex.MixedVolume.Basic

import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolynomial
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Lutwak–Yang–Zhang Slice Bound and the Planar $L_p$-Rogers–Shephard Inequality

This module establishes the general-dimension Lutwak–Yang–Zhang slice-integral volume bound for
$L_p$-difference bodies $K +_p (-K)$ and uses it, together with Minkowski's two-body polynomial
expansion and the classical Rogers–Shephard inequality, to prove the sharp planar
$L_p$-Rogers–Shephard inequality of Bianchini and Colesanti (2008) across all exponents
$p \in (1, \infty]$ with Hölder conjugate $q \in [1, \infty)$:

- **Radial gauge integral with real exponent** (`Convex.setIntegral_one_sub_gauge_rpow`):
  layer-cake evaluation of $\int_\Omega (1 - \mathrm{gauge}_\Omega(x)^q)\,\mathrm{d}x =
  \mathrm{vol}(\Omega) / (1 + \dim_{\mathbb{R}} E / q)$ for any compact convex $\Omega$ containing
  $0$ in its interior and any $q > 0$.
- **General-dimension Lutwak–Yang–Zhang slice-integral bound**
  (`Convex.intervalIntegrable_volumeReal_lyzSlice`,
  `Convex.volumeReal_lpMinkowskiSum_neg_le_one_add_div_mul_integral_slice`):
  for any compact convex $K \subseteq E$ with $0 \in K$,
  $$\mathrm{vol}(K +_p (-K)) \le \Bigl(1 + \frac{\dim_{\mathbb{R}} E}{q}\Bigr)
    \int_0^1 \mathrm{vol}\bigl((1 - t)^{1/q} K + t^{1/q}(-K)\bigr)\,\mathrm{d}t.$$
- **Planar $L_p$-Rogers–Shephard constant and mixed-volume bound**
  (`Convex.lpRogersShephardConst_two_eq`, `Convex.two_lt_lpRogersShephardConst_two`,
  `Convex.one_lt_lpRogersShephardConst_two_div_two`, `Convex.lpRogersShephardConst_two_two`,
  `Convex.volumeReal_sub_self_eq_two_mul_add_two_mul_mixedVolumePair_fin_two`,
  `Convex.mixedVolumePair_one_neg_le_two_mul_volumeReal_fin_two`):
  closed form $c_{2, q} = 2 + 4 / \binom{2/q}{1/q}_\Gamma > 2$ (with $c_{2, 2} = 2 + \pi$) and the
  sharp planar mixed-volume bound $V(K, -K) \le 2\,\mathrm{vol}(K)$.
- **Planar $L_p$-Rogers–Shephard inequality** (`Convex.volumeReal_lpMinkowskiSum_neg_le_fin_two`,
  `Convex.volume_lpMinkowskiSum_neg_le_fin_two`,
  `Convex.volumeReal_lpMinkowskiSum_neg_le_of_finrank_eq_two`) and **witnesses**
  (`Convex.fullSimplex_two_lpRogersShephard_two_eq`,
  `Convex.symmUnitCube_two_lpRogersShephard_top_strict`,
  `Convex.vadd_symmUnitCube_two_lpRogersShephard_zero_mem_sharp`):
  equality on the standard $2$-simplex at $p = q = 2$, strict inequality on
  `Convex.symmUnitCube 2` at $p = \infty, q = 1$, and sharpness of the hypothesis $0 \in K$.

## Main declarations

- `Convex.setIntegral_one_sub_gauge_rpow`
- `Convex.intervalIntegrable_volumeReal_lyzSlice`,
  `Convex.volumeReal_lpMinkowskiSum_neg_le_one_add_div_mul_integral_slice`
- `Convex.lpRogersShephardConst_two_eq`, `Convex.two_lt_lpRogersShephardConst_two`,
  `Convex.one_lt_lpRogersShephardConst_two_div_two`, `Convex.lpRogersShephardConst_two_two`
- `Convex.volumeReal_sub_self_eq_two_mul_add_two_mul_mixedVolumePair_fin_two`,
  `Convex.mixedVolumePair_one_neg_le_two_mul_volumeReal_fin_two`
- `Convex.volumeReal_lpMinkowskiSum_neg_le_fin_two`,
  `Convex.volume_lpMinkowskiSum_neg_le_fin_two`,
  `Convex.volumeReal_lpMinkowskiSum_neg_le_of_finrank_eq_two`
- `Convex.fullSimplex_two_lpRogersShephard_two_eq`,
  `Convex.symmUnitCube_two_lpRogersShephard_top_strict`,
  `Convex.vadd_symmUnitCube_two_lpRogersShephard_zero_mem_sharp`
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Radial gauge integral with real exponent $q > 0$ -/

section GaugeRadialRpowIntegral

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

/-- **Layer-cake radial gauge integral with real exponent**: for any compact convex set `Ω` with
`0 ∈ interior Ω` in a finite-dimensional real normed space equipped with an additive Haar measure
and any real exponent `q > 0`,
$$\int_\Omega \bigl(1 - \mathrm{gauge}_\Omega(x)^q\bigr)\,\mathrm{d}x
  = \frac{\mathrm{vol}(\Omega)}{1 + \dim_{\mathbb{R}} E / q}.$$ -/
theorem setIntegral_one_sub_gauge_rpow {Ω : Set E} (hΩ_conv : Convex ℝ Ω) (hΩ_cpt : IsCompact Ω)
    (hΩ_int : (0 : E) ∈ interior Ω) {q : ℝ} (hq : 0 < q) :
    ∫ x in Ω, (1 - gauge Ω x ^ q) =
      volume.real Ω / (1 + (Module.finrank ℝ E : ℝ) / q) := by
  set n : ℕ := Module.finrank ℝ E
  rcases eq_or_ne n 0 with hn | hn
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn
    have hcongr : ∀ x ∈ Ω, 1 - gauge Ω x ^ q = 1 := fun x _ ↦ by
      rw [Subsingleton.elim x 0, gauge_zero, Real.zero_rpow hq.ne', sub_zero]
    rw [setIntegral_congr_fun hΩ_cpt.isClosed.measurableSet hcongr, setIntegral_const, smul_eq_mul,
      mul_one, hn, Nat.cast_zero, zero_div, add_zero, div_one]
  have hΩ_nhds : Ω ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp hΩ_int
  let f : E → ℝ := fun x ↦ 1 - gauge Ω x ^ q
  have hf_cont : Continuous f :=
    continuous_const.sub ((continuous_gauge hΩ_conv hΩ_nhds).rpow_const fun _ ↦ Or.inr hq.le)
  have hf_int : Integrable f (volume.restrict Ω) :=
    hf_cont.continuousOn.integrableOn_compact hΩ_cpt
  have hf_nn : 0 ≤ᵐ[volume.restrict Ω] f :=
    ae_restrict_of_forall_mem hΩ_cpt.isClosed.measurableSet fun x hx ↦
      sub_nonneg.mpr (Real.rpow_le_one (gauge_nonneg x) (gauge_le_one_of_mem hx) hq.le)
  have hf_bdd : f ≤ᵐ[volume.restrict Ω] fun _ ↦ (1 : ℝ) :=
    ae_restrict_of_forall_mem hΩ_cpt.isClosed.measurableSet fun x _ ↦
      sub_le_self 1 (Real.rpow_nonneg (gauge_nonneg x) q)
  rw [hf_int.integral_eq_integral_Ioc_meas_le hf_nn hf_bdd]
  have hslice : ∀ s ∈ Ioc (0 : ℝ) 1,
      (volume.restrict Ω).real {x : E | s ≤ f x} =
        (1 - s) ^ ((n : ℝ) / q) * volume.real Ω := by
    intro s hs
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hinv_nn : 0 ≤ 1 / q := by positivity
    set r : ℝ := (1 - s) ^ (1 / q)
    have hr_nn : 0 ≤ r := Real.rpow_nonneg hs1 _
    have hset : {x : E | s ≤ f x} ∩ Ω = r • Ω := by
      ext x
      rw [mem_inter_iff, mem_ofPred_eq, mem_smul_iff_gauge_le hΩ_conv hΩ_cpt hΩ_int hr_nn]
      constructor
      · rintro ⟨hsf, _⟩
        have hle : gauge Ω x ^ q ≤ 1 - s := by dsimp [f] at hsf; linarith
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (gauge_nonneg x) q) hle hinv_nn
        rwa [← Real.rpow_mul (gauge_nonneg x), mul_one_div_cancel hq.ne', Real.rpow_one] at hpow
      · intro hgx
        have hr1 : r ≤ 1 := Real.rpow_le_one hs1 (sub_le_self 1 hs.1.le) hinv_nn
        have hxΩ : x ∈ Ω := by
          simpa [hΩ_cpt.isClosed.closure_eq] using
            (gauge_le_one_iff_mem_closure hΩ_conv hΩ_nhds).mp (hgx.trans hr1)
        refine ⟨?_, hxΩ⟩
        have hpow := Real.rpow_le_rpow (gauge_nonneg x) hgx hq.le
        rw [← Real.rpow_mul hs1, one_div_mul_cancel hq.ne', Real.rpow_one] at hpow
        dsimp [f]; linarith
    have hmeas : MeasurableSet {x : E | s ≤ f x} :=
      (isClosed_le continuous_const hf_cont).measurableSet
    have hrpow : r ^ n = (1 - s) ^ ((n : ℝ) / q) := by
      rw [← Real.rpow_natCast r n, ← Real.rpow_mul hs1, one_div_mul_eq_div]
    rw [measureReal_def, Measure.restrict_apply hmeas, hset,
      Measure.addHaar_smul_of_nonneg volume hr_nn Ω, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr_nn n), ← measureReal_def, hrpow]
  have hint_eval : ∫ s in (0 : ℝ)..1, (1 - s) ^ ((n : ℝ) / q) =
      (1 + (n : ℝ) / q)⁻¹ := by
    have hbeta := one_add_div_mul_integral_rpow_eq_inv_gammaChoose (le_refl n) hq
    have hnq : -1 < (n : ℝ) / q := by linarith [div_nonneg (Nat.cast_nonneg n) hq.le]
    simp only [tsub_self, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one,
      Real.gammaChoose_self_of_lt hnq, inv_one] at hbeta
    exact eq_inv_of_mul_eq_one_right hbeta
  rw [setIntegral_congr_fun measurableSet_Ioc hslice, integral_mul_const,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ), hint_eval, inv_mul_eq_div]

end GaugeRadialRpowIntegral

/-! ### 2. General-dimension Lutwak–Yang–Zhang slice-integral volume bound -/

section LyzSliceHelpers

private lemma one_le_of_holderConjugate_ofReal {p : ℝ≥0∞} {q : ℝ}
    (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q)) :
    1 ≤ p ∧ 1 ≤ q := by
  refine ⟨ENNReal.HolderConjugate.one_le p (ENNReal.ofReal q), ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q :=
    ENNReal.HolderConjugate.one_le (ENNReal.ofReal q) p
  by_contra hlt
  push Not at hlt
  have h2 : ENNReal.ofReal q < 1 := by
    rcases le_or_gt q 0 with hq0 | hq0
    · rw [ENNReal.ofReal_of_nonpos hq0]; exact zero_lt_one
    · rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt
  exact not_lt_of_ge h1 h2

private lemma smul_mem_smul_of_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : Set E} (hM : Convex ℝ M) (h0M : (0 : E) ∈ M) {x : E} (hx : x ∈ M)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a • x ∈ b • M := by
  rcases (ha.trans hab).eq_or_lt with rfl | hb_pos
  · obtain rfl : a = 0 := le_antisymm hab ha
    exact ⟨0, h0M, by simp⟩
  · refine ⟨(a / b) • x, ?_, by dsimp only; rw [smul_smul, mul_div_cancel₀ _ hb_pos.ne']⟩
    have hcomb := hM hx h0M (div_nonneg ha hb_pos.le)
      (sub_nonneg.mpr ((div_le_one hb_pos).mpr hab)) (add_sub_cancel _ _)
    simpa using hcomb

private def lyzIncidence {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : ℝ) (K : Set E) : Set (E × ℝ) :=
  {w : E × ℝ | w.2 ∈ Icc (0 : ℝ) 1 ∧ w.1 ∈ (1 - w.2) ^ (1 / q) • K + w.2 ^ (1 / q) • (-K)}

private lemma preimage_lyzIncidence_of_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : ℝ) (K : Set E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (fun z : E ↦ (z, t)) ⁻¹' lyzIncidence q K =
      (1 - t) ^ (1 / q) • K + t ^ (1 / q) • (-K) := by
  ext z
  exact ⟨fun h ↦ h.2, fun hz ↦ ⟨ht, hz⟩⟩

private lemma preimage_lyzIncidence_of_notMem {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : ℝ) (K : Set E) {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    (fun z : E ↦ (z, t)) ⁻¹' lyzIncidence q K = ∅ := by
  ext z
  exact ⟨fun h ↦ ht h.1, False.elim⟩

private lemma isCompact_lyzIncidence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 0 < q) {K : Set E} (hK_cpt : IsCompact K) :
    IsCompact (lyzIncidence q K) := by
  have hinv_nn : 0 ≤ 1 / q := by positivity
  have himg : lyzIncidence q K =
      (fun u : ℝ × E × E ↦ ((1 - u.1) ^ (1 / q) • u.2.1 + u.1 ^ (1 / q) • u.2.2, u.1)) ''
        (Icc (0 : ℝ) 1 ×ˢ (K ×ˢ (-K))) := by
    ext ⟨z, t⟩
    constructor
    · intro h
      obtain ⟨ht, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hzy⟩ := h
      exact ⟨(t, x, y), ⟨ht, hx, hy⟩, Prod.ext hzy rfl⟩
    · rintro ⟨⟨t', x, y⟩, ⟨ht', hx, hy⟩, h⟩
      obtain ⟨h1, rfl⟩ := Prod.mk.inj h
      exact ⟨ht', _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h1⟩
  rw [himg]
  refine (isCompact_Icc.prod (hK_cpt.prod hK_cpt.neg)).image ?_
  refine Continuous.prodMk ?_ continuous_fst
  exact (((continuous_const.sub continuous_fst).rpow_const fun _ ↦ Or.inr hinv_nn).smul
      (continuous_fst.comp continuous_snd)).add
    ((continuous_fst.rpow_const fun _ ↦ Or.inr hinv_nn).smul
      (continuous_snd.comp continuous_snd))

private lemma one_sub_gauge_rpow_le_lyzFiber {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℝ≥0∞} {q : ℝ}
    (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q))
    {K : Set E} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (h0K : (0 : E) ∈ K)
    (hint : (interior K).Nonempty) {z : E} (hz : z ∈ lpMinkowskiSum p K (-K)) :
    ENNReal.ofReal (1 - gauge (lpMinkowskiSum p K (-K)) z ^ q) ≤
      volume (Prod.mk z ⁻¹' lyzIncidence q K) := by
  have ⟨hp1, hq1⟩ := one_le_of_holderConjugate_ofReal hpq
  have hq_pos : 0 < q := by linarith
  have hinv_nn : 0 ≤ 1 / q := by positivity
  have h0neg : (0 : E) ∈ -K := by simpa using h0K
  set D : Set E := lpMinkowskiSum p K (-K)
  have hD_conv : Convex ℝ D := convex_lpMinkowskiSum p K (-K)
  have hD_cpt : IsCompact D :=
    isCompact_lpMinkowskiSum hp1 hK_cpt.isBounded h0K hK_cpt.neg.isBounded h0neg
  have hD_int : (0 : E) ∈ interior D :=
    zero_mem_interior_lpMinkowskiSum_neg hp1 hK_cpt.isBounded h0K hint
  have hD_nhds : D ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp hD_int
  set g : ℝ := gauge D z
  have hg_nn : 0 ≤ g := gauge_nonneg z
  have hg_le : g ≤ 1 := gauge_le_one_of_mem hz
  rcases hg_nn.eq_or_lt with hg0 | hg_pos
  · have hD_abs : Absorbent ℝ D := absorbent_nhds_zero hD_nhds
    have hD_bdd : Bornology.IsVonNBounded ℝ D :=
      (NormedSpace.isVonNBounded_iff ℝ).mpr hD_cpt.isBounded
    have hz0 : z = 0 := (gauge_eq_zero hD_abs hD_bdd).mp hg0.symm
    have hsub : Icc (0 : ℝ) 1 ⊆ Prod.mk z ⁻¹' lyzIncidence q K := fun t ht ↦ by
      simp only [mem_preimage, lyzIncidence, hz0]
      exact ⟨ht, 0, ⟨0, h0K, smul_zero _⟩, 0, ⟨0, h0neg, smul_zero _⟩, add_zero 0⟩
    calc ENNReal.ofReal (1 - g ^ q)
        = ENNReal.ofReal (1 - 0) := by rw [← hg0, Real.zero_rpow hq_pos.ne']
      _ = volume (Icc (0 : ℝ) 1) := by rw [Real.volume_Icc]
      _ ≤ volume (Prod.mk z ⁻¹' lyzIncidence q K) := measure_mono hsub
  · set w : E := g⁻¹ • z
    have hw_gauge : gauge D w ≤ 1 := by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hg_pos.le), smul_eq_mul,
        inv_mul_cancel₀ hg_pos.ne']
    have hw_mem : w ∈ D := by
      simpa [hD_cpt.isClosed.closure_eq] using
        (gauge_le_one_iff_mem_closure hD_conv hD_nhds).mp hw_gauge
    obtain ⟨t₀, ht₀, x₀, hx₀, y₀, hy₀, hw_eq⟩ :=
      (mem_lpMinkowskiSum_iff_exists hpq hK_cpt hK_conv h0K
        hK_cpt.neg hK_conv.neg h0neg).mp hw_mem
    have hgq_nn : 0 ≤ g ^ q := Real.rpow_nonneg hg_pos.le q
    have hgq_le : g ^ q ≤ 1 := Real.rpow_le_one hg_pos.le hg_le hq_pos.le
    have hg_rpow : (g ^ q) ^ (1 / q) = g := by
      rw [← Real.rpow_mul hg_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    have hz_eq : (g ^ q * (1 - t₀)) ^ (1 / q) • x₀ + (g ^ q * t₀) ^ (1 / q) • y₀ = z := by
      have h1 : (g ^ q * (1 - t₀)) ^ (1 / q) = g * (1 - t₀) ^ (1 / q) := by
        rw [Real.mul_rpow hgq_nn (sub_nonneg.mpr ht₀.2), hg_rpow]
      have h2 : (g ^ q * t₀) ^ (1 / q) = g * t₀ ^ (1 / q) := by
        rw [Real.mul_rpow hgq_nn ht₀.1, hg_rpow]
      calc (g ^ q * (1 - t₀)) ^ (1 / q) • x₀ + (g ^ q * t₀) ^ (1 / q) • y₀
          = g • ((1 - t₀) ^ (1 / q) • x₀ + t₀ ^ (1 / q) • y₀) := by
              rw [h1, h2, smul_add, smul_smul, smul_smul]
        _ = g • w := by rw [hw_eq]
        _ = z := smul_inv_smul₀ hg_pos.ne' z
    set a : ℝ := g ^ q * t₀
    set b : ℝ := 1 - g ^ q * (1 - t₀)
    have hba : b - a = 1 - g ^ q := by dsimp [a, b]; ring
    have hsub : Icc a b ⊆ Prod.mk z ⁻¹' lyzIncidence q K := by
      intro t ⟨hat, htb⟩
      have ht0 : 0 ≤ t := (mul_nonneg hgq_nn ht₀.1).trans hat
      have ht1 : t ≤ 1 := htb.trans (sub_le_self 1 (mul_nonneg hgq_nn (sub_nonneg.mpr ht₀.2)))
      refine ⟨⟨ht0, ht1⟩, ?_⟩
      rw [← hz_eq]
      have hle1 : (g ^ q * (1 - t₀)) ^ (1 / q) ≤ (1 - t) ^ (1 / q) :=
        Real.rpow_le_rpow (mul_nonneg hgq_nn (sub_nonneg.mpr ht₀.2))
          (by dsimp [b] at htb; linarith) hinv_nn
      have hle2 : (g ^ q * t₀) ^ (1 / q) ≤ t ^ (1 / q) :=
        Real.rpow_le_rpow (mul_nonneg hgq_nn ht₀.1) hat hinv_nn
      exact add_mem_add
        (smul_mem_smul_of_zero_mem hK_conv h0K hx₀ (Real.rpow_nonneg
          (mul_nonneg hgq_nn (sub_nonneg.mpr ht₀.2)) _) hle1)
        (smul_mem_smul_of_zero_mem hK_conv.neg h0neg hy₀
          (Real.rpow_nonneg (mul_nonneg hgq_nn ht₀.1) _) hle2)
    calc ENNReal.ofReal (1 - g ^ q)
        = ENNReal.ofReal (b - a) := by rw [hba]
      _ = volume (Icc a b) := (Real.volume_Icc).symm
      _ ≤ volume (Prod.mk z ⁻¹' lyzIncidence q K) := measure_mono hsub

end LyzSliceHelpers

section LyzSliceBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Integrability of the Lutwak–Yang–Zhang slice volume
`t ↦ volume.real ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • (-K))` on `[0, 1]`. -/
theorem intervalIntegrable_volumeReal_lyzSlice
    {p : ℝ≥0∞} {q : ℝ} (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q))
    {K : Set E} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (h0K : (0 : E) ∈ K) :
    IntervalIntegrable
      (fun t : ℝ ↦ volume.real ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • (-K)))
      volume 0 1 := by
  have ⟨hp1, hq1⟩ := one_le_of_holderConjugate_ofReal hpq
  have hq_pos : 0 < q := by linarith
  have hInc_cpt : IsCompact (lyzIncidence q K) := isCompact_lyzIncidence hq_pos hK_cpt
  have hInc_meas : MeasurableSet (lyzIncidence q K) := hInc_cpt.isClosed.measurableSet
  set D : Set E := lpMinkowskiSum p K (-K) with hD_def
  have hD_cpt : IsCompact D :=
    isCompact_lpMinkowskiSum hp1 hK_cpt.isBounded h0K hK_cpt.neg.isBounded (by simpa using h0K)
  have hD_eq := lpMinkowskiSum_eq_biUnion hpq hK_cpt hK_conv h0K
    hK_cpt.neg hK_conv.neg (by simpa using h0K)
  let g : ℝ → ℝ := fun t ↦ (volume ((fun z : E ↦ (z, t)) ⁻¹' lyzIncidence q K)).toReal
  have hg_meas : Measurable g := (measurable_measure_prodMk_right hInc_meas).ennreal_toReal
  have hg_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ volume.real D := by
    intro t ht
    have hpre := preimage_lyzIncidence_of_mem q K ht
    have hsub : (1 - t) ^ (1 / q) • K + t ^ (1 / q) • (-K) ⊆ D := by
      rw [hD_def, hD_eq]
      exact subset_biUnion_of_mem
        (u := fun s : ℝ ↦ (1 - s) ^ (1 / q) • K + s ^ (1 / q) • (-K)) ht
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    change (volume ((fun z : E ↦ (z, t)) ⁻¹' lyzIncidence q K)).toReal ≤ volume.real D
    rw [hpre, ← measureReal_def]
    exact measureReal_mono hsub hD_cpt.measure_lt_top.ne
  have hg_int : IntegrableOn g (Icc (0 : ℝ) 1) volume :=
    IntegrableOn.of_bound isCompact_Icc.measure_lt_top hg_meas.aestronglyMeasurable
      (volume.real D)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hg_bdd))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  refine hg_int.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
  change (volume ((fun z : E ↦ (z, t)) ⁻¹' lyzIncidence q K)).toReal =
    volume.real ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • (-K))
  rw [preimage_lyzIncidence_of_mem q K ht, measureReal_def]

/-- **Lutwak–Yang–Zhang Slice-Integral Volume Bound**: in any finite-dimensional real inner product
space `E` equipped with an additive Haar measure, for $p \in (1, \infty]$ with Hölder conjugate
$q \in [1, \infty)$ satisfying `ENNReal.HolderConjugate p (ENNReal.ofReal q)` and any compact
convex set `K` containing `0`,
$$\mathrm{vol}(K +_p (-K)) \le \Bigl(1 + \frac{\dim_{\mathbb{R}} E}{q}\Bigr)
  \int_0^1 \mathrm{vol}\bigl((1 - t)^{1/q} K + t^{1/q}(-K)\bigr)\,\mathrm{d}t.$$ -/
theorem volumeReal_lpMinkowskiSum_neg_le_one_add_div_mul_integral_slice
    {p : ℝ≥0∞} {q : ℝ} (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q))
    {K : Set E} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (h0K : (0 : E) ∈ K) :
    volume.real (lpMinkowskiSum p K (-K)) ≤
      (1 + (Module.finrank ℝ E : ℝ) / q) *
        ∫ t in (0 : ℝ)..1,
          volume.real ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • (-K)) := by
  have ⟨hp1, hq1⟩ := one_le_of_holderConjugate_ofReal hpq
  have hq_pos : 0 < q := by linarith
  have h0neg : (0 : E) ∈ -K := by simpa using h0K
  set n : ℕ := Module.finrank ℝ E
  set D : Set E := lpMinkowskiSum p K (-K)
  have hcoeff_pos : 0 < 1 + (n : ℝ) / q := by positivity
  by_cases hint : (interior K).Nonempty
  · have hD_conv : Convex ℝ D := convex_lpMinkowskiSum p K (-K)
    have hD_cpt : IsCompact D :=
      isCompact_lpMinkowskiSum hp1 hK_cpt.isBounded h0K hK_cpt.neg.isBounded h0neg
    have hD_int : (0 : E) ∈ interior D :=
      zero_mem_interior_lpMinkowskiSum_neg hp1 hK_cpt.isBounded h0K hint
    have hD_nhds : D ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp hD_int
    have hInc_meas : MeasurableSet (lyzIncidence q K) :=
      (isCompact_lyzIncidence hq_pos hK_cpt).isClosed.measurableSet
    have hg_cont : Continuous (fun z : E ↦ 1 - gauge D z ^ q) :=
      continuous_const.sub ((continuous_gauge hD_conv hD_nhds).rpow_const fun _ ↦ Or.inr hq_pos.le)
    have hg_int : IntegrableOn (fun z : E ↦ 1 - gauge D z ^ q) D volume :=
      hg_cont.continuousOn.integrableOn_compact hD_cpt
    have hg_nn : 0 ≤ᵐ[volume.restrict D] fun z : E ↦ 1 - gauge D z ^ q :=
      ae_restrict_of_forall_mem hD_cpt.isClosed.measurableSet fun z hz ↦
        sub_nonneg.mpr (Real.rpow_le_one (gauge_nonneg z) (gauge_le_one_of_mem hz) hq_pos.le)
    have hslice_int : IntegrableOn
        (fun t : ℝ ↦ volume.real ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • (-K)))
        (Icc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
        (intervalIntegrable_volumeReal_lyzSlice hpq hK_cpt hK_conv h0K)
    have hslice_nn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun t : ℝ ↦ volume.real ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • (-K)) :=
      Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg
    have htslice : ∀ t : ℝ, volume ((fun z : E ↦ (z, t)) ⁻¹' lyzIncidence q K) =
        (Icc (0 : ℝ) 1).indicator (fun s ↦
          ENNReal.ofReal (volume.real ((1 - s) ^ (1 / q) • K + s ^ (1 / q) • (-K)))) t := by
      intro t
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · simp only [indicator_of_mem ht]
        have hcpt : IsCompact ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • (-K)) :=
          (hK_cpt.smul _).add (hK_cpt.neg.smul _)
        rw [preimage_lyzIncidence_of_mem q K ht, measureReal_def,
          ENNReal.ofReal_toReal hcpt.measure_lt_top.ne]
      · simp only [indicator_of_notMem ht]
        rw [preimage_lyzIncidence_of_notMem q K ht, measure_empty]
    have hprod_le : ENNReal.ofReal (volume.real D / (1 + (n : ℝ) / q)) ≤
        ENNReal.ofReal
          (∫ t in (0 : ℝ)..1,
            volume.real ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • (-K))) := by
      calc ENNReal.ofReal (volume.real D / (1 + (n : ℝ) / q))
          = ENNReal.ofReal (∫ z in D, (1 - gauge D z ^ q)) := by
              rw [setIntegral_one_sub_gauge_rpow hD_conv hD_cpt hD_int hq_pos]
        _ = ∫⁻ z in D, ENNReal.ofReal (1 - gauge D z ^ q) :=
              ofReal_integral_eq_lintegral_ofReal hg_int hg_nn
        _ ≤ ∫⁻ z in D, volume (Prod.mk z ⁻¹' lyzIncidence q K) :=
              setLIntegral_mono' hD_cpt.isClosed.measurableSet fun z hz ↦
                one_sub_gauge_rpow_le_lyzFiber hpq hK_cpt hK_conv h0K hint hz
        _ ≤ ∫⁻ z : E, volume (Prod.mk z ⁻¹' lyzIncidence q K) :=
              setLIntegral_le_lintegral D _
        _ = (volume.prod volume) (lyzIncidence q K) :=
              (Measure.prod_apply hInc_meas).symm
        _ = ∫⁻ t : ℝ, volume ((fun z : E ↦ (z, t)) ⁻¹' lyzIncidence q K) :=
              Measure.prod_apply_symm hInc_meas
        _ = ∫⁻ t in Icc (0 : ℝ) 1,
              ENNReal.ofReal (volume.real ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • (-K))) := by
              simp_rw [htslice]
              exact lintegral_indicator measurableSet_Icc _
        _ = ENNReal.ofReal
              (∫ t in Icc (0 : ℝ) 1,
                volume.real ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • (-K))) :=
              (ofReal_integral_eq_lintegral_ofReal hslice_int hslice_nn).symm
        _ = ENNReal.ofReal
              (∫ t in (0 : ℝ)..1,
                volume.real ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • (-K))) := by
              rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
                ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    have hdiv_le : volume.real D / (1 + (n : ℝ) / q) ≤
        ∫ t in (0 : ℝ)..1,
          volume.real ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • (-K)) :=
      (ENNReal.ofReal_le_ofReal_iff
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ measureReal_nonneg)).mp hprod_le
    exact (div_le_iff₀ hcoeff_pos).mp hdiv_le |>.trans_eq (mul_comm _ _)
  · have hspan_ne : affineSpan ℝ K ≠ ⊤ := fun htop ↦
      hint (hK_conv.interior_nonempty_iff_affineSpan_eq_top.mpr htop)
    have hKne : K.Nonempty := ⟨0, h0K⟩
    let V : Submodule ℝ E := vectorSpan ℝ K
    have hV_ne : V ≠ ⊤ := fun htop ↦
      hspan_ne ((AffineSubspace.direction_eq_top_iff_of_nonempty
        (hKne.mono (subset_affineSpan ℝ K))).mp (by rwa [direction_affineSpan]))
    have hK_sub_V : ∀ x ∈ K, x ∈ V := fun x hx ↦ by
      simpa [V, vsub_eq_sub] using vsub_mem_vectorSpan ℝ hx h0K
    have hD_sub_V : D ⊆ (V : Set E) := by
      intro z hz
      obtain ⟨t, _, x, hx, y, hy, rfl⟩ :=
        (mem_lpMinkowskiSum_iff_exists hpq hK_cpt hK_conv h0K
          hK_cpt.neg hK_conv.neg h0neg).mp hz
      exact V.add_mem (V.smul_mem _ (hK_sub_V x hx))
        (V.smul_mem _ (by simpa using V.neg_mem (hK_sub_V (-y) (mem_neg.mp hy))))
    have hvolD : volume D = 0 :=
      measure_mono_null hD_sub_V (Measure.addHaar_submodule volume V hV_ne)
    rw [measureReal_def, hvolD, ENNReal.toReal_zero]
    exact mul_nonneg hcoeff_pos.le
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ measureReal_nonneg)

end LyzSliceBound

/-! ### 3. Planar $L_p$-Rogers–Shephard constant -/

section PlanarConst

/-- Closed form of the planar $L_p$-Rogers–Shephard constant for $q > 0$:
$$c_{2, q} = 2 + \frac{4}{\binom{2/q}{1/q}_\Gamma}.$$ -/
theorem lpRogersShephardConst_two_eq {q : ℝ} (hq : 0 < q) :
    lpRogersShephardConst 2 q = 2 + 4 / Real.gammaChoose (2 / q) (1 / q) := by
  rw [lpRogersShephardConst_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h2q : (-1 : ℝ) < (2 : ℝ) / q := by linarith [div_pos two_pos hq]
  have hc0 : Nat.choose 2 0 = 1 := by decide
  have hc1 : Nat.choose 2 1 = 2 := by decide
  have hc2 : Nat.choose 2 2 = 1 := by decide
  rw [hc0, hc1, hc2]
  push_cast
  rw [zero_div, Real.gammaChoose_zero_right_of_lt h2q, Real.gammaChoose_self_of_lt h2q]
  ring

/-- Strict lower bound $2 < c_{2, q}$ for every $q > 0$. -/
theorem two_lt_lpRogersShephardConst_two {q : ℝ} (hq : 0 < q) :
    2 < lpRogersShephardConst 2 q := by
  rw [lpRogersShephardConst_two_eq hq]
  have hgc_pos : 0 < Real.gammaChoose (2 / q) (1 / q) := by
    refine Real.gammaChoose_pos (by linarith [div_pos two_pos hq])
      (by linarith [div_pos one_pos hq]) ?_
    rw [show (2 : ℝ) / q - 1 / q = 1 / q by ring]
    linarith [div_pos one_pos hq]
  linarith [div_pos (by norm_num : (0 : ℝ) < 4) hgc_pos]

/-- Equivalent halved form $1 < c_{2, q} / 2$ (so $c_{2, q} / 2 - 1 > 0$) for every $q > 0$. -/
theorem one_lt_lpRogersShephardConst_two_div_two {q : ℝ} (hq : 0 < q) :
    1 < lpRogersShephardConst 2 q / 2 := by
  linarith [two_lt_lpRogersShephardConst_two hq]

/-- At $q = 2$ (corresponding to $p = 2$), $c_{2, 2} = 2 + \pi$. -/
@[simp, grind =]
theorem lpRogersShephardConst_two_two :
    lpRogersShephardConst 2 2 = 2 + Real.pi := by
  rw [lpRogersShephardConst_two_eq two_pos, div_self two_pos.ne', Real.gammaChoose_def]
  have hg2 : Real.Gamma (1 + 1) = 1 := by
    simpa using Real.Gamma_nat_eq_factorial 1
  have hg32 : Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    ring
  rw [show (1 : ℝ) - 1 / 2 + 1 = 1 / 2 + 1 by ring, hg2, hg32]
  have hsq : Real.sqrt Real.pi / 2 * (Real.sqrt Real.pi / 2) = Real.pi / 4 := by
    calc Real.sqrt Real.pi / 2 * (Real.sqrt Real.pi / 2)
        = (Real.sqrt Real.pi) ^ 2 / 4 := by ring
      _ = Real.pi / 4 := by rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hsq]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

end PlanarConst

/-! ### 4. Planar mixed-volume bound and Bianchini–Colesanti inequality -/

section PlanarInequality

/-- Planar Minkowski difference-body expansion: for any nonempty compact convex
$K \subseteq \mathbb{R}^2$,
$$\mathrm{vol}(K - K) = 2\,\mathrm{vol}(K) + 2\,V(K, -K).$$ -/
theorem volumeReal_sub_self_eq_two_mul_add_two_mul_mixedVolumePair_fin_two
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hKne : K.Nonempty) :
    volume.real (K - K) = 2 * volume.real K + 2 * mixedVolumePair 1 K (-K) := by
  let Kbody : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ⟨K, hK_conv, hK_cpt, hKne⟩
  let Lbody : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    ⟨-K, hK_conv.neg, hK_cpt.neg, hKne.neg⟩
  have hpoly := volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair Kbody Lbody
    (a := 1) (b := 1) zero_le_one zero_le_one
  have hcoe : (((1 : ℝ) • Kbody + (1 : ℝ) • Lbody : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) = K - K := by
    rw [ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul]
    simp [Kbody, Lbody, sub_eq_add_neg]
  have hmv0 : mixedVolumePair 0 K (-K) = volume.real K := by
    change mixedVolumePair 0 (Kbody : Set (EuclideanSpace ℝ (Fin 2)))
      (Lbody : Set (EuclideanSpace ℝ (Fin 2))) = volume.real K
    rw [mixedVolumePair_zero]
    exact volumeReal_neg K
  have hmv2 : mixedVolumePair 2 K (-K) = volume.real K := by
    rw [mixedVolumePair_comm (le_refl 2) K (-K)]
    exact mixedVolumePair_zero Lbody Kbody
  rw [hcoe, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hpoly
  have hc0 : Nat.choose 2 0 = 1 := by decide
  have hc1 : Nat.choose 2 1 = 2 := by decide
  have hc2 : Nat.choose 2 2 = 1 := by decide
  change volume.real (K - K) =
    (Nat.choose 2 0 : ℝ) * 1 ^ 0 * 1 ^ (2 - 0) * mixedVolumePair 0 K (-K) +
    (Nat.choose 2 1 : ℝ) * 1 ^ 1 * 1 ^ (2 - 1) * mixedVolumePair 1 K (-K) +
    (Nat.choose 2 2 : ℝ) * 1 ^ 2 * 1 ^ (2 - 2) * mixedVolumePair 2 K (-K) at hpoly
  rw [hc0, hc1, hc2, hmv0, hmv2] at hpoly
  norm_num at hpoly
  linarith

/-- **Planar Mixed-Volume Bound**: for any compact convex set $K \subseteq \mathbb{R}^2$,
$$V(K, -K) \le 2\,\mathrm{vol}(K).$$ -/
theorem mixedVolumePair_one_neg_le_two_mul_volumeReal_fin_two
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) :
    mixedVolumePair 1 K (-K) ≤ 2 * volume.real K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [mixedVolumePair_def, mixedVolume_def]
    have hsum_zero : ∑ I : Finset (Fin 2),
        (-1 : ℝ) ^ (2 - I.card) * volume.real
          (∑ i ∈ I, if (i : ℕ) < 1 then (∅ : Set (EuclideanSpace ℝ (Fin 2)))
            else -(∅ : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
      refine Finset.sum_eq_zero fun I _ ↦ ?_
      rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
      · have h0 : volume.real (0 : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
          change volume.real ({0} : Set (EuclideanSpace ℝ (Fin 2))) = 0
          simp [measureReal_def]
        simp [h0]
      · have hI_emp : (∑ i ∈ I, if (i : ℕ) < 1 then (∅ : Set (EuclideanSpace ℝ (Fin 2)))
            else -(∅ : Set (EuclideanSpace ℝ (Fin 2)))) = ∅ := by
          rw [← Finset.add_sum_erase _ _ hi₀]
          by_cases hlt : (i₀ : ℕ) < 1 <;> simp [hlt]
        rw [hI_emp]
        simp [measureReal_def]
    rw [hsum_zero, mul_zero]
    simp [measureReal_def]
  · have hexp := volumeReal_sub_self_eq_two_mul_add_two_mul_mixedVolumePair_fin_two
      hK_cpt hK_conv hKne
    have hrs := volumeReal_sub_self_le_choose_mul hK_conv hK_cpt
    rw [finrank_euclideanSpace_fin] at hrs
    have hc42 : Nat.choose 4 2 = 6 := by decide
    change volume.real (K - K) ≤ (Nat.choose 4 2 : ℝ) * volume.real K at hrs
    rw [hc42] at hrs
    push_cast at hrs
    linarith

/-- **Planar $L_p$-Rogers–Shephard Inequality** (Bianchini–Colesanti 2008): for any
$p \in (1, \infty]$ with Hölder conjugate $q \in [1, \infty)$ satisfying
`ENNReal.HolderConjugate p (ENNReal.ofReal q)` and any compact convex set
$K \subseteq \mathbb{R}^2$ containing `0`,
$$\mathrm{vol}(K +_p (-K)) \le c_{2, q}\,\mathrm{vol}(K).$$ -/
theorem volumeReal_lpMinkowskiSum_neg_le_fin_two
    {p : ℝ≥0∞} {q : ℝ} (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q))
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) :
    volume.real (lpMinkowskiSum p K (-K)) ≤ lpRogersShephardConst 2 q * volume.real K := by
  have ⟨_, hq1⟩ := one_le_of_holderConjugate_ofReal hpq
  have hq_pos : 0 < q := by linarith
  have hKne : K.Nonempty := ⟨0, h0K⟩
  let Kbody : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ⟨K, hK_conv, hK_cpt, hKne⟩
  let Lbody : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    ⟨-K, hK_conv.neg, hK_cpt.neg, hKne.neg⟩
  have hmv0 : mixedVolumePair 0 K (-K) = volume.real K := by
    change mixedVolumePair 0 (Kbody : Set (EuclideanSpace ℝ (Fin 2)))
      (Lbody : Set (EuclideanSpace ℝ (Fin 2))) = volume.real K
    rw [mixedVolumePair_zero]
    exact volumeReal_neg K
  have hmv1 : mixedVolumePair 1 K (-K) ≤ 2 * volume.real K :=
    mixedVolumePair_one_neg_le_two_mul_volumeReal_fin_two hK_cpt hK_conv
  have hmv2 : mixedVolumePair 2 K (-K) = volume.real K := by
    rw [mixedVolumePair_comm (le_refl 2) K (-K)]
    exact mixedVolumePair_zero Lbody Kbody
  have hmv_bound : ∀ k ∈ Finset.range (2 + 1),
      mixedVolumePair k K (-K) ≤ (Nat.choose 2 k : ℝ) * volume.real K := by
    intro k hk
    have hk_lt : k < 3 := Finset.mem_range.mp hk
    interval_cases k
    · simp [hmv0]
    · have hc1 : Nat.choose 2 1 = 2 := by decide
      simpa [hc1] using hmv1
    · simp [hmv2]
  have hslice_le : ∀ t ∈ Icc (0 : ℝ) 1,
      volume.real ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • (-K)) ≤
        (∑ k ∈ Finset.range (2 + 1),
          (Nat.choose 2 k : ℝ) ^ 2 * (1 - t) ^ ((k : ℝ) / q) *
            t ^ (((2 - k : ℕ) : ℝ) / q)) * volume.real K := by
    intro t ⟨ht0, ht1⟩
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    set a : ℝ := (1 - t) ^ (1 / q)
    set b : ℝ := t ^ (1 / q)
    have ha : 0 ≤ a := Real.rpow_nonneg h1t _
    have hb : 0 ≤ b := Real.rpow_nonneg ht0 _
    have hpoly := volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair Kbody Lbody ha hb
    have hcoe : ((a • Kbody + b • Lbody : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) = a • K + b • (-K) := by
      rw [ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul]
      rfl
    rw [hcoe] at hpoly
    change volume.real (a • K + b • (-K)) =
      ∑ k ∈ Finset.range (2 + 1),
        (Nat.choose 2 k : ℝ) * a ^ k * b ^ (2 - k) * mixedVolumePair k K (-K) at hpoly
    rw [hpoly, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hak : a ^ k = (1 - t) ^ ((k : ℝ) / q) := by
      rw [← Real.rpow_natCast a k, ← Real.rpow_mul h1t, one_div_mul_eq_div]
    have hbk : b ^ (2 - k) = t ^ (((2 - k : ℕ) : ℝ) / q) := by
      rw [← Real.rpow_natCast b (2 - k), ← Real.rpow_mul ht0, one_div_mul_eq_div]
    calc (Nat.choose 2 k : ℝ) * a ^ k * b ^ (2 - k) * mixedVolumePair k K (-K)
        ≤ (Nat.choose 2 k : ℝ) * a ^ k * b ^ (2 - k) *
            ((Nat.choose 2 k : ℝ) * volume.real K) :=
          mul_le_mul_of_nonneg_left (hmv_bound k hk) (by positivity)
      _ = (Nat.choose 2 k : ℝ) ^ 2 * (1 - t) ^ ((k : ℝ) / q) *
            t ^ (((2 - k : ℕ) : ℝ) / q) * volume.real K := by
          rw [hak, hbk]; ring
  have hrhs_int : IntervalIntegrable
      (fun t : ℝ ↦ (∑ k ∈ Finset.range (2 + 1),
        (Nat.choose 2 k : ℝ) ^ 2 * (1 - t) ^ ((k : ℝ) / q) *
          t ^ (((2 - k : ℕ) : ℝ) / q)) * volume.real K)
      volume 0 1 := by
    have hsum_int : IntervalIntegrable
        (∑ k ∈ Finset.range (2 + 1), fun t : ℝ ↦
          (Nat.choose 2 k : ℝ) ^ 2 * (1 - t) ^ ((k : ℝ) / q) *
            t ^ (((2 - k : ℕ) : ℝ) / q))
        volume 0 1 := by
      refine IntervalIntegrable.sum (Finset.range (2 + 1)) fun k _ ↦ ?_
      have hc1 : Continuous (fun t : ℝ ↦ (1 - t) ^ ((k : ℝ) / q)) :=
        (continuous_const.sub continuous_id).rpow_const
          fun _ ↦ Or.inr (div_nonneg (Nat.cast_nonneg k) hq_pos.le)
      have hc2 : Continuous (fun t : ℝ ↦ t ^ (((2 - k : ℕ) : ℝ) / q)) :=
        continuous_id.rpow_const
          fun _ ↦ Or.inr (div_nonneg (Nat.cast_nonneg _) hq_pos.le)
      exact ((continuous_const.mul hc1).mul hc2).intervalIntegrable 0 1
    have hfn : (fun t : ℝ ↦ (∑ k ∈ Finset.range (2 + 1),
        (Nat.choose 2 k : ℝ) ^ 2 * (1 - t) ^ ((k : ℝ) / q) *
          t ^ (((2 - k : ℕ) : ℝ) / q)) * volume.real K) =
        fun t : ℝ ↦ (∑ k ∈ Finset.range (2 + 1), fun s : ℝ ↦
          (Nat.choose 2 k : ℝ) ^ 2 * (1 - s) ^ ((k : ℝ) / q) *
            s ^ (((2 - k : ℕ) : ℝ) / q)) t * volume.real K := by
      ext t; simp [Finset.sum_apply]
    rw [hfn]
    exact hsum_int.mul_const (volume.real K)
  have hint_le := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_volumeReal_lyzSlice hpq hK_cpt hK_conv h0K)
    hrhs_int hslice_le
  have hlyz := volumeReal_lpMinkowskiSum_neg_le_one_add_div_mul_integral_slice
    hpq hK_cpt hK_conv h0K
  rw [finrank_euclideanSpace_fin] at hlyz
  calc volume.real (lpMinkowskiSum p K (-K))
      ≤ (1 + ((2 : ℕ) : ℝ) / q) *
          ∫ t in (0 : ℝ)..1,
            volume.real ((1 - t) ^ (1 / q) • K + t ^ (1 / q) • (-K)) := hlyz
    _ ≤ (1 + ((2 : ℕ) : ℝ) / q) *
          ∫ t in (0 : ℝ)..1,
            (∑ k ∈ Finset.range (2 + 1),
              (Nat.choose 2 k : ℝ) ^ 2 * (1 - t) ^ ((k : ℝ) / q) *
                t ^ (((2 - k : ℕ) : ℝ) / q)) * volume.real K :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ((1 + ((2 : ℕ) : ℝ) / q) *
          ∫ t in (0 : ℝ)..1,
            ∑ k ∈ Finset.range (2 + 1),
              (Nat.choose 2 k : ℝ) ^ 2 * (1 - t) ^ ((k : ℝ) / q) *
                t ^ (((2 - k : ℕ) : ℝ) / q)) * volume.real K := by
        rw [intervalIntegral.integral_mul_const, mul_assoc]
    _ = lpRogersShephardConst 2 q * volume.real K := by
        rw [one_add_div_mul_integral_choose_mul_rpow_eq_lpRogersShephardConst 2 hq_pos]

/-- Extended nonnegative measure form of the **Planar $L_p$-Rogers–Shephard Inequality** on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem volume_lpMinkowskiSum_neg_le_fin_two
    {p : ℝ≥0∞} {q : ℝ} (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q))
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) :
    volume (lpMinkowskiSum p K (-K)) ≤
      ENNReal.ofReal (lpRogersShephardConst 2 q) * volume K := by
  have ⟨hp1, hq1⟩ := one_le_of_holderConjugate_ofReal hpq
  have hq_pos : 0 < q := by linarith
  have hD_cpt : IsCompact (lpMinkowskiSum p K (-K)) :=
    isCompact_lpMinkowskiSum hp1 hK_cpt.isBounded h0K hK_cpt.neg.isBounded (by simpa using h0K)
  have hreal := volumeReal_lpMinkowskiSum_neg_le_fin_two hpq hK_cpt hK_conv h0K
  have hofReal := ENNReal.ofReal_le_ofReal hreal
  rwa [measureReal_def, measureReal_def, ENNReal.ofReal_toReal hD_cpt.measure_lt_top.ne,
    ENNReal.ofReal_mul (lpRogersShephardConst_pos 2 hq_pos).le,
    ENNReal.ofReal_toReal hK_cpt.measure_lt_top.ne] at hofReal

/-- **Planar $L_p$-Rogers–Shephard Inequality** in any $2$-dimensional real inner product space `E`
equipped with an additive Haar measure. -/
theorem volumeReal_lpMinkowskiSum_neg_le_of_finrank_eq_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (hdim : Module.finrank ℝ E = 2)
    {p : ℝ≥0∞} {q : ℝ} (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q))
    {K : Set E} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (h0K : (0 : E) ∈ K) :
    volume.real (lpMinkowskiSum p K (-K)) ≤ lpRogersShephardConst 2 q * volume.real K := by
  have ⟨hp1, _⟩ := one_le_of_holderConjugate_ofReal hpq
  let T : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofFinrankEq E (EuclideanSpace ℝ (Fin 2))
      (hdim.trans finrank_euclideanSpace_fin.symm)
  let Tc : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := T.toContinuousLinearEquiv
  let K₂ : Set (EuclideanSpace ℝ (Fin 2)) := T '' K
  have hK₂_cpt : IsCompact K₂ := hK_cpt.image Tc.continuous
  have hK₂_conv : Convex ℝ K₂ := hK_conv.linear_image T.toLinearMap
  have h0K₂ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K₂ := ⟨0, h0K, map_zero T⟩
  have hnegK₂ : T '' (-K) = -K₂ := by
    ext y; simp only [mem_image, mem_neg, K₂]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨-x, hx, by rw [map_neg, hxy]⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨-x, by simpa using hx, by rw [map_neg, hxy, neg_neg]⟩⟩
  have hTD : T '' lpMinkowskiSum p K (-K) = lpMinkowskiSum p K₂ (-K₂) := by
    have himg := image_linearMap_lpMinkowskiSum hp1 T.toLinearMap
      hK_cpt.isBounded h0K hK_cpt.neg.isBounded (by simpa using h0K)
    rwa [LinearEquiv.coe_coe, hnegK₂] at himg
  let μ' : Measure (EuclideanSpace ℝ (Fin 2)) := (volume : Measure E).map Tc
  have : μ'.IsAddHaarMeasure := Tc.isAddHaarMeasure_map (volume : Measure E)
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ' volume
  have hμ'_eq : μ' = c • (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    Measure.isAddLeftInvariant_eq_smul μ' volume
  have hscale : ∀ A : Set E, MeasurableSet A →
      volume.real A = (c : ℝ) * volume.real (T '' A) := by
    intro A hA
    have hpre : Tc ⁻¹' (T '' A) = A := by
      ext x
      exact ⟨fun ⟨x', hx', hxx'⟩ ↦ T.injective hxx' ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hmeas_img : MeasurableSet (T '' A) :=
      (Tc.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image).mpr hA
    have hmap : μ' (T '' A) = volume A := by
      rw [Measure.map_apply Tc.continuous.measurable hmeas_img, hpre]
    rw [measureReal_def, ← hmap, hμ'_eq, smul_apply, ENNReal.smul_def, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def]
  rw [hscale _ (isClosed_lpMinkowskiSum p K (-K)).measurableSet,
    hscale _ hK_cpt.isClosed.measurableSet, hTD, ← mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (volumeReal_lpMinkowskiSum_neg_le_fin_two hpq hK₂_cpt hK₂_conv h0K₂) c.coe_nonneg

end PlanarInequality

/-! ### 5. Nontriviality, equality, strict-inequality, and sharpness witnesses -/

section Witnesses

/-- **Planar equality witness at $p = q = 2$**: on the standard $2$-simplex, all hypotheses of
`volumeReal_lpMinkowskiSum_neg_le_fin_two` hold and equality is attained with
$\mathrm{vol}(\Delta_2 +_2 (-\Delta_2)) = c_{2, 2}\,\mathrm{vol}(\Delta_2)
= 1 + \frac{\pi}{2}$. -/
theorem fullSimplex_two_lpRogersShephard_two_eq :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := TauCeti.fullSimplex 2
    IsCompact S ∧ Convex ℝ S ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ S ∧
      ENNReal.HolderConjugate 2 (ENNReal.ofReal 2) ∧
      volume.real (lpMinkowskiSum 2 S (-S)) = lpRogersShephardConst 2 2 * volume.real S ∧
      volume.real (lpMinkowskiSum 2 S (-S)) = 1 + Real.pi / 2 := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := TauCeti.fullSimplex 2
  have hS : IsSimplex S := (by simpa [S] using isSimplex_stdEuclideanSimplex 2)
  have h0_ext : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S.extremePoints ℝ := by
    have hclosed : S = (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex :=
      (Affine.Simplex.stdEuclideanSimplex_closedSimplex 2).symm
    rw [hclosed, extremePoints_closedSimplex]
    exact ⟨0, Affine.Simplex.stdEuclideanSimplex_points_zero 2⟩
  have hpq : ENNReal.HolderConjugate 2 (ENNReal.ofReal 2) := by
    rw [ENNReal.ofReal_ofNat]
    infer_instance
  have heq := volumeReal_lpMinkowskiSum_neg_of_isSimplex_zero_mem_extremePoints hS h0_ext hpq
  rw [finrank_euclideanSpace_fin] at heq
  obtain ⟨_, _, hval, _⟩ := volumeReal_lpMinkowskiSum_two_fullSimplex_two
  refine ⟨hS.isCompact, hS.convex, TauCeti.zero_mem_fullSimplex 2, hpq, heq, ?_⟩
  rw [hval, lpRogersShephardConst_two_two]
  ring

/-- **Planar strict-inequality witness at $p = \infty, q = 1$**: on the symmetric unit square
`Convex.symmUnitCube 2`, $\mathrm{vol}(Q_2 +_\infty (-Q_2)) = 4 < 16 =
c_{2, 1}\,\mathrm{vol}(Q_2)$. -/
theorem symmUnitCube_two_lpRogersShephard_top_strict :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := symmUnitCube 2
    IsCompact Q ∧ Convex ℝ Q ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ Q ∧
      ENNReal.HolderConjugate ⊤ (ENNReal.ofReal 1) ∧
      volume.real (lpMinkowskiSum ⊤ Q (-Q)) = 4 ∧
      lpRogersShephardConst 2 1 * volume.real Q = 16 ∧
      volume.real (lpMinkowskiSum ⊤ Q (-Q)) < lpRogersShephardConst 2 1 * volume.real Q := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := symmUnitCube 2
  have hbody := isConvexBody_symmUnitCube 2
  have h0Q : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Q := zero_mem_symmUnitCube 2
  have hpq : ENNReal.HolderConjugate ⊤ (ENNReal.ofReal 1) := by
    rw [ENNReal.ofReal_one]
    infer_instance
  have htop : lpMinkowskiSum ⊤ Q (-Q) = Q := by
    rw [neg_symmUnitCube 2, lpMinkowskiSum_top hbody.isCompact ⟨0, h0Q⟩ hbody.isCompact ⟨0, h0Q⟩,
      union_self, hbody.convex.convexHull_eq]
  have hvolQ : volume.real Q = 4 := by
    rw [volumeReal_symmUnitCube 2]; norm_num
  have hvolD : volume.real (lpMinkowskiSum ⊤ Q (-Q)) = 4 := by
    rw [htop, hvolQ]
  have hrhs : lpRogersShephardConst 2 1 * volume.real Q = 16 := by
    rw [lpRogersShephardConst_one 2, hvolQ]; norm_num
  exact ⟨hbody.isCompact, hbody.convex, h0Q, hpq, hvolD, hrhs, by linarith⟩

/-- **Sharpness of `0 ∈ K` in the Planar $L_p$-Rogers–Shephard Inequality**: the translated square
$K = (5, 0) + [-1, 1]^2 = [4, 6] \times [-1, 1] \subseteq \mathbb{R}^2$ is compact and convex with
$\mathrm{vol}(K) = 4$, satisfies $0 \notin K$, and has
$\mathrm{vol}(K +_\infty (-K)) = 24 > 16 = c_{2, 1}\,\mathrm{vol}(K)$. -/
theorem vadd_symmUnitCube_two_lpRogersShephard_zero_mem_sharp :
    let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![5, 0]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := v +ᵥ symmUnitCube 2
    IsCompact K ∧ Convex ℝ K ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∉ K ∧
      volume.real K = 4 ∧
      volume.real (lpMinkowskiSum ⊤ K (-K)) = 24 ∧
      lpRogersShephardConst 2 1 * volume.real K < volume.real (lpMinkowskiSum ⊤ K (-K)) := by
  let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![5, 0]
  let K : Set (EuclideanSpace ℝ (Fin 2)) := v +ᵥ symmUnitCube 2
  have hbody := (isConvexBody_symmUnitCube 2).vadd v
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ K := by
    rintro ⟨x, hx, hvx⟩
    have hx0 := (mem_symmUnitCube_iff.mp hx) 0
    have hv0 : v 0 + x 0 = 0 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hvx
    have hv_val : v 0 = 5 := rfl
    rw [hv_val] at hv0
    have hle : |x 0| ≤ 1 := hx0
    linarith [neg_abs_le (x 0)]
  have hvolK : volume.real K = 4 := by
    rw [measureReal_def, measure_vadd, ← measureReal_def, volumeReal_symmUnitCube 2]
    norm_num
  let R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | z 0 ∈ Icc (-6 : ℝ) 6 ∧ z 1 ∈ Icc (-1 : ℝ) 1}
  have hR_conv : Convex ℝ R := by
    intro x hx y hy a b ha hb hab
    exact ⟨⟨by change -6 ≤ a * x 0 + b * y 0; nlinarith [hx.1.1, hy.1.1],
        by change a * x 0 + b * y 0 ≤ 6; nlinarith [hx.1.2, hy.1.2]⟩,
      ⟨by change -1 ≤ a * x 1 + b * y 1; nlinarith [hx.2.1, hy.2.1],
        by change a * x 1 + b * y 1 ≤ 1; nlinarith [hx.2.2, hy.2.2]⟩⟩
  have htop_eq : lpMinkowskiSum ⊤ K (-K) = R := by
    rw [lpMinkowskiSum_top hbody.isCompact hbody.nonempty hbody.neg.isCompact hbody.neg.nonempty]
    refine le_antisymm (convexHull_min ?_ hR_conv) ?_
    · rintro z (⟨x, hx, rfl⟩ | hzneg)
      · have hx0 := abs_le.mp ((mem_symmUnitCube_iff.mp hx) 0)
        have hx1 := abs_le.mp ((mem_symmUnitCube_iff.mp hx) 1)
        have hv0 : v 0 = 5 := rfl
        have hv1 : v 1 = 0 := rfl
        exact ⟨⟨by change -6 ≤ v 0 + x 0; linarith, by change v 0 + x 0 ≤ 6; linarith⟩,
          ⟨by change -1 ≤ v 1 + x 1; linarith, by change v 1 + x 1 ≤ 1; linarith⟩⟩
      · obtain ⟨x, hx, hzx⟩ := mem_neg.mp hzneg
        have hx0 := abs_le.mp ((mem_symmUnitCube_iff.mp hx) 0)
        have hx1 := abs_le.mp ((mem_symmUnitCube_iff.mp hx) 1)
        have hz0 : 5 + x 0 = -z 0 := by
          simpa [v] using congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hzx
        have hz1 : x 1 = -z 1 := by
          simpa [v] using congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) hzx
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · intro z ⟨⟨hz0_lo, hz0_hi⟩, ⟨hz1_lo, hz1_hi⟩⟩
      let p_pos : EuclideanSpace ℝ (Fin 2) :=
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6, z 1]
      let p_neg : EuclideanSpace ℝ (Fin 2) :=
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-6, z 1]
      have hp_pos : p_pos ∈ K := by
        refine ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, z 1], ?_, ?_⟩
        · rw [mem_symmUnitCube_iff]
          intro i; fin_cases i
          · change |(1 : ℝ)| ≤ 1; norm_num
          · change |z 1| ≤ 1; exact abs_le.mpr ⟨hz1_lo, hz1_hi⟩
        · ext i; fin_cases i
          · simp [v, p_pos]; norm_num
          · simp [v, p_pos]
      have hp_neg : p_neg ∈ -K := by
        rw [mem_neg]
        refine ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, -z 1], ?_, ?_⟩
        · rw [mem_symmUnitCube_iff]
          intro i; fin_cases i
          · change |(1 : ℝ)| ≤ 1; norm_num
          · change |-z 1| ≤ 1; rw [abs_neg]; exact abs_le.mpr ⟨hz1_lo, hz1_hi⟩
        · ext i; fin_cases i
          · simp [v, p_neg]; norm_num
          · simp [v, p_neg]
      set θ : ℝ := (z 0 + 6) / 12
      have hcomb := (convex_convexHull ℝ (K ∪ -K))
        (subset_convexHull ℝ (K ∪ -K) (Or.inl hp_pos))
        (subset_convexHull ℝ (K ∪ -K) (Or.inr hp_neg))
        (a := θ) (b := 1 - θ) (by dsimp [θ]; linarith) (by dsimp [θ]; linarith) (by ring)
      have hcomb_eq : θ • p_pos + (1 - θ) • p_neg = z := by
        ext i; fin_cases i
        · change θ * 6 + (1 - θ) * (-6) = z 0; dsimp [θ]; ring
        · change θ * z 1 + (1 - θ) * z 1 = z 1; ring
      rwa [hcomb_eq] at hcomb
  have hvolR : volume.real R = 24 := by
    rw [measureReal_def]
    have hpre : R = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Icc (-6 : ℝ) 6 else Icc (-1 : ℝ) 1) := by
      ext x; simp [R, Fin.forall_fin_two]
    rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin 2)).measure_preimage_equiv]
    change (Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ)) _).toReal = 24
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp only [ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false, Real.volume_Icc]
    norm_num
  have hvolD : volume.real (lpMinkowskiSum ⊤ K (-K)) = 24 := by
    rw [htop_eq, hvolR]
  have hlt : lpRogersShephardConst 2 1 * volume.real K < volume.real (lpMinkowskiSum ⊤ K (-K)) := by
    rw [lpRogersShephardConst_one 2, hvolK, hvolD]; norm_num
  exact ⟨hbody.isCompact, hbody.convex, h0_notMem, hvolK, hvolD, hlt⟩

end Witnesses

end Convex
