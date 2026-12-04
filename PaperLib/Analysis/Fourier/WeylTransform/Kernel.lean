module

public import PaperLib.Analysis.Fourier.WeylTransform.PhaseSpace
public import TauCeti.MeasureTheory.Function.Lp.Product

import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.MeasurableSpace.Prod

/-!
# Hilbert–Schmidt Kernels, Half-Shear, and Partial Fourier Transform

Unitary building blocks on $L^2(\mathbb{R}^d \times \mathbb{R}^d, \mathbb{C})$ used to define the
Weyl transform in `PaperLib.Analysis.Fourier.WeylTransform.Basic`:

1. Density of finite linear combinations of tensor products `Lp.prodMul u v` in
   `Lp ℂ 2 (μ.prod ν)` (`dense_span_prodMul`) and the Fubini inner-product formula
   `inner_prodMul_memLp`.
2. Canonical Hilbert–Schmidt kernel equivalence `hsToProdKernel` mapping `rankOne φ ψ ↦ ψ ⊗ star φ`.
3. Measure-preserving half-shear `halfShearFun` and unitary `halfShearLp`.
4. Partial Fourier transform `partialFourierSndLp` in the second coordinate.
5. Coordinate splitting `phaseSplitLp` between `L²(ℝ^{d + d}, ℂ)` and `L²(ℝ^d × ℝ^d, ℂ)`.

## Main declarations

- Tensor-product density & Fubini (`PaperLib.WeylTransform`): `continuous_prodMul_right`,
  `continuous_prodMul_left`, `dense_span_prodMul`, `inner_prodMul_memLp`.
- Hilbert–Schmidt kernel equivalence (`PaperLib.WeylTransform`): `hsToProdKernel`,
  `hsToProdKernel_rankOne`.
- Half-shear (`PaperLib.WeylTransform`): `halfShearFun`, `halfShearFun_def`,
  `measurePreserving_halfShearFun`, `halfShearLp`, `coeFn_halfShearLp`.
- Partial Fourier transform (`PaperLib.WeylTransform`): `partialFourierSndLp`,
  `partialFourierSndLp_prodMul`, `partialFourierSndLp_symm_prodMul`.
- Phase-space splitting (`PaperLib.WeylTransform`): `phaseSplitLp`, `coeFn_phaseSplitLp`,
  `coeFn_phaseSplitLp_symm`.

## References

- G. B. Folland, *Harmonic Analysis in Phase Space*, Princeton Univ. Press, 1989.
  DOI: 10.1515/9781400882427.
- J. C. T. Pool, *Mathematical Aspects of the Weyl Correspondence*, J. Math. Phys. 7 (1966), 66–76.
  DOI: 10.1063/1.1704817.
- L. Hörmander, *The Weyl calculus of pseudo-differential operators*, Comm. Pure Appl. Math. 32
  (1979), 359–443. DOI: 10.1002/cpa.3160320304.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace

namespace PaperLib.WeylTransform

section KernelBuilders

private lemma forall_of_closed_span_range {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} (b : HilbertBasis ι ℂ H) {P : H → Prop}
    (h0 : P 0) (hadd : ∀ {x y}, P x → P y → P (x + y))
    (hsmul : ∀ (c : ℂ) {x}, P x → P (c • x)) (hclosed : IsClosed {x | P x})
    (hb : ∀ i, P (b i)) (x : H) : P x := by
  let S : Submodule ℂ H :=
    { carrier := {x | P x}, zero_mem' := h0, add_mem' := hadd, smul_mem' := hsmul }
  have hle : (Submodule.span ℂ (Set.range b)).topologicalClosure ≤ S :=
    Submodule.topologicalClosure_minimal (s := Submodule.span ℂ (Set.range b)) (t := S)
      (Submodule.span_le.mpr fun _ ⟨i, hx⟩ ↦ hx ▸ hb i) hclosed
  rw [b.dense_span] at hle
  exact hle trivial

/-- Continuity of `w ↦ Lp.prodMul u w` on `L²(ℝ^d, ℂ)`. -/
theorem continuous_prodMul_right {d : ℕ} (u : L2d d) :
    Continuous (fun w : L2d d ↦ Lp.prodMul u w) := by
  have heq : (fun w : L2d d ↦ Lp.prodMul u w) = ⇑(Lp.prodMulL u) :=
    funext fun w ↦ (Lp.prodMulL_apply u w).symm
  rw [heq]; exact (Lp.prodMulL u).continuous

/-- Continuity of `w ↦ Lp.prodMul w v` on `L²(ℝ^d, ℂ)`. -/
theorem continuous_prodMul_left {d : ℕ} (v : L2d d) :
    Continuous (fun w : L2d d ↦ Lp.prodMul w v) := by
  have heq : (fun w : L2d d ↦ Lp.prodMul w v) = ⇑(Lp.prodMulL.flip v) :=
    funext fun w ↦ (Lp.prodMulL_apply w v).symm
  rw [heq]; exact (Lp.prodMulL.flip v).continuous

private lemma inner_prodMul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (u₁ u₂ : Lp ℂ 2 μ) (v₁ v₂ : Lp ℂ 2 ν) :
    ⟪Lp.prodMul u₁ v₁, Lp.prodMul u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul (μ := μ) (ν := ν)
    (fun x ↦ ⟪(u₁ : α → ℂ) x, (u₂ : α → ℂ) x⟫_ℂ) (fun y ↦ ⟪(v₁ : β → ℂ) y, (v₂ : β → ℂ) y⟫_ℂ)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_prodMul u₁ v₁, Lp.coeFn_prodMul u₂ v₂] with p hp1 hp2
  rw [hp1, hp2]; simp only [RCLike.inner_apply, starRingEnd_apply, star_mul']; ring

private lemma inner_star_star {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v : Lp ℂ 2 μ) : ⟪star u, star v⟫_ℂ = ⟪v, u⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star u, Lp.coeFn_star v] with x hu hv
  rw [hu, hv, Pi.star_apply, Pi.star_apply, RCLike.inner_apply, RCLike.inner_apply,
    starRingEnd_apply, starRingEnd_apply, star_star, mul_comm]

private lemma prodMul_indicatorConstLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {A : Set α} {B : Set β}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hA_top : μ A ≠ ⊤) (hB_top : ν B ≠ ⊤) :
    Lp.prodMul (indicatorConstLp 2 hA hA_top (1 : ℂ)) (indicatorConstLp 2 hB hB_top (1 : ℂ)) =
      indicatorConstLp 2 (hA.prod hB)
        (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hA_top hB_top) (1 : ℂ) := by
  apply Lp.ext
  have h1 := (Measure.quasiMeasurePreserving_fst (β := β) (ν := ν)).ae_eq_comp
    (@indicatorConstLp_coeFn _ _ _ 2 μ _ A hA hA_top (1 : ℂ))
  have h2 := (Measure.quasiMeasurePreserving_snd (α := α) (μ := μ)).ae_eq_comp
    (@indicatorConstLp_coeFn _ _ _ 2 ν _ B hB hB_top (1 : ℂ))
  filter_upwards [Lp.coeFn_prodMul (indicatorConstLp 2 hA hA_top (1 : ℂ))
      (indicatorConstLp 2 hB hB_top (1 : ℂ)), h1, h2,
    @indicatorConstLp_coeFn _ _ _ 2 (μ.prod ν) _ (A ×ˢ B) (hA.prod hB)
      (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hA_top hB_top) (1 : ℂ)]
    with p hp hp1 hp2 hprod
  simp only [Function.comp_apply] at hp1 hp2
  rw [hp, hp1, hp2, hprod]
  by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ B <;> simp [Set.mem_prod, ha, hb]

private lemma norm_sq_indicatorConstLp_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U V : Set α} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hU_top : μ U ≠ ⊤) (hV_top : μ V ≠ ⊤) :
    ‖indicatorConstLp 2 hU hU_top (1 : ℂ) - indicatorConstLp 2 hV hV_top (1 : ℂ)‖ ^ 2 =
      (μ (symmDiff U V)).toReal := by
  rw [norm_sq_L2_eq_integral]
  have hae : (fun x ↦ ‖(⇑(indicatorConstLp 2 hU hU_top (1 : ℂ) -
      indicatorConstLp 2 hV hV_top (1 : ℂ)) : α → ℂ) x‖ ^ 2) =ᵐ[μ]
      fun x ↦ (symmDiff U V).indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 hU hU_top (1 : ℂ))
      (indicatorConstLp 2 hV hV_top (1 : ℂ)),
      @indicatorConstLp_coeFn _ _ _ 2 μ _ U hU hU_top (1 : ℂ),
      @indicatorConstLp_coeFn _ _ _ 2 μ _ V hV hV_top (1 : ℂ)] with x hx hu hv
    rw [hx, Pi.sub_apply, hu, hv]
    by_cases hxu : x ∈ U <;> by_cases hxv : x ∈ V <;> simp [Set.mem_symmDiff, hxu, hxv]
  rw [integral_congr_ae hae, integral_indicator (hU.symmDiff hV), setIntegral_const, smul_eq_mul,
    mul_one, Measure.real]

/-- Density of finite linear combinations of tensor products `Lp.prodMul u v` in
`Lp ℂ 2 (μ.prod ν)`. -/
theorem dense_span_prodMul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] :
    Dense (Submodule.span ℂ {F : Lp ℂ 2 (μ.prod ν) | ∃ u v, F = Lp.prodMul u v} :
      Set (Lp ℂ 2 (μ.prod ν))) := by
  let S₀ : Submodule ℂ (Lp ℂ 2 (μ.prod ν)) :=
    Submodule.span ℂ {F : Lp ℂ 2 (μ.prod ν) | ∃ u v, F = Lp.prodMul u v}
  change Dense (S₀ : Set (Lp ℂ 2 (μ.prod ν)))
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    ← Submodule.top_coe (R := ℂ) (M := Lp ℂ 2 (μ.prod ν)), SetLike.coe_set_eq,
    ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro f hf
  have horth_rect : ∀ {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B)
      (hA_top : μ A ≠ ⊤) (hB_top : ν B ≠ ⊤),
      ⟪indicatorConstLp 2 (hA.prod hB)
        (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hA_top hB_top) (1 : ℂ), f⟫_ℂ = 0 :=
    fun hA hB hA_top hB_top ↦ by
      rw [← prodMul_indicatorConstLp hA hB hA_top hB_top]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.le_topologicalClosure S₀ (Submodule.subset_span ⟨_, _, rfl⟩)) hf
  have horth_set : ∀ {S : Set (α × β)} (hS : MeasurableSet S) (hS_top : (μ.prod ν) S ≠ ⊤),
      ⟪indicatorConstLp 2 hS hS_top (1 : ℂ), f⟫_ℂ = 0 := by
    intro S hS hS_top
    let A := spanningSets μ; let B := spanningSets ν
    let K : ℕ → Set (α × β) := fun n ↦ A n ×ˢ B n
    have hK_meas : ∀ n, MeasurableSet (K n) := fun n ↦
      (measurableSet_spanningSets μ n).prod (measurableSet_spanningSets ν n)
    have hK_top : ∀ n, (μ.prod ν) (K n) ≠ ⊤ := fun n ↦ by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (measure_spanningSets_lt_top μ n).ne
        (measure_spanningSets_lt_top ν n).ne
    have hSn : ∀ n, ⟪indicatorConstLp 2 (hS.inter (hK_meas n))
        (ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt hS_top.lt_top)) (1 : ℂ), f⟫_ℂ =
        0 := fun n ↦ by
      let Sₙ := S ∩ K n
      have hSn_meas : MeasurableSet Sₙ := hS.inter (hK_meas n)
      have hSn_top : (μ.prod ν) Sₙ ≠ ⊤ :=
        ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt hS_top.lt_top)
      let ρ : Measure (α × β) := (μ.prod ν).restrict (K n)
      have hρ_fin : IsFiniteMeasure ρ :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (hK_top n).lt_top⟩
      have h_eps : ∀ ε : ℝ, 0 < ε →
          ‖⟪indicatorConstLp 2 hSn_meas hSn_top (1 : ℂ), f⟫_ℂ‖ ≤ Real.sqrt ε * ‖f‖ := fun ε hε ↦ by
        have hC := TauCeti.MeasureTheory.isSetSemiring_measurable_prod (X := α) (Y := β)
        obtain ⟨t, htC, ht_lt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring
          (μ := ρ) hC ⟨{Set.univ}, countable_singleton _, Set.singleton_subset_iff.2
            ⟨Set.univ, .univ, Set.univ, .univ, Set.univ_prod_univ⟩, by simp⟩
          generateFrom_prod.symm hSn_meas (ENNReal.ofReal_pos.mpr hε)
        obtain ⟨P, hPC⟩ := hC.mem_supClosure_iff.1 htC
        have ht_meas : MeasurableSet t := by
          rw [← P.sup_parts, Finset.sup_id_set_eq_sUnion, Set.sUnion_eq_biUnion]
          exact MeasurableSet.biUnion P.parts.countable_toSet fun r hr ↦ by
            obtain ⟨a, ha, b, hb, rfl⟩ := hPC hr; exact ha.prod hb
        let U := t ∩ K n
        have hU_meas : MeasurableSet U := ht_meas.inter (hK_meas n)
        have hU_top : (μ.prod ν) U ≠ ⊤ :=
          ne_of_lt ((measure_mono Set.inter_subset_right).trans_lt (hK_top n).lt_top)
        have hf_int := integrableOn_Lp_of_measure_ne_top f (by norm_num) (hK_top n)
        have hP : ∀ p, p ∈ t ↔ ∃ r ∈ P.parts, p ∈ r := fun p ↦ by
          conv_lhs => rw [← P.sup_parts]
          simp
        have hU_eq : U = ⋃ r ∈ P.parts, (r ∩ K n) := by ext p; simp [U, hP]; tauto
        have hU_orth : ⟪indicatorConstLp 2 hU_meas hU_top (1 : ℂ), f⟫_ℂ = 0 := by
          rw [L2.inner_indicatorConstLp_one hU_meas hU_top f, hU_eq,
            integral_biUnion_finset P.parts (s := fun r ↦ r ∩ K n)
              (fun r hr ↦ by
                obtain ⟨a, ha, b, hb, rfl⟩ := hPC hr; exact (ha.prod hb).inter (hK_meas n))
              (fun r₁ hr₁ r₂ hr₂ hne ↦
                (P.disjoint (Finset.mem_coe.mpr hr₁) (Finset.mem_coe.mpr hr₂) hne).mono
                  Set.inter_subset_left Set.inter_subset_left)
              (fun r _ ↦ hf_int.mono_set Set.inter_subset_right)]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          obtain ⟨a, ha, b, hb, rfl⟩ := hPC hr
          have ha' := ha.inter (measurableSet_spanningSets μ n)
          have hb' := hb.inter (measurableSet_spanningSets ν n)
          have ha_top : μ (a ∩ A n) ≠ ⊤ := ne_of_lt ((measure_mono Set.inter_subset_right).trans_lt
            (measure_spanningSets_lt_top μ n))
          have hb_top : ν (b ∩ B n) ≠ ⊤ := ne_of_lt ((measure_mono Set.inter_subset_right).trans_lt
            (measure_spanningSets_lt_top ν n))
          have hrect : (a ×ˢ b) ∩ K n = (a ∩ A n) ×ˢ (b ∩ B n) := by
            ext p; simp [K, Set.mem_prod]; tauto
          rw [hrect, ← L2.inner_indicatorConstLp_one (ha'.prod hb')
            (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top ha_top hb_top) f]
          exact horth_rect ha' hb' ha_top hb_top
        have hdiff_eq : symmDiff U Sₙ = (symmDiff t Sₙ) ∩ K n := by
          ext p; simp only [U, Sₙ, Set.mem_symmDiff, Set.mem_inter_iff]; tauto
        have hnorm_le : ‖indicatorConstLp 2 hSn_meas hSn_top (1 : ℂ) -
            indicatorConstLp 2 hU_meas hU_top (1 : ℂ)‖ ≤ Real.sqrt ε := by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_indicatorConstLp_sub hSn_meas hU_meas,
            symmDiff_comm, hdiff_eq, ← Measure.restrict_apply' (hK_meas n)]
          exact Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal hε.le ht_lt.le)
        calc ‖⟪indicatorConstLp 2 hSn_meas hSn_top (1 : ℂ), f⟫_ℂ‖
            = ‖⟪indicatorConstLp 2 hSn_meas hSn_top (1 : ℂ) -
                indicatorConstLp 2 hU_meas hU_top (1 : ℂ), f⟫_ℂ‖ := by
              rw [inner_sub_left, hU_orth, sub_zero]
          _ ≤ ‖indicatorConstLp 2 hSn_meas hSn_top (1 : ℂ) -
                indicatorConstLp 2 hU_meas hU_top (1 : ℂ)‖ * ‖f‖ := norm_inner_le_norm _ _
          _ ≤ Real.sqrt ε * ‖f‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg f)
      by_contra hne
      have hpos : 0 < ‖⟪indicatorConstLp 2 hSn_meas hSn_top (1 : ℂ), f⟫_ℂ‖ := norm_pos_iff.mpr hne
      rcases eq_or_lt_of_le (norm_nonneg f) with hf0 | hfpos
      · have hle : ‖⟪indicatorConstLp 2 hSn_meas hSn_top (1 : ℂ), f⟫_ℂ‖ ≤
            ‖indicatorConstLp 2 hSn_meas hSn_top (1 : ℂ)‖ * ‖f‖ := norm_inner_le_norm _ _
        rw [← hf0, mul_zero] at hle; linarith
      · have hbound := h_eps ((‖⟪indicatorConstLp 2 hSn_meas hSn_top (1 : ℂ), f⟫_ℂ‖ /
            (2 * ‖f‖)) ^ 2) (by positivity)
        rw [Real.sqrt_sq (by positivity)] at hbound
        have hsimp : ‖⟪indicatorConstLp 2 hSn_meas hSn_top (1 : ℂ), f⟫_ℂ‖ / (2 * ‖f‖) * ‖f‖ =
            ‖⟪indicatorConstLp 2 hSn_meas hSn_top (1 : ℂ), f⟫_ℂ‖ / 2 := by field_simp [hfpos.ne']
        linarith
    have hcov : (⋃ n : ℕ, K n) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun ⟨x, y⟩ ↦ ?_
      obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (by rw [iUnion_spanningSets μ]; trivial : x ∈ _)
      obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp (by rw [iUnion_spanningSets ν]; trivial : y ∈ _)
      exact Set.mem_iUnion.mpr ⟨max n₁ n₂, Set.mk_mem_prod
        (monotone_spanningSets μ (le_max_left _ _) hn₁)
        (monotone_spanningSets ν (le_max_right _ _) hn₂)⟩
    have hlim : Tendsto (fun n : ℕ ↦
        indicatorConstLp 2 (hS.inter (hK_meas n))
          (ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt hS_top.lt_top)) (1 : ℂ))
        atTop (𝓝 (indicatorConstLp 2 hS hS_top (1 : ℂ))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hmeas_lim : Tendsto (fun n : ℕ ↦ (μ.prod ν) (S \ K n)) atTop (𝓝 0) := by
        have hinter : (⋂ n : ℕ, S \ K n) = ∅ := by
          ext p; simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false,
            not_forall, not_and, not_not]
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (by rw [hcov]; trivial : p ∈ _)
          exact ⟨n, fun _ ↦ hn⟩
        have hanti : Antitone (fun n : ℕ ↦ S \ K n) := fun i j hij ↦
          Set.sdiff_subset_sdiff_right (Set.prod_mono (monotone_spanningSets μ hij)
            (monotone_spanningSets ν hij))
        simpa [Function.comp_def, hinter] using tendsto_measure_iInter_atTop
          (fun n ↦ (hS.diff (hK_meas n)).nullMeasurableSet) hanti
          ⟨0, ne_of_lt ((measure_mono Set.sdiff_subset).trans_lt hS_top.lt_top)⟩
      have hsq_lim : Tendsto (fun n : ℕ ↦
          ‖indicatorConstLp 2 (hS.inter (hK_meas n))
              (ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt hS_top.lt_top)) (1 : ℂ) -
            indicatorConstLp 2 hS hS_top (1 : ℂ)‖ ^ 2) atTop (𝓝 0) := by
        have hcongr : ∀ n, ‖indicatorConstLp 2 (hS.inter (hK_meas n))
              (ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt hS_top.lt_top)) (1 : ℂ) -
            indicatorConstLp 2 hS hS_top (1 : ℂ)‖ ^ 2 = ((μ.prod ν) (S \ K n)).toReal := fun n ↦ by
          rw [norm_sq_indicatorConstLp_sub (hS.inter (hK_meas n)) hS]
          have hsd : symmDiff (S ∩ K n) S = S \ K n := by
            ext p; simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_sdiff]; tauto
          rw [hsd]
        simp_rw [hcongr]
        exact ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeas_lim).congr
          fun _ ↦ by simp
      have hsqrt0 : Tendsto (fun n ↦
          Real.sqrt (‖indicatorConstLp 2 (hS.inter (hK_meas n))
              (ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt hS_top.lt_top)) (1 : ℂ) -
            indicatorConstLp 2 hS hS_top (1 : ℂ)‖ ^ 2)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      exact hsqrt0.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
    have hinner_lim :=
      (Continuous.inner (𝕜 := ℂ) continuous_id (continuous_const (y := f))).tendsto _ |>.comp hlim
    exact tendsto_nhds_unique hinner_lim (tendsto_const_nhds.congr fun n ↦ by simp [hSn])
  have horth_simple : ∀ g : Lp.simpleFunc ℂ 2 (μ.prod ν), ⟪(g : Lp ℂ 2 (μ.prod ν)), f⟫_ℂ = 0 :=
    fun g ↦ by
      induction g using Lp.simpleFunc.induction two_ne_zero ENNReal.ofNat_ne_top with
      | indicatorConst c hs hμs =>
        have hc : indicatorConstLp 2 hs hμs.ne c = c • indicatorConstLp 2 hs hμs.ne (1 : ℂ) := by
          classical
          apply Lp.ext
          filter_upwards [@indicatorConstLp_coeFn _ _ _ 2 (μ.prod ν) _ _ hs hμs.ne c,
            Lp.coeFn_smul c (indicatorConstLp 2 hs hμs.ne (1 : ℂ)),
            @indicatorConstLp_coeFn _ _ _ 2 (μ.prod ν) _ _ hs hμs.ne (1 : ℂ)] with x h1 h2 h3
          simp only [h1, h2, Pi.smul_apply, h3, smul_eq_mul, Set.indicator_apply]
          split_ifs <;> simp
        rw [Lp.simpleFunc.coe_indicatorConst, hc, inner_smul_left, horth_set hs hμs.ne, mul_zero]
      | add _ _ _ h1 h2 => rw [AddSubgroup.coe_add, inner_add_left, h1, h2, add_zero]
  have hcl : closure (Lp.simpleFunc ℂ 2 (μ.prod ν) : Set (Lp ℂ 2 (μ.prod ν))) ⊆
      {g | ⟪g, f⟫_ℂ = 0} :=
    closure_minimal (fun g hg ↦ horth_simple ⟨g, hg⟩)
      (isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const)
  rw [Submodule.mem_bot]
  exact inner_self_eq_zero.mp (hcl (Lp.simpleFunc.dense (E := ℂ) (μ := μ.prod ν)
    (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top f))

/-- Fubini evaluation of the `L²(μ × ν)` inner product between a tensor product `Lp.prodMul u v`
and an `L²` function `hF.toLp F`. -/
theorem inner_prodMul_memLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) (vFun : β → ℂ) (hv : (⇑v : β → ℂ) =ᵐ[ν] vFun)
    {F : α × β → ℂ} (hF : MemLp F 2 (μ.prod ν)) :
    ⟪Lp.prodMul u v, hF.toLp F⟫_ℂ =
      ∫ x : α, star ((u : α → ℂ) x) * (∫ y : β, star (vFun y) * F (x, y) ∂ν) ∂μ := by
  have hae : (fun p : α × β ↦ ⟪(⇑(Lp.prodMul u v) : α × β → ℂ) p, (⇑(hF.toLp F) : α × β → ℂ) p⟫_ℂ)
      =ᵐ[μ.prod ν] fun p : α × β ↦ star ((u : α → ℂ) p.1) * (star (vFun p.2) * F p) := by
    filter_upwards [Lp.coeFn_prodMul u v, (Measure.quasiMeasurePreserving_snd).ae_eq_comp hv,
      hF.coeFn_toLp] with p hp hvp hf
    simp only [Function.comp_apply] at hvp
    rw [hp, hvp, hf, RCLike.inner_apply, starRingEnd_apply, star_mul']; ring
  have hint := (L2.integrable_inner (𝕜 := ℂ) (Lp.prodMul u v) (hF.toLp F)).congr hae
  rw [L2.inner_def, integral_congr_ae hae, integral_prod _ hint]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; exact integral_const_mul _ _)

private def starHilbertBasis {d : ℕ} {ι : Type*} (b : HilbertBasis ι ℂ (L2d d)) :
    HilbertBasis ι ℂ (L2d d) :=
  HilbertBasis.mk (v := fun i ↦ star (b i))
    (by
      classical
      rw [orthonormal_iff_ite]; intro i j; rw [inner_star_star]; by_cases hij : i = j
      · subst hij; simp [b.orthonormal.1 i]
      · simp [hij, b.orthonormal.2 (Ne.symm hij)])
    (by
      let S₀ := Submodule.span ℂ (Set.range fun i ↦ star (b i))
      rw [top_le_iff]; apply eq_top_iff.mpr; intro f _
      have hsf := forall_of_closed_span_range b (P := fun g ↦ star g ∈ S₀.topologicalClosure)
        (by simp [S₀.topologicalClosure.zero_mem])
        (fun h1 h2 ↦ by rw [star_add]; exact S₀.topologicalClosure.add_mem h1 h2)
        (fun c _ h1 ↦ by rw [star_smul]; exact S₀.topologicalClosure.smul_mem (star c) h1)
        (S₀.isClosed_topologicalClosure.preimage continuous_star)
        (fun i ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)) (star f)
      simpa [star_star] using hsf)

private lemma starHilbertBasis_apply {d : ℕ} {ι : Type*} (b : HilbertBasis ι ℂ (L2d d)) (i : ι) :
    starHilbertBasis b i = star (b i) := by rw [starHilbertBasis, HilbertBasis.coe_mk]

private def prodHilbertBasis {d : ℕ} {ι κ : Type*} (b : HilbertBasis ι ℂ (L2d d))
    (c : HilbertBasis κ ℂ (L2d d)) :
    HilbertBasis (ι × κ) ℂ
      (Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d))))) :=
  HilbertBasis.mk (v := fun p : ι × κ ↦ Lp.prodMul (b p.1) (c p.2))
    (by
      classical
      rw [orthonormal_iff_ite]; rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      rw [inner_prodMul]; by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
      · subst hi; subst hj; simp [b.orthonormal.1 i₁, c.orthonormal.1 j₁]
      · subst hi; simp [c.orthonormal.2 hj, Prod.ext_iff, hj]
      · subst hj; simp [b.orthonormal.2 hi, Prod.ext_iff, hi]
      · simp [b.orthonormal.2 hi, Prod.ext_iff, hi])
    (by
      let S₀ := Submodule.span ℂ (Set.range fun p : ι × κ ↦ Lp.prodMul (b p.1) (c p.2))
      have h_fst : ∀ i : ι, ∀ v : L2d d, Lp.prodMul (b i) v ∈ S₀.topologicalClosure := fun i v ↦
        forall_of_closed_span_range c (P := fun w ↦ Lp.prodMul (b i) w ∈ S₀.topologicalClosure)
          (by simp [S₀.topologicalClosure.zero_mem])
          (fun h1 h2 ↦ by
            simpa only [Lp.prodMul_add_right] using S₀.topologicalClosure.add_mem h1 h2)
          (fun r _ h1 ↦ by
            simpa only [Lp.prodMul_smul_right] using S₀.topologicalClosure.smul_mem r h1)
          (S₀.isClosed_topologicalClosure.preimage (continuous_prodMul_right (b i)))
          (fun j ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(i, j), rfl⟩)) v
      have h_all : ∀ u v : L2d d, Lp.prodMul u v ∈ S₀.topologicalClosure := fun u v ↦
        forall_of_closed_span_range b (P := fun w ↦ Lp.prodMul w v ∈ S₀.topologicalClosure)
          (by simp [S₀.topologicalClosure.zero_mem])
          (fun h1 h2 ↦ by
            simpa only [Lp.prodMul_add_left] using S₀.topologicalClosure.add_mem h1 h2)
          (fun r _ h1 ↦ by
            simpa only [Lp.prodMul_smul_left] using S₀.topologicalClosure.smul_mem r h1)
          (S₀.isClosed_topologicalClosure.preimage (continuous_prodMul_left v))
          (fun i ↦ h_fst i v) u
      have hspan : Submodule.span ℂ
          {F : Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
              (volume : Measure (EuclideanSpace ℝ (Fin d)))) |
            ∃ u v, F = Lp.prodMul u v} ≤ S₀.topologicalClosure :=
        Submodule.span_le.mpr (by rintro _ ⟨u, v, rfl⟩; exact h_all u v)
      have hsub := closure_minimal (fun F (hF : F ∈ Submodule.span ℂ
          {F : Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
              (volume : Measure (EuclideanSpace ℝ (Fin d)))) |
            ∃ u v, F = Lp.prodMul u v}) ↦ (hspan hF : _))
        S₀.isClosed_topologicalClosure
      rw [dense_span_prodMul.closure_eq] at hsub
      exact eq_top_iff.mpr (fun F _ ↦ hsub (Set.mem_univ F)) |>.ge)

private lemma prodHilbertBasis_apply {d : ℕ} {ι κ : Type*} (b : HilbertBasis ι ℂ (L2d d))
    (c : HilbertBasis κ ℂ (L2d d)) (p : ι × κ) :
    prodHilbertBasis b c p = Lp.prodMul (b p.1) (c p.2) := by
  rw [prodHilbertBasis, HilbertBasis.coe_mk]

private lemma continuous_rankOne_right {d : ℕ} (φ : L2d d) :
    Continuous (fun w : L2d d ↦ TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) φ w) := by
  rw [Metric.continuous_iff]; intro w₀ ε hε
  refine ⟨ε / (‖φ‖ + 1), by positivity, fun w hw ↦ ?_⟩
  rw [dist_eq_norm, ← TauCeti.HilbertSchmidtOp.rankOne_sub_right (𝕜 := ℂ),
    TauCeti.HilbertSchmidtOp.norm_rankOne (𝕜 := ℂ)]
  rw [dist_eq_norm] at hw
  calc ‖φ‖ * ‖w - w₀‖ ≤ (‖φ‖ + 1) * ‖w - w₀‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < (‖φ‖ + 1) * (ε / (‖φ‖ + 1)) := mul_lt_mul_of_pos_left hw (by positivity)
    _ = ε := by field_simp

private lemma continuous_rankOne_left {d : ℕ} (ψ : L2d d) :
    Continuous (fun w : L2d d ↦ TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) w ψ) := by
  rw [Metric.continuous_iff]; intro w₀ ε hε
  refine ⟨ε / (‖ψ‖ + 1), by positivity, fun w hw ↦ ?_⟩
  rw [dist_eq_norm, ← TauCeti.HilbertSchmidtOp.rankOne_sub_left (𝕜 := ℂ),
    TauCeti.HilbertSchmidtOp.norm_rankOne (𝕜 := ℂ)]
  rw [dist_eq_norm] at hw
  calc ‖w - w₀‖ * ‖ψ‖ ≤ ‖w - w₀‖ * (‖ψ‖ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < (ε / (‖ψ‖ + 1)) * (‖ψ‖ + 1) := mul_lt_mul_of_pos_right hw (by positivity)
    _ = ε := by field_simp

private def hsHilbertBasis {d : ℕ} {ι : Type*} (b : HilbertBasis ι ℂ (L2d d)) :
    HilbertBasis (ι × ι) ℂ (TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d)) :=
  HilbertBasis.mk (v := fun p : ι × ι ↦ TauCeti.HilbertSchmidtOp.rankOne (b p.2) (b p.1))
    (by
      classical
      rw [orthonormal_iff_ite]; rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
      rw [TauCeti.HilbertSchmidtOp.inner_rankOne]; by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂
      · subst hj; subst hi
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i₁,
          b.orthonormal.1 j₁]; norm_num
      · subst hj; simp [b.orthonormal.2 (Ne.symm hi), Prod.ext_iff, hi]
      · subst hi; simp [b.orthonormal.2 hj, Prod.ext_iff, hj]
      · simp [b.orthonormal.2 hj, Prod.ext_iff, hj])
    (by
      let S₀ := Submodule.span ℂ
        (Set.range fun p : ι × ι ↦ TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) (b p.2) (b p.1))
      have h_fst : ∀ i : ι, ∀ ψ : L2d d,
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) (b i) ψ ∈ S₀.topologicalClosure := fun i ψ ↦
        forall_of_closed_span_range b
          (P := fun w ↦ TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) (b i) w ∈ S₀.topologicalClosure)
          (by simp [S₀.topologicalClosure.zero_mem])
          (fun h1 h2 ↦ by
            simpa only [TauCeti.HilbertSchmidtOp.rankOne_add_right] using
              S₀.topologicalClosure.add_mem h1 h2)
          (fun r _ h1 ↦ by
            simpa only [TauCeti.HilbertSchmidtOp.rankOne_smul_right] using
              S₀.topologicalClosure.smul_mem r h1)
          (S₀.isClosed_topologicalClosure.preimage (continuous_rankOne_right (b i)))
          (fun j ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(j, i), rfl⟩)) ψ
      have h_all : ∀ φ ψ : L2d d,
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) φ ψ ∈ S₀.topologicalClosure := fun φ ψ ↦
        forall_of_closed_span_range b
          (P := fun w ↦ TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) w ψ ∈ S₀.topologicalClosure)
          (by simp [S₀.topologicalClosure.zero_mem])
          (fun h1 h2 ↦ by
            simpa only [TauCeti.HilbertSchmidtOp.rankOne_add_left] using
              S₀.topologicalClosure.add_mem h1 h2)
          (fun r _ h1 ↦ by
            simpa only [TauCeti.HilbertSchmidtOp.rankOne_smul_left] using
              S₀.topologicalClosure.smul_mem (starRingEnd ℂ r) h1)
          (S₀.isClosed_topologicalClosure.preimage (continuous_rankOne_left ψ))
          (fun i ↦ h_fst i ψ) φ
      have hspan : Submodule.span ℂ
          {T : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d) |
            ∃ φ ψ, T = TauCeti.HilbertSchmidtOp.rankOne φ ψ} ≤ S₀.topologicalClosure :=
        Submodule.span_le.mpr (by rintro _ ⟨φ, ψ, rfl⟩; exact h_all φ ψ)
      have hsub := closure_minimal (fun T (hT : T ∈ Submodule.span ℂ
          {T : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d) |
            ∃ φ ψ, T = TauCeti.HilbertSchmidtOp.rankOne φ ψ}) ↦ (hspan hT : _))
        S₀.isClosed_topologicalClosure
      rw [(TauCeti.HilbertSchmidtOp.dense_span_rankOne
        (𝕜 := ℂ) (E := L2d d) (F := L2d d)).closure_eq] at hsub
      exact eq_top_iff.mpr (fun T _ ↦ hsub (Set.mem_univ T)) |>.ge)

private lemma hsHilbertBasis_apply {d : ℕ} {ι : Type*} (b : HilbertBasis ι ℂ (L2d d))
    (p : ι × ι) :
    hsHilbertBasis b p = TauCeti.HilbertSchmidtOp.rankOne (b p.2) (b p.1) := by
  rw [hsHilbertBasis, HilbertBasis.coe_mk]

private def stdL2Idx (d : ℕ) : Type := (exists_hilbertBasis ℂ (L2d d)).choose

private def stdL2Basis (d : ℕ) : HilbertBasis (stdL2Idx d) ℂ (L2d d) :=
  (exists_hilbertBasis ℂ (L2d d)).choose_spec.choose

/-- Canonical unitary identification of Hilbert–Schmidt operators on `L²(ℝ^d, ℂ)` with `L²`
integral kernels on `ℝ^d × ℝ^d`, sending `rankOne φ ψ ↦ ψ ⊗ star φ`. -/
def hsToProdKernel {d : ℕ} :
    TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  (hsHilbertBasis (stdL2Basis d)).repr.trans
    (prodHilbertBasis (stdL2Basis d) (starHilbertBasis (stdL2Basis d))).repr.symm

/-- Action of `hsToProdKernel` on rank-one operators: `rankOne φ ψ ↦ Lp.prodMul ψ (star φ)`. -/
@[simp] theorem hsToProdKernel_rankOne {d : ℕ} (φ ψ : L2d d) :
    hsToProdKernel (TauCeti.HilbertSchmidtOp.rankOne φ ψ) = Lp.prodMul ψ (star φ) := by
  classical
  have hbasis : ∀ i j : stdL2Idx d,
      hsToProdKernel (TauCeti.HilbertSchmidtOp.rankOne (stdL2Basis d i) (stdL2Basis d j)) =
        Lp.prodMul (stdL2Basis d j) (star (stdL2Basis d i)) := fun i j ↦ by
    dsimp only [hsToProdKernel]
    rw [LinearIsometryEquiv.trans_apply, ← hsHilbertBasis_apply (stdL2Basis d) (j, i),
      HilbertBasis.repr_self, HilbertBasis.repr_symm_single, prodHilbertBasis_apply,
      starHilbertBasis_apply]
  have h_fst : ∀ i : stdL2Idx d, ∀ ψ' : L2d d,
      hsToProdKernel (TauCeti.HilbertSchmidtOp.rankOne (stdL2Basis d i) ψ') =
        Lp.prodMul ψ' (star (stdL2Basis d i)) :=
    fun i ψ' ↦ forall_of_closed_span_range (stdL2Basis d)
      (P := fun w ↦ hsToProdKernel (TauCeti.HilbertSchmidtOp.rankOne (stdL2Basis d i) w) =
        Lp.prodMul w (star (stdL2Basis d i)))
      (by simp)
      (fun h1 h2 ↦ by
        rw [TauCeti.HilbertSchmidtOp.rankOne_add_right, map_add, h1, h2, Lp.prodMul_add_left])
      (fun c _ h1 ↦ by
        rw [TauCeti.HilbertSchmidtOp.rankOne_smul_right, map_smul, h1, Lp.prodMul_smul_left])
      (isClosed_eq (hsToProdKernel.continuous.comp (continuous_rankOne_right (stdL2Basis d i)))
        (continuous_prodMul_left (star (stdL2Basis d i))))
      (fun j ↦ hbasis i j) ψ'
  exact forall_of_closed_span_range (stdL2Basis d)
    (P := fun w ↦ hsToProdKernel (TauCeti.HilbertSchmidtOp.rankOne w ψ) = Lp.prodMul ψ (star w))
    (by simp)
    (fun h1 h2 ↦ by
      rw [TauCeti.HilbertSchmidtOp.rankOne_add_left, map_add, h1, h2, star_add,
        Lp.prodMul_add_right])
    (fun c _ h1 ↦ by
      rw [TauCeti.HilbertSchmidtOp.rankOne_smul_left, map_smul, h1, star_smul,
        Lp.prodMul_smul_right]; rfl)
    (isClosed_eq (hsToProdKernel.continuous.comp (continuous_rankOne_left ψ))
      ((continuous_prodMul_right ψ).comp continuous_star))
    (fun i ↦ h_fst i ψ) φ

/-- Half-shear coordinate map `(x, t) ↦ (x + (1 / 2) • t, x - (1 / 2) • t)` on `ℝ^d × ℝ^d`. -/
def halfShearFun {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (p.1 + (1 / 2 : ℝ) • p.2, p.1 - (1 / 2 : ℝ) • p.2)

/-- Definitional unfolding of `halfShearFun`. -/
theorem halfShearFun_def {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    halfShearFun p = (p.1 + (1 / 2 : ℝ) • p.2, p.1 - (1 / 2 : ℝ) • p.2) := by rfl

private def halfShearInvFun {d : ℕ}
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  ((1 / 2 : ℝ) • (q.1 + q.2), q.1 - q.2)

private def halfShearEquiv (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  Homeomorph.toMeasurableEquiv
    { toFun := halfShearFun
      invFun := halfShearInvFun
      left_inv p := by ext i <;> simp [halfShearFun, halfShearInvFun] <;> ring
      right_inv q := by ext i <;> simp [halfShearFun, halfShearInvFun] <;> ring
      continuous_toFun := by unfold halfShearFun; fun_prop
      continuous_invFun := by unfold halfShearInvFun; fun_prop }

private lemma measurePreserving_sub_left_vol {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun t : EuclideanSpace ℝ (Fin d) ↦ x - t) volume volume := by
  have h := (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) x).comp
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d))))
  simpa only [Function.comp_def, ← sub_eq_add_neg] using h

private lemma measurePreserving_halfShear (d : ℕ) :
    MeasurePreserving (halfShearEquiv d) (volume.prod volume) (volume.prod volume) := by
  let A₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (p.1 + (1 / 2 : ℝ) • p.2, p.2)
  let A₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (p.1, p.1 - p.2)
  have hA₁_meas : Measurable A₁ := by fun_prop
  have hA₂_meas : Measurable A₂ := by fun_prop
  have hmp₁ : MeasurePreserving A₁ (volume.prod volume) (volume.prod volume) := by
    refine ⟨hA₁_meas, ?_⟩
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_map hg hA₁_meas, lintegral_prod_symm (fun p ↦ g (A₁ p))
        (hg.comp hA₁_meas).aemeasurable, lintegral_prod_symm g hg.aemeasurable]
    exact lintegral_congr fun t ↦ lintegral_add_right_eq_self (fun x ↦ g (x, t)) ((1 / 2 : ℝ) • t)
  have hmp₂ : MeasurePreserving A₂ (volume.prod volume) (volume.prod volume) := by
    refine ⟨hA₂_meas, ?_⟩
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_map hg hA₂_meas, lintegral_prod (fun p ↦ g (A₂ p))
        (hg.comp hA₂_meas).aemeasurable, lintegral_prod g hg.aemeasurable]
    exact lintegral_congr fun u ↦
      (measurePreserving_sub_left_vol u).lintegral_comp (hg.comp measurable_prodMk_left)
  refine (hmp₂.comp hmp₁).congr (halfShearEquiv d).measurable (.of_forall fun p ↦ ?_)
  ext i <;> simp [A₁, A₂, halfShearEquiv, halfShearFun]; ring

private lemma measurePreserving_halfShearInv (d : ℕ) :
    MeasurePreserving (halfShearEquiv d).symm (volume.prod volume) (volume.prod volume) :=
  (measurePreserving_halfShear d).symm (halfShearEquiv d)

/-- Measure preservation of `halfShearFun` on `volume.prod volume`. -/
theorem measurePreserving_halfShearFun (d : ℕ) :
    MeasurePreserving (halfShearFun (d := d)) (volume.prod volume) (volume.prod volume) :=
  (measurePreserving_halfShear d).congr (by unfold halfShearFun; fun_prop) (.of_forall fun _ ↦ rfl)

/-- Unitary half-shear `K(y₁, y₂) ↦ K(x + t/2, x - t/2)` on `L²(ℝ^d × ℝ^d, ℂ)`. -/
def halfShearLp {d : ℕ} :
    Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_halfShear d)
    (measurePreserving_halfShearInv d)
    (.of_eq (funext fun q ↦ (halfShearEquiv d).apply_symm_apply q))

/-- Almost-everywhere evaluation of `halfShearLp`. -/
theorem coeFn_halfShearLp {d : ℕ}
    (K : Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin d))))) :
    (⇑(halfShearLp K) : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ)
      =ᵐ[volume.prod volume] fun p ↦ K (halfShearFun p) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_halfShear d)
    (measurePreserving_halfShearInv d)
    (.of_eq (funext fun q ↦ (halfShearEquiv d).apply_symm_apply q)) K

private def mapHilbertBasis {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (b : HilbertBasis ι ℂ E) (U : E ≃ₗᵢ[ℂ] F) :
    HilbertBasis ι ℂ F :=
  HilbertBasis.ofRepr (U.symm.trans b.repr)

private lemma mapHilbertBasis_apply {E F ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : HilbertBasis ι ℂ E) (U : E ≃ₗᵢ[ℂ] F) (i : ι) :
    mapHilbertBasis b U i = U (b i) := by
  classical
  apply (U.symm.trans b.repr).injective
  change (U.symm.trans b.repr) ((U.symm.trans b.repr).symm (lp.single 2 i (1 : ℂ))) =
    b.repr (U.symm (U (b i)))
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply,
    HilbertBasis.repr_self]

/-- Partial Fourier transform in the second coordinate `I ⊗ 𝓕` on `L²(ℝ^d × ℝ^d, ℂ)`. -/
def partialFourierSndLp {d : ℕ} :
    Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  (prodHilbertBasis (stdL2Basis d) (stdL2Basis d)).repr.trans
    (prodHilbertBasis (stdL2Basis d) (mapHilbertBasis (stdL2Basis d)
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ))).repr.symm

/-- Action of `partialFourierSndLp` on pure tensor products `Lp.prodMul u v`. -/
@[simp] theorem partialFourierSndLp_prodMul {d : ℕ} (u v : L2d d) :
    partialFourierSndLp (Lp.prodMul u v) =
      Lp.prodMul u (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ v) := by
  classical
  let F₂ := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
  have hbasis : ∀ i j : stdL2Idx d,
      partialFourierSndLp (Lp.prodMul (stdL2Basis d i) (stdL2Basis d j)) =
        Lp.prodMul (stdL2Basis d i) (F₂ (stdL2Basis d j)) := fun i j ↦ by
    dsimp only [partialFourierSndLp]
    rw [LinearIsometryEquiv.trans_apply,
      ← prodHilbertBasis_apply (stdL2Basis d) (stdL2Basis d) (i, j),
      HilbertBasis.repr_self, HilbertBasis.repr_symm_single, prodHilbertBasis_apply,
      mapHilbertBasis_apply]
  have h_fst : ∀ i : stdL2Idx d, ∀ v' : L2d d,
      partialFourierSndLp (Lp.prodMul (stdL2Basis d i) v') =
        Lp.prodMul (stdL2Basis d i) (F₂ v') := fun i v' ↦
    forall_of_closed_span_range (stdL2Basis d)
      (P := fun w ↦ partialFourierSndLp (Lp.prodMul (stdL2Basis d i) w) =
        Lp.prodMul (stdL2Basis d i) (F₂ w))
      (by simp)
      (fun h1 h2 ↦ by simp only [Lp.prodMul_add_right, map_add, h1, h2])
      (fun c _ h1 ↦ by simp only [Lp.prodMul_smul_right, map_smul, h1])
      (isClosed_eq (partialFourierSndLp.continuous.comp (continuous_prodMul_right (stdL2Basis d i)))
        ((continuous_prodMul_right (stdL2Basis d i)).comp F₂.continuous))
      (fun j ↦ hbasis i j) v'
  exact forall_of_closed_span_range (stdL2Basis d)
    (P := fun w ↦ partialFourierSndLp (Lp.prodMul w v) = Lp.prodMul w (F₂ v))
    (by simp)
    (fun h1 h2 ↦ by simp only [Lp.prodMul_add_left, map_add, h1, h2])
    (fun c _ h1 ↦ by simp only [Lp.prodMul_smul_left, map_smul, h1])
    (isClosed_eq (partialFourierSndLp.continuous.comp (continuous_prodMul_left v))
      (continuous_prodMul_left (F₂ v)))
    (fun i ↦ h_fst i v) u

/-- Action of `partialFourierSndLp.symm` on pure tensor products `Lp.prodMul u v`. -/
@[simp] theorem partialFourierSndLp_symm_prodMul {d : ℕ} (u v : L2d d) :
    partialFourierSndLp.symm (Lp.prodMul u v) =
      Lp.prodMul u ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm v) := by
  apply partialFourierSndLp.injective; simp

/-- Unitary splitting `L²(ℝ^{d + d}, ℂ) ≃ₗᵢ[ℂ] L²(ℝ^d × ℝ^d, ℂ)` along `phaseJoin`. -/
def phaseSplitLp {d : ℕ} :
    L2Phase d ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_phaseJoin d)
    (measurePreserving_phaseJoin_symm d)
    (.of_eq (funext fun z ↦ (phaseJoin d).apply_symm_apply z))

/-- Almost-everywhere evaluation of `phaseSplitLp`. -/
theorem coeFn_phaseSplitLp {d : ℕ} (f : L2Phase d) :
    (⇑(phaseSplitLp f) : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ)
      =ᵐ[volume.prod volume] fun p ↦ f (phaseJoin d p) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_phaseJoin d)
    (measurePreserving_phaseJoin_symm d)
    (.of_eq (funext fun z ↦ (phaseJoin d).apply_symm_apply z)) f

/-- Almost-everywhere evaluation of `phaseSplitLp.symm`. -/
theorem coeFn_phaseSplitLp_symm {d : ℕ}
    (F : Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin d))))) :
    (⇑(phaseSplitLp.symm F) : EuclideanSpace ℝ (Fin (d + d)) → ℂ) =ᵐ[volume]
      fun z ↦ F (phaseFst z, phaseSnd z) := by
  have h := Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ (measurePreserving_phaseJoin d)
    (measurePreserving_phaseJoin_symm d)
    (.of_eq (funext fun z ↦ (phaseJoin d).apply_symm_apply z)) F
  refine h.mono fun z hz ↦ ?_
  dsimp only [phaseSplitLp] at hz ⊢
  rw [hz]; simp only [Function.comp_apply, phaseFst_def, phaseSnd_def]

end KernelBuilders

end PaperLib.WeylTransform
