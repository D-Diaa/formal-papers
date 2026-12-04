module

public import PaperLib.Geometry.FractionalPerimeter.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fractional Minimality of Half-Spaces and Half-Planes

This module proves that every open half-space `{x : E | ⟪x, ν⟫_ℝ < 0}` (and
`{x : E | 0 < ⟪x, ν⟫_ℝ}`, as well as shifted half-spaces `{x : E | ⟪x, ν⟫_ℝ < c}`) in a
finite-dimensional real inner product space `E` has finite fractional `s`-perimeter on bounded
domains for `0 < s < 1`, satisfies the `0`-supersolution and `0`-subsolution properties on every
bounded domain, is a fractional `s`-minimizer on every bounded null-measurable domain `K`, and is
locally `s`-minimal on every domain `Ω` (in particular,
`MeasureTheory.IsLocallyFractionalMinimizer`).

It also proves the 2D strip specialization for `{x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < c}`
on the infinite vertical strip `WithLp.ofLp ⁻¹' (Set.Ioo a b ×ˢ Set.univ)`, together with a proof
that the localized perimeter of a half-plane on an infinite vertical strip equals `⊤` (so local
minimality `MeasureTheory.IsFractionalLocallyAlmostMinimal` is sharp on unbounded strips).

## Main declarations

* `MeasureTheory.IsLocallyFractionalMinimizer`: predicate for sets that are `0`-almost minimal on
  every bounded open subset of `E`.
* `MeasureTheory.fractionalPerimeter_halfSpace_lt_top`: finiteness of `Per_s(H, K)` for any
  half-space `H` and bounded domain `K` when `0 < s < 1`.
* `MeasureTheory.isFractionalSupersol_halfSpace` and `MeasureTheory.isFractionalSubsol_halfSpace`:
  `0`-supersolution and `0`-subsolution properties of half-spaces on bounded domains.
* `MeasureTheory.isFractionalMinimizerOn_halfSpace`: `s`-minimality of half-spaces on bounded
  null-measurable domains `K`.
* `MeasureTheory.isLocallyFractionalMinimizer_halfSpace` and
  `MeasureTheory.isFractionalLocallyAlmostMinimal_halfSpace`: local `s`-minimality of half-spaces
  on `Set.univ` and on arbitrary domains `Ω`.
* `MeasureTheory.isFractionalLocallyAlmostMinimal_halfPlane_strip` and
  `MeasureTheory.fractionalPerimeter_halfPlane_strip_eq_top`: local `s`-minimality and perimeter
  divergence of horizontal half-planes on infinite 2D vertical strips `(a, b) × ℝ`.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Module Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Local fractional minimizers -/

section LocalMinimizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A set `E₀` is a local fractional `s`-minimizer if it is locally `0`-almost minimal on
`Set.univ`, i.e., `IsFractionalMinimizerOn s K E₀` for every bounded open set `K`. -/
def IsLocallyFractionalMinimizer (s : ℝ) (E₀ : Set E) : Prop :=
  IsFractionalLocallyAlmostMinimal s 0 Set.univ E₀

theorem isLocallyFractionalMinimizer_def (s : ℝ) (E₀ : Set E) :
    IsLocallyFractionalMinimizer s E₀ ↔ IsFractionalLocallyAlmostMinimal s 0 Set.univ E₀ :=
  Iff.rfl

theorem isLocallyFractionalMinimizer_iff (s : ℝ) (E₀ : Set E) :
    IsLocallyFractionalMinimizer s E₀ ↔
      NullMeasurableSet E₀ volume ∧
        ∀ K : Set E, IsOpen K → Bornology.IsBounded K → IsFractionalMinimizerOn s K E₀ :=
  ⟨fun h ↦ ⟨h.2.1, fun K hK_open hK_bdd ↦ h.2.2 K hK_open hK_bdd (subset_univ _)⟩,
    fun h ↦ ⟨le_rfl, h.1, fun K hK_open hK_bdd _ ↦ h.2 K hK_open hK_bdd⟩⟩

/-- Restriction of local `Λ`-almost minimality to a smaller ambient domain `Ω₁ ⊆ Ω₂`. -/
theorem IsFractionalLocallyAlmostMinimal.mono_domain {s Λ : ℝ} {Ω₁ Ω₂ E₀ : Set E}
    (hΩ : Ω₁ ⊆ Ω₂) (h : IsFractionalLocallyAlmostMinimal s Λ Ω₂ E₀) :
    IsFractionalLocallyAlmostMinimal s Λ Ω₁ E₀ :=
  ⟨h.1, h.2.1, fun K hK_open hK_bdd hK_sub ↦ h.2.2 K hK_open hK_bdd (hK_sub.trans hΩ)⟩

end LocalMinimizer

/-! ### Half-space coordinate splitting and finiteness -/

section HalfSpaceFiniteness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma nontrivial_of_norm_eq_one {ν : E} (hν : ‖ν‖ = 1) : Nontrivial E :=
  ⟨⟨ν, 0, fun h ↦ by simp [h] at hν⟩⟩

omit [FiniteDimensional ℝ E] in
private theorem measurable_inner_right (ν : E) : Measurable (fun x : E ↦ ⟪x, ν⟫_ℝ) :=
  (continuous_id.inner continuous_const).measurable

omit [FiniteDimensional ℝ E] in
private theorem measurableSet_halfSpace_lt (ν : E) (c : ℝ) :
    MeasurableSet {x : E | ⟪x, ν⟫_ℝ < c} :=
  measurableSet_lt (measurable_inner_right ν) measurable_const

private theorem halfSpace_gt_ae_eq_compl_lt {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) :
    {x : E | c < ⟪x, ν⟫_ℝ} =ᵐ[volume] ({x : E | ⟪x, ν⟫_ℝ < c})ᶜ := by
  have hν0 : ν ≠ 0 := fun h ↦ by simp [h] at hν
  have hnull : (volume : Measure E) {x : E | ⟪x, ν⟫_ℝ = c} = 0 :=
    Measure.addHaar_setOf_inner_eq volume hν0 c
  change ∀ᵐ x ∂volume, x ∈ {x : E | c < ⟪x, ν⟫_ℝ} ↔ x ∈ ({x : E | ⟪x, ν⟫_ℝ < c})ᶜ
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hnull
  simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hx ⊢
  by_contra hne
  exact hx ⟨fun h ↦ h.le, fun h ↦ lt_of_le_of_ne h (Ne.symm hne)⟩

private theorem setLIntegral_compl_ball_nonlocalKernel_halfSpace_le {s : ℝ} (hs : 0 < s)
    {ν : E} (hν : ‖ν‖ = 1) {x : E} (hx : ⟪x, ν⟫_ℝ < 0) :
    ∫⁻ y in ({y : E | ⟪y, ν⟫_ℝ < 0})ᶜ,
        (ENNReal.ofReal ‖y - x‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) ≤
      volume (ball (0 : E) 1) *
        ENNReal.ofReal (2 ^ (Module.finrank ℝ E : ℝ) /
          (1 - 2 ^ (-s)) * ((-⟪x, ν⟫_ℝ) / 2) ^ (-s)) := by
  have hRx : 0 < (-⟪x, ν⟫_ℝ) / 2 := half_pos (neg_pos.mpr hx)
  have hsub : ({y : E | ⟪y, ν⟫_ℝ < 0})ᶜ ⊆ {y : E | (-⟪x, ν⟫_ℝ) / 2 < dist y x} := by
    intro y hy
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hy ⊢
    rw [dist_eq_norm]
    have h1 : -⟪x, ν⟫_ℝ ≤ ⟪y - x, ν⟫_ℝ := by rw [inner_sub_left]; linarith
    have h2 : ⟪y - x, ν⟫_ℝ ≤ ‖y - x‖ := by
      simpa [hν] using real_inner_le_norm (y - x) ν
    linarith
  have hlt : (Module.finrank ℝ E : ℝ) < (Module.finrank ℝ E : ℝ) + s := by linarith
  have hμ : ∀ ρ, (-⟪x, ν⟫_ℝ) / 2 < ρ →
      (volume : Measure E) (ball x ρ) ≤
        volume (ball (0 : E) 1) * ENNReal.ofReal (ρ ^ (Module.finrank ℝ E : ℝ)) := by
    intro ρ hρ
    rw [Measure.addHaar_ball_of_pos volume x (hRx.trans hρ), Real.rpow_natCast, mul_comm]
  have hbound := TauCeti.setLIntegral_ofReal_dist_rpow_neg_le (μ := (volume : Measure E))
    (y := x) (A := volume (ball (0 : E) 1)) (n := (Module.finrank ℝ E : ℝ))
    (s := (Module.finrank ℝ E : ℝ) + s) hμ hlt hRx
  have hexp : (Module.finrank ℝ E : ℝ) - ((Module.finrank ℝ E : ℝ) + s) = -s := by ring
  rw [hexp] at hbound
  refine (lintegral_mono_set hsub).trans (le_trans (le_of_eq ?_) hbound)
  refine setLIntegral_congr_fun
    ((continuous_dist.comp (continuous_id.prodMk continuous_const)).measurable
      measurableSet_Ioi) fun y hy ↦ ?_
  have hyx : y ≠ x := by
    intro h; subst h; simp only [mem_ofPred_eq, dist_self] at hy; exact (hRx.trans hy).false
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  rw [← ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos),
    Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, dist_eq_norm]

private theorem setLIntegral_ball_halfSpace_inner_rpow_lt_top {s : ℝ} (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ < 0}, ENNReal.ofReal ((-⟪x, ν⟫_ℝ) ^ (-s)) < ⊤ := by
  have _inst : Nontrivial E := nontrivial_of_norm_eq_one hν
  have hn_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  set k : ℕ := Module.finrank ℝ E - 1
  have hcard : Module.finrank ℝ E = Fintype.card (Fin (k + 1)) := by
    simp [k, Nat.sub_add_cancel hn_pos]
  let v0 : Fin (k + 1) → E := fun i ↦ if i = 0 then ν else 0
  have hv0 : Orthonormal ℝ (({0} : Set (Fin (k + 1))).domRestrict v0) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [mem_singleton_iff] at hi hj
    subst hi; subst hj
    simp [v0, hν]
  obtain ⟨b, hb⟩ := hv0.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b 0 = ν := hb 0 rfl
  let Φ : E ≃ᵐ ℝ × (Fin k → ℝ) :=
    (b.measurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0)
  have hΦ_pres : MeasurePreserving Φ volume volume :=
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 1)))).comp
      b.measurePreserving_measurableEquiv
  have hΦ_fst (x : E) : (Φ x).1 = ⟪x, ν⟫_ℝ := by
    change (b.repr x) 0 = ⟪x, ν⟫_ℝ
    rw [b.repr_apply_apply, hb0, real_inner_comm]
  let box : Set (ℝ × (Fin k → ℝ)) := Ioo (-R) 0 ×ˢ Set.univ.pi fun _ ↦ Ioo (-R) R
  have hsub : ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ < 0} ⊆ Φ ⁻¹' box := by
    intro x ⟨hx_ball, hx_hs⟩
    have hx_norm : ‖b.repr x‖ < R := by simpa [mem_ball_zero_iff] using hx_ball
    have hcoord (i : Fin (k + 1)) : |(b.repr x) i| < R := by
      calc
        |(b.repr x) i| = ‖(b.repr x) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖b.repr x‖ := PiLp.norm_apply_le _ i
        _ < R := hx_norm
    refine ⟨⟨?_, hΦ_fst x ▸ hx_hs⟩, fun j _ ↦ ?_⟩
    · rw [hΦ_fst]
      exact (abs_lt.mp (by simpa [b.repr_apply_apply, hb0, real_inner_comm] using hcoord 0)).1
    · exact abs_lt.mp (hcoord (Fin.succ j))
  have hle :
      ∫⁻ x in ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ < 0}, ENNReal.ofReal ((-⟪x, ν⟫_ℝ) ^ (-s)) ≤
        ∫⁻ p in box, ENNReal.ofReal ((-p.1) ^ (-s)) := by
    refine (lintegral_mono_set hsub).trans_eq ?_
    have heq :
        (fun x : E ↦ ENNReal.ofReal ((-⟪x, ν⟫_ℝ) ^ (-s))) =
          fun x : E ↦ ENNReal.ofReal ((-((Φ x).1)) ^ (-s)) := by
      ext x; rw [hΦ_fst]
    rw [heq, ← hΦ_pres.setLIntegral_comp_preimage_emb Φ.measurableEmbedding
      (fun p ↦ ENNReal.ofReal ((-p.1) ^ (-s))) box]
  have hIoo_lt : ∫⁻ t in Ioo (-R) 0, ENNReal.ofReal ((-t) ^ (-s)) < ⊤ := by
    have hpres : MeasurePreserving (fun u : ℝ ↦ -u) volume volume :=
      Measure.measurePreserving_neg volume
    have hemb : MeasurableEmbedding (fun u : ℝ ↦ -u) := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : (fun u : ℝ ↦ -u) ⁻¹' Ioo (-R) 0 = Ioo 0 R := by
      ext u; simp
    rw [← hpres.setLIntegral_comp_preimage_emb hemb _ (Ioo (-R) 0), hpre]
    simp only [neg_neg]
    have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-s)) (Ioo 0 R) := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff hR]; linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact Real.rpow_nonneg hu.1.le _
  have hbox_eval :
      ∫⁻ p in box, ENNReal.ofReal ((-p.1) ^ (-s)) =
        (∫⁻ t in Ioo (-R) 0, ENNReal.ofReal ((-t) ^ (-s))) *
          volume (Set.univ.pi fun _ : Fin k ↦ Ioo (-R) R) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
    · simp_rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        lintegral_mul_const _ ((measurable_neg.pow_const (-s)).ennreal_ofReal)]
    · exact ((measurable_neg.comp measurable_fst).pow_const (-s)).ennreal_ofReal.aemeasurable
  have hpi_lt : (volume : Measure (Fin k → ℝ)) (Set.univ.pi fun _ : Fin k ↦ Ioo (-R) R) < ⊤ := by
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ by simp [ENNReal.ofReal_lt_top]
  exact hle.trans_lt (hbox_eval ▸ ENNReal.mul_lt_top hIoo_lt hpi_lt)

private theorem nonlocalInteraction_halfSpace_ball_lt_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R) :
    nonlocalInteraction s ({x : E | ⟪x, ν⟫_ℝ < 0} ∩ ball (0 : E) R) ({x : E | ⟪x, ν⟫_ℝ < 0})ᶜ <
      ⊤ := by
  let q : ℝ := 1 - 2 ^ (-s)
  have hq : 0 < q := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  let C : ℝ≥0∞ := volume (ball (0 : E) 1) *
    ENNReal.ofReal (2 ^ (Module.finrank ℝ E : ℝ) / q * 2 ^ s)
  have hC : C < ⊤ := ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top
  rw [nonlocalInteraction_comm, nonlocalInteraction_def]
  have hpt : ∀ x ∈ {x : E | ⟪x, ν⟫_ℝ < 0} ∩ ball (0 : E) R,
      ∫⁻ y in ({y : E | ⟪y, ν⟫_ℝ < 0})ᶜ,
          (ENNReal.ofReal ‖y - x‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) ≤
        C * ENNReal.ofReal ((-⟪x, ν⟫_ℝ) ^ (-s)) := by
    intro x hx
    have h1 := setLIntegral_compl_ball_nonlocalKernel_halfSpace_le hs0 hν hx.1
    have hhalf : ((-⟪x, ν⟫_ℝ) / 2) ^ (-s) = 2 ^ s * (-⟪x, ν⟫_ℝ) ^ (-s) := by
      have hpos : 0 < -⟪x, ν⟫_ℝ := neg_pos.mpr hx.1
      rw [Real.div_rpow hpos.le zero_le_two, Real.rpow_neg hpos.le, Real.rpow_neg zero_le_two,
        div_eq_mul_inv, inv_inv, mul_comm]
    refine h1.trans_eq ?_
    dsimp [C, q]
    rw [hhalf, mul_assoc, ← mul_assoc (2 ^ (Module.finrank ℝ E : ℝ) / (1 - 2 ^ (-s))),
      ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  have hmeas_rhs : Measurable fun x : E ↦ ENNReal.ofReal ((-⟪x, ν⟫_ℝ) ^ (-s)) :=
    (((measurable_inner_right ν).neg).pow_const (-s)).ennreal_ofReal
  have hmeas_dom : MeasurableSet ({x : E | ⟪x, ν⟫_ℝ < 0} ∩ ball (0 : E) R) :=
    (measurableSet_halfSpace_lt ν 0).inter measurableSet_ball
  calc
    ∫⁻ x in {x : E | ⟪x, ν⟫_ℝ < 0} ∩ ball (0 : E) R,
        ∫⁻ y in ({y : E | ⟪y, ν⟫_ℝ < 0})ᶜ,
          (ENNReal.ofReal ‖y - x‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
      ≤ ∫⁻ x in {x : E | ⟪x, ν⟫_ℝ < 0} ∩ ball (0 : E) R,
          C * ENNReal.ofReal ((-⟪x, ν⟫_ℝ) ^ (-s)) :=
        setLIntegral_mono_ae' hmeas_dom (ae_of_all _ fun x hx ↦ hpt x hx)
    _ = C * ∫⁻ x in ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ < 0},
          ENNReal.ofReal ((-⟪x, ν⟫_ℝ) ^ (-s)) := by
        rw [lintegral_const_mul C hmeas_rhs, inter_comm]
    _ < ⊤ := ENNReal.mul_lt_top hC (setLIntegral_ball_halfSpace_inner_rpow_lt_top hs1 hν hR)

/-- For `0 < s < 1`, any half-space `{x : E | ⟪x, ν⟫_ℝ < 0}` with `‖ν‖ = 1` has finite
fractional `s`-perimeter on every bounded domain `K`. -/
theorem fractionalPerimeter_halfSpace_lt_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) {K : Set E} (hK : Bornology.IsBounded K) :
    fractionalPerimeter s {x : E | ⟪x, ν⟫_ℝ < 0} K < ⊤ := by
  obtain ⟨R, hKR⟩ := hK.subset_ball (0 : E)
  let R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_sub : K ⊆ ball (0 : E) R' := hKR.trans (ball_subset_ball (le_max_left _ _))
  let H := {x : E | ⟪x, ν⟫_ℝ < 0}
  let H' := {x : E | ⟪x, -ν⟫_ℝ < 0}
  have h1 : nonlocalInteraction s (H ∩ K) Hᶜ < ⊤ :=
    (nonlocalInteraction_mono (inter_subset_inter_right _ hK_sub) Subset.rfl).trans_lt
      (nonlocalInteraction_halfSpace_ball_lt_top hs0 hs1 hν hR')
  have hH_ae : Hᶜ =ᵐ[volume] H' := by
    have heq : H' = {x : E | 0 < ⟪x, ν⟫_ℝ} := by ext x; simp [H', inner_neg_right]
    rw [heq]
    exact (halfSpace_gt_ae_eq_compl_lt hν 0).symm
  have h2_le : nonlocalInteraction s (H \ K) (Hᶜ ∩ K) ≤ nonlocalInteraction s (H' ∩ K) H'ᶜ := by
    calc
      nonlocalInteraction s (H \ K) (Hᶜ ∩ K)
          ≤ nonlocalInteraction s H (Hᶜ ∩ K) := nonlocalInteraction_mono Set.sdiff_subset Subset.rfl
      _ = nonlocalInteraction s (Hᶜ ∩ K) H := nonlocalInteraction_comm s H (Hᶜ ∩ K)
      _ = nonlocalInteraction s (H' ∩ K) H'ᶜ :=
          nonlocalInteraction_congr_ae s (hH_ae.inter EventuallyEqSet.rfl)
            (by simpa [compl_compl] using hH_ae.compl)
  have h2 : nonlocalInteraction s (H \ K) (Hᶜ ∩ K) < ⊤ :=
    h2_le.trans_lt
      ((nonlocalInteraction_mono (inter_subset_inter_right _ hK_sub) Subset.rfl).trans_lt
        (nonlocalInteraction_halfSpace_ball_lt_top hs0 hs1 (by simpa using hν) hR'))
  rw [fractionalPerimeter_def]
  exact ENNReal.add_lt_top.2 ⟨h1, h2⟩

/-- For `0 < s < 1`, the complementary open half-space `{x : E | 0 < ⟪x, ν⟫_ℝ}` with `‖ν‖ = 1`
has finite fractional `s`-perimeter on every bounded domain `K`. -/
theorem fractionalPerimeter_halfSpace_gt_lt_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) {K : Set E} (hK : Bornology.IsBounded K) :
    fractionalPerimeter s {x : E | 0 < ⟪x, ν⟫_ℝ} K < ⊤ := by
  have heq : {x : E | 0 < ⟪x, ν⟫_ℝ} = {x : E | ⟪x, -ν⟫_ℝ < 0} := by
    ext x; simp [inner_neg_right]
  rw [heq]
  exact fractionalPerimeter_halfSpace_lt_top hs0 hs1 (by simpa using hν) hK

/-- For `0 < s < 1`, any affine half-space `{x : E | ⟪x, ν⟫_ℝ < c}` with `‖ν‖ = 1` has finite
fractional `s`-perimeter on every bounded domain `K`. -/
theorem fractionalPerimeter_halfSpace_lt_const_lt_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) {K : Set E} (hK : Bornology.IsBounded K) :
    fractionalPerimeter s {x : E | ⟪x, ν⟫_ℝ < c} K < ⊤ := by
  have hpre : {x : E | ⟪x, ν⟫_ℝ < c} = (· + (-c • ν)) ⁻¹' {x : E | ⟪x, ν⟫_ℝ < 0} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, inner_add_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hν, one_pow, mul_one, starRingEnd_apply, star_trivial]
    constructor <;> intro h <;> linarith
  have hK' : K = (· + (-c • ν)) ⁻¹' ((· + (c • ν)) ⁻¹' K) := by
    ext x; simp [add_assoc, neg_smul]
  rw [hpre, hK', fractionalPerimeter_preimage_addRight]
  exact fractionalPerimeter_halfSpace_lt_top hs0 hs1 hν
    ((isometry_add_right _).antilipschitzWith.isBounded_preimage hK)

end HalfSpaceFiniteness

/-! ### Half-space supersolution, subsolution, and minimality -/

section HalfSpaceMinimizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def truncKernel (n : ℕ) (s ε : ℝ) (z : E) : ℝ :=
  if ε ≤ ‖z‖ then ‖z‖ ^ (-((n : ℝ) + s)) else 0

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma truncKernel_nonneg (n : ℕ) (s ε : ℝ) (z : E) : 0 ≤ truncKernel n s ε z := by
  unfold truncKernel
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg z) _
  · exact le_rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma truncKernel_neg (n : ℕ) (s ε : ℝ) (z : E) :
    truncKernel n s ε (-z) = truncKernel n s ε z := by
  simp [truncKernel, norm_neg]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma measurable_truncKernel (n : ℕ) (s ε : ℝ) :
    Measurable (truncKernel (E := E) n s ε) := by
  refine Measurable.ite (measurableSet_le measurable_const measurable_norm) ?_ measurable_const
  exact measurable_norm.pow_const _

private lemma integrable_truncKernel {s ε : ℝ} (hs0 : 0 < s) (hε : 0 < ε) {ν : E} (hν : ‖ν‖ = 1) :
    Integrable (truncKernel (Module.finrank ℝ E) s ε) (volume : Measure E) := by
  have _inst : Nontrivial E := nontrivial_of_norm_eq_one hν
  have hsub : {z : E | ε ≤ ‖z‖} ⊆ (closedBall (0 : E) (ε / 2))ᶜ := by
    intro z hz
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, mem_ofPred_eq, not_le] at hz ⊢
    linarith
  have hint_compl :
      IntegrableOn (fun z : E ↦ ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) + s)))
        (closedBall (0 : E) (ε / 2))ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (half_pos hε)]
    linarith
  have hint_set :
      IntegrableOn (fun z : E ↦ ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) + s))) {z : E | ε ≤ ‖z‖}
        volume :=
    hint_compl.mono_set hsub
  have heq :
      truncKernel (Module.finrank ℝ E) s ε =
        ({z : E | ε ≤ ‖z‖}).indicator (fun z : E ↦ ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) + s))) := by
    ext z; simp [truncKernel, indicator]
  rw [heq, integrable_indicator_iff (measurableSet_le measurable_const measurable_norm)]
  exact hint_set

private def householderEquiv (ν : E) (hν : ‖ν‖ = 1) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := LinearEquiv.ofInvolutive
    (LinearMap.id - (2 : ℝ) • (LinearMap.toSpanSingleton ℝ E ν).comp (innerₛₗ ℝ ν)) fun x ↦ by
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, innerₛₗ_apply_apply, LinearMap.toSpanSingleton_apply, smul_smul]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
      module
  norm_map' x := by
    change ‖x - (2 : ℝ) • (⟪ν, x⟫_ℝ • ν)‖ = ‖x‖
    rw [smul_smul, real_inner_comm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hν, mul_one, real_inner_smul_right]
    have hsq : |2 * ⟪x, ν⟫_ℝ| ^ 2 = (2 * ⟪x, ν⟫_ℝ) ^ 2 := sq_abs _
    nlinarith [hsq]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma householderEquiv_apply {ν : E} (hν : ‖ν‖ = 1) (x : E) :
    householderEquiv ν hν x = x - (2 * ⟪x, ν⟫_ℝ) • ν := by
  change x - (2 : ℝ) • (⟪ν, x⟫_ℝ • ν) = x - (2 * ⟪x, ν⟫_ℝ) • ν
  rw [smul_smul, real_inner_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma inner_householderEquiv {ν : E} (hν : ‖ν‖ = 1) (x : E) :
    ⟪householderEquiv ν hν x, ν⟫_ℝ = -⟪x, ν⟫_ℝ := by
  rw [householderEquiv_apply, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hν,
    one_pow, mul_one, starRingEnd_apply, star_trivial]
  ring

private lemma halfSpace_kernel_balance {ν : E} (hν : ‖ν‖ = 1) {κ : E → ℝ≥0∞}
    (hκ_norm : ∀ x y : E, ‖x‖ = ‖y‖ → κ x = κ y) {x : E} (hx : 0 ≤ ⟪x, ν⟫_ℝ) :
    (∫⁻ y in ({y : E | ⟪y, ν⟫_ℝ < 0})ᶜ, κ (x - y)) =
      2 * (∫⁻ y in {y : E | 0 ≤ ⟪y, ν⟫_ℝ ∧ ⟪y, ν⟫_ℝ ≤ ⟪x, ν⟫_ℝ}, κ (x - y)) +
        (∫⁻ y in {y : E | ⟪y, ν⟫_ℝ < 0}, κ (x - y)) := by
  let H := {y : E | ⟪y, ν⟫_ℝ < 0}
  let S₁ := {y : E | 0 ≤ ⟪y, ν⟫_ℝ ∧ ⟪y, ν⟫_ℝ ≤ ⟪x, ν⟫_ℝ}
  let S₂ := {y : E | ⟪x, ν⟫_ℝ < ⟪y, ν⟫_ℝ ∧ ⟪y, ν⟫_ℝ ≤ 2 * ⟪x, ν⟫_ℝ}
  let S₃ := {y : E | 2 * ⟪x, ν⟫_ℝ < ⟪y, ν⟫_ℝ}
  have hS₁_meas : MeasurableSet S₁ :=
    (measurableSet_le measurable_const (measurable_inner_right ν)).inter
      (measurableSet_le (measurable_inner_right ν) measurable_const)
  have hS₂_meas : MeasurableSet S₂ :=
    (measurableSet_lt measurable_const (measurable_inner_right ν)).inter
      (measurableSet_le (measurable_inner_right ν) measurable_const)
  have hS₃_meas : MeasurableSet S₃ := measurableSet_lt measurable_const (measurable_inner_right ν)
  have hsplit : Hᶜ = S₁ ∪ S₂ ∪ S₃ := by
    ext y
    simp only [H, S₁, S₂, S₃, mem_compl_iff, mem_union, mem_ofPred_eq, not_lt]
    constructor
    · intro hy
      rcases le_or_gt ⟪y, ν⟫_ℝ ⟪x, ν⟫_ℝ with h1 | h1
      · exact Or.inl (Or.inl ⟨hy, h1⟩)
      · rcases le_or_gt ⟪y, ν⟫_ℝ (2 * ⟪x, ν⟫_ℝ) with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | h1) <;> linarith
  have hd₁₂ : Disjoint S₁ S₂ := Set.disjoint_left.2 fun _ h1 h2 ↦ (not_le_of_gt h2.1) h1.2
  have hd₁₂₃ : Disjoint (S₁ ∪ S₂) S₃ := Set.disjoint_left.2 fun _ h12 h3 ↦ by
    have h3' : 2 * ⟪x, ν⟫_ℝ < ⟪_, ν⟫_ℝ := mem_ofPred_eq.mp h3
    exact h12.elim (fun h1 ↦ (not_le_of_gt h3') (by linarith [h1.2]))
      fun h2 ↦ (not_le_of_gt h3') h2.2
  have hsum :
      ∫⁻ y in Hᶜ, κ (x - y) =
        (∫⁻ y in S₁, κ (x - y)) + (∫⁻ y in S₂, κ (x - y)) + (∫⁻ y in S₃, κ (x - y)) := by
    rw [hsplit, Measure.restrict_union₀ hd₁₂₃.aedisjoint hS₃_meas.nullMeasurableSet,
      Measure.restrict_union₀ hd₁₂.aedisjoint hS₂_meas.nullMeasurableSet, lintegral_add_measure,
      lintegral_add_measure]
  let T : E ≃ᵐ E :=
    (Homeomorph.neg E).toMeasurableEquiv.trans (Homeomorph.addRight (2 • x)).toMeasurableEquiv
  have hT_pres : MeasurePreserving T volume volume :=
    (measurePreserving_add_right volume (2 • x)).comp (Measure.measurePreserving_neg volume)
  have hT_apply (y : E) : T y = 2 • x - y := by
    simp [T, sub_eq_neg_add]
  have hT_pre : T ⁻¹' H = S₃ := by
    ext y
    simp only [H, S₃, mem_preimage, mem_ofPred_eq, hT_apply, inner_sub_left, two_smul,
      inner_add_left]
    constructor <;> intro h <;> linarith
  have hT_eq : ∫⁻ y in H, κ (x - y) = ∫⁻ y in S₃, κ (x - y) := by
    rw [← hT_pres.setLIntegral_comp_preimage_emb T.measurableEmbedding _ H, hT_pre]
    refine setLIntegral_congr_fun hS₃_meas fun y _ ↦ hκ_norm _ _ ?_
    rw [hT_apply]
    have hx_sub : x - (2 • x - y) = -(x - y) := by module
    rw [hx_sub, norm_neg]
  let R : E ≃ᵐ E :=
    (householderEquiv ν hν).toMeasurableEquiv.trans
      (Homeomorph.addRight ((2 * ⟪x, ν⟫_ℝ) • ν)).toMeasurableEquiv
  have hR_pres : MeasurePreserving R volume volume :=
    (measurePreserving_add_right volume ((2 * ⟪x, ν⟫_ℝ) • ν)).comp
      (householderEquiv ν hν).measurePreserving
  have hR_apply (y : E) : R y = householderEquiv ν hν y + (2 * ⟪x, ν⟫_ℝ) • ν := rfl
  have hR_inner (y : E) : ⟪R y, ν⟫_ℝ = 2 * ⟪x, ν⟫_ℝ - ⟪y, ν⟫_ℝ := by
    rw [hR_apply, inner_add_left, inner_householderEquiv hν, inner_smul_left,
      real_inner_self_eq_norm_sq, hν, one_pow, mul_one, starRingEnd_apply, star_trivial]
    ring
  have hR_pre_ae : R ⁻¹' S₁ =ᵐ[volume] S₂ := by
    have hν0 : ν ≠ 0 := fun h ↦ by simp [h] at hν
    have hnull : (volume : Measure E) {y : E | ⟪y, ν⟫_ℝ = ⟪x, ν⟫_ℝ} = 0 :=
      Measure.addHaar_setOf_inner_eq volume hν0 ⟪x, ν⟫_ℝ
    change ∀ᵐ y ∂volume, y ∈ R ⁻¹' S₁ ↔ y ∈ S₂
    rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) hnull
    simp only [S₁, S₂, mem_preimage, mem_ofPred_eq, hR_inner] at hy ⊢
    by_contra hne
    exact hy ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne (by linarith) (Ne.symm hne), by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hR_eq : ∫⁻ y in S₁, κ (x - y) = ∫⁻ y in S₂, κ (x - y) := by
    rw [← hR_pres.setLIntegral_comp_preimage_emb R.measurableEmbedding _ S₁,
      Measure.restrict_congr_set hR_pre_ae]
    refine setLIntegral_congr_fun hS₂_meas fun y _ ↦ hκ_norm _ _ ?_
    have hdiff : x - R y = householderEquiv ν hν (x - y) := by
      rw [hR_apply, map_sub, householderEquiv_apply, householderEquiv_apply]
      module
    rw [hdiff, LinearIsometryEquiv.norm_map]
  rw [hsum, ← hT_eq, ← hR_eq, two_mul]

/-- For `0 < s`, any half-space `{x : E | ⟪x, ν⟫_ℝ < 0}` with `‖ν‖ = 1` satisfies the
`0`-supersolution property on every bounded domain `K`. -/
theorem isFractionalSupersol_halfSpace {s : ℝ} (hs0 : 0 < s)
    {ν : E} (hν : ‖ν‖ = 1) {K : Set E} (hK : Bornology.IsBounded K) :
    IsFractionalSupersol s 0 K {x : E | ⟪x, ν⟫_ℝ < 0} := by
  refine ⟨le_rfl, fun A hA hA_sub ↦ ?_⟩
  rw [ENNReal.ofReal_zero, zero_mul, add_zero]
  let H : Set E := {x : E | ⟪x, ν⟫_ℝ < 0}
  have hH_meas : MeasurableSet H := measurableSet_halfSpace_lt ν 0
  have hA_vol : volume A < ⊤ := (hK.subset (hA_sub.trans inter_subset_right)).measure_lt_top
  let k : ℕ → E → ℝ≥0∞ := fun m z ↦
    ENNReal.ofReal (truncKernel (Module.finrank ℝ E) s (1 / ((m : ℝ) + 1)) z)
  have hk_meas (m : ℕ) : Measurable (k m) :=
    (measurable_truncKernel (E := E) _ _ _).ennreal_ofReal
  have hk_norm (m : ℕ) (u v : E) (huv : ‖u‖ = ‖v‖) : k m u = k m v := by
    simp [k, truncKernel, huv]
  have hk_step (m : ℕ) :
      (∫⁻ x in A, ∫⁻ y in H, k m (x - y)) ≤ ∫⁻ x in A, ∫⁻ y in Hᶜ \ A, k m (x - y) := by
    have hk2_meas : Measurable (fun p : E × E ↦ k m (p.1 - p.2)) :=
      (hk_meas m).comp (measurable_fst.sub measurable_snd)
    have hbal :
        (∫⁻ x in A, ∫⁻ y in Hᶜ, k m (x - y)) =
          2 * (∫⁻ x in A, ∫⁻ y in {y : E | 0 ≤ ⟪y, ν⟫_ℝ ∧ ⟪y, ν⟫_ℝ ≤ ⟪x, ν⟫_ℝ}, k m (x - y)) +
            ∫⁻ x in A, ∫⁻ y in H, k m (x - y) := by
      have hcongr :
          (∫⁻ x in A, ∫⁻ y in Hᶜ, k m (x - y)) =
            ∫⁻ x in A, (2 * (∫⁻ y in {y : E | 0 ≤ ⟪y, ν⟫_ℝ ∧ ⟪y, ν⟫_ℝ ≤ ⟪x, ν⟫_ℝ}, k m (x - y)) +
              ∫⁻ y in H, k m (x - y)) := by
        refine setLIntegral_congr_fun₀ hA fun x hx ↦ ?_
        have hx0 : 0 ≤ ⟪x, ν⟫_ℝ := by simpa [H] using (hA_sub hx).1
        exact halfSpace_kernel_balance hν (hk_norm m) hx0
      rw [hcongr, lintegral_add_right]
      · rw [lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
      · exact hk2_meas.lintegral_prod_right'
    have hHc_split :
        (∫⁻ x in A, ∫⁻ y in Hᶜ, k m (x - y)) =
          (∫⁻ x in A, ∫⁻ y in Hᶜ \ A, k m (x - y)) + ∫⁻ x in A, ∫⁻ y in A, k m (x - y) := by
      have hHc_eq : Hᶜ = (Hᶜ \ A) ∪ A :=
        (Set.sdiff_union_of_subset (hA_sub.trans inter_subset_left)).symm
      have hd : Disjoint (Hᶜ \ A) A := disjoint_sdiff_self_left
      have hpt : ∀ x : E, (∫⁻ y in Hᶜ, k m (x - y)) =
          (∫⁻ y in Hᶜ \ A, k m (x - y)) + ∫⁻ y in A, k m (x - y) := fun x ↦ by
        conv_lhs => rw [hHc_eq]
        rw [Measure.restrict_union₀ hd.aedisjoint hA, lintegral_add_measure]
      simp_rw [hpt]
      rw [lintegral_add_right _ hk2_meas.lintegral_prod_right']
    have hAA_half :
        ∫⁻ x in A, ∫⁻ y in A, k m (x - y) ≤
          2 * ∫⁻ x in A, ∫⁻ y in {y : E | 0 ≤ ⟪y, ν⟫_ℝ ∧ ⟪y, ν⟫_ℝ ≤ ⟪x, ν⟫_ℝ}, k m (x - y) := by
      let f_le : E → E → ℝ≥0∞ := fun x y ↦ if ⟪y, ν⟫_ℝ ≤ ⟪x, ν⟫_ℝ then k m (x - y) else 0
      have hf_meas : Measurable (Function.uncurry f_le) := by
        refine Measurable.ite ?_ ((hk_meas m).comp (measurable_fst.sub measurable_snd))
          measurable_const
        exact measurableSet_le ((measurable_inner_right ν).comp measurable_snd)
          ((measurable_inner_right ν).comp measurable_fst)
      have hswap : (∫⁻ x in A, ∫⁻ y in A, f_le y x) = ∫⁻ x in A, ∫⁻ y in A, f_le x y := by
        rw [lintegral_lintegral_swap hf_meas.aemeasurable]
      have hsplit_xy :
          ∫⁻ x in A, ∫⁻ y in A, k m (x - y) ≤
            (∫⁻ x in A, ∫⁻ y in A, f_le x y) + ∫⁻ x in A, ∫⁻ y in A, f_le y x := by
        have hmeas_outer : Measurable (fun x : E ↦ ∫⁻ y in A, f_le x y) :=
          hf_meas.lintegral_prod_right'
        rw [← lintegral_add_left hmeas_outer]
        refine lintegral_mono fun x ↦ ?_
        have hmeas_inner : Measurable (fun y : E ↦ f_le x y) :=
          ((hk_meas m).comp (measurable_const.sub measurable_id)).ite
            (measurableSet_le (measurable_inner_right ν) measurable_const) measurable_const
        rw [← lintegral_add_left hmeas_inner]
        refine lintegral_mono fun y ↦ ?_
        simp only [f_le]
        rcases le_total ⟪y, ν⟫_ℝ ⟪x, ν⟫_ℝ with h | h
        · simp [h]
        · simp only [h, ↓reduceIte, hk_norm m (y - x) (x - y) (norm_sub_rev y x)]
          exact le_add_of_nonneg_left bot_le
      have hsub_le :
          ∫⁻ x in A, ∫⁻ y in A, f_le x y ≤
            ∫⁻ x in A, ∫⁻ y in {y : E | 0 ≤ ⟪y, ν⟫_ℝ ∧ ⟪y, ν⟫_ℝ ≤ ⟪x, ν⟫_ℝ}, k m (x - y) := by
        refine lintegral_mono fun x ↦ ?_
        have hS1_meas : MeasurableSet {y : E | 0 ≤ ⟪y, ν⟫_ℝ ∧ ⟪y, ν⟫_ℝ ≤ ⟪x, ν⟫_ℝ} :=
          (measurableSet_le measurable_const (measurable_inner_right ν)).inter
            (measurableSet_le (measurable_inner_right ν) measurable_const)
        rw [← lintegral_indicator hS1_meas]
        have hpt : ∀ᵐ y ∂(volume.restrict A), f_le x y ≤
            ({y : E | 0 ≤ ⟪y, ν⟫_ℝ ∧ ⟪y, ν⟫_ℝ ≤ ⟪x, ν⟫_ℝ}).indicator (fun y ↦ k m (x - y)) y := by
          filter_upwards [ae_restrict_mem₀ hA] with y hyA
          have hy0 : 0 ≤ ⟪y, ν⟫_ℝ := by simpa [H] using (hA_sub hyA).1
          simp only [f_le, indicator, mem_ofPred_eq]
          split_ifs with h1 h2
          · exact le_rfl
          · exact False.elim (h2 ⟨hy0, h1⟩)
          · exact bot_le
          · exact le_rfl
        exact (lintegral_mono_ae hpt).trans (setLIntegral_le_lintegral _ _)
      calc
        ∫⁻ x in A, ∫⁻ y in A, k m (x - y)
            ≤ (∫⁻ x in A, ∫⁻ y in A, f_le x y) + ∫⁻ x in A, ∫⁻ y in A, f_le y x := hsplit_xy
        _ = 2 * ∫⁻ x in A, ∫⁻ y in A, f_le x y := by rw [hswap, two_mul]
        _ ≤ 2 * ∫⁻ x in A, ∫⁻ y in {y : E | 0 ≤ ⟪y, ν⟫_ℝ ∧ ⟪y, ν⟫_ℝ ≤ ⟪x, ν⟫_ℝ},
              k m (x - y) := by gcongr
    have hAA_lt : ∫⁻ x in A, ∫⁻ y in A, k m (x - y) < ⊤ := by
      have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hint := integrable_truncKernel hs0 hm_pos hν
      have htot : (∫⁻ z : E, k m z) < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z ↦
          truncKernel_nonneg _ _ _ _)]
        exact ENNReal.ofReal_lt_top
      have hinner (x : E) : (∫⁻ y in A, k m (x - y)) ≤ ∫⁻ z : E, k m z := by
        calc
          ∫⁻ y in A, k m (x - y) ≤ ∫⁻ y : E, k m (x - y) := setLIntegral_le_lintegral _ _
          _ = ∫⁻ z : E, k m z := by
              have hpres := volume.measurePreserving_sub_left x
              rw [← hpres.lintegral_comp_emb (Homeomorph.subLeft x).measurableEmbedding]
              simp only [sub_sub_cancel]
      calc
        ∫⁻ x in A, ∫⁻ y in A, k m (x - y)
            ≤ ∫⁻ _ in A, ∫⁻ z : E, k m z := setLIntegral_mono measurable_const fun x _ ↦ hinner x
        _ = (∫⁻ z : E, k m z) * volume A := setLIntegral_const A _
        _ < ⊤ := ENNReal.mul_lt_top htot hA_vol
    have hineq :
        (∫⁻ x in A, ∫⁻ y in H, k m (x - y)) + ∫⁻ x in A, ∫⁻ y in A, k m (x - y) ≤
          (∫⁻ x in A, ∫⁻ y in Hᶜ \ A, k m (x - y)) + ∫⁻ x in A, ∫⁻ y in A, k m (x - y) := by
      calc
        (∫⁻ x in A, ∫⁻ y in H, k m (x - y)) + ∫⁻ x in A, ∫⁻ y in A, k m (x - y)
            ≤ (∫⁻ x in A, ∫⁻ y in H, k m (x - y)) +
                2 * ∫⁻ x in A, ∫⁻ y in {y : E | 0 ≤ ⟪y, ν⟫_ℝ ∧ ⟪y, ν⟫_ℝ ≤ ⟪x, ν⟫_ℝ},
                  k m (x - y) := by gcongr
        _ = (∫⁻ x in A, ∫⁻ y in Hᶜ, k m (x - y)) := by rw [hbal, add_comm]
        _ = (∫⁻ x in A, ∫⁻ y in Hᶜ \ A, k m (x - y)) + ∫⁻ x in A, ∫⁻ y in A, k m (x - y) :=
            hHc_split
    exact ENNReal.le_of_add_le_add_right hAA_lt.ne hineq
  have hk_mono : Monotone k := by
    intro m n hmn z
    dsimp only [k, truncKernel]
    have hε : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact False.elim (h2 (hε.trans h1))
    · exact ENNReal.ofReal_le_ofReal (Real.rpow_nonneg (norm_nonneg z) _)
    · exact le_rfl
  have hk_tendsto (B : Set E) (hB : NullMeasurableSet B volume) (hB_disj : Disjoint A B) :
      Tendsto (fun m ↦ ∫⁻ x in A, ∫⁻ y in B, k m (x - y)) atTop
        (𝓝 (nonlocalInteraction s A B)) := by
    rw [nonlocalInteraction_comm, nonlocalInteraction_def]
    let K_lim : E × E → ℝ≥0∞ := fun p ↦
      (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
    have hK_meas : Measurable K_lim :=
      (continuous_norm.comp
        (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal.inv.pow_const _
    have hprod_eq (m : ℕ) :
        (∫⁻ x in A, ∫⁻ y in B, k m (x - y)) =
          ∫⁻ p : E × E, k m (p.1 - p.2) ∂((volume.restrict A).prod (volume.restrict B)) := by
      rw [lintegral_prod]
      exact ((hk_meas m).comp (measurable_fst.sub measurable_snd)).aemeasurable
    have hlim_eq :
        (∫⁻ y in A, ∫⁻ x in B,
            (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)) =
          ∫⁻ p : E × E, K_lim p ∂((volume.restrict A).prod (volume.restrict B)) := by
      symm
      rw [lintegral_prod]
      · exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by simp [K_lim, norm_sub_rev]
      · exact hK_meas.aemeasurable
    simp_rw [hprod_eq]
    rw [hlim_eq]
    have hae_ne : ∀ᵐ p ∂((volume.restrict A).prod (volume.restrict B)), p.1 ≠ p.2 := by
      have hA_null : (volume.restrict A) Aᶜ = 0 := by
        rw [Measure.restrict_apply₀' hA, compl_inter_self, measure_empty]
      have hB_null : (volume.restrict B) Bᶜ = 0 := by
        rw [Measure.restrict_apply₀' hB, compl_inter_self, measure_empty]
      have hsub : {p : E × E | p.1 = p.2} ⊆ (Aᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bᶜ) := by
        intro p hp
        by_cases h1 : p.1 ∈ A
        · right; exact ⟨mem_univ _, fun h2 ↦ Set.disjoint_left.1 hB_disj h1 (hp ▸ h2)⟩
        · left; exact ⟨h1, mem_univ _⟩
      have hzero : ((volume.restrict A).prod (volume.restrict B)) {p : E × E | p.1 = p.2} = 0 :=
        measure_mono_null hsub (measure_union_null
          (by rw [Measure.prod_prod, hA_null, zero_mul])
          (by rw [Measure.prod_prod, hB_null, mul_zero]))
      exact ae_iff.2 (by simpa [not_not] using hzero)
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun m ↦ ((hk_meas m).comp (measurable_fst.sub measurable_snd)).aemeasurable)
      (ae_of_all _ fun p m n hmn ↦ hk_mono hmn (p.1 - p.2)) ?_
    filter_upwards [hae_ne] with p hp
    have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
    have hm_le : 1 / ((m : ℝ) + 1) ≤ ‖p.1 - p.2‖ :=
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)).trans
        hN.le
    have hkeq :
        (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) =
          ENNReal.ofReal (‖p.1 - p.2‖ ^ (-((Module.finrank ℝ E : ℝ) + s))) := by
      rw [← ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos),
        Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
    simp only [k, truncKernel, K_lim, hkeq, hm_le, ↓reduceIte]
  have h1 := hk_tendsto H hH_meas.nullMeasurableSet
    (Set.disjoint_left.2 fun _ hxA hxH ↦ (hA_sub hxA).1 hxH)
  have h2 := hk_tendsto (Hᶜ \ A) (hH_meas.compl.nullMeasurableSet.diff hA)
    (Set.disjoint_left.2 fun _ hxA hx ↦ hx.2 hxA)
  exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall hk_step)

/-- For `0 < s`, any half-space `{x : E | ⟪x, ν⟫_ℝ < 0}` with `‖ν‖ = 1` satisfies the
`0`-subsolution property on every bounded domain `K`. -/
theorem isFractionalSubsol_halfSpace {s : ℝ} (hs0 : 0 < s)
    {ν : E} (hν : ‖ν‖ = 1) {K : Set E} (hK : Bornology.IsBounded K) :
    IsFractionalSubsol s 0 K {x : E | ⟪x, ν⟫_ℝ < 0} := by
  refine ⟨le_rfl, fun A hA hA_sub ↦ ?_⟩
  let H := {x : E | ⟪x, ν⟫_ℝ < 0}
  let H' := {x : E | ⟪x, -ν⟫_ℝ < 0}
  have hsup := (isFractionalSupersol_halfSpace hs0 (ν := -ν) (by simpa using hν) hK).2 A hA ?_
  · have hH_ae : Hᶜ =ᵐ[volume] H' := by
      have heq : H' = {x : E | 0 < ⟪x, ν⟫_ℝ} := by ext x; simp [H', inner_neg_right]
      rw [heq]; exact (halfSpace_gt_ae_eq_compl_lt hν 0).symm
    have hH'_ae : H'ᶜ \ A =ᵐ[volume] H \ A := by
      filter_upwards [hH_ae] with x hx
      change x ∉ H' ∧ x ∉ A ↔ x ∈ H ∧ x ∉ A
      have hx' : x ∉ H ↔ x ∈ H' := hx
      simp [← hx']
    rwa [nonlocalInteraction_congr_ae s EventuallyEqSet.rfl hH_ae.symm,
      nonlocalInteraction_congr_ae s EventuallyEqSet.rfl hH'_ae] at hsup
  · intro x hxA
    refine ⟨?_, (hA_sub hxA).2⟩
    have hxH : x ∈ H := (hA_sub hxA).1
    simp only [H, mem_compl_iff, mem_ofPred_eq, inner_neg_right, not_lt] at hxH ⊢
    linarith

/-- For `0 < s < 1`, any half-space `{x : E | ⟪x, ν⟫_ℝ < 0}` with `‖ν‖ = 1` is a fractional
`s`-minimizer on every bounded null-measurable domain `K`. -/
theorem isFractionalMinimizerOn_halfSpace {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) {K : Set E} (hK_bdd : Bornology.IsBounded K)
    (hK_null : NullMeasurableSet K volume) :
    IsFractionalMinimizerOn s K {x : E | ⟪x, ν⟫_ℝ < 0} :=
  (isFractionalAlmostMinimalOn_iff_supersol_and_subsol s 0 hK_null).2
    ⟨(measurableSet_halfSpace_lt ν 0).nullMeasurableSet,
      fractionalPerimeter_halfSpace_lt_top hs0 hs1 hν hK_bdd,
      isFractionalSupersol_halfSpace hs0 hν hK_bdd,
      isFractionalSubsol_halfSpace hs0 hν hK_bdd⟩

/-- For `0 < s < 1`, the complementary open half-space `{x : E | 0 < ⟪x, ν⟫_ℝ}` with `‖ν‖ = 1`
is a fractional `s`-minimizer on every bounded null-measurable domain `K`. -/
theorem isFractionalMinimizerOn_halfSpace_gt {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) {K : Set E} (hK_bdd : Bornology.IsBounded K)
    (hK_null : NullMeasurableSet K volume) :
    IsFractionalMinimizerOn s K {x : E | 0 < ⟪x, ν⟫_ℝ} := by
  have heq : {x : E | 0 < ⟪x, ν⟫_ℝ} = {x : E | ⟪x, -ν⟫_ℝ < 0} := by
    ext x; simp [inner_neg_right]
  rw [heq]
  exact isFractionalMinimizerOn_halfSpace hs0 hs1 (by simpa using hν) hK_bdd hK_null

/-- For `0 < s < 1`, any affine half-space `{x : E | ⟪x, ν⟫_ℝ < c}` with `‖ν‖ = 1` is a fractional
`s`-minimizer on every bounded null-measurable domain `K`. -/
theorem isFractionalMinimizerOn_halfSpace_lt_const {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) {K : Set E} (hK_bdd : Bornology.IsBounded K)
    (hK_null : NullMeasurableSet K volume) :
    IsFractionalMinimizerOn s K {x : E | ⟪x, ν⟫_ℝ < c} := by
  have hpre : {x : E | ⟪x, ν⟫_ℝ < c} = (· + (-c • ν)) ⁻¹' {x : E | ⟪x, ν⟫_ℝ < 0} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, inner_add_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hν, one_pow, mul_one, starRingEnd_apply, star_trivial]
    constructor <;> intro h <;> linarith
  have hK' : K = (· + (-c • ν)) ⁻¹' ((· + (c • ν)) ⁻¹' K) := by
    ext x; simp [add_assoc, neg_smul]
  rw [hpre, hK']
  refine (isFractionalMinimizerOn_halfSpace hs0 hs1 hν
    ((isometry_add_right (c • ν)).antilipschitzWith.isBounded_preimage hK_bdd)
    (hK_null.preimage
      (measurePreserving_add_right volume (c • ν)).quasiMeasurePreserving)).preimage_addRight
    (-c • ν)

/-- For `0 < s < 1`, any half-space `{x : E | ⟪x, ν⟫_ℝ < 0}` with `‖ν‖ = 1` is locally
`0`-almost minimal on every ambient domain `Ω ⊆ E`. -/
theorem isFractionalLocallyAlmostMinimal_halfSpace {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) (Ω : Set E) :
    IsFractionalLocallyAlmostMinimal s 0 Ω {x : E | ⟪x, ν⟫_ℝ < 0} :=
  ⟨le_rfl, (measurableSet_halfSpace_lt ν 0).nullMeasurableSet,
    fun _ hK_open hK_bdd _ ↦
      isFractionalMinimizerOn_halfSpace hs0 hs1 hν hK_bdd hK_open.measurableSet.nullMeasurableSet⟩

/-- For `0 < s < 1`, any half-space `{x : E | ⟪x, ν⟫_ℝ < 0}` with `‖ν‖ = 1` is a local
fractional `s`-minimizer. -/
theorem isLocallyFractionalMinimizer_halfSpace {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) :
    IsLocallyFractionalMinimizer s {x : E | ⟪x, ν⟫_ℝ < 0} :=
  isFractionalLocallyAlmostMinimal_halfSpace hs0 hs1 hν Set.univ

/-- For `0 < s < 1`, the complementary open half-space `{x : E | 0 < ⟪x, ν⟫_ℝ}` with `‖ν‖ = 1`
is a local fractional `s`-minimizer. -/
theorem isLocallyFractionalMinimizer_halfSpace_gt {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) :
    IsLocallyFractionalMinimizer s {x : E | 0 < ⟪x, ν⟫_ℝ} := by
  have heq : {x : E | 0 < ⟪x, ν⟫_ℝ} = {x : E | ⟪x, -ν⟫_ℝ < 0} := by
    ext x; simp [inner_neg_right]
  rw [heq]
  exact isLocallyFractionalMinimizer_halfSpace hs0 hs1 (by simpa using hν)

/-- For `0 < s < 1`, any affine half-space `{x : E | ⟪x, ν⟫_ℝ < c}` with `‖ν‖ = 1` is locally
`0`-almost minimal on every ambient domain `Ω ⊆ E`. -/
theorem isFractionalLocallyAlmostMinimal_halfSpace_lt_const {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) (Ω : Set E) :
    IsFractionalLocallyAlmostMinimal s 0 Ω {x : E | ⟪x, ν⟫_ℝ < c} :=
  ⟨le_rfl, (measurableSet_halfSpace_lt ν c).nullMeasurableSet,
    fun _ hK_open hK_bdd _ ↦
      isFractionalMinimizerOn_halfSpace_lt_const hs0 hs1 hν c hK_bdd
        hK_open.measurableSet.nullMeasurableSet⟩

end HalfSpaceMinimizer

/-! ### Two-dimensional horizontal half-planes and vertical strips -/

section HalfPlaneStrip

open WithLp

private lemma halfPlane_eq_halfSpace (c : ℝ) :
    {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < c} =
      {x : WithLp 2 (ℝ × ℝ) | ⟪x, WithLp.toLp 2 (0, 1)⟫_ℝ < c} := by
  ext x; simp [WithLp.prod_inner_apply]

private lemma norm_toLp_zero_one : ‖WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))‖ = 1 := by
  rw [WithLp.prod_norm_eq_of_L2]; norm_num

/-- In `WithLp 2 (ℝ × ℝ)`, every horizontal half-plane `{x | x.2 < c}` is a fractional
`s`-minimizer on every bounded null-measurable domain `K` when `0 < s < 1`. -/
theorem isFractionalMinimizerOn_halfPlane {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (c : ℝ)
    {K : Set (WithLp 2 (ℝ × ℝ))} (hK_bdd : Bornology.IsBounded K)
    (hK_null : NullMeasurableSet K volume) :
    IsFractionalMinimizerOn s K {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < c} := by
  rw [halfPlane_eq_halfSpace]
  exact isFractionalMinimizerOn_halfSpace_lt_const hs0 hs1 norm_toLp_zero_one c hK_bdd hK_null

/-- In `WithLp 2 (ℝ × ℝ)`, every horizontal half-plane `{x | x.2 < c}` is locally `0`-almost
minimal on every domain `Ω` (in particular, on any vertical strip `Ioo a b ×ˢ univ`) when
`0 < s < 1`. -/
theorem isFractionalLocallyAlmostMinimal_halfPlane_strip {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (c : ℝ) (Ω : Set (WithLp 2 (ℝ × ℝ))) :
    IsFractionalLocallyAlmostMinimal s 0 Ω
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < c} := by
  rw [halfPlane_eq_halfSpace]
  exact isFractionalLocallyAlmostMinimal_halfSpace_lt_const hs0 hs1 norm_toLp_zero_one c Ω

/-- On an infinite 2D vertical strip `(a, b) × ℝ` with `a < b` and `0 < s < 1`, the localized
fractional `s`-perimeter of any horizontal half-plane `{x | x.2 < c}` is `⊤` (so
`IsFractionalLocallyAlmostMinimal`, rather than `IsFractionalMinimizerOn`, is the sharp
minimality notion on unbounded cylinders). -/
theorem fractionalPerimeter_halfPlane_strip_eq_top {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (c : ℝ) :
    fractionalPerimeter s {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < c}
      (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ)) = ⊤ := by
  let H : Set (WithLp 2 (ℝ × ℝ)) := {x | (WithLp.ofLp x).2 < 0}
  let Ω : Set (WithLp 2 (ℝ × ℝ)) := WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ)
  have hshift :
      fractionalPerimeter s {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < c} Ω =
        fractionalPerimeter s H Ω := by
    let v : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, -c)
    have hH : {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < c} = (· + v) ⁻¹' H := by
      ext x; simp [H, v]
    have hΩ : Ω = (· + v) ⁻¹' Ω := by ext x; simp [Ω, v]
    conv_lhs => rw [hH, hΩ]
    exact fractionalPerimeter_preimage_addRight s v H Ω
  have htop : nonlocalInteraction s (H ∩ Ω) Hᶜ = ⊤ := by
    rw [nonlocalInteraction_comm, nonlocalInteraction_def]
    let Φ : WithLp 2 (ℝ × ℝ) ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm
    have hΦ : MeasurePreserving Φ volume volume := WithLp.volume_preserving_ofLp ℝ ℝ
    have hdim : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
      rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    have hpre_HΩ : Φ ⁻¹' (Ioo a b ×ˢ Iio 0) = H ∩ Ω := by
      ext x; simp [Φ, H, Ω]; tauto
    have hpre_Hc : Φ ⁻¹' (univ ×ˢ Ici 0) = Hᶜ := by ext x; simp [Φ, H]
    rw [← hpre_HΩ, ← hpre_Hc]
    have hΦ_outer :
        (∫⁻ x in Φ ⁻¹' (Ioo a b ×ˢ Iio 0), ∫⁻ y in Φ ⁻¹' (univ ×ˢ Ici 0),
            (ENNReal.ofReal ‖y - x‖)⁻¹ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) + s)) =
          ∫⁻ x in Ioo a b ×ˢ Iio 0, ∫⁻ y in Φ ⁻¹' (univ ×ˢ Ici 0),
            (ENNReal.ofReal ‖y - Φ.symm x‖)⁻¹ ^
              ((Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) + s) := by
      rw [← hΦ.setLIntegral_comp_preimage_emb Φ.measurableEmbedding _ (Ioo a b ×ˢ Iio 0)]
      refine setLIntegral_congr_fun ((measurableSet_Ioo.prod measurableSet_Iio).preimage
        Φ.measurable) fun x _ ↦ ?_
      simp [Φ]
    rw [hΦ_outer]
    let c₀ : ℝ := 2 * 3 ^ (-(2 + s))
    have hc₀ : 0 < c₀ := by positivity
    have hinner : ∀ x ∈ Ioo a b ×ˢ Iio (-1 : ℝ),
        ENNReal.ofReal c₀ * ENNReal.ofReal ((-x.2) ^ (-s)) ≤
          ∫⁻ y in Φ ⁻¹' (univ ×ˢ Ici 0),
            (ENNReal.ofReal ‖y - Φ.symm x‖)⁻¹ ^
              ((Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) + s) := by
      intro x hx
      have hx2 : x.2 < -1 := hx.2
      have hh0 : 0 < -x.2 := by linarith
      let B : Set (ℝ × ℝ) := Ioo (x.1 - (-x.2)) (x.1 + (-x.2)) ×ˢ Ioo 0 (-x.2)
      have hB_sub : B ⊆ univ ×ˢ Ici 0 := fun y hy ↦ ⟨mem_univ _, hy.2.1.le⟩
      have hpt : ∀ y ∈ B, ENNReal.ofReal ((3 * (-x.2)) ^ (-(2 + s))) ≤
          (ENNReal.ofReal ‖Φ.symm y - Φ.symm x‖)⁻¹ ^
            ((Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) + s) := by
        intro y hy
        have hdx : |x.1 - y.1| ≤ -x.2 :=
          abs_sub_le_iff.2 ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
        have hdy : |x.2 - y.2| ≤ 2 * (-x.2) :=
          abs_sub_le_iff.2 ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
        have hnorm : ‖Φ.symm y - Φ.symm x‖ ≤ 3 * (-x.2) := by
          rw [norm_sub_rev]
          have hcomp : Φ.symm x - Φ.symm y = WithLp.toLp 2 (x.1 - y.1, x.2 - y.2) := rfl
          rw [hcomp, WithLp.prod_norm_eq_of_L2]
          calc
            √(‖x.1 - y.1‖ ^ 2 + ‖x.2 - y.2‖ ^ 2)
                ≤ √((|x.1 - y.1| + |x.2 - y.2|) ^ 2) := by
                  refine Real.sqrt_le_sqrt ?_
                  simp only [Real.norm_eq_abs]
                  nlinarith [abs_nonneg (x.1 - y.1), abs_nonneg (x.2 - y.2)]
            _ = |x.1 - y.1| + |x.2 - y.2| := Real.sqrt_sq (by positivity)
            _ ≤ 3 * (-x.2) := by linarith
        have hpos : 0 < ‖Φ.symm y - Φ.symm x‖ := by
          rw [norm_pos_iff, sub_ne_zero]
          intro h
          have h2 : y.2 = x.2 := congrArg (fun z ↦ (WithLp.ofLp z).2) h
          linarith [hy.2.1]
        rw [hdim, Nat.cast_ofNat, ← ENNReal.ofReal_inv_of_pos hpos,
          ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos), Real.inv_rpow hpos.le,
          ← Real.rpow_neg hpos.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hpos hnorm (by linarith))
      have hB_vol : volume B = ENNReal.ofReal (2 * (-x.2) ^ 2) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
          ← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring
      calc
        ENNReal.ofReal c₀ * ENNReal.ofReal ((-x.2) ^ (-s))
            = ENNReal.ofReal ((3 * (-x.2)) ^ (-(2 + s))) * ENNReal.ofReal (2 * (-x.2) ^ 2) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [Real.mul_rpow (by norm_num) hh0.le]
              have hsq : (-x.2) ^ (-(2 + s)) * (-x.2) ^ 2 = (-x.2) ^ (-s) := by
                rw [← Real.rpow_natCast (-x.2) 2, ← Real.rpow_add hh0]; congr 1; ring
              dsimp [c₀]; rw [← hsq]; ring
        _ = ENNReal.ofReal ((3 * (-x.2)) ^ (-(2 + s))) * volume B := by rw [hB_vol]
        _ = ∫⁻ _ in B, ENNReal.ofReal ((3 * (-x.2)) ^ (-(2 + s))) := (setLIntegral_const B _).symm
        _ ≤ ∫⁻ y in B, (ENNReal.ofReal ‖Φ.symm y - Φ.symm x‖)⁻¹ ^
              ((Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) + s) :=
            setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun y hy ↦ hpt y hy
        _ ≤ ∫⁻ y in univ ×ˢ Ici 0, (ENNReal.ofReal ‖Φ.symm y - Φ.symm x‖)⁻¹ ^
              ((Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) + s) := lintegral_mono_set hB_sub
        _ = ∫⁻ y in Φ ⁻¹' (univ ×ˢ Ici 0), (ENNReal.ofReal ‖y - Φ.symm x‖)⁻¹ ^
              ((Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) + s) := by
            rw [← hΦ.setLIntegral_comp_preimage_emb Φ.measurableEmbedding _ (univ ×ˢ Ici 0)]
            simp [Φ]
    have hdiv : ∫⁻ t in Iio (-1 : ℝ), ENNReal.ofReal ((-t) ^ (-s)) = ⊤ := by
      have hpres := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : (fun u : ℝ ↦ -u) ⁻¹' Iio (-1 : ℝ) = Ioi 1 := by ext u; simp
      rw [← hpres.setLIntegral_comp_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding _
        (Iio (-1 : ℝ)), hpre]
      simp only [neg_neg]
      by_contra hlt
      have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-s)) (Ioi 1) := by
        refine ⟨((measurable_id.pow_const (-s)).aestronglyMeasurable).restrict,
          lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun u hu ↦ ?_))
            (lt_top_iff_ne_top.mpr hlt)⟩
        rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hu.le) _)]
      rw [integrableOn_Ioi_rpow_iff zero_lt_one] at hint; linarith
    have hprod_top :
        ∫⁻ x in Ioo a b ×ˢ Iio (-1 : ℝ), ENNReal.ofReal c₀ * ENNReal.ofReal ((-x.2) ^ (-s)) =
          ⊤ := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
      · simp_rw [lintegral_const_mul _ ((measurable_neg.pow_const (-s)).ennreal_ofReal), hdiv,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₀).ne', setLIntegral_const]
        exact ENNReal.top_mul (by
          rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
      · exact (measurable_const.mul ((measurable_neg.comp measurable_snd).pow_const
          (-s)).ennreal_ofReal).aemeasurable
    refine top_unique (hprod_top.symm.trans_le ?_)
    refine (setLIntegral_mono_ae' (measurableSet_Ioo.prod measurableSet_Iio)
      (ae_of_all _ fun x hx ↦ hinner x hx)).trans ?_
    exact lintegral_mono_set (prod_mono Subset.rfl (Iio_subset_Iio (by norm_num)))
  rw [hshift, fractionalPerimeter_def, htop, _root_.top_add]

end HalfPlaneStrip

end MeasureTheory

end
