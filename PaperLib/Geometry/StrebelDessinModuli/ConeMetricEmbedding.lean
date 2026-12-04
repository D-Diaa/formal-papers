module

public import PaperLib.Geometry.StrebelDessinModuli.ConeMetricCompact

import Mathlib.Topology.Sequences

/-!
# Topological Embedding and Homeomorphism for Song–Cheng–Li–Xu Cone Spherical Metrics

Constructs the continuous inverse
`strebelModuliInv : FourThreePiModuli → StrebelFourSimpleZeroModuli` of `strebelModuliMap` by
factoring through the injective Gaussian-rational density restriction
`FourThreePiConeMetric → (ℚ × ℚ → ℝ)` and applying `tendsto_ofQuadDiff_of_tendsto_rat`. Deduces
the homeomorphism `strebelModuliHomeomorph : StrebelFourSimpleZeroModuli ≃ₜ FourThreePiModuli`,
the topological embedding `isEmbedding_strebelModuliMap`, and the complete proof in Lean with
standard axioms
`song_cheng_li_xu_cone_spherical_embedding_proof`.

## Main declarations

* `strebelModuliInv`: canonical inverse `FourThreePiModuli → StrebelFourSimpleZeroModuli`.
* `continuous_strebelModuliInv`: continuity of `strebelModuliInv`.
* `strebelModuliHomeomorph`: homeomorphism `StrebelFourSimpleZeroModuli ≃ₜ FourThreePiModuli`.
* `isEmbedding_strebelModuliMap`: `IsEmbedding strebelModuliMap`.
* `song_cheng_li_xu_cone_spherical_embedding_proof`: pure-proof under standard Lean axioms of the
  Song–Cheng–Li–Xu theorem.
-/

public noncomputable section

open Complex Filter Function OnePoint Set Topology

namespace TauCeti.RiemannSurface

open PaperLib.Geometry.StrebelDessinModuli

/-! ### 1. The Inverse Moduli Map `strebelModuliInv` -/

/-- Canonical inverse moduli map `FourThreePiModuli → StrebelFourSimpleZeroModuli`, descending from
`StrebelFourSimpleZeroModuli.ofQuadDiff ∘ strebelOfConeMetric`. -/
@[expose] def strebelModuliInv : FourThreePiModuli → StrebelFourSimpleZeroModuli :=
  Quotient.lift
    (fun g : FourThreePiConeMetric ↦
      StrebelFourSimpleZeroModuli.ofQuadDiff (strebelOfConeMetric g))
    (fun g₁ g₂ ⟨A, hA⟩ ↦ by
      rw [StrebelFourSimpleZeroModuli.ofQuadDiff_eq_iff]
      have hg₂ : g₂ = g₁.pullback A :=
        Subtype.ext (hA.trans (FourThreePiConeMetric.val_pullback g₁ A).symm)
      rw [hg₂]
      exact ⟨A, strebelOfConeMetric_pullback g₁ A⟩)

/-- Evaluation of `strebelModuliInv` on `FourThreePiModuli.mk g`. -/
@[simp] theorem strebelModuliInv_mk (g : FourThreePiConeMetric) :
    strebelModuliInv (FourThreePiModuli.mk g) =
      StrebelFourSimpleZeroModuli.ofQuadDiff (strebelOfConeMetric g) := rfl

/-- Left-inverse identity `strebelModuliInv (strebelModuliMap m) = m`. -/
@[simp] theorem strebelModuliInv_strebelModuliMap (m : StrebelFourSimpleZeroModuli) :
    strebelModuliInv (strebelModuliMap m) = m := by
  obtain ⟨q, rfl⟩ := StrebelFourSimpleZeroModuli.surjective_ofQuadDiff m
  rw [strebelModuliMap_ofQuadDiff, strebelModuliInv_mk, strebelOfConeMetric_strebelConeMetric]

/-- Right-inverse identity `strebelModuliMap (strebelModuliInv x) = x`. -/
@[simp] theorem strebelModuliMap_strebelModuliInv (x : FourThreePiModuli) :
    strebelModuliMap (strebelModuliInv x) = x := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep x
  change strebelModuliMap (strebelModuliInv (FourThreePiModuli.mk g)) = FourThreePiModuli.mk g
  rw [strebelModuliInv_mk, strebelModuliMap_ofQuadDiff, strebelConeMetric_strebelOfConeMetric]

/-! ### 2. Continuity of `FourThreePiConeMetric` Densities and Rational Restriction -/

private lemma continuous_density_fourThreePi (g : FourThreePiConeMetric) :
    Continuous g.1.density := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : (z : OnePoint ℂ) ∈ g.1.divisor.support
  · obtain ⟨S, _, hdiv⟩ := g.2
    have hzS : (z : OnePoint ℂ) ∈ S := by
      rwa [hdiv, support_fourThreePiDivisor] at hz
    have hwt : g.1.divisor (z : OnePoint ℂ) = 1 / 2 := by
      rw [hdiv, fourThreePiDivisor_apply_of_mem hzS]
    obtain ⟨c, _, hasym⟩ := g.1.asymptotic_coe z
    rw [hwt] at hasym
    have hnorm0 : Tendsto (fun w : ℂ ↦ ‖w - z‖) (𝓝[≠] z) (𝓝 0) := by
      have h1 : Tendsto (fun w : ℂ ↦ ‖w - z‖) (𝓝 z) (𝓝 ‖z - z‖) :=
        ((continuous_id.sub continuous_const).norm).continuousAt.tendsto
      simpa using h1.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
    have hprod : Tendsto (fun w : ℂ ↦ ‖w - z‖ * (‖w - z‖ ^ (-(2 * (1 / 2 : ℝ))) * g.1.density w))
        (𝓝[≠] z) (𝓝 (0 * c)) := hnorm0.mul hasym
    have hd_ne : Tendsto g.1.density (𝓝[≠] z) (𝓝 (g.1.density z)) := by
      rw [g.1.density_eq_zero z hz]
      have hprod0 : Tendsto (fun w : ℂ ↦ ‖w - z‖ * (‖w - z‖ ^ (-(2 * (1 / 2 : ℝ))) * g.1.density w))
          (𝓝[≠] z) (𝓝 0) := by simpa only [zero_mul] using hprod
      refine hprod0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hnpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
      have hexp : -(2 * (1 / 2 : ℝ)) = (-1 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul]
    rw [ContinuousAt, ← nhdsNE_sup_pure z]
    exact hd_ne.sup (tendsto_pure_nhds g.1.density z)
  · have hopen : IsOpen (((↑) : ℂ → OnePoint ℂ) ⁻¹'
        (g.1.divisor.support : Set (OnePoint ℂ))ᶜ) :=
      g.1.divisor.support.finite_toSet.isClosed.isOpen_compl.preimage OnePoint.continuous_coe
    have hpos_ev : ∀ᶠ w in 𝓝 z, 0 < g.1.density w :=
      Filter.mem_of_superset (hopen.mem_nhds hz) fun w hw ↦ g.1.density_pos w hw
    exact (Real.continuous_exp.continuousAt.comp
      (g.1.smooth_log_density z hz).continuousAt).congr
      (hpos_ev.mono fun _ hw ↦ Real.exp_log hw)

private def ratRestrict (g : FourThreePiConeMetric) : ℚ × ℚ → ℝ :=
  fun p ↦ g.1.density ((p.1 : ℂ) + (p.2 : ℂ) * I) /
    roundSphereDensity ((p.1 : ℂ) + (p.2 : ℂ) * I)

private lemma continuous_ratRestrict : Continuous ratRestrict := by
  refine continuous_pi fun p ↦ ?_
  have h1 : Continuous (fun g : ConeSphericalMetric ↦
      fun z : ℂ ↦ g.density z / roundSphereDensity z) := continuous_induced_dom
  exact (continuous_apply ((p.1 : ℂ) + (p.2 : ℂ) * I)).comp (h1.comp continuous_subtype_val)

private lemma injective_ratRestrict : Function.Injective ratRestrict := by
  classical
  intro g₁ g₂ h
  have hrat_eq : ∀ p : ℚ × ℚ,
      g₁.1.density ((p.1 : ℂ) + (p.2 : ℂ) * I) = g₂.1.density ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    intro p
    have hp := congrFun h p
    simp only [ratRestrict] at hp
    have hrs : roundSphereDensity ((p.1 : ℂ) + (p.2 : ℂ) * I) ≠ 0 :=
      (roundSphereDensity_pos _).ne'
    have hmul := congrArg (· * roundSphereDensity ((p.1 : ℂ) + (p.2 : ℂ) * I)) hp
    simpa only [div_mul_cancel₀ _ hrs] using hmul
  have hdens : g₁.1.density = g₂.1.density :=
    (continuous_density_fourThreePi g₁).ext_on
      PaperLib.Geometry.StrebelDessinModuli.dense_gaussRat
      (continuous_density_fourThreePi g₂) (by rintro _ ⟨p, rfl⟩; exact hrat_eq p)
  obtain ⟨S₁, hS₁_card, hdiv₁⟩ := g₁.2
  obtain ⟨S₂, hS₂_card, hdiv₂⟩ := g₂.2
  have hcoe_iff : ∀ z : ℂ, (z : OnePoint ℂ) ∈ S₁ ↔ (z : OnePoint ℂ) ∈ S₂ := fun z ↦ by
    have h1 : (z : OnePoint ℂ) ∈ S₁ ↔ g₁.1.density z = 0 := by
      constructor
      · intro hz
        exact g₁.1.density_eq_zero z (by rwa [hdiv₁, support_fourThreePiDivisor])
      · intro h0
        by_contra hnot
        have hpos := g₁.1.density_pos z (by rwa [hdiv₁, support_fourThreePiDivisor])
        linarith
    have h2 : (z : OnePoint ℂ) ∈ S₂ ↔ g₂.1.density z = 0 := by
      constructor
      · intro hz
        exact g₂.1.density_eq_zero z (by rwa [hdiv₂, support_fourThreePiDivisor])
      · intro h0
        by_contra hnot
        have hpos := g₂.1.density_pos z (by rwa [hdiv₂, support_fourThreePiDivisor])
        linarith
    rw [h1, h2, hdens]
  have herase_eq : S₁.erase ∞ = S₂.erase ∞ := by
    ext x
    cases x with
    | infty => simp
    | coe z => simp [OnePoint.coe_ne_infty, hcoe_iff z]
  have hinf_iff : (∞ : OnePoint ℂ) ∈ S₁ ↔ (∞ : OnePoint ℂ) ∈ S₂ := by
    have h1 : S₁.card = (S₁.erase ∞).card + if (∞ : OnePoint ℂ) ∈ S₁ then 1 else 0 := by
      by_cases h : (∞ : OnePoint ℂ) ∈ S₁
      · simp only [h, ↓reduceIte]; rw [Finset.card_erase_add_one h]
      · simp only [h, ↓reduceIte, Finset.erase_eq_of_notMem h, add_zero]
    have h2 : S₂.card = (S₂.erase ∞).card + if (∞ : OnePoint ℂ) ∈ S₂ then 1 else 0 := by
      by_cases h : (∞ : OnePoint ℂ) ∈ S₂
      · simp only [h, ↓reduceIte]; rw [Finset.card_erase_add_one h]
      · simp only [h, ↓reduceIte, Finset.erase_eq_of_notMem h, add_zero]
    rw [hS₁_card, herase_eq] at h1
    rw [hS₂_card] at h2
    by_cases h₁ : (∞ : OnePoint ℂ) ∈ S₁ <;> by_cases h₂ : (∞ : OnePoint ℂ) ∈ S₂
    · simp [h₁, h₂]
    · simp only [h₁, h₂, ↓reduceIte, add_zero] at h1 h2; omega
    · simp only [h₁, h₂, ↓reduceIte, add_zero] at h1 h2; omega
    · simp [h₁, h₂]
  have hSeq : S₁ = S₂ := by
    ext x
    cases x with
    | infty => exact hinf_iff
    | coe z => exact hcoe_iff z
  exact Subtype.ext (ConeSphericalMetric.ext hdens (by rw [hdiv₁, hdiv₂, hSeq]))

/-! ### 3. Continuity of `strebelModuliInv`, Homeomorphism, and Main Theorem -/

/-- Continuity of the inverse moduli map `strebelModuliInv`. -/
theorem continuous_strebelModuliInv : Continuous strebelModuliInv := by
  refine continuous_quot_lift _ ?_
  let F : Set.range ratRestrict → StrebelFourSimpleZeroModuli := fun y ↦
    StrebelFourSimpleZeroModuli.ofQuadDiff (strebelOfConeMetric y.2.choose)
  have hfactor : (fun g : FourThreePiConeMetric ↦
      StrebelFourSimpleZeroModuli.ofQuadDiff (strebelOfConeMetric g)) =
      F ∘ Set.rangeFactorization ratRestrict := by
    funext g
    have hchoose : (Set.rangeFactorization ratRestrict g).2.choose = g :=
      injective_ratRestrict (Set.rangeFactorization ratRestrict g).2.choose_spec
    exact congrArg (fun x ↦ StrebelFourSimpleZeroModuli.ofQuadDiff (strebelOfConeMetric x))
      hchoose.symm
  rw [hfactor]
  have hF_cont : Continuous F := by
    refine SeqContinuous.continuous fun ySeq yStar hyLim ↦ ?_
    let gSeq : ℕ → FourThreePiConeMetric := fun n ↦ (ySeq n).2.choose
    let gStar : FourThreePiConeMetric := yStar.2.choose
    have hrat_lim : ∀ a b : ℚ,
        Tendsto (fun n ↦ (gSeq n).1.density ((a : ℂ) + (b : ℂ) * I))
          atTop (𝓝 (gStar.1.density ((a : ℂ) + (b : ℂ) * I))) := by
      intro a b
      have hv : Tendsto (fun n ↦ (ySeq n).1 (a, b)) atTop (𝓝 (yStar.1 (a, b))) :=
        (continuous_apply (a, b)).continuousAt.tendsto.comp
          (continuous_subtype_val.continuousAt.tendsto.comp hyLim)
      have h1 : ∀ n, (ySeq n).1 (a, b) = ratRestrict (gSeq n) (a, b) := fun n ↦
        congrFun (ySeq n).2.choose_spec.symm (a, b)
      have h2 : yStar.1 (a, b) = ratRestrict gStar (a, b) :=
        congrFun yStar.2.choose_spec.symm (a, b)
      rw [h2] at hv
      simp only [h1, ratRestrict] at hv
      have hrs : roundSphereDensity ((a : ℂ) + (b : ℂ) * I) ≠ 0 :=
        (roundSphereDensity_pos _).ne'
      have hmul := hv.mul_const (roundSphereDensity ((a : ℂ) + (b : ℂ) * I))
      simpa only [div_mul_cancel₀ _ hrs] using hmul
    exact tendsto_ofQuadDiff_of_tendsto_rat gSeq gStar hrat_lim
  exact hF_cont.comp continuous_ratRestrict.rangeFactorization

/-- Homeomorphism between the moduli space `StrebelFourSimpleZeroModuli` of unit-residue
four-simple-zero Strebel differentials and the moduli space `FourThreePiModuli` of
`(3π, 3π, 3π, 3π)` cone spherical metrics. -/
@[expose] def strebelModuliHomeomorph : StrebelFourSimpleZeroModuli ≃ₜ FourThreePiModuli where
  toFun := strebelModuliMap
  invFun := strebelModuliInv
  left_inv := strebelModuliInv_strebelModuliMap
  right_inv := strebelModuliMap_strebelModuliInv
  continuous_toFun := continuous_strebelModuliMap
  continuous_invFun := continuous_strebelModuliInv

/-- Forward evaluation of `strebelModuliHomeomorph`. -/
@[simp] theorem strebelModuliHomeomorph_apply (m : StrebelFourSimpleZeroModuli) :
    strebelModuliHomeomorph m = strebelModuliMap m := rfl

/-- Inverse evaluation of `strebelModuliHomeomorph`. -/
@[simp] theorem strebelModuliHomeomorph_symm_apply (x : FourThreePiModuli) :
    strebelModuliHomeomorph.symm x = strebelModuliInv x := rfl

/-- `strebelModuliMap` is a topological embedding (in fact a homeomorphism). -/
theorem isEmbedding_strebelModuliMap : IsEmbedding strebelModuliMap :=
  strebelModuliHomeomorph.isEmbedding

/-- Pure-proof under standard Lean axioms of the Song–Cheng–Li–Xu cone spherical metric embedding
theorem. -/
theorem song_cheng_li_xu_cone_spherical_embedding_proof :
    ∃ (metricOf : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q} →
        FourThreePiConeMetric)
      (moduliMap : StrebelFourSimpleZeroModuli → FourThreePiModuli),
      (∀ q, (metricOf q).1.divisor = strebelConeDivisorOf q.1) ∧
      (∀ q, moduliMap (StrebelFourSimpleZeroModuli.ofQuadDiff q) =
        FourThreePiModuli.mk (metricOf q)) ∧
      IsEmbedding moduliMap :=
  ⟨strebelConeMetric, strebelModuliMap, fun q ↦ strebelConeMetric_divisor q,
    fun q ↦ strebelModuliMap_ofQuadDiff q, isEmbedding_strebelModuliMap⟩

end TauCeti.RiemannSurface
