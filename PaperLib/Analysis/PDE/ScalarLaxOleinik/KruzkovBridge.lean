module

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovContraction
public import PaperLib.Analysis.NonlinearKineticDecoupling.ShockEntropy
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.CanonicalSol

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Dimensional Kružkov Entropy Solutions, Uniqueness, and Lax–Oleinik Identification

Defines one-dimensional Kružkov entropy solutions `TauCeti.PDE.SatisfiesKruzkovEntropy1DOn` and
`TauCeti.PDE.IsKruzkovEntropySolution1D` on $\mathbb{R}$, bridges them equivalently to
`MeasureTheory.IsKruzkovEntropySolution` on `EuclideanSpace ℝ (Fin 1)` via
`MeasureTheory.euclid1Equiv`, and establishes:

1. Uniqueness of 1D Kružkov entropy solutions for $C^1$ fluxes and $L^\infty$ initial data
   (`TauCeti.PDE.kruzkov1D_uniqueness_ae`).
2. Existence and exact Lax–Oleinik identification for arbitrary strictly convex $C^2$ fluxes
   (`TauCeti.PDE.isKruzkovEntropySolution1D_laxOleinik`,
   `TauCeti.PDE.kruzkovEntropySolution1D_ae_eq_laxOleinik`).
3. Genuine straight-line backward characteristic structure when $x \mapsto f'(u(T, x))$ is
   continuous (`TauCeti.PDE.kruzkovEntropySolution1D_characteristics_of_continuous_fluxDeriv`).

## Main declarations

* `TauCeti.PDE.SatisfiesKruzkovEntropy1DOn`, `TauCeti.PDE.IsKruzkovEntropySolution1D`: 1D
  Kružkov entropy predicates with `@[simp, grind =]` `_iff` lemmas and projections.
* `TauCeti.PDE.isKruzkovEntropySolution1D_const` and
  `TauCeti.PDE.not_isKruzkovEntropySolution1D_timeLinear`: positive and negative witnesses.
* `TauCeti.PDE.isKruzkovEntropySolution1D_iff_euclid1`: equivalence with `EuclideanSpace ℝ (Fin 1)`.
* `TauCeti.PDE.kruzkov1D_uniqueness_ae`: a.e. uniqueness at every $t \ge 0$.
* `TauCeti.PDE.isKruzkovEntropySolution1D_laxOleinik`: `laxOleinikCanonicalSol` is a global 1D
  Kružkov entropy solution for every strictly convex $C^2$ flux and $L^\infty$ datum.
* `TauCeti.PDE.kruzkovEntropySolution1D_ae_eq_laxOleinik`: every 1D Kružkov entropy solution
  agrees a.e. with `laxOleinikCanonicalSol` at every $t \ge 0$.
* `TauCeti.PDE.kruzkovEntropySolution1D_characteristics_of_continuous_fluxDeriv`: pointwise
  identification at $t = T$ and continuous/bijective backward characteristics on $(0, T]$ when
  $x \mapsto f'(u(T, x))$ is continuous.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

/-! ### Section 1: 1D Kružkov Entropy Solution Predicates and Witnesses -/

section Kruzkov1DDefs

/-- Distributional one-dimensional Kružkov entropy inequalities on `D ⊆ ℝ × ℝ` for the scalar
conservation law `∂ₜ u + ∂ₓ(f(u)) = 0`. -/
def SatisfiesKruzkovEntropy1DOn (D : Set (ℝ × ℝ)) (f : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  LocallyIntegrableOn u D volume ∧
    LocallyIntegrableOn (f ∘ u) D volume ∧
    ∀ (k : ℝ) (φ : ℝ × ℝ → ℝ), IsNonnegSmoothCompactTestOn D φ →
      0 ≤ ∫ p in D,
        (|u p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux f k (u p) * deriv (fun w ↦ φ (p.1, w)) p.2)

@[simp, grind =]
lemma satisfiesKruzkovEntropy1DOn_iff {D : Set (ℝ × ℝ)} {f : ℝ → ℝ} {u : ℝ × ℝ → ℝ} :
    SatisfiesKruzkovEntropy1DOn D f u ↔
      LocallyIntegrableOn u D volume ∧
        LocallyIntegrableOn (f ∘ u) D volume ∧
        ∀ (k : ℝ) (φ : ℝ × ℝ → ℝ), IsNonnegSmoothCompactTestOn D φ →
          0 ≤ ∫ p in D,
            (|u p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
              kruzkovFlux f k (u p) * deriv (fun w ↦ φ (p.1, w)) p.2) := Iff.rfl

lemma SatisfiesKruzkovEntropy1DOn.locallyIntegrableOn {D : Set (ℝ × ℝ)} {f : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hu : SatisfiesKruzkovEntropy1DOn D f u) :
    LocallyIntegrableOn u D volume := hu.1

lemma SatisfiesKruzkovEntropy1DOn.locallyIntegrableOn_flux {D : Set (ℝ × ℝ)} {f : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hu : SatisfiesKruzkovEntropy1DOn D f u) :
    LocallyIntegrableOn (f ∘ u) D volume := hu.2.1

lemma SatisfiesKruzkovEntropy1DOn.entropy_ineq {D : Set (ℝ × ℝ)} {f : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : SatisfiesKruzkovEntropy1DOn D f u) (k : ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn D φ) :
    0 ≤ ∫ p in D,
      (|u p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux f k (u p) * deriv (fun w ↦ φ (p.1, w)) p.2) := hu.2.2 k φ hφ

/-- Global Cauchy-problem 1D Kružkov entropy solution predicate on `[0, ∞) × ℝ` for
`∂ₜ u + ∂ₓ(f(u)) = 0` with initial datum `u₀` and `C([0, ∞); L¹_loc(ℝ))` trace continuity. -/
def IsKruzkovEntropySolution1D (f : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) ∧
    (∀ t ≥ 0, LocallyIntegrable (u t) volume) ∧
    u 0 =ᵐ[volume] u₀ ∧
    (∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
      Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
        (𝓝[Ici 0] t₀) (𝓝 0)) ∧
    SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) f (Function.uncurry u)

@[simp, grind =]
lemma isKruzkovEntropySolution1D_iff {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsKruzkovEntropySolution1D f u₀ u ↔
      MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) ∧
        (∀ t ≥ 0, LocallyIntegrable (u t) volume) ∧
        u 0 =ᵐ[volume] u₀ ∧
        (∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
          Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
            (𝓝[Ici 0] t₀) (𝓝 0)) ∧
        SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) f (Function.uncurry u) := Iff.rfl

lemma IsKruzkovEntropySolution1D.memLp_top {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution1D f u₀ u) :
    MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := hu.1

lemma IsKruzkovEntropySolution1D.locallyIntegrable {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution1D f u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    LocallyIntegrable (u t) volume := hu.2.1 t ht

lemma IsKruzkovEntropySolution1D.ae_eq_zero {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution1D f u₀ u) : u 0 =ᵐ[volume] u₀ := hu.2.2.1

lemma IsKruzkovEntropySolution1D.tendsto_l1 {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution1D f u₀ u) {K : Set ℝ} (hK : IsCompact K)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
      (𝓝[Ici 0] t₀) (𝓝 0) := hu.2.2.2.1 K hK t₀ ht₀

lemma IsKruzkovEntropySolution1D.satisfiesKruzkovEntropy1DOn {f : ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u) :
    SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) f (Function.uncurry u) := hu.2.2.2.2

/-- Sign-product identity `Real.sign (u - k) * (f u - f k) = kruzkovFlux f k u`. -/
lemma real_sign_mul_sub_eq_kruzkovFlux (f : ℝ → ℝ) (k u : ℝ) :
    Real.sign (u - k) * (f u - f k) = kruzkovFlux f k u := by
  rw [kruzkovFlux_apply]
  rcases lt_trichotomy u k with hlt | rfl | hgt
  · simp [not_le.mpr hlt, Real.sign_of_neg (sub_neg.mpr hlt)]
  · simp
  · simp [hgt.le, Real.sign_of_pos (sub_pos.mpr hgt)]

private lemma measurable_real_sign : Measurable Real.sign := by
  have heq : Real.sign = fun r : ℝ ↦ if r < 0 then -1 else if 0 < r then 1 else 0 := by
    ext r; rcases lt_trichotomy r 0 with h | rfl | h
    · simp [Real.sign_of_neg h, h]
    · simp
    · simp [Real.sign_of_pos h, not_lt.mpr h.le, h]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private lemma locallyIntegrableOn_clm_comp {α E F : Type*} [MeasurableSpace α]
    [TopologicalSpace α] {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set α} {g : α → E}
    (L : E →L[ℝ] F) (hg : LocallyIntegrableOn g s μ) :
    LocallyIntegrableOn (fun x ↦ L (g x)) s μ := fun x hx ↦ by
  obtain ⟨t, ht, hint⟩ := hg x hx
  exact ⟨t, ht, L.integrable_comp hint⟩

private lemma locallyIntegrableOn_of_memLp_top_open {g : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hg : MemLp g ∞ (volume.restrict D)) :
    LocallyIntegrableOn g D volume := by
  intro p hp
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD p hp
  let K : Set (ℝ × ℝ) := Metric.closedBall p (r / 2)
  have hK_sub : K ⊆ D := (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hK_comp : IsCompact K := isCompact_closedBall p (r / 2)
  have hres : (volume.restrict D).restrict K = volume.restrict K :=
    Measure.restrict_restrict_of_subset hK_sub
  have hmemK : MemLp g ∞ (volume.restrict K) := by
    rw [← hres]
    exact hg.restrict K
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_comp.measure_lt_top⟩
  exact ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p (half_pos hr_pos)),
    hmemK.integrable le_top⟩

/-- Exact equivalence between `IsKruzkovEntropySolution1D` on `ℝ` and
`MeasureTheory.IsKruzkovEntropySolution` on `EuclideanSpace ℝ (Fin 1)` via `euclid1Equiv`. -/
theorem isKruzkovEntropySolution1D_iff_euclid1 {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsKruzkovEntropySolution1D f u₀ u ↔
      IsKruzkovEntropySolution (euclid1Equiv ∘ f) (u₀ ∘ euclid1Equiv.symm)
        (fun t x ↦ u t (euclid1Equiv.symm x)) := by
  let e : ℝ × ℝ ≃ₜ ℝ × EuclideanSpace ℝ (Fin 1) :=
    (Homeomorph.refl ℝ).prodCongr euclid1Equiv.toHomeomorph
  have hmp_e : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod euclid1Equiv.measurePreserving
  have hmp_es : MeasurePreserving e.symm volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod euclid1Equiv.symm.measurePreserving
  have hD_pre : Prod.map id euclid1Equiv.symm ⁻¹' (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) =
      Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext ⟨t, x⟩; simp
  have hD_open : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hD_open' : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isOpen_Ioi.prod isOpen_univ
  have hflux_comp : ∀ s : ℝ, (euclid1Equiv ∘ f) s 0 = f s := fun s ↦ by simp
  constructor
  · intro hu
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hmp_res : MeasurePreserving e.symm
          (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
        have hpre : e.symm ⁻¹' (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) =
            Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 1))) := by
          ext ⟨t, x⟩; simp [e]
        rw [← hpre]
        exact hmp_es.restrict_preimage hD_open.measurableSet
      exact hu.memLp_top.comp_measurePreserving hmp_res
    · intro t ht
      have h := locallyIntegrableOn_comp_homeomorph euclid1Equiv.symm.toHomeomorph
        euclid1Equiv.symm.measurePreserving isOpen_univ isOpen_univ (fun _ _ ↦ trivial)
        (locallyIntegrableOn_univ.mpr (hu.locallyIntegrable ht))
      exact locallyIntegrableOn_univ.mp h
    · exact euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp hu.ae_eq_zero
    · intro K hK t₀ ht₀
      have hK' : IsCompact (euclid1Equiv.symm '' K) := hK.image euclid1Equiv.symm.continuous
      have hpre : euclid1Equiv.symm ⁻¹' (euclid1Equiv.symm '' K) = K :=
        euclid1Equiv.symm.injective.preimage_image K
      have hmpK : MeasurePreserving euclid1Equiv.symm (volume.restrict K)
          (volume.restrict (euclid1Equiv.symm '' K)) := by
        have h0 := euclid1Equiv.symm.measurePreserving.restrict_preimage hK'.measurableSet
        rwa [hpre] at h0
      refine (hu.tendsto_l1 hK' ht₀).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
      have haesm : AEStronglyMeasurable (fun r ↦ u t r - u t₀ r)
          (volume.restrict (euclid1Equiv.symm '' K)) :=
        ((hu.locallyIntegrable ht).sub (hu.locallyIntegrable ht₀)).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self
      exact (eLpNorm_comp_measurePreserving haesm hmpK).symm
    · rw [← hD_pre]
      have hFu : LocallyIntegrableOn ((euclid1Equiv ∘ f) ∘ Function.uncurry u)
          (Ioi (0 : ℝ) ×ˢ univ) volume :=
        locallyIntegrableOn_clm_comp
          euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap
          hu.satisfiesKruzkovEntropy1DOn.locallyIntegrableOn_flux
      refine satisfiesKruzkovEntropyOn_euclid1_of_forall_lax hD_open
        hu.satisfiesKruzkovEntropy1DOn.locallyIntegrableOn hFu fun k ↦ ?_
      have hlu := hu.satisfiesKruzkovEntropy1DOn.locallyIntegrableOn
      have hlf := hu.satisfiesKruzkovEntropy1DOn.locallyIntegrableOn_flux
      refine ⟨by simpa only [Function.comp_def, Pi.sub_apply, Real.norm_eq_abs] using
          (hlu.sub (locallyIntegrableOn_const k)).norm, ?_, fun φ hφ ↦ ?_⟩
      · intro p hp
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD_open p hp
        let K : Set (ℝ × ℝ) := Metric.closedBall p (r / 2)
        have hK_sub : K ⊆ Ioi (0 : ℝ) ×ˢ univ :=
          (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
        have hK_comp : IsCompact K := isCompact_closedBall p (r / 2)
        have hi₁ : IntegrableOn (Function.uncurry u) K volume :=
          hlu.integrableOn_compact_subset hK_sub hK_comp
        have hi₂ : IntegrableOn (f ∘ Function.uncurry u) K volume :=
          hlf.integrableOn_compact_subset hK_sub hK_comp
        have hdom : IntegrableOn (fun q ↦ |f (Function.uncurry u q) - f k|) K volume := by
          change Integrable (fun q ↦ |f (Function.uncurry u q) - f k|) (volume.restrict K)
          simpa [Function.comp_def, Real.norm_eq_abs] using
            (hi₂.sub (integrableOn_const (C := f k) hK_comp.measure_lt_top.ne)).norm
        refine ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p (half_pos hr_pos)),
          hdom.mono' ?_ (Eventually.of_forall fun q ↦ ?_)⟩
        · have hsgn : AEStronglyMeasurable (fun q ↦ Real.sign (Function.uncurry u q - k))
              (volume.restrict K) :=
            (measurable_real_sign.comp_aemeasurable
              (hi₁.aestronglyMeasurable.aemeasurable.sub aemeasurable_const)).aestronglyMeasurable
          have hsub : AEStronglyMeasurable (fun q ↦ (euclid1Equiv ∘ f) (Function.uncurry u q) 0 -
              (euclid1Equiv ∘ f) k 0) (volume.restrict K) := by
            have heq : (fun q ↦ (euclid1Equiv ∘ f) (Function.uncurry u q) 0 -
                (euclid1Equiv ∘ f) k 0) = fun q ↦ f (Function.uncurry u q) - f k :=
              funext fun q ↦ by simp
            rw [heq]
            exact hi₂.aestronglyMeasurable.sub aestronglyMeasurable_const
          exact hsgn.mul hsub
        · dsimp only [Function.comp_def]
          have hfc1 : (euclid1Equiv (f (Function.uncurry u q))).ofLp 0 =
              f (Function.uncurry u q) := by simp
          have hfc2 : (euclid1Equiv (f k)).ofLp 0 = f k := by simp
          rw [Real.norm_eq_abs, hfc1, hfc2, real_sign_mul_sub_eq_kruzkovFlux, kruzkovFlux_apply]
          split_ifs <;> simp [abs_sub_comm]
      · simpa only [hflux_comp, real_sign_mul_sub_eq_kruzkovFlux] using
          hu.satisfiesKruzkovEntropy1DOn.entropy_ineq k hφ
  · intro hu
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hmp_res : MeasurePreserving e
          (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
        have hpre : e ⁻¹' (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 1)))) =
            Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
          ext ⟨t, x⟩; simp [e]
        rw [← hpre]
        exact hmp_e.restrict_preimage hD_open'.measurableSet
      have hcomp := hu.memLp_top.comp_measurePreserving hmp_res
      have heq : (Function.uncurry fun t x ↦ u t (euclid1Equiv.symm x)) ∘ e =
          Function.uncurry u := funext fun ⟨t, x⟩ ↦ by simp [e]
      rwa [heq] at hcomp
    · intro t ht
      have h := locallyIntegrableOn_comp_homeomorph euclid1Equiv.toHomeomorph
        euclid1Equiv.measurePreserving isOpen_univ isOpen_univ (fun _ _ ↦ trivial)
        (locallyIntegrableOn_univ.mpr (hu.locallyIntegrable ht))
      have h' := locallyIntegrableOn_univ.mp h
      have heq : ((fun x ↦ u t (euclid1Equiv.symm x)) ∘ ⇑euclid1Equiv.toHomeomorph) = u t :=
        funext fun x ↦ by simp
      rwa [heq] at h'
    · have h := euclid1Equiv.measurePreserving.quasiMeasurePreserving.ae_eq_comp hu.ae_eq_zero
      simpa [Function.comp_def] using h
    · intro K hK t₀ ht₀
      have hK' : IsCompact (euclid1Equiv '' K) := hK.image euclid1Equiv.continuous
      have hpre : euclid1Equiv ⁻¹' (euclid1Equiv '' K) = K :=
        euclid1Equiv.injective.preimage_image K
      have hmpK : MeasurePreserving euclid1Equiv (volume.restrict K)
          (volume.restrict (euclid1Equiv '' K)) := by
        have h0 := euclid1Equiv.measurePreserving.restrict_preimage hK'.measurableSet
        rwa [hpre] at h0
      refine (hu.tendsto_l1 hK' ht₀).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
      have haesm : AEStronglyMeasurable
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ u t (euclid1Equiv.symm x) -
            u t₀ (euclid1Equiv.symm x)) (volume.restrict (euclid1Equiv '' K)) :=
        ((hu.locallyIntegrable ht).sub (hu.locallyIntegrable ht₀)).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self
      have h := (eLpNorm_comp_measurePreserving (p := 1) haesm hmpK).symm
      simpa [Function.comp_def] using h
    · have hent : SatisfiesKruzkovEntropyOn
          (Prod.map id euclid1Equiv.symm ⁻¹' (Ioi (0 : ℝ) ×ˢ univ)) (euclid1Equiv ∘ f)
          (fun p ↦ Function.uncurry u (p.1, euclid1Equiv.symm p.2)) := by
        rw [hD_pre]
        exact hu.satisfiesKruzkovEntropyOn
      have hlu : LocallyIntegrableOn (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) volume := by
        have h := locallyIntegrableOn_comp_homeomorph e hmp_e hD_open hD_open'
          (fun _ hp ↦ ⟨hp.1, trivial⟩) hu.satisfiesKruzkovEntropyOn.locallyIntegrableOn
        have heq : (Function.uncurry fun t x ↦ u t (euclid1Equiv.symm x)) ∘ e =
            Function.uncurry u := funext fun ⟨t, x⟩ ↦ by simp [e]
        rwa [heq] at h
      have hlf : LocallyIntegrableOn (f ∘ Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) volume := by
        have h := locallyIntegrableOn_clm_comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
          (locallyIntegrableOn_comp_homeomorph e hmp_e hD_open hD_open'
            (fun _ hp ↦ ⟨hp.1, trivial⟩) hu.satisfiesKruzkovEntropyOn.locallyIntegrableOn_flux)
        have heq : (fun p : ℝ × ℝ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
            ((((euclid1Equiv ∘ f) ∘ Function.uncurry fun t x ↦ u t (euclid1Equiv.symm x)) ∘
              ⇑e) p)) = f ∘ Function.uncurry u := funext fun ⟨t, x⟩ ↦ by simp [e]
        rwa [heq] at h
      refine ⟨hlu, hlf, fun k φ hφ ↦ ?_⟩
      have hlax := satisfiesLaxEntropyIneqOn_of_satisfiesKruzkovEntropyOn_euclid1 hD_open hent k
      simpa only [hflux_comp, real_sign_mul_sub_eq_kruzkovFlux] using hlax.entropy_ineq hφ

/-- Positive witness: every constant state `c ∈ ℝ` is a global 1D Kružkov entropy solution. -/
theorem isKruzkovEntropySolution1D_const (f : ℝ → ℝ) (c : ℝ) :
    IsKruzkovEntropySolution1D f (fun _ ↦ c) (fun _ _ ↦ c) :=
  isKruzkovEntropySolution1D_iff_euclid1.mpr (isKruzkovEntropySolution_const (euclid1Equiv ∘ f) c)

/-- Negative witness: the purely temporal profile `(t, x) ↦ t` is NOT a 1D Kružkov entropy
solution for any flux `f` and any initial datum `u₀` (it is unbounded on `(0, ∞) × ℝ`). -/
theorem not_isKruzkovEntropySolution1D_timeLinear (f : ℝ → ℝ) (u₀ : ℝ → ℝ) :
    ¬ IsKruzkovEntropySolution1D f u₀ (fun t _ ↦ t) := by
  intro hu
  have hmem := hu.memLp_top
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)),
      |p.1| ≤ B := ⟨(eLpNorm (Function.uncurry (fun t (_ : ℝ) ↦ t)) ∞
        (volume.restrict (Ioi (0 : ℝ) ×ˢ univ))).toReal, by
    have h1 := ae_le_eLpNormEssSup (f := Function.uncurry (fun t (_ : ℝ) ↦ t))
      (μ := volume.restrict (Ioi (0 : ℝ) ×ˢ univ))
    filter_upwards [h1] with p hp
    have hlt : eLpNorm (Function.uncurry (fun t (_ : ℝ) ↦ t)) ∞
        (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) < ⊤ := hmem.eLpNorm_lt_top
    have h2 : ‖p.1‖ₑ ≤ eLpNorm (Function.uncurry (fun t (_ : ℝ) ↦ t)) ∞
        (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
      rw [eLpNorm_exponent_top]
      · exact hp
      · exact hmem.aestronglyMeasurable
    have h3 := ENNReal.toReal_mono hlt.ne h2
    simpa [Real.norm_eq_abs] using h3⟩
  let S : Set (ℝ × ℝ) := Ioo (max B 0 + 1) (max B 0 + 2) ×ˢ Ioo 0 1
  have hS_sub : S ⊆ Ioi (0 : ℝ) ×ˢ univ := fun p hp ↦ by
    have h1 : max B 0 + 1 < p.1 := hp.1.1
    exact ⟨show 0 < p.1 by linarith [le_max_right B 0], trivial⟩
  have hS_pos : 0 < volume S := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    simp [ENNReal.ofReal_pos]
  have hnull : volume (S ∩ {p : ℝ × ℝ | ¬ |p.1| ≤ B}) = 0 := by
    have h : volume ({p : ℝ × ℝ | ¬ |p.1| ≤ B} ∩ (Ioi (0 : ℝ) ×ˢ univ)) = 0 := by
      have h0 := ae_iff.mp hB
      rwa [Measure.restrict_apply' (isOpen_Ioi.prod isOpen_univ).measurableSet] at h0
    refine measure_mono_null ?_ h
    intro p hp
    exact ⟨hp.2, hS_sub hp.1⟩
  have hS_eq : S ∩ {p : ℝ × ℝ | ¬ |p.1| ≤ B} = S :=
    inter_eq_left.mpr fun p hp ↦ by
      rw [Set.mem_ofPred_eq, not_le]
      have h1 : max B 0 + 1 < p.1 := hp.1.1
      exact lt_of_lt_of_le (by linarith [le_max_left B 0]) (le_abs_self p.1)
  rw [hS_eq] at hnull
  exact hS_pos.ne' hnull

end Kruzkov1DDefs

/-! ### Section 2: Uniqueness, Lax–Oleinik Identification, and Proposition 5.2 Characteristics -/

section IdentificationAndCharacteristics

/-- **1D Kružkov uniqueness**: any two 1D Kružkov entropy solutions for a $C^1$ flux `f` with the
same $L^\infty$ initial datum `u₀` agree a.e. at every time `t ≥ 0`. -/
theorem kruzkov1D_uniqueness_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {u₀ : ℝ → ℝ}
    (hu₀ : MemLp u₀ ∞ volume) {u w : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution1D f u₀ u) (hw : IsKruzkovEntropySolution1D f u₀ w)
    {t : ℝ} (ht : 0 ≤ t) : w t =ᵐ[volume] u t := by
  have hF : ContDiff ℝ 1 (euclid1Equiv ∘ f) := euclid1Equiv.contDiff.comp hf
  have hu₀' : MemLp (u₀ ∘ euclid1Equiv.symm) ∞ volume :=
    hu₀.comp_measurePreserving euclid1Equiv.symm.measurePreserving
  have huniq := kruzkov_uniqueness_ae_proof hF hu₀'
    (isKruzkovEntropySolution1D_iff_euclid1.mp hu)
    (isKruzkovEntropySolution1D_iff_euclid1.mp hw) ht
  have h := euclid1Equiv.measurePreserving.quasiMeasurePreserving.ae_eq_comp huniq
  simpa [Function.comp_def] using h

/-- **Existence / Lax–Oleinik is a 1D Kružkov entropy solution**: for any strictly convex $C^2$
flux `f` and $L^\infty$ initial datum `u₀` with `|u₀ x| ≤ M` a.e. (`0 ≤ M`), the canonical
Lax–Oleinik solution `laxOleinikCanonicalSol f M u₀` is a global 1D Kružkov entropy solution. -/
theorem isKruzkovEntropySolution1D_laxOleinik {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M : ℝ} (hM : 0 ≤ M) {u₀ : ℝ → ℝ}
    (hu₀_loc : LocallyIntegrable u₀ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M) :
    IsKruzkovEntropySolution1D f u₀ (laxOleinikCanonicalSol f M u₀) := by
  let R : ℝ := max M 0 + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let ft := modifiedSuperlinearFlux f R
  have hft2 : ContDiff ℝ 2 ft := contDiff_modifiedSuperlinearFlux hf hR
  have hft1 : ContDiff ℝ 1 ft := hft2.of_le (by norm_num)
  have hft_sc : StrictConvexOn ℝ univ ft := strictConvexOn_modifiedSuperlinearFlux hf hfc hR
  have hft_Top := tendsto_deriv_modifiedSuperlinearFlux_atTop hf hfc hR
  have hft_Bot := tendsto_deriv_modifiedSuperlinearFlux_atBot hf hfc hR
  let L := scalarLegendre ft
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  have hLsc : StrictConvexOn ℝ univ L := strictConvexOn_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  let U₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s
  have hU₀ : LipschitzWith ⟨M, hM⟩ U₀ := lipschitzWith_primitive_of_ae_abs_le hM hu₀_loc hu₀_bd
  obtain ⟨C, hC⟩ := exists_linear_le_scalarLegendre hft1 hft_sc hft_Top hft_Bot ((M : ℝ) + 1)
  have hD_meas : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    (isOpen_Ioi.prod isOpen_univ).measurableSet
  have haesm : AEStronglyMeasurable (Function.uncurry (laxOleinikCanonicalSol f M u₀))
      (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
    refine (measurable_laxOleinikSol hL1 hU₀ hC).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hD_meas] with p hp
    have hp1 : 0 < p.1 := hp.1
    dsimp only [Function.uncurry]
    rw [laxOleinikCanonicalSol_of_pos hp1 p.2]
    simp only [hp1, ↓reduceIte]
    rfl
  have hbd_ae : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ),
      ‖Function.uncurry (laxOleinikCanonicalSol f M u₀) p‖ ≤ M := by
    filter_upwards [ae_restrict_mem hD_meas] with p hp
    simpa [Function.uncurry, Real.norm_eq_abs] using
      abs_laxOleinikCanonicalSol_le hf hfc hM hu₀_loc hu₀_bd hp.1 p.2
  have hmemLp : MemLp (Function.uncurry (laxOleinikCanonicalSol f M u₀)) ∞
      (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := memLp_top_of_bound haesm M hbd_ae
  refine ⟨hmemLp, fun t ht ↦ ?_,
    Eventually.of_forall fun x ↦ laxOleinikCanonicalSol_of_nonpos le_rfl x,
    fun K hK t₀ ht₀ ↦ tendsto_l1_laxOleinikCanonicalSol hf hfc hM hu₀_loc hu₀_bd hK ht₀,
    ?_, ?_, fun k φ hφ ↦ ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | hpos
    · exact hu₀_loc.congr
        (Eventually.of_forall fun x ↦ (laxOleinikCanonicalSol_of_nonpos le_rfl x).symm)
    · have hmono : Monotone (laxOleinikMinArg L U₀ t) :=
        monotone_laxOleinikMinArg hL1.continuous hLsc hU₀ hC hpos
      have hm : Measurable (laxOleinikSol L U₀ t) :=
        (hL1.continuous_deriv le_rfl).measurable.comp
          ((measurable_id.sub hmono.measurable).div_const t)
      have hmem : MemLp (laxOleinikCanonicalSol f M u₀ t) ∞ volume :=
        memLp_top_of_bound (hm.aestronglyMeasurable.congr
          (Eventually.of_forall fun x ↦ (laxOleinikCanonicalSol_of_pos hpos x).symm)) M
          (Eventually.of_forall fun x ↦ by
            simpa [Real.norm_eq_abs] using
              abs_laxOleinikCanonicalSol_le hf hfc hM hu₀_loc hu₀_bd hpos x)
      exact hmem.locallyIntegrable le_top
  · exact locallyIntegrableOn_of_memLp_top_open (isOpen_Ioi.prod isOpen_univ) hmemLp
  · obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    have hmem_f : MemLp (f ∘ Function.uncurry (laxOleinikCanonicalSol f M u₀)) ∞
        (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
      refine memLp_top_of_bound (hf.continuous.comp_aestronglyMeasurable haesm) (max Mf 0) ?_
      filter_upwards [hbd_ae] with p hp
      exact (hMf _ (abs_le.mp (by simpa [Real.norm_eq_abs] using hp))).trans (le_max_left Mf 0)
    exact locallyIntegrableOn_of_memLp_top_open (isOpen_Ioi.prod isOpen_univ) hmem_f
  · -- `kruzkovFlux f k (u p)` and `kruzkovFlux ft k (u p)` differ by a constant `ck`.
    have hent_ft := laxOleinikSol_kruzkov_entropy_ineq hft2 hft_sc hft_Top hft_Bot hU₀ k hφ
    let ck : ℝ := if k ≤ -M then ft k - f k else if M ≤ k then f k - ft k else 0
    have hflux_shift : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        kruzkovFlux f k (Function.uncurry (laxOleinikCanonicalSol f M u₀) p) =
          kruzkovFlux ft k (laxOleinikSol L U₀ p.1 p.2) + ck := fun p hp ↦ by
      have hp1 : 0 < p.1 := hp.1
      have hu_eq : Function.uncurry (laxOleinikCanonicalSol f M u₀) p =
          laxOleinikSol L U₀ p.1 p.2 :=
        laxOleinikCanonicalSol_of_pos hp1 p.2
      rw [hu_eq]
      set u := laxOleinikSol L U₀ p.1 p.2
      have hu_bd : |u| ≤ M := abs_laxOleinikSol_le hL1 hU₀ hC hp1 p.2
      have hu_R : u ∈ Icc (-R) R := by
        have hle := abs_le.mp hu_bd
        exact ⟨by dsimp only [R]; linarith [le_max_left M 0],
          by dsimp only [R]; linarith [le_max_left M 0]⟩
      have hfu : ft u = f u := modifiedSuperlinearFlux_eq_of_mem_Icc hu_R
      dsimp only [ck]
      by_cases hk1 : k ≤ -M
      · have hku : k ≤ u := hk1.trans (abs_le.mp hu_bd).1
        simp [hk1, kruzkovFlux_apply, hku, hfu]
      · by_cases hk2 : M ≤ k
        · have huk : u ≤ k := (abs_le.mp hu_bd).2.trans hk2
          rcases eq_or_lt_of_le huk with rfl | hlt
          · simp [hk1, hk2, kruzkovFlux_apply, hfu]
          · simp [hk1, hk2, kruzkovFlux_apply, not_le.mpr hlt, hfu]
        · push Not at hk1 hk2
          have hkR : k ∈ Icc (-R) R :=
            ⟨by dsimp only [R]; linarith [le_max_left M 0],
             by dsimp only [R]; linarith [le_max_left M 0]⟩
          have hfk : ft k = f k := modifiedSuperlinearFlux_eq_of_mem_Icc hkR
          simp [not_le.mpr hk1, not_le.mpr hk2, kruzkovFlux_apply, hfu, hfk]
    have hφ1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
    have hdx_int : Integrable (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) volume := by
      have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) := by
        have heq : (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) =
            fun p ↦ fderiv ℝ φ p (0, 1) := funext (deriv_snd_eq_fderiv hφ1)
        rw [heq]; fun_prop
      exact hdx_c.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact fun p hp ↦
            Classical.byContradiction fun hnp ↦ hp (by
              dsimp only
              rw [deriv_snd_eq_fderiv hφ1 p, fderiv_eq_zero_of_notMem_tsupport hnp]; simp))
    have hdx_zero : ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        ck * deriv (fun w ↦ φ (p.1, w)) p.2 = 0 := by
      rw [integral_const_mul]
      suffices h : ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), deriv (fun w ↦ φ (p.1, w)) p.2 = 0 by
        rw [h, mul_zero]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        have hnp : p ∉ tsupport φ := fun hm ↦ hp (hφ.isSmoothCompactTestOn.tsupport_subset hm)
        rw [deriv_snd_eq_fderiv hφ1 p, fderiv_eq_zero_of_notMem_tsupport hnp]; simp]
      rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
      have hslice : ∀ t : ℝ, ∫ x : ℝ, deriv (fun w ↦ φ (t, w)) x = 0 := fun t ↦
        integral_deriv_eq_zero_of_hasCompactSupport (hφ1.comp (contDiff_const.prodMk contDiff_id))
          (HasCompactSupport.of_support_subset_isCompact
            (hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact.image continuous_snd)
            fun x hx ↦ ⟨(t, x), subset_tsupport φ hx, rfl⟩)
      simp [hslice]
    have hmain_int : IntegrableOn (fun p : ℝ × ℝ ↦
        |laxOleinikSol L U₀ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux ft k (laxOleinikSol L U₀ p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2)
        (Ioi (0 : ℝ) ×ˢ univ) volume := by
      have hts := hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact
      have hdt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
        have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
            fun p ↦ fderiv ℝ φ p (1, 0) := funext (deriv_fst_eq_fderiv hφ1)
        rw [heq]; fun_prop
      have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) := by
        have heq : (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) =
            fun p ↦ fderiv ℝ φ p (0, 1) := funext (deriv_snd_eq_fderiv hφ1)
        rw [heq]; fun_prop
      obtain ⟨Mdt, hMdt⟩ := hts.exists_bound_of_continuousOn hdt_c.continuousOn
      obtain ⟨Mdx, hMdx⟩ := hts.exists_bound_of_continuousOn hdx_c.continuousOn
      obtain ⟨Mft, hMft⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
        hft1.continuous.continuousOn
      let B : ℝ := (M + |k|) * max Mdt 0 + (max Mft 0 + |ft k|) * max Mdx 0
      refine Integrable.mono'
        (((integrableOn_const (C := B) hts.measure_lt_top.ne).integrable_indicator
          hts.measurableSet).integrableOn) ?_ ?_
      · have hum : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ laxOleinikSol L U₀ p.1 p.2)
            (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
          refine haesm.congr ?_
          filter_upwards [ae_restrict_mem hD_meas] with p hp
          exact laxOleinikCanonicalSol_of_pos hp.1 p.2
        exact (((continuous_abs.comp_aestronglyMeasurable (hum.sub aestronglyMeasurable_const)).mul
          hdt_c.aestronglyMeasurable).add
          (((continuous_kruzkovFlux hft1.continuous k).comp_aestronglyMeasurable hum).mul
            hdx_c.aestronglyMeasurable))
      · filter_upwards [ae_restrict_mem hD_meas] with p hp
        by_cases hpt : p ∈ tsupport φ
        · rw [indicator_of_mem hpt]
          have hub : |laxOleinikSol L U₀ p.1 p.2| ≤ M := abs_laxOleinikSol_le hL1 hU₀ hC hp.1 p.2
          have h1 : |laxOleinikSol L U₀ p.1 p.2 - k| ≤ M + |k| := (abs_sub _ _).trans (by linarith)
          have h2 : |kruzkovFlux ft k (laxOleinikSol L U₀ p.1 p.2)| ≤ max Mft 0 + |ft k| := by
            have habs : |kruzkovFlux ft k (laxOleinikSol L U₀ p.1 p.2)| =
                |ft (laxOleinikSol L U₀ p.1 p.2) - ft k| := by
              rw [kruzkovFlux_apply]; split_ifs <;> simp [abs_sub_comm]
            rw [habs]
            exact (abs_sub _ _).trans (add_le_add
              ((hMft _ (abs_le.mp hub)).trans (le_max_left Mft 0)) le_rfl)
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
            exact mul_le_mul h1 ((hMdt p hpt).trans (le_max_left Mdt 0)) (abs_nonneg _)
              (by positivity)
          · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul h2 ((hMdx p hpt).trans (le_max_left Mdx 0)) (abs_nonneg _)
              (by positivity)
        · rw [indicator_of_notMem hpt]
          have hfd0 := fderiv_eq_zero_of_notMem_tsupport hpt
          have hdt0 : deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := by
            rw [deriv_fst_eq_fderiv hφ1 p, hfd0]; simp
          have hdx0 : deriv (fun w ↦ φ (p.1, w)) p.2 = 0 := by
            rw [deriv_snd_eq_fderiv hφ1 p, hfd0]; simp
          simp [hdt0, hdx0]
    have hcongr : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (|Function.uncurry (laxOleinikCanonicalSol f M u₀) p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux f k (Function.uncurry (laxOleinikCanonicalSol f M u₀) p) *
            deriv (fun w ↦ φ (p.1, w)) p.2) =
        ∫ p in Ioi (0 : ℝ) ×ˢ univ,
          ((|laxOleinikSol L U₀ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            kruzkovFlux ft k (laxOleinikSol L U₀ p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2) +
          ck * deriv (fun w ↦ φ (p.1, w)) p.2) := by
      refine setIntegral_congr_fun hD_meas fun p hp ↦ ?_
      rw [hflux_shift p hp]
      dsimp only [Function.uncurry]
      rw [laxOleinikCanonicalSol_of_pos hp.1 p.2]
      ring
    rw [hcongr, integral_add hmain_int (hdx_int.const_mul ck).integrableOn, hdx_zero, add_zero]
    exact hent_ft

/-- **Lax–Oleinik Identification Theorem**: every 1D Kružkov entropy solution `u` for a strictly
convex $C^2$ flux `f` with $L^\infty$ initial datum `u₀` (`|u₀ x| ≤ M` a.e.) agrees a.e. with the
canonical Lax–Oleinik solution `laxOleinikCanonicalSol f M u₀` at every time `t ≥ 0`. -/
theorem kruzkovEntropySolution1D_ae_eq_laxOleinik {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M : ℝ} (hM : 0 ≤ M) {u₀ : ℝ → ℝ}
    (hu₀ : MemLp u₀ ∞ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {u : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    u t =ᵐ[volume] laxOleinikCanonicalSol f M u₀ t :=
  kruzkov1D_uniqueness_ae (hf.of_le (by norm_num)) hu₀
    (isKruzkovEntropySolution1D_laxOleinik hf hfc hM (hu₀.locallyIntegrable le_top) hu₀_bd) hu ht

/-- **Backward Characteristics under Terminal Flux-Derivative Continuity** (Proposition 5.2
infrastructure): given a 1D Kružkov entropy solution `u` for a strictly convex $C^2$ flux `f` with
$L^\infty$ initial datum `u₀` (`|u₀ x| ≤ M` a.e.), `T > 0`, and continuous `deriv f ∘ u T`,
the canonical Lax–Oleinik solution `uLO := laxOleinikCanonicalSol f M u₀` satisfies:
1. Pointwise equality `uLO T x = u T x` for ALL `x ∈ ℝ`,
2. `u t =ᵐ[volume] uLO t` for every `t ∈ (0, T]`,
3. `laxOleinikCharMap f (u T) T t` is continuous for all `t`, monotone nondecreasing at `t = 0`,
4. For every `t ∈ (0, T]`, `laxOleinikCharMap f (u T) T t` is strictly increasing and bijective
   `ℝ → ℝ`, `uLO t` is continuous on `ℝ`, and `uLO t (laxOleinikCharMap f (u T) T t x) = u T x`
   for all `x ∈ ℝ`. -/
theorem kruzkovEntropySolution1D_characteristics_of_continuous_fluxDeriv {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : StrictConvexOn ℝ univ f) {M : ℝ} (hM : 0 ≤ M) {u₀ : ℝ → ℝ}
    (hu₀ : MemLp u₀ ∞ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {u : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u) {T : ℝ} (hT : 0 < T)
    (hcont : Continuous (fun x ↦ deriv f (u T x))) :
    let uLO := laxOleinikCanonicalSol f M u₀
    (∀ x, uLO T x = u T x) ∧
      (∀ t ∈ Ioc 0 T, u t =ᵐ[volume] uLO t) ∧
      (∀ t, Continuous (laxOleinikCharMap f (u T) T t)) ∧
      Monotone (laxOleinikCharMap f (u T) T 0) ∧
      (∀ t ∈ Ioc 0 T,
        StrictMono (laxOleinikCharMap f (u T) T t) ∧
          Function.Bijective (laxOleinikCharMap f (u T) T t) ∧
          Continuous (uLO t) ∧
          ∀ x, uLO t (laxOleinikCharMap f (u T) T t x) = u T x) := by
  intro uLO
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hsm_f' : StrictMono (deriv f) := strictMono_deriv_of_strictConvexOn hf1 hfc
  let R : ℝ := max M 0 + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let ft := modifiedSuperlinearFlux f R
  have hft2 : ContDiff ℝ 2 ft := contDiff_modifiedSuperlinearFlux hf hR
  have hft1 : ContDiff ℝ 1 ft := hft2.of_le (by norm_num)
  have hft_sc : StrictConvexOn ℝ univ ft := strictConvexOn_modifiedSuperlinearFlux hf hfc hR
  have hft_Top := tendsto_deriv_modifiedSuperlinearFlux_atTop hf hfc hR
  have hft_Bot := tendsto_deriv_modifiedSuperlinearFlux_atBot hf hfc hR
  let L := scalarLegendre ft
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  have hLsc : StrictConvexOn ℝ univ L := strictConvexOn_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  let U₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s
  have hU₀ : LipschitzWith ⟨M, hM⟩ U₀ :=
    lipschitzWith_primitive_of_ae_abs_le hM (hu₀.locallyIntegrable le_top) hu₀_bd
  obtain ⟨C, hC⟩ := exists_linear_le_scalarLegendre hft1 hft_sc hft_Top hft_Bot ((M : ℝ) + 1)
  have hae_t : ∀ t ≥ 0, u t =ᵐ[volume] uLO t := fun t ht ↦
    kruzkovEntropySolution1D_ae_eq_laxOleinik hf hfc hM hu₀ hu₀_bd hu ht
  have hae_T : u T =ᵐ[volume] uLO T := hae_t T hT.le
  -- Step 1: `|u T x| ≤ M` for ALL `x`, hence `u T` is continuous on `ℝ`.
  have huT_bd : ∀ x, |u T x| ≤ M := by
    have hae_in : ∀ᵐ x ∂volume, deriv f (u T x) ∈ Icc (deriv f (-M)) (deriv f M) := by
      filter_upwards [hae_T] with x hx
      have h1 : |uLO T x| ≤ M :=
        abs_laxOleinikCanonicalSol_le hf hfc hM (hu₀.locallyIntegrable le_top) hu₀_bd hT x
      rw [hx]
      exact ⟨hsm_f'.monotone (abs_le.mp h1).1, hsm_f'.monotone (abs_le.mp h1).2⟩
    have hall_in : ∀ x, deriv f (u T x) ∈ Icc (deriv f (-M)) (deriv f M) := by
      intro x
      by_contra hnot
      have hopen : IsOpen ((fun y ↦ deriv f (u T y)) ⁻¹' (Icc (deriv f (-M)) (deriv f M))ᶜ) :=
        isClosed_Icc.isOpen_compl.preimage hcont
      have hpos : 0 < volume ((fun y ↦ deriv f (u T y)) ⁻¹' (Icc (deriv f (-M)) (deriv f M))ᶜ) :=
        hopen.measure_pos volume ⟨x, hnot⟩
      have hnull : volume ((fun y ↦ deriv f (u T y)) ⁻¹' (Icc (deriv f (-M)) (deriv f M))ᶜ) = 0 :=
        ae_iff.mp hae_in
      exact hpos.ne' hnull
    intro x
    have h1 := hall_in x
    exact abs_le.mpr ⟨hsm_f'.le_iff_le.mp h1.1, hsm_f'.le_iff_le.mp h1.2⟩
  have hderiv_eq : ∀ x, deriv ft (u T x) = deriv f (u T x) := fun x ↦ by
    have hmem : u T x ∈ Ioo (-R) R :=
      ⟨by dsimp only [R]; linarith [(abs_le.mp (huT_bd x)).1, le_max_left M 0],
       by dsimp only [R]; linarith [(abs_le.mp (huT_bd x)).2, le_max_left M 0]⟩
    exact deriv_modifiedSuperlinearFlux_eq_of_mem_Icc hf hR ⟨hmem.1.le, hmem.2.le⟩
  have huT_cont : Continuous (u T) := by
    have heq : u T = fun x ↦ scalarFluxDerivInv ft (deriv f (u T x)) := funext fun x ↦ by
      rw [← hderiv_eq x, scalarFluxDerivInv_deriv hft1 hft_sc]
    rw [heq]
    exact (continuous_scalarFluxDerivInv hft1 hft_sc hft_Top hft_Bot).comp hcont
  -- Step 2: Pointwise equality `uLO T x = u T x` for ALL `x` via left-approaching sequences.
  have huLO_eq_T : ∀ x, uLO T x = u T x := by
    intro x
    have hex_left : ∀ m : ℕ, ∃ a ∈ Ioo (x - ((m : ℝ) + 1)⁻¹) x, u T a = uLO T a := fun m ↦ by
      have hne : (Ioo (x - ((m : ℝ) + 1)⁻¹) x ∩ {y | u T y = uLO T y}).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have hpos : 0 < volume (Ioo (x - ((m : ℝ) + 1)⁻¹) x) := by
          rw [Real.volume_Ioo]
          simp [add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) m) zero_lt_one]
        have hsub : Ioo (x - ((m : ℝ) + 1)⁻¹) x ⊆ {y | u T y ≠ uLO T y} := fun y hy heq ↦
          Set.notMem_empty y (hemp ▸ ⟨hy, heq⟩)
        exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae_T))
      obtain ⟨a, ha1, ha2⟩ := hne
      exact ⟨a, ha1, ha2⟩
    choose a ha_mem ha_eq using hex_left
    have ha_lim : Tendsto a atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (ha_mem m).2), neg_sub]
      have h1 : x - a m < ((m : ℝ) + 1)⁻¹ := by linarith [(ha_mem m).1]
      have h2 : ((m : ℝ) + 1)⁻¹ < ε := by
        rw [inv_lt_comm₀ (by positivity) hε]
        exact hN.trans_le (by exact_mod_cast (Nat.le_succ N).trans (Nat.succ_le_succ hm))
      linarith
    have hy_le : ∀ m, laxOleinikMinArg L U₀ T (a m) ≤ laxOleinikMinArg L U₀ T x := fun m ↦
      monotone_laxOleinikMinArg hL1.continuous hLsc hU₀ hC hT (ha_mem m).2.le
    have hy_bdd : ∃ K0 : ℝ, ∀ m, laxOleinikMinArg L U₀ T (a m) ∈ Icc (-K0) K0 := by
      let K0 : ℝ := |x| + 1 + T * (L 0 + C)
      refine ⟨K0, fun m ↦ ?_⟩
      have hrad := (laxOleinikArgmin_compact_nonempty hL1.continuous hU₀ hC hT (a m)).2.2 _
        (laxOleinikMinArg_mem hL1.continuous hU₀ hC hT (a m))
      have ha_bd : |a m| ≤ |x| + 1 := by
        have h1 : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
        exact abs_le.mpr ⟨by linarith [(ha_mem m).1, neg_abs_le x],
          by linarith [(ha_mem m).2, le_abs_self x]⟩
      have htri : |laxOleinikMinArg L U₀ T (a m)| - |a m| ≤
          |a m - laxOleinikMinArg L U₀ T (a m)| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      exact abs_le.mp (by dsimp only [K0]; linarith)
    obtain ⟨K0, hK0⟩ := hy_bdd
    obtain ⟨yL, _, ψ, hψ_mono, hyL_lim⟩ := isCompact_Icc.tendsto_subseq hK0
    have ha_sub : Tendsto (fun k ↦ a (ψ k)) atTop (𝓝 x) := ha_lim.comp hψ_mono.tendsto_atTop
    have hU_cont := continuousOn_laxOleinikValue hL1.continuous hU₀ hC
    have hG_lim : Tendsto (fun k ↦ laxOleinikFunctional L U₀ T (a (ψ k))
        (laxOleinikMinArg L U₀ T (a (ψ k)))) atTop (𝓝 (laxOleinikFunctional L U₀ T x yL)) :=
      (hU₀.continuous.tendsto yL |>.comp hyL_lim).add
        (tendsto_const_nhds.mul ((hL1.continuous.tendsto _).comp
          ((ha_sub.sub hyL_lim).div_const T)))
    have hU_lim : Tendsto (fun k ↦ laxOleinikValue L U₀ T (a (ψ k))) atTop
        (𝓝 (laxOleinikValue L U₀ T x)) := by
      have hmem : (T, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := ⟨hT, trivial⟩
      have hU_at : ContinuousAt (fun q : ℝ × ℝ ↦ laxOleinikValue L U₀ q.1 q.2) (T, x) :=
        hU_cont.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)
      exact hU_at.tendsto.comp ((tendsto_const_nhds (x := T)).prodMk_nhds ha_sub)
    have heq_seq : ∀ k, laxOleinikFunctional L U₀ T (a (ψ k)) (laxOleinikMinArg L U₀ T (a (ψ k))) =
        laxOleinikValue L U₀ T (a (ψ k)) := fun k ↦
      laxOleinikMinArg_mem hL1.continuous hU₀ hC hT (a (ψ k))
    have hyL_mem : yL ∈ laxOleinikArgmin L U₀ T x :=
      tendsto_nhds_unique (by simpa only [heq_seq] using hG_lim) hU_lim
    have hyL_eq : yL = laxOleinikMinArg L U₀ T x :=
      le_antisymm (le_of_tendsto hyL_lim (Eventually.of_forall fun k ↦ hy_le (ψ k)))
        (laxOleinikMinArg_le_of_mem hL1.continuous hU₀ hC hT hyL_mem).1
    have hu_sub_lim : Tendsto (fun k ↦ uLO T (a (ψ k))) atTop (𝓝 (uLO T x)) := by
      have h1 : Tendsto (fun k ↦ deriv L ((a (ψ k) - laxOleinikMinArg L U₀ T (a (ψ k))) / T))
          atTop (𝓝 (deriv L ((x - yL) / T))) :=
        ((hL1.continuous_deriv le_rfl).tendsto _).comp ((ha_sub.sub hyL_lim).div_const T)
      rw [hyL_eq] at h1
      simpa [uLO, laxOleinikCanonicalSol_of_pos hT, laxOleinikSol_apply] using h1
    have huT_sub_lim : Tendsto (fun k ↦ uLO T (a (ψ k))) atTop (𝓝 (u T x)) := by
      have h1 := (huT_cont.tendsto x).comp ha_sub
      exact h1.congr fun k ↦ ha_eq (ψ k)
    exact tendsto_nhds_unique hu_sub_lim huT_sub_lim
  -- Step 3: Apply `laxOleinik_charMap_properties` and `laxOleinikSol_const_along_characteristic`.
  have hchar_eq : ∀ t, laxOleinikCharMap f (u T) T t =
      laxOleinikCharMap ft (laxOleinikSol L U₀ T) T t := fun t ↦ by
    ext x
    rw [laxOleinikCharMap_apply, laxOleinikCharMap_apply, ← hderiv_eq x, ← huLO_eq_T x]
    dsimp only [uLO]
    rw [laxOleinikCanonicalSol_of_pos hT x]
  have hcont_ft : Continuous (fun x ↦ deriv ft (laxOleinikSol L U₀ T x)) := by
    have heq : (fun x ↦ deriv ft (laxOleinikSol L U₀ T x)) = fun x ↦ deriv f (u T x) :=
      funext fun x ↦ by
        rw [← laxOleinikCanonicalSol_of_pos hT x]
        change deriv ft (uLO T x) = deriv f (u T x)
        rw [huLO_eq_T x, hderiv_eq x]
    exact heq ▸ hcont
  obtain ⟨_, hξ_cont, hξ_mono0, hξ_Ioc⟩ :=
    laxOleinik_charMap_properties hft1 hft_sc hft_Top hft_Bot hU₀ hT hcont_ft
  refine ⟨huLO_eq_T, fun t ht ↦ hae_t t ht.1.le, fun t ↦ hchar_eq t ▸ hξ_cont t,
    hchar_eq 0 ▸ hξ_mono0, fun t ht ↦ ?_⟩
  obtain ⟨hsm, hbij, hct⟩ := hξ_Ioc t ht
  have huLO_t_eq : uLO t = laxOleinikSol L U₀ t :=
    funext fun z ↦ laxOleinikCanonicalSol_of_pos ht.1 z
  refine ⟨hchar_eq t ▸ hsm, hchar_eq t ▸ hbij, huLO_t_eq ▸ hct, fun x ↦ ?_⟩
  rw [hchar_eq t, huLO_t_eq,
    laxOleinikSol_const_along_characteristic hft1 hft_sc hft_Top hft_Bot hU₀ ht.1 ht.2 x,
    ← laxOleinikCanonicalSol_of_pos hT x]
  exact huLO_eq_T x

end IdentificationAndCharacteristics

end TauCeti.PDE
