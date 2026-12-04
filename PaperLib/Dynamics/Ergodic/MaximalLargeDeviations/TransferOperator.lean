module

public import PaperLib.Dynamics.Billiard.CorrelationDecay.BernoulliShift
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Transfer (Perron–Frobenius) Operators for Measure-Preserving Systems

This module develops under standard Lean axioms the $L^1$ duality theory of transfer
(Perron–Frobenius) operators `PaperLib.MeasureTheory.IsTransferOperator` for measure-preserving
systems $(X, \mathcal{B}, \mu, f)$.

## Main definitions

- `PaperLib.MeasureTheory.IsTransferOperator`: $L^1$–$L^\infty$ duality predicate for transfer
  operators.
- `PaperLib.MeasureTheory.transferOperator`: canonical Radon–Nikodym realization.
- `PaperLib.MeasureTheory.uniformFin2Measure`: uniform probability measure on `Fin 2`.

## Main results

- `PaperLib.MeasureTheory.IsTransferOperator.ae_eq_of_isTransferOperator`,
  `PaperLib.MeasureTheory.isTransferOperator_transferOperator`: existence and $\mu$-a.e. uniqueness.
- `PaperLib.MeasureTheory.IsTransferOperator.comp_ae_eq_condExp`,
  `PaperLib.MeasureTheory.IsTransferOperator.iterate_comp_ae_eq_condExp`: identification of
  $(P^n \varphi) \circ f^n$ with $\mu[\varphi \mid f^{-n}\mathcal{B}]$.
- `PaperLib.MeasureTheory.IsTransferOperator.integral_abs_le`,
  `PaperLib.MeasureTheory.IsTransferOperator.eLpNorm_top_le`,
  `PaperLib.MeasureTheory.IsTransferOperator.integral_abs_pow_le_eLpNorm_top_mul_l1`,
  `PaperLib.MeasureTheory.IsTransferOperator.memLp_iterate`: $L^1$, $L^\infty$, and $L^p$
  contraction bounds.
- `PaperLib.MeasureTheory.IsTransferOperator.condExp_invariants_ae_eq_zero_of_tendsto_l1`,
  `PaperLib.MeasureTheory.IsTransferOperator.ae_tendsto_birkhoffAverage_zero_of_tendsto_l1`,
  `PaperLib.MeasureTheory.IsTransferOperator.ae_tendsto_birkhoffAverage_zero_of_tendsto_lp`:
  invariant collapse and Birkhoff almost-everywhere convergence to $0$ without ergodicity.

## References

- V. Baladi, *Positive Transfer Operators and Decay of Correlations*, World Scientific, 2000,
  doi:10.1142/3657.
- A. Lasota and J. A. Yorke, *On the existence of invariant measures for piecewise monotonic
  transformations*, Trans. Amer. Math. Soc. **186** (1973), 481–488.
- P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics **79**,
  Springer, 1982, doi:10.1007/978-1-4612-5775-2.
-/

public section

open Filter Function Set _root_.MeasureTheory
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory

section DefinitionAndBasicAPI

variable {X : Type*} [m₀ : MeasurableSpace X] {f : X → X} {μ : Measure X}
  {P P₁ P₂ : (X → ℝ) → (X → ℝ)} {φ φ₁ φ₂ ψ g : X → ℝ}

/-- An operator $P : (X \to \mathbb{R}) \to (X \to \mathbb{R})$ is a transfer (Perron–Frobenius)
operator for $(f, \mu)$ if it maps $\mu$-integrable observables to $\mu$-integrable observables and
satisfies the $L^\infty$–$L^1$ duality identity
$\int g(x) (P\varphi)(x)\,d\mu(x) = \int g(f(x)) \varphi(x)\,d\mu(x)$ for all $g \in L^\infty(\mu)$
and $\varphi \in L^1(\mu)$. -/
def IsTransferOperator (f : X → X) (μ : Measure X) (P : (X → ℝ) → (X → ℝ)) : Prop :=
  ∀ φ : X → ℝ, Integrable φ μ →
    Integrable (P φ) μ ∧
      ∀ g : X → ℝ, MemLp g ∞ μ → ∫ x, g x * P φ x ∂μ = ∫ x, g (f x) * φ x ∂μ

/-- Definitional equivalence for `PaperLib.MeasureTheory.IsTransferOperator`. -/
lemma isTransferOperator_def (f : X → X) (μ : Measure X) (P : (X → ℝ) → (X → ℝ)) :
    IsTransferOperator f μ P ↔
      ∀ φ : X → ℝ, Integrable φ μ →
        Integrable (P φ) μ ∧
          ∀ g : X → ℝ, MemLp g ∞ μ → ∫ x, g x * P φ x ∂μ = ∫ x, g (f x) * φ x ∂μ := by
  rfl

/-- Characterization of `PaperLib.MeasureTheory.IsTransferOperator` splitting integrability
preservation and $L^\infty$–$L^1$ duality. -/
lemma isTransferOperator_iff {f : X → X} {μ : Measure X} {P : (X → ℝ) → (X → ℝ)} :
    IsTransferOperator f μ P ↔
      (∀ φ : X → ℝ, Integrable φ μ → Integrable (P φ) μ) ∧
        ∀ φ g : X → ℝ, Integrable φ μ → MemLp g ∞ μ →
          ∫ x, g x * P φ x ∂μ = ∫ x, g (f x) * φ x ∂μ := by
  exact ⟨fun h ↦ ⟨fun φ hφ ↦ (h φ hφ).1, fun φ g hφ hg ↦ (h φ hφ).2 g hg⟩,
    fun ⟨h1, h2⟩ φ hφ ↦ ⟨h1 φ hφ, fun g hg ↦ h2 φ g hφ hg⟩⟩

/-- A transfer operator preserves $\mu$-integrability. -/
lemma IsTransferOperator.integrable (hP : IsTransferOperator f μ P) (hφ : Integrable φ μ) :
    Integrable (P φ) μ := by
  exact (hP φ hφ).1

/-- Duality identity for a transfer operator against any $L^\infty$ test function. -/
lemma IsTransferOperator.integral_mul (hP : IsTransferOperator f μ P) (hφ : Integrable φ μ)
    (hg : MemLp g ∞ μ) :
    ∫ x, g x * P φ x ∂μ = ∫ x, g (f x) * φ x ∂μ := by
  exact (hP φ hφ).2 g hg

/-- A transfer operator preserves total integrals of $\mu$-integrable functions. -/
lemma IsTransferOperator.integral_eq (hP : IsTransferOperator f μ P) (hφ : Integrable φ μ) :
    ∫ x, P φ x ∂μ = ∫ x, φ x ∂μ := by
  simpa only [one_mul] using hP.integral_mul hφ (memLp_top_const (1 : ℝ))

/-- Set-integral duality for a transfer operator on measurable sets. -/
lemma IsTransferOperator.integral_set (hP : IsTransferOperator f μ P) (hf : Measurable f)
    (hφ : Integrable φ μ) {s : Set X} (hs : MeasurableSet s) :
    ∫ x in s, P φ x ∂μ = ∫ x in f ⁻¹' s, φ x ∂μ := by
  have hind : MemLp (s.indicator (1 : X → ℝ)) ∞ μ :=
    (memLp_top_const (1 : ℝ)).indicator hs.nullMeasurableSet
  have hmul := hP.integral_mul hφ hind
  have hlhs : (fun x ↦ s.indicator (1 : X → ℝ) x * P φ x) = s.indicator (P φ) := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  have hrhs : (fun x ↦ s.indicator (1 : X → ℝ) (f x) * φ x) = (f ⁻¹' s).indicator φ := by
    ext x; by_cases hx : f x ∈ s <;> simp [hx]
  rw [hlhs, hrhs, integral_indicator hs, integral_indicator (hf hs)] at hmul
  exact hmul

private lemma ae_nonpos_of_setIntegral_eq_zero {d : X → ℝ} (hd_meas : Measurable d)
    (hd_int : Integrable d μ)
    (hset : ∀ s : Set X, MeasurableSet s → ∫ x in s, d x ∂μ = 0) :
    ∀ᵐ x ∂μ, d x ≤ 0 := by
  let s : Set X := {x | 0 < d x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hd_meas
  have hnonneg : 0 ≤ᵐ[μ.restrict s] d := (ae_restrict_mem hs).mono fun _ hx ↦ le_of_lt hx
  have hzero := (setIntegral_eq_zero_iff_of_nonneg_ae hnonneg hd_int.integrableOn).mp (hset s hs)
  rw [EventuallyEq, ae_restrict_iff' hs] at hzero
  filter_upwards [hzero] with x hx
  by_contra hlt
  have hx0 : d x = 0 := hx (not_le.mp hlt)
  linarith [not_le.mp hlt]

private lemma ae_eq_of_forall_setIntegral_eq_integrable {u v : X → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hset : ∀ s : Set X, MeasurableSet s → ∫ x in s, u x ∂μ = ∫ x in s, v x ∂μ) :
    u =ᵐ[μ] v := by
  let d : X → ℝ := (hu.sub hv).aestronglyMeasurable.mk (u - v)
  have hd_meas : Measurable d := (hu.sub hv).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hd_ae : u - v =ᵐ[μ] d := (hu.sub hv).aestronglyMeasurable.ae_eq_mk
  have hd_int : Integrable d μ := (hu.sub hv).congr hd_ae
  have hd_set : ∀ s : Set X, MeasurableSet s → ∫ x in s, d x ∂μ = 0 := fun s hs ↦ by
    calc ∫ x in s, d x ∂μ
        = ∫ x in s, (u x - v x) ∂μ :=
          setIntegral_congr_ae hs (hd_ae.symm.mono fun x hx _ ↦ hx)
      _ = ∫ x in s, u x ∂μ - ∫ x in s, v x ∂μ := integral_sub hu.integrableOn hv.integrableOn
      _ = 0 := sub_eq_zero.mpr (hset s hs)
  have h_nonpos : ∀ᵐ x ∂μ, d x ≤ 0 := ae_nonpos_of_setIntegral_eq_zero hd_meas hd_int hd_set
  have h_nonneg : ∀ᵐ x ∂μ, 0 ≤ d x := by
    have := ae_nonpos_of_setIntegral_eq_zero hd_meas.neg hd_int.neg fun s hs ↦ by
      simp only [Pi.neg_apply, integral_neg, hd_set s hs, neg_zero]
    filter_upwards [this] with x hx using neg_nonpos.mp hx
  filter_upwards [hd_ae, h_nonpos, h_nonneg] with x hx1 h1 h2
  exact sub_eq_zero.mp (by simpa [le_antisymm h1 h2] using hx1)

private lemma ae_eq_of_forall_memLp_top_integral_mul_eq {u v : X → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hmul : ∀ g : X → ℝ, MemLp g ∞ μ → ∫ x, g x * u x ∂μ = ∫ x, g x * v x ∂μ) :
    u =ᵐ[μ] v := by
  refine ae_eq_of_forall_setIntegral_eq_integrable hu hv fun s hs ↦ ?_
  have hind : MemLp (s.indicator (1 : X → ℝ)) ∞ μ :=
    (memLp_top_const (1 : ℝ)).indicator hs.nullMeasurableSet
  have h := hmul (s.indicator 1) hind
  have hl : (fun x ↦ s.indicator (1 : X → ℝ) x * u x) = s.indicator u := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  have hr : (fun x ↦ s.indicator (1 : X → ℝ) x * v x) = s.indicator v := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rwa [hl, hr, integral_indicator hs, integral_indicator hs] at h

/-- Any two transfer operators for the same map and measure agree $\mu$-almost everywhere on
every $\mu$-integrable function. -/
theorem IsTransferOperator.ae_eq_of_isTransferOperator (hP₁ : IsTransferOperator f μ P₁)
    (hP₂ : IsTransferOperator f μ P₂) (hφ : Integrable φ μ) :
    P₁ φ =ᵐ[μ] P₂ φ :=
  ae_eq_of_forall_memLp_top_integral_mul_eq (hP₁.integrable hφ) (hP₂.integrable hφ) fun _ hg ↦
    (hP₁.integral_mul hφ hg).trans (hP₂.integral_mul hφ hg).symm

/-- A transfer operator preserves $\mu$-almost-everywhere equality of integrable functions. -/
lemma IsTransferOperator.ae_eq_of_ae_eq (hP : IsTransferOperator f μ P) (hφ : Integrable φ₁ μ)
    (hae : φ₁ =ᵐ[μ] φ₂) :
    P φ₁ =ᵐ[μ] P φ₂ := by
  have hφ₂ : Integrable φ₂ μ := hφ.congr hae
  refine ae_eq_of_forall_memLp_top_integral_mul_eq (hP.integrable hφ) (hP.integrable hφ₂)
    fun g hg ↦ ?_
  rw [hP.integral_mul hφ hg, hP.integral_mul hφ₂ hg]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx using by rw [hx]

/-- The $n$-th iterate $P^n$ of a transfer operator $P$ is a transfer operator for $f^n$ when $f$
is measure-preserving. -/
theorem IsTransferOperator.iterate (hP : IsTransferOperator f μ P)
    (hmp : MeasurePreserving f μ μ) (n : ℕ) :
    IsTransferOperator (f^[n]) μ (P^[n]) := by
  induction n with
  | zero =>
    intro φ hφ
    exact ⟨hφ, fun _ _ ↦ rfl⟩
  | succ n ih =>
    intro φ hφ
    have hPn : Integrable (P^[n] φ) μ := ih.integrable hφ
    rw [Function.iterate_succ_apply']
    refine ⟨hP.integrable hPn, fun g hg ↦ ?_⟩
    rw [hP.integral_mul hPn hg]
    change ∫ x, (g ∘ f) x * P^[n] φ x ∂μ = _
    rw [ih.integral_mul hφ (hg.comp_measurePreserving hmp)]
    simp only [Function.iterate_succ_apply', Function.comp_apply]

/-- For a measure-preserving map $f$ on a finite measure space, $(P\varphi) \circ f$ is a
$\mu$-version of the conditional expectation $\mu[\varphi \mid f^{-1}\mathcal{B}]$. -/
theorem IsTransferOperator.comp_ae_eq_condExp (hP : IsTransferOperator f μ P)
    (hmp : MeasurePreserving f μ μ) [IsFiniteMeasure μ] (hφ : Integrable φ μ) :
    (P φ) ∘ f =ᵐ[μ] μ[φ | MeasurableSpace.comap f m₀] := by
  have hm : MeasurableSpace.comap f m₀ ≤ m₀ := hmp.measurable.comap_le
  have hPφ_int : Integrable (P φ) μ := hP.integrable hφ
  have hcomp_int : Integrable (P φ ∘ f) μ := hmp.integrable_comp_of_integrable hPφ_int
  have hcomp_meas : AEStronglyMeasurable[MeasurableSpace.comap f m₀] (P φ ∘ f) μ := by
    let ψ : X → ℝ := hPφ_int.aestronglyMeasurable.mk (P φ)
    have hψ_meas : Measurable ψ := hPφ_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hψ_ae : P φ =ᵐ[μ] ψ := hPφ_int.aestronglyMeasurable.ae_eq_mk
    have hcomp_meas' : Measurable[MeasurableSpace.comap f m₀] (ψ ∘ f) :=
      hψ_meas.comp (comap_measurable f)
    exact hcomp_meas'.stronglyMeasurable.aestronglyMeasurable.congr
      (hmp.quasiMeasurePreserving.ae_eq_comp hψ_ae).symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hφ (fun _ _ _ ↦ hcomp_int.integrableOn)
    (fun s hs _ ↦ ?_) hcomp_meas
  rcases MeasurableSpace.measurableSet_comap.mp hs with ⟨s', hs', rfl⟩
  have hmap_meas : AEStronglyMeasurable (P φ) (μ.map f) := by
    rw [hmp.map_eq]; exact hPφ_int.aestronglyMeasurable
  calc ∫ x in f ⁻¹' s', (P φ ∘ f) x ∂μ
      = ∫ y in s', P φ y ∂(μ.map f) :=
        (setIntegral_map hs' hmap_meas hmp.aemeasurable).symm
    _ = ∫ y in s', P φ y ∂μ := by rw [hmp.map_eq]
    _ = ∫ x in f ⁻¹' s', φ x ∂μ := hP.integral_set hmp.measurable hφ hs'

/-- Iterated conditional-expectation identity: $(P^n \varphi) \circ f^n = \mu[\varphi \mid
f^{-n}\mathcal{B}]$ almost everywhere. -/
theorem IsTransferOperator.iterate_comp_ae_eq_condExp (hP : IsTransferOperator f μ P)
    (hmp : MeasurePreserving f μ μ) [IsFiniteMeasure μ] (hφ : Integrable φ μ) (n : ℕ) :
    (P^[n] φ) ∘ (f^[n]) =ᵐ[μ] μ[φ | MeasurableSpace.comap (f^[n]) m₀] :=
  (hP.iterate hmp n).comp_ae_eq_condExp (hmp.iterate n) hφ

lemma IsTransferOperator.ae_zero (hP : IsTransferOperator f μ P) :
    P 0 =ᵐ[μ] 0 := by
  have h0 : Integrable (0 : X → ℝ) μ := integrable_zero X ℝ μ
  refine ae_eq_of_forall_memLp_top_integral_mul_eq (hP.integrable h0) h0 fun g hg ↦ ?_
  rw [hP.integral_mul h0 hg]
  simp

lemma IsTransferOperator.ae_neg (hP : IsTransferOperator f μ P) (hφ : Integrable φ μ) :
    P (-φ) =ᵐ[μ] -P φ := by
  refine ae_eq_of_forall_memLp_top_integral_mul_eq (hP.integrable hφ.neg) (hP.integrable hφ).neg
    fun g hg ↦ ?_
  rw [hP.integral_mul hφ.neg hg]
  have hmul : (fun x ↦ g (f x) * (-φ) x) = fun x ↦ -(g (f x) * φ x) := by
    ext x; simp [mul_neg]
  have hlhs : (fun x ↦ g x * (-P φ) x) = fun x ↦ -(g x * P φ x) := by
    ext x; simp [mul_neg]
  rw [hmul, integral_neg, hlhs, integral_neg, hP.integral_mul hφ hg]

lemma IsTransferOperator.ae_smul (hP : IsTransferOperator f μ P) (c : ℝ) (hφ : Integrable φ μ) :
    P (c • φ) =ᵐ[μ] c • P φ := by
  refine ae_eq_of_forall_memLp_top_integral_mul_eq (hP.integrable (hφ.smul c))
    ((hP.integrable hφ).smul c) fun g hg ↦ ?_
  rw [hP.integral_mul (hφ.smul c) hg]
  have h1 : (fun x ↦ g (f x) * (c • φ) x) = fun x ↦ c * (g (f x) * φ x) := by
    ext x; simp [smul_eq_mul]; ring
  have h2 : (fun x ↦ g x * (c • P φ) x) = fun x ↦ c * (g x * P φ x) := by
    ext x; simp [smul_eq_mul]; ring
  rw [h1, integral_const_mul, h2, integral_const_mul, hP.integral_mul hφ hg]

lemma IsTransferOperator.ae_add (hP : IsTransferOperator f μ P) (hf : Measurable f)
    (hφ₁ : Integrable φ₁ μ) (hφ₂ : Integrable φ₂ μ) :
    P (φ₁ + φ₂) =ᵐ[μ] P φ₁ + P φ₂ := by
  refine ae_eq_of_forall_setIntegral_eq_integrable (hP.integrable (hφ₁.add hφ₂))
    ((hP.integrable hφ₁).add (hP.integrable hφ₂)) fun s hs ↦ ?_
  rw [hP.integral_set hf (hφ₁.add hφ₂) hs]
  have hrhs : ∫ x in f ⁻¹' s, (φ₁ + φ₂) x ∂μ =
      ∫ x in f ⁻¹' s, φ₁ x ∂μ + ∫ x in f ⁻¹' s, φ₂ x ∂μ :=
    integral_add hφ₁.integrableOn hφ₂.integrableOn
  have hlhs : ∫ x in s, (P φ₁ + P φ₂) x ∂μ =
      ∫ x in s, P φ₁ x ∂μ + ∫ x in s, P φ₂ x ∂μ :=
    integral_add (hP.integrable hφ₁).integrableOn (hP.integrable hφ₂).integrableOn
  rw [hrhs, hlhs, hP.integral_set hf hφ₁ hs, hP.integral_set hf hφ₂ hs]

lemma IsTransferOperator.ae_sub (hP : IsTransferOperator f μ P) (hf : Measurable f)
    (hφ₁ : Integrable φ₁ μ) (hφ₂ : Integrable φ₂ μ) :
    P (φ₁ - φ₂) =ᵐ[μ] P φ₁ - P φ₂ := by
  rw [sub_eq_add_neg]
  refine (hP.ae_add hf hφ₁ hφ₂.neg).trans ?_
  filter_upwards [hP.ae_neg hφ₂] with x hx
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hx ⊢
  linarith

lemma IsTransferOperator.ae_const (hP : IsTransferOperator f μ P) (hmp : MeasurePreserving f μ μ)
    [IsFiniteMeasure μ] (c : ℝ) :
    P (fun _ ↦ c) =ᵐ[μ] fun _ ↦ c := by
  refine ae_eq_of_forall_setIntegral_eq_integrable (hP.integrable (integrable_const c))
    (integrable_const c) fun s hs ↦ ?_
  rw [hP.integral_set hmp.measurable (integrable_const c) hs, setIntegral_const, setIntegral_const,
    measureReal_def, hmp.measure_preimage hs.nullMeasurableSet, ← measureReal_def]

/-- A transfer operator is a left inverse to Koopman composition on $L^1(\mu)$. -/
theorem IsTransferOperator.ae_comp_self (hP : IsTransferOperator f μ P)
    (hmp : MeasurePreserving f μ μ) (hψ : Integrable ψ μ) :
    P (ψ ∘ f) =ᵐ[μ] ψ := by
  have hcomp : Integrable (ψ ∘ f) μ := hmp.integrable_comp_of_integrable hψ
  refine ae_eq_of_forall_setIntegral_eq_integrable (hP.integrable hcomp) hψ fun s hs ↦ ?_
  rw [hP.integral_set hmp.measurable hcomp hs]
  have hmap : AEStronglyMeasurable ψ (μ.map f) := hmp.map_eq.symm ▸ hψ.aestronglyMeasurable
  calc ∫ x in f ⁻¹' s, (ψ ∘ f) x ∂μ
      = ∫ y in s, ψ y ∂(μ.map f) := (setIntegral_map hs hmap hmp.aemeasurable).symm
    _ = ∫ y in s, ψ y ∂μ := by rw [hmp.map_eq]

/-- Pull-out property: $P((g \circ f) \cdot \varphi) = g \cdot P\varphi$ almost everywhere. -/
theorem IsTransferOperator.ae_mul_comp (hP : IsTransferOperator f μ P)
    (hmp : MeasurePreserving f μ μ) (hg : MemLp g ∞ μ) (hφ : Integrable φ μ) :
    P ((g ∘ f) * φ) =ᵐ[μ] g * P φ := by
  have hgf_mem : MemLp (g ∘ f) ∞ μ := hg.comp_measurePreserving hmp
  have hgfφ_int : Integrable ((g ∘ f) * φ) μ :=
    memLp_one_iff_integrable.mp (hgf_mem.mul (memLp_one_iff_integrable.mpr hφ))
  have hgPφ_int : Integrable (g * P φ) μ :=
    memLp_one_iff_integrable.mp (hg.mul (memLp_one_iff_integrable.mpr (hP.integrable hφ)))
  refine ae_eq_of_forall_memLp_top_integral_mul_eq (hP.integrable hgfφ_int) hgPφ_int fun h hh ↦ ?_
  have hhg : MemLp (h * g) ∞ μ := hh.mul hg
  rw [hP.integral_mul hgfφ_int hh]
  calc ∫ x, h (f x) * ((g ∘ f) * φ) x ∂μ
      = ∫ x, (h * g) (f x) * φ x ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [Pi.mul_apply, Function.comp_apply, mul_assoc]
    _ = ∫ x, (h * g) x * P φ x ∂μ := (hP.integral_mul hφ hhg).symm
    _ = ∫ x, h x * (g * P φ) x ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [Pi.mul_apply, mul_assoc]

/-- Iterated Koopman cancellation: $P^n(\varphi \circ f^i) = P^{n-i}\varphi$ almost everywhere
for $i \le n$. -/
theorem IsTransferOperator.iterate_comp_ae_eq (hP : IsTransferOperator f μ P)
    (hmp : MeasurePreserving f μ μ) (hφ : Integrable φ μ) {i n : ℕ} (hi : i ≤ n) :
    P^[n] (φ ∘ f^[i]) =ᵐ[μ] P^[n - i] φ := by
  induction i generalizing n with
  | zero => simp
  | succ j ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hi)
    have hjm : j ≤ m := Nat.le_of_succ_le_succ hi
    have hφj : Integrable (φ ∘ f^[j]) μ := (hmp.iterate j).integrable_comp_of_integrable hφ
    have hstep : P ((φ ∘ f^[j]) ∘ f) =ᵐ[μ] φ ∘ f^[j] := hP.ae_comp_self hmp hφj
    have hcomp_eq : φ ∘ f^[j + 1] = (φ ∘ f^[j]) ∘ f := by
      ext x; simp
    rw [Function.iterate_succ_apply, hcomp_eq]
    have h1 : P^[m] (P ((φ ∘ f^[j]) ∘ f)) =ᵐ[μ] P^[m] (φ ∘ f^[j]) :=
      (hP.iterate hmp m).ae_eq_of_ae_eq (hP.integrable (hmp.integrable_comp_of_integrable hφj))
        hstep
    have h2 : P^[m] (φ ∘ f^[j]) =ᵐ[μ] P^[m - j] φ := ih hjm
    simpa [Nat.succ_sub_succ_eq_sub] using h1.trans h2

lemma IsTransferOperator.ae_nonneg (hP : IsTransferOperator f μ P) (hφ : Integrable φ μ)
    (h0 : 0 ≤ᵐ[μ] φ) :
    0 ≤ᵐ[μ] P φ := by
  have hPφ_int : Integrable (P φ) μ := hP.integrable hφ
  let d : X → ℝ := hPφ_int.aestronglyMeasurable.mk (P φ)
  have hd_meas : Measurable d := hPφ_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hd_ae : P φ =ᵐ[μ] d := hPφ_int.aestronglyMeasurable.ae_eq_mk
  have hd_int : Integrable d μ := hPφ_int.congr hd_ae
  let s : Set X := {x | d x < 0}
  have hs : MeasurableSet s := measurableSet_lt hd_meas measurable_const
  have hind : MemLp (s.indicator (1 : X → ℝ)) ∞ μ :=
    (memLp_top_const (1 : ℝ)).indicator hs.nullMeasurableSet
  have hmul : ∫ x, s.indicator (1 : X → ℝ) x * P φ x ∂μ =
      ∫ x, s.indicator (1 : X → ℝ) (f x) * φ x ∂μ := hP.integral_mul hφ hind
  have hlhs : ∫ x, s.indicator (1 : X → ℝ) x * P φ x ∂μ = ∫ x in s, d x ∂μ := by
    have h1 : (fun x ↦ s.indicator (1 : X → ℝ) x * P φ x) = s.indicator (P φ) := by
      ext x; by_cases hx : x ∈ s <;> simp [hx]
    rw [h1, integral_indicator hs]
    exact setIntegral_congr_ae hs (hd_ae.mono fun x hx _ ↦ hx)
  have hrhs_nonneg : 0 ≤ ∫ x, s.indicator (1 : X → ℝ) (f x) * φ x ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [h0] with x hx
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (f x)) hx
  have hint_neg_nonpos : ∫ x in s, (-d x) ∂μ ≤ 0 := by
    rw [integral_neg]
    linarith [hlhs, hmul, hrhs_nonneg]
  have h_nonneg_s : 0 ≤ᵐ[μ.restrict s] (-d) :=
    (ae_restrict_mem hs).mono fun x hx ↦ neg_nonneg.mpr (le_of_lt hx)
  have h_nonneg_int : 0 ≤ ∫ x in s, (-d x) ∂μ :=
    integral_nonneg_of_ae h_nonneg_s
  have hzero := (setIntegral_eq_zero_iff_of_nonneg_ae h_nonneg_s hd_int.neg.integrableOn).mp
    (le_antisymm hint_neg_nonpos h_nonneg_int)
  rw [EventuallyEq, ae_restrict_iff' hs] at hzero
  filter_upwards [hd_ae, hzero] with x hx_ae hx0
  rw [Pi.zero_apply, hx_ae]
  by_contra hlt
  have hxd : -d x = 0 := hx0 (not_le.mp hlt)
  linarith [not_le.mp hlt]

lemma IsTransferOperator.ae_mono (hP : IsTransferOperator f μ P) (hf : Measurable f)
    (hφ₁ : Integrable φ₁ μ) (hφ₂ : Integrable φ₂ μ) (hle : φ₁ ≤ᵐ[μ] φ₂) :
    P φ₁ ≤ᵐ[μ] P φ₂ := by
  have hsub : 0 ≤ᵐ[μ] φ₂ - φ₁ := hle.mono fun x hx ↦ sub_nonneg.mpr hx
  have hPsub := hP.ae_nonneg (hφ₂.sub hφ₁) hsub
  filter_upwards [hPsub, hP.ae_sub hf hφ₂ hφ₁] with x hx1 hx2
  simp only [Pi.zero_apply, Pi.sub_apply] at hx1 hx2
  linarith

lemma IsTransferOperator.abs_le_ae (hP : IsTransferOperator f μ P) (hf : Measurable f)
    (hφ : Integrable φ μ) :
    |P φ| ≤ᵐ[μ] P |φ| := by
  have h1 : P φ ≤ᵐ[μ] P |φ| := hP.ae_mono hf hφ hφ.abs (Eventually.of_forall fun _ ↦ le_abs_self _)
  have h2 : P (-φ) ≤ᵐ[μ] P |φ| :=
    hP.ae_mono hf hφ.neg hφ.abs (Eventually.of_forall fun _ ↦ neg_le_abs _)
  filter_upwards [h1, h2, hP.ae_neg hφ] with x hx1 hx2 hxneg
  exact abs_le.mpr ⟨by linarith [show P (-φ) x = -P φ x from hxneg], hx1⟩

end DefinitionAndBasicAPI

section ContractionBounds

variable {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
  {P : (X → ℝ) → (X → ℝ)} {φ : X → ℝ}

/-- $L^1$ contraction bound: $\int |P\varphi|\,d\mu \le \int |\varphi|\,d\mu$. -/
theorem IsTransferOperator.integral_abs_le (hP : IsTransferOperator f μ P) (hf : Measurable f)
    (hφ : Integrable φ μ) :
    ∫ x, |P φ x| ∂μ ≤ ∫ x, |φ x| ∂μ := by
  have h1 : ∫ x, |P φ x| ∂μ ≤ ∫ x, P |φ| x ∂μ :=
    integral_mono_ae (hP.integrable hφ).abs (hP.integrable hφ.abs) (hP.abs_le_ae hf hφ)
  exact h1.trans_eq (hP.integral_eq hφ.abs)

/-- Pointwise essential-bound preservation: if $|\varphi| \le M$ $\mu$-a.e., then $|P\varphi| \le M$
$\mu$-a.e. -/
theorem IsTransferOperator.ae_abs_le_of_ae_abs_le (hP : IsTransferOperator f μ P)
    (hmp : MeasurePreserving f μ μ) [IsFiniteMeasure μ] (hφ : Integrable φ μ) {M : ℝ}
    (hM : ∀ᵐ x ∂μ, |φ x| ≤ M) :
    ∀ᵐ x ∂μ, |P φ x| ≤ M := by
  have h1 := hP.abs_le_ae hmp.measurable hφ
  have h2 := hP.ae_mono hmp.measurable hφ.abs (integrable_const M) hM
  have h3 := hP.ae_const hmp M
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  exact hx1.trans (hx2.trans_eq hx3)

/-- $L^\infty$ contraction bound: $\|P\varphi\|_{L^\infty(\mu)} \le \|\varphi\|_{L^\infty(\mu)}$. -/
theorem IsTransferOperator.eLpNorm_top_le (hP : IsTransferOperator f μ P)
    (hmp : MeasurePreserving f μ μ) [IsFiniteMeasure μ] (hφ : Integrable φ μ) :
    eLpNorm (P φ) ∞ μ ≤ eLpNorm φ ∞ μ := by
  rcases eq_top_or_lt_top (eLpNorm φ ∞ μ) with htop | hlt
  · simp [htop]
  · have hmem : MemLp φ ∞ μ := hlt
    have hbdd : ∀ᵐ x ∂μ, |φ x| ≤ lpNorm φ ∞ μ := by
      simpa only [Real.norm_eq_abs] using ae_le_lpNorm_exponent_top hmem
    have hPbdd := hP.ae_abs_le_of_ae_abs_le hmp hφ hbdd
    rw [eLpNorm_exponent_top (hP.integrable hφ).aestronglyMeasurable]
    refine (eLpNormEssSup_le_of_ae_bound (C := lpNorm φ ∞ μ) ?_).trans ?_
    · simpa only [Real.norm_eq_abs] using hPbdd
    · rw [← toReal_eLpNorm, ENNReal.ofReal_toReal hlt.ne]

/-- Iterated $L^\infty$ contraction bound:
$\|P^n \varphi\|_{L^\infty(\mu)} \le \|\varphi\|_{L^\infty(\mu)}$. -/
theorem IsTransferOperator.iterate_eLpNorm_top_le (hP : IsTransferOperator f μ P)
    (hmp : MeasurePreserving f μ μ) [IsFiniteMeasure μ] (hφ : Integrable φ μ) (n : ℕ) :
    eLpNorm (P^[n] φ) ∞ μ ≤ eLpNorm φ ∞ μ :=
  (hP.iterate hmp n).eLpNorm_top_le (hmp.iterate n) hφ

/-- Iterated $L^p$ membership: for any $p \in \mathbb{N}$ and $\varphi \in L^\infty(\mu)$,
$P^n \varphi \in L^p(\mu)$. -/
theorem IsTransferOperator.memLp_iterate (hP : IsTransferOperator f μ P)
    (hmp : MeasurePreserving f μ μ) [IsFiniteMeasure μ] {p : ℕ}
    (hφ : MemLp φ ∞ μ) (n : ℕ) :
    MemLp (P^[n] φ) p μ := by
  have htop : MemLp (P^[n] φ) ∞ μ :=
    (hP.iterate_eLpNorm_top_le hmp (hφ.integrable le_top) n).trans_lt hφ.eLpNorm_lt_top
  exact htop.mono_exponent le_top

/-- Mixed $L^\infty$–$L^1$ bound for $L^p$ moments of transfer-operator iterates:
$\int |P^n \varphi|^p\,d\mu \le \|\varphi\|_{L^\infty(\mu)}^{p - 1} \int |P^n \varphi|\,d\mu$
for $p \ge 1$ and $\varphi \in L^\infty(\mu)$. -/
theorem IsTransferOperator.integral_abs_pow_le_eLpNorm_top_mul_l1 (hP : IsTransferOperator f μ P)
    (hmp : MeasurePreserving f μ μ) [IsFiniteMeasure μ] {p : ℕ} (hp : 1 ≤ p)
    (hφ : MemLp φ ∞ μ) (n : ℕ) :
    ∫ x, |P^[n] φ x| ^ p ∂μ ≤ (eLpNorm φ ∞ μ).toReal ^ (p - 1) * ∫ x, |P^[n] φ x| ∂μ := by
  have hφ_int : Integrable φ μ := hφ.integrable le_top
  have hPn_int : Integrable (P^[n] φ) μ := (hP.iterate hmp n).integrable hφ_int
  have hPn_mem : MemLp (P^[n] φ) ∞ μ :=
    (hP.iterate_eLpNorm_top_le hmp hφ_int n).trans_lt hφ.eLpNorm_lt_top
  have hPn_bdd : ∀ᵐ x ∂μ, |P^[n] φ x| ≤ (eLpNorm φ ∞ μ).toReal := by
    have hle : eLpNorm (P^[n] φ) ∞ μ ≤ eLpNorm φ ∞ μ := hP.iterate_eLpNorm_top_le hmp hφ_int n
    filter_upwards [ae_le_lpNorm_exponent_top hPn_mem] with x hx
    rw [Real.norm_eq_abs, ← toReal_eLpNorm] at hx
    exact hx.trans (ENNReal.toReal_mono hφ.eLpNorm_lt_top.ne hle)
  have hpow_int : Integrable (fun x ↦ |P^[n] φ x| ^ p) μ := by
    have hp_mem : MemLp (P^[n] φ) p μ := hP.memLp_iterate hmp hφ n
    have hnat : (fun x ↦ |P^[n] φ x| ^ p) = fun x ↦ ‖P^[n] φ x‖ ^ ((p : ℝ)) := by
      ext x; simp [Real.norm_eq_abs]
    rw [hnat]
    exact hp_mem.integrable_norm_rpow (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hp))
      (ENNReal.natCast_ne_top p)
  have hpt : ∀ᵐ x ∂μ, |P^[n] φ x| ^ p ≤ (eLpNorm φ ∞ μ).toReal ^ (p - 1) * |P^[n] φ x| := by
    filter_upwards [hPn_bdd] with x hx
    calc |P^[n] φ x| ^ p
        = |P^[n] φ x| ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp]
      _ = |P^[n] φ x| ^ (p - 1) * |P^[n] φ x| := pow_succ _ _
      _ ≤ (eLpNorm φ ∞ μ).toReal ^ (p - 1) * |P^[n] φ x| := by
          gcongr
  calc ∫ x, |P^[n] φ x| ^ p ∂μ
      ≤ ∫ x, (eLpNorm φ ∞ μ).toReal ^ (p - 1) * |P^[n] φ x| ∂μ :=
        integral_mono_ae hpow_int (hPn_int.abs.const_mul _) hpt
    _ = (eLpNorm φ ∞ μ).toReal ^ (p - 1) * ∫ x, |P^[n] φ x| ∂μ := integral_const_mul _ _

end ContractionBounds

section RadonNikodymExistence

variable {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}

/-- Canonical Radon–Nikodym transfer operator for $(f, \mu)$ acting on $\varphi : X \to \mathbb{R}$
by decomposing $\varphi = \varphi_+ - \varphi_-$ and taking the Radon–Nikodym derivatives of the
pushforward measures $f_*(\varphi_\pm \mu)$ with respect to $\mu$. -/
noncomputable def transferOperator (f : X → X) (μ : Measure X) (φ : X → ℝ) : X → ℝ :=
  fun x ↦
    (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (φ y) 0))).map f).rnDeriv μ x).toReal -
      (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (-φ y) 0))).map f).rnDeriv μ x).toReal

/-- Definitional formula for `PaperLib.MeasureTheory.transferOperator`. -/
lemma transferOperator_def (f : X → X) (μ : Measure X) (φ : X → ℝ) (x : X) :
    transferOperator f μ φ x =
      (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (φ y) 0))).map f).rnDeriv μ x).toReal -
        (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (-φ y) 0))).map f).rnDeriv μ x).toReal := by
  rfl

private lemma transferOperator_posPart_duality {f : X → X} {μ : Measure X}
    (hmp : MeasurePreserving f μ μ) [IsFiniteMeasure μ] {ψ : X → ℝ} (hψ : Integrable ψ μ)
    (hψ_nonneg : ∀ y, 0 ≤ ψ y) :
    Integrable (fun x ↦ (((μ.withDensity (fun y ↦ ENNReal.ofReal (ψ y))).map f).rnDeriv μ x).toReal)
        μ ∧
      ∀ g : X → ℝ, MemLp g ∞ μ →
        ∫ x, g x * (((μ.withDensity (fun y ↦ ENNReal.ofReal (ψ y))).map f).rnDeriv μ x).toReal ∂μ =
          ∫ y, g (f y) * ψ y ∂μ := by
  let w : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (ψ y)
  let ν : Measure X := (μ.withDensity w).map f
  have hw_meas : AEMeasurable w μ := hψ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hw_lt : ∀ᵐ y ∂μ, w y < ∞ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.map_apply hmp.measurable MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc ∫⁻ y, w y ∂μ
        ≤ ∫⁻ y, ‖ψ y‖ₑ ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hψ_nonneg y)]
      _ < ∞ := hψ.hasFiniteIntegral
  have hν_ac : ν ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
    rw [Measure.map_apply hmp.measurable hs, withDensity_apply _ (hmp.measurable hs)]
    have hpre : μ (f ⁻¹' s) = 0 := by rw [hmp.measure_preimage hs.nullMeasurableSet, hμs]
    exact setLIntegral_measure_zero (f ⁻¹' s) w hpre
  have hu_int : Integrable (fun x ↦ (ν.rnDeriv μ x).toReal) μ :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top ν Set.univ))
  refine ⟨hu_int, fun g hg ↦ ?_⟩
  have hg_map : AEStronglyMeasurable g ν := hg.aestronglyMeasurable.mono_ac hν_ac
  have h1 : ∫ x, g x * (ν.rnDeriv μ x).toReal ∂μ = ∫ x, g x ∂ν := by
    have h_eq : (fun x ↦ (ν.rnDeriv μ x).toReal • g x) = fun x ↦ g x * (ν.rnDeriv μ x).toReal := by
      ext x; rw [smul_eq_mul, mul_comm]
    rw [← h_eq, ← integral_withDensity_eq_integral_toReal_smul
      (Measure.measurable_rnDeriv ν μ) (Measure.rnDeriv_lt_top ν μ),
      Measure.withDensity_rnDeriv_eq ν μ hν_ac]
  have h2 : ∫ x, g x ∂ν = ∫ y, g (f y) ∂(μ.withDensity w) :=
    integral_map hmp.measurable.aemeasurable hg_map
  have h3 : ∫ y, g (f y) ∂(μ.withDensity w) = ∫ y, g (f y) * ψ y ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw_meas hw_lt]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [w, smul_eq_mul, ENNReal.toReal_ofReal (hψ_nonneg y)]
    ring
  exact h1.trans (h2.trans h3)

/-- The canonical Radon–Nikodym operator `MeasureTheory.transferOperator` is a transfer operator
for any measure-preserving map $f$ on a finite measure space. -/
theorem isTransferOperator_transferOperator (hmp : MeasurePreserving f μ μ) [IsFiniteMeasure μ] :
    IsTransferOperator f μ (transferOperator f μ) := by
  intro φ hφ
  let φp : X → ℝ := fun y ↦ max (φ y) 0
  let φm : X → ℝ := fun y ↦ max (-φ y) 0
  have hφp_int : Integrable φp μ := hφ.sup (integrable_zero X ℝ μ)
  have hφm_int : Integrable φm μ := hφ.neg.sup (integrable_zero X ℝ μ)
  have hp := transferOperator_posPart_duality hmp hφp_int (fun y ↦ le_max_right _ _)
  have hm := transferOperator_posPart_duality hmp hφm_int (fun y ↦ le_max_right _ _)
  refine ⟨hp.1.sub hm.1, fun g hg ↦ ?_⟩
  have hgf : MemLp (g ∘ f) ∞ μ := hg.comp_measurePreserving hmp
  have hmul_p : Integrable (fun x ↦ g x *
      (((μ.withDensity (fun y ↦ ENNReal.ofReal (φp y))).map f).rnDeriv μ x).toReal) μ :=
    memLp_one_iff_integrable.mp (hg.mul (memLp_one_iff_integrable.mpr hp.1))
  have hmul_m : Integrable (fun x ↦ g x *
      (((μ.withDensity (fun y ↦ ENNReal.ofReal (φm y))).map f).rnDeriv μ x).toReal) μ :=
    memLp_one_iff_integrable.mp (hg.mul (memLp_one_iff_integrable.mpr hm.1))
  have hrhs_p : Integrable (fun y ↦ g (f y) * φp y) μ :=
    memLp_one_iff_integrable.mp (hgf.mul (memLp_one_iff_integrable.mpr hφp_int))
  have hrhs_m : Integrable (fun y ↦ g (f y) * φm y) μ :=
    memLp_one_iff_integrable.mp (hgf.mul (memLp_one_iff_integrable.mpr hφm_int))
  have hlhs_eq : ∫ x, g x * transferOperator f μ φ x ∂μ =
      ∫ x, g x * (((μ.withDensity (fun y ↦ ENNReal.ofReal (φp y))).map f).rnDeriv μ x).toReal ∂μ -
      ∫ x, g x *
        (((μ.withDensity (fun y ↦ ENNReal.ofReal (φm y))).map f).rnDeriv μ x).toReal ∂μ := by
    rw [← integral_sub hmul_p hmul_m]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [transferOperator, mul_sub]
    rfl
  have hrhs_eq : ∫ y, g (f y) * φ y ∂μ =
      ∫ y, g (f y) * φp y ∂μ - ∫ y, g (f y) * φm y ∂μ := by
    rw [← integral_sub hrhs_p hrhs_m]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    rcases le_total 0 (φ y) with hy | hy
    · simp [φp, φm, max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)]
    · simp [φp, φm, max_eq_right hy, max_eq_left (neg_nonneg.mpr hy)]
  rw [hlhs_eq, hrhs_eq, hp.2 g hg, hm.2 g hg]

/-- The canonical Radon–Nikodym transfer operator preserves total integrals. -/
@[simp]
lemma integral_transferOperator (hmp : MeasurePreserving f μ μ) [IsFiniteMeasure μ]
    {φ : X → ℝ} (hφ : Integrable φ μ) :
    ∫ x, transferOperator f μ φ x ∂μ = ∫ x, φ x ∂μ :=
  (isTransferOperator_transferOperator hmp).integral_eq hφ

end RadonNikodymExistence

section BirkhoffCollapse

variable {X : Type*} [m₀ : MeasurableSpace X] {f : X → X} {μ : Measure X}
  {P : (X → ℝ) → (X → ℝ)} {φ : X → ℝ}

/-- If $\|P^n \varphi\|_{L^1(\mu)} \to 0$, then the conditional expectation of $\varphi$ with
respect to the $f$-invariant $\sigma$-algebra vanishes $\mu$-almost everywhere, without requiring
ergodicity of $f$. -/
theorem IsTransferOperator.condExp_invariants_ae_eq_zero_of_tendsto_l1
    (hP : IsTransferOperator f μ P) (hmp : MeasurePreserving f μ μ) [IsFiniteMeasure μ]
    (hφ : MemLp φ ∞ μ)
    (htend : Tendsto (fun n ↦ ∫ x, |P^[n] φ x| ∂μ) atTop (𝓝 0)) :
    μ[φ | MeasurableSpace.invariants f] =ᵐ[μ] 0 := by
  have hφ_int : Integrable φ μ := hφ.integrable le_top
  have hinv_le : MeasurableSpace.invariants f ≤ m₀ := MeasurableSpace.invariants_le f
  have hset_zero : ∀ s : Set X, MeasurableSet[MeasurableSpace.invariants f] s →
      ∫ x in s, φ x ∂μ = 0 := by
    intro s hs
    have hs_meas : MeasurableSet s := hs.1
    have hpre : ∀ n : ℕ, (f^[n]) ⁻¹' s = s := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hs.2]
    have hnorm_le : ∀ n : ℕ, |∫ x in s, φ x ∂μ| ≤ ∫ x, |P^[n] φ x| ∂μ := fun n ↦ by
      have heq : ∫ x in s, φ x ∂μ = ∫ x in s, P^[n] φ x ∂μ := by
        calc ∫ x in s, φ x ∂μ
            = ∫ x in (f^[n]) ⁻¹' s, φ x ∂μ := by rw [hpre n]
          _ = ∫ x in s, P^[n] φ x ∂μ :=
            ((hP.iterate hmp n).integral_set (hmp.measurable.iterate n) hφ_int hs_meas).symm
      rw [heq, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      simp only [Real.norm_eq_abs]
      exact setIntegral_le_integral ((hP.iterate hmp n).integrable hφ_int).abs
        (Eventually.of_forall fun x ↦ abs_nonneg _)
    have h_abs_le : |∫ x in s, φ x ∂μ| ≤ 0 :=
      ge_of_tendsto htend (Eventually.of_forall hnorm_le)
    exact abs_nonpos_iff.mp h_abs_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hinv_le hφ_int
    (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero).symm
  rw [integral_zero, hset_zero s hs]

/-- **Birkhoff collapse from $L^1$ transfer decay**: if $\|P^n \varphi\|_{L^1(\mu)} \to 0$, then
the Birkhoff averages of $\varphi$ under $f$ converge to $0$ $\mu$-almost everywhere, without
assuming ergodicity. -/
theorem IsTransferOperator.ae_tendsto_birkhoffAverage_zero_of_tendsto_l1
    (hP : IsTransferOperator f μ P) (hmp : MeasurePreserving f μ μ) [IsFiniteMeasure μ]
    (hφ : MemLp φ ∞ μ)
    (htend : Tendsto (fun n ↦ ∫ x, |P^[n] φ x| ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f φ n x) atTop (𝓝 0) := by
  have hφ_int : Integrable φ μ := hφ.integrable le_top
  filter_upwards [hmp.ae_tendsto_birkhoffAverage_condExp hφ_int,
    hP.condExp_invariants_ae_eq_zero_of_tendsto_l1 hmp hφ htend] with x hx h0
  rwa [h0, Pi.zero_apply] at hx

/-- **Birkhoff collapse from $L^p$ transfer decay**: if $\varphi \in L^\infty(\mu)$ and
$\int |P^n \varphi|^p\,d\mu \to 0$ for some $1 \le p$, then the Birkhoff averages of $\varphi$ under
$f$ converge to $0$ $\mu$-almost everywhere, without assuming ergodicity. -/
theorem IsTransferOperator.ae_tendsto_birkhoffAverage_zero_of_tendsto_lp
    (hP : IsTransferOperator f μ P) (hmp : MeasurePreserving f μ μ) [IsFiniteMeasure μ]
    {p : ℕ} (hp : 1 ≤ p) (hφ : MemLp φ ∞ μ)
    (htend : Tendsto (fun n ↦ ∫ x, |P^[n] φ x| ^ p ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f φ n x) atTop (𝓝 0) := by
  have _hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp_ne : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp
  have hp_one : (1 : ℝ≥0∞) ≤ p := Nat.one_le_cast.mpr hp
  let C : ℝ := (μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (p : ℝ≥0∞).toReal)).toReal
  have hl1_le : ∀ n : ℕ,
      ∫ x, |P^[n] φ x| ∂μ ≤ C * (∫ x, |P^[n] φ x| ^ p ∂μ) ^ (1 / (p : ℝ)) := fun n ↦ by
    have hmem : MemLp (P^[n] φ) p μ := hP.memLp_iterate hmp hφ n
    have hcomp : eLpNorm (P^[n] φ) 1 μ ≤
        eLpNorm (P^[n] φ) p μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (p : ℝ≥0∞).toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp_one one_pos
    have h1 : ∫ x, |P^[n] φ x| ∂μ = (eLpNorm (P^[n] φ) 1 μ).toReal := by
      rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hmem.aestronglyMeasurable]
      simp only [Real.norm_eq_abs]
    have hp_eq : (eLpNorm (P^[n] φ) p μ).toReal =
        (∫ x, |P^[n] φ x| ^ p ∂μ) ^ (1 / (p : ℝ)) := by
      rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
        (Nat.cast_ne_zero.mpr hp_ne) (ENNReal.natCast_ne_top p) hmem.aestronglyMeasurable]
      simp [Real.norm_eq_abs, one_div]
    have hfin : eLpNorm (P^[n] φ) p μ *
        μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (p : ℝ≥0∞).toReal) ≠ ⊤ := by
      refine ENNReal.mul_ne_top hmem.eLpNorm_ne_top ?_
      have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / (p : ℝ≥0∞).toReal := by
        simp only [ENNReal.toReal_one, ENNReal.toReal_natCast, div_one, sub_nonneg]
        rw [one_div]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast hp : (1 : ℝ) ≤ p)
      exact ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ Set.univ)
    rw [h1]
    calc (eLpNorm (P^[n] φ) 1 μ).toReal
        ≤ (eLpNorm (P^[n] φ) p μ *
            μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (p : ℝ≥0∞).toReal)).toReal :=
          ENNReal.toReal_mono hfin hcomp
      _ = (eLpNorm (P^[n] φ) p μ).toReal * C := ENNReal.toReal_mul
      _ = C * (∫ x, |P^[n] φ x| ^ p ∂μ) ^ (1 / (p : ℝ)) := by rw [hp_eq, mul_comm]
  have htend_rpow :
      Tendsto (fun n ↦ C * (∫ x, |P^[n] φ x| ^ p ∂μ) ^ (1 / (p : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n ↦ (∫ x, |P^[n] φ x| ^ p ∂μ) ^ (1 / (p : ℝ))) atTop
        (𝓝 ((0 : ℝ) ^ (1 / (p : ℝ)))) :=
      htend.rpow_const (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity)] at hpow
    simpa only [mul_zero] using hpow.const_mul C
  have htend_l1 : Tendsto (fun n ↦ ∫ x, |P^[n] φ x| ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hl1_le htend_rpow
  exact hP.ae_tendsto_birkhoffAverage_zero_of_tendsto_l1 hmp hφ htend_l1

end BirkhoffCollapse

section Witnesses

/-- Uniform probability measure $\frac{1}{2}(\delta_0 + \delta_1)$ on `Fin 2`. -/
noncomputable def uniformFin2Measure : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

/-- The uniform measure `MeasureTheory.uniformFin2Measure` on `Fin 2` is a probability measure. -/
instance instIsProbabilityMeasureUniformFin2Measure :
    IsProbabilityMeasure uniformFin2Measure where
  measure_univ := by
    simp only [uniformFin2Measure, smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by simp)]

private lemma integral_uniformFin2Measure (h : Fin 2 → ℝ) :
    ∫ x, h x ∂uniformFin2Measure = (2⁻¹ : ℝ) * (h 0 + h 1) := by
  rw [uniformFin2Measure, integral_smul_measure, integral_add_measure
    (Integrable.of_finite) (Integrable.of_finite), integral_dirac, integral_dirac]
  simp [smul_eq_mul]

/-- Positive `[Nontrivial]` witness: precomposition with `Equiv.swap 0 1` is a transfer operator
for `Equiv.swap 0 1` on `Fin 2` equipped with `MeasureTheory.uniformFin2Measure`. -/
theorem isTransferOperator_swap_fin2 :
    IsTransferOperator (Equiv.swap (0 : Fin 2) 1) uniformFin2Measure
      (fun φ x ↦ φ (Equiv.swap (0 : Fin 2) 1 x)) := by
  intro φ _
  refine ⟨Integrable.of_finite, fun g _ ↦ ?_⟩
  rw [integral_uniformFin2Measure, integral_uniformFin2Measure]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- Negative `[Nontrivial]` witness: the zero operator is not a transfer operator for the
identity on `Fin 2` equipped with `MeasureTheory.uniformFin2Measure`. -/
theorem not_isTransferOperator_zero_id_fin2 :
    ¬ IsTransferOperator (id : Fin 2 → Fin 2) uniformFin2Measure (fun _ _ ↦ 0) := by
  intro hP
  have h := hP.integral_eq (φ := fun _ ↦ (1 : ℝ)) Integrable.of_finite
  rw [integral_zero, integral_uniformFin2Measure] at h
  norm_num at h

/-- On Cantor space $\mathbb{N} \to \mathrm{Fin}\,2$ with `Dynamics.fairBernoulliMeasure`, any
transfer operator $P$ for `Dynamics.bernoulliShift` annihilates `Dynamics.spinObservable`
almost everywhere in every positive iterate $n \ge 1$. -/
theorem transferOperator_bernoulliShift_spinObservable_ae_zero :
    ∀ P, IsTransferOperator Dynamics.bernoulliShift Dynamics.fairBernoulliMeasure P →
      ∀ n ≥ 1, P^[n] Dynamics.spinObservable =ᵐ[Dynamics.fairBernoulliMeasure] 0 := by
  intro P hP n hn
  let μ := Dynamics.fairBernoulliMeasure
  let σ := Dynamics.bernoulliShift
  let φ := Dynamics.spinObservable
  let flip0 : (ℕ → Fin 2) → (ℕ → Fin 2) := fun ω k ↦ if k = 0 then Fin.rev (ω 0) else ω k
  have hflip_meas : Measurable flip0 := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    dsimp only [flip0]
    split_ifs
    · exact (measurable_of_finite Fin.rev).comp (measurable_pi_apply 0)
    · exact measurable_pi_apply k
  have hflip_mp : MeasurePreserving flip0 μ μ := by
    refine ⟨hflip_meas, ?_⟩
    have hc_rev : uniformFin2Measure.map Fin.rev = uniformFin2Measure := by
      refine Measure.ext_of_singleton fun a ↦ ?_
      rw [Measure.map_apply (measurable_of_finite Fin.rev) (.singleton a)]
      have hpre : Fin.rev ⁻¹' {a} = {Fin.rev a} := by ext x; simp [Fin.rev_eq_iff]
      rw [hpre]
      fin_cases a <;> simp [uniformFin2Measure]
    have hc_id : uniformFin2Measure.map id = uniformFin2Measure := Measure.map_id
    have hμ_eq : μ = Measure.infinitePi fun _ : ℕ ↦ uniformFin2Measure :=
      Dynamics.fairBernoulliMeasure_def
    have hmap_eq : flip0 = fun ω k ↦ (if k = 0 then Fin.rev else id) (ω k) := by
      ext ω k; dsimp only [flip0]; split_ifs with hk <;> [subst hk; skip] <;> rfl
    rw [hμ_eq, hmap_eq, Measure.infinitePi_map_pi (fun _ : ℕ ↦ uniformFin2Measure)
      (f := fun k ↦ if k = 0 then Fin.rev else id) (fun _ ↦ measurable_of_finite _)]
    refine congr_arg Measure.infinitePi (funext fun k ↦ ?_)
    split_ifs <;> assumption
  have hshift_flip : ∀ ω, σ^[n] (flip0 ω) = σ^[n] ω := fun ω ↦ by
    ext k; rw [Dynamics.bernoulliShift_iterate_apply, Dynamics.bernoulliShift_iterate_apply]
    dsimp only [flip0]
    have hne : k + n ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
  have hφ_flip : ∀ ω, φ (flip0 ω) = -φ ω := fun ω ↦ by
    rcases (by omega : ω 0 = 0 ∨ ω 0 = 1) with h | h <;> simp [φ, flip0, h]
  have hφ_int : Integrable φ μ := by
    have : IsProbabilityMeasure μ := Dynamics.instIsProbabilityMeasureFairBernoulliMeasure
    have hmeas : Measurable φ :=
      (measurable_of_finite (fun b : Fin 2 ↦ if b = 0 then (-1 : ℝ) else 1)).comp
        (measurable_pi_apply 0)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [φ]; rw [Real.norm_eq_abs, Dynamics.spinObservable_apply]; split_ifs <;> norm_num
  have hPn : IsTransferOperator (σ^[n]) μ (P^[n]) :=
    hP.iterate Dynamics.measurePreserving_bernoulliShift n
  refine ae_eq_of_forall_memLp_top_integral_mul_eq (hPn.integrable hφ_int)
    (integrable_zero _ _ _) fun g hg ↦ ?_
  rw [hPn.integral_mul hφ_int hg]
  simp only [Pi.zero_apply, mul_zero, integral_zero]
  have hcomp_eq : ∫ ω, g (σ^[n] ω) * φ ω ∂μ =
      ∫ ω, g (σ^[n] (flip0 ω)) * φ (flip0 ω) ∂μ := by
    have hgm : AEStronglyMeasurable (fun ω ↦ g (σ^[n] ω) * φ ω) μ :=
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        ((Dynamics.measurePreserving_bernoulliShift.iterate n).quasiMeasurePreserving)).mul
        hφ_int.aestronglyMeasurable
    have hgm' : AEStronglyMeasurable (fun ω ↦ g (σ^[n] ω) * φ ω) (μ.map flip0) := by
      rwa [hflip_mp.map_eq]
    calc ∫ ω, g (σ^[n] ω) * φ ω ∂μ
        = ∫ ω, g (σ^[n] ω) * φ ω ∂(μ.map flip0) := by rw [hflip_mp.map_eq]
      _ = ∫ ω, g (σ^[n] (flip0 ω)) * φ (flip0 ω) ∂μ :=
        integral_map hflip_meas.aemeasurable hgm'
  have hneg : ∫ ω, g (σ^[n] (flip0 ω)) * φ (flip0 ω) ∂μ = -∫ ω, g (σ^[n] ω) * φ ω ∂μ := by
    calc ∫ ω, g (σ^[n] (flip0 ω)) * φ (flip0 ω) ∂μ
        = ∫ ω, -(g (σ^[n] ω) * φ ω) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ by
            dsimp only; rw [hshift_flip ω, hφ_flip ω, mul_neg])
      _ = -∫ ω, g (σ^[n] ω) * φ ω ∂μ := integral_neg _
  linarith [hcomp_eq, hneg]

end Witnesses

end PaperLib.MeasureTheory
