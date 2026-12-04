module

public import PaperLib.Analysis.RadonTransform.AttenuatedSlice

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex-Attenuated Chord Integrals and Degree-$0$ Injectivity on Convex Domains

This module introduces the complex-attenuated chord integral `MeasureTheory.attenuatedChordIntegral`
of a degree-$0$/degree-$1$ pair $(f_0, f_1)$ along boundary-to-boundary chords of an arbitrary
domain $M \subseteq \mathbb{R}^n$, formulates the domain-level degree-$0$ injectivity predicate
`MeasureTheory.IsAttenuatedDeg0Injective` and degree-$1$ solenoidal injectivity predicate
`MeasureTheory.IsAttenuatedDeg1SolenoidalInjective`, proves potential gauge invariance along
boundary-to-boundary chords, reduces the complex-attenuated ray slice of zero-extended data on an
open bounded convex domain to boundary-to-boundary chord integrals, and establishes unconditional
degree-$0$ complex-attenuated X-ray injectivity on every bounded open convex domain $M \subseteq
\mathbb{R}^n$ in dimension $n \ge 2$, together with positive and negative domain witnesses.

## Main declarations

- `MeasureTheory.attenuatedChordIntegral`: complex-attenuated chord integral
  $\int_0^\tau e^{i \eta s}(f_0(x + s v) + f_1(x + s v) v)\,ds$.
- `MeasureTheory.IsAttenuatedDeg0Injective`,
  `MeasureTheory.IsAttenuatedDeg1SolenoidalInjective`: domain-level degree-$0$ injectivity and
  degree-$1$ solenoidal ($s$-)injectivity predicates at real frequency $\eta$.
- `MeasureTheory.attenuatedChordIntegral_eq_zero_of_potential`: potential gauge invariance along
  boundary-to-boundary chords.
- `MeasureTheory.integrable_indicator_of_isOpen_isBounded_continuousOn`,
  `MeasureTheory.eq_Ioo_csInf_csSup_of_isOpen_bdd_convex`,
  `MeasureTheory.attenuatedRaySlice_indicator_eq_zero_of_convex`,
  `MeasureTheory.eq_zero_of_isOpen_ae_eq_zero_continuousAt`: zero-extension $L^1$ integrability,
  open convex interval characterization, convex line-slice reduction, and pointwise vanishing from
  almost-everywhere vanishing at continuity points.
- `MeasureTheory.eq_zero_on_closure_of_attenuatedChordIntegral_zero_eq_zero`,
  `MeasureTheory.isAttenuatedDeg0Injective_of_isOpen_isBounded_convex`: unconditional degree-$0$
  complex-attenuated injectivity on bounded open convex domains in dimension $n \ge 2$.
- `MeasureTheory.isAttenuatedDeg0Injective_ball`,
  `MeasureTheory.not_isAttenuatedDeg0Injective_univ`,
  `MeasureTheory.exists_nontrivial_potential_kernel_ball`,
  `MeasureTheory.not_isAttenuatedDeg1SolenoidalInjective_compl_singleton_zero`: positive and
  negative domain witnesses and nontrivial potential kernel on the unit ball.
-/

@[expose] public section

namespace MeasureTheory

section ChordDefinitionsAndGauge

open Filter InnerProductSpace
open scoped Topology

/-- Complex-attenuated chord integral
$\mathcal{C}_\eta(f_0, f_1)(x, v, \tau) = \int_0^\tau e^{i \eta s}(f_0(x + s v) +
f_1(x + s v) v)\,ds$ along initial point $x$, direction $v$, and horizon $\tau$. -/
noncomputable def attenuatedChordIntegral {n : ℕ} (η : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (x v : EuclideanSpace ℝ (Fin n)) (τ : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..τ, Complex.exp (Complex.I * η * s) * (f₀ (x + s • v) + f₁ (x + s • v) v)

/-- Function-level unfolding of `MeasureTheory.attenuatedChordIntegral`. -/
lemma attenuatedChordIntegral_def {n : ℕ} (η : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)) :
    attenuatedChordIntegral η f₀ f₁ = fun x v τ ↦
      ∫ s in (0 : ℝ)..τ,
        Complex.exp (Complex.I * η * s) * (f₀ (x + s • v) + f₁ (x + s • v) v) := rfl

/-- Pointwise evaluation of `MeasureTheory.attenuatedChordIntegral`. -/
@[simp low, grind =]
theorem attenuatedChordIntegral_apply {n : ℕ} (η : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (x v : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    attenuatedChordIntegral η f₀ f₁ x v τ =
      ∫ s in (0 : ℝ)..τ,
        Complex.exp (Complex.I * η * s) * (f₀ (x + s • v) + f₁ (x + s • v) v) := rfl

/-- At zero horizon $\tau = 0$, the complex-attenuated chord integral vanishes. -/
@[simp, grind =]
theorem attenuatedChordIntegral_zero_horizon {n : ℕ} (η : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ))
    (x v : EuclideanSpace ℝ (Fin n)) :
    attenuatedChordIntegral η f₀ f₁ x v 0 = 0 := by
  simp [attenuatedChordIntegral_apply]

/-- For identically zero data $(0, 0)$, the complex-attenuated chord integral vanishes. -/
@[simp, grind =]
theorem attenuatedChordIntegral_zero_data {n : ℕ} (η : ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    attenuatedChordIntegral η 0 0 x v τ = 0 := by
  simp [attenuatedChordIntegral_apply]

/-- A domain $M \subseteq \mathbb{R}^n$ is degree-$0$ complex-attenuated injective at real
frequency $\eta$ if every continuous function $f_0 \colon \overline{M} \to \mathbb{C}$ whose
complex-attenuated chord integrals $\mathcal{C}_\eta(f_0, 0)(x, v, \tau)$ vanish along all
boundary-to-boundary chords of $M$ vanishes identically on $\overline{M}$. -/
def IsAttenuatedDeg0Injective {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin n))) (η : ℝ) : Prop :=
  ∀ f₀ : EuclideanSpace ℝ (Fin n) → ℂ, ContinuousOn f₀ (closure M) →
    (∀ x ∈ frontier M, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∀ τ : ℝ, 0 < τ →
      (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) → x + τ • v ∈ frontier M →
      attenuatedChordIntegral η f₀ 0 x v τ = 0) →
    ∀ z ∈ closure M, f₀ z = 0

/-- Predicate-level unfolding of `MeasureTheory.IsAttenuatedDeg0Injective`. -/
lemma isAttenuatedDeg0Injective_def {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin n))) (η : ℝ) :
    IsAttenuatedDeg0Injective M η =
      ∀ f₀ : EuclideanSpace ℝ (Fin n) → ℂ, ContinuousOn f₀ (closure M) →
        (∀ x ∈ frontier M, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∀ τ : ℝ, 0 < τ →
          (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) → x + τ • v ∈ frontier M →
          attenuatedChordIntegral η f₀ 0 x v τ = 0) →
        ∀ z ∈ closure M, f₀ z = 0 := rfl

/-- Characterization of `MeasureTheory.IsAttenuatedDeg0Injective`. -/
@[simp, grind =]
theorem isAttenuatedDeg0Injective_iff {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))} {η : ℝ} :
    IsAttenuatedDeg0Injective M η ↔
      ∀ f₀ : EuclideanSpace ℝ (Fin n) → ℂ, ContinuousOn f₀ (closure M) →
        (∀ x ∈ frontier M, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∀ τ : ℝ, 0 < τ →
          (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) → x + τ • v ∈ frontier M →
          attenuatedChordIntegral η f₀ 0 x v τ = 0) →
        ∀ z ∈ closure M, f₀ z = 0 := Iff.rfl

/-- A domain $M \subseteq \mathbb{R}^n$ is degree-$1$ complex-attenuated solenoidally injective
($s$-injective) at real frequency $\eta$ if every continuous pair $(f_0, f_1)$ on $\overline{M}$
with vanishing complex-attenuated chord integrals along all boundary-to-boundary chords of $M$
admits a continuous scalar potential $p$ on $\overline{M}$ satisfying $dp = f_1$ within
$\overline{M}$ on $\overline{M}$ and on $M$, $p|_{\partial M} = 0$, and $f_0 = i \eta p$ on
$\overline{M}$. -/
def IsAttenuatedDeg1SolenoidalInjective {n : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin n))) (η : ℝ) : Prop :=
  ∀ (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)),
    ContinuousOn f₀ (closure M) → ContinuousOn f₁ (closure M) →
    (∀ x ∈ frontier M, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∀ τ : ℝ, 0 < τ →
      (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) → x + τ • v ∈ frontier M →
      attenuatedChordIntegral η f₀ f₁ x v τ = 0) →
    ∃ p : EuclideanSpace ℝ (Fin n) → ℂ,
      ContinuousOn p (closure M) ∧
      (∀ z ∈ closure M, HasFDerivWithinAt p (f₁ z) (closure M) z) ∧
      (∀ z ∈ M, HasFDerivAt p (f₁ z) z) ∧
      (∀ z ∈ frontier M, p z = 0) ∧
      (∀ z ∈ closure M, f₀ z = Complex.I * η * p z)

/-- Predicate-level unfolding of `MeasureTheory.IsAttenuatedDeg1SolenoidalInjective`. -/
lemma isAttenuatedDeg1SolenoidalInjective_def {n : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin n))) (η : ℝ) :
    IsAttenuatedDeg1SolenoidalInjective M η =
      ∀ (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
        (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)),
        ContinuousOn f₀ (closure M) → ContinuousOn f₁ (closure M) →
        (∀ x ∈ frontier M, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∀ τ : ℝ, 0 < τ →
          (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) → x + τ • v ∈ frontier M →
          attenuatedChordIntegral η f₀ f₁ x v τ = 0) →
        ∃ p : EuclideanSpace ℝ (Fin n) → ℂ,
          ContinuousOn p (closure M) ∧
          (∀ z ∈ closure M, HasFDerivWithinAt p (f₁ z) (closure M) z) ∧
          (∀ z ∈ M, HasFDerivAt p (f₁ z) z) ∧
          (∀ z ∈ frontier M, p z = 0) ∧
          (∀ z ∈ closure M, f₀ z = Complex.I * η * p z) := rfl

/-- Characterization of `MeasureTheory.IsAttenuatedDeg1SolenoidalInjective`. -/
@[simp, grind =]
theorem isAttenuatedDeg1SolenoidalInjective_iff {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} {η : ℝ} :
    IsAttenuatedDeg1SolenoidalInjective M η ↔
      ∀ (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
        (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)),
        ContinuousOn f₀ (closure M) → ContinuousOn f₁ (closure M) →
        (∀ x ∈ frontier M, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∀ τ : ℝ, 0 < τ →
          (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) → x + τ • v ∈ frontier M →
          attenuatedChordIntegral η f₀ f₁ x v τ = 0) →
        ∃ p : EuclideanSpace ℝ (Fin n) → ℂ,
          ContinuousOn p (closure M) ∧
          (∀ z ∈ closure M, HasFDerivWithinAt p (f₁ z) (closure M) z) ∧
          (∀ z ∈ M, HasFDerivAt p (f₁ z) z) ∧
          (∀ z ∈ frontier M, p z = 0) ∧
          (∀ z ∈ closure M, f₀ z = Complex.I * η * p z) := Iff.rfl

/-- Potential gauge invariance along boundary-to-boundary chords: if $f_0, p, f_1$ are continuous
on $\overline{M}$, $dp = f_1$ on $M$, $p|_{\partial M} = 0$, and $f_0 = i \eta p$ on
$\overline{M}$, then $\mathcal{C}_\eta(f_0, f_1)(x, v, \tau) = 0$ whenever $x \in \partial M$,
$\tau \ge 0$, $x + s v \in M$ on $(0, \tau)$, and $x + \tau v \in \partial M$. -/
theorem attenuatedChordIntegral_eq_zero_of_potential {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} {η : ℝ}
    {f₀ p : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    (hf₀ : ContinuousOn f₀ (closure M)) (hf₁ : ContinuousOn f₁ (closure M))
    (hp_cont : ContinuousOn p (closure M))
    (hp_fderiv : ∀ z ∈ M, HasFDerivAt p (f₁ z) z)
    (hp_bdry : ∀ z ∈ frontier M, p z = 0)
    (hf₀_eq : ∀ z ∈ closure M, f₀ z = Complex.I * η * p z)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier M) {τ : ℝ} (hτ : 0 ≤ τ)
    (h_int : ∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M)
    (hxτ : x + τ • v ∈ frontier M) :
    attenuatedChordIntegral η f₀ f₁ x v τ = 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x + s • v
  have hγ_cont : Continuous γ := by fun_prop
  have hmaps : Set.MapsTo γ (Set.Icc 0 τ) (closure M) := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hs0
    · simpa [γ] using frontier_subset_closure hx
    · rcases hs.2.eq_or_lt with rfl | hsτ
      · exact frontier_subset_closure hxτ
      · exact subset_closure (h_int s ⟨hs0, hsτ⟩)
  let G : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * η * s) * p (γ s)
  let G' : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * η * s) * (f₀ (γ s) + f₁ (γ s) v)
  have hexp_cont : Continuous (fun s : ℝ ↦ Complex.exp (Complex.I * η * s)) := by fun_prop
  have hG_cont : ContinuousOn G (Set.Icc 0 τ) :=
    hexp_cont.continuousOn.mul (hp_cont.comp hγ_cont.continuousOn hmaps)
  have hf₁v_cont : ContinuousOn (fun s : ℝ ↦ f₁ (γ s) v) (Set.Icc 0 τ) :=
    (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp_continuousOn
      (hf₁.comp hγ_cont.continuousOn hmaps)
  have hG'_cont : ContinuousOn G' (Set.Icc 0 τ) :=
    hexp_cont.continuousOn.mul ((hf₀.comp hγ_cont.continuousOn hmaps).add hf₁v_cont)
  have hd : ∀ s ∈ Set.Ioo 0 τ, HasDerivAt G (G' s) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ Complex.I * η * (r : ℂ)) (Complex.I * η) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (Complex.I * η))
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * η * r))
        (Complex.I * η * Complex.exp (Complex.I * η * s)) s := by
      convert hlin.cexp using 1; ring
    have hγ_d : HasDerivAt γ v s := by
      simpa [γ] using ((hasDerivAt_id s).smul_const v).const_add x
    have hp_d : HasDerivAt (fun r : ℝ ↦ p (γ r)) (f₁ (γ s) v) s :=
      (hp_fderiv (γ s) (h_int s hs)).comp_hasDerivAt s hγ_d
    convert hexp_d.mul hp_d using 1
    dsimp only [G']
    rw [hf₀_eq (γ s) (subset_closure (h_int s hs))]
    ring
  rw [attenuatedChordIntegral_apply]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ hG_cont hd
    (hG'_cont.intervalIntegrable_of_Icc hτ)
  dsimp only [G'] at hftc
  rw [hftc]
  simp [G, γ, hp_bdry x hx, hp_bdry (x + τ • v) hxτ]

end ChordDefinitionsAndGauge

section ConvexLineSliceAndDeg0

open Filter InnerProductSpace
open scoped Topology

/-- For any open bounded set $M \subseteq \mathbb{R}^n$, any normed group $E$, and any map
$f \colon \mathbb{R}^n \to E$ continuous on $\overline{M}$, the zero-extension
$\mathbf{1}_M f$ is Bochner integrable with respect to Lebesgue measure on $\mathbb{R}^n$. -/
theorem integrable_indicator_of_isOpen_isBounded_continuousOn {n : ℕ}
    {E : Type*} [NormedAddCommGroup E]
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : ContinuousOn f (closure M)) :
    Integrable (M.indicator f) volume :=
  ((hf.integrableOn_compact
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hM_bdd.closure)).mono_set
    subset_closure).integrable_indicator hM_open.measurableSet

/-- Every nonempty bounded open convex subset $S \subseteq \mathbb{R}$ coincides with the open
interval $(\inf S, \sup S)$. -/
theorem eq_Ioo_csInf_csSup_of_isOpen_bdd_convex {S : Set ℝ}
    (hS_ne : S.Nonempty) (hS_open : IsOpen S) (hb : BddBelow S) (ha : BddAbove S)
    (hS_conv : Convex ℝ S) :
    S = Set.Ioo (sInf S) (sSup S) := by
  refine Set.Subset.antisymm (fun s hs ↦ ?_)
    (IsConnected.Ioo_csInf_csSup_subset ⟨hS_ne, hS_conv.isPreconnected⟩ hb ha)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hS_open s hs
  have h_lo : s - δ / 2 ∈ S := hball <| by
    rw [Metric.mem_ball, Real.dist_eq]
    have hneg : s - δ / 2 - s = -(δ / 2) := by ring
    rw [hneg, abs_neg, abs_of_pos (half_pos hδ_pos)]
    linarith
  have h_hi : s + δ / 2 ∈ S := hball <| by
    rw [Metric.mem_ball, Real.dist_eq]
    have hpos : s + δ / 2 - s = δ / 2 := by ring
    rw [hpos, abs_of_pos (half_pos hδ_pos)]
    linarith
  exact ⟨(csInf_le hb h_lo).trans_lt (by linarith), (by linarith : s < s + δ / 2).trans_le
    (le_csSup ha h_hi)⟩

/-- Convex line-slice reduction: on an open bounded convex set $M \subseteq \mathbb{R}^n$, if
$\mathcal{C}_\eta(f_0, f_1)(x, v, \tau) = 0$ along all boundary-to-boundary chords of $M$ in a
unit direction $v$, then $\mathcal{I}_\eta(\mathbf{1}_M f_0, \mathbf{1}_M f_1)(v, y) = 0$ for
every $y \in \mathbb{R}^n$. -/
theorem attenuatedRaySlice_indicator_eq_zero_of_convex {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M) (η : ℝ)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)}
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (hchord : ∀ x ∈ frontier M, ∀ τ : ℝ, 0 < τ →
      (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) → x + τ • v ∈ frontier M →
      attenuatedChordIntegral η f₀ f₁ x v τ = 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    attenuatedRaySlice η (M.indicator f₀) (M.indicator f₁) v y = 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ y + s • v
  have hγ_cont : Continuous γ := by fun_prop
  let S : Set ℝ := γ ⁻¹' M
  let F : ℝ → ℂ := fun s ↦
    Complex.exp (Complex.I * η * s) * (f₀ (y + s • v) + f₁ (y + s • v) v)
  have hind_eq : (fun s : ℝ ↦
      Complex.exp (Complex.I * η * s) *
        (M.indicator f₀ (y + s • v) + M.indicator f₁ (y + s • v) v)) = S.indicator F := by
    ext s
    by_cases hs : s ∈ S
    · have hm : y + s • v ∈ M := hs
      simp [S, γ, F, Set.indicator_of_mem hm, hs]
    · have hm : y + s • v ∉ M := hs
      simp [S, γ, F, Set.indicator_of_notMem hm, hs]
  rw [attenuatedRaySlice_apply, hind_eq]
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · simp [hS_empty]
  · have hS_open : IsOpen S := hM_open.preimage hγ_cont
    have hS_conv : Convex ℝ S := fun a ha b hb α β hα hβ hαβ ↦ by
      change y + (α * a + β * b) • v ∈ M
      have hcomb : y + (α * a + β * b) • v = α • (y + a • v) + β • (y + b • v) := by
        calc
          y + (α * a + β * b) • v = (α + β) • y + (α * a) • v + (β * b) • v := by
            rw [hαβ, one_smul, add_smul, add_assoc]
          _ = α • (y + a • v) + β • (y + b • v) := by
            rw [add_smul, smul_add, smul_add, mul_smul, mul_smul]
            abel
      rw [hcomb]
      exact hM_conv ha hb hα hβ hαβ
    obtain ⟨R, hMR⟩ := hM_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    have h_abs_le : ∀ s ∈ S, |s| ≤ R + ‖y‖ := fun s hs ↦ by
      have hmem : y + s • v ∈ Metric.closedBall 0 R := hMR hs
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have htri : ‖s • v‖ ≤ ‖y + s • v‖ + ‖y‖ := by
        simpa [add_comm] using norm_sub_le (y + s • v) y
      rw [norm_smul, Real.norm_eq_abs, hv, mul_one] at htri
      linarith
    have hb : BddBelow S := ⟨-(R + ‖y‖), fun s hs ↦ by linarith [neg_le_abs s, h_abs_le s hs]⟩
    have ha : BddAbove S := ⟨R + ‖y‖, fun s hs ↦ (le_abs_self s).trans (h_abs_le s hs)⟩
    have hS_eq := eq_Ioo_csInf_csSup_of_isOpen_bdd_convex hS_ne hS_open hb ha hS_conv
    set s₁ : ℝ := sInf S
    set s₂ : ℝ := sSup S
    have hs₁₂ : s₁ < s₂ := Set.nonempty_Ioo.mp (hS_eq ▸ hS_ne)
    have hcl_S : closure S = Set.Icc s₁ s₂ := by rw [hS_eq, closure_Ioo hs₁₂.ne]
    have hcl_maps : ∀ t ∈ Set.Icc s₁ s₂, γ t ∈ closure M := fun t ht ↦ by
      have ht_cl : t ∈ closure S := by rwa [hcl_S]
      exact closure_mono (Set.image_preimage_subset γ M)
        (image_closure_subset_closure_image hγ_cont ⟨t, ht_cl, rfl⟩)
    have hx₁_fr : γ s₁ ∈ frontier M := by
      rw [frontier, hM_open.interior_eq]
      refine ⟨hcl_maps s₁ ⟨le_rfl, hs₁₂.le⟩, ?_⟩
      change s₁ ∉ S
      rw [hS_eq]
      simp
    have hx₂_fr : γ s₂ ∈ frontier M := by
      rw [frontier, hM_open.interior_eq]
      refine ⟨hcl_maps s₂ ⟨hs₁₂.le, le_rfl⟩, ?_⟩
      change s₂ ∉ S
      rw [hS_eq]
      simp
    let τ : ℝ := s₂ - s₁
    have hτ_pos : 0 < τ := sub_pos.mpr hs₁₂
    have hx₁τ : γ s₁ + τ • v = γ s₂ := by
      dsimp only [γ, τ]
      rw [add_assoc, ← add_smul, add_sub_cancel]
    have h_int : ∀ r ∈ Set.Ioo 0 τ, γ s₁ + r • v ∈ M := fun r hr ↦ by
      have hpt : γ s₁ + r • v = γ (s₁ + r) := by
        dsimp only [γ]
        rw [add_assoc, ← add_smul]
      rw [hpt]
      change s₁ + r ∈ S
      rw [hS_eq]
      exact ⟨by linarith [hr.1], by dsimp only [τ] at hr; linarith [hr.2]⟩
    rw [hS_eq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs₁₂.le]
    have hshift := intervalIntegral.integral_comp_add_right F s₁ (a := 0) (b := τ)
    rw [zero_add, sub_add_cancel] at hshift
    rw [← hshift]
    have hfactor : (fun r : ℝ ↦ F (r + s₁)) = fun r : ℝ ↦
        Complex.exp (Complex.I * η * s₁) *
          (Complex.exp (Complex.I * η * r) *
            (f₀ (γ s₁ + r • v) + f₁ (γ s₁ + r • v) v)) := by
      ext r
      dsimp only [F, γ]
      have hvec : y + (r + s₁) • v = y + s₁ • v + r • v := by
        rw [add_comm r s₁, add_smul, add_assoc]
      have hexp : Complex.exp (Complex.I * η * ((r + s₁ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * η * s₁) * Complex.exp (Complex.I * η * r) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hvec]; push_cast at hexp ⊢; rw [hexp]; ring
    rw [hfactor, intervalIntegral.integral_const_mul, ← attenuatedChordIntegral_apply,
      hchord (γ s₁) hx₁_fr τ hτ_pos h_int (hx₁τ ▸ hx₂_fr), mul_zero]

/-- If $U \subseteq \mathbb{R}^n$ is open and $g \colon \mathbb{R}^n \to E$ vanishes almost
everywhere on $U$ with respect to Lebesgue measure and is continuous at $x_0 \in U$, then
$g(x_0) = 0$. -/
theorem eq_zero_of_isOpen_ae_eq_zero_continuousAt {n : ℕ}
    {E : Type*} [NormedAddCommGroup E]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → E} (hg_ae : g =ᵐ[volume.restrict U] 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U) (hg_cont : ContinuousAt g x₀) :
    g x₀ = 0 := by
  by_contra hne
  have hnhds : U ∩ {x | g x ≠ 0} ∈ 𝓝 x₀ :=
    Filter.inter_mem (hU.mem_nhds hx₀) (hg_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hne))
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have h_ae_imp : ∀ᵐ x ∂volume, x ∈ U → g x = 0 := (ae_restrict_iff' hU.measurableSet).mp hg_ae
  have hsub : Metric.ball x₀ r ⊆ {x | ¬ (x ∈ U → g x = 0)} := fun x hx h ↦
    (hball hx).2 (h (hball hx).1)
  have hzero : volume (Metric.ball x₀ r) = 0 := measure_mono_null hsub (ae_iff.mp h_ae_imp)
  exact (Metric.measure_ball_pos volume x₀ hr_pos).ne' hzero

/-- Explicit vanishing theorem for degree-$0$ complex-attenuated chord data on bounded open convex
domains ($n \ge 2$): if $f_0$ is continuous on $\overline{M}$ and
$\mathcal{C}_\eta(f_0, 0)(x, v, \tau) = 0$ along every boundary-to-boundary chord of $M$, then
$f_0(z) = 0$ for every $z \in \overline{M}$. -/
theorem eq_zero_on_closure_of_attenuatedChordIntegral_zero_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M) {η : ℝ}
    {f₀ : EuclideanSpace ℝ (Fin n) → ℂ} (hf₀ : ContinuousOn f₀ (closure M))
    (hchord : ∀ x ∈ frontier M, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      ∀ τ : ℝ, 0 < τ → (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ M) → x + τ • v ∈ frontier M →
      attenuatedChordIntegral η f₀ 0 x v τ = 0)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ closure M) :
    f₀ z = 0 := by
  obtain ⟨R, hMR⟩ := hM_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R' : ℝ := max R 0
  have hR'_nonneg : 0 ≤ R' := le_max_right R 0
  let g₀ : EuclideanSpace ℝ (Fin n) → ℂ := M.indicator f₀
  have hg₀_int : Integrable g₀ volume :=
    integrable_indicator_of_isOpen_isBounded_continuousOn hM_open hM_bdd hf₀
  have hg₀_supp : ∀ x, x ∉ Metric.closedBall 0 R' → g₀ x = 0 := fun x hx ↦
    Set.indicator_of_notMem (fun hxM ↦ hx (Metric.closedBall_subset_closedBall (le_max_left R 0)
      (hMR hxM))) f₀
  have hslice : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v,
      attenuatedRaySlice η g₀ 0 v y = 0 := fun v hv y _ ↦ by
    have h0 : (0 : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)) =
        M.indicator 0 := by simp
    rw [h0]
    exact attenuatedRaySlice_indicator_eq_zero_of_convex hM_open hM_bdd hM_conv η hv
      (fun x hx τ hτ hint hxτ ↦ hchord x hx v hv τ hτ hint hxτ) y
  have hg₀_ae : g₀ =ᵐ[volume] 0 :=
    ae_eq_zero_of_attenuatedRaySlice_zero_eq_zero hn hR'_nonneg hg₀_int hg₀_supp hslice
  have hf₀_zero_M : Set.EqOn f₀ 0 M := fun w hw ↦ by
    have h_eq_nhds : g₀ =ᶠ[𝓝 w] f₀ :=
      Filter.eventuallyEq_of_mem (hM_open.mem_nhds hw) fun x hx ↦ Set.indicator_of_mem hx f₀
    have hg₀_cont : ContinuousAt g₀ w :=
      ((hf₀.mono subset_closure).continuousAt (hM_open.mem_nhds hw)).congr h_eq_nhds.symm
    have hw0 := eq_zero_of_isOpen_ae_eq_zero_continuousAt hM_open (ae_restrict_of_ae hg₀_ae) hw
      hg₀_cont
    simpa [g₀, Set.indicator_of_mem hw] using hw0
  exact hf₀_zero_M.of_subset_closure hf₀ continuousOn_const subset_closure Set.Subset.rfl hz

/-- Unconditional degree-$0$ complex-attenuated X-ray injectivity on every bounded open convex
domain $M \subseteq \mathbb{R}^n$ in dimension $n \ge 2$ at every real frequency $\eta \in
\mathbb{R}$. -/
theorem isAttenuatedDeg0Injective_of_isOpen_isBounded_convex {n : ℕ} (hn : 2 ≤ n)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hM_conv : Convex ℝ M) (η : ℝ) :
    IsAttenuatedDeg0Injective M η :=
  fun _ hf₀ hchord _ hz ↦
    eq_zero_on_closure_of_attenuatedChordIntegral_zero_eq_zero hn hM_open hM_bdd hM_conv hf₀
      hchord hz

end ConvexLineSliceAndDeg0

section DomainWitnesses

open InnerProductSpace

/-- Positive domain witness: every open Euclidean ball $B(x_0, R) \subseteq \mathbb{R}^n$
($n \ge 2$) is degree-$0$ complex-attenuated injective at every real frequency $\eta$. -/
theorem isAttenuatedDeg0Injective_ball {n : ℕ} (hn : 2 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R η : ℝ) :
    IsAttenuatedDeg0Injective (Metric.ball x₀ R) η :=
  isAttenuatedDeg0Injective_of_isOpen_isBounded_convex hn Metric.isOpen_ball
    Metric.isBounded_ball (convex_ball x₀ R) η

/-- Negative domain witness: for every $n \ge 0$ and $\eta \in \mathbb{R}$, the unbounded domain
$M = \mathbb{R}^n$ is not degree-$0$ complex-attenuated injective at frequency $\eta$. -/
theorem not_isAttenuatedDeg0Injective_univ (n : ℕ) (η : ℝ) :
    ¬ IsAttenuatedDeg0Injective (Set.univ : Set (EuclideanSpace ℝ (Fin n))) η := by
  intro h
  have h1 := h (fun _ ↦ (1 : ℂ)) continuousOn_const
    (fun x hx ↦ by simp [frontier_univ] at hx) 0 (by simp)
  exact one_ne_zero h1

/-- Nontrivial potential kernel witness on the open unit ball ($n \ge 1$): there exist continuous
maps $f_0 \colon \mathbb{R}^n \to \mathbb{C}$ and
$f_1 \colon \mathbb{R}^n \to \mathcal{L}(\mathbb{R}^n, \mathbb{C})$ on $\overline{B(0, 1)}$
with $f_1 \not\equiv 0$ on $B(0, 1)$ whose complex-attenuated chord integrals vanish along all
boundary-to-boundary chords of $B(0, 1)$. -/
theorem exists_nontrivial_potential_kernel_ball {n : ℕ} (hn : 1 ≤ n) (η : ℝ) :
    ∃ (f₀ : EuclideanSpace ℝ (Fin n) → ℂ)
      (f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)),
      ContinuousOn f₀ (Metric.closedBall 0 1) ∧
      ContinuousOn f₁ (Metric.closedBall 0 1) ∧
      (∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, f₁ x ≠ 0) ∧
      ∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1),
        ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∀ τ : ℝ, 0 < τ →
          (∀ s ∈ Set.Ioo 0 τ, x + s • v ∈ Metric.ball 0 1) →
          x + τ • v ∈ frontier (Metric.ball 0 1) →
          attenuatedChordIntegral η f₀ f₁ x v τ = 0 := by
  let p : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ ((1 - ‖x‖ ^ 2 : ℝ) : ℂ)
  let f₀ : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ Complex.I * η * p x
  let f₁ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) :=
    fun x ↦ Complex.ofRealCLM.comp (-(2 • innerSL ℝ x))
  have hp_cont : Continuous p := by fun_prop
  have hf₀_cont : Continuous f₀ := by fun_prop
  have hf₁_cont : Continuous f₁ := by
    change Continuous ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) ℝ ℂ
      Complex.ofRealCLM) ∘ fun x ↦ -(2 • innerSL ℝ x))
    fun_prop
  have hp_fderiv : ∀ z : EuclideanSpace ℝ (Fin n), HasFDerivAt p (f₁ z) z := fun z ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hc) fun h hh ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hdiff : p (z + h) - p z - f₁ z h = -(((‖h‖ ^ 2 : ℝ) : ℂ)) := by
      dsimp only [p, f₁]
      simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply, innerSL_apply_apply,
        Complex.ofRealCLM_apply]
      rw [norm_add_sq_real]
      push_cast
      ring
    rw [hdiff, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  refine ⟨f₀, f₁, hf₀_cont.continuousOn, hf₁_cont.continuousOn, ?_, ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    let x₀ : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • e₀
    refine ⟨x₀, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      simp [x₀, e₀, norm_smul]
      norm_num
    · intro hzero
      have heval : f₁ x₀ e₀ = 0 := by rw [hzero]; rfl
      have hval : f₁ x₀ e₀ = (-1 : ℂ) := by
        simp [f₁, x₀, e₀]
      rw [hval] at heval
      exact neg_ne_zero.mpr one_ne_zero heval
  · intro x hx v _ τ hτ hint hxτ
    refine attenuatedChordIntegral_eq_zero_of_potential hf₀_cont.continuousOn
      hf₁_cont.continuousOn hp_cont.continuousOn (fun z _ ↦ hp_fderiv z) (fun z hz ↦ ?_)
      (fun _ _ ↦ rfl) hx hτ.le hint hxτ
    have hz_sph : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rwa [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero] at hz
    rw [Metric.mem_sphere, dist_zero_right] at hz_sph
    simp [p, hz_sph]

/-- Negative domain witness: for every $n \ge 1$ and $\eta \in \mathbb{R}$, the punctured
non-convex domain $M = \mathbb{R}^n \setminus \{0\}$ is not degree-$1$ complex-attenuated
solenoidally injective at frequency $\eta$. -/
theorem not_isAttenuatedDeg1SolenoidalInjective_compl_singleton_zero {n : ℕ} (hn : 1 ≤ n)
    (η : ℝ) :
    ¬ IsAttenuatedDeg1SolenoidalInjective ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ) η := by
  let M : Set (EuclideanSpace ℝ (Fin n)) := {(0 : EuclideanSpace ℝ (Fin n))}ᶜ
  have hM_open : IsOpen M := isOpen_compl_singleton
  have h0_cl : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure M := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    refine ⟨(ε / 2) • e₀, ?_, ?_⟩
    · change (ε / 2) • e₀ ≠ 0
      intro h0
      have hnorm : ‖(ε / 2) • e₀‖ = 0 := by rw [h0, norm_zero]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε)] at hnorm
      simp [e₀] at hnorm
      linarith
    · rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      simp [e₀]
      linarith
  have h0_fr : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier M := by
    rw [frontier, hM_open.interior_eq]
    exact ⟨h0_cl, fun h ↦ h rfl⟩
  have hfr_eq : ∀ z ∈ frontier M, z = 0 := fun z hz ↦ by
    rw [frontier, hM_open.interior_eq] at hz
    exact Classical.not_not.mp hz.2
  intro h
  obtain ⟨p, _, _, _, hp_bdry, hp_eq⟩ := h (fun _ ↦ (1 : ℂ)) 0 continuousOn_const
    continuousOn_const fun x hx v hv τ hτ _ hxτ ↦ by
      have hx0 : x = 0 := hfr_eq x hx
      have hxτ0 : x + τ • v = 0 := hfr_eq (x + τ • v) hxτ
      rw [hx0, zero_add] at hxτ0
      have hnorm : ‖τ • v‖ = 0 := by rw [hxτ0, norm_zero]
      rw [norm_smul, Real.norm_eq_abs, hv, mul_one, abs_of_pos hτ] at hnorm
      linarith
  have h1 : (1 : ℂ) = Complex.I * η * p 0 := hp_eq 0 h0_cl
  rw [hp_bdry 0 h0_fr, mul_zero] at h1
  exact one_ne_zero h1

end DomainWitnesses

end MeasureTheory
