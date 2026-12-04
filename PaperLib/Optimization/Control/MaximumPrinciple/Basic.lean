module

public import PaperLib.Optimization.Conic.ProperCone
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Piecewise-`C¹` Calculus, Pontryagin Hamiltonian, and Mangasarian–Pontryagin Sufficiency

This module develops the foundational calculus and convex-sufficiency layer of continuous-time
optimal control in real Banach and Hilbert spaces along trajectories with finitely many corner
breakpoints, without synthetic bundled path or control system structures:

- Fundamental theorem of calculus for Banach-space curves differentiable off a finite breakpoint
  set (`intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset`), specialization to
  `TauCeti.IsPiecewiseC1On` (`TauCeti.IsPiecewiseC1On.integral_deriv_eq_sub`), and Hilbert-space
  piecewise integration by parts
  (`intervalIntegral.intervalIntegrable_inner_add_of_continuousOn`,
  `intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset`).
- Normal Pontryagin control Hamiltonian (`Dynamics.pontryaginHamiltonian`), piecewise admissible
  control processes (`Dynamics.IsPiecewiseAdmissibleProcess`), and the Bolza objective functional
  (`Dynamics.bolzaCost`).
- Mangasarian–Pontryagin convex sufficiency theorem with conic terminal transversality on
  `{y | y - x_ref ∈ K}` via `ProperCone.polar`
  (`Dynamics.bolzaCost_le_of_pontryagin_conic_transversality`), alongside free-endpoint (`K = ⊤`)
  and fixed-endpoint (`K = ⊥`) specializations.

## Main declarations

- `intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset`,
  `TauCeti.IsPiecewiseC1On.integral_deriv_eq_sub`,
  `intervalIntegral.intervalIntegrable_inner_add_of_continuousOn`,
  `intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset`: piecewise-`C¹` fundamental
  theorem of calculus and Hilbert-space integration by parts.
- `Dynamics.pontryaginHamiltonian`, `Dynamics.IsPiecewiseAdmissibleProcess`, `Dynamics.bolzaCost`:
  Pontryagin Hamiltonian, piecewise admissible control processes, and Bolza cost functional.
- `Dynamics.bolzaCost_le_of_pontryagin_conic_transversality`,
  `Dynamics.bolzaCost_le_of_pontryagin_free_endpoint`,
  `Dynamics.bolzaCost_le_of_pontryagin_fixed_endpoint`: Mangasarian–Pontryagin global sufficiency
  under conic, free, and fixed terminal conditions.
-/

@[expose] public section

open MeasureTheory Set

/-! ### Piecewise-`C¹` fundamental theorem of calculus and integration by parts -/

namespace intervalIntegral

/-- **Fundamental theorem of calculus off a finite breakpoint set.** If `γ : ℝ → E` into a real
Banach space is continuous on `[[a, b]]`, has derivative `g t` at every `t ∈ (min a b, max a b) \ F`
outside a finite set `F`, and `g` is Bochner interval-integrable on `a..b`, then
`∫ t in a..b, g t = γ b - γ a`. -/
theorem integral_eq_sub_of_hasDerivAt_off_finset {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {γ g : ℝ → E} {F : Finset ℝ}
    (hcont : ContinuousOn γ (uIcc a b))
    (hderiv : ∀ t ∈ Ioo (min a b) (max a b) \ (F : Set ℝ), HasDerivAt γ (g t) t)
    (hint : IntervalIntegrable g volume a b) :
    ∫ t in a..b, g t = γ b - γ a :=
  integral_eq_of_hasDerivAt_off_countable γ g F.countable_toSet hcont hderiv hint

end intervalIntegral

/-- **Fundamental theorem of calculus for piecewise-`C¹` curves.** If `γ : ℝ → E` into a real
Banach space satisfies `TauCeti.IsPiecewiseC1On γ a b`, then `∫ t in a..b, deriv γ t = γ b - γ a`.
-/
theorem TauCeti.IsPiecewiseC1On.integral_deriv_eq_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {γ : ℝ → E} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b) :
    ∫ t in a..b, deriv γ t = γ b - γ a := by
  obtain ⟨F, hF⟩ := hγ.exists_finset_differentiableAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hγ.continuousOn
    (fun t ht ↦ (hF t ht).hasDerivAt) hγ.intervalIntegrable_deriv

namespace intervalIntegral

private lemma intervalIntegrable_inner_continuousOn_left {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : ℝ} (hab : a ≤ b)
    {p v : ℝ → H} (hp : ContinuousOn p (Icc a b)) (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun t ↦ inner ℝ (p t) (v t)) volume a b := by
  refine (hv.norm.continuousOn_mul ((uIcc_of_le hab).symm ▸ hp.norm)).mono_fun' ?_
    (.of_forall fun t ↦ norm_inner_le_norm (p t) (v t))
  exact continuous_inner.comp_aestronglyMeasurable₂
    ((hp.mono (uIoc_of_le hab ▸ Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
    hv.aestronglyMeasurable_restrict_uIoc

private lemma intervalIntegrable_inner_continuousOn_right {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : ℝ} (hab : a ≤ b)
    {w x : ℝ → H} (hw : IntervalIntegrable w volume a b) (hx : ContinuousOn x (Icc a b)) :
    IntervalIntegrable (fun t ↦ inner ℝ (w t) (x t)) volume a b := by
  simpa only [real_inner_comm] using intervalIntegrable_inner_continuousOn_left hab hx hw

/-- If `x, p : ℝ → H` are continuous on `[a, b]` (`a ≤ b`) and `v, w : ℝ → H` are Bochner
interval-integrable on `a..b`, then `t ↦ inner ℝ (p t) (v t) + inner ℝ (w t) (x t)` is
interval-integrable on `a..b`. -/
theorem intervalIntegrable_inner_add_of_continuousOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : ℝ} (hab : a ≤ b)
    {x p v w : ℝ → H} (hx : ContinuousOn x (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hv : IntervalIntegrable v volume a b) (hw : IntervalIntegrable w volume a b) :
    IntervalIntegrable (fun t ↦ inner ℝ (p t) (v t) + inner ℝ (w t) (x t)) volume a b :=
  (intervalIntegrable_inner_continuousOn_left hab hp hv).add
    (intervalIntegrable_inner_continuousOn_right hab hw hx)

/-- **Integration by parts for inner products off a finite breakpoint set.** If `x, p : ℝ → H` in a
real inner product space are continuous on `[a, b]` (`a ≤ b`) and have Bochner interval-integrable
derivatives `v` and `w` off a finite set `F`, then
`∫ t in a..b, (inner ℝ (p t) (v t) + inner ℝ (w t) (x t)) =
  inner ℝ (p b) (x b) - inner ℝ (p a) (x a)`.
-/
theorem integral_inner_add_eq_sub_of_hasDerivAt_off_finset {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : ℝ} (hab : a ≤ b)
    {x p v w : ℝ → H} {F : Finset ℝ}
    (hx : ContinuousOn x (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hv : IntervalIntegrable v volume a b) (hw : IntervalIntegrable w volume a b)
    (hdx : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt x (v t) t)
    (hdp : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt p (w t) t) :
    ∫ t in a..b, (inner ℝ (p t) (v t) + inner ℝ (w t) (x t)) =
      inner ℝ (p b) (x b) - inner ℝ (p a) (x a) := by
  refine integral_eq_sub_of_hasDerivAt_off_finset (F := F) (γ := fun t ↦ inner ℝ (p t) (x t))
    ((uIcc_of_le hab).symm ▸ hp.inner hx) ?_
    (intervalIntegrable_inner_add_of_continuousOn hab hx hp hv hw)
  rw [min_eq_left hab, max_eq_right hab]
  exact fun t ht ↦ (hdp t ht).inner ℝ (hdx t ht)

end intervalIntegral

namespace Dynamics

/-! ### Pontryagin Hamiltonian, piecewise admissible processes, and Bolza cost -/

section PontryaginHamiltonianAndProcess

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The (normal) **Pontryagin control Hamiltonian**
`pontryaginHamiltonian f L t x p u = L t x u + inner ℝ p (f t x u)` associated with state dynamics
`f : ℝ → H → U → H` and running Lagrangian cost `L : ℝ → H → U → ℝ`. -/
def pontryaginHamiltonian (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ)
    (t : ℝ) (x p : H) (u : U) : ℝ :=
  L t x u + inner ℝ p (f t x u)

/-- Definitional unfolding of `Dynamics.pontryaginHamiltonian`. -/
lemma pontryaginHamiltonian_def (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) :
    pontryaginHamiltonian f L = fun t x p u ↦ L t x u + inner ℝ p (f t x u) :=
  rfl

/-- Pointwise evaluation of `Dynamics.pontryaginHamiltonian`. -/
@[simp, grind =]
lemma pontryaginHamiltonian_apply (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ)
    (t : ℝ) (x p : H) (u : U) :
    pontryaginHamiltonian f L t x p u = L t x u + inner ℝ p (f t x u) :=
  rfl

/-- At zero costate `p = 0`, the Pontryagin Hamiltonian reduces to the running cost `L t x u`. -/
lemma pontryaginHamiltonian_zero_costate (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ)
    (t : ℝ) (x : H) (u : U) :
    pontryaginHamiltonian f L t x 0 u = L t x u := by
  simp [pontryaginHamiltonian]

/-- Affine additivity rule of `pontryaginHamiltonian` in the costate `p`. -/
lemma pontryaginHamiltonian_add_costate (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ)
    (t : ℝ) (x p₁ p₂ : H) (u : U) :
    pontryaginHamiltonian f L t x (p₁ + p₂) u =
      pontryaginHamiltonian f L t x p₁ u + inner ℝ p₂ (f t x u) := by
  rw [pontryaginHamiltonian_apply, pontryaginHamiltonian_apply, inner_add_left, add_assoc]

/-- Difference of `pontryaginHamiltonian` values at two costates `p₁, p₂`. -/
lemma pontryaginHamiltonian_sub_costate (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ)
    (t : ℝ) (x p₁ p₂ : H) (u : U) :
    pontryaginHamiltonian f L t x p₁ u - pontryaginHamiltonian f L t x p₂ u =
      inner ℝ (p₁ - p₂) (f t x u) := by
  rw [pontryaginHamiltonian_apply, pontryaginHamiltonian_apply, inner_sub_left]; ring

/-- Scalar multiplication rule in the costate argument of `pontryaginHamiltonian`. -/
lemma pontryaginHamiltonian_smul_costate (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ)
    (t c : ℝ) (x p : H) (u : U) :
    pontryaginHamiltonian f L t x (c • p) u =
      (1 - c) * L t x u + c * pontryaginHamiltonian f L t x p u := by
  rw [pontryaginHamiltonian_apply, pontryaginHamiltonian_apply, inner_smul_left,
    RCLike.conj_to_real]; ring

/-- A pair `(x, u)` (`x : ℝ → H`, `u : ℝ → U`) is a **piecewise admissible control process** on
`[a, b]` for dynamics `f`, running cost `L`, control constraint set `Ω ⊆ U`, and initial state `x₀`
if `x a = x₀`, `x` is continuous on `[a, b]`, `u t ∈ Ω` on `[a, b]`, `t ↦ f t (x t) (u t)` and
`t ↦ L t (x t) (u t)` are interval-integrable on `a..b`, and `x` has derivative `f t (x t) (u t)`
off a finite breakpoint set in `(a, b)`. -/
def IsPiecewiseAdmissibleProcess (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (Ω : Set U)
    (a b : ℝ) (x₀ : H) (x : ℝ → H) (u : ℝ → U) : Prop :=
  x a = x₀ ∧ ContinuousOn x (Icc a b) ∧ (∀ t ∈ Icc a b, u t ∈ Ω) ∧
    IntervalIntegrable (fun t ↦ f t (x t) (u t)) volume a b ∧
    IntervalIntegrable (fun t ↦ L t (x t) (u t)) volume a b ∧
    ∃ F : Finset ℝ, ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt x (f t (x t) (u t)) t

/-- Definitional unfolding of `Dynamics.IsPiecewiseAdmissibleProcess`. -/
lemma isPiecewiseAdmissibleProcess_def (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (Ω : Set U)
    (a b : ℝ) (x₀ : H) (x : ℝ → H) (u : ℝ → U) :
    IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u =
      (x a = x₀ ∧ ContinuousOn x (Icc a b) ∧ (∀ t ∈ Icc a b, u t ∈ Ω) ∧
        IntervalIntegrable (fun t ↦ f t (x t) (u t)) volume a b ∧
        IntervalIntegrable (fun t ↦ L t (x t) (u t)) volume a b ∧
        ∃ F : Finset ℝ, ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt x (f t (x t) (u t)) t) :=
  rfl

/-- Unfolding equivalence for `Dynamics.IsPiecewiseAdmissibleProcess`. -/
@[simp, grind =]
lemma isPiecewiseAdmissibleProcess_iff {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U}
    {a b : ℝ} {x₀ : H} {x : ℝ → H} {u : ℝ → U} :
    IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u ↔
      x a = x₀ ∧ ContinuousOn x (Icc a b) ∧ (∀ t ∈ Icc a b, u t ∈ Ω) ∧
        IntervalIntegrable (fun t ↦ f t (x t) (u t)) volume a b ∧
        IntervalIntegrable (fun t ↦ L t (x t) (u t)) volume a b ∧
        ∃ F : Finset ℝ, ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt x (f t (x t) (u t)) t :=
  Iff.rfl

/-- Construct `IsPiecewiseAdmissibleProcess` from a `TauCeti.IsPiecewiseC1On` trajectory `x` on
`[a, b]` (`a ≤ b`) satisfying `deriv x t = f t (x t) (u t)` outside a finite set `F`. -/
theorem IsPiecewiseAdmissibleProcess.of_isPiecewiseC1On
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U} {a b : ℝ} (hab : a ≤ b)
    {x₀ : H} {x : ℝ → H} {u : ℝ → U} (hx_init : x a = x₀)
    (hx_pw : TauCeti.IsPiecewiseC1On x a b) (hu_mem : ∀ t ∈ Icc a b, u t ∈ Ω)
    (hL_int : IntervalIntegrable (fun t ↦ L t (x t) (u t)) volume a b)
    {F : Finset ℝ} (hode : ∀ t ∈ Ioo a b \ (F : Set ℝ), deriv x t = f t (x t) (u t)) :
    IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u := by
  classical
  obtain ⟨F₀, hF₀⟩ := hx_pw.exists_finset_differentiableAt
  have hcont : ContinuousOn x (Icc a b) := (uIcc_of_le hab) ▸ hx_pw.continuousOn
  have hf_int : IntervalIntegrable (fun t ↦ f t (x t) (u t)) volume a b := by
    refine hx_pw.intervalIntegrable_deriv.congr_ae ?_
    rw [uIoc_of_le hab]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    have hnot_F : ∀ᵐ t ∂volume, t ∉ (insert b F : Finset ℝ) := by
      rw [ae_iff]
      simpa only [not_not, ← Finset.mem_coe, ofPred_mem_eq] using
        (insert b F).finite_toSet.measure_zero volume
    filter_upwards [hnot_F] with t ht ht_Ioc
    exact hode t ⟨⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne fun h_eq ↦ ht (Finset.mem_insert.mpr (.inl h_eq))⟩,
      fun hmem ↦ ht (Finset.mem_insert.mpr (.inr hmem))⟩
  refine ⟨hx_init, hcont, hu_mem, hf_int, hL_int, F₀ ∪ F, fun t ht ↦ ?_⟩
  have ht_Ioo : t ∈ Ioo (min a b) (max a b) := by
    rw [min_eq_left hab, max_eq_right hab]; exact ht.1
  have ht_F₀ : t ∉ (F₀ : Set ℝ) := fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left F h))
  have ht_F : t ∉ (F : Set ℝ) := fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right F₀ h))
  rw [← hode t ⟨ht.1, ht_F⟩]
  exact (hF₀ t ⟨ht_Ioo, ht_F₀⟩).hasDerivAt

end PontryaginHamiltonianAndProcess

section BolzaCost

variable {X U : Type*}

/-- The **Bolza objective functional** `(∫ t in a..b, L t (x t) (u t)) + Φ (x b)` combining
running cost `L` over `a..b` and terminal cost `Φ` at `x b`. -/
noncomputable def bolzaCost (L : ℝ → X → U → ℝ) (Φ : X → ℝ)
    (a b : ℝ) (x : ℝ → X) (u : ℝ → U) : ℝ :=
  (∫ t in a..b, L t (x t) (u t)) + Φ (x b)

/-- Pointwise evaluation of `Dynamics.bolzaCost`. -/
@[simp, grind =]
lemma bolzaCost_apply (L : ℝ → X → U → ℝ) (Φ : X → ℝ) (a b : ℝ) (x : ℝ → X) (u : ℝ → U) :
    bolzaCost L Φ a b x u = (∫ t in a..b, L t (x t) (u t)) + Φ (x b) :=
  rfl

/-- On a degenerate horizon `a..a`, `bolzaCost` reduces to the terminal cost `Φ (x a)`. -/
lemma bolzaCost_same (L : ℝ → X → U → ℝ) (Φ : X → ℝ) (a : ℝ) (x : ℝ → X) (u : ℝ → U) :
    bolzaCost L Φ a a x u = Φ (x a) := by
  simp [bolzaCost]

end BolzaCost

/-! ### Mangasarian–Pontryagin convex sufficiency with conic terminal transversality -/

section Sufficiency

/-- **Mangasarian–Pontryagin sufficiency theorem with conic terminal transversality.** Let
`(x_star, u_star)` be a piecewise admissible control process on `[a, b]` (`a ≤ b`) whose terminal
state satisfies `x_star b - x_ref ∈ K` for a proper cone `K : ProperCone ℝ H` (equivalently
`K.proj (x_star b - x_ref) = x_star b - x_ref`). Suppose a continuous costate curve `p : ℝ → H` has
interval-integrable derivative `p'` off a finite set `F_p`, minimizes
`u ↦ pontryaginHamiltonian f L t (x_star t) (p t) u` over `Ω` on `(a, b)`, satisfies the adjoint
subgradient inequality in `x` on `(a, b)`, and satisfies conic terminal transversality
`p b - ξ ∈ K.polar` and `inner ℝ (p b - ξ) (x_star b - x_ref) = 0` for a subgradient `ξ` of `Φ` on
`{y | y - x_ref ∈ K}`. Then `(x_star, u_star)` globally minimizes `bolzaCost L Φ a b` among all
piecewise admissible processes `(x, u)` with `x b - x_ref ∈ K`. -/
theorem bolzaCost_le_of_pontryagin_conic_transversality
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Φ : H → ℝ} {Ω : Set U}
    {a b : ℝ} (hab : a ≤ b) {x₀ x_ref : H} {K : ProperCone ℝ H}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x_star u_star)
    (hterm_star : x_star b - x_ref ∈ K)
    {p p' : ℝ → H} {F_p : Finset ℝ}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Ioo a b, ∀ u ∈ Ω,
      pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hadj : ∀ t ∈ Ioo a b, ∀ (y : H), ∀ u ∈ Ω,
      -inner ℝ (p' t) (y - x_star t) ≤
        pontryaginHamiltonian f L t y (p t) u -
          pontryaginHamiltonian f L t (x_star t) (p t) u)
    {ξ : H}
    (hΦ_sub : ∀ y : H, y - x_ref ∈ K →
      inner ℝ ξ (y - x_star b) ≤ Φ y - Φ (x_star b))
    (hpolar : p b - ξ ∈ K.polar)
    (hcomp : inner ℝ (p b - ξ) (x_star b - x_ref) = 0)
    {x : ℝ → H} {u : ℝ → U}
    (hadm : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u)
    (hterm : x b - x_ref ∈ K) :
    bolzaCost L Φ a b x_star u_star ≤ bolzaCost L Φ a b x u := by
  classical
  obtain ⟨hx_star_a, hx_star_cont, -, hf_star_int, hL_star_int, F_star, hdx_star⟩ := hadm_star
  obtain ⟨hx_a, hx_cont, hu_mem, hf_int, hL_int, F_x, hdx⟩ := hadm
  let F : Finset ℝ := F_x ∪ F_star ∪ F_p
  have hx_sub_cont : ContinuousOn (fun s ↦ x s - x_star s) (Icc a b) := hx_cont.sub hx_star_cont
  have hdx_sub : ∀ t ∈ Ioo a b \ (F : Set ℝ),
      HasDerivAt (fun s ↦ x s - x_star s) (f t (x t) (u t) - f t (x_star t) (u_star t)) t :=
    fun t ht ↦ (hdx t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr
        (Finset.mem_union_left F_p (Finset.mem_union_left F_star h)))⟩).sub
      (hdx_star t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr
        (Finset.mem_union_left F_p (Finset.mem_union_right F_x h)))⟩)
  have hdp_F : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt p (p' t) t := fun t ht ↦
    hp_deriv t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right _ h))⟩
  have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
    hab hx_sub_cont hp_cont (hf_int.sub hf_star_int) hp'_int hdx_sub hdp_F
  rw [hx_a, hx_star_a, sub_self, inner_zero_right, sub_zero] at hibp
  have hint_rhs := intervalIntegral.intervalIntegrable_inner_add_of_continuousOn
    hab hx_sub_cont hp_cont (hf_int.sub hf_star_int) hp'_int
  have hrun_le : -inner ℝ (p b) (x b - x_star b) ≤
      (∫ t in a..b, L t (x t) (u t)) - ∫ t in a..b, L t (x_star t) (u_star t) := by
    rw [← intervalIntegral.integral_sub hL_int hL_star_int, ← hibp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hab hint_rhs.neg
      (hL_int.sub hL_star_int) fun t ht_Ioo ↦ ?_
    have hut : u t ∈ Ω := hu_mem t (Ioo_subset_Icc_self ht_Ioo)
    have h₁ := hmin t ht_Ioo (u t) hut
    have h₂ := hadj t ht_Ioo (x t) (u t) hut
    simp only [pontryaginHamiltonian_apply] at h₁ h₂
    linarith [inner_sub_right (𝕜 := ℝ) (p t) (f t (x t) (u t)) (f t (x_star t) (u_star t))]
  -- By Moreau cone complementarity, `x_star b - x_ref ∈ K`, `p b - ξ ∈ K.polar`, and `hcomp`
  -- certify that `x_star b - x_ref = K.proj ((x_star b - x_ref) + (p b - ξ))`, giving the
  -- obtuse-angle variational inequality against every `x b - x_ref ∈ K`.
  have hproj_eq : x_star b - x_ref = K.proj ((x_star b - x_ref) + (p b - ξ)) := by
    rw [ProperCone.eq_proj_iff, add_sub_cancel_left]
    exact ⟨hterm_star, hcomp, hpolar⟩
  have hdiff : inner ℝ (p b - ξ) (x b - x_star b) ≤ 0 := by
    have hobtuse : inner ℝ (((x_star b - x_ref) + (p b - ξ)) -
        K.proj ((x_star b - x_ref) + (p b - ξ)))
        ((x b - x_ref) - K.proj ((x_star b - x_ref) + (p b - ξ))) ≤ 0 :=
      ProperCone.inner_sub_proj_le_zero hterm
    rwa [← hproj_eq, add_sub_cancel_left, sub_sub_sub_cancel_right] at hobtuse
  have hterm_ineq : inner ℝ (p b) (x b - x_star b) ≤ Φ (x b) - Φ (x_star b) := by
    rw [inner_sub_left] at hdiff
    linarith [hΦ_sub (x b) hterm]
  simp only [bolzaCost_apply]
  linarith

/-- **Mangasarian–Pontryagin sufficiency with free right endpoint (`K = ⊤`).** When `p b = ξ` is a
global subgradient of `Φ` at `x_star b`, pointwise Hamiltonian minimization and the adjoint
subgradient inequality imply global optimality over all piecewise admissible processes. -/
theorem bolzaCost_le_of_pontryagin_free_endpoint
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Φ : H → ℝ} {Ω : Set U}
    {a b : ℝ} (hab : a ≤ b) {x₀ : H}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x_star u_star)
    {p p' : ℝ → H} {F_p : Finset ℝ}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Ioo a b, ∀ u ∈ Ω,
      pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hadj : ∀ t ∈ Ioo a b, ∀ (y : H), ∀ u ∈ Ω,
      -inner ℝ (p' t) (y - x_star t) ≤
        pontryaginHamiltonian f L t y (p t) u -
          pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hΦ_sub : ∀ y : H, inner ℝ (p b) (y - x_star b) ≤ Φ y - Φ (x_star b))
    {x : ℝ → H} {u : ℝ → U}
    (hadm : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u) :
    bolzaCost L Φ a b x_star u_star ≤ bolzaCost L Φ a b x u :=
  bolzaCost_le_of_pontryagin_conic_transversality (K := ⊤) (x_ref := 0) (ξ := p b)
    hab hadm_star trivial hp_cont hp'_int hp_deriv hmin hadj
    (fun y _ ↦ hΦ_sub y) (by simp) (by simp) hadm trivial

/-- **Mangasarian–Pontryagin sufficiency with fixed right endpoint (`K = ⊥`).** When both
`x_star b = x_ref` and `x b = x_ref`, no terminal condition on `p b` or convexity of `Φ` is needed
for global optimality among fixed-endpoint piecewise admissible processes. -/
theorem bolzaCost_le_of_pontryagin_fixed_endpoint
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Φ : H → ℝ} {Ω : Set U}
    {a b : ℝ} (hab : a ≤ b) {x₀ x_ref : H}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x_star u_star)
    (hterm_star : x_star b = x_ref)
    {p p' : ℝ → H} {F_p : Finset ℝ}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Ioo a b, ∀ u ∈ Ω,
      pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hadj : ∀ t ∈ Ioo a b, ∀ (y : H), ∀ u ∈ Ω,
      -inner ℝ (p' t) (y - x_star t) ≤
        pontryaginHamiltonian f L t y (p t) u -
          pontryaginHamiltonian f L t (x_star t) (p t) u)
    {x : ℝ → H} {u : ℝ → U}
    (hadm : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u)
    (hterm : x b = x_ref) :
    bolzaCost L Φ a b x_star u_star ≤ bolzaCost L Φ a b x u :=
  bolzaCost_le_of_pontryagin_conic_transversality (K := ⊥) (x_ref := x_ref) (ξ := 0)
    hab hadm_star (by simp [hterm_star]) hp_cont hp'_int hp_deriv hmin hadj
    (fun y hy ↦ by
      have hy_eq : y = x_ref := sub_eq_zero.mp (ClosedSubmodule.mem_bot.mp hy)
      simp [hy_eq, hterm_star])
    (by simp) (by simp [hterm_star]) hadm (by simp [hterm])

end Sufficiency

end Dynamics
