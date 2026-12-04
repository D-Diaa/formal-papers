module

public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.Analysis.Viscosity.HamiltonJacobi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.PDE.HopfLax.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Extrema
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Evolutive Hamilton--Jacobi Cauchy Solutions and the Implicit Formula

Domain-level Cauchy viscosity solution predicates (`PDE.IsEvolutiveHJCauchySolutionOn`,
`PDE.IsEvolutiveHJCauchySolution`), the Hopf--Lax Cauchy extension (`PDE.hopfLaxCauchy`), the
implicit Hamilton--Jacobi solution residual (`PDE.implicitHJResidual`,
`PDE.SatisfiesImplicitHJFormula`), unconditional superlinear Hopf--Lax existence, continuity,
initial-value convergence, and Rademacher almost-everywhere implicit representation theorems, plus
the conditional hypothesis `PDE.ImplicitFormulaViscosityHypothesis` for general viscosity solutions
and non-vacuity / sharpness witnesses in `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

- **Cauchy viscosity solutions and Hopf--Lax extension**:
  `PDE.IsEvolutiveHJCauchySolutionOn`, `PDE.IsEvolutiveHJCauchySolution`, `PDE.hopfLaxCauchy`,
  and `PDE.isEvolutiveHJSolutionOn_of_action`.
- **Implicit formula & superlinear Hopf--Lax theory**:
  `PDE.implicitHJResidual`, `PDE.SatisfiesImplicitHJFormula`,
  `PDE.fenchelConjugate_ne_top_of_superlinear`, `PDE.hopfLax_exists_min_of_superlinear`,
  `PDE.lowerSemicontinuousOn_hopfLax_of_superlinear`, `PDE.continuousOn_hopfLax_of_superlinear`,
  `PDE.tendsto_hopfLax_zero_of_superlinear`, `PDE.hopfLaxCauchy_isEvolutiveHJCauchySolution`,
  `PDE.hopfLax_lipschitzWith`, `PDE.hopfLaxCauchy_lipschitzWith`.
- **Unconditional Rademacher a.e. implicit formula**:
  `PDE.hopfLax_satisfiesImplicitHJFormula_of_hasFDerivAt`,
  `PDE.hopfLax_satisfiesImplicitHJFormula_ae`, `PDE.hopfLax_halfNormSq_locallyLipschitzOn`,
  `PDE.hopfLax_halfNormSq_exists_min`, `PDE.hopfLax_halfNormSq_satisfiesImplicitHJFormula_ae`,
  `PDE.hopfLax_halfNormSq_isEvolutiveHJCauchySolution`.
- **Preprint hypothesis and witnesses**:
  `PDE.ImplicitFormulaViscosityHypothesis`, `PDE.satisfiesImplicitHJFormula_ae_of_hypothesis`,
  `PDE.hopfLax_halfNormSq_satisfies_implicitFormula`,
  `PDE.exists_implicitFormula_halfNormSq_fin1`,
  `PDE.not_isEvolutiveHJCauchySolution_piecewise_const_fin1`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient RealInnerProductSpace

namespace PDE

/-! ### 1. Evolutive Hamilton--Jacobi Cauchy Solutions -/

section CauchySolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `u` is a viscosity solution to the evolutive Hamilton--Jacobi Cauchy problem
`∂ₜ u + h(∇ₓ u) = 0` on `(0, t_f) × Ω` with initial datum `g` on `Ω`: `u` is jointly
continuous on `(0, t_f) × Ω`, solves the PDE in the Crandall--Lions sense on `(0, t_f) × Ω`,
agrees with `g` at `t = 0` on `Ω`, and converges to `g x` along `(0, t_f) × Ω` at every
continuity point `x ∈ Ω` of `g`. -/
def IsEvolutiveHJCauchySolutionOn (Ω : Set E) (h : E → ℝ) (t_f : ℝ) (g : E → ℝ)
    (u : ℝ → E → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.Ioo 0 t_f ×ˢ Ω) ∧
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ h p) (Set.Ioo 0 t_f) Ω u ∧
    (∀ x ∈ Ω, u 0 x = g x) ∧
    ∀ x ∈ Ω, ContinuousWithinAt g Ω x →
      Filter.Tendsto (Function.uncurry u) (𝓝[Set.Ioo 0 t_f ×ˢ Ω] (0, x)) (𝓝 (g x))

/-- Unapplied definitional unfolding for `PDE.IsEvolutiveHJCauchySolutionOn`. -/
theorem isEvolutiveHJCauchySolutionOn_def (Ω : Set E) (h : E → ℝ) (t_f : ℝ) (g : E → ℝ)
    (u : ℝ → E → ℝ) :
    IsEvolutiveHJCauchySolutionOn Ω h t_f g u =
      (ContinuousOn (Function.uncurry u) (Set.Ioo 0 t_f ×ˢ Ω) ∧
        TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ h p) (Set.Ioo 0 t_f) Ω u ∧
        (∀ x ∈ Ω, u 0 x = g x) ∧
        ∀ x ∈ Ω, ContinuousWithinAt g Ω x →
          Filter.Tendsto (Function.uncurry u) (𝓝[Set.Ioo 0 t_f ×ˢ Ω] (0, x)) (𝓝 (g x))) := by
  rw [IsEvolutiveHJCauchySolutionOn]

/-- Equivalence characterization for `PDE.IsEvolutiveHJCauchySolutionOn`. -/
@[simp, grind =]
theorem isEvolutiveHJCauchySolutionOn_iff {Ω : Set E} {h : E → ℝ} {t_f : ℝ} {g : E → ℝ}
    {u : ℝ → E → ℝ} :
    IsEvolutiveHJCauchySolutionOn Ω h t_f g u ↔
      ContinuousOn (Function.uncurry u) (Set.Ioo 0 t_f ×ˢ Ω) ∧
        TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ h p) (Set.Ioo 0 t_f) Ω u ∧
        (∀ x ∈ Ω, u 0 x = g x) ∧
        ∀ x ∈ Ω, ContinuousWithinAt g Ω x →
          Filter.Tendsto (Function.uncurry u) (𝓝[Set.Ioo 0 t_f ×ˢ Ω] (0, x)) (𝓝 (g x)) := by
  rw [IsEvolutiveHJCauchySolutionOn]

/-- Open-subdomain monotonicity for `PDE.IsEvolutiveHJCauchySolutionOn`. -/
theorem IsEvolutiveHJCauchySolutionOn.mono {Ω Ω' : Set E} {h : E → ℝ} {t_f t_f' : ℝ}
    {g : E → ℝ} {u : ℝ → E → ℝ} (hu : IsEvolutiveHJCauchySolutionOn Ω h t_f g u)
    (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) (ht : t_f' ≤ t_f) :
    IsEvolutiveHJCauchySolutionOn Ω' h t_f' g u := by
  rcases isEvolutiveHJCauchySolutionOn_iff.1 hu with ⟨hcont, hpde, h0, htend⟩
  have hIsub : Set.Ioo (0 : ℝ) t_f' ⊆ Set.Ioo 0 t_f := Set.Ioo_subset_Ioo_right ht
  have hprod : Set.Ioo (0 : ℝ) t_f' ×ˢ Ω' ⊆ Set.Ioo 0 t_f ×ˢ Ω := Set.prod_mono hIsub hsub
  refine isEvolutiveHJCauchySolutionOn_iff.2 ⟨hcont.mono hprod,
    hpde.mono (isOpen_Ioo.prod hΩ') hIsub hsub, fun x hx ↦ h0 x (hsub hx), fun x hx hcg ↦ ?_⟩
  have hcgΩ : ContinuousWithinAt g Ω x :=
    (hcg.continuousAt (hΩ'.mem_nhds hx)).continuousWithinAt
  exact (htend x (hsub hx) hcgΩ).mono_left (nhdsWithin_mono (0, x) hprod)

/-- Whenever `g` is continuous on an open domain `Ω`, an evolutive Hamilton--Jacobi Cauchy
solution on `(0, t_f) × Ω` is jointly continuous on `[0, t_f) × Ω`. -/
theorem IsEvolutiveHJCauchySolutionOn.continuousOn_Ico {Ω : Set E} {h : E → ℝ} {t_f : ℝ}
    {g : E → ℝ} {u : ℝ → E → ℝ} (hu : IsEvolutiveHJCauchySolutionOn Ω h t_f g u)
    (hΩ : IsOpen Ω) (hg : ContinuousOn g Ω) :
    ContinuousOn (Function.uncurry u) (Set.Ico 0 t_f ×ˢ Ω) := by
  rcases isEvolutiveHJCauchySolutionOn_iff.1 hu with ⟨hcont, _, h0, htend⟩
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hsplit : Set.Ico (0 : ℝ) t_f ×ˢ Ω = (Set.Ioo 0 t_f ×ˢ Ω) ∪ ({(0 : ℝ)} ×ˢ Ω) := by
      ext ⟨s, y⟩; simp only [Set.mem_prod, Set.mem_Ico, Set.mem_Ioo, Set.mem_union,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hs0, hst⟩, hy⟩; rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · exact Or.inr ⟨rfl, hy⟩
        · exact Or.inl ⟨⟨hs_pos, hst⟩, hy⟩
      · rintro (⟨⟨hs0, hst⟩, hy⟩ | ⟨rfl, hy⟩)
        · exact ⟨⟨hs0.le, hst⟩, hy⟩
        · exact ⟨⟨le_rfl, ht.2⟩, hy⟩
    have hlim0 : Filter.Tendsto (Function.uncurry u) (𝓝[{(0 : ℝ)} ×ˢ Ω] (0, x)) (𝓝 (g x)) := by
      have hsnd : Filter.Tendsto Prod.snd (𝓝[{(0 : ℝ)} ×ˢ Ω] ((0 : ℝ), x)) (𝓝[Ω] x) :=
        continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun _ hq ↦ hq.2
      have hlim_g : Filter.Tendsto (fun q : ℝ × E ↦ g q.2)
          (𝓝[{(0 : ℝ)} ×ˢ Ω] (0, x)) (𝓝 (g x)) :=
        (hg x hx).tendsto.comp hsnd
      refine hlim_g.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq0 : q.1 = 0 := hq.1
      change g q.2 = Function.uncurry u q
      rw [Function.uncurry_apply_pair, hq0, h0 q.2 hq.2]
    rw [ContinuousWithinAt, Function.uncurry_apply_pair, h0 x hx, hsplit, nhdsWithin_union]
    exact (htend x hx (hg x hx)).sup hlim0
  · exact (hcont.continuousAt ((isOpen_Ioo.prod hΩ).mem_nhds ⟨⟨ht_pos, ht.2⟩, hx⟩))
      |>.continuousWithinAt

/-- Conversely, a viscosity solution on `(0, t_f) × Ω` that is jointly continuous on
`[0, t_f) × Ω` and satisfies `u 0 = g` on `Ω` is an `IsEvolutiveHJCauchySolutionOn`. -/
theorem IsEvolutiveHJCauchySolutionOn.of_continuousOn_Ico {Ω : Set E} {h : E → ℝ} {t_f : ℝ}
    {g : E → ℝ} {u : ℝ → E → ℝ}
    (hc : ContinuousOn (Function.uncurry u) (Set.Ico 0 t_f ×ˢ Ω))
    (hs : TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ h p) (Set.Ioo 0 t_f) Ω u)
    (h0 : ∀ x ∈ Ω, u 0 x = g x) :
    IsEvolutiveHJCauchySolutionOn Ω h t_f g u := by
  have hsub : Set.Ioo (0 : ℝ) t_f ×ˢ Ω ⊆ Set.Ico 0 t_f ×ˢ Ω :=
    Set.prod_mono Set.Ioo_subset_Ico_self Subset.rfl
  refine isEvolutiveHJCauchySolutionOn_iff.2 ⟨hc.mono hsub, hs, h0, fun x hx _ ↦ ?_⟩
  by_cases htf : 0 < t_f
  · have hmem : (0, x) ∈ Set.Ico (0 : ℝ) t_f ×ˢ Ω := ⟨⟨le_rfl, htf⟩, hx⟩
    have htend : Filter.Tendsto (Function.uncurry u) (𝓝[Set.Ico 0 t_f ×ˢ Ω] (0, x))
        (𝓝 (Function.uncurry u (0, x))) := hc (0, x) hmem
    rw [Function.uncurry_apply_pair, h0 x hx] at htend
    exact htend.mono_left (nhdsWithin_mono (0, x) hsub)
  · rw [Set.Ioo_eq_empty (by linarith : ¬ (0 : ℝ) < t_f), Set.empty_prod, nhdsWithin_empty]
    exact tendsto_bot

/-- Global spatial specialization of `PDE.IsEvolutiveHJCauchySolutionOn` (`Ω = Set.univ`). -/
def IsEvolutiveHJCauchySolution (h : E → ℝ) (t_f : ℝ) (g : E → ℝ) (u : ℝ → E → ℝ) : Prop :=
  IsEvolutiveHJCauchySolutionOn Set.univ h t_f g u

/-- Unapplied definitional unfolding for `PDE.IsEvolutiveHJCauchySolution`. -/
theorem isEvolutiveHJCauchySolution_def (h : E → ℝ) (t_f : ℝ) (g : E → ℝ) (u : ℝ → E → ℝ) :
    IsEvolutiveHJCauchySolution h t_f g u =
      IsEvolutiveHJCauchySolutionOn Set.univ h t_f g u := by
  rw [IsEvolutiveHJCauchySolution]

/-- Equivalence characterization for `PDE.IsEvolutiveHJCauchySolution`. -/
@[simp, grind =]
theorem isEvolutiveHJCauchySolution_iff {h : E → ℝ} {t_f : ℝ} {g : E → ℝ} {u : ℝ → E → ℝ} :
    IsEvolutiveHJCauchySolution h t_f g u ↔
      ContinuousOn (Function.uncurry u) (Set.Ioo 0 t_f ×ˢ Set.univ) ∧
        TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ h p) (Set.Ioo 0 t_f) Set.univ u ∧
        (∀ x, u 0 x = g x) ∧
        ∀ x, ContinuousAt g x →
          Filter.Tendsto (Function.uncurry u) (𝓝[Set.Ioo 0 t_f ×ˢ Set.univ] (0, x)) (𝓝 (g x)) := by
  simp [IsEvolutiveHJCauchySolution, IsEvolutiveHJCauchySolutionOn, continuousWithinAt_univ]

/-- Global version of `PDE.IsEvolutiveHJCauchySolutionOn.continuousOn_Ico`. -/
theorem IsEvolutiveHJCauchySolution.continuousOn_Ico {h : E → ℝ} {t_f : ℝ} {g : E → ℝ}
    {u : ℝ → E → ℝ} (hu : IsEvolutiveHJCauchySolution h t_f g u) (hg : Continuous g) :
    ContinuousOn (Function.uncurry u) (Set.Ico 0 t_f ×ˢ Set.univ) :=
  IsEvolutiveHJCauchySolutionOn.continuousOn_Ico hu isOpen_univ hg.continuousOn

/-- Global version of `PDE.IsEvolutiveHJCauchySolutionOn.of_continuousOn_Ico`. -/
theorem IsEvolutiveHJCauchySolution.of_continuousOn_Ico {h : E → ℝ} {t_f : ℝ} {g : E → ℝ}
    {u : ℝ → E → ℝ} (hc : ContinuousOn (Function.uncurry u) (Set.Ico 0 t_f ×ˢ Set.univ))
    (hs : TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ h p) (Set.Ioo 0 t_f) Set.univ u)
    (h0 : ∀ x, u 0 x = g x) :
    IsEvolutiveHJCauchySolution h t_f g u :=
  IsEvolutiveHJCauchySolutionOn.of_continuousOn_Ico hc hs fun x _ ↦ h0 x

end CauchySolution

section HopfLaxCauchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cauchy-problem extension of `TauCeti.hopfLax` taking exact initial value `g x` at `t = 0`. -/
def hopfLaxCauchy (ℓ g : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  if t = 0 then g x else TauCeti.hopfLax ℓ g t x

/-- Unapplied definitional equality for `PDE.hopfLaxCauchy`. -/
theorem hopfLaxCauchy_def :
    (hopfLaxCauchy : (E → ℝ) → (E → ℝ) → ℝ → E → ℝ) =
      fun ℓ g t x ↦ if t = 0 then g x else TauCeti.hopfLax ℓ g t x := by
  ext ℓ g t x; rw [hopfLaxCauchy]

/-- At `t = 0`, `PDE.hopfLaxCauchy` equals the initial datum `g`. -/
@[simp] theorem hopfLaxCauchy_zero (ℓ g : E → ℝ) (x : E) : hopfLaxCauchy ℓ g 0 x = g x :=
  ite_eq_left_iff.2 fun h ↦ (h rfl).elim

/-- For `t ≠ 0`, `PDE.hopfLaxCauchy` agrees with `TauCeti.hopfLax`. -/
@[simp] theorem hopfLaxCauchy_of_ne_zero (ℓ g : E → ℝ) {t : ℝ} (ht : t ≠ 0) (x : E) :
    hopfLaxCauchy ℓ g t x = TauCeti.hopfLax ℓ g t x :=
  ite_eq_right_iff.2 fun h ↦ (ht h).elim

/-- On `(0, t_f) ×ˢ Ω`, `Function.uncurry (PDE.hopfLaxCauchy ℓ g)` agrees with
`Function.uncurry (TauCeti.hopfLax ℓ g)`. -/
theorem hopfLaxCauchy_eqOn_hopfLax (ℓ g : E → ℝ) (t_f : ℝ) (Ω : Set E) :
    Set.EqOn (Function.uncurry (hopfLaxCauchy ℓ g)) (Function.uncurry (TauCeti.hopfLax ℓ g))
      (Set.Ioo 0 t_f ×ˢ Ω) := fun q hq ↦
  hopfLaxCauchy_of_ne_zero ℓ g hq.1.1.ne' q.2

end HopfLaxCauchy

/-! ### 2. Implicit Formula Residual and Action Viscosity Theorem -/

section ImplicitResidual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Residual of the implicit Hamilton--Jacobi solution formula:
`u t x + t * h (∇ₓ u t x) - t * ⟪∇ₓ u t x, ∇ h (∇ₓ u t x)⟫ - g (x - t • ∇ h (∇ₓ u t x))`. -/
def implicitHJResidual (h g : E → ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  u t x + t * h (gradient (u t) x) -
    t * ⟪gradient (u t) x, gradient h (gradient (u t) x)⟫ -
    g (x - t • gradient h (gradient (u t) x))

/-- Unapplied definitional equality for `PDE.implicitHJResidual`. -/
theorem implicitHJResidual_def :
    (implicitHJResidual : (E → ℝ) → (E → ℝ) → (ℝ → E → ℝ) → ℝ → E → ℝ) =
      fun h g u t x ↦ u t x + t * h (gradient (u t) x) -
        t * ⟪gradient (u t) x, gradient h (gradient (u t) x)⟫ -
        g (x - t • gradient h (gradient (u t) x)) := by
  ext h g u t x; rw [implicitHJResidual]

/-- Evaluation lemma for `PDE.implicitHJResidual`. -/
@[simp] theorem implicitHJResidual_apply (h g : E → ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    implicitHJResidual h g u t x =
      u t x + t * h (gradient (u t) x) -
        t * ⟪gradient (u t) x, gradient h (gradient (u t) x)⟫ -
        g (x - t • gradient h (gradient (u t) x)) := by
  rw [implicitHJResidual]

/-- `u` satisfies the implicit Hamilton--Jacobi solution formula at `(t, x)`. -/
def SatisfiesImplicitHJFormula (h g : E → ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E) : Prop :=
  implicitHJResidual h g u t x = 0

/-- Definitional equality for `PDE.SatisfiesImplicitHJFormula`. -/
theorem satisfiesImplicitHJFormula_def (h g : E → ℝ) (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    SatisfiesImplicitHJFormula h g u t x = (implicitHJResidual h g u t x = 0) := by
  rw [SatisfiesImplicitHJFormula]

/-- Logical equivalence for `PDE.SatisfiesImplicitHJFormula`. -/
@[simp] theorem satisfiesImplicitHJFormula_iff {h g : E → ℝ} {u : ℝ → E → ℝ} {t : ℝ} {x : E} :
    SatisfiesImplicitHJFormula h g u t x ↔ implicitHJResidual h g u t x = 0 := by
  rw [SatisfiesImplicitHJFormula]

private lemma uncurry_deriv_ray {φ : ℝ → E → ℝ} {t₀ a : ℝ} {x₀ w : E}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀)) :
    HasDerivAt (fun r : ℝ ↦ φ (t₀ + a * r) (x₀ + r • w))
      (a * deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, w⟫) 0 := by
  have h1 : HasDerivAt (fun r : ℝ ↦ t₀ + a * r) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add t₀
  have h2 : HasDerivAt (fun r : ℝ ↦ x₀ + r • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x₀
  have hpath : HasDerivAt (fun r : ℝ ↦ (t₀ + a * r, x₀ + r • w)) (a, w) 0 := by
    simpa using (h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt
  have hφ0 : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (t₀, x₀))
      (t₀ + a * 0, x₀ + (0 : ℝ) • w) := by simpa using hφ.hasFDerivAt
  have hdt : deriv (fun t ↦ φ t x₀) t₀ = fderiv ℝ (Function.uncurry φ) (t₀, x₀) (1, 0) :=
    (show HasDerivAt (Function.uncurry φ ∘ fun t ↦ (t, x₀)) _ t₀ from
      hφ.hasFDerivAt.comp_hasDerivAt t₀ (by simpa using ((hasDerivAt_id t₀).hasFDerivAt.prodMk
        (hasDerivAt_const t₀ x₀).hasFDerivAt).hasDerivAt)).deriv
  have hdx : ⟪gradient (φ t₀) x₀, w⟫ = fderiv ℝ (Function.uncurry φ) (t₀, x₀) (0, w) := by
    have hx : HasFDerivAt (φ t₀)
        ((fderiv ℝ (Function.uncurry φ) (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x₀ :=
      hφ.hasFDerivAt.comp x₀ ((hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀))
    rw [← InnerProductSpace.toDual_apply_apply, gradient, LinearIsometryEquiv.apply_symm_apply,
      hx.fderiv]; simp
  rw [show a * deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, w⟫ =
      fderiv ℝ (Function.uncurry φ) (t₀, x₀) (a, w) by
    rw [show ((a, w) : ℝ × E) = a • ((1, 0) : ℝ × E) + ((0, w) : ℝ × E) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, hdt, hdx]]
  exact hφ0.comp_hasDerivAt 0 hpath

omit [CompleteSpace E] in
private lemma convexOn_action_slice {L : E → ℝ} (hLc : ConvexOn ℝ Set.univ L) {t : ℝ}
    (ht : 0 ≤ t) (c : ℝ) (y : E) :
    ConvexOn ℝ Set.univ (fun z : E ↦ c + t * L (t⁻¹ • (z - y))) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : t⁻¹ • (a • x₁ + b • x₂ - y) = a • (t⁻¹ • (x₁ - y)) + b • (t⁻¹ • (x₂ - y)) := by
    calc t⁻¹ • (a • x₁ + b • x₂ - y) = t⁻¹ • (a • x₁ + b • x₂ - (a + b) • y) := by
          rw [hab, one_smul]
      _ = t⁻¹ • (a • (x₁ - y) + b • (x₂ - y)) := by
          congr 1; rw [add_smul, smul_sub, smul_sub]; abel
      _ = _ := by rw [smul_add, smul_comm t⁻¹ a, smul_comm t⁻¹ b]
  have hconv := hLc.2 (mem_univ (t⁻¹ • (x₁ - y))) (mem_univ (t⁻¹ • (x₂ - y))) ha hb hab
  dsimp only; rw [hlin, smul_eq_mul, smul_eq_mul]; rw [smul_eq_mul, smul_eq_mul] at hconv
  linarith [mul_le_mul_of_nonneg_left hconv ht,
    show a * c + b * c = c by rw [← add_mul, hab, one_mul]]

/-- Action-envelope criterion for Crandall--Lions evolutive Hamilton--Jacobi viscosity solutions:
if `u` satisfies the sub-dynamic programming inequality along all velocities `w : E` and attains an
optimal action trajectory `(y, c)` at every `(t, x) ∈ (0, t_f) × E`, then `u` is a viscosity
solution to `∂ₜ u + (legendreHamiltonian L)(∇ₓ u) = 0` on `(0, t_f) × E`. -/
theorem isEvolutiveHJSolutionOn_of_action {L : E → ℝ} {t_f : ℝ} {u : ℝ → E → ℝ}
    (hLc : ConvexOn ℝ Set.univ L)
    (hsub : ∀ {s r : ℝ}, s ∈ Set.Ioo 0 t_f → 0 ≤ r → s + r < t_f → ∀ x w : E,
      u (s + r) (x + r • w) ≤ u s x + r * L w)
    (hmin : ∀ t ∈ Set.Ioo 0 t_f, ∀ x : E, ∃ (y : E) (c : ℝ),
      u t x = c + t * L (t⁻¹ • (x - y)) ∧
      ∀ s ∈ Set.Ioo 0 t_f, ∀ z : E, u s z ≤ c + s * L (s⁻¹ • (z - y))) :
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ TauCeti.PDE.legendreHamiltonian L p)
      (Set.Ioo 0 t_f) Set.univ u := by
  have hIΩ : IsOpen (Set.Ioo (0 : ℝ) t_f ×ˢ (Set.univ : Set E)) := isOpen_Ioo.prod isOpen_univ
  refine TauCeti.PDE.isEvolutiveHJSolutionOn_iff.2 ⟨?_, ?_⟩
  · rw [TauCeti.PDE.isEvolutiveHJSubsolutionOn_iff]; intro t₀ x₀ φ hφ ht
    rcases TauCeti.PDE.touchesEvoFromAboveOn_iff.1 ht with ⟨ht₀, _, h_eq, h_le⟩
    rw [nhdsWithin_eq_nhds.mpr (hIΩ.mem_nhds ⟨ht₀, mem_univ x₀⟩)] at h_le
    have hstep : ∀ w : E, deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, w⟫ ≤ L w := fun w ↦ by
      have hd := uncurry_deriv_ray (a := -1) (w := -w) (hφ.differentiableAt one_ne_zero)
      simp only [neg_one_mul, inner_neg_right, ← neg_add] at hd
      have hd' : HasDerivAt (fun r : ℝ ↦ φ (t₀ - r) (x₀ - r • w))
          (-(deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, w⟫)) 0 := by
        convert hd using 2 with r; simp [sub_eq_add_neg]
      have hslope : Tendsto (fun r : ℝ ↦ r⁻¹ * (φ (t₀ - r) (x₀ - r • w) - φ t₀ x₀)) (𝓝[>] 0)
          (𝓝 (-(deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, w⟫))) := by
        simpa [slope_def_field] using hd'.tendsto_slope_zero_right
      have hnh : ∀ᶠ r : ℝ in 𝓝[>] 0, u (t₀ - r) (x₀ - r • w) ≤ φ (t₀ - r) (x₀ - r • w) :=
        (((by fun_prop : Continuous fun r : ℝ ↦ (t₀ - r, x₀ - r • w)).tendsto' 0 (t₀, x₀)
          (by simp)).mono_left nhdsWithin_le_nhds).eventually h_le
      have hbound : ∀ᶠ r : ℝ in 𝓝[>] 0, -L w ≤ r⁻¹ * (φ (t₀ - r) (x₀ - r • w) - φ t₀ x₀) := by
        filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ht₀.1, hnh] with r hr hrI hφ_le
        have hs := hsub ⟨sub_pos.2 hrI.2, (sub_lt_self t₀ hr).trans ht₀.2⟩ hr.le
          (by rw [sub_add_cancel]; exact ht₀.2) (x₀ - r • w) w
        rw [sub_add_cancel, sub_add_cancel, h_eq] at hs
        calc -L w = r⁻¹ * (-(r * L w)) := by field_simp [hr.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hr.le)
      linarith [ge_of_tendsto hslope hbound]
    have hsup : TauCeti.PDE.legendreHamiltonian L (gradient (φ t₀) x₀) ≤
        -deriv (fun t ↦ φ t x₀) t₀ := by
      rw [TauCeti.PDE.legendreHamiltonian_apply]; exact ciSup_le fun w ↦ by linarith [hstep w]
    linarith
  · rw [TauCeti.PDE.isEvolutiveHJSupersolutionOn_iff]; intro t₀ x₀ φ hφ ht
    rcases TauCeti.PDE.touchesEvoFromBelowOn_iff.1 ht with ⟨ht₀, _, h_eq, h_le⟩
    rw [nhdsWithin_eq_nhds.mpr (hIΩ.mem_nhds ⟨ht₀, mem_univ x₀⟩)] at h_le
    obtain ⟨y, c, hy_eq, hy_le⟩ := hmin t₀ ht₀ x₀; set w₀ : E := t₀⁻¹ • (x₀ - y)
    have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
      hφ.differentiableAt one_ne_zero
    have hφx : DifferentiableAt ℝ (φ t₀) x₀ :=
      hφ_diff.comp x₀ ((differentiableAt_const t₀).prodMk differentiableAt_id)
    have hray_max : IsLocalMax
        (fun r : ℝ ↦ φ (t₀ + r) (x₀ + r • w₀) - (c + (t₀ + r) * L w₀)) 0 := by
      have hnh : ∀ᶠ r : ℝ in 𝓝 0, φ (t₀ + r) (x₀ + r • w₀) ≤ u (t₀ + r) (x₀ + r • w₀) :=
        ((by fun_prop : Continuous fun r : ℝ ↦ (t₀ + r, x₀ + r • w₀)).tendsto' 0 (t₀, x₀)
          (by simp)).eventually h_le
      have hmem : ∀ᶠ r : ℝ in 𝓝 0, t₀ + r ∈ Set.Ioo 0 t_f :=
        ((continuous_const.add continuous_id).tendsto' 0 t₀ (by simp)).eventually
          (isOpen_Ioo.mem_nhds ht₀)
      filter_upwards [hnh, hmem] with r hr htr
      have hvel : (t₀ + r)⁻¹ • (x₀ + r • w₀ - y) = w₀ := by
        have hxy : x₀ - y = t₀ • w₀ := by dsimp only [w₀]; rw [smul_inv_smul₀ ht₀.1.ne']
        calc (t₀ + r)⁻¹ • (x₀ + r • w₀ - y) = (t₀ + r)⁻¹ • ((x₀ - y) + r • w₀) := by congr 1; abel
          _ = ((t₀ + r)⁻¹ * (t₀ + r)) • w₀ := by rw [hxy, ← add_smul, smul_smul]
          _ = w₀ := by rw [inv_mul_cancel₀ htr.1.ne', one_smul]
      have hle_y := hy_le (t₀ + r) htr (x₀ + r • w₀); rw [hvel] at hle_y
      simp only [add_zero, zero_smul, show φ t₀ x₀ = c + t₀ * L w₀ by rw [← h_eq, hy_eq],
        sub_self]; linarith
    have hd1 : HasDerivAt (fun r : ℝ ↦ φ (t₀ + r) (x₀ + r • w₀))
        (deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, w₀⟫) 0 := by
      simpa only [one_mul] using uncurry_deriv_ray (a := 1) (w := w₀) hφ_diff
    have hd2 : HasDerivAt (fun r : ℝ ↦ c + (t₀ + r) * L w₀) (L w₀) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add t₀).mul_const (L w₀)).const_add c
    have hray_eq := hray_max.hasDerivAt_eq_zero (hd1.sub hd2)
    let f : E → ℝ := fun z ↦ c + t₀ * L (t₀⁻¹ • (z - y))
    have hf_min : IsLocalMinOn (fun z ↦ f z - φ t₀ z) Set.univ x₀ := by
      rw [isLocalMinOn_univ_iff]
      have hslice : ∀ᶠ z in 𝓝 x₀, φ t₀ z ≤ u t₀ z :=
        ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually h_le
      filter_upwards [hslice] with z hz
      rw [show f x₀ = φ t₀ x₀ by rw [← h_eq, hy_eq], sub_self]; linarith [hy_le t₀ ht₀ z]
    have hsubgrad := (convexOn_action_slice hLc ht₀.1.le c y).add_le_of_isLocalMinOn_sub
      (mem_univ x₀) hφx.hasFDerivAt.hasFDerivWithinAt hf_min
    have hbdd : BddAbove (Set.range fun w : E ↦ ⟪gradient (φ t₀) x₀, w⟫ - L w) := by
      refine ⟨⟪gradient (φ t₀) x₀, w₀⟫ - L w₀, Set.forall_mem_range.2 fun w ↦ ?_⟩
      have hpt := hsubgrad (y + t₀ • w) (mem_univ _)
      have hlin1 : t₀⁻¹ • (y + t₀ • w - y) = w := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht₀.1.ne', one_smul]
      have hlin2 : y + t₀ • w - x₀ = t₀ • (w - w₀) := by
        have hxy : x₀ - y = t₀ • w₀ := by dsimp only [w₀]; rw [smul_inv_smul₀ ht₀.1.ne']
        calc y + t₀ • w - x₀ = t₀ • w - (x₀ - y) := by abel
          _ = t₀ • (w - w₀) := by rw [hxy, smul_sub]
      rw [hlin1, hlin2, ContinuousLinearMap.map_smul, smul_eq_mul,
        show fderiv ℝ (φ t₀) x₀ (w - w₀) = ⟪gradient (φ t₀) x₀, w - w₀⟫ from by
          rw [← toDual_gradient (f := φ t₀) (x := x₀), toDual_apply_apply],
        inner_sub_right] at hpt
      exact le_of_mul_le_mul_left (by linarith) ht₀.1
    linarith [show ⟪gradient (φ t₀) x₀, w₀⟫ - L w₀ ≤
        TauCeti.PDE.legendreHamiltonian L (gradient (φ t₀) x₀) by
      rw [TauCeti.PDE.legendreHamiltonian_apply]; exact le_ciSup hbdd w₀]

end ImplicitResidual

/-! ### 3. Superlinear Hopf--Lax Existence, Continuity, and Cauchy Solution Theory -/

section SuperlinearHopfLax

variable {E : Type*} [NormedAddCommGroup E]

/-- If `ℓ` is bounded below and superlinear (`∀ M, ∃ R, ∀ w, R ≤ ‖w‖ → M * ‖w‖ ≤ ℓ w`), then
the Fenchel conjugate of `ℓ` is everywhere finite and `w ↦ ⟪q, w⟫ - ℓ w` is bounded above. -/
theorem fenchelConjugate_ne_top_of_superlinear [InnerProductSpace ℝ E] {ℓ : E → ℝ}
    (hL_bdd : BddBelow (Set.range ℓ))
    (hL_sup : ∀ M : ℝ, ∃ R : ℝ, ∀ w : E, R ≤ ‖w‖ → M * ‖w‖ ≤ ℓ w) (q : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (ℓ z : EReal)) q ≠ ⊤ ∧
      BddAbove (Set.range fun w : E ↦ ⟪q, w⟫ - ℓ w) := by
  obtain ⟨l, hl⟩ := hL_bdd
  have hl' : ∀ w : E, l ≤ ℓ w := fun w ↦ hl (Set.mem_range_self w)
  obtain ⟨R, hR⟩ := hL_sup (‖q‖ + 1)
  let R' : ℝ := max R 0
  let C : ℝ := max (‖q‖ * R' - l) 0
  have hbound : ∀ w : E, ⟪q, w⟫ - ℓ w ≤ C := fun w ↦ by
    have hin : ⟪q, w⟫ ≤ ‖q‖ * ‖w‖ := real_inner_le_norm q w
    by_cases hw : R' ≤ ‖w‖
    · have hwR : R ≤ ‖w‖ := (le_max_left R 0).trans hw
      have hℓw : (‖q‖ + 1) * ‖w‖ ≤ ℓ w := hR w hwR
      have hwnn : 0 ≤ ‖w‖ := norm_nonneg w
      linarith [le_max_right (‖q‖ * R' - l) 0]
    · rw [not_le] at hw
      have hmul : ‖q‖ * ‖w‖ ≤ ‖q‖ * R' := mul_le_mul_of_nonneg_left hw.le (norm_nonneg q)
      linarith [hl' w, le_max_left (‖q‖ * R' - l) 0]
  have hne : TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (ℓ z : EReal)) q ≠ ⊤ := by
    refine ne_top_of_le_ne_top (EReal.coe_ne_top C) ?_
    exact TauCeti.fenchelConjugate_le (innerₗ E) fun w ↦ by
      rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact hbound w
  exact ⟨hne, ⟨C, Set.forall_mem_range.2 hbound⟩⟩

private lemma lscAt_pos_continuous_mul_nonneg {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    {x₀ : α} (hf : ContinuousAt f x₀) (hf₀ : 0 < f x₀) (hg : LowerSemicontinuousAt g x₀)
    (hg_nn : ∀ x, 0 ≤ g x) :
    LowerSemicontinuousAt (fun x ↦ f x * g x) x₀ := by
  intro a ha
  have hf_pos : ∀ᶠ x in 𝓝 x₀, 0 < f x := hf.eventually (isOpen_Ioi.mem_nhds hf₀)
  rcases lt_or_ge a 0 with ha_neg | ha_nn
  · filter_upwards [hf_pos] with x hx
    exact ha_neg.trans_le (mul_nonneg hx.le (hg_nn x))
  · have hg₀_pos : 0 < g x₀ := by
      by_contra hle; push Not at hle
      have h0 : f x₀ * g x₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hf₀.le hle
      linarith
    obtain ⟨r, har, hrg⟩ := exists_between ((div_lt_iff₀ hf₀).2 (ha.trans_eq (mul_comm _ _)))
    have hr_pos : 0 < r := lt_of_le_of_lt (div_nonneg ha_nn hf₀.le) har
    have haf : a / r < f x₀ := (div_lt_iff₀ hr_pos).2 ((div_lt_iff₀ hf₀).1 har |>.trans_eq
      (mul_comm _ _))
    filter_upwards [hf.eventually (isOpen_Ioi.mem_nhds haf), hg r hrg] with x hfx hgx
    have hax : a = (a / r) * r := by field_simp [hr_pos.ne']
    have hmul := mul_lt_mul_of_pos_right hfx hr_pos
    have hmul2 := mul_lt_mul_of_pos_left hgx (lt_of_le_of_lt (div_nonneg ha_nn hr_pos.le) hfx)
    linarith

/-- For bounded-below lower semicontinuous `g` and bounded-below lower semicontinuous superlinear
`ℓ` on a finite-dimensional real normed space, `TauCeti.hopfLax ℓ g t x` attains its minimum at
every `(t, x)` with `0 < t`. -/
theorem hopfLax_exists_min_of_superlinear [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ℓ g : E → ℝ}
    (hg_lsc : LowerSemicontinuous g) (hg_bdd : BddBelow (Set.range g))
    (hL_lsc : LowerSemicontinuous ℓ) (hL_bdd : BddBelow (Set.range ℓ))
    (hL_sup : ∀ M : ℝ, ∃ R : ℝ, ∀ w : E, R ≤ ‖w‖ → M * ‖w‖ ≤ ℓ w) {t : ℝ} (ht : 0 < t)
    (x : E) :
    ∃ y : E, TauCeti.hopfLax ℓ g t x = g y + t * ℓ (t⁻¹ • (x - y)) := by
  obtain ⟨m, hm⟩ := hg_bdd; have hm' : ∀ y : E, m ≤ g y := fun y ↦ hm (Set.mem_range_self y)
  let M : ℝ := max ((g x + t * ℓ 0 - m) / t) 0 + 1
  obtain ⟨R₀, hR₀⟩ := hL_sup M
  let R : ℝ := t * max R₀ 1
  have hR_nn : 0 ≤ R := mul_nonneg ht.le (le_trans zero_le_one (le_max_right R₀ 1))
  let f : E → ℝ := fun y ↦ g y + t * ℓ (t⁻¹ • (x - y))
  have hfar : ∀ y : E, R < ‖x - y‖ → f x < f y := fun y hyR ↦ by
    have hwR : R₀ ≤ ‖t⁻¹ • (x - y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), ← div_eq_inv_mul, le_div_iff₀ ht]
      have h1 : R₀ * t ≤ t * max R₀ 1 := by
        rw [mul_comm R₀ t]
        exact mul_le_mul_of_nonneg_left (le_max_left R₀ 1) ht.le
      exact h1.trans hyR.le
    have hw1 : 1 ≤ ‖t⁻¹ • (x - y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), ← div_eq_inv_mul, one_le_div ht]
      exact (le_mul_of_one_le_right ht.le (le_max_right R₀ 1)).trans hyR.le
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    have hℓw : M ≤ ℓ (t⁻¹ • (x - y)) :=
      (le_mul_of_one_le_right hM_nn hw1).trans (hR₀ _ hwR)
    have htm : (g x + t * ℓ 0 - m) < t * M := by
      have hlt : (g x + t * ℓ 0 - m) / t < M :=
        lt_of_le_of_lt (le_max_left _ 0) (lt_add_one _)
      exact (div_lt_iff₀ ht).1 hlt |>.trans_eq (mul_comm _ _)
    have hfx_eq : f x = g x + t * ℓ 0 := by simp [f]
    have htl := mul_le_mul_of_nonneg_left hℓw ht.le
    dsimp only [f]
    linarith [hm' y]
  have hL_scaled : LowerSemicontinuous fun y : E ↦ t * ℓ (t⁻¹ • (x - y)) := fun y a ha ↦ by
    have ha' : a / t < ℓ (t⁻¹ • (x - y)) := (div_lt_iff₀ ht).2 (ha.trans_eq (mul_comm _ _))
    have harg : Continuous fun y : E ↦ t⁻¹ • (x - y) :=
      (continuous_const.sub continuous_id).const_smul t⁻¹
    filter_upwards [(hL_lsc.comp harg) y (a / t) ha'] with z hz
    exact (div_lt_iff₀ ht).1 hz |>.trans_eq (mul_comm _ _)
  have hflsc : LowerSemicontinuous f := hg_lsc.add hL_scaled
  have hx_mem : x ∈ Metric.closedBall x R := Metric.mem_closedBall_self hR_nn
  obtain ⟨y_star, _, hy_min⟩ :=
    (hflsc.lowerSemicontinuousOn _).exists_isMinOn ⟨x, hx_mem⟩ (isCompact_closedBall x R)
  refine ⟨y_star, le_antisymm (TauCeti.hopfLax_le ⟨m, hm⟩ hL_bdd ht.le x y_star)
    (TauCeti.le_hopfLax fun y ↦ ?_)⟩
  by_cases hy : y ∈ Metric.closedBall x R
  · exact hy_min hy
  · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
    exact (hy_min hx_mem).trans (hfar y hy).le

/-- Lower semicontinuity of `TauCeti.hopfLax ℓ g` on `{q | 0 < q.1}` for superlinear l.s.c. `ℓ`
and l.s.c. `g` on a proper real normed space. -/
theorem lowerSemicontinuousOn_hopfLax_of_superlinear [NormedSpace ℝ E] [ProperSpace E]
    {ℓ g : E → ℝ} (hg_lsc : LowerSemicontinuous g) (hg_bdd : BddBelow (Set.range g))
    (hL_lsc : LowerSemicontinuous ℓ) (hL_bdd : BddBelow (Set.range ℓ))
    (hL_sup : ∀ M : ℝ, ∃ R : ℝ, ∀ w : E, R ≤ ‖w‖ → M * ‖w‖ ≤ ℓ w) :
    LowerSemicontinuousOn (fun q : ℝ × E ↦ TauCeti.hopfLax ℓ g q.1 q.2) {q | 0 < q.1} := by
  obtain ⟨m, hm⟩ := hg_bdd; have hm' : ∀ y : E, m ≤ g y := fun y ↦ hm (Set.mem_range_self y)
  obtain ⟨l, hl⟩ := hL_bdd; have hl' : ∀ w : E, l ≤ ℓ w := fun w ↦ hl (Set.mem_range_self w)
  rintro ⟨t₀, x₀⟩ (ht₀ : 0 < t₀) c hc
  obtain ⟨c', hcc', hc'⟩ := exists_between hc
  let τ : ℝ := t₀ / 2; have hτ : 0 < τ := half_pos ht₀
  let M : ℝ := max (c' - m) 0 + 1
  obtain ⟨R₀, hR₀⟩ := hL_sup M
  let R : ℝ := 1 + 2 * t₀ * max R₀ 0 + 1
  let F : ℝ × E → E → ℝ := fun q y ↦ g y + max q.1 τ * ℓ ((max q.1 τ)⁻¹ • (q.2 - y))
  have hu : ∀ q : ℝ × E, τ < q.1 → TauCeti.hopfLax ℓ g q.1 q.2 = ⨅ y, F q y := fun q hq ↦ by
    rw [TauCeti.hopfLax_def]; simp only [F, max_eq_left hq.le]
  have hFb : ∀ q : ℝ × E, BddBelow (Set.range (F q)) := fun q ↦
    ⟨m + max q.1 τ * l, Set.forall_mem_range.2 fun y ↦
      add_le_add (hm' y) (mul_le_mul_of_nonneg_left (hl' _) (le_trans hτ.le (le_max_right _ _)))⟩
  have hF₀ : ∀ y : E, c' < F (t₀, x₀) y := fun y ↦ by
    have h : c' < TauCeti.hopfLax ℓ g t₀ x₀ := hc'
    rw [hu (t₀, x₀) (half_lt_self ht₀)] at h
    exact h.trans_le (ciInf_le (hFb _) y)
  have hFlsc : ∀ y : E, LowerSemicontinuousAt (fun z : (ℝ × E) × E ↦ F z.1 z.2) ((t₀, x₀), y) :=
    fun y ↦ by
      let f₁ : (ℝ × E) × E → ℝ := fun z ↦ max z.1.1 τ
      let g₁ : (ℝ × E) × E → ℝ := fun z ↦ ℓ ((max z.1.1 τ)⁻¹ • (z.1.2 - z.2)) - l
      have hf₁ : ContinuousAt f₁ ((t₀, x₀), y) := by fun_prop
      have hf₁_pos : 0 < f₁ ((t₀, x₀), y) := lt_max_of_lt_right hτ
      have harg_cont : ContinuousAt (fun z : (ℝ × E) × E ↦ (max z.1.1 τ)⁻¹ • (z.1.2 - z.2))
          ((t₀, x₀), y) := by
        refine ContinuousAt.smul (ContinuousAt.inv₀ hf₁ hf₁_pos.ne') (by fun_prop)
      have hg₁ : LowerSemicontinuousAt g₁ ((t₀, x₀), y) := by
        have hcomp : LowerSemicontinuousAt
            (fun z : (ℝ × E) × E ↦ ℓ ((max z.1.1 τ)⁻¹ • (z.1.2 - z.2))) ((t₀, x₀), y) :=
          fun a ha ↦ harg_cont.eventually (hL_lsc _ a ha)
        exact hcomp.add lowerSemicontinuousAt_const
      have hprod : LowerSemicontinuousAt (fun z : (ℝ × E) × E ↦ f₁ z * g₁ z) ((t₀, x₀), y) :=
        lscAt_pos_continuous_mul_nonneg hf₁ hf₁_pos hg₁ fun z ↦ sub_nonneg.2 (hl' _)
      have hsum : LowerSemicontinuousAt (fun z : (ℝ × E) × E ↦
          g z.2 + (f₁ z * g₁ z + f₁ z * l)) ((t₀, x₀), y) :=
        ((hg_lsc.comp continuous_snd).lowerSemicontinuousAt _).add
          (hprod.add (hf₁.mul continuousAt_const).lowerSemicontinuousAt)
      have heq : (fun z : (ℝ × E) × E ↦ g z.2 + (f₁ z * g₁ z + f₁ z * l)) = fun z ↦ F z.1 z.2 :=
        funext fun z ↦ by dsimp only [F, f₁, g₁]; ring
      exact heq ▸ hsum
  have hK : ∀ᶠ q in 𝓝 (t₀, x₀), ∀ y ∈ Metric.closedBall x₀ R, c' < F q y :=
    (isCompact_closedBall x₀ R).eventually_forall_of_forall_eventually fun y _ ↦
      hFlsc y c' (hF₀ y)
  have hnear : ∀ᶠ q : ℝ × E in 𝓝 (t₀, x₀), (τ < q.1 ∧ q.1 < 2 * t₀) ∧ ‖q.2 - x₀‖ < 1 := by
    refine ((continuous_fst.tendsto (t₀, x₀)).eventually
      (Ioo_mem_nhds (half_lt_self ht₀ : t₀ / 2 < t₀) (by linarith : t₀ < 2 * t₀))).and ?_
    simpa [← dist_eq_norm] using (continuous_snd.tendsto (t₀, x₀)).eventually
      (Metric.ball_mem_nhds x₀ one_pos)
  filter_upwards [nhdsWithin_le_nhds (hK.and hnear)] with q ⟨hqK, ⟨hτ', hS⟩, hx⟩
  have hq_pos : 0 < q.1 := hτ.trans hτ'
  refine hcc'.trans_le (TauCeti.le_hopfLax fun y ↦ ?_)
  by_cases hy : y ∈ Metric.closedBall x₀ R
  · have hlt := hqK y hy
    simpa only [F, max_eq_left hτ'.le] using hlt.le
  · rw [Metric.mem_closedBall, not_le, dist_eq_norm] at hy
    have hdist : 2 * t₀ * max R₀ 0 + 1 < ‖q.2 - y‖ := by
      have htri : ‖y - x₀‖ ≤ ‖y - q.2‖ + ‖q.2 - x₀‖ := norm_sub_le_norm_sub_add_norm_sub y q.2 x₀
      rw [norm_sub_rev y q.2] at htri
      dsimp only [R] at hy; linarith
    have hq_norm1 : 1 ≤ ‖q.2 - y‖ := by
      have h0 : 0 ≤ 2 * t₀ * max R₀ 0 := by positivity
      linarith
    have hwR : R₀ ≤ ‖q.1⁻¹ • (q.2 - y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hq_pos.le), ← div_eq_inv_mul,
        le_div_iff₀ hq_pos]
      have h1 : R₀ * q.1 ≤ max R₀ 0 * (2 * t₀) :=
        mul_le_mul (le_max_left R₀ 0) hS.le hq_pos.le (le_max_right R₀ 0)
      linarith [show max R₀ 0 * (2 * t₀) = 2 * t₀ * max R₀ 0 by ring]
    have hℓw : M * ‖q.1⁻¹ • (q.2 - y)‖ ≤ ℓ (q.1⁻¹ • (q.2 - y)) := hR₀ _ hwR
    have hmul : q.1 * (M * ‖q.1⁻¹ • (q.2 - y)‖) ≤ q.1 * ℓ (q.1⁻¹ • (q.2 - y)) :=
      mul_le_mul_of_nonneg_left hℓw hq_pos.le
    have hw_eq : q.1 * ‖q.1⁻¹ • (q.2 - y)‖ = ‖q.2 - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hq_pos.le), mul_inv_cancel_left₀ hq_pos.ne']
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    have hprod : M ≤ q.1 * ℓ (q.1⁻¹ • (q.2 - y)) := by
      have h1 : M * 1 ≤ M * ‖q.2 - y‖ := mul_le_mul_of_nonneg_left hq_norm1 hM_nn
      calc M = M * 1 := (mul_one M).symm
        _ ≤ M * ‖q.2 - y‖ := h1
        _ = q.1 * (M * ‖q.1⁻¹ • (q.2 - y)‖) := by rw [← hw_eq]; ring
        _ ≤ q.1 * ℓ (q.1⁻¹ • (q.2 - y)) := hmul
    dsimp only [M] at hprod
    linarith [hm' y, le_max_left (c' - m) 0]

/-- Joint continuity of `TauCeti.hopfLax ℓ g` on `{q | 0 < q.1}` for superlinear continuous `ℓ`
and bounded-below lower semicontinuous `g` on a proper real normed space. -/
theorem continuousOn_hopfLax_of_superlinear [NormedSpace ℝ E] [ProperSpace E] {ℓ g : E → ℝ}
    (hg_lsc : LowerSemicontinuous g) (hg_bdd : BddBelow (Set.range g))
    (hL_cont : Continuous ℓ) (hL_bdd : BddBelow (Set.range ℓ))
    (hL_sup : ∀ M : ℝ, ∃ R : ℝ, ∀ w : E, R ≤ ‖w‖ → M * ‖w‖ ≤ ℓ w) :
    ContinuousOn (fun q : ℝ × E ↦ TauCeti.hopfLax ℓ g q.1 q.2) {q | 0 < q.1} :=
  continuousOn_iff_lower_upperSemicontinuousOn.2
    ⟨lowerSemicontinuousOn_hopfLax_of_superlinear hg_lsc hg_bdd hL_cont.lowerSemicontinuous hL_bdd
      hL_sup, TauCeti.upperSemicontinuousOn_hopfLax hg_bdd hL_bdd hL_cont⟩

/-- Initial-value convergence of `TauCeti.hopfLax ℓ g` as `(t, z) → (0, x)` with `0 < t` at any
continuity point `x` of `g`, assuming `g` and `ℓ` are bounded below and `ℓ` is superlinear. -/
theorem tendsto_hopfLax_zero_of_superlinear [NormedSpace ℝ E] {ℓ g : E → ℝ}
    (hg_bdd : BddBelow (Set.range g)) (hL_bdd : BddBelow (Set.range ℓ))
    (hL_sup : ∀ M : ℝ, ∃ R : ℝ, ∀ w : E, R ≤ ‖w‖ → M * ‖w‖ ≤ ℓ w) {x : E}
    (hg_cont : ContinuousAt g x) :
    Filter.Tendsto (Function.uncurry (TauCeti.hopfLax ℓ g))
      (𝓝[{q : ℝ × E | 0 < q.1}] (0, x)) (𝓝 (g x)) := by
  obtain ⟨m, hm⟩ := hg_bdd; have hm' : ∀ y : E, m ≤ g y := fun y ↦ hm (Set.mem_range_self y)
  obtain ⟨l, hl⟩ := hL_bdd; have hl' : ∀ w : E, l ≤ ℓ w := fun w ↦ hl (Set.mem_range_self w)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.1 hg_cont (ε / 2) (half_pos hε)
  let δ₀ : ℝ := δ / 2; have hδ₀ : 0 < δ₀ := half_pos hδ
  let M : ℝ := (max (g x - m) 0 + 1) / δ₀
  obtain ⟨R₀, hR₀⟩ := hL_sup M
  let tMax : ℝ := min ((ε / 4) / (max (-l) 0 + 1))
    (min (δ₀ / (max R₀ 0 + 1)) ((ε / 2) / (|ℓ 0| + 1)))
  have htMax : 0 < tMax := by positivity
  have hnear : ∀ᶠ q : ℝ × E in 𝓝[{q : ℝ × E | 0 < q.1}] (0, x),
      0 < q.1 ∧ q.1 < tMax ∧ dist q.2 x < δ₀ := by
    refine (eventually_nhdsWithin_of_forall fun _ hq ↦ hq).and ?_
    refine nhdsWithin_le_nhds ?_
    exact ((continuous_fst.tendsto ((0, x) : ℝ × E)).eventually (Iio_mem_nhds htMax)).and
      ((continuous_snd.tendsto ((0, x) : ℝ × E)).eventually (Metric.ball_mem_nhds x hδ₀))
  filter_upwards [hnear] with q ⟨hq_pos, hq_lt, hqx⟩
  change |TauCeti.hopfLax ℓ g q.1 q.2 - g x| < ε
  have hup : TauCeti.hopfLax ℓ g q.1 q.2 < g x + ε := by
    have h1 := TauCeti.hopfLax_le_add_mul ⟨m, hm⟩ ⟨l, hl⟩ hq_pos.le q.2
    have hgx : dist (g q.2) (g x) < ε / 2 := hδ_ball (by dsimp only [δ₀] at hqx; linarith)
    have hgx' : g q.2 < g x + ε / 2 := by rw [Real.dist_eq] at hgx; linarith [(abs_lt.1 hgx).2]
    have hqt : q.1 < (ε / 2) / (|ℓ 0| + 1) :=
      hq_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hqt2 : q.1 * |ℓ 0| ≤ q.1 * (|ℓ 0| + 1) := by nlinarith [hq_pos]
    have hqt3 : q.1 * (|ℓ 0| + 1) < ε / 2 := (lt_div_iff₀ (by positivity)).1 hqt
    have hℓ0 : q.1 * ℓ 0 ≤ q.1 * |ℓ 0| := mul_le_mul_of_nonneg_left (le_abs_self _) hq_pos.le
    linarith
  have hlo : g x - (3 / 4 : ℝ) * ε ≤ TauCeti.hopfLax ℓ g q.1 q.2 := by
    refine TauCeti.le_hopfLax fun y ↦ ?_
    by_cases hy : dist q.2 y < δ₀
    · have hdyx : dist y x < δ := by
        calc dist y x ≤ dist y q.2 + dist q.2 x := dist_triangle y q.2 x
          _ = dist q.2 y + dist q.2 x := by rw [dist_comm]
          _ < δ₀ + δ₀ := add_lt_add hy hqx
          _ = δ := by dsimp only [δ₀]; ring
      have hgy := hδ_ball hdyx
      rw [Real.dist_eq] at hgy
      have hqt : q.1 < (ε / 4) / (max (-l) 0 + 1) := hq_lt.trans_le (min_le_left _ _)
      have hqt' : q.1 * (max (-l) 0 + 1) < ε / 4 := (lt_div_iff₀ (by positivity)).1 hqt
      have hqt'' : q.1 * max (-l) 0 < ε / 4 := by nlinarith [hq_pos]
      have hql : -q.1 * l ≤ q.1 * max (-l) 0 := by
        have h1 : -l ≤ max (-l) 0 := le_max_left _ _
        linarith [mul_le_mul_of_nonneg_left h1 hq_pos.le]
      have hqℓ : q.1 * l ≤ q.1 * ℓ (q.1⁻¹ • (q.2 - y)) :=
        mul_le_mul_of_nonneg_left (hl' _) hq_pos.le
      linarith [(abs_lt.1 hgy).1]
    · rw [not_lt, dist_eq_norm] at hy
      have hqt : q.1 < δ₀ / (max R₀ 0 + 1) :=
        hq_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hqR : q.1 * max R₀ 0 ≤ q.1 * (max R₀ 0 + 1) := by nlinarith [hq_pos]
      have hqR2 : q.1 * (max R₀ 0 + 1) < δ₀ := (lt_div_iff₀ (by positivity)).1 hqt
      have hwR : R₀ ≤ ‖q.1⁻¹ • (q.2 - y)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hq_pos.le), ← div_eq_inv_mul,
          le_div_iff₀ hq_pos]
        have h1 : R₀ * q.1 ≤ q.1 * max R₀ 0 := by
          rw [mul_comm R₀ q.1]
          exact mul_le_mul_of_nonneg_left (le_max_left R₀ 0) hq_pos.le
        linarith
      have hℓw : M * ‖q.1⁻¹ • (q.2 - y)‖ ≤ ℓ (q.1⁻¹ • (q.2 - y)) := hR₀ _ hwR
      have hw_eq : q.1 * ‖q.1⁻¹ • (q.2 - y)‖ = ‖q.2 - y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hq_pos.le),
          mul_inv_cancel_left₀ hq_pos.ne']
      have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
      have hmul : M * δ₀ ≤ q.1 * ℓ (q.1⁻¹ • (q.2 - y)) := by
        calc M * δ₀ ≤ M * ‖q.2 - y‖ := mul_le_mul_of_nonneg_left hy hM_nn
          _ = q.1 * (M * ‖q.1⁻¹ • (q.2 - y)‖) := by rw [← hw_eq]; ring
          _ ≤ q.1 * ℓ (q.1⁻¹ • (q.2 - y)) := mul_le_mul_of_nonneg_left hℓw hq_pos.le
      have hMδ : M * δ₀ = max (g x - m) 0 + 1 := by dsimp only [M]; field_simp [hδ₀.ne']
      linarith [hm' y, le_max_left (g x - m) 0]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- For any convex bounded-below superlinear `ℓ` and lower semicontinuous bounded-below `g` on a
finite-dimensional real Hilbert space, `PDE.hopfLaxCauchy ℓ g` solves the Hamilton--Jacobi Cauchy
problem `∂ₜ u + (legendreHamiltonian ℓ)(∇ₓ u) = 0` on `(0, t_f) × E`. -/
theorem hopfLaxCauchy_isEvolutiveHJCauchySolution [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {ℓ g : E → ℝ} {t_f : ℝ} (hg_lsc : LowerSemicontinuous g)
    (hg_bdd : BddBelow (Set.range g)) (hLc : ConvexOn ℝ Set.univ ℓ)
    (hL_bdd : BddBelow (Set.range ℓ))
    (hL_sup : ∀ M : ℝ, ∃ R : ℝ, ∀ w : E, R ≤ ‖w‖ → M * ‖w‖ ≤ ℓ w) :
    IsEvolutiveHJCauchySolution (TauCeti.PDE.legendreHamiltonian ℓ) t_f g (hopfLaxCauchy ℓ g) := by
  have hL_cont : Continuous ℓ := continuousOn_univ.1 (hLc.continuousOn isOpen_univ)
  have hcont : ContinuousOn (Function.uncurry (hopfLaxCauchy ℓ g))
      (Set.Ioo 0 t_f ×ˢ Set.univ) := by
    have hsub : Set.Ioo (0 : ℝ) t_f ×ˢ (Set.univ : Set E) ⊆ {q | 0 < q.1} := fun _ hq ↦ hq.1.1
    exact ((continuousOn_hopfLax_of_superlinear hg_lsc hg_bdd hL_cont hL_bdd hL_sup).mono
      hsub).congr (hopfLaxCauchy_eqOn_hopfLax ℓ g t_f Set.univ)
  have hpde : TauCeti.PDE.IsEvolutiveHJSolutionOn
      (fun _ p ↦ TauCeti.PDE.legendreHamiltonian ℓ p) (Set.Ioo 0 t_f) Set.univ
      (hopfLaxCauchy ℓ g) := by
    refine isEvolutiveHJSolutionOn_of_action hLc (fun {s r} hs hr _ x w ↦ ?_) (fun t ht x ↦ ?_)
    · have hsr : 0 < s + r := add_pos_of_pos_of_nonneg hs.1 hr
      rw [hopfLaxCauchy_of_ne_zero ℓ g hsr.ne', hopfLaxCauchy_of_ne_zero ℓ g hs.1.ne']
      exact TauCeti.hopfLax_add_add_smul_le hg_bdd hL_bdd hLc hs.1 hr x w
    · obtain ⟨y, hy_eq⟩ :=
        hopfLax_exists_min_of_superlinear hg_lsc hg_bdd hL_cont.lowerSemicontinuous hL_bdd
          hL_sup ht.1 x
      refine ⟨y, g y, by rw [hopfLaxCauchy_of_ne_zero ℓ g ht.1.ne', hy_eq], fun s hs z ↦ ?_⟩
      rw [hopfLaxCauchy_of_ne_zero ℓ g hs.1.ne']
      exact TauCeti.hopfLax_le hg_bdd hL_bdd hs.1.le z y
  refine isEvolutiveHJCauchySolution_iff.2 ⟨hcont, hpde, hopfLaxCauchy_zero ℓ g, fun x hcg ↦ ?_⟩
  have heq : Set.EqOn (Function.uncurry (hopfLaxCauchy ℓ g))
      (Function.uncurry (TauCeti.hopfLax ℓ g)) (Set.Ioo 0 t_f ×ˢ Set.univ) :=
    hopfLaxCauchy_eqOn_hopfLax ℓ g t_f Set.univ
  have htend : Filter.Tendsto (Function.uncurry (TauCeti.hopfLax ℓ g))
      (𝓝[Set.Ioo 0 t_f ×ˢ Set.univ] (0, x)) (𝓝 (g x)) :=
    (tendsto_hopfLax_zero_of_superlinear hg_bdd hL_bdd hL_sup hcg).mono_left
      (nhdsWithin_mono (0, x) fun (q : ℝ × E) hq ↦ hq.1.1)
  exact htend.congr' (eventually_nhdsWithin_of_forall fun q hq ↦ (heq hq).symm)

/-- Spatial `LipschitzWith` preservation for `TauCeti.hopfLax`: if `g` is `L`-Lipschitz and both
`g` and `ℓ` are bounded below, then `TauCeti.hopfLax ℓ g t` is `L`-Lipschitz for all `0 ≤ t`. -/
theorem hopfLax_lipschitzWith [NormedSpace ℝ E] {ℓ g : E → ℝ} {L : NNReal}
    (hg_bdd : BddBelow (Set.range g)) (hL_bdd : BddBelow (Set.range ℓ))
    (hg_lip : LipschitzWith L g) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith L (TauCeti.hopfLax ℓ g t) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  have hdiff : ∀ a b : E, TauCeti.hopfLax ℓ g t a - TauCeti.hopfLax ℓ g t b ≤
      (L : ℝ) * dist a b := fun a b ↦ by
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    refine TauCeti.le_hopfLax fun y ↦ ?_
    have h1 := TauCeti.hopfLax_le hg_bdd hL_bdd ht a (y + (a - b))
    have h2 : a - (y + (a - b)) = b - y := by abel
    have h3 : g (y + (a - b)) - g y ≤ (L : ℝ) * dist a b := by
      have hdist := hg_lip.dist_le_mul (y + (a - b)) y
      rw [Real.dist_eq, dist_eq_norm, show (y + (a - b)) - y = a - b by abel, ← dist_eq_norm]
        at hdist
      linarith [(abs_le.1 hdist).2]
    rw [h2] at h1; linarith
  rw [Real.dist_eq, abs_le]
  exact ⟨by have h := hdiff x₂ x₁; rw [dist_comm] at h; linarith, hdiff x₁ x₂⟩

/-- Spatial `LipschitzWith` preservation for `PDE.hopfLaxCauchy` across all `0 ≤ t`. -/
theorem hopfLaxCauchy_lipschitzWith [NormedSpace ℝ E] {ℓ g : E → ℝ} {L : NNReal}
    (hg_bdd : BddBelow (Set.range g)) (hL_bdd : BddBelow (Set.range ℓ))
    (hg_lip : LipschitzWith L g) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith L (hopfLaxCauchy ℓ g t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have h0 : hopfLaxCauchy ℓ g 0 = g := funext (hopfLaxCauchy_zero ℓ g)
    rwa [h0]
  · have ht_eq : hopfLaxCauchy ℓ g t = TauCeti.hopfLax ℓ g t :=
      funext (hopfLaxCauchy_of_ne_zero ℓ g ht_pos.ne')
    rw [ht_eq]
    exact hopfLax_lipschitzWith hg_bdd hL_bdd hg_lip ht

end SuperlinearHopfLax

/-! ### 4. Unconditional Implicit Formula for Hopf--Lax and Quadratic Costs -/

section ImplicitHopfLax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Unconditional pointwise implicit formula**: at any space-time differentiability point
`(t, x)` with `0 < t` where `TauCeti.hopfLax ℓ g t x` attains its minimum and
`h := legendreHamiltonian ℓ` is differentiable at `∇ₓ u(t, x)`, `TauCeti.hopfLax ℓ g` satisfies
`PDE.SatisfiesImplicitHJFormula`. -/
theorem hopfLax_satisfiesImplicitHJFormula_of_hasFDerivAt {ℓ g : E → ℝ} {t : ℝ} {x : E}
    {DUt : ℝ × E →L[ℝ] ℝ} (hg : BddBelow (Set.range g)) (hL : BddBelow (Set.range ℓ))
    (hLc : ConvexOn ℝ Set.univ ℓ)
    (h_bdd : ∀ q : E, BddAbove (Set.range fun w : E ↦ ⟪q, w⟫ - ℓ w))
    (ht : 0 < t) (hU : HasFDerivAt (fun q : ℝ × E ↦ TauCeti.hopfLax ℓ g q.1 q.2) DUt (t, x))
    (hmin : ∃ y : E, TauCeti.hopfLax ℓ g t x = g y + t * ℓ (t⁻¹ • (x - y)))
    (hh_diff : DifferentiableAt ℝ (TauCeti.PDE.legendreHamiltonian ℓ)
      (gradient (TauCeti.hopfLax ℓ g t) x)) :
    SatisfiesImplicitHJFormula (TauCeti.PDE.legendreHamiltonian ℓ) g
      (TauCeti.hopfLax ℓ g) t x := by
  obtain ⟨y, hy_eq⟩ := hmin
  set u := TauCeti.hopfLax ℓ g; set p : E := gradient (u t) x; set w₀ : E := t⁻¹ • (x - y)
  have hux : HasFDerivAt (u t) (DUt.comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    hU.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have hgrad : ∀ v : E, ⟪p, v⟫ = DUt (0, v) := fun v ↦ by
    have hp : (InnerProductSpace.toDual ℝ E) p = fderiv ℝ (u t) x := toDual_gradient
    have h1 := DFunLike.congr_fun hp v; rw [toDual_apply_apply, hux.fderiv] at h1; simpa using h1
  let f : E → ℝ := fun z ↦ g y + t * ℓ (t⁻¹ • (z - y))
  have hf_min : IsLocalMinOn (fun z ↦ f z - u t z) Set.univ x := by
    rw [isLocalMinOn_univ_iff]; filter_upwards with z
    have hle : u t z ≤ f z := TauCeti.hopfLax_le hg hL ht.le z y
    rw [show f x = u t x from hy_eq.symm, sub_self]; linarith
  have hsubgrad := (convexOn_action_slice hLc ht.le (g y) y).add_le_of_isLocalMinOn_sub
    (mem_univ x) hux.hasFDerivWithinAt hf_min
  have hw₀_max : ∀ w : E, ⟪p, w⟫ - ℓ w ≤ ⟪p, w₀⟫ - ℓ w₀ := fun w ↦ by
    have hpt := hsubgrad (y + t • w) (mem_univ _)
    have hlin1 : t⁻¹ • (y + t • w - y) = w := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    have hlin2 : y + t • w - x = t • (w - w₀) := by
      have hxy : x - y = t • w₀ := by dsimp only [w₀]; rw [smul_inv_smul₀ ht.ne']
      calc y + t • w - x = t • w - (x - y) := by abel
        _ = t • (w - w₀) := by rw [hxy, smul_sub]
    rw [hlin1, hlin2, ContinuousLinearMap.map_smul, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← hgrad (w - w₀),
      inner_sub_right] at hpt
    exact le_of_mul_le_mul_left (by linarith) ht
  have hhp : TauCeti.PDE.legendreHamiltonian ℓ p = ⟪p, w₀⟫ - ℓ w₀ := by
    rw [TauCeti.PDE.legendreHamiltonian_apply]
    exact le_antisymm (ciSup_le hw₀_max) (le_ciSup (h_bdd p) w₀)
  have hh_min : IsMinOn (fun q ↦ TauCeti.PDE.legendreHamiltonian ℓ q - ⟪w₀, q⟫) Set.univ p := by
    intro q _
    have hle : ⟪q, w₀⟫ - ℓ w₀ ≤ TauCeti.PDE.legendreHamiltonian ℓ q := by
      rw [TauCeti.PDE.legendreHamiltonian_apply]; exact le_ciSup (h_bdd q) w₀
    change TauCeti.PDE.legendreHamiltonian ℓ p - ⟪w₀, p⟫ ≤
      TauCeti.PDE.legendreHamiltonian ℓ q - ⟪w₀, q⟫
    rw [real_inner_comm w₀ q] at hle; rw [hhp, real_inner_comm w₀ p]; linarith
  have hgrad_h : gradient (TauCeti.PDE.legendreHamiltonian ℓ) p = w₀ := by
    have hf_eq : fderiv ℝ (TauCeti.PDE.legendreHamiltonian ℓ) p = innerSL ℝ w₀ :=
      sub_eq_zero.1 <| (hh_min.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero <|
        hh_diff.hasFDerivAt.sub (innerSL ℝ w₀).hasFDerivAt
    simp only [gradient, hf_eq]; exact (InnerProductSpace.toDual ℝ E).symm_apply_apply w₀
  have hy_sub : x - t • gradient (TauCeti.PDE.legendreHamiltonian ℓ) p = y := by
    rw [hgrad_h]; dsimp only [w₀]; rw [smul_inv_smul₀ ht.ne', sub_sub_cancel]
  rw [satisfiesImplicitHJFormula_iff, implicitHJResidual_apply]
  change u t x + t * TauCeti.PDE.legendreHamiltonian ℓ p -
      t * ⟪p, gradient (TauCeti.PDE.legendreHamiltonian ℓ) p⟫ -
      g (x - t • gradient (TauCeti.PDE.legendreHamiltonian ℓ) p) = 0
  rw [hy_sub, hy_eq, hhp, hgrad_h]; ring

/-- **Unconditional Rademacher a.e. implicit solution formula**: on a finite-dimensional real
Hilbert space `E`, for any convex bounded-below `ℓ`, locally Lipschitz Hopf--Lax solution attaining
its infimum on `(0, t_f) × E`, and differentiable `h = legendreHamiltonian ℓ`,
`PDE.SatisfiesImplicitHJFormula` holds almost everywhere on `(0, t_f) × E`. -/
theorem hopfLax_satisfiesImplicitHJFormula_ae [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure E)] {ℓ g : E → ℝ}
    {t_f : ℝ} (hg : BddBelow (Set.range g)) (hL : BddBelow (Set.range ℓ))
    (hLc : ConvexOn ℝ Set.univ ℓ)
    (h_bdd : ∀ q : E, BddAbove (Set.range fun w : E ↦ ⟪q, w⟫ - ℓ w))
    (hh_diff : Differentiable ℝ (TauCeti.PDE.legendreHamiltonian ℓ))
    (hlip : LocallyLipschitzOn (Set.Ioo 0 t_f ×ˢ Set.univ)
      (fun q : ℝ × E ↦ TauCeti.hopfLax ℓ g q.1 q.2))
    (hmin : ∀ t ∈ Set.Ioo 0 t_f, ∀ x : E,
      ∃ y : E, TauCeti.hopfLax ℓ g t x = g y + t * ℓ (t⁻¹ • (x - y))) :
    ∀ᵐ q : ℝ × E
      ∂((MeasureTheory.volume : Measure (ℝ × E)).restrict (Set.Ioo 0 t_f ×ˢ Set.univ)),
      SatisfiesImplicitHJFormula (TauCeti.PDE.legendreHamiltonian ℓ) g
        (TauCeti.hopfLax ℓ g) q.1 q.2 := by
  have hIΩ : IsOpen (Set.Ioo (0 : ℝ) t_f ×ˢ (Set.univ : Set E)) := isOpen_Ioo.prod isOpen_univ
  have : Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure (ℝ × E)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [ae_restrict_iff' hIΩ.measurableSet]
  filter_upwards [hlip.ae_differentiableAt_of_mem hIΩ] with q hq hq_mem
  exact hopfLax_satisfiesImplicitHJFormula_of_hasFDerivAt hg hL hLc h_bdd hq_mem.1.1
    (hq hq_mem).hasFDerivAt (hmin q.1 hq_mem.1 q.2) (hh_diff _)

/-- For `fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2` and any bounded-below `g` on a real normed space,
`TauCeti.hopfLax` is locally Lipschitz on `(0, ∞) × E`. -/
theorem hopfLax_halfNormSq_locallyLipschitzOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} (hg : BddBelow (Set.range g)) :
    LocallyLipschitzOn {q : ℝ × F | 0 < q.1}
      (fun q : ℝ × F ↦ TauCeti.hopfLax (fun w : F ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) g q.1 q.2) := by
  let Lq : F → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  obtain ⟨m, hm⟩ := hg; have hm' : ∀ y : F, m ≤ g y := fun y ↦ hm (Set.mem_range_self y)
  have hL : BddBelow (Set.range Lq) := ⟨0, Set.forall_mem_range.2 fun w ↦ by dsimp [Lq]; positivity⟩
  intro ⟨t₀, x₀⟩ (ht₀ : 0 < t₀)
  let t₁ : ℝ := t₀ / 2; let t₂ : ℝ := 2 * t₀; have ht₁ : 0 < t₁ := half_pos ht₀
  let uMax : ℝ := g 0 + (‖x₀‖ + 1) ^ 2 / (2 * t₁)
  let R : ℝ := ‖x₀‖ + 1 + √(2 * t₂ * (max (uMax - m) 0 + 1))
  let s : Set (ℝ × F) := Set.Icc t₁ t₂ ×ˢ Metric.closedBall x₀ 1
  let M : ℝ := R + ‖x₀‖ + 1; let K : NNReal := ⟨M / t₁ + M ^ 2 / (2 * t₁ ^ 2), by positivity⟩
  refine ⟨K, s, mem_nhdsWithin_of_mem_nhds <| (nhds_prod_eq (x := t₀) (y := x₀)).symm ▸
    Filter.prod_mem_prod (Icc_mem_nhds (half_lt_self ht₀) (by linarith))
      (Metric.closedBall_mem_nhds x₀ one_pos), ?_⟩
  have hq_eq : ∀ (y : F) (q : ℝ × F), 0 < q.1 →
      g y + q.1 * Lq (q.1⁻¹ • (q.2 - y)) = g y + ‖q.2 - y‖ ^ 2 / (2 * q.1) := by
    intro y q hq
    dsimp only [Lq]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hq.le), mul_pow, inv_pow]
    field_simp [hq.ne']
  have hloc : ∀ q ∈ s, ∀ y : F, ‖y‖ > R →
      g 0 + ‖q.2‖ ^ 2 / (2 * t₁) < g y + q.1 * Lq (q.1⁻¹ • (q.2 - y)) := by
    intro q hq y hyR; have hq_pos : 0 < q.1 := lt_of_lt_of_le ht₁ hq.1.1
    have hq_x : ‖q.2‖ ≤ ‖x₀‖ + 1 := by
      have hdist : ‖q.2 - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq.2
      calc ‖q.2‖ = ‖(q.2 - x₀) + x₀‖ := by congr 1; abel
        _ ≤ ‖x₀‖ + 1 := by linarith [norm_add_le (q.2 - x₀) x₀]
    have hfar : √(2 * t₂ * (max (uMax - m) 0 + 1)) < ‖q.2 - y‖ := by
      have hsub : ‖y‖ - ‖q.2‖ ≤ ‖q.2 - y‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le y q.2
      dsimp only [R] at hyR; linarith
    have hsq : 2 * t₂ * (max (uMax - m) 0 + 1) < ‖q.2 - y‖ ^ 2 := by
      nlinarith [Real.sqrt_nonneg (2 * t₂ * (max (uMax - m) 0 + 1)),
        Real.sq_sqrt (show 0 ≤ 2 * t₂ * (max (uMax - m) 0 + 1) by positivity)]
    have hbound1 : uMax < m + ‖q.2 - y‖ ^ 2 / (2 * t₂) := by
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by linarith : 0 < 2 * t₂)]
      nlinarith [le_max_left (uMax - m) 0]
    have hbound2 : g 0 + ‖q.2‖ ^ 2 / (2 * t₁) ≤ uMax := by dsimp only [uMax]; gcongr
    have hbound3 : m + ‖q.2 - y‖ ^ 2 / (2 * t₂) ≤ g y + ‖q.2 - y‖ ^ 2 / (2 * q.1) :=
      add_le_add (hm' y) (by gcongr; exact hq.1.2)
    rw [hq_eq y q hq_pos]; linarith
  have hlip_y : ∀ y ∈ Metric.closedBall (0 : F) R, ∀ q₁ ∈ s, ∀ q₂ ∈ s,
      |(g y + q₁.1 * Lq (q₁.1⁻¹ • (q₁.2 - y))) -
        (g y + q₂.1 * Lq (q₂.1⁻¹ • (q₂.2 - y)))| ≤ (K : ℝ) * dist q₁ q₂ := by
    intro y hy q₁ hq₁ q₂ hq₂
    have htq₁ : 0 < q₁.1 := lt_of_lt_of_le ht₁ hq₁.1.1
    have htq₂ : 0 < q₂.1 := lt_of_lt_of_le ht₁ hq₂.1.1
    rw [hq_eq y q₁ htq₁, hq_eq y q₂ htq₂]
    have hnorm_le : ∀ q ∈ s, ‖q.2 - y‖ ≤ M := fun q hq ↦ by
      have h1 : ‖q.2 - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq.2
      have h2 : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      calc ‖q.2 - y‖ = ‖(q.2 - x₀) + (x₀ - y)‖ := by congr 1; abel
        _ ≤ M := by dsimp only [M]; linarith [norm_add_le (q.2 - x₀) (x₀ - y), norm_sub_le x₀ y]
    have hm₁ := hnorm_le q₁ hq₁; have hm₂ := hnorm_le q₂ hq₂
    have hdiff_id : (g y + ‖q₁.2 - y‖ ^ 2 / (2 * q₁.1)) - (g y + ‖q₂.2 - y‖ ^ 2 / (2 * q₂.1)) =
        (‖q₁.2 - y‖ ^ 2 - ‖q₂.2 - y‖ ^ 2) / (2 * q₁.1) +
          ‖q₂.2 - y‖ ^ 2 * (q₂.1 - q₁.1) / (2 * q₁.1 * q₂.1) := by
      field_simp [htq₁.ne', htq₂.ne']; ring
    have hterm1 : |‖q₁.2 - y‖ ^ 2 - ‖q₂.2 - y‖ ^ 2| / (2 * q₁.1) ≤ (M / t₁) * dist q₁.2 q₂.2 := by
      have hsq : |‖q₁.2 - y‖ ^ 2 - ‖q₂.2 - y‖ ^ 2| ≤ 2 * M * dist q₁.2 q₂.2 := by
        rw [sq_sub_sq, abs_mul]
        exact mul_le_mul (by rw [abs_of_nonneg (by positivity)]; linarith)
          (by simpa [dist_eq_norm, show (q₁.2 - y) - (q₂.2 - y) = q₁.2 - q₂.2 by abel] using
            abs_norm_sub_norm_le (q₁.2 - y) (q₂.2 - y)) (abs_nonneg _) (by positivity)
      calc _ ≤ (2 * M * dist q₁.2 q₂.2) / (2 * t₁) := by gcongr; exact hq₁.1.1
        _ = (M / t₁) * dist q₁.2 q₂.2 := by field_simp [ht₁.ne']
    have hterm2 : ‖q₂.2 - y‖ ^ 2 * |q₂.1 - q₁.1| / (2 * q₁.1 * q₂.1) ≤
        (M ^ 2 / (2 * t₁ ^ 2)) * dist q₁.1 q₂.1 := by
      have h1 : ‖q₂.2 - y‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (q₂.2 - y)]
      have h2 : 2 * t₁ ^ 2 ≤ 2 * q₁.1 * q₂.1 := by nlinarith [hq₁.1.1, hq₂.1.1, ht₁]
      rw [Real.dist_eq, abs_sub_comm q₁.1 q₂.1]
      calc _ ≤ M ^ 2 * |q₂.1 - q₁.1| / (2 * t₁ ^ 2) := by gcongr
        _ = (M ^ 2 / (2 * t₁ ^ 2)) * |q₂.1 - q₁.1| := by ring
    have hd1 : dist q₁.1 q₂.1 ≤ dist q₁ q₂ := le_max_left _ _
    have hd2 : dist q₁.2 q₂.2 ≤ dist q₁ q₂ := le_max_right _ _
    calc |(g y + ‖q₁.2 - y‖ ^ 2 / (2 * q₁.1)) - (g y + ‖q₂.2 - y‖ ^ 2 / (2 * q₂.1))|
        ≤ |‖q₁.2 - y‖ ^ 2 - ‖q₂.2 - y‖ ^ 2| / (2 * q₁.1) +
            ‖q₂.2 - y‖ ^ 2 * |q₂.1 - q₁.1| / (2 * q₁.1 * q₂.1) := by
          rw [hdiff_id]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * q₁.1)]
          · rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _),
              abs_of_pos (by positivity : 0 < 2 * q₁.1 * q₂.1)]
      _ ≤ (M / t₁) * dist q₁.2 q₂.2 + (M ^ 2 / (2 * t₁ ^ 2)) * dist q₁.1 q₂.1 :=
          add_le_add hterm1 hterm2
      _ ≤ (M / t₁) * dist q₁ q₂ + (M ^ 2 / (2 * t₁ ^ 2)) * dist q₁ q₂ := by gcongr
      _ = (K : ℝ) * dist q₁ q₂ := by change _ = (M / t₁ + M ^ 2 / (2 * t₁ ^ 2)) * _; ring
  have hdiff_half : ∀ q₁ ∈ s, ∀ q₂ ∈ s,
      TauCeti.hopfLax Lq g q₁.1 q₁.2 - TauCeti.hopfLax Lq g q₂.1 q₂.2 ≤
        (K : ℝ) * dist q₁ q₂ := fun q₁ hq₁ q₂ hq₂ ↦ by
    have hq₁_pos : 0 < q₁.1 := lt_of_lt_of_le ht₁ hq₁.1.1
    have hq₂_pos : 0 < q₂.1 := lt_of_lt_of_le ht₁ hq₂.1.1
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]; refine TauCeti.le_hopfLax fun y ↦ ?_
    by_cases hy : y ∈ Metric.closedBall (0 : F) R
    · linarith [TauCeti.hopfLax_le ⟨m, hm⟩ hL hq₁_pos.le q₁.2 y,
        (abs_le.1 (hlip_y y hy q₁ hq₁ q₂ hq₂)).2]
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      have h0_val : g 0 + q₂.1 * Lq (q₂.1⁻¹ • (q₂.2 - 0)) ≤ g 0 + ‖q₂.2‖ ^ 2 / (2 * t₁) := by
        rw [hq_eq 0 q₂ hq₂_pos, sub_zero]; gcongr; exact hq₂.1.1
      linarith [TauCeti.hopfLax_le ⟨m, hm⟩ hL hq₁_pos.le q₁.2 0,
        (abs_le.1 (hlip_y 0 (Metric.mem_closedBall_self (by positivity)) q₁ hq₁ q₂ hq₂)).2,
        hloc q₂ hq₂ y hy]
  intro q₁ hq₁ q₂ hq₂
  rw [edist_dist, edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal]
  have h12 := hdiff_half q₁ hq₁ q₂ hq₂
  have h21 := hdiff_half q₂ hq₂ q₁ hq₁; rw [dist_comm q₂ q₁] at h21
  exact (ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, h12⟩)).trans_eq
    (ENNReal.ofReal_mul (NNReal.coe_nonneg K))

/-- For `fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2` and lower semicontinuous bounded-below `g` on a
finite-dimensional normed space, `TauCeti.hopfLax` attains its minimum at every `(t, x)` with
`0 < t`. -/
theorem hopfLax_halfNormSq_exists_min {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {g : F → ℝ} (hg_lsc : LowerSemicontinuous g)
    (hg_bdd : BddBelow (Set.range g)) {t : ℝ} (ht : 0 < t) (x : F) :
    ∃ y : F, TauCeti.hopfLax (fun w : F ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) g t x =
      g y + t * ((1 / 2 : ℝ) * ‖t⁻¹ • (x - y)‖ ^ 2) := by
  let Lq : F → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  obtain ⟨m, hm⟩ := hg_bdd; have hm' : ∀ y : F, m ≤ g y := fun y ↦ hm (Set.mem_range_self y)
  have hL : BddBelow (Set.range Lq) := ⟨0, Set.forall_mem_range.2 fun w ↦ by dsimp [Lq]; positivity⟩
  let f : F → ℝ := fun y ↦ g y + t * Lq (t⁻¹ • (x - y))
  let R : ℝ := √(2 * t * (max (g x - m) 0 + 1)) + 1
  have hfar : ∀ y : F, R < ‖x - y‖ → f x < f y := fun y hyR ↦ by
    have hquad : t * Lq (t⁻¹ • (x - y)) = ‖x - y‖ ^ 2 / (2 * t) := by
      dsimp only [Lq]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), mul_pow, inv_pow]
      field_simp [ht.ne']
    have hgt : √(2 * t * (max (g x - m) 0 + 1)) < ‖x - y‖ := by dsimp only [R] at hyR; linarith
    have hsq : 2 * t * (max (g x - m) 0 + 1) < ‖x - y‖ ^ 2 := by
      nlinarith [Real.sqrt_nonneg (2 * t * (max (g x - m) 0 + 1)),
        Real.sq_sqrt (show 0 ≤ 2 * t * (max (g x - m) 0 + 1) by positivity)]
    have hdiv : max (g x - m) 0 + 1 < ‖x - y‖ ^ 2 / (2 * t) :=
      (lt_div_iff₀ (by positivity : 0 < 2 * t)).2 (by linarith)
    rw [show f x = g x by simp [f, Lq]]; dsimp only [f]; rw [hquad]
    linarith [hm' y, le_max_left (g x - m) 0]
  have hflsc : LowerSemicontinuous f :=
    hg_lsc.add ((by dsimp only [Lq]; fun_prop :
      Continuous fun y : F ↦ t * Lq (t⁻¹ • (x - y))).lowerSemicontinuous)
  have hx_mem : x ∈ Metric.closedBall x R := Metric.mem_closedBall_self (by positivity)
  obtain ⟨y_star, _, hy_min⟩ :=
    (hflsc.lowerSemicontinuousOn _).exists_isMinOn ⟨x, hx_mem⟩ (isCompact_closedBall x R)
  refine ⟨y_star, le_antisymm (TauCeti.hopfLax_le ⟨m, hm⟩ hL ht.le x y_star)
    (TauCeti.le_hopfLax fun y ↦ ?_)⟩
  by_cases hy : y ∈ Metric.closedBall x R
  · exact hy_min hy
  · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
    exact (hy_min hx_mem).trans (hfar y hy).le

/-- **Unconditional Rademacher a.e. implicit formula for `(1 / 2) * ‖·‖ ^ 2`**: for any lower
semicontinuous bounded-below `g` on a finite-dimensional real Hilbert space `E`, `TauCeti.hopfLax`
satisfies `PDE.SatisfiesImplicitHJFormula` almost everywhere on `(0, t_f) × E`. -/
theorem hopfLax_halfNormSq_satisfiesImplicitHJFormula_ae [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure E)] {g : E → ℝ}
    {t_f : ℝ} (hg_lsc : LowerSemicontinuous g) (hg_bdd : BddBelow (Set.range g)) :
    ∀ᵐ q : ℝ × E
      ∂((MeasureTheory.volume : Measure (ℝ × E)).restrict (Set.Ioo 0 t_f ×ˢ Set.univ)),
      SatisfiesImplicitHJFormula (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) g
        (TauCeti.hopfLax (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) g) q.1 q.2 := by
  let Lq : E → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  have hh_eq : TauCeti.PDE.legendreHamiltonian Lq = Lq :=
    funext TauCeti.PDE.legendreHamiltonian_half_norm_sq
  have hconv : ConvexOn ℝ Set.univ Lq := by
    simpa [Lq] using TauCeti.convexOn_mul_norm_sq_add (E := E) convex_univ zero_le_one 0
  have h_bdd : ∀ q : E, BddAbove (Set.range fun w : E ↦ ⟪q, w⟫ - Lq w) := fun q ↦
    ⟨Lq q, Set.forall_mem_range.2 fun w ↦ by
      rw [show ⟪q, w⟫ - Lq w = Lq q - Lq (q - w) by
        dsimp only [Lq]; rw [norm_sub_sq_real q w]; ring]
      linarith [show 0 ≤ Lq (q - w) by dsimp only [Lq]; positivity]⟩
  have hdiff : Differentiable ℝ Lq := fun p ↦ by
    simpa [Lq] using (TauCeti.hasGradientAt_mul_norm_sq_add (E := E) 1 0 p).differentiableAt
  simpa only [hh_eq] using hopfLax_satisfiesImplicitHJFormula_ae hg_bdd
    ⟨0, Set.forall_mem_range.2 fun w ↦ by dsimp only [Lq]; positivity⟩ hconv h_bdd
    (by rw [hh_eq]; exact hdiff)
    ((hopfLax_halfNormSq_locallyLipschitzOn hg_bdd).mono fun _ hq ↦ hq.1.1)
    (fun t ht x ↦ hopfLax_halfNormSq_exists_min hg_lsc hg_bdd ht.1 x)

/-- For lower semicontinuous bounded-below `g` on a finite-dimensional real Hilbert space,
`PDE.hopfLaxCauchy (fun w ↦ (1 / 2) * ‖w‖ ^ 2) g` is an `IsEvolutiveHJCauchySolution` to
`∂ₜ u + (1 / 2) * ‖∇ₓ u‖ ^ 2 = 0`. -/
theorem hopfLax_halfNormSq_isEvolutiveHJCauchySolution [FiniteDimensional ℝ E] {g : E → ℝ}
    {t_f : ℝ} (hg_lsc : LowerSemicontinuous g) (hg_bdd : BddBelow (Set.range g)) :
    IsEvolutiveHJCauchySolution (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) t_f g
      (hopfLaxCauchy (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) g) := by
  let Lq : E → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  have hh_eq : TauCeti.PDE.legendreHamiltonian Lq = Lq :=
    funext TauCeti.PDE.legendreHamiltonian_half_norm_sq
  have hconv : ConvexOn ℝ Set.univ Lq := by
    simpa [Lq] using TauCeti.convexOn_mul_norm_sq_add (E := E) convex_univ zero_le_one 0
  have hLbdd : BddBelow (Set.range Lq) :=
    ⟨0, Set.forall_mem_range.2 fun w ↦ by dsimp [Lq]; positivity⟩
  have hLsup : ∀ M : ℝ, ∃ R : ℝ, ∀ w : E, R ≤ ‖w‖ → M * ‖w‖ ≤ Lq w := fun M ↦
    ⟨2 * max M 0, fun w hw ↦ by
      have hM : M ≤ max M 0 := le_max_left M 0
      have hwnn : 0 ≤ ‖w‖ := norm_nonneg w
      dsimp only [Lq]
      nlinarith [le_max_right M 0]⟩
  simpa only [hh_eq] using
    hopfLaxCauchy_isEvolutiveHJCauchySolution (t_f := t_f) hg_lsc hg_bdd hconv hLbdd hLsup

end ImplicitHopfLax

/-! ### 5. Conditional Preprint Hypothesis (`arXiv:2501.19351`) & Witnesses -/

/-- Explicit named hypothesis for the unrefereed preprint theorem of Park & Osher,
*Neural implicit solution formula for efficiently solving hamilton-jacobi equations*,
preprint (2025), `arXiv:2501.19351`: for a lower semicontinuous, strictly convex, bounded-below,
superlinear Lagrangian `ℓ` whose Legendre transform `h` is finite and everywhere differentiable, and
a bounded-below initial datum `g`, any uniformly spatially Lipschitz viscosity Cauchy solution `u`
to `∂ₜ u + h(∇ₓ u) = 0` on `(0, t_f) × E` satisfies the implicit solution formula Lebesgue-a.e.
on `(0, t_f) × E`. -/
def ImplicitFormulaViscosityHypothesis (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasureSpace E] : Prop :=
  ∀ [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure E)]
    {ℓ g : E → ℝ} {t_f : ℝ} {u : ℝ → E → ℝ},
    0 < t_f → LowerSemicontinuous ℓ → StrictConvexOn ℝ Set.univ ℓ →
    (∀ M : ℝ, ∃ R : ℝ, ∀ w : E, R ≤ ‖w‖ → M * ‖w‖ ≤ ℓ w) →
    BddBelow (Set.range ℓ) →
    (∀ q : E, BddAbove (Set.range fun w : E ↦ ⟪q, w⟫ - ℓ w)) →
    Differentiable ℝ (TauCeti.PDE.legendreHamiltonian ℓ) →
    BddBelow (Set.range g) →
    (∃ L : NNReal, ∀ t ∈ Set.Ico 0 t_f, LipschitzWith L (u t)) →
    IsEvolutiveHJCauchySolution (TauCeti.PDE.legendreHamiltonian ℓ) t_f g u →
    ∀ᵐ q : ℝ × E
      ∂((MeasureTheory.volume : Measure (ℝ × E)).restrict (Set.Ioo 0 t_f ×ˢ Set.univ)),
      SatisfiesImplicitHJFormula (TauCeti.PDE.legendreHamiltonian ℓ) g u q.1 q.2

/-- Definitional unfolding for `PDE.ImplicitFormulaViscosityHypothesis`. -/
theorem implicitFormulaViscosityHypothesis_def (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasureSpace E] :
    ImplicitFormulaViscosityHypothesis E =
      (∀ [FiniteDimensional ℝ E] [BorelSpace E]
        [Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure E)]
        {ℓ g : E → ℝ} {t_f : ℝ} {u : ℝ → E → ℝ},
        0 < t_f → LowerSemicontinuous ℓ → StrictConvexOn ℝ Set.univ ℓ →
        (∀ M : ℝ, ∃ R : ℝ, ∀ w : E, R ≤ ‖w‖ → M * ‖w‖ ≤ ℓ w) →
        BddBelow (Set.range ℓ) →
        (∀ q : E, BddAbove (Set.range fun w : E ↦ ⟪q, w⟫ - ℓ w)) →
        Differentiable ℝ (TauCeti.PDE.legendreHamiltonian ℓ) →
        BddBelow (Set.range g) →
        (∃ L : NNReal, ∀ t ∈ Set.Ico 0 t_f, LipschitzWith L (u t)) →
        IsEvolutiveHJCauchySolution (TauCeti.PDE.legendreHamiltonian ℓ) t_f g u →
        ∀ᵐ q : ℝ × E
          ∂((MeasureTheory.volume : Measure (ℝ × E)).restrict (Set.Ioo 0 t_f ×ˢ Set.univ)),
          SatisfiesImplicitHJFormula (TauCeti.PDE.legendreHamiltonian ℓ) g u q.1 q.2) := by
  rw [ImplicitFormulaViscosityHypothesis]

/-- Logical equivalence for `PDE.ImplicitFormulaViscosityHypothesis`. -/
@[simp] theorem implicitFormulaViscosityHypothesis_iff (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasureSpace E] :
    ImplicitFormulaViscosityHypothesis E ↔
      (∀ [FiniteDimensional ℝ E] [BorelSpace E]
        [Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure E)]
        {ℓ g : E → ℝ} {t_f : ℝ} {u : ℝ → E → ℝ},
        0 < t_f → LowerSemicontinuous ℓ → StrictConvexOn ℝ Set.univ ℓ →
        (∀ M : ℝ, ∃ R : ℝ, ∀ w : E, R ≤ ‖w‖ → M * ‖w‖ ≤ ℓ w) →
        BddBelow (Set.range ℓ) →
        (∀ q : E, BddAbove (Set.range fun w : E ↦ ⟪q, w⟫ - ℓ w)) →
        Differentiable ℝ (TauCeti.PDE.legendreHamiltonian ℓ) →
        BddBelow (Set.range g) →
        (∃ L : NNReal, ∀ t ∈ Set.Ico 0 t_f, LipschitzWith L (u t)) →
        IsEvolutiveHJCauchySolution (TauCeti.PDE.legendreHamiltonian ℓ) t_f g u →
        ∀ᵐ q : ℝ × E
          ∂((MeasureTheory.volume : Measure (ℝ × E)).restrict (Set.Ioo 0 t_f ×ˢ Set.univ)),
          SatisfiesImplicitHJFormula (TauCeti.PDE.legendreHamiltonian ℓ) g u q.1 q.2) := by
  rw [ImplicitFormulaViscosityHypothesis]

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Consequence of `PDE.ImplicitFormulaViscosityHypothesis` for an arbitrary Cauchy viscosity
solution `u`. -/
theorem satisfiesImplicitHJFormula_ae_of_hypothesis [MeasureSpace E] [FiniteDimensional ℝ E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure E)]
    (hyp : ImplicitFormulaViscosityHypothesis E) {ℓ g : E → ℝ} {t_f : ℝ} {u : ℝ → E → ℝ}
    (ht_f : 0 < t_f) (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_sc : StrictConvexOn ℝ Set.univ ℓ)
    (hℓ_sup : ∀ M : ℝ, ∃ R : ℝ, ∀ w : E, R ≤ ‖w‖ → M * ‖w‖ ≤ ℓ w)
    (hℓ_bdd : BddBelow (Set.range ℓ))
    (h_bdd : ∀ q : E, BddAbove (Set.range fun w : E ↦ ⟪q, w⟫ - ℓ w))
    (hh_diff : Differentiable ℝ (TauCeti.PDE.legendreHamiltonian ℓ))
    (hg_bdd : BddBelow (Set.range g))
    (hu_lip : ∃ L : NNReal, ∀ t ∈ Set.Ico 0 t_f, LipschitzWith L (u t))
    (hu : IsEvolutiveHJCauchySolution (TauCeti.PDE.legendreHamiltonian ℓ) t_f g u) :
    ∀ᵐ q : ℝ × E
      ∂((MeasureTheory.volume : Measure (ℝ × E)).restrict (Set.Ioo 0 t_f ×ˢ Set.univ)),
      SatisfiesImplicitHJFormula (TauCeti.PDE.legendreHamiltonian ℓ) g u q.1 q.2 :=
  (implicitFormulaViscosityHypothesis_iff E).1 hyp ht_f hℓ_lsc hℓ_sc hℓ_sup hℓ_bdd h_bdd hh_diff
    hg_bdd hu_lip hu

/-- **Unconditional consistency witness for `PDE.ImplicitFormulaViscosityHypothesis`**: for
`ℓ w = (1 / 2) * ‖w‖ ^ 2` and any Lipschitz bounded-below initial datum `g`,
`PDE.hopfLaxCauchy ℓ g` simultaneously satisfies every hypothesis and conclusion of
`PDE.ImplicitFormulaViscosityHypothesis` under standard Lean axioms. -/
theorem hopfLax_halfNormSq_satisfies_implicitFormula [MeasureSpace E] [FiniteDimensional ℝ E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure E)] {g : E → ℝ}
    {t_f : ℝ} {L : NNReal} (hg_bdd : BddBelow (Set.range g)) (hg_lip : LipschitzWith L g) :
    let ℓ : E → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
    let u : ℝ → E → ℝ := hopfLaxCauchy ℓ g
    LowerSemicontinuous ℓ ∧ StrictConvexOn ℝ Set.univ ℓ ∧
      (∀ M : ℝ, ∃ R : ℝ, ∀ w : E, R ≤ ‖w‖ → M * ‖w‖ ≤ ℓ w) ∧
      BddBelow (Set.range ℓ) ∧
      (∀ q : E, BddAbove (Set.range fun w : E ↦ ⟪q, w⟫ - ℓ w)) ∧
      Differentiable ℝ (TauCeti.PDE.legendreHamiltonian ℓ) ∧
      (∀ t ∈ Set.Ico 0 t_f, LipschitzWith L (u t)) ∧
      IsEvolutiveHJCauchySolution (TauCeti.PDE.legendreHamiltonian ℓ) t_f g u ∧
      (∀ᵐ q : ℝ × E
        ∂((MeasureTheory.volume : Measure (ℝ × E)).restrict (Set.Ioo 0 t_f ×ˢ Set.univ)),
        SatisfiesImplicitHJFormula (TauCeti.PDE.legendreHamiltonian ℓ) g u q.1 q.2) := by
  intro ℓ u
  have hh_eq : TauCeti.PDE.legendreHamiltonian ℓ = ℓ :=
    funext TauCeti.PDE.legendreHamiltonian_half_norm_sq
  have hℓ_cont : Continuous ℓ := by dsimp only [ℓ]; fun_prop
  have hℓ_sc : StrictConvexOn ℝ Set.univ ℓ := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [ℓ, smul_eq_mul]
    have hid : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hb.le, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial]
      calc (a * ‖x‖) ^ 2 + 2 * (a * (b * ⟪x, y⟫)) + (b * ‖y‖) ^ 2
          = a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 -
              a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) := by ring
        _ = _ := by rw [hab, mul_one, mul_one]
    linarith [mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_sub_pos_iff.2 hxy))]
  have hℓ_bdd : BddBelow (Set.range ℓ) :=
    ⟨0, Set.forall_mem_range.2 fun w ↦ by dsimp [ℓ]; positivity⟩
  have hℓ_sup : ∀ M : ℝ, ∃ R : ℝ, ∀ w : E, R ≤ ‖w‖ → M * ‖w‖ ≤ ℓ w := fun M ↦
    ⟨2 * max M 0, fun w hw ↦ by
      have hM : M ≤ max M 0 := le_max_left M 0
      have hwnn : 0 ≤ ‖w‖ := norm_nonneg w
      dsimp only [ℓ]
      nlinarith [le_max_right M 0]⟩
  have h_bdd : ∀ q : E, BddAbove (Set.range fun w : E ↦ ⟪q, w⟫ - ℓ w) :=
    fun q ↦ (fenchelConjugate_ne_top_of_superlinear hℓ_bdd hℓ_sup q).2
  have hdiff : Differentiable ℝ (TauCeti.PDE.legendreHamiltonian ℓ) := by
    rw [hh_eq]; exact fun p ↦ by
      simpa [ℓ] using (TauCeti.hasGradientAt_mul_norm_sq_add (E := E) 1 0 p).differentiableAt
  have hu_lip : ∀ t ∈ Set.Ico 0 t_f, LipschitzWith L (u t) := fun t ht ↦
    hopfLaxCauchy_lipschitzWith hg_bdd hℓ_bdd hg_lip ht.1
  have hcauchy : IsEvolutiveHJCauchySolution (TauCeti.PDE.legendreHamiltonian ℓ) t_f g u := by
    rw [hh_eq]
    exact hopfLax_halfNormSq_isEvolutiveHJCauchySolution hg_lip.continuous.lowerSemicontinuous
      hg_bdd
  have hae : ∀ᵐ q : ℝ × E
      ∂((MeasureTheory.volume : Measure (ℝ × E)).restrict (Set.Ioo 0 t_f ×ˢ Set.univ)),
      SatisfiesImplicitHJFormula (TauCeti.PDE.legendreHamiltonian ℓ) g u q.1 q.2 := by
    have hraw := hopfLax_halfNormSq_satisfiesImplicitHJFormula_ae (t_f := t_f)
      hg_lip.continuous.lowerSemicontinuous hg_bdd
    have hIΩ : IsOpen (Set.Ioo (0 : ℝ) t_f ×ˢ (Set.univ : Set E)) := isOpen_Ioo.prod isOpen_univ
    rw [ae_restrict_iff' hIΩ.measurableSet] at hraw ⊢
    filter_upwards [hraw] with q hq hq_mem
    have hu_eq : u q.1 = TauCeti.hopfLax ℓ g q.1 := by
      ext y; exact hopfLaxCauchy_of_ne_zero ℓ g hq_mem.1.1.ne' y
    have hraw_q := hq hq_mem
    rw [satisfiesImplicitHJFormula_iff, implicitHJResidual_apply] at hraw_q ⊢
    rw [hh_eq, hu_eq]
    exact hraw_q
  exact ⟨hℓ_cont.lowerSemicontinuous, hℓ_sc, hℓ_sup, hℓ_bdd, h_bdd, hdiff, hu_lip, hcauchy, hae⟩

/-- **Concrete non-degenerate witness on `EuclideanSpace ℝ (Fin 1)`**: for `t_f = 1`,
`ℓ w = (1 / 2) * ‖w‖ ^ 2`, and `g x = Real.sin (x 0)`, all hypotheses of
`PDE.ImplicitFormulaViscosityHypothesis` and the a.e. implicit solution formula hold jointly for
`u = PDE.hopfLaxCauchy ℓ g` under standard Lean axioms. -/
theorem exists_implicitFormula_halfNormSq_fin1 :
    let E := EuclideanSpace ℝ (Fin 1)
    let ℓ : E → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
    let g : E → ℝ := fun x ↦ Real.sin (x 0)
    let u : ℝ → E → ℝ := hopfLaxCauchy ℓ g
    g (EuclideanSpace.single 0 (Real.pi / 2)) ≠ g 0 ∧
      LowerSemicontinuous ℓ ∧ StrictConvexOn ℝ Set.univ ℓ ∧
      (∀ M : ℝ, ∃ R : ℝ, ∀ w : E, R ≤ ‖w‖ → M * ‖w‖ ≤ ℓ w) ∧
      BddBelow (Set.range ℓ) ∧
      (∀ q : E, BddAbove (Set.range fun w : E ↦ ⟪q, w⟫ - ℓ w)) ∧
      Differentiable ℝ (TauCeti.PDE.legendreHamiltonian ℓ) ∧
      BddBelow (Set.range g) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, LipschitzWith 1 (u t)) ∧
      IsEvolutiveHJCauchySolution (TauCeti.PDE.legendreHamiltonian ℓ) 1 g u ∧
      (∀ᵐ q : ℝ × E
        ∂((MeasureTheory.volume : Measure (ℝ × E)).restrict (Set.Ioo 0 1 ×ˢ Set.univ)),
        SatisfiesImplicitHJFormula (TauCeti.PDE.legendreHamiltonian ℓ) g u q.1 q.2) := by
  intro E ℓ g u
  have hg_bdd : BddBelow (Set.range g) := ⟨-1, Set.forall_mem_range.2 fun x ↦ Real.neg_one_le_sin _⟩
  have hg_lip : LipschitzWith 1 g := by
    have hproj : LipschitzWith 1 (fun x : E ↦ x 0) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        have hsub : x 0 - y 0 = (x - y) 0 := rfl
        rw [Real.dist_eq, hsub, NNReal.coe_one, one_mul, dist_eq_norm]
        exact PiLp.norm_apply_le (x - y) (0 : Fin 1)
    change LipschitzWith 1 (Real.sin ∘ fun x : E ↦ x 0)
    simpa only [one_mul] using Real.lipschitzWith_sin.comp hproj
  have hg_ne : g (EuclideanSpace.single 0 (Real.pi / 2)) ≠ g 0 := by
    simp [g, Real.sin_pi_div_two]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    hopfLax_halfNormSq_satisfies_implicitFormula (t_f := 1) hg_bdd hg_lip
  exact ⟨hg_ne, h1, h2, h3, h4, h5, h6, hg_bdd, h7, h8, h9⟩

/-- **Negative sharpness witness**: on `EuclideanSpace ℝ (Fin 1)` with `h w = (1 / 2) * ‖w‖ ^ 2`,
`t_f = 1`, and `g = 0`, the piecewise-constant function `u t _ = if t = 0 then 0 else 1` solves
`TauCeti.PDE.IsEvolutiveHJSolutionOn` on `(0, 1) × E` and satisfies `u 0 = g`, yet is **not** an
`IsEvolutiveHJCauchySolution` because the initial-time convergence condition fails. -/
theorem not_isEvolutiveHJCauchySolution_piecewise_const_fin1 :
    let E := EuclideanSpace ℝ (Fin 1)
    let h : E → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
    let g : E → ℝ := fun _ ↦ 0
    let u : ℝ → E → ℝ := fun t _ ↦ if t = 0 then 0 else 1
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ h p) (Set.Ioo 0 1) Set.univ u ∧
      (∀ x, u 0 x = g x) ∧ ¬ IsEvolutiveHJCauchySolution h 1 g u := by
  intro E h g u
  have hpde1 : TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ h p) (Set.Ioo 0 1) Set.univ
      (fun _ _ ↦ (1 : ℝ)) := by
    refine (TauCeti.PDE.isEvolutiveHJSolutionOn_iff_classical (isOpen_Ioo.prod isOpen_univ)
      (contDiff_const : ContDiff ℝ 1
        (Function.uncurry fun (_ : ℝ) (_ : E) ↦ (1 : ℝ))).contDiffOn).2 ?_
    intro t _ x _
    simp [h, deriv_const']
  have hpde : TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ h p) (Set.Ioo 0 1) Set.univ u :=
    hpde1.congr (fun _ _ _ ↦ rfl) fun t ht _ _ ↦
      (ite_eq_right_iff.2 fun h0 ↦ (ht.1.ne' h0).elim).symm
  have hnot : ¬ IsEvolutiveHJCauchySolution h 1 g u := by
    intro hc
    have htend := (isEvolutiveHJCauchySolution_iff.1 hc).2.2.2 0 continuousAt_const
    have hconst : Filter.Tendsto (fun _ : ℝ × E ↦ (1 : ℝ))
        (𝓝[Set.Ioo 0 1 ×ˢ Set.univ] (0, (0 : E))) (𝓝 (0 : ℝ)) := by
      refine htend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      rw [Function.uncurry_apply_pair]
      dsimp only [u]
      rw [ite_eq_right_iff.2 fun h0 ↦ (hq.1.1.ne' h0).elim]
    have hne : (𝓝[Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set E)] (0, (0 : E))).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_prod_eq, closure_Ioo zero_ne_one]
      exact ⟨⟨le_rfl, zero_le_one⟩, subset_closure (mem_univ _)⟩
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst)
  exact ⟨hpde, fun _ ↦ ite_eq_left_iff.2 fun h0 ↦ (h0 rfl).elim, hnot⟩

end Witnesses

end PDE

end
