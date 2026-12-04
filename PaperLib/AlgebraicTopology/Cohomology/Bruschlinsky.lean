module

public import PaperLib.AlgebraicTopology.Cohomology.AlexanderSpanierHomotopy
public import PaperLib.AlgebraicTopology.Homotopy.PointedHomotopySet
public import PaperLib.Topology.Circle.Bruschlinsky
public import Mathlib.Topology.UrysohnsLemma

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.PartitionOfUnity

/-!
# The Bruschlinsky Theorem for Degree-1 Alexander–Spanier Cohomology

This module establishes the Bruschlinsky classification theorem identifying the additive group
`Additive (ContinuousMap.Homotopic.Quotient K Circle)` of free circle-homotopy classes `[K, S¹]`
with the first integral Alexander–Spanier cohomology group `ASCohomology K 1` for compact Hausdorff
spaces `K : Type u`, together with contravariant naturality and the pointed-vs-free homotopy
bijection for `Circle`:

1. **Pointwise phase cocycle and Bruschlinsky homomorphism**:
   For any topological space `K` and `f : C(K, Circle)`, `AlgebraicTopology.circlePhaseCocycle f`
   assigns to each pair `(x, y)` the rounded winding increment `round (θ y - θ x)` of a canonical
   pointwise phase section `θ x = Complex.arg (f x) / (2 * π)`. On small neighborhoods where
   `dist (f x) (f y) < 1 / 2`, we have `|θ y - θ x - round (θ y - θ x)| < 1 / 4`, which makes
   `circlePhaseCocycle f` a locally `1`-cocycle, additive up to local vanishing, independent of the
   pointwise section up to a `0`-coboundary, and trivial on maps admitting a continuous global
   phase lift. It therefore yields `AlgebraicTopology.asCohomologyOfCircle` and descends to the
   homomorphism `AlgebraicTopology.bruschlinskyCohomologyHom`.
2. **Injectivity on arbitrary topological spaces**:
   `AlgebraicTopology.bruschlinskyCohomologyHom_injective` proves that for any topological space
   `K`, if `bruschlinskyCohomologyHom K q = 0`, then any `0`-cochain witnessing the coboundary
   shifts the pointwise phase section to a continuous global lift `K → ℝ`, so `q = 0`.
3. **Surjectivity and natural isomorphism on compact Hausdorff spaces**:
   `AlgebraicTopology.bruschlinskyCohomologyHom_surjective` uses compactness and a subordinate
   continuous partition of unity to patch local cocycle increments into a continuous map
   `K → Circle` realizing any class `[c] ∈ ASCohomology K 1`. Combining injectivity and
   surjectivity yields the additive isomorphism `AlgebraicTopology.compactBruschlinskyEquiv` and
   its contravariant naturality `AlgebraicTopology.compactBruschlinskyEquiv_naturality`.
4. **Pointed versus free circle homotopy**:
   `AlgebraicTopology.pointedHomotopySetCircleEquiv` proves that the forgetful quotient map
   `TauCeti.PointedHomotopySet W w₀ Circle 1 → ContinuousMap.Homotopic.Quotient W Circle` is a
   bijection for every based topological space `(W, w₀)`.
5. **Nontrivial witness on `Circle`**:
   `AlgebraicTopology.nontrivial_asCohomology_circle_one` deduces nontriviality of
   `ASCohomology Circle 1` from the nontriviality of `[Circle, Circle]`.

## Main declarations

- `AlgebraicTopology.circlePhaseCocycle`, `AlgebraicTopology.asCohomologyOfCircle`,
  `AlgebraicTopology.asCohomologyOfCircle_eq_of_section`,
  `AlgebraicTopology.asCohomologyOfCircle_eq_zero_of_hasPhaseLift`,
  `AlgebraicTopology.bruschlinskyCohomologyHom`,
  `AlgebraicTopology.bruschlinskyCohomologyHom_injective`,
  `AlgebraicTopology.bruschlinskyCohomologyHom_surjective`,
  `AlgebraicTopology.bruschlinskyCohomologyHom_naturality`.
- `AlgebraicTopology.compactBruschlinskyEquiv`,
  `AlgebraicTopology.compactBruschlinskyEquiv_naturality`.
- `AlgebraicTopology.pointedHomotopySetCircleEquiv`.
- `AlgebraicTopology.nontrivial_asCohomology_circle_one`.
-/

public section

open Real Set Topology

namespace AlgebraicTopology

universe u v

/-! ### 1. Chord–Angle Estimates and Pointwise Phase Cocycles -/

section PhaseCocycle

private noncomputable def argPhaseSection {K : Type u} [TopologicalSpace K]
    (f : C(K, Circle)) (x : K) : ℝ :=
  Complex.arg (f x) / (2 * π)

private lemma exp_two_pi_mul_argPhaseSection {K : Type u} [TopologicalSpace K]
    (f : C(K, Circle)) (x : K) :
    Circle.exp (2 * π * argPhaseSection f x) = f x := by
  rw [argPhaseSection, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]

private lemma circle_dist_eq (z w : Circle) : dist z w = ‖(z : ℂ) - (w : ℂ)‖ :=
  (Subtype.dist_eq z w).trans (Complex.dist_eq _ _)

private lemma four_mul_abs_sub_round_le_dist_exp_one (t : ℝ) :
    4 * |t - round t| ≤ dist (Circle.exp (2 * π * t)) 1 := by
  set r : ℝ := t - round t
  have hr : |r| ≤ 1 / 2 := abs_sub_round t
  have hexp : Circle.exp (2 * π * t) = Circle.exp (2 * π * r) := by
    have ht : 2 * π * t = 2 * π * r + (round t : ℤ) * (2 * π) := by
      simp only [r]; ring
    rw [ht, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hdist : dist (Circle.exp (2 * π * r)) 1 = 2 * |Real.sin (π * r)| := by
    rw [circle_dist_eq, Circle.coe_exp, Circle.coe_one]
    have hmul : ((2 * π * r : ℝ) : ℂ) * Complex.I = Complex.I * ((2 * π * r : ℝ) : ℂ) :=
      mul_comm _ _
    rw [hmul, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
      show 2 * π * r / 2 = π * r by ring]
  have hsin : |Real.sin (π * r)| = Real.sin (π * |r|) := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi]
    · rw [abs_mul, abs_of_pos pi_pos]
    · rw [abs_mul, abs_of_pos pi_pos]
      nlinarith [pi_pos]
  have hle : 2 / π * (π * |r|) ≤ Real.sin (π * |r|) := by
    refine Real.mul_le_sin (mul_nonneg pi_pos.le (abs_nonneg r)) ?_
    nlinarith [pi_pos]
  have hsimp : 2 / π * (π * |r|) = 2 * |r| := by
    field_simp [pi_ne_zero]
  rw [hexp, hdist, hsin]
  linarith [hle, hsimp]

private lemma four_mul_abs_sub_round_le_dist {a b : ℝ} {z w : Circle}
    (ha : Circle.exp (2 * π * a) = z) (hb : Circle.exp (2 * π * b) = w) :
    4 * |(b - a) - round (b - a)| ≤ dist z w := by
  have hle := four_mul_abs_sub_round_le_dist_exp_one (b - a)
  have hdist : dist (Circle.exp (2 * π * (b - a))) 1 = dist z w := by
    have hexp : Circle.exp (2 * π * (b - a)) = w * z⁻¹ := by
      rw [mul_sub, Circle.exp_sub, ha, hb, div_eq_mul_inv]
    rw [hexp, circle_dist_eq, circle_dist_eq, Circle.coe_one, Circle.coe_mul, Circle.coe_inv]
    have hfac : (w : ℂ) * (z : ℂ)⁻¹ - 1 = ((w : ℂ) - (z : ℂ)) * (z : ℂ)⁻¹ := by
      have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
      field_simp [hz]
    rw [hfac, norm_mul, norm_inv, Circle.norm_coe, inv_one, mul_one, norm_sub_rev]
  exact hdist ▸ hle

private lemma round_eq_of_abs_sub_lt_half {x : ℝ} {n : ℤ} (hx : |x - n| < 1 / 2) :
    round x = n := by
  rw [round_eq_iff, mem_Ico]
  rw [abs_sub_lt_iff] at hx
  exact ⟨by linarith, by linarith⟩

private lemma int_eq_zero_of_abs_lt_one {n : ℤ} (hn : |(n : ℝ)| < 1) : n = 0 := by
  rw [abs_lt] at hn
  have h1 : (-1 : ℤ) < n := by exact_mod_cast hn.1
  have h2 : n < (1 : ℤ) := by exact_mod_cast hn.2
  omega

private noncomputable def rawPhaseCocycle {K : Type u} (θ : K → ℝ) (p : Fin 2 → K) : ℤ :=
  round (θ (p 1) - θ (p 0))

private lemma rawASCoboundary_one_apply {K : Type u} (ψ : (Fin 2 → K) → ℤ) (p : Fin 3 → K) :
    rawASCoboundary 1 ψ p = ψ ![p 1, p 2] - ψ ![p 0, p 2] + ψ ![p 0, p 1] := by
  rw [rawASCoboundary_def, Fin.sum_univ_three]
  have h0 : p ∘ (0 : Fin 3).succAbove = ![p 1, p 2] := by ext t; fin_cases t <;> rfl
  have h1 : p ∘ (1 : Fin 3).succAbove = ![p 0, p 2] := by ext t; fin_cases t <;> rfl
  have h2 : p ∘ (2 : Fin 3).succAbove = ![p 0, p 1] := by ext t; fin_cases t <;> rfl
  rw [h0, h1, h2]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
    Fin.val_two, show (-1 : ℤ) ^ 2 = 1 by norm_num]
  ring

private lemma rawASCoboundary_zero_apply {K : Type u} (ψ : (Fin 1 → K) → ℤ) (p : Fin 2 → K) :
    rawASCoboundary 0 ψ p = ψ (fun _ ↦ p 1) - ψ (fun _ ↦ p 0) := by
  rw [rawASCoboundary_def, Fin.sum_univ_two]
  have h0 : p ∘ (0 : Fin 2).succAbove = (fun _ ↦ p 1) := by ext t; fin_cases t; rfl
  have h1 : p ∘ (1 : Fin 2).succAbove = (fun _ ↦ p 0) := by ext t; fin_cases t; rfl
  rw [h0, h1]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul]
  ring

private lemma isLocallyZero_rawASCoboundary_rawPhaseCocycle {K : Type u} [TopologicalSpace K]
    {f : C(K, Circle)} {θ : K → ℝ} (hθ : ∀ x, Circle.exp (2 * π * θ x) = f x) :
    IsLocallyZeroASCochain 2 (rawASCoboundary 1 (rawPhaseCocycle θ)) := by
  rw [isLocallyZeroASCochain_iff_forall]
  intro x₀
  refine ⟨f ⁻¹' Metric.ball (f x₀) (1 / 4), Metric.isOpen_ball.preimage f.continuous,
    Metric.mem_ball_self (by norm_num), fun p hp ↦ ?_⟩
  have hbd : ∀ i j : Fin 3,
      |θ (p j) - θ (p i) - round (θ (p j) - θ (p i))| < 1 / 4 := fun i j ↦ by
    have hdist : dist (f (p i)) (f (p j)) < 1 / 2 := by
      have hi : dist (f (p i)) (f x₀) < 1 / 4 := hp ⟨i, rfl⟩
      have hj : dist (f (p j)) (f x₀) < 1 / 4 := hp ⟨j, rfl⟩
      linarith [dist_triangle_right (f (p i)) (f (p j)) (f x₀)]
    have h4 := four_mul_abs_sub_round_le_dist (hθ (p i)) (hθ (p j))
    linarith
  rw [rawASCoboundary_one_apply]
  refine int_eq_zero_of_abs_lt_one ?_
  have h12 := hbd 1 2
  have h02 := hbd 0 2
  have h01 := hbd 0 1
  simp only [rawPhaseCocycle, Matrix.cons_val_zero, Matrix.cons_val_one] at *
  have hid : ((round (θ (p 2) - θ (p 1)) - round (θ (p 2) - θ (p 0)) +
      round (θ (p 1) - θ (p 0)) : ℤ) : ℝ) =
      -(θ (p 2) - θ (p 1) - round (θ (p 2) - θ (p 1))) +
        (θ (p 2) - θ (p 0) - round (θ (p 2) - θ (p 0))) -
        (θ (p 1) - θ (p 0) - round (θ (p 1) - θ (p 0))) := by
    push_cast; ring
  rw [hid]
  have habs1 := abs_sub (-(θ (p 2) - θ (p 1) - round (θ (p 2) - θ (p 1))) +
    (θ (p 2) - θ (p 0) - round (θ (p 2) - θ (p 0))))
    (θ (p 1) - θ (p 0) - round (θ (p 1) - θ (p 0)))
  have habs2 := abs_add_le (-(θ (p 2) - θ (p 1) - round (θ (p 2) - θ (p 1))))
    (θ (p 2) - θ (p 0) - round (θ (p 2) - θ (p 0)))
  rw [abs_neg] at habs2
  linarith

private lemma rawPhaseCocycle_sub_eq_rawASCoboundary {K : Type u} [TopologicalSpace K]
    {f : C(K, Circle)} {θ₁ θ₂ : K → ℝ}
    (h₁ : ∀ x, Circle.exp (2 * π * θ₁ x) = f x)
    (h₂ : ∀ x, Circle.exp (2 * π * θ₂ x) = f x) :
    ∃ ψ : (Fin 1 → K) → ℤ,
      rawPhaseCocycle θ₁ - rawPhaseCocycle θ₂ = rawASCoboundary 0 ψ := by
  have hm : ∀ x : K, ∃ m : ℤ, θ₁ x = θ₂ x + m := fun x ↦ by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp ((h₁ x).trans (h₂ x).symm)
    refine ⟨m, ?_⟩
    apply mul_left_cancel₀ Real.two_pi_pos.ne'
    linarith
  choose m hm using hm
  refine ⟨fun q ↦ m (q 0), ?_⟩
  ext p
  rw [Pi.sub_apply, rawPhaseCocycle, rawPhaseCocycle, rawASCoboundary_zero_apply,
    hm (p 1), hm (p 0)]
  have hsub : θ₂ (p 1) + (m (p 1) : ℝ) - (θ₂ (p 0) + (m (p 0) : ℝ)) =
      (θ₂ (p 1) - θ₂ (p 0)) + ((m (p 1) - m (p 0) : ℤ) : ℝ) := by
    push_cast; ring
  rw [hsub, round_add_intCast]
  ring

private noncomputable def rawPhaseCocycleClass {K : Type u} [TopologicalSpace K]
    {f : C(K, Circle)} (θ : K → ℝ) (hθ : ∀ x, Circle.exp (2 * π * θ x) = f x) :
    ASCohomology K 1 :=
  QuotientAddGroup.mk' (asCoboundarySubgroup K 1)
    ⟨asCochainMk (rawPhaseCocycle θ), by
      rw [mem_asCocycleSubgroup_iff, asCoboundary_asCochainMk, asCochainMk_eq_zero_iff]
      exact isLocallyZero_rawASCoboundary_rawPhaseCocycle hθ⟩

private lemma rawPhaseCocycleClass_eq {K : Type u} [TopologicalSpace K]
    {f : C(K, Circle)} {θ₁ θ₂ : K → ℝ}
    (h₁ : ∀ x, Circle.exp (2 * π * θ₁ x) = f x)
    (h₂ : ∀ x, Circle.exp (2 * π * θ₂ x) = f x) :
    rawPhaseCocycleClass θ₁ h₁ = rawPhaseCocycleClass θ₂ h₂ := by
  obtain ⟨ψ, hψ⟩ := rawPhaseCocycle_sub_eq_rawASCoboundary h₁ h₂
  rw [rawPhaseCocycleClass, rawPhaseCocycleClass, ← sub_eq_zero,
    ← map_sub (QuotientAddGroup.mk' (asCoboundarySubgroup K 1)),
    ← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk', mem_asCoboundarySubgroup_succ_iff]
  refine ⟨asCochainMk ψ, ?_⟩
  change asCoboundary K 0 (asCochainMk ψ) =
    asCochainMk (rawPhaseCocycle θ₁) - asCochainMk (rawPhaseCocycle θ₂)
  rw [asCoboundary_asCochainMk, ← map_sub, hψ]

/-- Canonical pointwise phase $1$-cochain of `f : C(K, Circle)`, assigning to a pair `(x, y)`
the rounded phase difference `round (Complex.arg (f y) / (2 * π) - Complex.arg (f x) / (2 * π))`.
-/
noncomputable def circlePhaseCocycle {K : Type u} [TopologicalSpace K] (f : C(K, Circle)) :
    (Fin 2 → K) → ℤ :=
  rawPhaseCocycle (argPhaseSection f)

/-- Equational unfolding of `AlgebraicTopology.circlePhaseCocycle`. -/
theorem circlePhaseCocycle_def {K : Type u} [TopologicalSpace K] (f : C(K, Circle)) :
    circlePhaseCocycle f =
      fun p : Fin 2 → K ↦
        round (Complex.arg (f (p 1)) / (2 * π) - Complex.arg (f (p 0)) / (2 * π)) := by rfl

/-- Pointwise evaluation of `AlgebraicTopology.circlePhaseCocycle`. -/
@[simp, grind =] theorem circlePhaseCocycle_apply {K : Type u} [TopologicalSpace K]
    (f : C(K, Circle)) (p : Fin 2 → K) :
    circlePhaseCocycle f p =
      round (Complex.arg (f (p 1)) / (2 * π) - Complex.arg (f (p 0)) / (2 * π)) := by rfl

/-- `AlgebraicTopology.circlePhaseCocycle f` is locally a $1$-cocycle on any topological space `K`.
-/
theorem isLocallyZero_rawASCoboundary_circlePhaseCocycle {K : Type u} [TopologicalSpace K]
    (f : C(K, Circle)) :
    IsLocallyZeroASCochain 2 (rawASCoboundary 1 (circlePhaseCocycle f)) :=
  isLocallyZero_rawASCoboundary_rawPhaseCocycle (exp_two_pi_mul_argPhaseSection f)

/-- Additive group homomorphism `Additive (C(K, Circle)) →+ ASCohomology K 1` sending a continuous
circle-valued map `f` to the Alexander–Spanier cohomology class of `circlePhaseCocycle f`. -/
noncomputable def asCohomologyOfCircle (K : Type u) [TopologicalSpace K] :
    Additive (C(K, Circle)) →+ ASCohomology K 1 where
  toFun f := rawPhaseCocycleClass (argPhaseSection f.toMul)
    (exp_two_pi_mul_argPhaseSection f.toMul)
  map_zero' := by
    have h0exp : ∀ x : K, Circle.exp (2 * π * (0 : K → ℝ) x) = (1 : C(K, Circle)) x := fun _ ↦ by
      simp
    have h0 : rawPhaseCocycleClass (0 : K → ℝ) h0exp = 0 := by
      rw [rawPhaseCocycleClass, ← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk',
        mem_asCoboundarySubgroup_succ_iff]
      have hraw : rawPhaseCocycle (0 : K → ℝ) = 0 := by
        ext p
        simp [rawPhaseCocycle]
      exact ⟨0, by simp [hraw]⟩
    exact (rawPhaseCocycleClass_eq (exp_two_pi_mul_argPhaseSection (1 : C(K, Circle)))
      h0exp).trans h0
  map_add' f g := by
    let θf := argPhaseSection f.toMul
    let θg := argPhaseSection g.toMul
    have hfg : ∀ x, Circle.exp (2 * π * (θf x + θg x)) = (f.toMul * g.toMul) x := fun x ↦ by
      rw [mul_add, Circle.exp_add, exp_two_pi_mul_argPhaseSection,
        exp_two_pi_mul_argPhaseSection]
      rfl
    have hclass : rawPhaseCocycleClass (argPhaseSection (f.toMul * g.toMul))
        (exp_two_pi_mul_argPhaseSection (f.toMul * g.toMul)) =
        rawPhaseCocycleClass (θf + θg) hfg :=
      rawPhaseCocycleClass_eq _ hfg
    change rawPhaseCocycleClass (argPhaseSection (f + g).toMul)
        (exp_two_pi_mul_argPhaseSection (f + g).toMul) =
      rawPhaseCocycleClass (argPhaseSection f.toMul) (exp_two_pi_mul_argPhaseSection f.toMul) +
        rawPhaseCocycleClass (argPhaseSection g.toMul) (exp_two_pi_mul_argPhaseSection g.toMul)
    rw [toMul_add, hclass]
    refine congrArg (QuotientAddGroup.mk' (asCoboundarySubgroup K 1)) (Subtype.ext ?_)
    change asCochainMk (rawPhaseCocycle (θf + θg)) =
      asCochainMk (circlePhaseCocycle f.toMul) + asCochainMk (circlePhaseCocycle g.toMul)
    rw [← map_add, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff,
      isLocallyZeroASCochain_iff_forall]
    intro x₀
    let V := f.toMul ⁻¹' Metric.ball (f.toMul x₀) (1 / 4) ∩
      g.toMul ⁻¹' Metric.ball (g.toMul x₀) (1 / 4)
    refine ⟨V, (Metric.isOpen_ball.preimage f.toMul.continuous).inter
        (Metric.isOpen_ball.preimage g.toMul.continuous),
      ⟨Metric.mem_ball_self (by norm_num), Metric.mem_ball_self (by norm_num)⟩, fun p hp ↦ ?_⟩
    have hf_dist : dist (f.toMul (p 0)) (f.toMul (p 1)) < 1 / 2 := by
      have h0 : dist (f.toMul (p 0)) (f.toMul x₀) < 1 / 4 := (hp ⟨0, rfl⟩).1
      have h1 : dist (f.toMul (p 1)) (f.toMul x₀) < 1 / 4 := (hp ⟨1, rfl⟩).1
      linarith [dist_triangle_right (f.toMul (p 0)) (f.toMul (p 1)) (f.toMul x₀)]
    have hg_dist : dist (g.toMul (p 0)) (g.toMul (p 1)) < 1 / 2 := by
      have h0 : dist (g.toMul (p 0)) (g.toMul x₀) < 1 / 4 := (hp ⟨0, rfl⟩).2
      have h1 : dist (g.toMul (p 1)) (g.toMul x₀) < 1 / 4 := (hp ⟨1, rfl⟩).2
      linarith [dist_triangle_right (g.toMul (p 0)) (g.toMul (p 1)) (g.toMul x₀)]
    have hf_err : |θf (p 1) - θf (p 0) - round (θf (p 1) - θf (p 0))| < 1 / 4 := by
      have h4 := four_mul_abs_sub_round_le_dist (exp_two_pi_mul_argPhaseSection f.toMul (p 0))
        (exp_two_pi_mul_argPhaseSection f.toMul (p 1))
      linarith
    have hg_err : |θg (p 1) - θg (p 0) - round (θg (p 1) - θg (p 0))| < 1 / 4 := by
      have h4 := four_mul_abs_sub_round_le_dist (exp_two_pi_mul_argPhaseSection g.toMul (p 0))
        (exp_two_pi_mul_argPhaseSection g.toMul (p 1))
      linarith
    have hround : round ((θf + θg) (p 1) - (θf + θg) (p 0)) =
        circlePhaseCocycle f.toMul p + circlePhaseCocycle g.toMul p := by
      refine round_eq_of_abs_sub_lt_half ?_
      have heq : (θf + θg) (p 1) - (θf + θg) (p 0) -
          ((circlePhaseCocycle f.toMul p + circlePhaseCocycle g.toMul p : ℤ) : ℝ) =
          (θf (p 1) - θf (p 0) - round (θf (p 1) - θf (p 0))) +
            (θg (p 1) - θg (p 0) - round (θg (p 1) - θg (p 0))) := by
        simp only [circlePhaseCocycle, rawPhaseCocycle, Pi.add_apply]; push_cast; ring
      rw [heq]
      exact (abs_add_le _ _).trans_lt (by linarith)
    simp only [Pi.sub_apply, Pi.add_apply, rawPhaseCocycle] at hround ⊢
    rw [hround, sub_self]

/-- Evaluation of `AlgebraicTopology.asCohomologyOfCircle` on a continuous map `f : C(K, Circle)`.
-/
@[simp, grind =] theorem asCohomologyOfCircle_apply {K : Type u} [TopologicalSpace K]
    (f : C(K, Circle)) :
    asCohomologyOfCircle K (Additive.ofMul f) =
      QuotientAddGroup.mk' (asCoboundarySubgroup K 1)
        ⟨asCochainMk (circlePhaseCocycle f), by
          rw [mem_asCocycleSubgroup_iff, asCoboundary_asCochainMk, asCochainMk_eq_zero_iff]
          exact isLocallyZero_rawASCoboundary_circlePhaseCocycle f⟩ := by rfl

/-- Any pointwise phase section `θ : K → ℝ` satisfying `∀ x, Circle.exp (2 * π * θ x) = f x`
represents `AlgebraicTopology.asCohomologyOfCircle K (Additive.ofMul f)` via the rounded
increment cocycle `(x, y) ↦ round (θ y - θ x)`. -/
theorem asCohomologyOfCircle_eq_of_section {K : Type u} [TopologicalSpace K] (f : C(K, Circle))
    (θ : K → ℝ) (hθ : ∀ x, Circle.exp (2 * π * θ x) = f x) :
    asCohomologyOfCircle K (Additive.ofMul f) =
      QuotientAddGroup.mk' (asCoboundarySubgroup K 1)
        ⟨asCochainMk (fun p : Fin 2 → K ↦ round (θ (p 1) - θ (p 0))), by
          rw [mem_asCocycleSubgroup_iff, asCoboundary_asCochainMk, asCochainMk_eq_zero_iff]
          exact isLocallyZero_rawASCoboundary_rawPhaseCocycle hθ⟩ :=
  rawPhaseCocycleClass_eq (exp_two_pi_mul_argPhaseSection f) hθ

/-- Every continuous map `f : C(K, Circle)` admitting a continuous global real phase lift
maps to `0` under `AlgebraicTopology.asCohomologyOfCircle`. -/
theorem asCohomologyOfCircle_eq_zero_of_hasPhaseLift {K : Type u} [TopologicalSpace K]
    {f : C(K, Circle)} (hf : f.HasPhaseLift) :
    asCohomologyOfCircle K (Additive.ofMul f) = 0 := by
  let θ : K → ℝ := fun x ↦ hf.phaseLift x / (2 * π)
  have hθ : ∀ x, Circle.exp (2 * π * θ x) = f x := fun x ↦ by
    simp only [θ, mul_div_cancel₀ _ Real.two_pi_pos.ne', hf.exp_phaseLift]
  rw [asCohomologyOfCircle_eq_of_section f θ hθ, ← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk',
    mem_asCoboundarySubgroup_succ_iff]
  refine ⟨0, ?_⟩
  rw [map_zero, eq_comm]
  change asCochainMk (fun p : Fin 2 → K ↦ round (θ (p 1) - θ (p 0))) = 0
  rw [asCochainMk_eq_zero_iff, isLocallyZeroASCochain_iff_forall]
  intro x₀
  have hcont : Continuous θ := hf.phaseLift.continuous.div_const (2 * π)
  refine ⟨θ ⁻¹' Metric.ball (θ x₀) (1 / 4), Metric.isOpen_ball.preimage hcont,
    Metric.mem_ball_self (by norm_num), fun p hp ↦ ?_⟩
  have h0 : |θ (p 0) - θ x₀| < 1 / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hp ⟨0, rfl⟩
  have h1 : |θ (p 1) - θ x₀| < 1 / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hp ⟨1, rfl⟩
  have hsub : |θ (p 1) - θ (p 0)| < 1 / 2 := by
    have htri := abs_sub_le (θ (p 1)) (θ x₀) (θ (p 0))
    rw [abs_sub_comm (θ x₀) (θ (p 0))] at htri
    linarith
  exact round_eq_of_abs_sub_lt_half (by simpa using hsub)

/-- The Bruschlinsky homomorphism `Additive (ContinuousMap.Homotopic.Quotient K Circle) →+
ASCohomology K 1` descended from `AlgebraicTopology.asCohomologyOfCircle`. -/
noncomputable def bruschlinskyCohomologyHom (K : Type u) [TopologicalSpace K] :
    Additive (ContinuousMap.Homotopic.Quotient K Circle) →+ ASCohomology K 1 where
  toFun q := Quotient.lift (s := ContinuousMap.Homotopic.setoid K Circle)
    (fun f ↦ asCohomologyOfCircle K (Additive.ofMul f))
    (fun f g hfg ↦ by
      rw [← sub_eq_zero, ← map_sub]
      change asCohomologyOfCircle K (Additive.ofMul (f / g)) = 0
      refine asCohomologyOfCircle_eq_zero_of_hasPhaseLift ?_
      rw [ContinuousMap.hasPhaseLift_iff_homotopic_one]
      have hdiv : (f / g).Homotopic (g / g) :=
        ContinuousMap.Homotopic.div (ContinuousMap.Homotopic.setoid_r_iff.mp hfg) (.refl g)
      simpa [div_self'] using hdiv)
    q.toMul
  map_zero' := (asCohomologyOfCircle K).map_zero
  map_add' q₁ q₂ := by
    induction q₁ using Additive.rec with | ofMul m₁ =>
    induction q₂ using Additive.rec with | ofMul m₂ =>
    induction m₁, m₂ using ContinuousMap.Homotopic.Quotient.ind₂ with | h f g =>
    exact (asCohomologyOfCircle K).map_add (Additive.ofMul f) (Additive.ofMul g)

/-- Equational unfolding of `AlgebraicTopology.bruschlinskyCohomologyHom`. -/
theorem bruschlinskyCohomologyHom_def (K : Type u) [TopologicalSpace K]
    (q : Additive (ContinuousMap.Homotopic.Quotient K Circle)) :
    bruschlinskyCohomologyHom K q =
      Quotient.lift (s := ContinuousMap.Homotopic.setoid K Circle)
        (fun f ↦ asCohomologyOfCircle K (Additive.ofMul f))
        (fun f g hfg ↦ by
          rw [← sub_eq_zero, ← map_sub]
          change asCohomologyOfCircle K (Additive.ofMul (f / g)) = 0
          refine asCohomologyOfCircle_eq_zero_of_hasPhaseLift ?_
          rw [ContinuousMap.hasPhaseLift_iff_homotopic_one]
          have hdiv : (f / g).Homotopic (g / g) :=
            ContinuousMap.Homotopic.div (ContinuousMap.Homotopic.setoid_r_iff.mp hfg) (.refl g)
          simpa [div_self'] using hdiv)
        q.toMul := by rfl

/-- Evaluation of `AlgebraicTopology.bruschlinskyCohomologyHom` on `[f]`. -/
@[simp, grind =] theorem bruschlinskyCohomologyHom_mk {K : Type u} [TopologicalSpace K]
    (f : C(K, Circle)) :
    bruschlinskyCohomologyHom K (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk f)) =
      asCohomologyOfCircle K (Additive.ofMul f) := by rfl

end PhaseCocycle

/-! ### 2. Injectivity on Arbitrary Topological Spaces -/

section Injectivity

/-- On **any** topological space `K`, the Bruschlinsky homomorphism
`AlgebraicTopology.bruschlinskyCohomologyHom K` is injective: any circle-valued map whose phase
cocycle is an Alexander–Spanier $1$-coboundary admits a continuous global real phase lift. -/
theorem bruschlinskyCohomologyHom_injective (K : Type u) [TopologicalSpace K] :
    Function.Injective (bruschlinskyCohomologyHom K) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
  intro q hq
  induction q using Additive.rec with | ofMul m =>
  induction m using ContinuousMap.Homotopic.Quotient.ind with | h f =>
  rw [AddMonoidHom.mem_ker, bruschlinskyCohomologyHom_mk, asCohomologyOfCircle_apply,
    ← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk', mem_asCoboundarySubgroup_succ_iff] at hq
  obtain ⟨b, hb⟩ := hq
  obtain ⟨ψ, rfl⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup K 0) b
  change asCoboundary K 0 (asCochainMk ψ) = asCochainMk (circlePhaseCocycle f) at hb
  rw [asCoboundary_asCochainMk, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff,
    isLocallyZeroASCochain_iff_forall] at hb
  let m : K → ℤ := fun x ↦ ψ (fun _ ↦ x)
  let θ' : K → ℝ := fun x ↦ argPhaseSection f x - (m x : ℝ)
  have hθ'_cont : Continuous θ' := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨V, hVo, hx₀V, hVz⟩ := hb x₀
    refine eventually_nhds_iff.mpr ⟨V ∩ f ⁻¹' Metric.ball (f x₀) (4 * ε), fun x hx ↦ ?_,
      hVo.inter (Metric.isOpen_ball.preimage f.continuous),
      ⟨hx₀V, Metric.mem_ball_self (by positivity)⟩⟩
    have hpV : range ![x₀, x] ⊆ V := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hx₀V
      · exact hx.1
    have hdiff0 := hVz ![x₀, x] hpV
    simp only [Pi.sub_apply, rawASCoboundary_zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, circlePhaseCocycle_apply] at hdiff0
    have hm_eq : round (argPhaseSection f x - argPhaseSection f x₀) = m x - m x₀ := by
      change m x - m x₀ - round (argPhaseSection f x - argPhaseSection f x₀) = 0 at hdiff0
      linarith [hdiff0]
    have h4 := four_mul_abs_sub_round_le_dist (exp_two_pi_mul_argPhaseSection f x₀)
      (exp_two_pi_mul_argPhaseSection f x)
    have hfdist : dist (f x₀) (f x) < 4 * ε := by
      simpa [Metric.mem_ball, dist_comm] using hx.2
    have hθdist : dist (θ' x) (θ' x₀) =
        |(argPhaseSection f x - argPhaseSection f x₀) -
          round (argPhaseSection f x - argPhaseSection f x₀)| := by
      rw [Real.dist_eq, hm_eq]
      dsimp only [θ']
      push_cast
      ring_nf
    rw [hθdist]
    linarith
  have hlift : f.HasPhaseLift := by
    refine ContinuousMap.hasPhaseLift_iff.mpr ⟨⟨fun x ↦ 2 * π * θ' x,
      continuous_const.mul hθ'_cont⟩, fun x ↦ ?_⟩
    dsimp only [ContinuousMap.coe_mk, θ']
    rw [mul_sub, Circle.exp_sub, exp_two_pi_mul_argPhaseSection, mul_comm (2 * π),
      Circle.exp_int_mul_two_pi, div_one]
  exact congrArg Additive.ofMul
    (ContinuousMap.Homotopic.Quotient.mk_eq_one_iff_hasPhaseLift.mpr hlift)

end Injectivity

/-! ### 3. Surjectivity, Natural Isomorphism, and Pointed-vs-Free Equivalence -/

section SurjectivityAndEquiv

/-- For every compact Hausdorff space `K : Type u`, the Bruschlinsky homomorphism
`AlgebraicTopology.bruschlinskyCohomologyHom K` is surjective onto `ASCohomology K 1`. -/
theorem bruschlinskyCohomologyHom_surjective (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] :
    Function.Surjective (bruschlinskyCohomologyHom K) := by
  intro a
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (asCoboundarySubgroup K 1) a
  obtain ⟨φ, hcφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup K 1) c.1
  change asCochainMk φ = c.1 at hcφ
  have hcocyc : IsLocallyZeroASCochain 2 (rawASCoboundary 1 φ) := by
    have hc2 : asCoboundary K 1 c.1 = 0 := c.2
    rw [← asCochainMk_eq_zero_iff, ← asCoboundary_asCochainMk, hcφ, hc2]
  rw [isLocallyZeroASCochain_iff_forall] at hcocyc
  choose V hVo hzV hVz using hcocyc
  obtain ⟨T, hTcov⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun z _ ↦ mem_iUnion.mpr ⟨z, hzV z⟩)
  let n : ℕ := T.card
  let e : T ≃ Fin n := T.equivFin
  let xPts : Fin n → K := fun i ↦ (e.symm i : K)
  let U : Fin n → Set K := fun i ↦ V (xPts i)
  have hUo : ∀ i, IsOpen (U i) := fun i ↦ hVo (xPts i)
  have hxU : ∀ i, xPts i ∈ U i := fun i ↦ hzV (xPts i)
  have hUcov : (univ : Set K) ⊆ ⋃ i, U i := fun z hz ↦ by
    obtain ⟨k, hkT, hzk⟩ := mem_iUnion₂.mp (hTcov hz)
    exact mem_iUnion.mpr ⟨e ⟨k, hkT⟩, by simpa [U, xPts] using hzk⟩
  obtain ⟨ψ, hψ_supp, hψ_sum, _⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (t := (univ : Set K)) hUo isCompact_univ hUcov
  have hcocyc_U : ∀ i : Fin n, ∀ a b c : K,
      a ∈ U i → b ∈ U i → c ∈ U i → φ ![a, c] = φ ![a, b] + φ ![b, c] := fun i a b c ha hb hc ↦ by
    have hz := hVz (xPts i) ![a, b, c] (by
      rintro _ ⟨j, rfl⟩
      fin_cases j <;> assumption)
    rw [rawASCoboundary_one_apply] at hz
    have h0 : ![a, b, c] 0 = a := rfl
    have h1 : ![a, b, c] 1 = b := rfl
    have h2 : ![a, b, c] 2 = c := rfl
    rw [h0, h1, h2] at hz
    linarith
  let F : K → ℝ := fun x ↦ ∑ i : Fin n, ψ i x * (φ ![xPts i, x] : ℝ)
  have hloc : ∀ p : K, ∃ (Op : Set K) (gp : C(K, ℝ)),
      IsOpen Op ∧ p ∈ Op ∧ (∃ i₀ : Fin n, Op ⊆ U i₀) ∧
      ∀ x ∈ Op, F x = gp x + (φ ![p, x] : ℝ) := fun p ↦ by
    classical
    let Ip : Finset (Fin n) := Finset.univ.filter (fun i ↦ p ∈ U i)
    have hp_sum : ∑ i ∈ Ip, ψ i p = 1 := by
      have h1 : (∑ i : Fin n, ψ i p) = 1 := by
        simpa [Finset.sum_apply] using hψ_sum (mem_univ p)
      rw [← h1, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i ↦ p ∈ U i)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ p ∉ U i), ψ i p = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot : p ∉ U i := (Finset.mem_filter.mp hi).2
        by_contra hne
        exact hnot (hψ_supp i (subset_closure hne))
      rw [hzero, add_zero]
    have hIp_ne : Ip.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hp_sum
      exact zero_ne_one hp_sum
    obtain ⟨i₀, hi₀⟩ := hIp_ne
    let Op : Set K := (⋂ i ∈ Ip, U i) ∩ (⋂ i ∈ Finset.univ \ Ip, (tsupport (ψ i))ᶜ)
    have hOp_open : IsOpen Op :=
      (isOpen_biInter_finset fun i _ ↦ hUo i).inter
        (isOpen_biInter_finset fun i _ ↦ isClosed_closure.isOpen_compl)
    have hp_Op : p ∈ Op := by
      refine ⟨mem_iInter₂.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2,
        mem_iInter₂.mpr fun i hi ↦ ?_⟩
      have hnot : p ∉ U i := fun hmem ↦ (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
      exact fun hmem ↦ hnot (hψ_supp i hmem)
    let gp : C(K, ℝ) :=
      ∑ i ∈ Ip, ContinuousMap.const K (φ ![xPts i, p] : ℝ) * ψ i
    refine ⟨Op, gp, hOp_open, hp_Op, ⟨i₀, fun x hx ↦ mem_iInter₂.mp hx.1 i₀ hi₀⟩,
      fun x hx ↦ ?_⟩
    have hx_sum : ∑ i ∈ Ip, ψ i x = 1 := by
      have h1 : (∑ i : Fin n, ψ i x) = 1 := by
        simpa [Finset.sum_apply] using hψ_sum (mem_univ x)
      rw [← h1, ← Finset.union_sdiff_of_subset (Finset.subset_univ Ip),
        Finset.sum_union disjoint_sdiff_self_right]
      have hzero : ∑ i ∈ Finset.univ \ Ip, ψ i x = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot : x ∉ tsupport (ψ i) := mem_iInter₂.mp hx.2 i hi
        by_contra hne
        exact hnot (subset_closure hne)
      rw [hzero, add_zero]
    have hF_split : F x = ∑ i ∈ Ip, ψ i x * (φ ![xPts i, x] : ℝ) := by
      dsimp only [F]
      rw [← Finset.union_sdiff_of_subset (Finset.subset_univ Ip),
        Finset.sum_union disjoint_sdiff_self_right]
      have hzero : ∑ i ∈ Finset.univ \ Ip, ψ i x * (φ ![xPts i, x] : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot : x ∉ tsupport (ψ i) := mem_iInter₂.mp hx.2 i hi
        have hψ0 : ψ i x = 0 := by
          by_contra hne
          exact hnot (subset_closure hne)
        rw [hψ0, zero_mul]
      rw [hzero, add_zero]
    rw [hF_split]
    have hterm : ∀ i ∈ Ip, ψ i x * (φ ![xPts i, x] : ℝ) =
        ψ i x * (φ ![xPts i, p] : ℝ) + ψ i x * (φ ![p, x] : ℝ) := fun i hi ↦ by
      have hid := hcocyc_U i (xPts i) p x (hxU i) (Finset.mem_filter.mp hi).2
        (mem_iInter₂.mp hx.1 i hi)
      have hidR : (φ ![xPts i, x] : ℝ) = (φ ![xPts i, p] : ℝ) + (φ ![p, x] : ℝ) := by
        exact_mod_cast hid
      rw [hidR, mul_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hx_sum, one_mul]
    congr 1
    simp only [gp, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply,
      ContinuousMap.const_apply]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hf_cont : Continuous (fun x : K ↦ Circle.exp (2 * π * F x)) := by
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨Op, gp, hOp_open, hp_Op, _, hOp_eq⟩ := hloc p
    have hg_cont : ContinuousAt (fun x ↦ Circle.exp (2 * π * gp x)) p :=
      (Circle.exp.continuous.comp (continuous_const.mul gp.continuous)).continuousAt
    refine hg_cont.congr ?_
    filter_upwards [hOp_open.mem_nhds hp_Op] with x hx
    rw [hOp_eq x hx, mul_add, Circle.exp_add,
      show 2 * π * (φ ![p, x] : ℝ) = (φ ![p, x] : ℝ) * (2 * π) by ring,
      Circle.exp_int_mul_two_pi, mul_one]
  let f : C(K, Circle) := ⟨fun x ↦ Circle.exp (2 * π * F x), hf_cont⟩
  refine ⟨Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk f), ?_⟩
  rw [bruschlinskyCohomologyHom_mk, asCohomologyOfCircle_eq_of_section f F (fun _ ↦ rfl)]
  refine congrArg (QuotientAddGroup.mk' (asCoboundarySubgroup K 1)) (Subtype.ext ?_)
  change asCochainMk (rawPhaseCocycle F) = c.1
  rw [← hcφ, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff,
    isLocallyZeroASCochain_iff_forall]
  intro p
  obtain ⟨Op, gp, hOp_open, hp_Op, ⟨i₀, hi₀⟩, hOp_eq⟩ := hloc p
  let Vp := Op ∩ gp ⁻¹' Metric.ball (gp p) (1 / 4)
  refine ⟨Vp, hOp_open.inter (Metric.isOpen_ball.preimage gp.continuous),
    ⟨hp_Op, Metric.mem_ball_self (by norm_num)⟩, fun q hq ↦ ?_⟩
  have hqx : q 0 ∈ Vp := hq ⟨0, rfl⟩
  have hqy : q 1 ∈ Vp := hq ⟨1, rfl⟩
  have hcoc := hcocyc_U i₀ p (q 0) (q 1) (hi₀ hp_Op) (hi₀ hqx.1) (hi₀ hqy.1)
  have hq_eq : ![q 0, q 1] = q := by ext j; fin_cases j <;> rfl
  rw [hq_eq] at hcoc
  have hFdiff : F (q 1) - F (q 0) = (gp (q 1) - gp (q 0)) + (φ q : ℝ) := by
    rw [hOp_eq (q 1) hqy.1, hOp_eq (q 0) hqx.1]
    have hcocR : (φ ![p, q 1] : ℝ) - (φ ![p, q 0] : ℝ) = (φ q : ℝ) := by
      exact_mod_cast (by linarith : φ ![p, q 1] - φ ![p, q 0] = φ q)
    linarith
  have hg_lt : |gp (q 1) - gp (q 0)| < 1 / 2 := by
    have h1 : |gp (q 1) - gp p| < 1 / 4 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hqy.2
    have h0 : |gp (q 0) - gp p| < 1 / 4 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hqx.2
    have htri := abs_sub_le (gp (q 1)) (gp p) (gp (q 0))
    rw [abs_sub_comm (gp p) (gp (q 0))] at htri
    linarith
  have hround : round (F (q 1) - F (q 0)) = φ q := by
    refine round_eq_of_abs_sub_lt_half ?_
    rw [hFdiff]
    simpa [add_sub_cancel_right] using hg_lt
  simp only [Pi.sub_apply, rawPhaseCocycle]
  rw [hround, sub_self]

/-- Contravariant naturality of `AlgebraicTopology.bruschlinskyCohomologyHom` along any
continuous map `φ : C(K', K)`. -/
theorem bruschlinskyCohomologyHom_naturality {K' : Type v} {K : Type u} [TopologicalSpace K']
    [TopologicalSpace K] (φ : C(K', K))
    (q : Additive (ContinuousMap.Homotopic.Quotient K Circle)) :
    asCohomologyMap φ 1 (bruschlinskyCohomologyHom K q) =
      bruschlinskyCohomologyHom K'
        ((ContinuousMap.Homotopic.Quotient.precompMulHom φ).toAdditive q) := by
  induction q using Additive.rec with | ofMul m =>
  induction m using ContinuousMap.Homotopic.Quotient.ind with | h f =>
  change asCohomologyMap φ 1 (asCohomologyOfCircle K (Additive.ofMul f)) =
    asCohomologyOfCircle K' (Additive.ofMul (f.comp φ))
  simp only [asCohomologyOfCircle_apply, asCohomologyMap_mk]
  rfl

/-- **Bruschlinsky Theorem for Compact Hausdorff Spaces**: for any compact Hausdorff space
`K : Type u`, the Bruschlinsky homomorphism induces a canonical additive group isomorphism
`Additive (ContinuousMap.Homotopic.Quotient K Circle) ≃+ ASCohomology K 1`. -/
noncomputable def compactBruschlinskyEquiv (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] :
    Additive (ContinuousMap.Homotopic.Quotient K Circle) ≃+ ASCohomology K 1 :=
  AddEquiv.ofBijective (bruschlinskyCohomologyHom K)
    ⟨bruschlinskyCohomologyHom_injective K, bruschlinskyCohomologyHom_surjective K⟩

/-- Evaluation of `AlgebraicTopology.compactBruschlinskyEquiv`. -/
@[simp, grind =] theorem compactBruschlinskyEquiv_apply {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (q : Additive (ContinuousMap.Homotopic.Quotient K Circle)) :
    compactBruschlinskyEquiv K q = bruschlinskyCohomologyHom K q := by rfl

/-- Naturality of `AlgebraicTopology.compactBruschlinskyEquiv` along continuous maps `φ : C(K', K)`
between compact Hausdorff spaces. -/
theorem compactBruschlinskyEquiv_naturality {K' : Type v} {K : Type u} [TopologicalSpace K']
    [CompactSpace K'] [T2Space K'] [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (φ : C(K', K)) (q : Additive (ContinuousMap.Homotopic.Quotient K Circle)) :
    asCohomologyMap φ 1 (compactBruschlinskyEquiv K q) =
      compactBruschlinskyEquiv K'
        ((ContinuousMap.Homotopic.Quotient.precompMulHom φ).toAdditive q) :=
  bruschlinskyCohomologyHom_naturality φ q

/-- Non-triviality witness: the first integral Alexander–Spanier cohomology group
`ASCohomology Circle 1` is nontrivial. -/
theorem nontrivial_asCohomology_circle_one : Nontrivial (ASCohomology Circle 1) :=
  (compactBruschlinskyEquiv Circle).injective.nontrivial

/-- **Pointed versus Free Circle Homotopy**: for every based topological space `(W, w₀)`, the
forgetful quotient map from pointed homotopy classes `TauCeti.PointedHomotopySet W w₀ Circle 1` to
free homotopy classes `ContinuousMap.Homotopic.Quotient W Circle` is a bijection. -/
noncomputable def pointedHomotopySetCircleEquiv (W : Type*) [TopologicalSpace W] (w₀ : W) :
    TauCeti.PointedHomotopySet W w₀ Circle 1 ≃ ContinuousMap.Homotopic.Quotient W Circle where
  toFun := Quotient.lift (s := TauCeti.pointedHomotopySetoid w₀ (1 : Circle))
    (fun u ↦ ContinuousMap.Homotopic.Quotient.mk u.1) fun _ _ huv ↦
      ContinuousMap.Homotopic.Quotient.sound
        ⟨(TauCeti.pointedHomotopySetoid_iff.mp huv).some.toHomotopy⟩
  invFun := Quotient.lift (s := ContinuousMap.Homotopic.setoid W Circle)
    (fun f ↦ TauCeti.PointedHomotopySet.mk
      ⟨ContinuousMap.const W (f w₀)⁻¹ * f, by simp⟩)
    fun f g hfg ↦ by
      rw [TauCeti.PointedHomotopySet.mk_eq_mk_iff]
      obtain ⟨F⟩ := ContinuousMap.Homotopic.setoid_r_iff.mp hfg
      refine ⟨{
        toFun := fun p ↦ (F (p.1, w₀))⁻¹ * F p
        continuous_toFun :=
          (F.continuous.comp (continuous_fst.prodMk continuous_const)).inv.mul F.continuous
        map_zero_left := fun w ↦ by simp
        map_one_left := fun w ↦ by simp
        prop' := fun t w hw ↦ by
          rw [mem_singleton_iff.mp hw]
          simp }⟩
  left_inv c := by
    induction c using TauCeti.PointedHomotopySet.ind with | hmk u =>
    rw [TauCeti.PointedHomotopySet.mk_def, Quotient.lift_mk, ← TauCeti.PointedHomotopySet.mk_def u]
    refine congrArg TauCeti.PointedHomotopySet.mk (Subtype.ext (ContinuousMap.ext fun w ↦ ?_))
    simp [u.2]
  right_inv q := by
    induction q using ContinuousMap.Homotopic.Quotient.ind with | h f =>
    rw [ContinuousMap.Homotopic.Quotient.mk_def, Quotient.lift_mk,
      TauCeti.PointedHomotopySet.mk_def, Quotient.lift_mk]
    refine ContinuousMap.Homotopic.Quotient.sound ⟨{
      toFun := fun p ↦ Circle.exp (-((1 - (p.1 : ℝ)) * Complex.arg (f w₀))) * f p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun w ↦ by simp [Circle.exp_neg, Circle.exp_arg]
      map_one_left := fun w ↦ by simp }⟩

/-- Evaluation of `AlgebraicTopology.pointedHomotopySetCircleEquiv` on a pointed representative
`TauCeti.PointedHomotopySet.mk u`. -/
@[simp, grind =] theorem pointedHomotopySetCircleEquiv_mk {W : Type*} [TopologicalSpace W]
    {w₀ : W} (u : TauCeti.BasedMap W Circle w₀ 1) :
    pointedHomotopySetCircleEquiv W w₀ (TauCeti.PointedHomotopySet.mk u) =
      ContinuousMap.Homotopic.Quotient.mk u.1 := by
  rw [TauCeti.PointedHomotopySet.mk_def]
  rfl

/-- `AlgebraicTopology.pointedHomotopySetCircleEquiv` maps the distinguished pointed constant class
`TauCeti.PointedHomotopySet.const` to `1`. -/
@[simp, grind =] theorem pointedHomotopySetCircleEquiv_const (W : Type*) [TopologicalSpace W]
    (w₀ : W) :
    pointedHomotopySetCircleEquiv W w₀ (TauCeti.PointedHomotopySet.const W w₀ Circle 1) = 1 := by
  rw [TauCeti.PointedHomotopySet.const_def, pointedHomotopySetCircleEquiv_mk]
  have h1 : (⟨ContinuousMap.const W (1 : Circle), rfl⟩ :
      TauCeti.BasedMap W Circle w₀ 1).1 = (1 : C(W, Circle)) := by
    ext; simp
  rw [h1, ContinuousMap.Homotopic.Quotient.mk_one]

end SurjectivityAndEquiv

end AlgebraicTopology
