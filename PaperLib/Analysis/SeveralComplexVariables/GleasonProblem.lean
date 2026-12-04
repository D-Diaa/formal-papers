module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Span
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Gleason's Problem in Several Complex Variables

General theory of Gleason's problem for complex function algebras and holomorphic function classes
on domains $G \subseteq \mathbb{C}^n$, with unconditional solutions in dimension one, on open
polydomains for $H^\infty(G)$ and $A(G)$, and on convex open domains for $\mathrm{Hol}(G)$.

## Main declarations

* `Complex.IsGleasonSolvableAt`, `Complex.IsGleasonSolvable`, `Complex.HasGleasonDecompositionAt`:
  Gleason solvability of $A \subseteq C_b(G, \mathbb{C})$ and pointwise decompositions in class $P$.
* `Complex.evalAlgHom`, `Complex.vanishingIdeal`, `Complex.isMaximal_vanishingIdeal`,
  `Complex.isGleasonSolvableAt_iff_vanishingIdeal_eq_span`,
  `Complex.fg_vanishingIdeal_of_isGleasonSolvableAt`: maximal vanishing ideals and span criterion.
* `Complex.differentiableOn_dslope_of_isOpen`, `Complex.dslope_eq_circleIntegral`,
  `Complex.norm_dslope_le_of_bounded`, `Complex.exists_norm_dslope_le_of_bounded`,
  `Complex.continuousOn_dslope_closure`: exact 1D solution via `dslope` with uniform bound $4M/r$.
* `Complex.gleasonPivot`, `Complex.gleasonStep`, `Complex.polydomainGleasonOp`,
  `Complex.sum_sub_mul_polydomainGleasonOp`, `Complex.polydomainGleasonOp_eq_circleIntegral`,
  `Complex.differentiableOn_polydomainGleasonOp`, `Complex.norm_polydomainGleasonOp_le`,
  `Complex.continuousOn_polydomainGleasonOp_closure`,
  `Complex.hasGleasonDecompositionAt_boundedHolomorphic_polydomain`,
  `Complex.hasGleasonDecompositionAt_continuousClosureHolomorphic_polydomain`: explicit
  telescoping Gleason operators on open polydomains for $H^\infty(G)$ and $A(G)$.
* `Complex.convexGleasonOp`, `Complex.sum_sub_mul_convexGleasonOp`,
  `Complex.differentiableOn_convexGleasonOp`,
  `Complex.hasGleasonDecompositionAt_holomorphic_convex`: integral Gleason operators on convex
  open domains for $\mathrm{Hol}(G)$.
* `Complex.exists_gleasonDecomposition_unitBidisc`, `Complex.exists_subalgebra_isGleasonSolvable`,
  `Complex.not_exists_gleason_one`, `Complex.exists_subalgebra_not_isGleasonSolvable`: non-vacuity
  and sharpness witnesses.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction Real

namespace Complex

/-! ### General Gleason solvability and maximal vanishing ideals -/

section AlgebraicGleason

variable {n : ℕ}

/-- A complex subalgebra `A` of bounded continuous functions on `G ⊆ ℂⁿ` is *Gleason solvable*
at `α ∈ G` if every `f ∈ A` vanishing at `α` admits `f(z) = ∑ j, (z j - α j) * g j z` in `A`. -/
def IsGleasonSolvableAt (G : Set (Fin n → ℂ)) (A : Subalgebra ℂ (G →ᵇ ℂ)) (α : G) : Prop :=
  ∀ f : A, f.1 α = 0 → ∃ g : Fin n → A, ∀ z : G, f.1 z = ∑ j : Fin n, (z.1 j - α.1 j) * (g j).1 z

theorem isGleasonSolvableAt_def (G : Set (Fin n → ℂ)) (A : Subalgebra ℂ (G →ᵇ ℂ)) (α : G) :
    IsGleasonSolvableAt G A α = ∀ f : A, f.1 α = 0 →
      ∃ g : Fin n → A, ∀ z : G, f.1 z = ∑ j : Fin n, (z.1 j - α.1 j) * (g j).1 z := rfl

@[simp, grind =]
theorem isGleasonSolvableAt_iff (G : Set (Fin n → ℂ)) (A : Subalgebra ℂ (G →ᵇ ℂ)) (α : G) :
    IsGleasonSolvableAt G A α ↔ ∀ f : A, f.1 α = 0 →
      ∃ g : Fin n → A, ∀ z : G, f.1 z = ∑ j : Fin n, (z.1 j - α.1 j) * (g j).1 z := Iff.rfl

/-- A complex subalgebra `A` of bounded continuous functions on `G ⊆ ℂⁿ` is *Gleason solvable*
on `G` if it is Gleason solvable at every point `α ∈ G`. -/
def IsGleasonSolvable (G : Set (Fin n → ℂ)) (A : Subalgebra ℂ (G →ᵇ ℂ)) : Prop :=
  ∀ α : G, IsGleasonSolvableAt G A α

theorem isGleasonSolvable_def (G : Set (Fin n → ℂ)) (A : Subalgebra ℂ (G →ᵇ ℂ)) :
    IsGleasonSolvable G A = ∀ α : G, IsGleasonSolvableAt G A α := rfl

@[simp, grind =]
theorem isGleasonSolvable_iff (G : Set (Fin n → ℂ)) (A : Subalgebra ℂ (G →ᵇ ℂ)) :
    IsGleasonSolvable G A ↔ ∀ α : G, IsGleasonSolvableAt G A α := Iff.rfl

/-- Point evaluation at `α ∈ G` as a `ℂ`-algebra homomorphism `A →ₐ[ℂ] ℂ`. -/
def evalAlgHom {G : Set (Fin n → ℂ)} {A : Subalgebra ℂ (G →ᵇ ℂ)} (α : G) : A →ₐ[ℂ] ℂ where
  toFun f := f.1 α
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

theorem evalAlgHom_def {G : Set (Fin n → ℂ)} {A : Subalgebra ℂ (G →ᵇ ℂ)} (α : G) (f : A) :
    evalAlgHom α f = f.1 α := rfl

@[simp, grind =]
theorem evalAlgHom_apply {G : Set (Fin n → ℂ)} {A : Subalgebra ℂ (G →ᵇ ℂ)} (α : G) (f : A) :
    evalAlgHom α f = f.1 α := rfl

/-- The vanishing ideal of `A ⊆ C_b(G, ℂ)` at `α ∈ G`, defined as `ker (evalAlgHom α)`. -/
noncomputable def vanishingIdeal {G : Set (Fin n → ℂ)} {A : Subalgebra ℂ (G →ᵇ ℂ)} (α : G) :
    Ideal A := RingHom.ker (evalAlgHom (A := A) α).toRingHom

theorem vanishingIdeal_def {G : Set (Fin n → ℂ)} {A : Subalgebra ℂ (G →ᵇ ℂ)} (α : G) :
    vanishingIdeal (A := A) α = RingHom.ker (evalAlgHom (A := A) α).toRingHom := rfl

@[simp, grind =]
theorem mem_vanishingIdeal_iff {G : Set (Fin n → ℂ)} {A : Subalgebra ℂ (G →ᵇ ℂ)}
    (α : G) (f : A) : f ∈ vanishingIdeal α ↔ f.1 α = 0 := Iff.rfl

/-- The vanishing ideal at any point `α ∈ G` is a maximal ideal of `A`. -/
theorem isMaximal_vanishingIdeal {G : Set (Fin n → ℂ)} {A : Subalgebra ℂ (G →ᵇ ℂ)} (α : G) :
    (vanishingIdeal (A := A) α).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap ℂ A c, by simp⟩

/-- When `A` contains the coordinate functions `coord j : z ↦ z j`, Gleason solvability at `α` is
equivalent to the vanishing ideal at `α` being generated by `{coord j - α j}`. -/
theorem isGleasonSolvableAt_iff_vanishingIdeal_eq_span {G : Set (Fin n → ℂ)}
    {A : Subalgebra ℂ (G →ᵇ ℂ)} (α : G) (coord : Fin n → A)
    (hcoord : ∀ j (z : G), (coord j).1 z = z.1 j) :
    IsGleasonSolvableAt G A α ↔
      vanishingIdeal α =
        Ideal.span (range fun j : Fin n ↦ coord j - algebraMap ℂ A (α.1 j)) := by
  have hsum_eval : ∀ (g : Fin n → A) (z : G),
      (∑ j : Fin n, g j • (coord j - algebraMap ℂ A (α.1 j))).1 z =
        ∑ j : Fin n, (z.1 j - α.1 j) * (g j).1 z := fun g z ↦ by
    change evalAlgHom z (∑ j : Fin n, g j * (coord j - algebraMap ℂ A (α.1 j))) = _
    simp only [map_sum, map_mul, map_sub, evalAlgHom_apply, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, hcoord, mul_comm]
  refine ⟨fun hgleason ↦ le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_), fun hspan f hf ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hgleason f hf
    exact (Submodule.mem_span_range_iff_exists_fun A).mpr ⟨g, by ext z; rw [hsum_eval, ← hg z]⟩
  · rintro _ ⟨j, rfl⟩; simp [mem_vanishingIdeal_iff, hcoord]
  · have hf' : f ∈ vanishingIdeal α := hf
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp (hspan ▸ hf')
    exact ⟨g, fun z ↦ by rw [← hsum_eval g z, hg]⟩

/-- If `A` contains the coordinate functions and is Gleason solvable at `α`, then the vanishing
ideal at `α` is finitely generated. -/
theorem fg_vanishingIdeal_of_isGleasonSolvableAt {G : Set (Fin n → ℂ)}
    {A : Subalgebra ℂ (G →ᵇ ℂ)} {α : G} (coord : Fin n → A)
    (hcoord : ∀ j (z : G), (coord j).1 z = z.1 j) (h : IsGleasonSolvableAt G A α) :
    (vanishingIdeal (A := A) α).FG := by
  rw [(isGleasonSolvableAt_iff_vanishingIdeal_eq_span α coord hcoord).mp h]
  exact Submodule.fg_span (Set.finite_range _)

/-- A function `f : ℂⁿ → ℂ` admits a *Gleason decomposition* on `G` at `α` within a function
class `P` if `f(z) - f(α) = ∑ j, (z j - α j) * g j z` on `G` for some `g j` satisfying `P`. -/
def HasGleasonDecompositionAt (G : Set (Fin n → ℂ)) (P : ((Fin n → ℂ) → ℂ) → Prop)
    (α : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ g : Fin n → (Fin n → ℂ) → ℂ, (∀ j, P (g j)) ∧
    ∀ z ∈ G, f z - f α = ∑ j : Fin n, (z j - α j) * g j z

theorem hasGleasonDecompositionAt_def (G : Set (Fin n → ℂ)) (P : ((Fin n → ℂ) → ℂ) → Prop)
    (α : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) :
    HasGleasonDecompositionAt G P α f = ∃ g : Fin n → (Fin n → ℂ) → ℂ, (∀ j, P (g j)) ∧
      ∀ z ∈ G, f z - f α = ∑ j : Fin n, (z j - α j) * g j z := rfl

@[simp, grind =]
theorem hasGleasonDecompositionAt_iff (G : Set (Fin n → ℂ)) (P : ((Fin n → ℂ) → ℂ) → Prop)
    (α : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) :
    HasGleasonDecompositionAt G P α f ↔ ∃ g : Fin n → (Fin n → ℂ) → ℂ, (∀ j, P (g j)) ∧
      ∀ z ∈ G, f z - f α = ∑ j : Fin n, (z j - α j) * g j z := Iff.rfl

end AlgebraicGleason

/-! ### Exact one-dimensional solution via `dslope` -/

section OneDimGleason

/-- On any open set `U ⊆ ℂ` containing `α`, the divided difference `dslope f α` of a
holomorphic function `f` is holomorphic on `U`. -/
theorem differentiableOn_dslope_of_isOpen {U : Set ℂ} {α : ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hα : α ∈ U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (dslope f α) U :=
  (Complex.differentiableOn_dslope (hU.mem_nhds hα)).mpr hf

/-- Cauchy circle integral formula for `dslope f α w` on a ball `ball α r` whose closure lies in
the open set `U` where `f` is holomorphic. -/
theorem dslope_eq_circleIntegral {U : Set ℂ} {α w : ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hball : closedBall α r ⊆ U) (hr : 0 < r) (hw : w ∈ ball α r)
    (hf : DifferentiableOn ℂ f U) :
    dslope f α w = (2 * π * I : ℂ)⁻¹ •
      ∮ ζ in C(α, r), (ζ - w)⁻¹ * ((ζ - α)⁻¹ * (f ζ - f α)) := by
  have hd := (differentiableOn_dslope_of_isOpen hU (hball (mem_closedBall_self hr.le)) hf).mono
    hball
  have hcauchy := hd.circleIntegral_sub_inv_smul hw
  have hcongr : EqOn (fun ζ ↦ (ζ - w)⁻¹ • dslope f α ζ)
      (fun ζ ↦ (ζ - w)⁻¹ * ((ζ - α)⁻¹ * (f ζ - f α))) (sphere α r) := fun ζ hζ ↦ by
    simp [dslope_of_ne f (ne_of_mem_sphere hζ hr.ne'), slope_def_field, div_eq_inv_mul]
  rw [circleIntegral.integral_congr hr.le hcongr] at hcauchy
  rw [hcauchy, inv_smul_smul₀ (by simp [Real.pi_ne_zero, I_ne_zero])]

/-- Explicit uniform Cauchy bound `‖dslope f α w‖ ≤ 4 * M / r` on all of `U` for a holomorphic
function `f` bounded by `M ≥ 0` on `U`, whenever `closedBall α r ⊆ U` with `r > 0`. -/
theorem norm_dslope_le_of_bounded {U : Set ℂ} {α : ℂ} {r M : ℝ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hball : closedBall α r ⊆ U) (hr : 0 < r) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f U) (hbd : ∀ z ∈ U, ‖f z‖ ≤ M) :
    ∀ w ∈ U, ‖dslope f α w‖ ≤ 4 * M / r := by
  have hα : α ∈ U := hball (mem_closedBall_self hr.le)
  have hsub : ∀ z ∈ U, ‖f z - f α‖ ≤ 2 * M := fun z hz ↦ by
    linarith [norm_sub_le (f z) (f α), hbd z hz, hbd α hα]
  intro w hw
  by_cases hdist : ‖w - α‖ < r / 2
  · rw [dslope_eq_circleIntegral hU hball hr (by rw [mem_ball, dist_eq_norm]; linarith) hf]
    have hbound : ∀ ζ ∈ sphere α r,
        ‖(ζ - w)⁻¹ * ((ζ - α)⁻¹ * (f ζ - f α))‖ ≤ 4 * M / r ^ 2 := fun ζ hζ ↦ by
      have hζα : ‖ζ - α‖ = r := by simpa [mem_sphere_iff_norm] using hζ
      have hζw : r / 2 ≤ ‖ζ - w‖ := by
        have htri := norm_add_le (ζ - w) (w - α)
        rw [sub_add_sub_cancel] at htri; linarith
      have hinv1 : ‖ζ - w‖⁻¹ ≤ (r / 2)⁻¹ := inv_anti₀ (half_pos hr) hζw
      have hsubζ : ‖f ζ - f α‖ ≤ 2 * M := hsub ζ (hball (sphere_subset_closedBall hζ))
      calc ‖(ζ - w)⁻¹ * ((ζ - α)⁻¹ * (f ζ - f α))‖
          = ‖ζ - w‖⁻¹ * (‖ζ - α‖⁻¹ * ‖f ζ - f α‖) := by simp
        _ ≤ (r / 2)⁻¹ * (r⁻¹ * (2 * M)) := by rw [hζα]; gcongr
        _ = 4 * M / r ^ 2 := by field_simp; ring
    exact (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le
      hbound).trans_eq (by field_simp)
  · push Not at hdist
    have hne : w ≠ α := fun heq ↦ by rw [heq, sub_self, norm_zero] at hdist; linarith
    rw [dslope_of_ne f hne, slope_def_field, norm_div]
    have hsubw : ‖f w - f α‖ ≤ 2 * M := hsub w hw
    have hr2 : 0 < r / 2 := half_pos hr
    calc ‖f w - f α‖ / ‖w - α‖ ≤ (2 * M) / (r / 2) := by gcongr
      _ = 4 * M / r := by field_simp; ring

/-- Existential uniform bound on `dslope f α` for a bounded holomorphic function on an open set
`U ⊆ ℂ` containing `α`. -/
theorem exists_norm_dslope_le_of_bounded {U : Set ℂ} {α : ℂ} {M : ℝ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hα : α ∈ U) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f U) (hbd : ∀ z ∈ U, ‖f z‖ ≤ M) :
    ∃ C ≥ 0, ∀ w ∈ U, ‖dslope f α w‖ ≤ C := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU α hα
  exact ⟨4 * M / (r / 2), by positivity, norm_dslope_le_of_bounded hU
    ((closedBall_subset_ball (half_lt_self hr)).trans hball) (half_pos hr) hM hf hbd⟩

/-- If `f` is holomorphic on an open set `U ⊆ ℂ` containing `α` and continuous on `closure U`,
then `dslope f α` is continuous on `closure U`. -/
theorem continuousOn_dslope_closure {U : Set ℂ} {α : ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hα : α ∈ U) (hf : DifferentiableOn ℂ f U) (hc : ContinuousOn f (closure U)) :
    ContinuousOn (dslope f α) (closure U) := fun z hz ↦ by
  by_cases hza : z = α
  · subst hza
    exact ((differentiableOn_dslope_of_isOpen hU hα hf).differentiableAt
      (hU.mem_nhds hα)).continuousAt.continuousWithinAt
  · exact (continuousWithinAt_dslope_of_ne hza).mpr (hc z hz)

end OneDimGleason

/-! ### Explicit telescoping Gleason operators on polydomains -/

section PolydomainGleason

variable {n : ℕ}

/-- The `j`-th telescoping pivot point replacing coordinates `< j` by `α` and `≥ j` by `z`. -/
def gleasonPivot (α z : Fin n → ℂ) (j : Fin n) : Fin n → ℂ :=
  fun k ↦ if k < j then α k else z k

theorem gleasonPivot_def (α z : Fin n → ℂ) (j : Fin n) :
    gleasonPivot α z j = fun k ↦ if k < j then α k else z k := rfl

@[simp, grind =]
theorem gleasonPivot_apply (α z : Fin n → ℂ) (j k : Fin n) :
    gleasonPivot α z j k = if k < j then α k else z k := rfl

/-- The `j`-th telescoping step point replacing coordinates `≤ j` by `α` and `> j` by `z`. -/
def gleasonStep (α z : Fin n → ℂ) (j : Fin n) : Fin n → ℂ :=
  fun k ↦ if k ≤ j then α k else z k

theorem gleasonStep_def (α z : Fin n → ℂ) (j : Fin n) :
    gleasonStep α z j = fun k ↦ if k ≤ j then α k else z k := rfl

@[simp, grind =]
theorem gleasonStep_apply (α z : Fin n → ℂ) (j k : Fin n) :
    gleasonStep α z j k = if k ≤ j then α k else z k := rfl

/-- Replacing coordinate `j` of `gleasonPivot α z j` by `z j` leaves it unchanged. -/
theorem update_gleasonPivot_self (α z : Fin n → ℂ) (j : Fin n) :
    update (gleasonPivot α z j) j (z j) = gleasonPivot α z j := by
  ext k; by_cases hkj : k = j
  · subst hkj; simp
  · simp [Function.update_of_ne hkj]

/-- Replacing coordinate `j` of `gleasonPivot α z j` by `α j` yields `gleasonStep α z j`. -/
theorem update_gleasonPivot_base (α z : Fin n → ℂ) (j : Fin n) :
    update (gleasonPivot α z j) j (α j) = gleasonStep α z j := by
  ext k; by_cases hkj : k = j
  · subst hkj; simp
  · simp only [Function.update_of_ne hkj, gleasonPivot_apply, gleasonStep_apply,
      le_iff_lt_or_eq, hkj, or_false]

/-- The explicit `j`-th telescoping Gleason operator on a polydomain, formed by taking `dslope`
in the `j`-th variable along `gleasonPivot α z j`. -/
noncomputable def polydomainGleasonOp (α : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (j : Fin n)
    (z : Fin n → ℂ) : ℂ :=
  dslope (fun w ↦ f (update (gleasonPivot α z j) j w)) (α j) (z j)

theorem polydomainGleasonOp_def (α : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (j : Fin n)
    (z : Fin n → ℂ) :
    polydomainGleasonOp α f j z =
      dslope (fun w ↦ f (update (gleasonPivot α z j) j w)) (α j) (z j) := rfl

/-- Outside `z j = α j`, `polydomainGleasonOp` is the exact difference quotient. -/
theorem polydomainGleasonOp_of_ne (α : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (j : Fin n)
    {z : Fin n → ℂ} (hne : z j ≠ α j) :
    polydomainGleasonOp α f j z =
      (f (gleasonPivot α z j) - f (gleasonStep α z j)) / (z j - α j) := by
  rw [polydomainGleasonOp_def, dslope_of_ne _ hne, slope_def_field,
    update_gleasonPivot_self, update_gleasonPivot_base]

/-- Exact algebraic telescoping identity: for every `α, z : Fin n → ℂ` and every function
`f : (Fin n → ℂ) → ℂ`, `∑ j, (z j - α j) * polydomainGleasonOp α f j z = f z - f α`. -/
theorem sum_sub_mul_polydomainGleasonOp (α : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) :
    ∑ j : Fin n, (z j - α j) * polydomainGleasonOp α f j z = f z - f α := by
  let p : ℕ → Fin n → ℂ := fun m k ↦ if (k : ℕ) < m then α k else z k
  have hterm : ∀ j : Fin n, (z j - α j) * polydomainGleasonOp α f j z =
      f (p j.1) - f (p (j.1 + 1)) := fun j ↦ by
    rw [polydomainGleasonOp_def, ← smul_eq_mul, sub_smul_dslope,
      update_gleasonPivot_self, update_gleasonPivot_base]
    have h1 : gleasonPivot α z j = p j.1 := by ext k; simp [p]
    have h2 : gleasonStep α z j = p (j.1 + 1) := by ext k; simp [p]
    rw [h1, h2]
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun m ↦ f (p m) - f (p (m + 1))) n]
  have htele : ∀ m : ℕ,
      ∑ i ∈ Finset.range m, (f (p i) - f (p (i + 1))) = f (p 0) - f (p m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hp0 : p 0 = z := by ext k; simp [p]
  have hpn : p n = α := by ext k; simp [p, k.isLt]
  rw [htele n, hp0, hpn]

/-- `polydomainGleasonOp α · j` maps `0` to `0`. -/
@[simp]
theorem polydomainGleasonOp_zero (α : Fin n → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    polydomainGleasonOp α 0 j z = 0 := by
  rw [polydomainGleasonOp_def]
  by_cases h : z j = α j
  · simp [h]
  · simp [dslope_of_ne _ h, slope_def_field]

/-- `polydomainGleasonOp α · j` is additive on functions differentiable in coordinate `j` at
`α j`. -/
theorem polydomainGleasonOp_add {α z : Fin n → ℂ} {f g : (Fin n → ℂ) → ℂ} {j : Fin n}
    (hf : DifferentiableAt ℂ (fun w ↦ f (update (gleasonPivot α z j) j w)) (α j))
    (hg : DifferentiableAt ℂ (fun w ↦ g (update (gleasonPivot α z j) j w)) (α j)) :
    polydomainGleasonOp α (f + g) j z =
      polydomainGleasonOp α f j z + polydomainGleasonOp α g j z := by
  by_cases h : z j = α j
  · simp only [polydomainGleasonOp_def, h, dslope_same, Pi.add_apply]; exact deriv_add hf hg
  · simp only [polydomainGleasonOp_of_ne _ _ _ h, Pi.add_apply]; ring

/-- `polydomainGleasonOp α · j` is `ℂ`-homogeneous in `f`. -/
theorem polydomainGleasonOp_smul (α : Fin n → ℂ) (c : ℂ) (f : (Fin n → ℂ) → ℂ) (j : Fin n)
    (z : Fin n → ℂ) :
    polydomainGleasonOp α (c • f) j z = c * polydomainGleasonOp α f j z := by
  by_cases h : z j = α j
  · simp only [polydomainGleasonOp_def, h, dslope_same, Pi.smul_apply, smul_eq_mul]
    exact deriv_const_mul_field c
  · simp only [polydomainGleasonOp_of_ne _ _ _ h, Pi.smul_apply, smul_eq_mul]; ring

private lemma gleasonPivot_mem_pi {U : Fin n → Set ℂ} {α z : Fin n → ℂ} {j : Fin n}
    (hα : α ∈ univ.pi U) (hz : z ∈ univ.pi U) : gleasonPivot α z j ∈ univ.pi U := fun k _ ↦ by
  simp only [gleasonPivot_apply]; split_ifs
  · exact hα k trivial
  · exact hz k trivial

private lemma gleasonStep_mem_pi {U : Fin n → Set ℂ} {α z : Fin n → ℂ} {j : Fin n}
    (hα : α ∈ univ.pi U) (hz : z ∈ univ.pi U) : gleasonStep α z j ∈ univ.pi U := fun k _ ↦ by
  simp only [gleasonStep_apply]; split_ifs
  · exact hα k trivial
  · exact hz k trivial

private lemma update_gleasonPivot_mem_pi {U : Fin n → Set ℂ} {α z : Fin n → ℂ} {j : Fin n} {w : ℂ}
    (hα : α ∈ univ.pi U) (hz : z ∈ univ.pi U) (hw : w ∈ U j) :
    update (gleasonPivot α z j) j w ∈ univ.pi U := fun k _ ↦ by
  by_cases hkj : k = j
  · subst hkj; simpa using hw
  · rw [Function.update_of_ne hkj]; exact gleasonPivot_mem_pi hα hz k trivial

private lemma differentiableOn_slice_gleasonPivot {U : Fin n → Set ℂ} {α z : Fin n → ℂ} {j : Fin n}
    {f : (Fin n → ℂ) → ℂ} (hα : α ∈ univ.pi U) (hz : z ∈ univ.pi U)
    (hf : DifferentiableOn ℂ f (univ.pi U)) :
    DifferentiableOn ℂ (fun w ↦ f (update (gleasonPivot α z j) j w)) (U j) :=
  hf.comp (differentiable_pi.mpr fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Function.update_of_ne hkj, differentiable_const]).differentiableOn
    fun _ hw ↦ update_gleasonPivot_mem_pi hα hz hw

/-- Cauchy circle integral representation of `polydomainGleasonOp α f j z` on
`z j ∈ ball (α j) r` for a holomorphic function `f` on an open polydomain `univ.pi U`. -/
theorem polydomainGleasonOp_eq_circleIntegral {U : Fin n → Set ℂ} {α z : Fin n → ℂ}
    {j : Fin n} {r : ℝ} {f : (Fin n → ℂ) → ℂ} (hU : ∀ k, IsOpen (U k)) (hα : α ∈ univ.pi U)
    (hz : z ∈ univ.pi U) (hball : closedBall (α j) r ⊆ U j) (hr : 0 < r)
    (hzj : z j ∈ ball (α j) r) (hf : DifferentiableOn ℂ f (univ.pi U)) :
    polydomainGleasonOp α f j z = (2 * π * I : ℂ)⁻¹ •
      ∮ ζ in C(α j, r), (ζ - z j)⁻¹ * ((ζ - α j)⁻¹ *
        (f (update (gleasonPivot α z j) j ζ) - f (gleasonStep α z j))) := by
  rw [polydomainGleasonOp_def,
    dslope_eq_circleIntegral (hU j) hball hr hzj (differentiableOn_slice_gleasonPivot hα hz hf),
    update_gleasonPivot_base]

/-- Uniform supremum bound `‖polydomainGleasonOp α f j z‖ ≤ 4 * M / r` on an open polydomain
`univ.pi U` whenever `closedBall (α j) r ⊆ U j` (`r > 0`) and `‖f‖ ≤ M` on `univ.pi U`. -/
theorem norm_polydomainGleasonOp_le {U : Fin n → Set ℂ} {α : Fin n → ℂ} {j : Fin n}
    {r M : ℝ} {f : (Fin n → ℂ) → ℂ} (hU : ∀ k, IsOpen (U k)) (hα : α ∈ univ.pi U)
    (hball : closedBall (α j) r ⊆ U j) (hr : 0 < r) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (univ.pi U)) (hbd : ∀ z ∈ univ.pi U, ‖f z‖ ≤ M) :
    ∀ z ∈ univ.pi U, ‖polydomainGleasonOp α f j z‖ ≤ 4 * M / r := fun z hz ↦
  norm_dslope_le_of_bounded (hU j) hball hr hM (differentiableOn_slice_gleasonPivot hα hz hf)
    (fun _ hw ↦ hbd _ (update_gleasonPivot_mem_pi hα hz hw)) (z j) (hz j trivial)

private lemma differentiable_gleasonPivot (α : Fin n → ℂ) (j : Fin n) :
    Differentiable ℂ (fun z ↦ gleasonPivot α z j) :=
  differentiable_pi.mpr fun k ↦ by
    simp only [gleasonPivot_apply]; split_ifs
    · exact differentiable_const _
    · exact differentiable_apply k

private lemma differentiable_gleasonStep (α : Fin n → ℂ) (j : Fin n) :
    Differentiable ℂ (fun z ↦ gleasonStep α z j) :=
  differentiable_pi.mpr fun k ↦ by
    simp only [gleasonStep_apply]; split_ifs
    · exact differentiable_const _
    · exact differentiable_apply k

private lemma differentiable_update_gleasonPivot (α : Fin n → ℂ) (j : Fin n) :
    Differentiable ℂ (fun p : (Fin n → ℂ) × ℂ ↦ update (gleasonPivot α p.1 j) j p.2) :=
  differentiable_pi.mpr fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp
    · simp only [Function.update_of_ne hkj, gleasonPivot_apply]; split_ifs
      · exact differentiable_const _
      · exact ((ContinuousLinearMap.proj (R := ℂ) k).comp
          (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ)).differentiable

/-- For any holomorphic function `f` on an open polydomain `univ.pi U`, each telescoping Gleason
component `polydomainGleasonOp α f j` is holomorphic on `univ.pi U`. -/
theorem differentiableOn_polydomainGleasonOp {U : Fin n → Set ℂ} {α : Fin n → ℂ} {j : Fin n}
    {f : (Fin n → ℂ) → ℂ} (hU : ∀ k, IsOpen (U k)) (hα : α ∈ univ.pi U)
    (hf : DifferentiableOn ℂ f (univ.pi U)) :
    DifferentiableOn ℂ (polydomainGleasonOp α f j) (univ.pi U) := by
  have hGopen : IsOpen (univ.pi U) := isOpen_set_pi finite_univ fun k _ ↦ hU k
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU j) (α j) (hα j trivial)
  have hcl : closedBall (α j) (r / 2) ⊆ U j :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hr2 : 0 < r / 2 := half_pos hr
  have hG_an : AnalyticOnNhd ℂ f (univ.pi U) := hf.analyticOnNhd_of_finiteDimensional hGopen
  refine AnalyticOnNhd.differentiableOn fun z₀ hz₀ ↦ ?_
  by_cases hzj : z₀ j = α j
  · let H : (Fin n → ℂ) × ℂ → ℂ := fun p ↦ (p.2 - p.1 j)⁻¹ * ((p.2 - α j)⁻¹ *
      (f (update (gleasonPivot α p.1 j) j p.2) - f (gleasonStep α p.1 j)))
    have hH_an : ∀ ζ ∈ sphere (α j) |(r / 2)|, AnalyticAt ℂ H (z₀, ζ) := fun ζ hζ ↦ by
      rw [abs_of_pos hr2] at hζ
      have hsub1 : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦ p.2 - p.1 j) (z₀, ζ) :=
        ((ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).analyticAt _).sub
          (((ContinuousLinearMap.proj (R := ℂ) j).comp
            (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ)).analyticAt _)
      have hsub2 : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦ p.2 - α j) (z₀, ζ) :=
        ((ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).analyticAt _).sub analyticAt_const
      have hupd_an := (differentiable_update_gleasonPivot α j).differentiableOn
        |>.analyticAt_of_finiteDimensional (z := (z₀, ζ)) Filter.univ_mem
      have hstep_an : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦ gleasonStep α p.1 j) (z₀, ζ) :=
        ((differentiable_gleasonStep α j).differentiableOn.analyticAt_of_finiteDimensional
          (z := z₀) Filter.univ_mem).comp_of_eq
          ((ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).analyticAt (z₀, ζ)) rfl
      have hf1 := (hG_an _ (update_gleasonPivot_mem_pi hα hz₀
        (hcl (sphere_subset_closedBall hζ)))).comp_of_eq hupd_an rfl
      have hf2 := (hG_an _ (gleasonStep_mem_pi hα hz₀)).comp_of_eq hstep_an rfl
      have hζ_ne : ζ - α j ≠ 0 := sub_ne_zero.mpr (ne_of_mem_sphere hζ hr2.ne')
      exact (hsub1.inv (by dsimp only; rwa [hzj])).mul ((hsub2.inv hζ_ne).mul (hf1.sub hf2))
    have hint_an : AnalyticAt ℂ (fun z ↦ (2 * π * I : ℂ)⁻¹ •
        ∮ ζ in C(α j, r / 2), H (z, ζ)) z₀ := by
      simp_rw [smul_eq_mul]; exact analyticAt_const.mul (TauCeti.analyticAt_circleIntegral hH_an)
    exact hint_an.congr (by
      filter_upwards [Filter.inter_mem (hGopen.mem_nhds hz₀)
        ((continuous_apply j).continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (by rw [hzj]; exact mem_ball_self hr2)))] with z ⟨hzG, hzj_ball⟩
      exact (polydomainGleasonOp_eq_circleIntegral hU hα hzG hcl hr2 hzj_ball hf).symm)
  · have hf1 := (hG_an _ (gleasonPivot_mem_pi hα hz₀)).comp_of_eq
      ((differentiable_gleasonPivot α j).differentiableOn.analyticAt_of_finiteDimensional
        (z := z₀) Filter.univ_mem) rfl
    have hf2 := (hG_an _ (gleasonStep_mem_pi hα hz₀)).comp_of_eq
      ((differentiable_gleasonStep α j).differentiableOn.analyticAt_of_finiteDimensional
        (z := z₀) Filter.univ_mem) rfl
    refine ((hf1.sub hf2).div (((ContinuousLinearMap.proj (R := ℂ) j).analyticAt z₀).sub
      analyticAt_const) (sub_ne_zero.mpr hzj)).congr ?_
    filter_upwards [(continuous_apply j).continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds hzj)] with z hz using (polydomainGleasonOp_of_ne α f j hz).symm

private lemma continuousWithinAt_circleIntegral_of_continuousOn {c : ℂ} {r : ℝ}
    {S : Set (Fin n → ℂ)} {z₀ : Fin n → ℂ} (F : (Fin n → ℂ) × ℂ → ℂ) (hr : 0 < r)
    (hz₀ : z₀ ∈ S) {δ : ℝ} (hδ : 0 < δ) (hS_closed : IsClosed S)
    (hF : ContinuousOn F ((S ∩ closedBall z₀ δ) ×ˢ sphere c r)) :
    ContinuousWithinAt (fun z ↦ (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(c, r), F (z, ζ)) S z₀ := by
  let K : Set (Fin n → ℂ) := S ∩ closedBall z₀ δ
  have hK_mem : K ∈ 𝓝[S] z₀ := inter_mem_nhdsWithin _ (closedBall_mem_nhds z₀ hδ)
  obtain ⟨M, hM⟩ := (((isCompact_closedBall z₀ δ).inter_left hS_closed).prod
    (isCompact_sphere c r)).exists_bound_of_continuousOn hF
  have hcont_int : ContinuousWithinAt (fun z ↦ ∮ ζ in C(c, r), F (z, ζ)) S z₀ := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun _ ↦ r * M) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hK_mem] with z hz
      have hd : Continuous (deriv (circleMap c r)) := by rw [funext (deriv_circleMap c r)]; fun_prop
      exact (hd.smul (hF.comp_continuous (continuous_const.prodMk (continuous_circleMap c r))
        fun θ ↦ ⟨hz, circleMap_mem_sphere c hr.le θ⟩)).aestronglyMeasurable
    · filter_upwards [hK_mem] with z hz
      refine ae_of_all _ fun θ _ ↦ ?_
      rw [norm_smul, deriv_circleMap, norm_mul, norm_I, norm_circleMap_zero, mul_one, abs_of_pos hr]
      nlinarith [hM (z, circleMap c r θ) ⟨hz, circleMap_mem_sphere c hr.le θ⟩,
        norm_nonneg (F (z, circleMap c r θ))]
    · refine ae_of_all _ fun θ _ ↦ ?_
      have hF_at : ContinuousWithinAt (fun z ↦ F (z, circleMap c r θ)) K z₀ :=
        (hF.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hz ↦ ⟨hz, circleMap_mem_sphere c hr.le θ⟩) z₀ ⟨hz₀, mem_closedBall_self hδ.le⟩
      exact (hF_at.mono_of_mem_nhdsWithin hK_mem).const_smul (deriv (circleMap c r) θ)
  simp_rw [smul_eq_mul]; exact continuousWithinAt_const.mul hcont_int

private lemma polydomainGleasonOp_eq_circleIntegral_closure {U : Fin n → Set ℂ}
    {α z : Fin n → ℂ} {j : Fin n} {r : ℝ} {f : (Fin n → ℂ) → ℂ} (hα : α ∈ univ.pi U)
    (hball : closedBall (α j) r ⊆ U j) (hr : 0 < r) (hz : z ∈ closure (univ.pi U))
    (hzj : z j ∈ ball (α j) r) (hf : DifferentiableOn ℂ f (univ.pi U))
    (hc : ContinuousOn f (closure (univ.pi U))) :
    polydomainGleasonOp α f j z = (2 * π * I : ℂ)⁻¹ •
      ∮ ζ in C(α j, r), (ζ - z j)⁻¹ * ((ζ - α j)⁻¹ *
        (f (update (gleasonPivot α z j) j ζ) - f (gleasonStep α z j))) := by
  have hcl_eq : closure (univ.pi U) = univ.pi (fun k ↦ closure (U k)) := closure_pi_set univ U
  have hα_cl : α ∈ univ.pi (fun k ↦ closure (U k)) := fun k _ ↦ subset_closure (hα k trivial)
  let g : ℂ → ℂ := fun w ↦ f (update (gleasonPivot α z j) j w)
  have hg_cont : ContinuousOn g (closedBall (α j) r) :=
    hc.comp (((differentiable_update_gleasonPivot α j).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn) fun _ hw ↦ by
      rw [hcl_eq]; exact update_gleasonPivot_mem_pi hα_cl (hcl_eq ▸ hz) (subset_closure (hball hw))
  have hg_cif : ∀ w ∈ ball (α j) r,
      g w = (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(α j, r), (ζ - w)⁻¹ • g ζ := fun w hw ↦ by
    have hG_at_z : ∀ y ∈ univ.pi U,
        f (update (gleasonPivot α y j) j w) = (2 * π * I : ℂ)⁻¹ •
          ∮ ζ in C(α j, r), (ζ - w)⁻¹ • f (update (gleasonPivot α y j) j ζ) := fun y hy ↦ by
      rw [((differentiableOn_slice_gleasonPivot hα hy hf).mono hball).circleIntegral_sub_inv_smul
        hw, inv_smul_smul₀ (by simp [Real.pi_ne_zero, I_ne_zero])]
    have hlhs := (hc.comp (((differentiable_update_gleasonPivot α j).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn) fun _ hy ↦ by
      rw [hcl_eq]; exact update_gleasonPivot_mem_pi hα_cl (hcl_eq ▸ hy)
        (subset_closure (hball (ball_subset_closedBall hw)))) z hz
    have hrhs : ContinuousWithinAt (fun y ↦ (2 * π * I : ℂ)⁻¹ •
        ∮ ζ in C(α j, r), (ζ - w)⁻¹ • f (update (gleasonPivot α y j) j ζ))
        (closure (univ.pi U)) z := by
      simp_rw [smul_eq_mul]
      refine continuousWithinAt_circleIntegral_of_continuousOn (c := α j)
        (fun p ↦ (p.2 - w)⁻¹ * f (update (gleasonPivot α p.1 j) j p.2))
        hr hz zero_lt_one isClosed_closure (ContinuousOn.mul ?_ ?_)
      · exact (continuous_snd.sub continuous_const).continuousOn.inv₀ fun ⟨_, ζ⟩ ⟨_, hζ⟩ ↦
          sub_ne_zero.mpr fun heq ↦ (mem_ball.mp hw).ne (by dsimp only at heq; rwa [heq] at hζ)
      · exact hc.comp (differentiable_update_gleasonPivot α j).continuous.continuousOn
          fun ⟨_, _⟩ ⟨hy, hζ⟩ ↦ by
            rw [hcl_eq]; exact update_gleasonPivot_mem_pi hα_cl (hcl_eq ▸ hy.1)
              (subset_closure (hball (sphere_subset_closedBall hζ)))
    have hne_nhds : (𝓝[univ.pi U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
    exact tendsto_nhds_unique (hlhs.tendsto.mono_left (nhdsWithin_mono z subset_closure))
      ((hrhs.tendsto.mono_left (nhdsWithin_mono z subset_closure)).congr'
        (eventually_nhdsWithin_of_forall fun y hy ↦ (hG_at_z y hy).symm))
  have hg_diff : DifferentiableOn ℂ g (ball (α j) r) := fun w hw ↦ by
    have hci := Complex.hasDerivAt_circleIntegral_sub_inv_smul
      ((hg_cont.mono sphere_subset_closedBall).circleIntegrable hr.le)
      (fun hs ↦ (mem_ball.mp hw).ne (by rwa [abs_of_pos hr] at hs))
    have hdiff_ci : DifferentiableAt ℂ
        (fun u ↦ (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(α j, r), (ζ - u)⁻¹ • g ζ) w := by
      simp_rw [smul_eq_mul]; exact (differentiableAt_const _).mul hci.differentiableAt
    exact (hdiff_ci.congr_of_eventuallyEq (by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu using hg_cif u hu)).differentiableWithinAt
  have hdslope_diff : DiffContOnCl ℂ (dslope g (α j)) (ball (α j) r) :=
    ⟨differentiableOn_dslope_of_isOpen isOpen_ball (mem_ball_self hr) hg_diff,
      continuousOn_dslope_closure isOpen_ball (mem_ball_self hr) hg_diff
        (by rwa [closure_ball (α j) hr.ne'])⟩
  have hcau := hdslope_diff.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hzj
  have hcongr : EqOn (fun ζ ↦ (ζ - z j)⁻¹ • dslope g (α j) ζ)
      (fun ζ ↦ (ζ - z j)⁻¹ * ((ζ - α j)⁻¹ *
        (f (update (gleasonPivot α z j) j ζ) - f (gleasonStep α z j)))) (sphere (α j) r) :=
    fun ζ hζ ↦ by
      simp [g, dslope_of_ne g (ne_of_mem_sphere hζ hr.ne'), slope_def_field, div_eq_inv_mul,
        update_gleasonPivot_base]
  rw [circleIntegral.integral_congr hr.le hcongr] at hcau
  exact hcau.symm

/-- If `f` is holomorphic on an open polydomain `G = univ.pi U` containing `α` and continuous on
`closure G`, then each telescoping Gleason component `polydomainGleasonOp α f j` is continuous on
`closure G`. -/
theorem continuousOn_polydomainGleasonOp_closure {U : Fin n → Set ℂ} {α : Fin n → ℂ}
    {j : Fin n} {f : (Fin n → ℂ) → ℂ} (hU : ∀ k, IsOpen (U k)) (hα : α ∈ univ.pi U)
    (hf : DifferentiableOn ℂ f (univ.pi U)) (hc : ContinuousOn f (closure (univ.pi U))) :
    ContinuousOn (polydomainGleasonOp α f j) (closure (univ.pi U)) := by
  have hcl_eq : closure (univ.pi U) = univ.pi (fun k ↦ closure (U k)) := closure_pi_set univ U
  have hα_cl : α ∈ univ.pi (fun k ↦ closure (U k)) := fun k _ ↦ subset_closure (hα k trivial)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU j) (α j) (hα j trivial)
  have hcl_ball : closedBall (α j) (r / 2) ⊆ U j :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hr2 : 0 < r / 2 := half_pos hr
  intro z₀ hz₀
  by_cases hzj : z₀ j = α j
  · have hcont_ci : ContinuousWithinAt (fun z ↦ (2 * π * I : ℂ)⁻¹ •
        ∮ ζ in C(α j, r / 2), (ζ - z j)⁻¹ * ((ζ - α j)⁻¹ *
          (f (update (gleasonPivot α z j) j ζ) - f (gleasonStep α z j))))
        (closure (univ.pi U)) z₀ := by
      refine continuousWithinAt_circleIntegral_of_continuousOn (c := α j)
        (fun p ↦ (p.2 - p.1 j)⁻¹ * ((p.2 - α j)⁻¹ *
          (f (update (gleasonPivot α p.1 j) j p.2) - f (gleasonStep α p.1 j))))
        hr2 hz₀ (by positivity : 0 < r / 8) isClosed_closure ?_
      let D := (closure (univ.pi U) ∩ closedBall z₀ (r / 8)) ×ˢ sphere (α j) (r / 2)
      have h1 : ContinuousOn (fun p : (Fin n → ℂ) × ℂ ↦ (p.2 - p.1 j)⁻¹) D :=
        (continuous_snd.sub ((continuous_apply j).comp continuous_fst)).continuousOn.inv₀
          fun ⟨z, ζ⟩ ⟨hz, hζ⟩ heq ↦ by
            have hζz : ζ - z j = 0 := heq
            have hζα : ‖ζ - α j‖ = r / 2 := by simpa [mem_sphere_iff_norm] using hζ
            have hdist : ‖z j - α j‖ ≤ r / 8 := by
              simpa [hzj, dist_eq_norm] using (dist_le_pi_dist z z₀ j).trans hz.2
            have htri := norm_add_le (ζ - z j) (z j - α j)
            rw [sub_add_sub_cancel, hζz, norm_zero, hζα] at htri; linarith
      have h2 : ContinuousOn (fun p : (Fin n → ℂ) × ℂ ↦ (p.2 - α j)⁻¹) D :=
        (continuous_snd.sub continuous_const).continuousOn.inv₀ fun ⟨_, _⟩ ⟨_, hζ⟩ ↦
          sub_ne_zero.mpr (ne_of_mem_sphere hζ hr2.ne')
      have hf1 : ContinuousOn (fun p : (Fin n → ℂ) × ℂ ↦
          f (update (gleasonPivot α p.1 j) j p.2)) D :=
        hc.comp (differentiable_update_gleasonPivot α j).continuous.continuousOn
          fun ⟨_, _⟩ ⟨hz, hζ⟩ ↦ by
            rw [hcl_eq]; exact update_gleasonPivot_mem_pi hα_cl (hcl_eq ▸ hz.1)
              (subset_closure (hcl_ball (sphere_subset_closedBall hζ)))
      have hf2 : ContinuousOn (fun p : (Fin n → ℂ) × ℂ ↦ f (gleasonStep α p.1 j)) D :=
        hc.comp ((differentiable_gleasonStep α j).continuous.comp continuous_fst).continuousOn
          fun ⟨_, _⟩ ⟨hz, _⟩ ↦ by rw [hcl_eq]; exact gleasonStep_mem_pi hα_cl (hcl_eq ▸ hz.1)
      exact h1.mul (h2.mul (hf1.sub hf2))
    refine hcont_ci.congr_of_eventuallyEq ?_
      (polydomainGleasonOp_eq_circleIntegral_closure hα hcl_ball hr2 hz₀
        (by rw [hzj]; exact mem_ball_self hr2) hf hc)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_apply j).continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (by rw [hzj]; exact mem_ball_self hr2)))] with z hz hzb
      using polydomainGleasonOp_eq_circleIntegral_closure hα hcl_ball hr2 hz hzb hf hc
  · have hc_piv := hc.comp (differentiable_gleasonPivot α j).continuous.continuousOn
      fun _ hz ↦ by rw [hcl_eq]; exact gleasonPivot_mem_pi hα_cl (hcl_eq ▸ hz)
    have hc_step := hc.comp (differentiable_gleasonStep α j).continuous.continuousOn
      fun _ hz ↦ by rw [hcl_eq]; exact gleasonStep_mem_pi hα_cl (hcl_eq ▸ hz)
    refine (((hc_piv z₀ hz₀).sub (hc_step z₀ hz₀)).div
      (((continuous_apply j).continuousWithinAt).sub continuousWithinAt_const)
      (sub_ne_zero.mpr hzj)).congr_of_eventuallyEq ?_ (polydomainGleasonOp_of_ne α f j hzj)
    filter_upwards [nhdsWithin_le_nhds ((continuous_apply j).continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds hzj))] with z hz using polydomainGleasonOp_of_ne α f j hz

/-- **Solution of Gleason's problem for $H^\infty(G)$ on arbitrary open polydomains**: every
bounded holomorphic function on an open polydomain `G = univ.pi U ⊆ ℂⁿ` admits a Gleason
decomposition at every `α ∈ G` into bounded holomorphic functions on `G`. -/
theorem hasGleasonDecompositionAt_boundedHolomorphic_polydomain {U : Fin n → Set ℂ}
    {α : Fin n → ℂ} {f : (Fin n → ℂ) → ℂ} (hU : ∀ k, IsOpen (U k))
    (hα : α ∈ univ.pi U) (hf : DifferentiableOn ℂ f (univ.pi U))
    (hbd : ∃ M ≥ 0, ∀ z ∈ univ.pi U, ‖f z‖ ≤ M) :
    HasGleasonDecompositionAt (univ.pi U)
      (fun g ↦ DifferentiableOn ℂ g (univ.pi U) ∧
        ∃ C ≥ 0, ∀ z ∈ univ.pi U, ‖g z‖ ≤ C) α f := by
  obtain ⟨M, hM, hbdM⟩ := hbd
  refine ⟨fun j ↦ polydomainGleasonOp α f j, fun j ↦ ⟨differentiableOn_polydomainGleasonOp hU hα hf,
    ?_⟩, fun z _ ↦ (sum_sub_mul_polydomainGleasonOp α f z).symm⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU j) (α j) (hα j trivial)
  exact ⟨4 * M / (r / 2), by positivity, norm_polydomainGleasonOp_le hU hα
    ((closedBall_subset_ball (half_lt_self hr)).trans hball) (half_pos hr) hM hf hbdM⟩

/-- **Solution of Gleason's problem for $A(G)$ on arbitrary open polydomains**: every function
holomorphic on an open polydomain `G = univ.pi U ⊆ ℂⁿ` and continuous on `closure G` admits a
Gleason decomposition at every `α ∈ G` into functions holomorphic on `G` and continuous on
`closure G`. -/
theorem hasGleasonDecompositionAt_continuousClosureHolomorphic_polydomain {U : Fin n → Set ℂ}
    {α : Fin n → ℂ} {f : (Fin n → ℂ) → ℂ} (hU : ∀ k, IsOpen (U k))
    (hα : α ∈ univ.pi U) (hf : DifferentiableOn ℂ f (univ.pi U))
    (hc : ContinuousOn f (closure (univ.pi U))) :
    HasGleasonDecompositionAt (univ.pi U)
      (fun g ↦ DifferentiableOn ℂ g (univ.pi U) ∧
        ContinuousOn g (closure (univ.pi U))) α f :=
  ⟨fun j ↦ polydomainGleasonOp α f j, fun _ ↦
    ⟨differentiableOn_polydomainGleasonOp hU hα hf,
      continuousOn_polydomainGleasonOp_closure hU hα hf hc⟩,
    fun z _ ↦ (sum_sub_mul_polydomainGleasonOp α f z).symm⟩

end PolydomainGleason

/-! ### Explicit integral Gleason operators on convex open domains -/

section ConvexGleason

variable {n : ℕ}

/-- The `j`-th integral Gleason operator on a convex domain:
`z ↦ ∫ t in (0 : ℝ)..1, fderiv ℂ f (α + (t : ℂ) • (z - α)) (Pi.single j 1)`. -/
noncomputable def convexGleasonOp (α : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (j : Fin n)
    (z : Fin n → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, fderiv ℂ f (α + (t : ℂ) • (z - α)) (Pi.single j 1)

theorem convexGleasonOp_def (α : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (j : Fin n)
    (z : Fin n → ℂ) :
    convexGleasonOp α f j z =
      ∫ t in (0 : ℝ)..1, fderiv ℂ f (α + (t : ℂ) • (z - α)) (Pi.single j 1) := rfl

private lemma segment_mem_convex {G : Set (Fin n → ℂ)} {α z : Fin n → ℂ}
    (hconv : Convex ℝ G) (hα : α ∈ G) (hz : z ∈ G) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    α + (t : ℂ) • (z - α) ∈ G := by
  convert hconv hα hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t) using 1
  ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
  push_cast; ring

/-- **Fundamental-theorem Gleason identity on convex open domains**: for any convex open set
`G ⊆ ℂⁿ`, `α ∈ G`, holomorphic `f` on `G`, and `z ∈ G`,
`∑ j, (z j - α j) * convexGleasonOp α f j z = f z - f α`. -/
theorem sum_sub_mul_convexGleasonOp {G : Set (Fin n → ℂ)} {α z : Fin n → ℂ}
    {f : (Fin n → ℂ) → ℂ} (hG : IsOpen G) (hconv : Convex ℝ G) (hα : α ∈ G)
    (hz : z ∈ G) (hf : DifferentiableOn ℂ f G) :
    ∑ j : Fin n, (z j - α j) * convexGleasonOp α f j z = f z - f α := by
  have hG_an : AnalyticOnNhd ℂ f G := hf.analyticOnNhd_of_finiteDimensional hG
  let γ : ℝ → Fin n → ℂ := fun t ↦ α + (t : ℂ) • (z - α)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ G := fun _ ht ↦ segment_mem_convex hconv hα hz ht
  have hγ_cont : Continuous γ :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hfderiv_cont : ContinuousOn (fderiv ℂ f) G := fun w hw ↦
    (hG_an w hw).fderiv.continuousAt.continuousWithinAt
  have hint_vec : ∀ v : Fin n → ℂ,
      IntervalIntegrable (fun t : ℝ ↦ fderiv ℂ f (γ t) v) volume 0 1 := fun v ↦
    (((ContinuousLinearMap.apply ℂ ℂ v).continuous.comp_continuousOn hfderiv_cont).comp
      hγ_cont.continuousOn fun t ht ↦ hγ_mem t ht).intervalIntegrable_of_Icc zero_le_one
  have hsum_int : ∑ j : Fin n, (z j - α j) * convexGleasonOp α f j z =
      ∫ t in (0 : ℝ)..1, fderiv ℂ f (γ t) (z - α) := by
    calc ∑ j : Fin n, (z j - α j) * convexGleasonOp α f j z
        = ∑ j : Fin n,
            ∫ t in (0 : ℝ)..1, (z j - α j) * fderiv ℂ f (γ t) (Pi.single j 1) :=
          Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_const_mul (z j - α j) _).symm
      _ = ∫ t in (0 : ℝ)..1,
            ∑ j : Fin n, (z j - α j) * fderiv ℂ f (γ t) (Pi.single j 1) :=
          (intervalIntegral.integral_finsetSum
            fun j _ ↦ (hint_vec (Pi.single j 1)).const_mul (z j - α j)).symm
      _ = ∫ t in (0 : ℝ)..1, fderiv ℂ f (γ t) (z - α) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          have hdecomp : z - α =
              ∑ j : Fin n, (z j - α j) • Pi.single (M := fun _ : Fin n ↦ ℂ) j 1 := by
            ext k; simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hdecomp]
          simp [map_sum, map_smul, smul_eq_mul]
  rw [hsum_int]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (γ s)) (fderiv ℂ f (γ t) (z - α)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ((hf.differentiableAt (hG.mem_nhds (hγ_mem t ht))).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt t
      (by simpa [γ] using (Complex.ofRealCLM.hasDerivAt.smul_const (z - α)).const_add α)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_vec (z - α))
  have hγ1 : γ 1 = z := by simp [γ]
  have hγ0 : γ 0 = α := by simp [γ]
  rwa [hγ1, hγ0] at hftc

/-- For any holomorphic function `f` on a convex open domain `G ⊆ ℂⁿ` containing `α`, each
integral Gleason component `convexGleasonOp α f j` is holomorphic on `G`. -/
theorem differentiableOn_convexGleasonOp {G : Set (Fin n → ℂ)} {α : Fin n → ℂ} {j : Fin n}
    {f : (Fin n → ℂ) → ℂ} (hG : IsOpen G) (hconv : Convex ℝ G) (hα : α ∈ G)
    (hf : DifferentiableOn ℂ f G) :
    DifferentiableOn ℂ (convexGleasonOp α f j) G := by
  have hG_an : AnalyticOnNhd ℂ f G := hf.analyticOnNhd_of_finiteDimensional hG
  refine AnalyticOnNhd.differentiableOn fun z₀ hz₀ ↦ ?_
  let H : (Fin n → ℂ) × ℂ → ℂ := fun p ↦ fderiv ℂ f (α + p.2 • (p.1 - α)) (Pi.single j 1)
  let K : Set ℂ := (Complex.ofReal : ℝ → ℂ) '' Icc (0 : ℝ) 1
  let φ : ℝ → ℂ := fun t ↦ ((Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) : ℂ)
  have hφ : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)
  have hH_an : ∀ w ∈ K, AnalyticAt ℂ H (z₀, w) := by
    rintro _ ⟨t, ht, rfl⟩
    have harg_an :
        AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦ α + p.2 • (p.1 - α)) (z₀, (t : ℂ)) :=
      analyticAt_const.add (((ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).analyticAt _).smul
        (((ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).analyticAt _).sub analyticAt_const))
    have hfd_an := (hG_an _ (segment_mem_convex hconv hα hz₀ ht)).fderiv.comp_of_eq harg_an rfl
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1)).analyticAt _).comp_of_eq hfd_an rfl
  have hint_an : AnalyticAt ℂ (fun z ↦ ∫ t in Ioc (0 : ℝ) 1, (1 : ℂ) • H (z, φ t)) z₀ :=
    TauCeti.analyticAt_integral_smul (isCompact_Icc.image Complex.continuous_ofReal) hφ
      (fun t ↦ ⟨_, (Set.projIcc 0 1 zero_le_one t).2, rfl⟩) hH_an (integrable_const (1 : ℂ))
  refine hint_an.congr (Eventually.of_forall fun z ↦ ?_)
  rw [convexGleasonOp_def, intervalIntegral.integral_of_le zero_le_one]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have hproj := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2⟩)
  simp [H, φ, hproj]

/-- **Solution of Gleason's problem for $\mathrm{Hol}(G)$ on arbitrary convex open domains**:
every holomorphic function on a convex open set `G ⊆ ℂⁿ` admits a holomorphic Gleason
decomposition at every `α ∈ G`. -/
theorem hasGleasonDecompositionAt_holomorphic_convex {G : Set (Fin n → ℂ)} {α : Fin n → ℂ}
    {f : (Fin n → ℂ) → ℂ} (hG : IsOpen G) (hconv : Convex ℝ G) (hα : α ∈ G)
    (hf : DifferentiableOn ℂ f G) :
    HasGleasonDecompositionAt G (fun g ↦ DifferentiableOn ℂ g G) α f :=
  ⟨fun j ↦ convexGleasonOp α f j, fun _ ↦ differentiableOn_convexGleasonOp hG hconv hα hf,
    fun _ hz ↦ (sum_sub_mul_convexGleasonOp hG hconv hα hz hf).symm⟩

end ConvexGleason

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness on the unit bidisc `ball (0 : Fin 2 → ℂ) 1`: `z ↦ z 0 * z 1` admits a
Gleason decomposition at `0` in both $H^\infty(\mathbb{D}^2)$ and $A(\mathbb{D}^2)$. -/
theorem exists_gleasonDecomposition_unitBidisc :
    ∃ (f : (Fin 2 → ℂ) → ℂ),
      HasGleasonDecompositionAt (ball (0 : Fin 2 → ℂ) 1)
        (fun g ↦ DifferentiableOn ℂ g (ball (0 : Fin 2 → ℂ) 1) ∧
          ∃ C ≥ 0, ∀ z ∈ ball (0 : Fin 2 → ℂ) 1, ‖g z‖ ≤ C) 0 f ∧
      HasGleasonDecompositionAt (ball (0 : Fin 2 → ℂ) 1)
        (fun g ↦ DifferentiableOn ℂ g (ball (0 : Fin 2 → ℂ) 1) ∧
          ContinuousOn g (closure (ball (0 : Fin 2 → ℂ) 1))) 0 f := by
  have hpi : ball (0 : Fin 2 → ℂ) 1 = univ.pi (fun _ : Fin 2 ↦ ball (0 : ℂ) 1) := by
    ext z; simp [Metric.mem_ball, pi_norm_lt_iff zero_lt_one]
  let f : (Fin 2 → ℂ) → ℂ := fun z ↦ z 0 * z 1
  have hf_diff : DifferentiableOn ℂ f (univ.pi (fun _ : Fin 2 ↦ ball (0 : ℂ) 1)) :=
    ((differentiable_apply 0).mul (differentiable_apply 1)).differentiableOn
  have hf_bd : ∃ M ≥ 0, ∀ z ∈ univ.pi (fun _ : Fin 2 ↦ ball (0 : ℂ) 1), ‖f z‖ ≤ M :=
    ⟨1, zero_le_one, fun z hz ↦ by
      have h0 : ‖z 0‖ ≤ 1 := (mem_ball_zero_iff.mp (hz 0 trivial)).le
      have h1 : ‖z 1‖ ≤ 1 := (mem_ball_zero_iff.mp (hz 1 trivial)).le
      simpa [f, norm_mul] using mul_le_mul h0 h1 (norm_nonneg _) zero_le_one⟩
  have h0 : (0 : Fin 2 → ℂ) ∈ univ.pi (fun _ : Fin 2 ↦ ball (0 : ℂ) 1) :=
    fun _ _ ↦ mem_ball_self zero_lt_one
  refine ⟨f, ?_, ?_⟩ <;> rw [hpi]
  · exact hasGleasonDecompositionAt_boundedHolomorphic_polydomain (fun _ ↦ isOpen_ball) h0
      hf_diff hf_bd
  · exact hasGleasonDecompositionAt_continuousClosureHolomorphic_polydomain
      (fun _ ↦ isOpen_ball) h0 hf_diff
      ((continuous_apply 0).mul (continuous_apply 1)).continuousOn

/-- Positive witness for `IsGleasonSolvable`: on the unit bidisc `G = univ.pi (fun _ ↦ ball 0 1)`,
the subalgebra of bounded holomorphic functions is Gleason solvable at every point of `G`. -/
theorem exists_subalgebra_isGleasonSolvable :
    ∃ (G : Set (Fin 2 → ℂ)) (A : Subalgebra ℂ (G →ᵇ ℂ)),
      G.Nonempty ∧ IsGleasonSolvable G A := by
  classical
  let U : Fin 2 → Set ℂ := fun _ ↦ ball (0 : ℂ) 1
  let G : Set (Fin 2 → ℂ) := univ.pi U
  let extG : (G →ᵇ ℂ) → (Fin 2 → ℂ) → ℂ := fun f z ↦ if h : z ∈ G then f ⟨z, h⟩ else 0
  let A : Subalgebra ℂ (G →ᵇ ℂ) :=
    { carrier := {f : G →ᵇ ℂ | DifferentiableOn ℂ (extG f) G}
      mul_mem' := fun {f g} hf hg ↦ (hf.mul hg).congr fun z hz ↦ by simp [extG, hz]
      one_mem' := (differentiableOn_const (1 : ℂ)).congr fun z hz ↦ by simp [extG, hz]
      add_mem' := fun {f g} hf hg ↦ (hf.add hg).congr fun z hz ↦ by simp [extG, hz]
      zero_mem' := (differentiableOn_const (0 : ℂ)).congr fun z hz ↦ by simp [extG, hz]
      algebraMap_mem' := fun c ↦
        (differentiableOn_const c).congr fun z hz ↦ by simp [extG, hz] }
  refine ⟨G, A, ⟨0, fun _ _ ↦ mem_ball_self zero_lt_one⟩, fun α f hf0 ↦ ?_⟩
  have hbd : ∃ M ≥ 0, ∀ z ∈ G, ‖extG f.1 z‖ ≤ M :=
    ⟨‖f.1‖, norm_nonneg _, fun z hz ↦ by simpa [extG, hz] using f.1.norm_coe_le_norm ⟨z, hz⟩⟩
  obtain ⟨g, hgP, hgEq⟩ := hasGleasonDecompositionAt_boundedHolomorphic_polydomain (U := U)
    (fun _ ↦ isOpen_ball) α.2 f.2 hbd
  have hgj_bcf : ∀ j : Fin 2, ∃ h : A, ∀ z : G, h.1 z = g j z.1 := fun j ↦ by
    obtain ⟨hdiff, C, _, hCbd⟩ := hgP j
    let h_bcf : G →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup (fun z : G ↦ g j z.1)
      (hdiff.continuousOn.comp_continuous continuous_subtype_val Subtype.prop) C
      fun x ↦ hCbd x.1 x.2
    exact ⟨⟨h_bcf, hdiff.congr fun z hz ↦ by have hzG : z ∈ G := hz; simp [extG, hzG, h_bcf]⟩,
      fun _ ↦ rfl⟩
  choose h hh using hgj_bcf
  refine ⟨h, fun z ↦ ?_⟩
  have heq := hgEq z.1 z.2
  have hfz : extG f.1 z.1 = f.1 z := by simp [extG, z.2]
  have hfα : extG f.1 α.1 = 0 := by simp [extG, α.2, hf0]
  rw [hfz, hfα, sub_zero] at heq; simpa [hh] using heq

/-- Sharpness witness: the constant function `1` admits no Gleason decomposition
`1 = ∑ j, (z j - α j) * g j z` at any point `α ∈ G`. -/
theorem not_exists_gleason_one {n : ℕ} {G : Set (Fin n → ℂ)} {α : Fin n → ℂ} (hα : α ∈ G) :
    ¬ ∃ g : Fin n → (Fin n → ℂ) → ℂ,
      ∀ z ∈ G, (1 : ℂ) = ∑ j : Fin n, (z j - α j) * g j z := by
  rintro ⟨g, hg⟩; have h0 := hg α hα; simp at h0

/-- Sharpness witness: on the open unit disc `G = ball (0 : Fin 1 → ℂ) 1`, the subalgebra of
bounded functions differentiable at `0` with vanishing derivative at `0` is not Gleason solvable
at the origin. -/
theorem exists_subalgebra_not_isGleasonSolvable :
    ∃ (G : Set (Fin 1 → ℂ)) (A : Subalgebra ℂ (G →ᵇ ℂ)), ¬ IsGleasonSolvable G A := by
  classical
  let G : Set (Fin 1 → ℂ) := ball (0 : Fin 1 → ℂ) 1
  let ext0 : (G →ᵇ ℂ) → ℂ → ℂ := fun f w ↦
    if h : (fun _ : Fin 1 ↦ w) ∈ G then f ⟨fun _ ↦ w, h⟩ else 0
  have hmem0 : ∀ w : ℂ, (fun _ : Fin 1 ↦ w) ∈ G ↔ ‖w‖ < 1 := fun w ↦ by simp [G, Metric.mem_ball]
  have hev : ∀ (f : G →ᵇ ℂ) (φ : ℂ → ℂ),
      (∀ w (hw : (fun _ : Fin 1 ↦ w) ∈ G), f ⟨fun _ ↦ w, hw⟩ = φ w) →
      ext0 f =ᶠ[𝓝 (0 : ℂ)] φ := fun f φ hφ ↦ by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
    have hG : (fun _ : Fin 1 ↦ w) ∈ G := (hmem0 w).mpr (mem_ball_zero_iff.mp hw)
    simp [ext0, hG, hφ w hG]
  let A : Subalgebra ℂ (G →ᵇ ℂ) :=
    { carrier := {f : G →ᵇ ℂ | DifferentiableAt ℂ (ext0 f) 0 ∧ deriv (ext0 f) 0 = 0}
      mul_mem' := fun {f g} ⟨hf_d, hf_0⟩ ⟨hg_d, hg_0⟩ ↦ by
        have heq := hev (f * g) (fun w ↦ ext0 f w * ext0 g w) fun w hG ↦ by simp [ext0, hG]
        exact ⟨(hf_d.mul hg_d).congr_of_eventuallyEq heq,
          by rw [heq.deriv_eq, deriv_fun_mul hf_d hg_d, hf_0, hg_0]; ring⟩
      one_mem' := by
        have heq := hev 1 (fun _ ↦ 1) fun _ _ ↦ rfl
        exact ⟨(differentiableAt_const 1).congr_of_eventuallyEq heq,
          by rw [heq.deriv_eq, deriv_const]⟩
      add_mem' := fun {f g} ⟨hf_d, hf_0⟩ ⟨hg_d, hg_0⟩ ↦ by
        have heq := hev (f + g) (fun w ↦ ext0 f w + ext0 g w) fun w hG ↦ by simp [ext0, hG]
        exact ⟨(hf_d.add hg_d).congr_of_eventuallyEq heq,
          by rw [heq.deriv_eq, deriv_fun_add hf_d hg_d, hf_0, hg_0, add_zero]⟩
      zero_mem' := by
        have heq : ext0 0 = fun _ ↦ 0 := by ext w; simp [ext0]
        exact ⟨heq ▸ differentiableAt_const 0, by rw [heq, deriv_const]⟩
      algebraMap_mem' := fun c ↦ by
        have heq := hev (algebraMap ℂ (G →ᵇ ℂ) c) (fun _ ↦ c) fun _ _ ↦ rfl
        exact ⟨(differentiableAt_const c).congr_of_eventuallyEq heq,
          by rw [heq.deriv_eq, deriv_const]⟩ }
  refine ⟨G, A, fun hsolv ↦ ?_⟩
  let α : G := ⟨0, mem_ball_self zero_lt_one⟩
  let f_bcf : G →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup (fun z : G ↦ (z.1 0) ^ 2)
    (((continuous_apply 0).comp continuous_subtype_val).pow 2) 1 fun z ↦ by
      have hz : ‖z.1 0‖ < 1 := (norm_le_pi_norm z.1 0).trans_lt (mem_ball_zero_iff.mp z.2)
      simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg _) hz.le 2
  have hf_eq := hev f_bcf (fun w : ℂ ↦ w ^ 2) fun _ _ ↦ rfl
  have hf_mem : f_bcf ∈ A :=
    ⟨((differentiableAt_id (𝕜 := ℂ)).pow 2).congr_of_eventuallyEq hf_eq,
      by rw [hf_eq.deriv_eq, (hasDerivAt_pow 2 (0 : ℂ)).deriv]; simp⟩
  obtain ⟨g, hg⟩ := hsolv α ⟨f_bcf, hf_mem⟩ (by simp [f_bcf, α])
  have hg_punct : ext0 (g 0).1 =ᶠ[𝓝[≠] (0 : ℂ)] fun w : ℂ ↦ w := by
    change ∀ᶠ w in 𝓝[≠] (0 : ℂ), ext0 (g 0).1 w = w
    rw [eventually_nhdsWithin_iff]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw hne
    have hG : (fun _ : Fin 1 ↦ w) ∈ G := (hmem0 w).mpr (mem_ball_zero_iff.mp hw)
    have hval := hg ⟨fun _ ↦ w, hG⟩
    simp only [Fin.sum_univ_one, f_bcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      α, Pi.zero_apply, sub_zero] at hval
    have hmul : w * w = w * (g 0).1 ⟨fun _ ↦ w, hG⟩ := by simpa [sq] using hval
    simp [ext0, hG, (mul_left_cancel₀ hne hmul).symm]
  have hg_zero : ext0 (g 0).1 0 = 0 :=
    tendsto_nhds_unique ((g 0).2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).congr' hg_punct.symm)
  have hg_eq : ext0 (g 0).1 =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ ↦ w := by
    filter_upwards [eventually_nhdsWithin_iff.mp hg_punct] with w hw
    by_cases h0 : w = 0
    · subst h0; exact hg_zero
    · exact hw h0
  exact one_ne_zero ((by rw [hg_eq.deriv_eq, deriv_id''] : deriv (ext0 (g 0).1) 0 = 1).symm.trans
    (g 0).2.2)

end Witnesses

end Complex
