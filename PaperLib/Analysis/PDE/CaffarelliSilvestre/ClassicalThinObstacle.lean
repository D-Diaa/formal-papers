module

public import PaperLib.Analysis.PDE.CaffarelliSilvestre.ThinObstacle
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Half-Space Regularity Classes and Classical Pointwise Thin Obstacle Solutions

Upper half-space `C¹` and `C^{1, 1/2}` regularity predicates and classical pointwise solutions of
the zero-obstacle Signorini (`a = 0`) thin obstacle problem on open sets `U ⊆ ℝ^{N+1}`, together
with the unconditional bridge showing that every classical pointwise solution on a bounded,
vertically symmetric open set is a localized distributional solution under standard Lean axioms.

## Main definitions

- `PaperLib.Analysis.PDE.CaffarelliSilvestre.IsC1HalfSpaceOn`: upper half-space `C¹` regularity.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.IsC1HalfHolderHalfSpaceOn`: upper half-space
  `C^{1, 1/2}` regularity.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.IsClassicalThinObstacleSol`: classical pointwise
  Signorini (`a = 0`) thin obstacle solution.

## Main results

- `PaperLib.Analysis.PDE.CaffarelliSilvestre.isC1HalfSpaceOn_def`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.isC1HalfSpaceOn_iff`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.isC1HalfHolderHalfSpaceOn_def`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.isC1HalfHolderHalfSpaceOn_iff`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.IsC1HalfHolderHalfSpaceOn.isC1HalfSpaceOn`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.IsC1HalfSpaceOn.mono`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.IsC1HalfHolderHalfSpaceOn.mono`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.hasDerivWithinAt_of_contDiffOn_halfSpace`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.hasDerivWithinAt_of_isC1HalfSpaceOn`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.exists_hasDerivWithinAt_of_isC1HalfSpaceOn`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.isClassicalThinObstacleSol_def`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.isClassicalThinObstacleSol_iff`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.isClassicalThinObstacleSol_const`.
- **Distributional bridge** (in `PaperLib.Analysis.PDE.CaffarelliSilvestre`):
  `solvesLocalizedThinObstacle_of_isClassicalThinObstacleSol`.

## References

- L. Silvestre, *Regularity of the obstacle problem for a fractional power of the Laplace
  operator*, Comm. Pure Appl. Math. **60** (2007), no. 1, 67–112, DOI: `10.1002/cpa.20153`.
- I. Athanasopoulos, L. A. Caffarelli, and S. Salsa, *The structure of the free boundary for
  lower dimensional obstacle problems*, Amer. J. Math. **130** (2008), no. 2, 485–498,
  DOI: `10.1353/ajm.2008.0016`.
- L. Caffarelli and S. Salsa, *A Geometric Approach to Free Boundary Problems*, Graduate Studies
  in Mathematics **68**, Amer. Math. Soc., 2005, DOI: `10.1090/gsm/068`.
- A. Petrosyan, H. Shahgholian, and N. Uraltseva, *Regularity of Free Boundaries in Obstacle-Type
  Problems*, Graduate Studies in Mathematics **136**, Amer. Math. Soc., 2012,
  DOI: `10.1090/gsm/136`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open TauCeti
open scoped _root_.ContDiff Convolution Distributions NNReal Topology

private lemma hasDerivAt_add_splitVec_zero {N : ℕ} (x : EuclideanSpace ℝ (Fin (N + 1))) :
    HasDerivAt (fun t : ℝ ↦ x + splitVec (0 : EuclideanSpace ℝ (Fin N)) t)
      (splitVec 0 1) 0 := by
  rw [show (fun t : ℝ ↦ x + splitVec (0 : EuclideanSpace ℝ (Fin N)) t) =
    fun t : ℝ ↦ x + t • splitVec (0 : EuclideanSpace ℝ (Fin N)) 1 from
    funext fun t ↦ by ext j; simp [← splitVec_smul]]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
    (splitVec (0 : EuclideanSpace ℝ (Fin N)) 1)).const_add x

private lemma norm_splitVec_zero_of_nonneg {N : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    ‖splitVec (0 : EuclideanSpace ℝ (Fin N)) t‖ = t := by
  have hsq := norm_splitVec_sq (0 : EuclideanSpace ℝ (Fin N)) t
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, ← sq_abs t] at hsq
  rw [(sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq, abs_of_nonneg ht]

private lemma real_measure_ball_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x : E) {r : ℝ} (hr : 0 < r) : 0 < volume.real (ball x r) :=
  ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

private lemma mul_caffarelliSilvestreOp_zero_eq {N : ℕ}
    (f φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (fun x ↦ f x * caffarelliSilvestreOp 0 φ x) = fun x ↦ f x * Δ φ x :=
  funext fun x ↦ by rw [caffarelliSilvestreOp_zero_eq_laplacian (hφ.of_le (by simp)).contDiffAt]

/-! ### 1. Half-Space `C¹` and `C^{1, 1/2}` Regularity Predicates -/

section HalfSpaceRegularity

variable {N : ℕ}

/-- A function `u : ℝ^{N+1} → ℝ` is `C¹` from the upper half-space on `K` if there exist an open
neighborhood `W` of `K ∩ {x_{N+1} ≥ 0}` and a `C¹` function `uExt` on `W` agreeing with `u` on
`W ∩ {x_{N+1} ≥ 0}`. -/
@[expose] def IsC1HalfSpaceOn (N : ℕ) (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin (N + 1)))) : Prop :=
  ∃ W : Set (EuclideanSpace ℝ (Fin (N + 1))), IsOpen W ∧
    (K ∩ {x | 0 ≤ verticalCoord x}) ⊆ W ∧
    ∃ uExt : EuclideanSpace ℝ (Fin (N + 1)) → ℝ,
      ContDiffOn ℝ 1 uExt W ∧ Set.EqOn u uExt (W ∩ {x | 0 ≤ verticalCoord x})

/-- A function `u : ℝ^{N+1} → ℝ` is `C^{1, 1/2}` from the upper half-space on `K` if there exist an
open neighborhood `W` of `K ∩ {x_{N+1} ≥ 0}` and a `C¹` function `uExt` on `W` agreeing with `u` on
`W ∩ {x_{N+1} ≥ 0}` whose Fréchet derivative is `1/2`-Hölder continuous on `W`. -/
@[expose] def IsC1HalfHolderHalfSpaceOn (N : ℕ) (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin (N + 1)))) : Prop :=
  ∃ W : Set (EuclideanSpace ℝ (Fin (N + 1))), IsOpen W ∧
    (K ∩ {x | 0 ≤ verticalCoord x}) ⊆ W ∧
    ∃ (uExt : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (C : ℝ≥0),
      ContDiffOn ℝ 1 uExt W ∧ Set.EqOn u uExt (W ∩ {x | 0 ≤ verticalCoord x}) ∧
      HolderOnWith C (1 / 2 : ℝ≥0) (fderiv ℝ uExt) W

theorem isC1HalfSpaceOn_def (N : ℕ) (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin (N + 1)))) : IsC1HalfSpaceOn N u K ↔
      ∃ W : Set (EuclideanSpace ℝ (Fin (N + 1))), IsOpen W ∧
        (K ∩ {x | 0 ≤ verticalCoord x}) ⊆ W ∧ ∃ uExt : EuclideanSpace ℝ (Fin (N + 1)) → ℝ,
          ContDiffOn ℝ 1 uExt W ∧ Set.EqOn u uExt (W ∩ {x | 0 ≤ verticalCoord x}) := Iff.rfl

theorem isC1HalfSpaceOn_iff (N : ℕ) (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin (N + 1)))) : IsC1HalfSpaceOn N u K ↔
      ∃ W : Set (EuclideanSpace ℝ (Fin (N + 1))), IsOpen W ∧
        (K ∩ {x | 0 ≤ verticalCoord x}) ⊆ W ∧ ∃ uExt : EuclideanSpace ℝ (Fin (N + 1)) → ℝ,
          ContDiffOn ℝ 1 uExt W ∧ Set.EqOn u uExt (W ∩ {x | 0 ≤ verticalCoord x}) := Iff.rfl

theorem isC1HalfHolderHalfSpaceOn_def (N : ℕ) (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin (N + 1)))) : IsC1HalfHolderHalfSpaceOn N u K ↔
      ∃ W : Set (EuclideanSpace ℝ (Fin (N + 1))), IsOpen W ∧
        (K ∩ {x | 0 ≤ verticalCoord x}) ⊆ W ∧
        ∃ (uExt : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (C : ℝ≥0), ContDiffOn ℝ 1 uExt W ∧
          Set.EqOn u uExt (W ∩ {x | 0 ≤ verticalCoord x}) ∧
          HolderOnWith C (1 / 2 : ℝ≥0) (fderiv ℝ uExt) W := Iff.rfl

theorem isC1HalfHolderHalfSpaceOn_iff (N : ℕ) (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin (N + 1)))) : IsC1HalfHolderHalfSpaceOn N u K ↔
      ∃ W : Set (EuclideanSpace ℝ (Fin (N + 1))), IsOpen W ∧
        (K ∩ {x | 0 ≤ verticalCoord x}) ⊆ W ∧
        ∃ (uExt : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (C : ℝ≥0), ContDiffOn ℝ 1 uExt W ∧
          Set.EqOn u uExt (W ∩ {x | 0 ≤ verticalCoord x}) ∧
          HolderOnWith C (1 / 2 : ℝ≥0) (fderiv ℝ uExt) W := Iff.rfl

/-- Half-space `C^{1, 1/2}` regularity implies half-space `C¹` regularity. -/
theorem IsC1HalfHolderHalfSpaceOn.isC1HalfSpaceOn
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {K : Set (EuclideanSpace ℝ (Fin (N + 1)))}
    (h : IsC1HalfHolderHalfSpaceOn N u K) : IsC1HalfSpaceOn N u K :=
  let ⟨W, hW, hKW, uExt, _, huExt, heq, _⟩ := h; ⟨W, hW, hKW, uExt, huExt, heq⟩

/-- Half-space `C¹` regularity is monotone under shrinking the target set `K`. -/
theorem IsC1HalfSpaceOn.mono {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin (N + 1)))}
    (h : IsC1HalfSpaceOn N u K₂) (hK : K₁ ⊆ K₂) : IsC1HalfSpaceOn N u K₁ :=
  let ⟨W, hW, hKW, uExt, huExt, heq⟩ := h
  ⟨W, hW, (inter_subset_inter_left _ hK).trans hKW, uExt, huExt, heq⟩

/-- Half-space `C^{1, 1/2}` regularity is monotone under shrinking the target set `K`. -/
theorem IsC1HalfHolderHalfSpaceOn.mono {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin (N + 1)))}
    (h : IsC1HalfHolderHalfSpaceOn N u K₂) (hK : K₁ ⊆ K₂) :
    IsC1HalfHolderHalfSpaceOn N u K₁ :=
  let ⟨W, hW, hKW, uExt, C, huExt, heq, hhold⟩ := h
  ⟨W, hW, (inter_subset_inter_left _ hK).trans hKW, uExt, C, huExt, heq, hhold⟩

/-- For an explicit `C¹` upper half-space extension `uExt` on `W` of `u`, at every point
`x ∈ K ∩ thinHyperplane N` the one-sided positive vertical derivative of `u` equals
`fderiv ℝ uExt x (splitVec 0 1)`. -/
theorem hasDerivWithinAt_of_contDiffOn_halfSpace
    {u uExt : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {K W : Set (EuclideanSpace ℝ (Fin (N + 1)))}
    (hW : IsOpen W) (hKW : (K ∩ {y | 0 ≤ verticalCoord y}) ⊆ W)
    (huExt : ContDiffOn ℝ 1 uExt W) (heq : Set.EqOn u uExt (W ∩ {y | 0 ≤ verticalCoord y}))
    {x : EuclideanSpace ℝ (Fin (N + 1))} (hx : x ∈ K ∩ thinHyperplane N) :
    HasDerivWithinAt (fun t : ℝ ↦ u (x + splitVec 0 t))
      (fderiv ℝ uExt x (splitVec 0 1)) (Set.Ici 0) 0 := by
  have hx0 : verticalCoord x = 0 := mem_thinHyperplane_iff.mp hx.2
  have hxW : x ∈ W := hKW ⟨hx.1, by simp [hx0]⟩
  have hf0 : HasFDerivAt uExt (fderiv ℝ uExt (x + splitVec 0 0)) (x + splitVec 0 0) := by
    simpa using ((huExt.contDiffAt (hW.mem_nhds hxW)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hd :
      HasDerivAt (fun t : ℝ ↦ uExt (x + splitVec 0 t)) (fderiv ℝ uExt x (splitVec 0 1)) 0 := by
    simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) (hasDerivAt_add_splitVec_zero x)
  have hcont : Continuous (fun t : ℝ ↦ x + splitVec (0 : EuclideanSpace ℝ (Fin N)) t) :=
    continuous_const.add (continuous_splitVec.comp (continuous_const.prodMk continuous_id))
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simpa using heq ⟨hxW, by simp [hx0]⟩)
  filter_upwards [nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds
    (by simpa using hW.mem_nhds hxW)), self_mem_nhdsWithin] with t htW ht0
  exact heq ⟨htW, by
    change 0 ≤ verticalCoord (x + splitVec 0 t)
    rw [verticalCoord_add, hx0, zero_add, verticalCoord_splitVec]; exact ht0⟩

/-- If `IsC1HalfSpaceOn N u K`, then there exist an open neighborhood `W` of `K ∩ {x_{N+1} ≥ 0}`
and a `C¹` extension `uExt` on `W` agreeing with `u` on `W ∩ {x_{N+1} ≥ 0}` such that at every
`x ∈ K ∩ thinHyperplane N`, the one-sided positive vertical derivative of `u` equals
`fderiv ℝ uExt x (splitVec 0 1)`. -/
theorem hasDerivWithinAt_of_isC1HalfSpaceOn
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {K : Set (EuclideanSpace ℝ (Fin (N + 1)))}
    (h : IsC1HalfSpaceOn N u K) :
    ∃ W : Set (EuclideanSpace ℝ (Fin (N + 1))), IsOpen W ∧
      (K ∩ {y | 0 ≤ verticalCoord y}) ⊆ W ∧
      ∃ uExt : EuclideanSpace ℝ (Fin (N + 1)) → ℝ,
        ContDiffOn ℝ 1 uExt W ∧ Set.EqOn u uExt (W ∩ {y | 0 ≤ verticalCoord y}) ∧
        ∀ x ∈ K ∩ thinHyperplane N,
          HasDerivWithinAt (fun t : ℝ ↦ u (x + splitVec 0 t))
            (fderiv ℝ uExt x (splitVec 0 1)) (Set.Ici 0) 0 :=
  let ⟨W, hW, hKW, uExt, huExt, heq⟩ := h
  ⟨W, hW, hKW, uExt, huExt, heq, fun _ hx ↦
    hasDerivWithinAt_of_contDiffOn_halfSpace hW hKW huExt heq hx⟩

/-- Pointwise existence of a one-sided positive vertical derivative along `K ∩ thinHyperplane N`
for any `IsC1HalfSpaceOn N u K` function. -/
theorem exists_hasDerivWithinAt_of_isC1HalfSpaceOn
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {K : Set (EuclideanSpace ℝ (Fin (N + 1)))}
    (h : IsC1HalfSpaceOn N u K) {x : EuclideanSpace ℝ (Fin (N + 1))}
    (hx : x ∈ K ∩ thinHyperplane N) :
    ∃ d : ℝ, HasDerivWithinAt (fun t : ℝ ↦ u (x + splitVec 0 t)) d (Set.Ici 0) 0 :=
  let ⟨_, _, _, uExt, _, _, hd⟩ := hasDerivWithinAt_of_isC1HalfSpaceOn h
  ⟨fderiv ℝ uExt x (splitVec 0 1), hd x hx⟩

end HalfSpaceRegularity

/-! ### 2. Classical Pointwise Thin Obstacle Solutions and Distributional Bridge -/

section ClassicalBridge

variable {N : ℕ}

/-- A classical pointwise solution of the zero-obstacle Signorini (`a = 0`) thin obstacle problem
on `U ⊆ ℝ^{N+1}`: `u` is continuous on `closure U`, vertically even on `U`, harmonic on
`U \ zeroCoincidenceSet u`, nonnegative on `U ∩ thinHyperplane N`, and possesses a nonpositive
one-sided positive vertical derivative at every point of `U ∩ thinHyperplane N`. -/
@[expose] def IsClassicalThinObstacleSol (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin (N + 1))))
    (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) : Prop :=
  ContinuousOn u (closure U) ∧ (∀ x ∈ U, u (reflectVertical x) = u x) ∧
    InnerProductSpace.HarmonicOnNhd u (U \ zeroCoincidenceSet u) ∧
    (∀ x ∈ U ∩ thinHyperplane N, 0 ≤ u x ∧
      ∃ d ≤ (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ u (x + splitVec 0 t)) d (Set.Ici 0) 0)

theorem isClassicalThinObstacleSol_def (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin (N + 1))))
    (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) : IsClassicalThinObstacleSol N U u ↔
      ContinuousOn u (closure U) ∧ (∀ x ∈ U, u (reflectVertical x) = u x) ∧
        InnerProductSpace.HarmonicOnNhd u (U \ zeroCoincidenceSet u) ∧
        (∀ x ∈ U ∩ thinHyperplane N, 0 ≤ u x ∧ ∃ d ≤ (0 : ℝ),
          HasDerivWithinAt (fun t : ℝ ↦ u (x + splitVec 0 t)) d (Set.Ici 0) 0) := Iff.rfl

theorem isClassicalThinObstacleSol_iff (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin (N + 1))))
    (u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) : IsClassicalThinObstacleSol N U u ↔
      ContinuousOn u (closure U) ∧ (∀ x ∈ U, u (reflectVertical x) = u x) ∧
        InnerProductSpace.HarmonicOnNhd u (U \ zeroCoincidenceSet u) ∧
        (∀ x ∈ U ∩ thinHyperplane N, 0 ≤ u x ∧ ∃ d ≤ (0 : ℝ),
          HasDerivWithinAt (fun t : ℝ ↦ u (x + splitVec 0 t)) d (Set.Ici 0) 0) := Iff.rfl

/-- Non-vacuity witness: every nonnegative constant function is a classical thin obstacle solution
on any set `U`. -/
@[simp] theorem isClassicalThinObstacleSol_const (N : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin (N + 1)))) {c : ℝ} (hc : 0 ≤ c) :
    IsClassicalThinObstacleSol N U (fun _ ↦ c) :=
  ⟨continuousOn_const, fun _ _ ↦ rfl, fun _ _ ↦ harmonicAt_const c,
    fun _ _ ↦ ⟨hc, 0, le_rfl, (hasDerivAt_const (0 : ℝ) c).hasDerivWithinAt⟩⟩

private lemma harmonicOnNhd_reflectVertical_ball
    {U : Set (EuclideanSpace ℝ (Fin (N + 1)))} (hU_sym : IsVerticallySymmetricSet U)
    {u h : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hu_even : ∀ z ∈ U, u (reflectVertical z) = u z)
    {x : EuclideanSpace ℝ (Fin (N + 1))} (hx : x ∈ thinHyperplane N)
    {s : ℝ} (hs : 0 < s) (hxsU : closedBall x s ⊆ U)
    (hh : HarmonicOnNhd h (ball x s)) (hhc : ContinuousOn h (closedBall x s))
    (hhu : EqOn h u (sphere x s)) : ∀ z ∈ closedBall x s, h (reflectVertical z) = h z := by
  let e := reflectVerticalLIE (N := N)
  have hex : e x = x := by
    change reflectVertical x = x; rw [reflectVertical_def, mem_thinHyperplane_iff.mp hx, neg_zero]
    exact thinEmbed_horizontalProj_of_mem_thinHyperplane hx
  have hh_comp : HarmonicOnNhd (h ∘ e) (ball x s) := by
    have h1 := (harmonicOnNhd_comp_linearIsometryEquiv_right_iff e).2 hh
    rwa [show e ⁻¹' ball x s = ball x s from ext fun z ↦ by
      rw [mem_preimage, mem_ball, mem_ball]; conv_lhs => rw [← hex, e.dist_map]] at h1
  refine eqOn_of_harmonicOnNhd_of_eqOn_frontier (isCompact_closedBall x s)
    (hhc.comp e.continuous.continuousOn fun z hz ↦ ?_)
    hhc (by rwa [interior_closedBall x hs.ne'])
    (by rwa [interior_closedBall x hs.ne']) fun z hz ↦ ?_
  · change e z ∈ closedBall x s
    rw [mem_closedBall, ← hex, e.dist_map]; exact mem_closedBall.mp hz
  · rw [frontier_closedBall x hs.ne'] at hz
    have hez : reflectVertical z ∈ sphere x s := by
      change e z ∈ sphere x s; rw [mem_sphere, ← hex, e.dist_map]; exact mem_sphere.mp hz
    rw [hhu hez, ← hu_even (reflectVertical z) (hU_sym z (hxsU (sphere_subset_closedBall hz))),
      reflectVertical_reflectVertical, hhu hz]

private lemma fderiv_harmonic_vertical_eq_zero
    {h : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {x x₀ : EuclideanSpace ℝ (Fin (N + 1))} {s : ℝ}
    (hh : HarmonicOnNhd h (ball x s)) (heven : ∀ z ∈ closedBall x s, h (reflectVertical z) = h z)
    (hx₀_ball : x₀ ∈ ball x s) (hx₀_thin : x₀ ∈ thinHyperplane N) :
    fderiv ℝ h x₀ (splitVec 0 1) = 0 := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp isOpen_ball x₀ hx₀_ball
  let φ : ℝ → ℝ := fun t ↦ h (x₀ + splitVec 0 t)
  have hf0 : HasFDerivAt h (fderiv ℝ h (x₀ + splitVec 0 0)) (x₀ + splitVec 0 0) := by
    simpa using ((hh x₀ hx₀_ball).1.differentiableAt (by norm_num)).hasFDerivAt
  have hφ : HasDerivAt φ (fderiv ℝ h x₀ (splitVec 0 1)) 0 := by
    simpa [φ, Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) (hasDerivAt_add_splitVec_zero x₀)
  have hex₀ : reflectVertical x₀ = x₀ := by
    rw [reflectVertical_def, mem_thinHyperplane_iff.mp hx₀_thin, neg_zero]
    exact thinEmbed_horizontalProj_of_mem_thinHyperplane hx₀_thin
  have hφ_neg : HasDerivAt (fun t ↦ φ (-t)) (-(fderiv ℝ h x₀ (splitVec 0 1))) 0 := by
    have hcomp := (neg_zero (G := ℝ) ▸ hφ).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa only [Function.comp_def, mul_neg_one] using hcomp
  have hev : (fun t ↦ φ (-t)) =ᶠ[𝓝 (0 : ℝ)] φ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀_pos] with t ht
    have hnorm_t : ‖splitVec (0 : EuclideanSpace ℝ (Fin N)) t‖ = |t| :=
      (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by
        rw [norm_splitVec_sq, norm_zero, zero_pow two_ne_zero, zero_add, sq_abs])
    have hmem : x₀ + splitVec (0 : EuclideanSpace ℝ (Fin N)) t ∈ ball x s :=
      hr₀_sub (mem_ball_iff_norm.mpr (by
        rw [add_sub_cancel_left, hnorm_t]; exact mem_ball_zero_iff.mp ht))
    dsimp [φ]
    conv_lhs => rw [← hex₀, ← reflectVertical_splitVec 0 t, ← reflectVertical_add]
    exact heven _ (ball_subset_closedBall hmem)
  linarith [hφ.unique (hφ_neg.congr_of_eventuallyEq hev.symm)]

private lemma laplacian_clm_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] ℝ) (x : E) : Δ (L : E → ℝ) x = 0 := by
  have h2 : fderiv ℝ (fderiv ℝ (L : E → ℝ)) x = 0 := by
    rw [show fderiv ℝ (L : E → ℝ) = fun _ ↦ L from funext fun y ↦ L.hasFDerivAt.fderiv]; simp
  rw [laplacian_eq_traceL, h2, map_zero]

private lemma laplacian_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (c x : E) :
    Δ (fun z : E ↦ ‖z - c‖ ^ 2) x = 2 * (Module.finrank ℝ E : ℝ) := by
  have h := congrFun (laplacian_comp_add_right (fun y : E ↦ ‖y‖ ^ 2) (-c)) x
  rw [laplacian_norm_sq] at h; simpa only [← sub_eq_add_neg] using h

private lemma laplacian_eq_of_eventuallyEq_nhds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (h : f =ᶠ[𝓝 x] g) :
    Δ f x = Δ g x := by
  have h0 : Δ (f - g) x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
    (notMem_tsupport_iff_eventuallyEq.mpr (h.mono fun y hy ↦ sub_eq_zero.mpr hy))
      (tsupport_laplacian_subset (f - g) hm)
  rw [hf.laplacian_sub hg] at h0; exact sub_eq_zero.mp h0

private lemma harmonic_ball_le_of_isClassicalThinObstacleSol
    {U : Set (EuclideanSpace ℝ (Fin (N + 1)))} (hU_sym : IsVerticallySymmetricSet U)
    {u h : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hu : IsClassicalThinObstacleSol N U u)
    {x : EuclideanSpace ℝ (Fin (N + 1))} (hx : x ∈ U ∩ thinHyperplane N)
    {s : ℝ} (hs : 0 < s) (hxsU : closedBall x s ⊆ U)
    (hh : HarmonicOnNhd h (ball x s)) (hhc : ContinuousOn h (closedBall x s))
    (hhu : EqOn h u (sphere x s)) : ∀ z ∈ closedBall x s, h z ≤ u z := by
  by_contra hall; push Not at hall; obtain ⟨y, hy_cb, hy_lt⟩ := hall
  let m : ℝ := h y - u y; have hm_pos : 0 < m := sub_pos.mpr hy_lt
  let ε : ℝ := m / (2 * (s ^ 2 + 1)); have hε_pos : 0 < ε := div_pos hm_pos (by positivity)
  let q : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
    fun z ↦ s ^ 2 - (1 / 2 : ℝ) * ‖z - x‖ ^ 2 - (s / 4) * |verticalCoord z|
  let f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun z ↦ u z - h z + ε * q z
  have hf_cont : ContinuousOn f (closedBall x s) :=
    ((hu.1.mono (hxsU.trans subset_closure)).sub hhc).add
      (continuous_const.mul ((continuous_const.sub (continuous_const.mul
        ((continuous_id.sub continuous_const).norm.pow 2))).sub
        (continuous_const.mul continuous_verticalCoord.abs))).continuousOn
  obtain ⟨x₀, hx₀_cb, hx₀_min⟩ :=
    (isCompact_closedBall x s).exists_isMinOn ⟨x, mem_closedBall_self hs.le⟩ hf_cont
  have hfy_neg : f y < 0 := by
    have hqy_le : q y ≤ s ^ 2 := by
      have h1 : 0 ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by positivity
      have h2 : 0 ≤ (s / 4) * |verticalCoord y| := by positivity
      dsimp [q]; linarith
    have hεs : ε * s ^ 2 < m / 2 := by
      rw [show ε * s ^ 2 = m * s ^ 2 / (2 * (s ^ 2 + 1)) by ring,
        div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
    have hεq := mul_le_mul_of_nonneg_left hqy_le hε_pos.le; dsimp [f, m] at *; nlinarith
  have hsphere_pos : ∀ z ∈ sphere x s, 0 < f z := fun z hz ↦ by
    have hzn : ‖z - x‖ = s := mem_sphere_iff_norm.mp hz
    have hzv : |verticalCoord z| ≤ s := by
      have h1 := abs_verticalCoord_le_norm (z - x)
      rw [verticalCoord_sub, mem_thinHyperplane_iff.mp hx.2, sub_zero, hzn] at h1; exact h1
    have hqz : s ^ 2 / 4 ≤ q z := by
      have h1 : (s / 4) * |verticalCoord z| ≤ s ^ 2 / 4 := by
        nlinarith [mul_le_mul_of_nonneg_left hzv (by positivity : 0 ≤ s / 4)]
      dsimp [q]; rw [hzn]; linarith
    dsimp [f]; rw [hhu hz, sub_self, zero_add]
    exact mul_pos hε_pos ((div_pos (sq_pos_of_pos hs) (by norm_num)).trans_le hqz)
  have hx₀_ball : x₀ ∈ ball x s := by
    rw [← Metric.closedBall_sdiff_sphere]
    refine ⟨hx₀_cb, fun hx₀_sph ↦ ?_⟩
    have h1 : f x₀ ≤ f y := hx₀_min hy_cb
    have h2 : 0 < f x₀ := hsphere_pos x₀ hx₀_sph
    linarith
  by_cases hx₀_v : verticalCoord x₀ = 0
  · have hx₀_thin : x₀ ∈ thinHyperplane N := mem_thinHyperplane_iff.mpr hx₀_v
    obtain ⟨d, hd_le, hu_deriv⟩ :=
      (hu.2.2.2 x₀ ⟨hxsU (ball_subset_closedBall hx₀_ball), hx₀_thin⟩).2
    have heven := harmonicOnNhd_reflectVertical_ball hU_sym hu.2.1 hx.2 hs hxsU hh hhc hhu
    have hh_deriv : HasDerivWithinAt (fun t : ℝ ↦ h (x₀ + splitVec 0 t)) 0 (Set.Ici 0) 0 := by
      have hf0 : HasFDerivAt h (fderiv ℝ h (x₀ + splitVec 0 0)) (x₀ + splitVec 0 0) := by
        simpa using ((hh x₀ hx₀_ball).1.differentiableAt (by norm_num)).hasFDerivAt
      have hd := hf0.comp_hasDerivAt (0 : ℝ) (hasDerivAt_add_splitVec_zero x₀)
      rw [show (x₀ + splitVec (0 : EuclideanSpace ℝ (Fin N)) 0) = x₀ by simp,
        fderiv_harmonic_vertical_eq_zero hh heven hx₀_ball hx₀_thin] at hd
      have hd' : HasDerivAt (fun t : ℝ ↦ h (x₀ + splitVec 0 t)) 0 0 := by
        simpa [Function.comp_def] using hd
      exact hd'.hasDerivWithinAt
    have hq_deriv :
        HasDerivWithinAt (fun t : ℝ ↦ q (x₀ + splitVec 0 t)) (-s / 4) (Set.Ici 0) 0 := by
      let q_poly : ℝ → ℝ := fun t ↦ s ^ 2 - (1 / 2 : ℝ) * (‖x₀ - x‖ ^ 2 + t ^ 2) - (s / 4) * t
      have hqp : HasDerivAt q_poly (-s / 4) 0 := by
        convert (((hasDerivAt_pow 2 (0 : ℝ)).const_add (‖x₀ - x‖ ^ 2)).const_mul
          (1 / 2 : ℝ) |>.const_sub (s ^ 2)).sub ((hasDerivAt_id (0 : ℝ)).const_mul (s / 4)) using 1
        · ext t; dsimp [q_poly]
        · ring
      refine hqp.hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
      all_goals
        have hsub : ∀ τ : ℝ, x₀ + splitVec (0 : EuclideanSpace ℝ (Fin N)) τ - x =
            splitVec (horizontalProj x₀ - horizontalProj x) τ := fun τ ↦ by
          rw [← splitVec_horizontalProj_verticalCoord x₀, ← splitVec_horizontalProj_verticalCoord x,
            hx₀_v, mem_thinHyperplane_iff.mp hx.2, ← splitVec_add, ← splitVec_sub]; simp
        have hsq1 : ∀ τ : ℝ,
            ‖x₀ + splitVec (0 : EuclideanSpace ℝ (Fin N)) τ - x‖ ^ 2 = ‖x₀ - x‖ ^ 2 + τ ^ 2 :=
          fun τ ↦ by
            have h0 := hsub 0; simp only [splitVec_zero, add_zero] at h0
            rw [hsub τ, h0, norm_splitVec_sq, norm_splitVec_sq]; ring
      · have hv : |verticalCoord (x₀ + splitVec (0 : EuclideanSpace ℝ (Fin N)) t)| = t := by
          rw [verticalCoord_add, hx₀_v, zero_add, verticalCoord_splitVec, abs_of_nonneg ht]
        change s ^ 2 - (1 / 2 : ℝ) * ‖x₀ + splitVec (0 : EuclideanSpace ℝ (Fin N)) t - x‖ ^ 2 -
          (s / 4) * |verticalCoord (x₀ + splitVec (0 : EuclideanSpace ℝ (Fin N)) t)| = q_poly t
        rw [hsq1 t, hv]
      · simp [q, q_poly, hx₀_v]
    have hf_deriv : HasDerivWithinAt (fun t : ℝ ↦ f (x₀ + splitVec 0 t))
        (d - 0 - ε * (s / 4)) (Set.Ici 0) 0 := by
      convert (hu_deriv.sub hh_deriv).add (hq_deriv.const_mul ε) using 1; ring
    have hf_neg : d - 0 - ε * (s / 4) < 0 := by nlinarith
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp isOpen_ball x₀ hx₀_ball
    have hsl_seq := (hasDerivWithinAt_iff_tendsto_slope.mp hf_deriv).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Set.Ici (0 : ℝ) \ {0}) _
        ((tendsto_const_nhds (x := r₁ / 2)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
        (Eventually.of_forall fun n : ℕ ↦
          ⟨Set.mem_Ici.mpr (by positivity),
            (by positivity : (0 : ℝ) < (r₁ / 2) / ((n : ℝ) + 1)).ne'⟩))
    have hsl_nn : ∀ᶠ n : ℕ in atTop,
        0 ≤ slope (fun t : ℝ ↦ f (x₀ + splitVec 0 t)) 0 ((r₁ / 2) / ((n : ℝ) + 1)) :=
      Eventually.of_forall fun n ↦ by
        set t := (r₁ / 2) / ((n : ℝ) + 1)
        have ht_pos : 0 < t := div_pos (half_pos hr₁_pos) (by positivity)
        have ht_lt : t < r₁ := (div_le_self (half_pos hr₁_pos).le
          (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_lt (half_lt_self hr₁_pos)
        have hz_cb : x₀ + splitVec 0 t ∈ closedBall x s :=
          ball_subset_closedBall (hr₁_sub (mem_ball_iff_norm.mpr
            (by simpa [norm_splitVec_zero_of_nonneg ht_pos.le] using ht_lt)))
        rw [slope_def_field, sub_zero, splitVec_zero, add_zero]
        exact div_nonneg (sub_nonneg.mpr (hx₀_min hz_cb)) ht_pos.le
    linarith [ge_of_tendsto hsl_seq hsl_nn]
  · have huh_harm : HarmonicAt (u - h) x₀ :=
      (hu.2.2.1 x₀ ⟨hxsU (ball_subset_closedBall hx₀_ball), fun hzc ↦ hx₀_v hzc.2⟩).sub
        (hh x₀ hx₀_ball)
    have hnorm_cd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦ ‖z - x‖ ^ 2) x₀ :=
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
    let L₀ : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)
    let L : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ := if verticalCoord x₀ < 0 then -L₀ else L₀
    have hev : (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦ |verticalCoord z|) =ᶠ[𝓝 x₀]
        (L : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) := by
      rcases lt_or_gt_of_ne hx₀_v with hneg | hpos
      · simp only [L, hneg, ite_true]
        exact (continuous_verticalCoord.tendsto x₀).eventually (gt_mem_nhds hneg)
          |>.mono fun _ hz ↦ abs_of_neg hz
      · simp only [L, not_lt.mpr hpos.le, ite_false]
        exact (continuous_verticalCoord.tendsto x₀).eventually (lt_mem_nhds hpos)
          |>.mono fun _ hz ↦ abs_of_pos hz
    have habs_cd :
        ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦ |verticalCoord z|) x₀ :=
      L.contDiff.contDiffAt.congr_of_eventuallyEq hev
    have h1_cd :
        ContDiffAt ℝ 2 ((1 / 2 : ℝ) • fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦ ‖z - x‖ ^ 2) x₀ :=
      hnorm_cd.const_smul (1 / 2 : ℝ)
    have hq1_cd : ContDiffAt ℝ 2 ((fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ s ^ 2) -
        ((1 / 2 : ℝ) • fun z ↦ ‖z - x‖ ^ 2)) x₀ :=
      (contDiffAt_const (c := s ^ 2)).sub h1_cd
    have hq2_cd : ContDiffAt ℝ 2
        ((s / 4) • fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦ |verticalCoord z|) x₀ :=
      habs_cd.const_smul (s / 4)
    have hq_eq : q = ((fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ s ^ 2) -
        ((1 / 2 : ℝ) • fun z ↦ ‖z - x‖ ^ 2)) -
        ((s / 4) • fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦ |verticalCoord z|) :=
      funext fun z ↦ by simp [q, smul_eq_mul]
    have hq_cd : ContDiffAt ℝ 2 q x₀ := hq_eq ▸ (hq1_cd.sub hq2_cd)
    have hq_lap : Δ q x₀ = -((N : ℝ) + 1) := by
      have h1 :
          Δ ((1 / 2 : ℝ) • fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦ ‖z - x‖ ^ 2) x₀ =
            (N : ℝ) + 1 := by
        have hsm := laplacian_smul (1 / 2 : ℝ) hnorm_cd
        rw [laplacian_norm_sub_sq x x₀, finrank_euclideanSpace_fin] at hsm
        rw [hsm]; simp only [smul_eq_mul]; push_cast; ring
      have h2 :
          Δ ((s / 4) • fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦ |verticalCoord z|) x₀ = 0 := by
        have hsm := laplacian_smul (s / 4) habs_cd
        rw [(laplacian_eq_of_eventuallyEq_nhds habs_cd L.contDiff.contDiffAt hev).trans
          (laplacian_clm_eq_zero L x₀), smul_zero] at hsm; exact hsm
      rw [hq_eq, hq1_cd.laplacian_sub hq2_cd,
        (contDiffAt_const (c := s ^ 2)).laplacian_sub h1_cd,
        laplacian_const, Pi.zero_apply, h1, h2]; ring
    have hf_eq : f = (u - h) + ε • q := funext fun z ↦ by simp [f, smul_eq_mul]
    have hεq_cd : ContDiffAt ℝ 2 (ε • q) x₀ := hq_cd.const_smul ε
    have hf_lap : Δ f x₀ < 0 := by
      have hsm := laplacian_smul ε hq_cd; rw [hq_lap, smul_eq_mul] at hsm
      have hadd := huh_harm.1.laplacian_add hεq_cd
      rw [hf_eq, hadd, huh_harm.2.self_of_nhds, Pi.zero_apply, zero_add, hsm]
      nlinarith
    exact not_isLocalMin_of_laplacian_neg (hf_eq ▸ huh_harm.1.add hεq_cd)
      hf_lap (hx₀_min.isLocalMin (closedBall_mem_nhds_of_mem hx₀_ball))

private lemma integral_toSphere_harmonic_ball_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {h u : E → ℝ} {x : E} {s : ℝ} (hs : 0 < s)
    (hh : HarmonicOnNhd h (ball x s)) (hhc : ContinuousOn h (closedBall x s))
    (hhu : EqOn h u (sphere x s)) :
    ∫ θ : sphere (0 : E) 1, u (x + s • (θ : E)) ∂(volume : Measure E).toSphere =
      (volume : Measure E).toSphere.real univ * h x := by
  rw [← integral_congr_ae (ae_of_all _ fun θ ↦ hhu (by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ,
      mul_one, Real.norm_of_nonneg hs.le]))]
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2) * s
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp [t]; positivity
  have ht_lt : ∀ n, t n < s := fun n ↦ by
    have hdiv : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by linarith)
    dsimp [t]; nlinarith
  have ht_tend : Tendsto t atTop (𝓝 s) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      rw [show (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
        fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) from funext fun n ↦ by field_simp; ring]
      simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    simpa [t] using h1.mul_const s
  obtain ⟨C, hC⟩ := (isCompact_closedBall x s).exists_bound_of_continuousOn hhc
  have hmem :
      ∀ r : ℝ, 0 ≤ r → r ≤ s → ∀ θ : sphere (0 : E) 1, x + r • (θ : E) ∈ closedBall x s :=
    fun r hr0 hrs θ ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0]; exact hrs
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (F := fun n (θ : sphere (0 : E) 1) ↦ h (x + t n • (θ : E))) (bound := fun _ ↦ C)
    (fun n ↦ (hhc.comp_continuous (continuous_const.add
      (continuous_const.smul continuous_subtype_val))
      (hmem (t n) (ht_pos n).le (ht_lt n).le)).aestronglyMeasurable) (integrable_const C)
    (fun n ↦ ae_of_all _ fun θ ↦ hC _ (hmem (t n) (ht_pos n).le (ht_lt n).le θ))
    (ae_of_all _ fun θ ↦ ((hhc.comp ((continuous_const.add
      (continuous_id.smul continuous_const)).continuousOn (s := Icc (0 : ℝ) s))
      fun r hr ↦ hmem r hr.1 hr.2 θ).continuousWithinAt ⟨hs.le, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Icc (0 : ℝ) s) _ ht_tend
        (Eventually.of_forall fun n ↦ ⟨(ht_pos n).le, (ht_lt n).le⟩)))) ?_
  have hs_eq : ∀ n : ℕ,
      ∫ θ : sphere (0 : E) 1, h (x + t n • (θ : E)) ∂(volume : Measure E).toSphere =
        (volume : Measure E).toSphere.real univ * h x := fun n ↦ by
    simpa [smul_eq_mul] using
      (hh.mono (closedBall_subset_ball (ht_lt n))).integral_toSphere_eq
        (μ := (volume : Measure E)) (ht_pos n).le
  simp_rw [hs_eq]
  exact tendsto_const_nhds

private lemma setAverage_ball_le_of_sphere_le
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (N + 1))} {r : ℝ}
    (hr : 0 < r) (hu_cont : ContinuousOn u (closedBall x r))
    (hsph : ∀ s ∈ Ioo 0 r,
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1,
          u (x + s • (θ : EuclideanSpace ℝ (Fin (N + 1))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (N + 1)))).toSphere ≤
        (volume : Measure (EuclideanSpace ℝ (Fin (N + 1)))).toSphere.real univ * u x) :
    ⨍ y in ball x r, u y ≤ u x := by
  let E := EuclideanSpace ℝ (Fin (N + 1))
  have hu_shift_cont : ContinuousOn (fun z : E ↦ u (x + z)) (closedBall (0 : E) r) :=
    hu_cont.comp (continuous_const.add continuous_id).continuousOn fun z hz ↦ by
      simpa [mem_closedBall, dist_eq_norm] using hz
  have hshift : ∫ y in ball x r, u y = ∫ z in ball (0 : E) r, u (x + z) := by
    rw [← show (fun z : E ↦ x + z) ⁻¹' ball x r = ball (0 : E) r from
      ext fun z ↦ by simp [dist_eq_norm]]
    exact ((measurePreserving_add_left volume x).setIntegral_preimage_emb
      (measurableEmbedding_addLeft x) u (ball x r)).symm
  have hpolar := setIntegral_ball_zero_eq_integral_Ioo (μ := volume)
    ((hu_shift_cont.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall)
  have hvol := integral_Ioo_pow_mul_toSphere_real_univ (E := E) (μ := volume) (R := r)
  dsimp only [E] at hpolar hvol
  simp only [finrank_euclideanSpace_fin, add_tsub_cancel_right, smul_eq_mul] at hpolar hvol
  have hmono := setIntegral_mono_on ((((continuous_pow N).continuousOn.mul
    (hu_shift_cont.integral_toSphere_smul (μ := volume))).integrableOn_compact
    (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self)
    (((continuous_pow N).continuousOn.mul (continuousOn_const (c :=
      (volume : Measure E).toSphere.real univ * u x))).integrableOn_compact
      (μ := volume) isCompact_Icc |>.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
    fun s hs ↦ mul_le_mul_of_nonneg_left (hsph s hs) (pow_nonneg hs.1.le N)
  dsimp only [Pi.mul_apply] at hmono
  rw [integral_mul_const, ← mul_assoc, hvol, ← Measure.addHaar_real_ball_center volume x r] at hmono
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ (real_measure_ball_pos x hr)]
  linarith [hshift, hpolar, hmono]

private lemma integral_toSphere_le_of_harmonic_le
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (N + 1))} {s : ℝ}
    (hs : 0 < s) (hu_cont : ContinuousOn u (closedBall x s))
    (hle : ∀ h : EuclideanSpace ℝ (Fin (N + 1)) → ℝ, HarmonicOnNhd h (ball x s) →
      ContinuousOn h (closedBall x s) → EqOn h u (sphere x s) → h x ≤ u x) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1,
        u (x + s • (θ : EuclideanSpace ℝ (Fin (N + 1))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (N + 1)))).toSphere ≤
      (volume : Measure (EuclideanSpace ℝ (Fin (N + 1)))).toSphere.real univ * u x := by
  obtain ⟨h, hh, hhc, hhu⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (hu_cont.mono sphere_subset_closedBall)
  rw [integral_toSphere_harmonic_ball_eq hs hh hhc hhu]
  exact mul_le_mul_of_nonneg_left (hle h hh hhc hhu) measureReal_nonneg

private lemma setAverage_ball_le_of_isClassicalThinObstacleSol
    {U : Set (EuclideanSpace ℝ (Fin (N + 1)))} (hU_open : IsOpen U)
    (hU_sym : IsVerticallySymmetricSet U)
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hu : IsClassicalThinObstacleSol N U u) :
    ∀ x ∈ U, ∀ r > 0, closedBall x r ⊆ U → ⨍ y in ball x r, u y ≤ u x := by
  have hsub : SubharmonicOn (-u) U := by
    refine ⟨(hu.1.mono subset_closure).neg, fun x hxU ↦ ?_⟩
    by_cases hxv : verticalCoord x = 0
    · obtain ⟨ε, hε_pos, hεU⟩ := nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds hxU)
      refine Eventually.frequently ?_; filter_upwards [Ioo_mem_nhdsGT hε_pos] with r hr
      have hrU : closedBall x r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans hεU
      have havg : ⨍ y in ball x r, u y ≤ u x :=
        setAverage_ball_le_of_sphere_le hr.1 (hu.1.mono (hrU.trans subset_closure)) fun s hs ↦
          integral_toSphere_le_of_harmonic_le hs.1
            (hu.1.mono (((closedBall_subset_closedBall hs.2.le).trans hrU).trans subset_closure))
            fun h hh hhc hhu ↦ harmonic_ball_le_of_isClassicalThinObstacleSol hU_sym hu
              ⟨hxU, mem_thinHyperplane_iff.mpr hxv⟩ hs.1
              ((closedBall_subset_closedBall hs.2.le).trans hrU) hh hhc hhu x
              (mem_closedBall_self hs.1.le)
      simpa [average_neg] using havg
    · obtain ⟨ε, hε_pos, hεU⟩ := nhds_basis_closedBall.mem_iff.mp
        ((hU_open.sdiff isClosed_thinHyperplane).mem_nhds ⟨hxU, hxv⟩)
      refine Eventually.frequently ?_; filter_upwards [Ioo_mem_nhdsGT hε_pos] with r hr
      have hh_ball : HarmonicOnNhd u (closedBall x r) :=
        hu.2.2.1.mono (t := closedBall x r) fun z hz ↦
          ⟨(hεU ((closedBall_subset_closedBall hr.2.le) hz)).1,
            fun hzc ↦ (hεU ((closedBall_subset_closedBall hr.2.le) hz)).2 hzc.2⟩
      simp [hh_ball.setAverage_ball_eq (μ := volume) hr.1]
  intro x _hxU r hr hxrU
  refine setAverage_ball_le_of_sphere_le hr (hu.1.mono (hxrU.trans subset_closure)) fun s hs ↦ ?_
  have hsU : closedBall x s ⊆ U := (closedBall_subset_closedBall hs.2.le).trans hxrU
  refine integral_toSphere_le_of_harmonic_le hs.1 (hu.1.mono (hsU.trans subset_closure))
    fun h hh hhc hhu ↦ ?_
  have hle_ball := (hsub.mono (ball_subset_closedBall.trans hsU)).le_of_le_sphere
    (hu.1.mono (hsU.trans subset_closure)).neg hh.neg hhc.neg fun z hz ↦ by simp [hhu hz]
  simpa using hle_ball x (mem_closedBall_self hs.1.le)

private lemma integral_mul_laplacian_eq_of_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) :
    ∫ x, f x * Δ g x ∂μ = ∫ x, Δ f x * g x ∂μ := by
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) := ⟨g, hg, hgs, Set.subset_univ _⟩
  have hcoe : (ψ : E → ℝ) = g := rfl
  have h := hf.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := μ) ψ
  rw [hcoe] at h
  simp_rw [smul_eq_mul] at h
  simp_rw [mul_comm (Δ g _) (f _), mul_comm (g _) (Δ f _)] at h
  exact h

private lemma measurable_indicator_of_continuousOn_open
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {U : Set E} (hU : IsOpen U) {u : E → ℝ} (hu : ContinuousOn u U) :
    Measurable (U.indicator u) := by
  refine measurable_of_isOpen fun s hs ↦ ?_
  rw [show U.indicator u ⁻¹' s = (U ∩ u ⁻¹' s) ∪ (Uᶜ ∩ {_x : E | (0 : ℝ) ∈ s}) from
    ext fun _x ↦ by by_cases hx : _x ∈ U <;> simp [hx]]
  refine (hu.isOpen_inter_preimage hU hs).measurableSet.union ?_
  by_cases h0 : (0 : ℝ) ∈ s <;> simp [h0, hU.isClosed_compl.measurableSet]

private lemma integrable_mul_laplacian_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
    {U V : Set E} (hU : IsOpen U) (hVU : V ⊆ U) {u φ : E → ℝ}
    (hu : ContinuousOn u U) {M : ℝ} (hM : ∀ x ∈ U, ‖u x‖ ≤ M)
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ V) :
    Integrable (fun x ↦ u x * Δ φ x) volume := by
  have hΔ_cont : Continuous (Δ φ) := (hφ_cd.of_le (by simp)).continuous_laplacian
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · by_cases h0 : ∃ x, Δ φ x ≠ 0
    · obtain ⟨x, hx⟩ := h0
      exact False.elim (hVU (hφ_sub (tsupport_laplacian_subset φ (subset_tsupport _ hx))))
    · push Not at h0; rw [show (fun x ↦ u x * Δ φ x) = 0 from funext fun x ↦ by simp [h0 x]]
      exact integrable_zero E ℝ volume
  · have hM_nn : 0 ≤ M := (norm_nonneg (u x₀)).trans (hM x₀ hx₀)
    have hΔ_int : Integrable (fun x ↦ M * ‖Δ φ x‖) volume :=
      (hΔ_cont.norm.const_mul M).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hφ_supp.laplacian.isCompact fun x hx ↦
          subset_tsupport (Δ φ) fun h0 ↦ hx (by simp [h0]))
    rw [show (fun x ↦ u x * Δ φ x) = fun x ↦ U.indicator u x * Δ φ x from funext fun x ↦ by
      by_cases hx : x ∈ U <;> [simp [hx]; simp [image_eq_zero_of_notMem_tsupport
        (fun hm ↦ hx (hVU (hφ_sub (tsupport_laplacian_subset φ hm))))]]]
    refine hΔ_int.mono' ((measurable_indicator_of_continuousOn_open hU hu).aestronglyMeasurable.mul
      hΔ_cont.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hx : x ∈ U <;> [simpa [hx] using hM x hx; simpa [hx] using hM_nn]

private lemma laplacian_nonpos_of_setAverage_ball_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x : E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (havg : ∀ r ∈ Ioo 0 r₀, ⨍ w in ball x r, f w ≤ f x) : Δ f x ≤ 0 := by
  by_contra hpos; push Not at hpos
  let d : ℝ := Module.finrank ℝ E; have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  let η : ℝ := Δ f x / (4 * d); have hη_pos : 0 < η := div_pos hpos (by positivity)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.continuousAt_iff.mp (hf.continuous_laplacian.continuousAt (x := x))
      (2 * η * d) (by positivity)
  let r : ℝ := min (r₀ / 2) (r₁ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (half_pos hr₁_pos)
  let v : E → ℝ := fun w ↦ f w - η * ‖w - x‖ ^ 2
  have hv_eq : v = f - η • fun z : E ↦ ‖z - x‖ ^ 2 :=
    funext fun z ↦ by simp [v, smul_eq_mul]
  have hv_cd : ContDiff ℝ 2 v :=
    hf.sub (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))
  have hsub := mul_le_setIntegral_ball_of_laplacian_nonneg (μ := volume) (x₀ := x) (R := r)
    hv_cd.contDiffOn hv_cd.continuous.continuousOn fun w hw ↦ by
      have hd_w := hr₁ ((mem_ball.mp hw).trans ((min_le_right _ _).trans_lt (half_lt_self hr₁_pos)))
      rw [Real.dist_eq, abs_lt] at hd_w
      have hnorm_cd : ContDiffAt ℝ 2 (fun z : E ↦ ‖z - x‖ ^ 2) w :=
        ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
      have hη_cd : ContDiffAt ℝ 2 (η • fun z : E ↦ ‖z - x‖ ^ 2) w := hnorm_cd.const_smul η
      rw [hv_eq, hf.contDiffAt.laplacian_sub hη_cd,
        laplacian_smul _ hnorm_cd, laplacian_norm_sub_sq x w, smul_eq_mul]
      have hd_ne : d ≠ 0 := hd_pos.ne'
      have h2ηd : 2 * η * d = Δ f x / 2 := by dsimp [η]; field_simp; ring
      have hη2d : η * (2 * d) = Δ f x / 2 := by dsimp [η]; field_simp; ring
      change 0 ≤ Δ f w - η * (2 * d)
      linarith [hη2d]
  have hint_q : IntegrableOn (fun w : E ↦ ‖w - x‖ ^ 2) (ball x r) volume :=
    (((continuous_id.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  rw [integral_sub ((hf.continuous.continuousOn.integrableOn_compact
    (isCompact_closedBall x r)).mono_set ball_subset_closedBall) (hint_q.const_mul η),
    integral_const_mul, show v x = f x by simp [v]] at hsub
  have hq_pos : 0 < ∫ w in ball x r, ‖w - x‖ ^ 2 := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun w ↦ sq_nonneg ‖w - x‖) hint_q]
    refine lt_of_lt_of_le ?_ (measure_mono (s := ball x r \ {x})
      (t := Function.support fun w : E ↦ ‖w - x‖ ^ 2)
      fun w ⟨_, hwx⟩ ↦ Function.mem_support.mpr (pow_ne_zero 2
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Set.mem_singleton_iff.not.mp hwx)))))
    rw [Measure.restrict_apply' measurableSet_ball, inter_eq_self_of_subset_left sdiff_subset,
      measure_sdiff_null (measure_singleton x)]
    exact measure_ball_pos volume x hr_pos
  have havg_r := havg r ⟨hr_pos, (min_le_left _ _).trans_lt (half_lt_self hr₀)⟩
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ (real_measure_ball_pos x hr_pos)] at havg_r
  nlinarith

/-- **Unconditional bridge from classical pointwise solutions to localized distributional
solutions (under standard Lean axioms)**: for any `N : ℕ`, any bounded open vertically
symmetric set `U ⊆ ℝ^{N+1}`, and any `u` satisfying `IsClassicalThinObstacleSol N U u`,
`u` solves `SolvesLocalizedThinObstacle 0 U 0 u`. -/
theorem solvesLocalizedThinObstacle_of_isClassicalThinObstacleSol {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (N + 1)))} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hU_sym : IsVerticallySymmetricSet U)
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hu : IsClassicalThinObstacleSol N U u) :
    SolvesLocalizedThinObstacle 0 U 0 u := by
  let E := EuclideanSpace ℝ (Fin (N + 1))
  have hV_open : IsOpen (U \ zeroCoincidenceSet u) := by
    rw [zeroCoincidenceSet_def]
    exact isOpen_sdiff_thinCoincidenceSet hU_open continuousOn_const (hu.1.mono subset_closure)
  obtain ⟨M₀, hM₀⟩ := hU_bdd.isCompact_closure.exists_bound_of_continuousOn hu.1
  let M : ℝ := max M₀ 0
  have hM_U : ∀ x ∈ U, ‖u x‖ ≤ M := fun x hx ↦ (hM₀ x (subset_closure hx)).trans (le_max_left _ _)
  have hM_nn : 0 ≤ M := le_max_right _ _
  refine ⟨⟨hu.1, fun x hx ↦ (hu.2.2.2 x hx).1, hu.2.1, fun φ hφ hφ_nn ↦ ?_⟩, ?_⟩
  · rw [mul_caffarelliSilvestreOp_zero_eq u φ hφ.1]
    refine ⟨integrable_mul_laplacian_of_continuousOn hU_open subset_rfl
      (hu.1.mono subset_closure) hM_U hφ.1 hφ.2.1 hφ.2.2.1, ?_⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hφ.2.1.isCompact.exists_cthickening_subset_open hU_open hφ.2.2.1
    let u₀ : E → ℝ := U.indicator u
    have hu₀_meas : Measurable u₀ :=
      measurable_indicator_of_continuousOn_open hU_open (hu.1.mono subset_closure)
    have hu₀_bdd : ∀ x, ‖u₀ x‖ ≤ M := fun x ↦ by
      by_cases hx : x ∈ U <;> [simpa [u₀, hx] using hM_U x hx; simpa [u₀, hx] using hM_nn]
    have hu₀_int : Integrable u₀ volume :=
      (integrableOn_const hU_bdd.measure_lt_top.ne (C := M)).integrable_indicator
        hU_open.measurableSet |>.mono' hu₀_meas.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ U <;> [simpa [u₀, hx] using hM_U x hx; simp [u₀, hx]])
    let b : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking (half_pos hδ_pos)
    let ρ : ℕ → E → ℝ := fun n ↦ (b n).normed volume
    let un : ℕ → E → ℝ := fun n ↦ ρ n ⋆[lsmul ℝ ℝ, volume] u₀
    have hun_cd : ∀ n, ContDiff ℝ ∞ (un n) := fun n ↦
      (b n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (b n).contDiff_normed hu₀_int.locallyIntegrable
    have hun_bdd : ∀ n x, ‖un n x‖ ≤ M := fun n x ↦ by
      simpa [un, ρ] using (b n).norm_normed_convolution_le (μ := volume) hu₀_bdd x
    have hun_avg : ∀ n, ∀ x ∈ tsupport φ, Δ (un n) x ≤ 0 := fun n x hx ↦ by
      refine laplacian_nonpos_of_setAverage_ball_le ((hun_cd n).of_le (by simp))
        (by positivity : (0 : ℝ) < δ / 4) fun r hr ↦ ?_
      have hρ_supp : tsupport (ρ n) ⊆ closedBall (0 : E) (δ / 2) := by
        rw [(b n).tsupport_normed_eq]; refine closedBall_subset_closedBall ?_
        rw [ContDiffBump.rOut_shrinking]; exact div_le_self (half_pos hδ_pos).le (by linarith)
      have hthick_ball : ∀ y ∈ tsupport (ρ n), closedBall (x - y) r ⊆ U := fun y hy z hz ↦ by
        refine hδ_sub (mem_cthickening_of_dist_le _ x δ _ hx ?_)
        have hy_n : ‖y‖ ≤ δ / 2 := by simpa using hρ_supp hy
        have htri := dist_triangle z (x - y) x
        rw [dist_eq_norm (x - y) x, sub_sub_cancel_left, norm_neg] at htri
        linarith [mem_closedBall.mp hz, hr.2]
      let F : E → E → ℝ := fun w y ↦ ρ n y * u₀ (w - y)
      have hfin_ball : Fact (volume (ball x r) < ⊤) := ⟨measure_ball_lt_top⟩
      have hF_int : Integrable (Function.uncurry F) ((volume.restrict (ball x r)).prod volume) := by
        refine ((integrable_const (1 : ℝ) (μ := volume.restrict (ball x r))).mul_prod
          ((b n).integrable_normed.mul_const M)).mono'
          (((b n).continuous_normed.comp continuous_snd).measurable.mul (hu₀_meas.comp
            (continuous_fst.sub continuous_snd).measurable)).aestronglyMeasurable
          (Eventually.of_forall fun ⟨w, y⟩ ↦ ?_)
        dsimp [F, ρ]; rw [abs_mul, abs_of_nonneg ((b n).nonneg_normed y), one_mul]
        exact mul_le_mul_of_nonneg_left (hu₀_bdd _) ((b n).nonneg_normed y)
      have hinner_le : ∀ y, ρ n y * ∫ w in ball x r, u₀ (w - y) ≤
          ρ n y * (volume.real (ball x r) * u₀ (x - y)) := fun y ↦ by
        by_cases hy : y ∈ tsupport (ρ n)
        · refine mul_le_mul_of_nonneg_left ?_ ((b n).nonneg_normed y)
          have hsub_ball := hthick_ball y hy
          have hxmy_U : x - y ∈ U := hsub_ball (mem_closedBall_self hr.1.le)
          have havg_u := setAverage_ball_le_of_isClassicalThinObstacleSol hU_open hU_sym hu
            (x - y) hxmy_U r hr.1 hsub_ball
          rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ (real_measure_ball_pos (x - y) hr.1),
            Measure.addHaar_real_ball_center volume (x - y) r] at havg_u
          rw [Measure.addHaar_real_ball_center volume x r,
            ← show (fun w : E ↦ w - y) ⁻¹' ball (x - y) r = ball x r from
              ext fun w ↦ by simp [dist_eq_norm, sub_sub_sub_cancel_right],
            (measurePreserving_sub_right volume y).setIntegral_preimage_emb
              (measurableEmbedding_subRight y) u₀ (ball (x - y) r),
            setIntegral_congr_fun measurableSet_ball fun z hz ↦
              indicator_of_mem (hsub_ball (ball_subset_closedBall hz)) u]
          dsimp [u₀]; rw [indicator_of_mem hxmy_U]; exact havg_u
        · simp [image_eq_zero_of_notMem_tsupport hy]
      rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ (real_measure_ball_pos x hr.1)]
      calc ∫ w in ball x r, un n w
          = ∫ w in ball x r, ∫ y, F w y :=
            setIntegral_congr_fun measurableSet_ball fun w _ ↦ by simp [un, ρ, convolution_def, F]
        _ = ∫ y, ∫ w in ball x r, F w y := integral_integral_swap hF_int
        _ = ∫ y, ρ n y * ∫ w in ball x r, u₀ (w - y) :=
            integral_congr_ae (Eventually.of_forall fun y ↦ integral_const_mul (ρ n y) _)
        _ ≤ ∫ y, ρ n y * (volume.real (ball x r) * u₀ (x - y)) := by
            refine integral_mono
              (by simpa only [Function.comp_apply, Prod.swap_prod_mk, Function.uncurry_apply_pair,
                F, ← integral_const_mul] using hF_int.swap.integral_prod_left)
              (by simpa only [ρ, lsmul_apply, smul_eq_mul, mul_left_comm] using
                (((b n).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
                  ((b n).continuous_normed (μ := volume))
                  hu₀_int.locallyIntegrable x).integrable).const_mul (volume.real (ball x r)))
              hinner_le
        _ = volume.real (ball x r) * un n x := by
            rw [show (fun y ↦ ρ n y * (volume.real (ball x r) * u₀ (x - y))) =
              fun y ↦ volume.real (ball x r) * (ρ n y * u₀ (x - y)) from funext fun y ↦ by ring,
              integral_const_mul]; simp [un, ρ, convolution_def]
    have hun_tend : ∀ x ∈ tsupport φ, Tendsto (fun n ↦ un n x) atTop (𝓝 (u x)) := fun x hx ↦ by
      have hxU : x ∈ U := hφ.2.2.1 hx; rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open x hxU
      obtain ⟨r', hr'_pos, hr'⟩ := Metric.continuousAt_iff.mp
        ((hu.1.mono subset_closure).continuousAt (hU_open.mem_nhds hxU)) (ε / 2) (half_pos hε)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
        (ContDiffBump.tendsto_rOut_shrinking (c := (0 : E)) (half_pos hδ_pos))
        (min r r') (lt_min hr_pos hr'_pos)
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hrout : (b n).rOut < min r r' := by
        have h := hN₀ n hn
        rwa [Real.dist_eq, sub_zero, abs_of_pos (b n).rOut_pos] at h
      have hdist := (b n).dist_normed_convolution_le (μ := volume)
        (g := u₀) (x₀ := x) (ε := ε / 2) hu₀_meas.aestronglyMeasurable fun z hz ↦ by
          have hzx : dist z x < min r r' := (mem_ball.mp hz).trans hrout
          have hzU : z ∈ U := hr_sub (mem_ball.mpr (hzx.trans_le (min_le_left _ _)))
          dsimp [u₀]; rw [indicator_of_mem hxU, indicator_of_mem hzU]
          exact (hr' (hzx.trans_le (min_le_right _ _))).le
      dsimp [u₀] at hdist; rw [indicator_of_mem hxU] at hdist
      exact hdist.trans_lt (half_lt_self hε)
    refine le_of_tendsto (tendsto_integral_of_dominated_convergence
      (F := fun n x ↦ un n x * Δ φ x) (bound := fun x ↦ M * ‖Δ φ x‖)
      (fun n ↦ ((hun_cd n).continuous.mul
        (hφ.1.of_le (by simp)).continuous_laplacian).aestronglyMeasurable)
      (((hφ.1.of_le (by simp)).continuous_laplacian.norm.const_mul
        M).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hφ.2.1.laplacian.isCompact fun x hx ↦
          subset_tsupport (Δ φ) fun h0 ↦ hx (by simp [h0])))
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hun_bdd n x) (norm_nonneg _))
      (Eventually.of_forall fun x ↦ ?_)) (Eventually.of_forall fun n ↦ by
        rw [integral_mul_laplacian_eq_of_hasCompactSupport
          ((hun_cd n).of_le (by simp)) hφ.1 hφ.2.1]
        refine integral_nonpos_of_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ tsupport φ
        · exact mul_nonpos_of_nonpos_of_nonneg (hun_avg n x hx) (hφ_nn x)
        · simp [image_eq_zero_of_notMem_tsupport hx])
    by_cases hx : x ∈ tsupport φ
    · exact (hun_tend x hx).mul_const (Δ φ x)
    · simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (tsupport_laplacian_subset φ hm))]
  · rw [← zeroCoincidenceSet_def]; intro φ hφ; rw [mul_caffarelliSilvestreOp_zero_eq u φ hφ.1]
    refine ⟨integrable_mul_laplacian_of_continuousOn hU_open sdiff_subset
      (hu.1.mono subset_closure) hM_U hφ.1 hφ.2.1 hφ.2.2.1, ?_⟩
    let ψ : 𝓓(⟨U \ zeroCoincidenceSet u, hV_open⟩, ℝ) := ⟨φ, hφ.1, hφ.2.1, hφ.2.2.1⟩
    have hcoe : (ψ : E → ℝ) = φ := rfl
    have h := HarmonicOnNhd.integral_laplacian_smul_eq_zero (μ := volume) hu.2.2.1 ψ
    rw [hcoe] at h
    simpa only [smul_eq_mul, mul_comm (Δ φ _)] using h

end ClassicalBridge

end PaperLib.Analysis.PDE.CaffarelliSilvestre

end
