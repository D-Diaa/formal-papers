module

public import PaperLib.Analysis.PDE.CaffarelliSilvestre.ThinObstacle
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.Analysis.SemilinearEllipticSplitting.RadialDivergence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Almgren–Weiss–Monneau Monotonicity and Obstacle-Type PDE Functionals

Pure solution carriers, homogeneous monotonicity functionals, localized `C¹ ∩ W^{2,2}` Green and
Rellich identities on Euclidean balls, Almgren–Weiss–Monneau monotonicity formulas, and quadratic
non-degeneracy proved under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.IsClassicalObstacleSol`, `PaperLib.Analysis.PDE.ClassicalObstacleSolution`,
  `PaperLib.Analysis.PDE.SignoriniThinSolution`, `PaperLib.Analysis.PDE.ObstacleSignoriniSolution`.
* `PaperLib.Analysis.PDE.ballDirichletEnergy`, `PaperLib.Analysis.PDE.sphereHeightEnergy`,
  `PaperLib.Analysis.PDE.almgrenFrequency`, `PaperLib.Analysis.PDE.weissFunctional`,
  `PaperLib.Analysis.PDE.monneauFunctional`, `PaperLib.Analysis.PDE.almgrenWeissFunctional`.
* `PaperLib.Analysis.PDE.IsWeakObstacleW22`, `PaperLib.Analysis.PDE.IsSignoriniRellichRegular`.

## Main results

* `PaperLib.Analysis.PDE.local_green_coord_ball`,
  `PaperLib.Analysis.PDE.local_rellich_ball_identity`: localized `C¹ ∩ W^{2,2}` Green and
  Rellich identities on subballs `B_r(0) ⊂ B_R(0)`.
* `PaperLib.Analysis.PDE.hasDerivAt_weissFunctional_two`,
  `PaperLib.Analysis.PDE.monotoneOn_weissFunctional_two`,
  `PaperLib.Analysis.PDE.IsSignoriniRellichRegular.of_harmonic`,
  `PaperLib.Analysis.PDE.hasDerivAt_almgrenFrequency_of_rellich`,
  `PaperLib.Analysis.PDE.hasDerivAt_monneauFunctional_two`,
  `PaperLib.Analysis.PDE.classicalObstacle_quadratic_nondegeneracy`,
  `PaperLib.Analysis.PDE.almgren_weiss_monotonicity_nondegeneracy`.

## References

* F. J. Almgren, *Almgren's Big Regularity Paper*, World Scientific Monograph Series in
  Mathematics **1**, 2000 (originally 1983).
* G. S. Weiss, *A homogeneity improvement approach to the obstacle problem*, Invent. Math. **138**
  (1999), 23–50.
* R. Monneau, *On the number of singularities for the obstacle problem in two dimensions*, J. Geom.
  Anal. **13** (2003), 359–384.
* I. Athanasopoulos, L. A. Caffarelli, S. Salsa, *The structure of the free boundary for lower
  dimensional obstacle problems*, Amer. J. Math. **130** (2008), 485–498.
* N. Garofalo, A. Petrosyan, *Some new monotonicity formulas and the singular set in the lower
  dimensional obstacle problem*, Invent. Math. **177** (2009), 415–461.
* A. Petrosyan, H. Shahgholian, N. Uraltseva, *Regularity of Free Boundaries in Obstacle-Type
  Problems*, AMS GSM **136**, 2012.
-/

public section
noncomputable section
namespace PaperLib.Analysis.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped _root_.ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-! ### 1. Classical Obstacle and Signorini Thin-Obstacle Solutions -/
section Solutions

/-- Normalized classical obstacle solution on an open set `Ω ⊆ ℝⁿ`: `u ∈ C¹(Ω)` is nonnegative, is
`C²` on `{x ∈ Ω | 0 < u x}` where `Δ u = 1`, and satisfies `Δ u = 1_{u > 0}` weakly on `Ω`. -/
structure IsClassicalObstacleSol {n : ℕ} (Ω : Set (𝔼[n]))
    (u : 𝔼[n] → ℝ) : Prop where
  /-- Openness of the domain `Ω`. -/
  isOpen_domain : IsOpen Ω
  /-- Continuous differentiability of `u` on `Ω`. -/
  contDiffOn_one : ContDiffOn ℝ 1 u Ω
  /-- Nonnegativity of `u` on `Ω`. -/
  nonneg : ∀ x ∈ Ω, 0 ≤ u x
  /-- `C²` regularity of `u` on the noncoincidence set `{x ∈ Ω | 0 < u x}`. -/
  contDiffOn_pos : ContDiffOn ℝ 2 u {x ∈ Ω | 0 < u x}
  /-- Pointwise normalized Laplacian `Δ u = 1` on `{x ∈ Ω | 0 < u x}`. -/
  laplacian_pos : ∀ x ∈ Ω, 0 < u x → Δ u x = 1
  /-- Weak Euler–Lagrange equation against compactly supported smooth test functions in `Ω`. -/
  weak_euler_lagrange : ∀ φ : 𝔼[n] → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, ⟪∇ u x, ∇ φ x⟫_ℝ = -∫ x in {x ∈ Ω | 0 < u x}, φ x

/-- The noncoincidence set `{x ∈ Ω | 0 < u x}` of a classical obstacle solution is open. -/
theorem IsClassicalObstacleSol.isOpen_posSet {n : ℕ} {Ω : Set (𝔼[n])}
    {u : 𝔼[n] → ℝ} (hu : IsClassicalObstacleSol Ω u) : IsOpen {x ∈ Ω | 0 < u x} :=
  hu.contDiffOn_one.continuousOn.isOpen_inter_preimage hu.isOpen_domain isOpen_Ioi

private lemma gradient_apply_single {n : ℕ} (f : 𝔼[n] → ℝ) (x : 𝔼[n]) (i : Fin n) :
    (∇ f x).ofLp i = fderiv ℝ f x (PiLp.single 2 i (1 : ℝ)) := by
  have h1 : ⟪∇ f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := inner_gradient_left
  rw [EuclideanSpace.inner_single_right] at h1; simpa using h1

/-- At any coincidence point `x ∈ Ω` with `u x = 0`, the gradient `∇ u x` vanishes. -/
theorem IsClassicalObstacleSol.gradient_eq_zero_of_eq_zero {n : ℕ} {Ω : Set (𝔼[n])} {u : 𝔼[n] → ℝ}
    (hu : IsClassicalObstacleSol Ω u) {x : 𝔼[n]} (hx : x ∈ Ω) (hx0 : u x = 0) : ∇ u x = 0 := by
  have hmin : IsLocalMin u x := by
    filter_upwards [hu.isOpen_domain.mem_nhds hx] with y hy; simpa [hx0] using hu.nonneg y hy
  ext i; rw [gradient_apply_single, hmin.fderiv_eq_zero]; simp

/-- Variational inequality satisfied by a classical obstacle solution against admissible smooth
perturbations `φ ∈ C_c^∞(Ω)` satisfying `u + φ ≥ 0` on `Ω`. -/
theorem IsClassicalObstacleSol.variational_ineq {n : ℕ} {Ω : Set (𝔼[n])}
    {u : 𝔼[n] → ℝ} (hu : IsClassicalObstacleSol Ω u) {φ : 𝔼[n] → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) (hadm : ∀ x ∈ Ω, 0 ≤ u x + φ x) :
    0 ≤ ∫ x in Ω, (⟪∇ u x, ∇ φ x⟫_ℝ + φ x) := by
  have hgu_cont : ContinuousOn (∇ u) Ω := fun _ hx ↦
    ((InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp
      ((hu.contDiffOn_one.contDiffAt (hu.isOpen_domain.mem_nhds hx)).continuousAt_fderiv
        one_ne_zero)).continuousWithinAt
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hfd0 : ∀ {x : 𝔼[n]}, x ∉ tsupport φ → fderiv ℝ φ x = 0 := fun hx ↦
    by_contra fun hne ↦ hx (tsupport_fderiv_subset ℝ (subset_tsupport _ hne))
  have hint1 : IntegrableOn (fun x ↦ ⟪∇ u x, ∇ φ x⟫_ℝ) Ω volume := by
    have hcs : HasCompactSupport (fun x ↦ ⟪∇ u x, ∇ φ x⟫_ℝ) :=
      HasCompactSupport.intro hc.isCompact fun x hx ↦ by simp [gradient, hfd0 hx]
    have hcont : Continuous (fun x ↦ ⟪∇ u x, ∇ φ x⟫_ℝ) := continuous_iff_continuousAt.mpr fun x ↦ by
      by_cases hx : x ∈ tsupport φ
      · exact (hgu_cont.continuousAt (hu.isOpen_domain.mem_nhds (hsupp hx))).inner
          (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
            (hφ1.continuous_fderiv one_ne_zero)).continuousAt)
      · have hev : (fun y ↦ ⟪∇ u y, ∇ φ y⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
          simp [gradient, hfd0 hy]
        exact continuousAt_const.congr hev.symm
    exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
  have hint2 : IntegrableOn φ Ω volume :=
    (hφ.continuous.integrable_of_hasCompactSupport hc).integrableOn
  rw [integral_add hint1 hint2, hu.weak_euler_lagrange φ hφ hc hsupp]
  have hdiff_meas : MeasurableSet (Ω \ {x ∈ Ω | 0 < u x}) :=
    hu.isOpen_domain.measurableSet.diff hu.isOpen_posSet.measurableSet
  have hsplit : ∫ x in Ω, φ x =
      (∫ x in {x ∈ Ω | 0 < u x}, φ x) + ∫ x in Ω \ {x ∈ Ω | 0 < u x}, φ x := by
    conv_lhs => rw [← Set.union_sdiff_cancel (fun _ hx ↦ hx.1 : {x ∈ Ω | 0 < u x} ⊆ Ω)]
    exact setIntegral_union disjoint_sdiff_self_right hdiff_meas
      (hint2.mono_set fun _ hx ↦ hx.1) (hint2.mono_set Set.sdiff_subset)
  have hnn : 0 ≤ ∫ x in Ω \ {x ∈ Ω | 0 < u x}, φ x := setIntegral_nonneg hdiff_meas fun x hx ↦ by
    have hu0 : u x = 0 := le_antisymm (not_lt.mp fun hlt ↦ hx.2 ⟨hx.1, hlt⟩) (hu.nonneg x hx.1)
    linarith [hadm x hx.1]
  linarith

/-- Subtracting the centered quadratic paraboloid `‖x - x₁‖² / (2n)` produces a harmonic function
on the noncoincidence set `{x ∈ Ω | 0 < u x}` when `1 ≤ n`. -/
theorem IsClassicalObstacleSol.harmonicOnNhd_sub_paraboloid {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (𝔼[n])} {u : 𝔼[n] → ℝ} (hu : IsClassicalObstacleSol Ω u) (x₁ : 𝔼[n]) :
    HarmonicOnNhd (fun x ↦ u x - ‖x - x₁‖ ^ 2 / (2 * (n : ℝ))) {x ∈ Ω | 0 < u x} := by
  intro x hx; have hnhd : {y ∈ Ω | 0 < u y} ∈ 𝓝 x := hu.isOpen_posSet.mem_nhds hx
  let q : 𝔼[n] → ℝ := fun y ↦ ‖y - x₁‖ ^ 2 / (2 * (n : ℝ))
  have hq_cd : ContDiff ℝ 2 q := (((contDiff_norm_sq ℝ).comp
    (contDiff_id.sub contDiff_const)).div_const _).of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨(hu.contDiffOn_pos.contDiffAt hnhd).sub hq_cd.contDiffAt, ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  filter_upwards [hnhd] with y hy
  have hlap_q : Δ q y = 1 := by
    have hshift : ContDiff ℝ 2 (fun z : 𝔼[n] ↦ ‖z + (-x₁)‖ ^ 2) :=
      ((contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have htr := congr_fun (TauCeti.laplacian_comp_add_right (fun w : 𝔼[n] ↦ ‖w‖ ^ 2) (-x₁)) y
    rw [show q = (2 * (n : ℝ))⁻¹ • fun z : 𝔼[n] ↦ ‖z + (-x₁)‖ ^ 2 from by
        ext z; simp [q, sub_eq_add_neg, div_eq_inv_mul],
      InnerProductSpace.laplacian_smul _ hshift.contDiffAt, htr, TauCeti.laplacian_norm_sq]
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]; field_simp [hn0]
  rw [Pi.zero_apply, show (fun z ↦ u z - ‖z - x₁‖ ^ 2 / (2 * (n : ℝ))) = u - q from rfl,
    (hu.contDiffOn_pos.contDiffAt (hu.isOpen_posSet.mem_nhds hy)).laplacian_sub hq_cd.contDiffAt,
    hu.laplacian_pos y hy.1 hy.2, hlap_q, sub_self]

/-- Bundled classical obstacle solution on an open set `Ω ⊆ ℝⁿ`. -/
structure ClassicalObstacleSolution (n : ℕ) (Ω : Set (𝔼[n])) where
  /-- Underlying displacement profile. -/
  toFun : 𝔼[n] → ℝ
  /-- Proof that `toFun` solves the normalized classical obstacle problem on `Ω`. -/
  isSol : IsClassicalObstacleSol Ω toFun

/-- Coercion from a bundled classical obstacle solution to its underlying scalar function. -/
instance instCoeFunClassicalObstacleSolution (n : ℕ) (Ω : Set (𝔼[n])) :
    CoeFun (ClassicalObstacleSolution n Ω) (fun _ ↦ 𝔼[n] → ℝ) :=
  ⟨ClassicalObstacleSolution.toFun⟩

/-- Extensionality for bundled classical obstacle solutions. -/
@[ext] theorem ClassicalObstacleSolution.ext {n : ℕ} {Ω : Set (𝔼[n])}
    {u₁ u₂ : ClassicalObstacleSolution n Ω} (h : ∀ x, u₁ x = u₂ x) : u₁ = u₂ := by
  cases u₁; cases u₂; simp only [mk.injEq]; exact funext h

/-- The trivial classical obstacle solution on the empty domain. -/
@[expose] def ClassicalObstacleSolution.empty (n : ℕ) :
    ClassicalObstacleSolution n (∅ : Set (𝔼[n])) :=
  ⟨0, isOpen_empty, contDiffOn_empty, by simp, by simp, by simp, by simp⟩

/-- Pointwise evaluation of `ClassicalObstacleSolution.empty`. -/
theorem ClassicalObstacleSolution.empty_apply (n : ℕ) (x : 𝔼[n]) :
    (ClassicalObstacleSolution.empty n : 𝔼[n] → ℝ) x = 0 := rfl

/-- Default empty-domain classical obstacle solution instance. -/
instance instInhabitedClassicalObstacleSolutionEmpty (n : ℕ) :
    Inhabited (ClassicalObstacleSolution n ∅) := ⟨ClassicalObstacleSolution.empty n⟩

/-- Bundled Signorini thin-obstacle solution on `B_R(0) ⊆ ℝ^{N+1}`. -/
structure SignoriniThinSolution (N : ℕ) (R : ℝ) where
  /-- Underlying thin-obstacle profile. -/
  toFun : 𝔼[N + 1] → ℝ
  /-- Proof that `toFun` solves the localized zero-obstacle Signorini problem on `B_R(0)`. -/
  solves : CaffarelliSilvestre.SolvesLocalizedThinObstacle 0 (ball 0 R) 0 toFun

/-- Coercion from a bundled Signorini thin-obstacle solution to its underlying function. -/
instance instCoeFunSignoriniThinSolution (N : ℕ) (R : ℝ) :
    CoeFun (SignoriniThinSolution N R) (fun _ ↦ 𝔼[N + 1] → ℝ) := ⟨SignoriniThinSolution.toFun⟩

/-- Extensionality for bundled Signorini thin-obstacle solutions. -/
@[ext] theorem SignoriniThinSolution.ext {N : ℕ} {R : ℝ} {v₁ v₂ : SignoriniThinSolution N R}
    (h : ∀ x, v₁ x = v₂ x) : v₁ = v₂ := by
  cases v₁; cases v₂; simp only [mk.injEq]; exact funext h

/-- Constant nonnegative potential `v ≡ c` (`c ≥ 0`) as a Signorini thin-obstacle solution. -/
@[expose] def SignoriniThinSolution.constOfNonneg (N : ℕ) (R : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    SignoriniThinSolution N R where
  toFun := fun _ ↦ c
  solves := (CaffarelliSilvestre.solvesGlobalThinObstacle_iff.mpr ⟨continuous_const, fun _ ↦ hc,
    fun _ ↦ rfl,
    CaffarelliSilvestre.isNeumannDistributionalLaHarmonic_const (by norm_num : (-1 : ℝ) < 0) _ c,
    CaffarelliSilvestre.isNeumannDistributionalLaSupersol_of_contDiff_of_even
      (by norm_num : (-1 : ℝ) < 0) contDiff_const (fun _ ↦ rfl)
      fun _ ↦ by simp⟩).solvesLocalizedThinObstacle (ball 0 R)

/-- Pointwise evaluation of `SignoriniThinSolution.constOfNonneg`. -/
theorem SignoriniThinSolution.constOfNonneg_apply (N : ℕ) (R : ℝ) {c : ℝ}
    (hc : 0 ≤ c) (x : 𝔼[N + 1]) :
    (SignoriniThinSolution.constOfNonneg N R hc : 𝔼[N + 1] → ℝ) x = c := rfl

/-- Default constant zero Signorini thin-obstacle solution instance. -/
instance instInhabitedSignoriniThinSolution (N : ℕ) (R : ℝ) :
    Inhabited (SignoriniThinSolution N R) := ⟨SignoriniThinSolution.constOfNonneg N R le_rfl⟩

/-- Unified sum carrier packaging classical thick-obstacle and Signorini thin-obstacle solutions. -/
inductive ObstacleSignoriniSolution (N : ℕ) (R : ℝ) : Type
  | /-- Classical thick-obstacle branch. -/ classical
      (sol : ClassicalObstacleSolution (N + 1) (ball 0 R))
  | /-- Signorini thin-obstacle branch. -/ signorini (sol : SignoriniThinSolution N R)

/-- Underlying scalar field of an `ObstacleSignoriniSolution`. -/
@[expose] def ObstacleSignoriniSolution.eval {N : ℕ} {R : ℝ} :
    ObstacleSignoriniSolution N R → 𝔼[N + 1] → ℝ
  | .classical u => u
  | .signorini v => v

/-- Evaluation of the classical thick-obstacle branch of `ObstacleSignoriniSolution`. -/
@[simp, grind =] theorem ObstacleSignoriniSolution.eval_classical {N : ℕ} {R : ℝ}
    (u : ClassicalObstacleSolution (N + 1) (ball 0 R)) :
    (ObstacleSignoriniSolution.classical u).eval = u := rfl

/-- Evaluation of the Signorini thin-obstacle branch of `ObstacleSignoriniSolution`. -/
@[simp, grind =] theorem ObstacleSignoriniSolution.eval_signorini {N : ℕ} {R : ℝ}
    (v : SignoriniThinSolution N R) : (ObstacleSignoriniSolution.signorini v).eval = v := rfl

/-- Default Signorini branch instance for `ObstacleSignoriniSolution`. -/
instance instInhabitedObstacleSignoriniSolution (N : ℕ) (R : ℝ) :
    Inhabited (ObstacleSignoriniSolution N R) := ⟨.signorini default⟩

end Solutions

/-! ### 2. Almgren Frequency, Weiss `κ`-Homogeneous Energy, and Monneau Functional -/
section Functionals

/-- Dirichlet energy `D(r, v) = ∫_{B_r(x₀)} ‖∇ v‖²` on a Euclidean ball. -/
@[expose] def ballDirichletEnergy {n : ℕ} (v : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) (r : ℝ) : ℝ :=
  ∫ x in ball x₀ r, ‖∇ v x‖ ^ 2

/-- Spherical `L²` height functional `H(r, v) = ∫_{∂ B_r(x₀)} v² dH^{n-1}`. -/
@[expose] def sphereHeightEnergy {n : ℕ} (v : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) (r : ℝ) : ℝ :=
  ∫ x in sphere x₀ r, v x ^ 2 ∂μHE[n - 1]

/-- Almgren frequency function `N(r, v) = r ∫_{B_r(x₀)} ‖∇ v‖² / ∫_{∂ B_r(x₀)} v²`. -/
@[expose] def almgrenFrequency {n : ℕ} (v : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) (r : ℝ) : ℝ :=
  r * ballDirichletEnergy v x₀ r / sphereHeightEnergy v x₀ r

/-- Weiss `κ`-homogeneous energy functional with bulk weight `α`. -/
@[expose] def weissFunctional {n : ℕ} (κ α : ℝ) (u : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) (r : ℝ) : ℝ :=
  r ^ (-(n : ℝ) - 2 * κ + 2) *
    ((∫ x in ball x₀ r, (‖∇ u x‖ ^ 2 + 2 * α * u x)) - (κ / r) * sphereHeightEnergy u x₀ r)

/-- Monneau `κ`-homogeneous spherical `L²` functional comparing `u` against `p`. -/
@[expose] def monneauFunctional {n : ℕ} (κ : ℝ) (u p : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) (r : ℝ) : ℝ :=
  r ^ (-(n : ℝ) - 2 * κ + 1) * ∫ x in sphere x₀ r, (u x - p x) ^ 2 ∂μHE[n - 1]

/-- Paired Almgren frequency and Weiss `κ`-homogeneous energy `(N(r, v), W_{κ, α}(r, u))`. -/
@[expose] def almgrenWeissFunctional {n : ℕ} (κ α : ℝ) (u v : 𝔼[n] → ℝ) (x₀ : 𝔼[n])
    (r : ℝ) : ℝ × ℝ := (almgrenFrequency v x₀ r, weissFunctional κ α u x₀ r)

/-- Definitional unfolding of `ballDirichletEnergy`. -/
theorem ballDirichletEnergy_def {n : ℕ} (v : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) (r : ℝ) :
    ballDirichletEnergy v x₀ r = ∫ x in ball x₀ r, ‖∇ v x‖ ^ 2 := rfl

/-- Definitional unfolding of `sphereHeightEnergy`. -/
theorem sphereHeightEnergy_def {n : ℕ} (v : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) (r : ℝ) :
    sphereHeightEnergy v x₀ r = ∫ x in sphere x₀ r, v x ^ 2 ∂μHE[n - 1] := rfl

/-- Definitional unfolding of `almgrenFrequency`. -/
theorem almgrenFrequency_def {n : ℕ} (v : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) (r : ℝ) :
    almgrenFrequency v x₀ r = r * ballDirichletEnergy v x₀ r / sphereHeightEnergy v x₀ r := rfl

/-- Definitional unfolding of `weissFunctional`. -/
theorem weissFunctional_def {n : ℕ} (κ α : ℝ) (u : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) (r : ℝ) :
    weissFunctional κ α u x₀ r = r ^ (-(n : ℝ) - 2 * κ + 2) *
      ((∫ x in ball x₀ r, (‖∇ u x‖ ^ 2 + 2 * α * u x)) - (κ / r) * sphereHeightEnergy u x₀ r) := rfl

/-- Definitional unfolding of `monneauFunctional`. -/
theorem monneauFunctional_def {n : ℕ} (κ : ℝ) (u p : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) (r : ℝ) :
    monneauFunctional κ u p x₀ r =
      r ^ (-(n : ℝ) - 2 * κ + 1) * ∫ x in sphere x₀ r, (u x - p x) ^ 2 ∂μHE[n - 1] := rfl

/-- First coordinate projection of `almgrenWeissFunctional`. -/
@[simp, grind =] theorem almgrenWeissFunctional_fst {n : ℕ} (κ α : ℝ) (u v : 𝔼[n] → ℝ)
    (x₀ : 𝔼[n]) (r : ℝ) : (almgrenWeissFunctional κ α u v x₀ r).1 = almgrenFrequency v x₀ r := rfl

/-- Second coordinate projection of `almgrenWeissFunctional`. -/
@[simp, grind =] theorem almgrenWeissFunctional_snd {n : ℕ} (κ α : ℝ) (u v : 𝔼[n] → ℝ)
    (x₀ : 𝔼[n]) (r : ℝ) :
    (almgrenWeissFunctional κ α u v x₀ r).2 = weissFunctional κ α u x₀ r := rfl

/-- Nonnegativity of the ball Dirichlet energy `D(r, v)`. -/
theorem ballDirichletEnergy_nonneg {n : ℕ} (v : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) (r : ℝ) :
    0 ≤ ballDirichletEnergy v x₀ r := setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of the spherical height functional `H(r, v)`. -/
theorem sphereHeightEnergy_nonneg {n : ℕ} (v : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) (r : ℝ) :
    0 ≤ sphereHeightEnergy v x₀ r :=
  setIntegral_nonneg isClosed_sphere.measurableSet fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of Almgren's frequency function `N(r, v)` for `r ≥ 0`. -/
theorem almgrenFrequency_nonneg {n : ℕ} (v : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ almgrenFrequency v x₀ r :=
  div_nonneg (mul_nonneg hr (ballDirichletEnergy_nonneg v x₀ r)) (sphereHeightEnergy_nonneg v x₀ r)

/-- Nonnegativity of the Monneau functional `M_κ(r, u, p)` for `r ≥ 0`. -/
theorem monneauFunctional_nonneg {n : ℕ} (κ : ℝ) (u p : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) {r : ℝ}
    (hr : 0 ≤ r) : 0 ≤ monneauFunctional κ u p x₀ r :=
  mul_nonneg (Real.rpow_nonneg hr _)
    (setIntegral_nonneg isClosed_sphere.measurableSet fun _ _ ↦ sq_nonneg _)

/-- Vanishing of `ballDirichletEnergy` on constant functions. -/
@[simp] theorem ballDirichletEnergy_const {n : ℕ} (c : ℝ) (x₀ : 𝔼[n]) (r : ℝ) :
    ballDirichletEnergy (fun _ ↦ c) x₀ r = 0 := by simp [ballDirichletEnergy_def, gradient]

/-- Vanishing of `almgrenFrequency` on constant functions. -/
@[simp] theorem almgrenFrequency_const {n : ℕ} (c : ℝ) (x₀ : 𝔼[n]) (r : ℝ) :
    almgrenFrequency (fun _ ↦ c) x₀ r = 0 := by simp [almgrenFrequency_def]

/-- Rescaling identity relating the `(n - 1)`-Hausdorff integral over `∂ B_r(0)` to the unit
sphere measure `toSphere` for `1 ≤ n` and `0 < r`. -/
theorem setIntegral_sphere_zero_eq_toSphere {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (f : 𝔼[n] → ℝ) : ∫ x in sphere (0 : 𝔼[n]) r, f x ∂μHE[n - 1] =
      r ^ (n - 1) * ∫ z : sphere (0 : 𝔼[n]) 1, f (r • z.1) ∂(volume : Measure (𝔼[n])).toSphere := by
  rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) 0 hr f]
  have hmeas : (μHE[n - 1] : Measure (𝔼[n])).restrict (sphere 0 1) =
      (volume : Measure (𝔼[n])).toSphere.map Subtype.val := by
    have : NeZero n := ⟨by omega⟩
    rw [← (by simp [finrank_euclideanSpace] : Module.finrank ℝ (𝔼[n]) - 1 = n - 1)]
    exact TauCeti.euclideanHausdorffMeasure_restrict_sphere
  simp only [zero_add, smul_eq_mul]; congr 1
  change (∫ u, f (r • u) ∂(μHE[n - 1] : Measure (𝔼[n])).restrict (sphere 0 1)) = _
  rw [hmeas, (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map]

end Functionals

/-! ### 3. Localized Green/Rellich Identities, Almgren–Weiss–Monneau Monotonicity, Non-Degeneracy -/
section MonotonicityAndNondegeneracy

private lemma continuousOn_gradient_of_contDiffOn {n : ℕ} {Ω : Set (𝔼[n])} (hΩ : IsOpen Ω)
    {u : 𝔼[n] → ℝ} (hu : ContDiffOn ℝ 1 u Ω) : ContinuousOn (∇ u) Ω := fun _ hx ↦
  ((InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp
    ((hu.contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv one_ne_zero)).continuousWithinAt

private lemma memLp_two_restrict_of_continuousOn {n : ℕ} {f : 𝔼[n] → ℝ}
    {K : Set (𝔼[n])} (hK : IsCompact K) (hf : ContinuousOn f K) :
    MemLp f 2 (volume.restrict K) := by
  have : IsFiniteMeasure ((volume : Measure (𝔼[n])).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable hK.measurableSet) B
    (ae_restrict_of_forall_mem hK.measurableSet hB)

private lemma locallyIntegrable_of_tsupport_subset_ball {n : ℕ} {R r₂ : ℝ} (hr₂R : r₂ < R)
    {w : 𝔼[n] → ℝ} (hw_loc : LocallyIntegrableOn w (ball 0 R) volume)
    (hw_supp : tsupport w ⊆ closedBall (0 : 𝔼[n]) r₂) : LocallyIntegrable w volume := by
  rw [locallyIntegrable_iff]; intro K hK
  have hin : IntegrableOn w (K ∩ closedBall 0 r₂) volume :=
    hw_loc.integrableOn_compact_subset (fun _ hx ↦ closedBall_subset_ball hr₂R hx.2)
      (hK.inter_right isClosed_closedBall)
  have hout : IntegrableOn w (K \ closedBall 0 r₂) volume :=
    integrableOn_zero.congr_fun (fun _ hx ↦ (image_eq_zero_of_notMem_tsupport fun hm ↦
      hx.2 (hw_supp hm)).symm) (hK.measurableSet.diff isClosed_closedBall.measurableSet)
  refine (hin.union hout).mono_set fun x hx ↦ ?_
  by_cases h : x ∈ closedBall (0 : 𝔼[n]) r₂
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr ⟨hx, h⟩

private lemma tsupport_fderiv_apply_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {v : E} {K : Set E}
    (hK : IsClosed K) (hf : tsupport f ⊆ K) : tsupport (fun x ↦ fderiv ℝ f x v) ⊆ K :=
  closure_minimal (fun x hx ↦ by_contra fun hnot ↦ hx <| by
    have hev : f =ᶠ[𝓝 x] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hnot (hf hm)
    simp [hev.fderiv_eq]) hK

private lemma hasWeakLineDerivOn_top_of_tsupport_subset_ball {n : ℕ} {R r₂ : ℝ}
    (hr₂_pos : 0 < r₂) (hr₂R : r₂ < R) {v : 𝔼[n]} {w w' : 𝔼[n] → ℝ}
    (hwd : TauCeti.HasWeakLineDerivOn volume ⟨ball 0 R, isOpen_ball⟩ w w' v)
    (hw_supp : tsupport w ⊆ closedBall (0 : 𝔼[n]) r₂)
    (hw'_supp : tsupport w' ⊆ closedBall (0 : 𝔼[n]) r₂) :
    TauCeti.HasWeakLineDerivOn volume (⊤ : TopologicalSpace.Opens (𝔼[n])) w w' v := by
  have hw_loc : LocallyIntegrableOn w (⊤ : TopologicalSpace.Opens (𝔼[n])) volume := by
    simpa [TopologicalSpace.Opens.coe_top] using locallyIntegrableOn_univ.mpr
      (locallyIntegrable_of_tsupport_subset_ball hr₂R hwd.locallyIntegrableOn hw_supp)
  have hw'_loc : LocallyIntegrableOn w' (⊤ : TopologicalSpace.Opens (𝔼[n])) volume := by
    simpa [TopologicalSpace.Opens.coe_top] using locallyIntegrableOn_univ.mpr
      (locallyIntegrable_of_tsupport_subset_ball hr₂R hwd.locallyIntegrableOn_deriv hw'_supp)
  refine (TauCeti.hasWeakLineDerivOn_iff hw_loc hw'_loc).mpr fun φ hφ_cd _ _ ↦ ?_
  let χ : ContDiffBump (0 : 𝔼[n]) := ⟨r₂, (r₂ + R) / 2, hr₂_pos, by linarith⟩
  let ψ : 𝔼[n] → ℝ := fun x ↦ χ x * φ x
  have hibp := (TauCeti.hasWeakLineDerivOn_iff hwd.locallyIntegrableOn
    hwd.locallyIntegrableOn_deriv).mp hwd ψ ((χ.contDiff (n := ⊤)).mul hφ_cd)
    χ.hasCompactSupport.mul_right (tsupport_mul_subset_left.trans
      (χ.tsupport_eq.symm ▸ closedBall_subset_ball (by linarith : (r₂ + R) / 2 < R)))
  have hlhs : ∫ x : 𝔼[n], lineDeriv ℝ ψ x v * w x = ∫ x : 𝔼[n], lineDeriv ℝ φ x v * w x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; by_cases hx : x ∈ closedBall (0 : 𝔼[n]) r₂
      · have hmax : IsLocalMax (χ : 𝔼[n] → ℝ) x := Eventually.of_forall fun _ ↦ by
          rw [χ.one_of_mem_closedBall hx]; exact χ.le_one
        have hφ1 := (hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero x
        have hfd_ψ : HasFDerivAt ψ (fderiv ℝ φ x) x :=
          ((((χ.contDiff (n := 1)).differentiable one_ne_zero x).hasFDerivAt.mul
            hφ1.hasFDerivAt).congr_fderiv (by simp [χ.one_of_mem_closedBall hx,
              hmax.fderiv_eq_zero])).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        rw [(hfd_ψ.hasLineDerivAt v).lineDeriv, (hφ1.hasFDerivAt.hasLineDerivAt v).lineDeriv]
      · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hw_supp hm)])
  have hrhs : ∫ x : 𝔼[n], ψ x * w' x = ∫ x : 𝔼[n], φ x * w' x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; by_cases hx : x ∈ closedBall (0 : 𝔼[n]) r₂
      · simp [ψ, χ.one_of_mem_closedBall hx]
      · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hw'_supp hm)])
  simpa only [smul_eq_mul, hlhs, hrhs] using hibp

private lemma hasWeakLineDerivOn_c1_on {n : ℕ} (Ω : TopologicalSpace.Opens (𝔼[n]))
    {f : 𝔼[n] → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (i : Fin n) :
    TauCeti.HasWeakLineDerivOn volume Ω f
      (fun x ↦ fderiv ℝ f x (PiLp.single 2 i (1 : ℝ))) (PiLp.single 2 i (1 : ℝ)) :=
  ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω) hf).hasWeakLineDerivOn
      (PiLp.single 2 i (1 : ℝ))).congr_ae_deriv
    (Eventually.of_forall fun _ ↦ by simp only [innerSL_apply_apply, inner_gradient_left])

private lemma hasWeakLineDerivOn_mul_on {n : ℕ} (Ω : TopologicalSpace.Opens (𝔼[n]))
    {v : 𝔼[n]} {f f' g g' : 𝔼[n] → ℝ}
    (hf_wd : TauCeti.HasWeakLineDerivOn volume Ω f f' v)
    (hg_wd : TauCeti.HasWeakLineDerivOn volume Ω g g' v)
    (hf_cont : ContinuousOn f Ω) (hg_cont : ContinuousOn g Ω)
    (hf'_loc : ∀ K : Set (𝔼[n]), IsCompact K → K ⊆ Ω → MemLp f' 2 (volume.restrict K))
    (hg'_loc : ∀ K : Set (𝔼[n]), IsCompact K → K ⊆ Ω → MemLp g' 2 (volume.restrict K)) :
    TauCeti.HasWeakLineDerivOn volume Ω (fun x ↦ f x * g x)
      (fun x ↦ f' x * g x + f x * g' x) v := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact hf_wd.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2) (q := 2) (q' := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [ENNReal.inv_two_add_inv_two]) (by rw [ENNReal.inv_two_add_inv_two])
    (by rw [ENNReal.inv_two_add_inv_two]) hg_wd
    (fun K hK hKΩ ↦ memLp_two_restrict_of_continuousOn hK (hf_cont.mono hKΩ)) hf'_loc
    (fun K hK hKΩ ↦ memLp_two_restrict_of_continuousOn hK (hg_cont.mono hKΩ)) hg'_loc

private lemma contDiff_bump_mul_of_contDiffOn {n : ℕ} {R : ℝ}
    (η : ContDiffBump (0 : 𝔼[n])) (hηR : η.rOut < R) {u : 𝔼[n] → ℝ}
    (hu : ContDiffOn ℝ 1 u (ball 0 R)) : ContDiff ℝ 1 (fun x ↦ η x * u x) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : x ∈ ball (0 : 𝔼[n]) R
  · exact (η.contDiff (n := 1)).contDiffAt.mul (hu.contDiffAt (isOpen_ball.mem_nhds hx))
  · have hnot : x ∉ tsupport (η : 𝔼[n] → ℝ) := fun hm ↦
      hx (closedBall_subset_ball hηR (by rwa [η.tsupport_eq] at hm))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun y hy ↦ by simp [hy])

private lemma continuous_bump_mul_of_continuousOn {n : ℕ} {R : ℝ}
    (η : ContDiffBump (0 : 𝔼[n])) (hηR : η.rOut < R) {f : 𝔼[n] → ℝ}
    (hf : ContinuousOn f (ball 0 R)) : Continuous (fun x ↦ η x * f x) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ ball (0 : 𝔼[n]) R
  · exact η.continuous.continuousAt.mul (hf.continuousAt (isOpen_ball.mem_nhds hx))
  · have hnot : x ∉ tsupport (η : 𝔼[n] → ℝ) := fun hm ↦
      hx (closedBall_subset_ball hηR (by rwa [η.tsupport_eq] at hm))
    have hev : (fun y ↦ η y * f y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y (hy : η y = 0)
      rw [hy, zero_mul]
    exact continuousAt_const.congr hev.symm

private lemma cutoff_grad_eq_on_ball {n : ℕ} (η : ContDiffBump (0 : 𝔼[n])) (u : 𝔼[n] → ℝ)
    {x : 𝔼[n]} (hx : x ∈ ball (0 : 𝔼[n]) η.rIn) :
    η x * u x = u x ∧ ∇ (fun y ↦ η y * u y) x = ∇ u x := by
  have hev_η : (η : 𝔼[n] → ℝ) =ᶠ[𝓝 x] fun _ ↦ 1 := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact η.one_of_mem_closedBall (ball_subset_closedBall hy)
  have hev_prod : (fun y ↦ η y * u y) =ᶠ[𝓝 x] u :=
    hev_η.mono fun y (hy : η y = 1) ↦ by dsimp only; rw [hy, one_mul]
  refine ⟨by have h1 : η x = 1 := hev_η.eq_of_nhds; rw [h1, one_mul], ?_⟩
  ext i; rw [gradient_apply_single, gradient_apply_single, hev_prod.fderiv_eq]

private def cutoffSecond {n : ℕ} (η : ContDiffBump (0 : 𝔼[n])) (u : 𝔼[n] → ℝ) (i j : Fin n)
    (w : 𝔼[n] → ℝ) (x : 𝔼[n]) : ℝ :=
  (fderiv ℝ (fun y ↦ fderiv ℝ (η : 𝔼[n] → ℝ) y (PiLp.single 2 i 1)) x (PiLp.single 2 j 1) * u x +
    fderiv ℝ (η : 𝔼[n] → ℝ) x (PiLp.single 2 i 1) * fderiv ℝ u x (PiLp.single 2 j 1)) +
  (fderiv ℝ (η : 𝔼[n] → ℝ) x (PiLp.single 2 j 1) * fderiv ℝ u x (PiLp.single 2 i 1) +
    η x * w x)

private lemma cutoff_second_deriv_memLp_and_weakDeriv {n : ℕ} {R : ℝ}
    (η : ContDiffBump (0 : 𝔼[n])) (hηR : η.rOut < R) {u : 𝔼[n] → ℝ}
    (hu : ContDiffOn ℝ 1 u (ball 0 R)) {i j : Fin n} {w : 𝔼[n] → ℝ}
    (hw_lp : MemLp w 2 (volume.restrict (ball 0 R)))
    (hw_wd : TauCeti.HasWeakLineDerivOn volume ⟨ball 0 R, isOpen_ball⟩
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) w (PiLp.single 2 j (1 : ℝ))) :
    (∀ x ∈ ball (0 : 𝔼[n]) η.rIn, cutoffSecond η u i j w x = w x) ∧
      MemLp (cutoffSecond η u i j w) 2 volume ∧
      TauCeti.HasWeakLineDerivOn volume (⊤ : TopologicalSpace.Opens (𝔼[n]))
        (fun x ↦ fderiv ℝ (fun y ↦ η y * u y) x (PiLp.single 2 i 1))
        (cutoffSecond η u i j w) (PiLp.single 2 j 1) := by
  set eᵢ : 𝔼[n] := PiLp.single 2 i (1 : ℝ); set eⱼ : 𝔼[n] := PiLp.single 2 j (1 : ℝ)
  have hu_c : ContinuousOn u (ball 0 R) := hu.continuousOn
  have hdu_c : ∀ k : Fin n, ContinuousOn (fun x ↦ fderiv ℝ u x (PiLp.single 2 k (1 : ℝ)))
      (ball 0 R) := fun k x hx ↦
    (((hu.contDiffAt (isOpen_ball.mem_nhds hx)).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have hη_supp : tsupport (η : 𝔼[n] → ℝ) ⊆ closedBall (0 : 𝔼[n]) η.rOut := by rw [η.tsupport_eq]
  have hdη_c : ∀ k : Fin n, ContDiff ℝ 1 (fun y ↦ fderiv ℝ (η : 𝔼[n] → ℝ) y (PiLp.single 2 k 1)) :=
    fun k ↦ ((η.contDiff (n := 2)).fderiv_right le_rfl).clm_apply contDiff_const
  have hts_dη : ∀ k : Fin n,
      tsupport (fun y ↦ fderiv ℝ (η : 𝔼[n] → ℝ) y (PiLp.single 2 k 1)) ⊆ closedBall 0 η.rOut :=
    fun _ ↦ tsupport_fderiv_apply_subset isClosed_closedBall hη_supp
  have hts_ddη : tsupport (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (η : 𝔼[n] → ℝ) y eᵢ) x eⱼ) ⊆
      closedBall 0 η.rOut := tsupport_fderiv_apply_subset isClosed_closedBall (hts_dη i)
  have hz_out : ∀ {φ₀ : 𝔼[n] → ℝ}, tsupport φ₀ ⊆ closedBall (0 : 𝔼[n]) η.rOut →
      ∀ {x}, x ∉ closedBall (0 : 𝔼[n]) η.rOut → φ₀ x = 0 := fun hsub _ hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsub hm)
  have hball_eq : ∀ x ∈ ball (0 : 𝔼[n]) η.rIn, cutoffSecond η u i j w x = w x := fun x hx ↦ by
    have hev : (η : 𝔼[n] → ℝ) =ᶠ[𝓝 x] fun _ ↦ 1 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact η.one_of_mem_closedBall (ball_subset_closedBall hy)
    have hev_fd : (fun y ↦ fderiv ℝ (η : 𝔼[n] → ℝ) y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      have hy_ev : (η : 𝔼[n] → ℝ) =ᶠ[𝓝 y] fun _ ↦ 1 := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        exact η.one_of_mem_closedBall (ball_subset_closedBall hz)
      exact hy_ev.fderiv_eq.trans (by simp)
    have hev_fd_e : (fun y ↦ fderiv ℝ (η : 𝔼[n] → ℝ) y eᵢ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hev_fd] with y hy; simp [hy]
    have h3 : fderiv ℝ (fun y ↦ fderiv ℝ (η : 𝔼[n] → ℝ) y eᵢ) x eⱼ = 0 := by
      rw [hev_fd_e.fderiv_eq]; simp
    dsimp only [cutoffSecond]
    rw [hev.eq_of_nhds, show (fderiv ℝ (↑η) x) (PiLp.single 2 i 1) = 0 by simp [hev_fd.eq_of_nhds],
      show (fderiv ℝ (↑η) x) (PiLp.single 2 j 1) = 0 by simp [hev_fd.eq_of_nhds], h3]; ring
  have hw_ind : MemLp ((ball (0 : 𝔼[n]) R).indicator w) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hw_lp
  have hη_out : ∀ {x : 𝔼[n]}, x ∉ ball (0 : 𝔼[n]) R → η x = 0 := fun hx ↦
    hz_out hη_supp fun hm ↦ hx (closedBall_subset_ball hηR hm)
  have hηw_lp : MemLp (fun x ↦ η x * w x) 2 volume := by
    have heq : (fun x ↦ η x * w x) = fun x ↦ η x * (ball (0 : 𝔼[n]) R).indicator w x := by
      ext x; by_cases hx : x ∈ ball (0 : 𝔼[n]) R
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, hη_out hx]
    have hae : AEStronglyMeasurable (fun x ↦ η x * w x) volume := by
      rw [heq]; exact η.continuous.aestronglyMeasurable.mul hw_ind.aestronglyMeasurable
    refine hw_ind.mono hae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ ball (0 : 𝔼[n]) R
    · rw [Set.indicator_of_mem hx, norm_mul, Real.norm_of_nonneg η.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) η.le_one
    · rw [hη_out hx, zero_mul, norm_zero]; exact norm_nonneg _
  have h_zero_out : ∀ {φ₀ ψ₀ : 𝔼[n] → ℝ}, tsupport φ₀ ⊆ closedBall (0 : 𝔼[n]) η.rOut →
      Continuous φ₀ → ContinuousOn ψ₀ (ball 0 R) → Continuous (fun x ↦ φ₀ x * ψ₀ x) := by
    intro φ₀ ψ₀ hsub hφ₀ hψ₀
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ ball (0 : 𝔼[n]) R
    · exact hφ₀.continuousAt.mul (hψ₀.continuousAt (isOpen_ball.mem_nhds hx))
    · have hev0 : (fun y ↦ φ₀ y * ψ₀ y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hm ↦
          hx (closedBall_subset_ball hηR (hsub hm))] with y hy; simp [hy]
      exact continuousAt_const.congr hev0.symm
  have hwCut_lp : MemLp (cutoffSecond η u i j w) 2 volume := by
    rw [show cutoffSecond η u i j w = fun x ↦
      ((fderiv ℝ (fun y ↦ fderiv ℝ (η : 𝔼[n] → ℝ) y eᵢ) x eⱼ * u x +
        fderiv ℝ (η : 𝔼[n] → ℝ) x eᵢ * fderiv ℝ u x eⱼ) +
      fderiv ℝ (η : 𝔼[n] → ℝ) x eⱼ * fderiv ℝ u x eᵢ) + η x * w x from by
      ext x; simp only [cutoffSecond]; ring]
    exact (Continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
      (((h_zero_out hts_ddη ((hdη_c i).continuous_fderiv one_ne_zero |>.clm_apply continuous_const)
        hu_c).add (h_zero_out (hts_dη i) (hdη_c i).continuous (hdu_c j))).add
        (h_zero_out (hts_dη j) (hdη_c j).continuous (hdu_c i)))
      (HasCompactSupport.intro (isCompact_closedBall (0 : 𝔼[n]) η.rOut) fun x hx ↦ by
        simp [hz_out (hts_dη i) hx, hz_out (hts_dη j) hx, hz_out hts_ddη hx])).add hηw_lp
  have hwd_ball : TauCeti.HasWeakLineDerivOn volume ⟨ball 0 R, isOpen_ball⟩
      (fun x ↦ fderiv ℝ (fun y ↦ η y * u y) x eᵢ) (cutoffSecond η u i j w) eⱼ := by
    have hwd_A := hasWeakLineDerivOn_mul_on ⟨ball 0 R, isOpen_ball⟩
      (hasWeakLineDerivOn_c1_on ⟨ball 0 R, isOpen_ball⟩ (hdη_c i).contDiffOn j)
      (hasWeakLineDerivOn_c1_on ⟨ball 0 R, isOpen_ball⟩ hu j) (hdη_c i).continuous.continuousOn
      hu_c (fun K hK _ ↦ memLp_two_restrict_of_continuousOn hK
        (((hdη_c i).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn)
      (fun K hK hKR ↦ memLp_two_restrict_of_continuousOn hK ((hdu_c j).mono hKR))
    have hwd_B := hasWeakLineDerivOn_mul_on ⟨ball 0 R, isOpen_ball⟩
      (hasWeakLineDerivOn_c1_on ⟨ball 0 R, isOpen_ball⟩ (η.contDiff (n := 1)).contDiffOn j) hw_wd
      η.continuous.continuousOn (hdu_c i) (fun K hK _ ↦ memLp_two_restrict_of_continuousOn hK
        (((η.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply
          continuous_const).continuousOn)
      (fun K _ hKR ↦ hw_lp.mono_measure (Measure.restrict_mono hKR le_rfl))
    have heq : (fun x ↦ fderiv ℝ (fun y ↦ η y * u y) x eᵢ) =
        fun x ↦ fderiv ℝ (η : 𝔼[n] → ℝ) x eᵢ * u x + η x * fderiv ℝ u x eᵢ := by
      ext x; by_cases hx : x ∈ ball (0 : 𝔼[n]) R
      · have hη_d := ((η.contDiff (n := 1)).differentiable one_ne_zero x).hasFDerivAt
        have hu_d := ((hu.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
          one_ne_zero).hasFDerivAt
        change fderiv ℝ ((η : 𝔼[n] → ℝ) * u) x eᵢ = _; rw [(hη_d.mul hu_d).fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul]; ring
      · have hev_η : (η : 𝔼[n] → ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp
          fun hm ↦ hx (closedBall_subset_ball hηR (hη_supp hm))
        have hev_p : (fun y ↦ η y * u y) =ᶠ[𝓝 x] fun _ ↦ 0 :=
          hev_η.mono fun y (hy : η y = 0) ↦ by dsimp only; simp [hy]
        simp [hev_η.eq_of_nhds, hev_η.fderiv_eq, hev_p.fderiv_eq]
    rw [heq]; exact hwd_A.add hwd_B
  have hsupp_wCut : tsupport (cutoffSecond η u i j w) ⊆ closedBall (0 : 𝔼[n]) η.rOut :=
    closure_minimal (fun x hx ↦ by_contra fun hnot ↦ hx <| by
      dsimp only [cutoffSecond]
      rw [hz_out hη_supp hnot, show (fderiv ℝ (η : 𝔼[n] → ℝ) x) (PiLp.single 2 i 1) = 0 from
        hz_out (hts_dη i) hnot, show (fderiv ℝ (η : 𝔼[n] → ℝ) x) (PiLp.single 2 j 1) = 0 from
        hz_out (hts_dη j) hnot, show fderiv ℝ (fun y ↦ fderiv ℝ (η : 𝔼[n] → ℝ) y
          (PiLp.single 2 i 1)) x (PiLp.single 2 j 1) = 0 from hz_out hts_ddη hnot]; ring)
      isClosed_closedBall
  exact ⟨hball_eq, hwCut_lp, hasWeakLineDerivOn_top_of_tsupport_subset_ball
    (η.rIn_pos.trans η.rIn_lt_rOut) hηR hwd_ball
    (tsupport_fderiv_apply_subset isClosed_closedBall (tsupport_mul_subset_left.trans hη_supp))
    hsupp_wCut⟩

private lemma fderiv_fderiv_bump_symm {n : ℕ} (η : ContDiffBump (0 : 𝔼[n])) (x v w : 𝔼[n]) :
    fderiv ℝ (fun y ↦ fderiv ℝ (η : 𝔼[n] → ℝ) y v) x w =
      fderiv ℝ (fun y ↦ fderiv ℝ (η : 𝔼[n] → ℝ) y w) x v := by
  have h2 : ContDiff ℝ 2 (η : 𝔼[n] → ℝ) := η.contDiff (n := 2)
  have hsymm := ((h2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq w v
  have hclm : ∀ z : 𝔼[n], fderiv ℝ (fun y ↦ fderiv ℝ (η : 𝔼[n] → ℝ) y z) x =
      (ContinuousLinearMap.apply ℝ ℝ z).comp (fderiv ℝ (fderiv ℝ (η : 𝔼[n] → ℝ)) x) := fun z ↦
    ((ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp x
      ((h2.fderiv_right le_rfl).differentiable one_ne_zero x).hasFDerivAt).fderiv
  rw [hclm v, hclm w]; simpa using hsymm

private lemma integrableOn_sphere_of_continuousOn {n : ℕ} (hn : 1 ≤ n) {R r : ℝ}
    (hr : r ∈ Ioo 0 R) {q : 𝔼[n] → ℝ} (hq : ContinuousOn q (ball 0 R)) :
    IntegrableOn q (sphere 0 r) μHE[n - 1] := by
  have : NeZero n := ⟨by omega⟩
  have hfin : μHE[n - 1] (sphere (0 : 𝔼[n]) r) < ⊤ := by
    have h := TauCeti.euclideanHausdorffMeasure_sphere (0 : 𝔼[n]) hr.1
    rw [finrank_euclideanSpace, Fintype.card_fin] at h; rw [h]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_ne_top n).lt_top
      measure_ball_lt_top) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure ((μHE[n - 1] : Measure (𝔼[n])).restrict (sphere 0 r)) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  have hcont_s : ContinuousOn q (sphere 0 r) := hq.mono (sphere_subset_ball hr.2)
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : 𝔼[n]) r).exists_bound_of_continuousOn hcont_s
  exact (MemLp.of_bound (hcont_s.aestronglyMeasurable isClosed_sphere.measurableSet) B
    (ae_restrict_of_forall_mem isClosed_sphere.measurableSet hB)).integrable le_rfl

private lemma sq_integral_mul_le_integral_sq_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  set A := ∫ x, f x ^ 2 ∂μ; set B := ∫ x, f x * g x ∂μ; set C := ∫ x, g x ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := fun t ↦ by
    have hnn : 0 ≤ ∫ x, (f x + t * g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hs1 := integral_add (f := fun x ↦ f x ^ 2 + (2 * t) * (f x * g x))
      (g := fun x ↦ t ^ 2 * g x ^ 2) (hf2.add (hfg.const_mul (2 * t))) (hg2.const_mul (t ^ 2))
    rw [show (fun x ↦ (f x + t * g x) ^ 2) = fun x ↦
        (f x ^ 2 + (2 * t) * (f x * g x)) + t ^ 2 * g x ^ 2 from by ext x; ring,
      hs1, integral_add hf2 (hfg.const_mul (2 * t)), integral_const_mul,
      integral_const_mul] at hnn; linarith
  by_cases hC0 : C = 0
  · by_contra hlt; push Not at hlt
    have hB0 : B ≠ 0 := fun h0 ↦ by simp [h0, hC0] at hlt
    have hq := hquad (-(A + 1) / (2 * B))
    rw [hC0, mul_zero, add_zero, show 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) by
      field_simp [hB0]] at hq; linarith
  · have hC_pos : 0 < C := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hC0)
    have hmul := mul_le_mul_of_nonneg_left (hquad (-B / C)) hC_pos.le
    rw [show C * (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) = A * C - B ^ 2 by
      field_simp [hC0]; ring] at hmul; linarith

private lemma hasDerivAt_ball_integral_of_continuousOn {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {f : 𝔼[n] → ℝ} (hf : ContinuousOn f (ball 0 R)) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in ball (0 : 𝔼[n]) t, f x)
      (∫ x in sphere (0 : 𝔼[n]) r, f x ∂μHE[n - 1]) r := by
  let η : ContDiffBump (0 : 𝔼[n]) :=
    ⟨(2 * r + R) / 3, (r + 2 * R) / 3, by linarith [hr.1, hr.2], by linarith [hr.2]⟩
  let fCut : 𝔼[n] → ℝ := fun x ↦ η x * f x
  have hfCut_c : Continuous fCut :=
    continuous_bump_mul_of_continuousOn η (by change (r + 2 * R) / 3 < R; linarith [hr.2]) hf
  have hφ_c : Continuous (fun t : ℝ ↦ t ^ (n - 1) * ∫ z : sphere (0 : 𝔼[n]) 1, fCut (t • z.1)
      ∂(volume : Measure (𝔼[n])).toSphere) :=
    (continuous_pow (n - 1)).mul (TauCeti.continuous_sphere_integral_of_continuous hfCut_c)
  rw [setIntegral_congr_fun isClosed_sphere.measurableSet (g := fCut) fun x hx ↦ by
      simp [fCut, η.one_of_mem_closedBall (closedBall_subset_closedBall
        (by change r ≤ (2 * r + R) / 3; linarith [hr.2]) (sphere_subset_closedBall hx))],
    setIntegral_sphere_zero_eq_toSphere hn hr.1 fCut]
  refine (intervalIntegral.integral_hasDerivAt_right (hφ_c.intervalIntegrable 0 r)
    (hφ_c.stronglyMeasurableAtFilter volume (𝓝 r))
    hφ_c.continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 (by linarith [hr.2] : r < (2 * r + R) / 3)] with t ht
  rw [setIntegral_congr_fun measurableSet_ball (g := fCut) fun x hx ↦ by
    simp [fCut, η.one_of_mem_closedBall (closedBall_subset_closedBall ht.2.le
      (ball_subset_closedBall hx))]]
  simpa [ball_zero] using TauCeti.setIntegral_ball_sub_eq_intervalIntegral hn le_rfl ht.1.le
    ((hfCut_c.continuousOn.integrableOn_compact (isCompact_closedBall 0 t)).mono_set
      ball_subset_closedBall)

private lemma hasDerivAt_sphereHeight_of_contDiffOn {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {f : 𝔼[n] → ℝ} (hf : ContDiffOn ℝ 1 f (ball 0 R)) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt (sphereHeightEnergy f 0) (((n : ℝ) - 1) / r * sphereHeightEnergy f 0 r +
        2 * r⁻¹ * ∫ x in sphere (0 : 𝔼[n]) r, f x * ⟪x, ∇ f x⟫_ℝ ∂μHE[n - 1]) r := by
  let η : ContDiffBump (0 : 𝔼[n]) :=
    ⟨(2 * r + R) / 3, (r + 2 * R) / 3, by linarith [hr.1, hr.2], by linarith [hr.2]⟩
  let fCut : 𝔼[n] → ℝ := fun x ↦ η x * f x
  have hH_eq : ∀ᶠ t in 𝓝 r, sphereHeightEnergy f 0 t =
      t ^ (n - 1) * ∫ z : sphere (0 : 𝔼[n]) 1, fCut (t • z.1) ^ 2
        ∂(volume : Measure (𝔼[n])).toSphere := by
    filter_upwards [Ioo_mem_nhds hr.1 (by linarith [hr.2] : r < (2 * r + R) / 3)] with t ht
    rw [sphereHeightEnergy_def, ← setIntegral_sphere_zero_eq_toSphere hn ht.1 (fun x ↦ fCut x ^ 2)]
    exact setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by
      simp [fCut, η.one_of_mem_closedBall (closedBall_subset_closedBall ht.2.le
        (sphere_subset_closedBall hx))]
  have hx_in : ∀ x ∈ sphere (0 : 𝔼[n]) r, x ∈ ball (0 : 𝔼[n]) η.rIn := fun x hx ↦ by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hx]; change r < (2 * r + R) / 3
    linarith [hr.2]
  refine (((hasDerivAt_pow (n - 1) r).mul (TauCeti.hasDerivAt_sphere_sq_integral
    (contDiff_bump_mul_of_contDiffOn η (by change (r + 2 * R) / 3 < R; linarith [hr.2]) hf) r))
    |>.congr_of_eventuallyEq hH_eq).congr_deriv ?_
  rw [sphereHeightEnergy_def,
    setIntegral_congr_fun isClosed_sphere.measurableSet (f := fun x ↦ f x ^ 2)
      (g := fun x ↦ fCut x ^ 2) fun x hx ↦ by
        conv_lhs => dsimp only; rw [← (cutoff_grad_eq_on_ball η f (hx_in x hx)).1],
    setIntegral_congr_fun isClosed_sphere.measurableSet (f := fun x ↦ f x * ⟪x, ∇ f x⟫_ℝ)
      (g := fun x ↦ fCut x * ⟪x, ∇ fCut x⟫_ℝ) fun x hx ↦ by
        obtain ⟨h1, h2⟩ := cutoff_grad_eq_on_ball η f (hx_in x hx)
        conv_lhs => dsimp only; rw [← h1, ← h2],
    setIntegral_sphere_zero_eq_toSphere hn hr.1 (fun x ↦ fCut x ^ 2),
    setIntegral_sphere_zero_eq_toSphere hn hr.1 (fun x ↦ fCut x * ⟪x, ∇ fCut x⟫_ℝ)]
  simp_rw [show ∀ z : sphere (0 : 𝔼[n]) 1, fCut (r • z.1) * ⟪r • z.1, ∇ fCut (r • z.1)⟫_ℝ =
      r * (fCut (r • z.1) * ⟪∇ fCut (r • z.1), z.1⟫_ℝ) from fun z ↦ by
    rw [real_inner_smul_left, real_inner_comm]; ring, MeasureTheory.integral_const_mul]
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hder_pow : ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) = ((n : ℝ) - 1) / r * r ^ (n - 1) := by
    cases hnm : n - 1 with
    | zero => simp [← hn1, hnm]
    | succ k => rw [Nat.add_sub_cancel, pow_succ' r k,
        show ((k + 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [← hnm, hn1]]; field_simp [hr.1.ne']
  rw [hder_pow]; simp_rw [fCut, mul_pow]; field_simp [hr.1.ne']

private lemma radial_integral_x_inner_grad {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {u : 𝔼[n] → ℝ} (hu : ContDiffOn ℝ 1 u (ball 0 R)) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    ∫ x in ball (0 : 𝔼[n]) r, (⟪x, ∇ u x⟫_ℝ + (n : ℝ) * u x) =
      r * ∫ x in sphere (0 : 𝔼[n]) r, u x ∂μHE[n - 1] := by
  let η : ContDiffBump (0 : 𝔼[n]) :=
    ⟨(2 * r + R) / 3, (r + 2 * R) / 3, by linarith [hr.1, hr.2], by linarith [hr.2]⟩
  let uCut : 𝔼[n] → ℝ := fun x ↦ η x * u x
  have huCut_cd : ContDiff ℝ 1 uCut :=
    contDiff_bump_mul_of_contDiffOn η (by change (r + 2 * R) / 3 < R; linarith [hr.2]) hu
  have hwd : ∀ i : Fin n, TauCeti.HasWeakLineDerivOn volume (⊤ : TopologicalSpace.Opens (𝔼[n]))
        (fun x ↦ ((fun y ↦ uCut y • y) x).ofLp i)
        (fun x ↦ fderiv ℝ uCut x (PiLp.single 2 i (1 : ℝ)) * x.ofLp i + uCut x)
        (PiLp.single 2 i (1 : ℝ)) := fun i ↦ by
    have hcd : ContDiff ℝ 1 (fun x : 𝔼[n] ↦ uCut x * x.ofLp i) :=
      huCut_cd.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.of_le (WithTop.coe_le_coe.mpr le_top))
    refine (hasWeakLineDerivOn_c1_on ⊤ hcd.contDiffOn i).congr_ae_deriv
      (Eventually.of_forall fun x ↦ ?_)
    have hmul := (huCut_cd.differentiable one_ne_zero x).hasFDerivAt.mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    dsimp only; rw [show (fun y : 𝔼[n] ↦ uCut y * y.ofLp i) =
      uCut * ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) from rfl, hmul.fderiv]
    simp only [add_apply, smul_apply, show (EuclideanSpace.proj (𝕜 := ℝ) i)
      (PiLp.single 2 i (1 : ℝ)) = 1 from by simp, smul_eq_mul,
      show (EuclideanSpace.proj (𝕜 := ℝ) i) x = x.ofLp i from rfl]; ring
  have hdiv := TauCeti.radial_divergence_ball_of_coord_weak_derivs hn
    (huCut_cd.continuous.smul continuous_id) hwd hr.1
  have hsum : (fun x : 𝔼[n] ↦ ∑ i : Fin n, (fderiv ℝ uCut x (PiLp.single 2 i (1 : ℝ)) * x.ofLp i +
      uCut x)) = fun x ↦ ⟪x, ∇ uCut x⟫_ℝ + (n : ℝ) * uCut x := by
    ext x; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      PiLp.inner_apply]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← gradient_apply_single uCut x i, RCLike.inner_apply, conj_trivial]
  rw [hsum] at hdiv
  rw [setIntegral_congr_fun measurableSet_ball (f := fun x ↦ ⟪x, ∇ u x⟫_ℝ + (n : ℝ) * u x)
      (g := fun x ↦ ⟪x, ∇ uCut x⟫_ℝ + (n : ℝ) * uCut x) fun x hx ↦ by
        obtain ⟨h1, h2⟩ := cutoff_grad_eq_on_ball η u
          (ball_subset_ball (by change r ≤ (2 * r + R) / 3; linarith [hr.2]) hx)
        dsimp only; rw [← h1, ← h2],
    setIntegral_congr_fun isClosed_sphere.measurableSet (f := u) (g := uCut) fun x hx ↦
      (cutoff_grad_eq_on_ball η u (by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hx]; change r < (2 * r + R) / 3
        linarith [hr.2])).1.symm,
    hdiv, setIntegral_sphere_zero_eq_toSphere hn hr.1 uCut]
  simp_rw [show ∀ z : sphere (0 : 𝔼[n]) 1, ⟪(uCut • id) (r • z.1), z.1⟫_ℝ = r * uCut (r • z.1) from
    fun z ↦ by rw [Pi.smul_apply', id_eq, smul_smul, real_inner_smul_left,
      real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp z.2]; ring,
    MeasureTheory.integral_const_mul]; ring

private lemma green_coord_ball {n : ℕ} (hn : 1 ≤ n) {f v : 𝔼[n] → ℝ} {d : Fin n → 𝔼[n] → ℝ}
    (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v)
    (hd_lp : ∀ i K, IsCompact K → MemLp (d i) 2 (volume.restrict K))
    (hd_wd : ∀ i : Fin n, TauCeti.HasWeakLineDerivOn volume (⊤ : TopologicalSpace.Opens (𝔼[n]))
      (fun x ↦ fderiv ℝ v x (PiLp.single 2 i 1)) (d i) (PiLp.single 2 i 1)) {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0 : 𝔼[n]) r, (⟪∇ f x, ∇ v x⟫_ℝ + f x * ∑ i : Fin n, d i x)) =
      r⁻¹ * ∫ x in sphere (0 : 𝔼[n]) r, f x * ⟪x, ∇ v x⟫_ℝ ∂μHE[n - 1] := by
  have hwd_F : ∀ i : Fin n, TauCeti.HasWeakLineDerivOn volume (⊤ : TopologicalSpace.Opens (𝔼[n]))
      (fun x ↦ ((fun y ↦ f y • ∇ v y) x).ofLp i)
      (fun x ↦ fderiv ℝ f x (PiLp.single 2 i 1) * fderiv ℝ v x (PiLp.single 2 i 1) + f x * d i x)
      (PiLp.single 2 i 1) := fun i ↦
    ((hasWeakLineDerivOn_mul_on ⊤ (hasWeakLineDerivOn_c1_on ⊤ hf.contDiffOn i) (hd_wd i)
      hf.continuous.continuousOn ((hv.continuous_fderiv one_ne_zero).clm_apply
        (continuous_const (y := PiLp.single 2 i (1 : ℝ)))).continuousOn
      (fun K hK _ ↦ memLp_two_restrict_of_continuousOn hK
        ((hf.continuous_fderiv one_ne_zero).clm_apply
          (continuous_const (y := PiLp.single 2 i (1 : ℝ)))).continuousOn)
      (fun K hK _ ↦ hd_lp i K hK)).congr_ae
      (Eventually.of_forall fun x ↦ by simp [gradient_apply_single v x i])).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by ring)
  have hdiv := TauCeti.radial_divergence_ball_of_coord_weak_derivs hn
    (hf.continuous.smul (TauCeti.continuous_gradient_of_contDiff hv)) hwd_F hr
  have hsum : ∀ x : 𝔼[n], (∑ i : Fin n, (fderiv ℝ f x (PiLp.single 2 i 1) *
      fderiv ℝ v x (PiLp.single 2 i 1) + f x * d i x)) = ⟪∇ f x, ∇ v x⟫_ℝ + f x * ∑ i, d i x :=
    fun x ↦ by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, PiLp.inner_apply]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← gradient_apply_single v x i, ← gradient_apply_single f x i, RCLike.inner_apply,
          conj_trivial]; ring
  simp_rw [hsum] at hdiv
  rw [hdiv, setIntegral_sphere_zero_eq_toSphere hn hr (fun x ↦ f x * ⟪x, ∇ v x⟫_ℝ)]
  simp_rw [show ∀ z : sphere (0 : 𝔼[n]) 1,
      ⟪(f • ∇ v) (r • z.1), z.1⟫_ℝ = r⁻¹ * (f (r • z.1) * ⟪r • z.1, ∇ v (r • z.1)⟫_ℝ) from
    fun z ↦ by rw [Pi.smul_apply', real_inner_smul_left, real_inner_smul_left, real_inner_comm]
               field_simp [hr.ne'], MeasureTheory.integral_const_mul]; ring

/-- Localized Green identity on `B_r(0)` (`0 < r < R`) for `C¹(B_R(0))` functions `f, v` where
the first coordinate partials of `v` admit `L²(B_R(0))` weak derivatives `d i` on `B_R(0)`. -/
theorem local_green_coord_ball {n : ℕ} (hn : 1 ≤ n) {R : ℝ} {f v : 𝔼[n] → ℝ}
    {d : Fin n → 𝔼[n] → ℝ} (hf : ContDiffOn ℝ 1 f (ball 0 R))
    (hv : ContDiffOn ℝ 1 v (ball 0 R))
    (hd_lp : ∀ i : Fin n, MemLp (d i) 2 (volume.restrict (ball 0 R)))
    (hd_wd : ∀ i : Fin n,
      TauCeti.HasWeakLineDerivOn volume ⟨ball 0 R, isOpen_ball⟩
        (fun x ↦ fderiv ℝ v x (PiLp.single 2 i (1 : ℝ))) (d i) (PiLp.single 2 i (1 : ℝ)))
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    (∫ x in ball (0 : 𝔼[n]) r, (⟪∇ f x, ∇ v x⟫_ℝ + f x * ∑ i : Fin n, d i x)) =
      r⁻¹ * ∫ x in sphere (0 : 𝔼[n]) r, f x * ⟪x, ∇ v x⟫_ℝ ∂μHE[n - 1] := by
  let η : ContDiffBump (0 : 𝔼[n]) :=
    ⟨(2 * r + R) / 3, (r + 2 * R) / 3, by linarith [hr.1, hr.2], by linarith [hr.2]⟩
  have hηR : η.rOut < R := by change (r + 2 * R) / 3 < R; linarith [hr.2]
  have hdCut := fun i : Fin n ↦
    cutoff_second_deriv_memLp_and_weakDeriv η hηR hv (hd_lp i) (hd_wd i)
  have hglobal := green_coord_ball hn (contDiff_bump_mul_of_contDiffOn η hηR hf)
    (contDiff_bump_mul_of_contDiffOn η hηR hv)
    (fun i _ _ ↦ (hdCut i).2.1.mono_measure Measure.restrict_le_self) (fun i ↦ (hdCut i).2.2) hr.1
  have hrη : r < η.rIn := by change r < (2 * r + R) / 3; linarith [hr.2]
  rw [setIntegral_congr_fun measurableSet_ball
      (f := fun x ↦ ⟪∇ f x, ∇ v x⟫_ℝ + f x * ∑ i : Fin n, d i x)
      (g := fun x ↦ ⟪∇ (fun y ↦ η y * f y) x, ∇ (fun y ↦ η y * v y) x⟫_ℝ +
        (η x * f x) * ∑ i : Fin n, cutoffSecond η v i i (d i) x) fun x hx ↦ by
      have hx1 : x ∈ ball (0 : 𝔼[n]) η.rIn := ball_subset_ball hrη.le hx
      obtain ⟨hf1, hf2⟩ := cutoff_grad_eq_on_ball η f hx1
      obtain ⟨_, hv2⟩ := cutoff_grad_eq_on_ball η v hx1
      conv_lhs => dsimp only; rw [← hf1, ← hf2, ← hv2,
        Finset.sum_congr rfl fun i _ ↦ ((hdCut i).1 x hx1).symm],
    setIntegral_congr_fun isClosed_sphere.measurableSet
      (f := fun x ↦ f x * ⟪x, ∇ v x⟫_ℝ)
      (g := fun x ↦ (η x * f x) * ⟪x, ∇ (fun y ↦ η y * v y) x⟫_ℝ) fun x hx ↦ by
      have hx1 : x ∈ ball (0 : 𝔼[n]) η.rIn := by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hx]; exact hrη
      obtain ⟨hf1, _⟩ := cutoff_grad_eq_on_ball η f hx1
      obtain ⟨_, hv2⟩ := cutoff_grad_eq_on_ball η v hx1
      conv_lhs => dsimp only; rw [← hf1, ← hv2]]
  exact hglobal

/-- Localized Rellich identity on `B_r(0)` (`0 < r < R`) for `u ∈ C¹(B_R(0))` with symmetric
`L²(B_R(0))` weak Hessian `g`. -/
theorem local_rellich_ball_identity {n : ℕ} (hn : 1 ≤ n) {R : ℝ} {u : 𝔼[n] → ℝ}
    {g : Fin n → Fin n → 𝔼[n] → ℝ} (hu : ContDiffOn ℝ 1 u (ball 0 R))
    (hg_lp : ∀ i j : Fin n, MemLp (g i j) 2 (volume.restrict (ball 0 R)))
    (hg_wd : ∀ i j : Fin n,
      TauCeti.HasWeakLineDerivOn volume ⟨ball 0 R, isOpen_ball⟩
        (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    (hg_symm : ∀ i j : Fin n, g i j =ᵐ[volume.restrict (ball 0 R)] g j i)
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    r * (∫ x in sphere (0 : 𝔼[n]) r, ‖∇ u x‖ ^ 2 ∂μHE[n - 1]) =
      ((n : ℝ) - 2) * (∫ x in ball (0 : 𝔼[n]) r, ‖∇ u x‖ ^ 2) +
      2 * r⁻¹ * (∫ x in sphere (0 : 𝔼[n]) r, ⟪x, ∇ u x⟫_ℝ ^ 2 ∂μHE[n - 1]) -
      2 * (∫ x in ball (0 : 𝔼[n]) r, ⟪x, ∇ u x⟫_ℝ * ∑ i : Fin n, g i i x) := by
  let η : ContDiffBump (0 : 𝔼[n]) :=
    ⟨(2 * r + R) / 3, (r + 2 * R) / 3, by linarith [hr.1, hr.2], by linarith [hr.2]⟩
  have hηR : η.rOut < R := by change (r + 2 * R) / 3 < R; linarith [hr.2]
  have hgCut := fun i j : Fin n ↦
    cutoff_second_deriv_memLp_and_weakDeriv η hηR hu (hg_lp i j) (hg_wd i j)
  have hgCut_symm : ∀ i j : Fin n,
      cutoffSecond η u i j (g i j) =ᵐ[volume] cutoffSecond η u j i (g j i) := fun i j ↦
    ((ae_restrict_iff' measurableSet_ball).mp (hg_symm i j)).mono fun x hx ↦ by
      have hη_symm : η x * g i j x = η x * g j i x := by
        by_cases hbx : x ∈ ball (0 : 𝔼[n]) R
        · rw [hx hbx]
        · have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
            hbx (closedBall_subset_ball hηR (by rwa [η.tsupport_eq] at hm))
          rw [h0, zero_mul, zero_mul]
      dsimp only [cutoffSecond]
      rw [fderiv_fderiv_bump_symm η x (PiLp.single 2 i 1) (PiLp.single 2 j 1), hη_symm]; ring
  have hrell := TauCeti.rellich_ball_identity hn (contDiff_bump_mul_of_contDiffOn η hηR hu)
    (fun i j ↦ (hgCut i j).2.1) (fun i j ↦ (hgCut i j).2.2) hgCut_symm hr.1
  have hrη : r < η.rIn := by change r < (2 * r + R) / 3; linarith [hr.2]
  have hz_in : ∀ z : sphere (0 : 𝔼[n]) 1, r • z.1 ∈ ball (0 : 𝔼[n]) η.rIn := fun z ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le,
      mem_sphere_zero_iff_norm.mp z.2, mul_one]; exact hrη
  rw [setIntegral_sphere_zero_eq_toSphere hn hr.1 (fun x ↦ ‖∇ u x‖ ^ 2),
    show (∫ z : sphere (0 : 𝔼[n]) 1, ‖∇ u (r • z.1)‖ ^ 2 ∂(volume : Measure (𝔼[n])).toSphere) =
      ∫ z : sphere (0 : 𝔼[n]) 1, ‖∇ (fun y ↦ η y * u y) (r • z.1)‖ ^ 2
        ∂(volume : Measure (𝔼[n])).toSphere from integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [← (cutoff_grad_eq_on_ball η u (hz_in z)).2]),
    setIntegral_sphere_zero_eq_toSphere hn hr.1 (fun x ↦ ⟪x, ∇ u x⟫_ℝ ^ 2),
    show 2 * r⁻¹ * (r ^ (n - 1) * ∫ z : sphere (0 : 𝔼[n]) 1, ⟪r • z.1, ∇ u (r • z.1)⟫_ℝ ^ 2
        ∂(volume : Measure (𝔼[n])).toSphere) =
      2 * r * (r ^ (n - 1) * ∫ z : sphere (0 : 𝔼[n]) 1,
        ⟪∇ (fun y ↦ η y * u y) (r • z.1), z.1⟫_ℝ ^ 2 ∂(volume : Measure (𝔼[n])).toSphere) from by
      simp_rw [show ∀ z : sphere (0 : 𝔼[n]) 1, ⟪r • z.1, ∇ u (r • z.1)⟫_ℝ ^ 2 =
          r ^ 2 * ⟪∇ (fun y ↦ η y * u y) (r • z.1), z.1⟫_ℝ ^ 2 from fun z ↦ by
        rw [← (cutoff_grad_eq_on_ball η u (hz_in z)).2, real_inner_smul_left, real_inner_comm]
        ring, MeasureTheory.integral_const_mul]; field_simp [hr.1.ne'],
    setIntegral_congr_fun measurableSet_ball (f := fun x ↦ ‖∇ u x‖ ^ 2)
      (g := fun x ↦ ‖∇ (fun y ↦ η y * u y) x‖ ^ 2) fun x hx ↦ by
      dsimp only; rw [← (cutoff_grad_eq_on_ball η u (ball_subset_ball hrη.le hx)).2],
    setIntegral_congr_fun measurableSet_ball (f := fun x ↦ ⟪x, ∇ u x⟫_ℝ * ∑ i : Fin n, g i i x)
      (g := fun x ↦ ⟪x, ∇ (fun y ↦ η y * u y) x⟫_ℝ *
        ∑ i : Fin n, cutoffSecond η u i i (g i i) x) fun x hx ↦ by
      have hx1 : x ∈ ball (0 : 𝔼[n]) η.rIn := ball_subset_ball hrη.le hx
      dsimp only; rw [← (cutoff_grad_eq_on_ball η u hx1).2,
        Finset.sum_congr rfl fun i _ ↦ ((hgCut i i).1 x hx1).symm]]
  exact hrell

private lemma c2_ball_hessian_weakDeriv {n : ℕ} {R R' : ℝ} (hR'R : R' < R) {v : 𝔼[n] → ℝ}
    (hv : ContDiffOn ℝ 2 v (ball 0 R)) :
    let g : Fin n → Fin n → 𝔼[n] → ℝ := fun i j x ↦
      fderiv ℝ (fun y ↦ fderiv ℝ v y (PiLp.single 2 i 1)) x (PiLp.single 2 j 1)
    (∀ i j : Fin n, MemLp (g i j) 2 (volume.restrict (ball 0 R'))) ∧
    (∀ i j : Fin n, TauCeti.HasWeakLineDerivOn volume ⟨ball 0 R', isOpen_ball⟩
      (fun x ↦ fderiv ℝ v x (PiLp.single 2 i 1)) (g i j) (PiLp.single 2 j 1)) ∧
    (∀ i j : Fin n, g i j =ᵐ[volume.restrict (ball 0 R')] g j i) ∧
    (∀ x ∈ ball (0 : 𝔼[n]) R', ∑ i : Fin n, g i i x = Δ v x) := by
  intro g
  have hfd_eq : ContDiffOn ℝ 1 (fderiv ℝ v) (ball 0 R) :=
    (hv.fderivWithin isOpen_ball.uniqueDiffOn le_rfl).congr fun y hy ↦
      (fderivWithin_of_isOpen isOpen_ball hy).symm
  have hcd1 : ∀ i : Fin n,
      ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ v y (PiLp.single 2 i 1)) (ball 0 R) := fun i ↦
    hfd_eq.clm_apply contDiffOn_const
  refine ⟨fun i j ↦ ?_, fun i j ↦ hasWeakLineDerivOn_c1_on ⟨ball 0 R', isOpen_ball⟩
      ((hcd1 i).mono (ball_subset_ball hR'R.le)) j, fun i j ↦ ?_, fun x hx ↦ ?_⟩
  · have hcont : ContinuousOn (g i j) (closedBall 0 R') := fun x hx ↦
      (((hcd1 i).contDiffAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball hR'R hx))).continuousAt_fderiv one_ne_zero |>.clm_apply
        continuousAt_const).continuousWithinAt
    exact (memLp_two_restrict_of_continuousOn (isCompact_closedBall 0 R') hcont).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  · refine (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦ ?_)
    have hxR : x ∈ ball (0 : 𝔼[n]) R := ball_subset_ball hR'R.le hx
    have hsym := ((hv.contDiffAt (isOpen_ball.mem_nhds hxR)).isSymmSndFDerivAt (by simp)).eq
      (PiLp.single 2 j 1) (PiLp.single 2 i 1)
    have hclm : ∀ z : 𝔼[n], fderiv ℝ (fun y ↦ fderiv ℝ v y z) x =
        (ContinuousLinearMap.apply ℝ ℝ z).comp (fderiv ℝ (fderiv ℝ v) x) := fun z ↦
      ((ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp x
        ((hfd_eq.contDiffAt (isOpen_ball.mem_nhds hxR)).differentiableAt
          one_ne_zero).hasFDerivAt).fderiv
    dsimp only [g]; rw [hclm (PiLp.single 2 i 1), hclm (PiLp.single 2 j 1)]; simpa using hsym
  · have hdiff : DifferentiableAt ℝ (fderiv ℝ v) x :=
      (hfd_eq.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hR'R.le hx))).differentiableAt
        one_ne_zero
    simpa [g, EuclideanSpace.basisFun_apply] using
      (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff).symm

private lemma green_mul_smooth_ball {n : ℕ} (hn : 1 ≤ n) {R : ℝ} {f v : 𝔼[n] → ℝ}
    (hf : ContDiffOn ℝ 1 f (ball 0 R)) (hv : ContDiffOn ℝ 2 v (ball 0 R))
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    (∫ x in ball (0 : 𝔼[n]) r, (⟪∇ f x, ∇ v x⟫_ℝ + f x * Δ v x)) =
      r⁻¹ * ∫ x in sphere (0 : 𝔼[n]) r, f x * ⟪x, ∇ v x⟫_ℝ ∂μHE[n - 1] := by
  let R' : ℝ := (r + R) / 2
  have hR'R : R' < R := by dsimp [R']; linarith [hr.2]
  have hrR' : r ∈ Ioo 0 R' := ⟨hr.1, by dsimp [R']; linarith [hr.2]⟩
  obtain ⟨hg_lp, hg_wd, _, hlap⟩ := c2_ball_hessian_weakDeriv hR'R hv
  have h := local_green_coord_ball hn (hf.mono (ball_subset_ball hR'R.le))
    ((hv.mono (ball_subset_ball hR'R.le)).of_le one_le_two)
    (fun i ↦ hg_lp i i) (fun i ↦ hg_wd i i) hrR'
  rw [← h]; exact setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
    rw [hlap x (ball_subset_ball hrR'.2.le hx)]

/-- Localized `C¹ ∩ W^{2,2}` normalized obstacle hypothesis on `B_R(0) ⊆ ℝⁿ`: `u ≥ 0` is `C¹` on
`B_R(0)` with symmetric `L²(B_R(0))` weak Hessian `g` whose trace equals `1_{u > 0}` a.e. -/
structure IsWeakObstacleW22 {n : ℕ} (R : ℝ) (u : 𝔼[n] → ℝ)
    (g : Fin n → Fin n → 𝔼[n] → ℝ) : Prop where
  /-- Positivity of the ball radius `R`. -/
  radius_pos : 0 < R
  /-- Continuous differentiability of `u` on `B_R(0)`. -/
  contDiffOn_one : ContDiffOn ℝ 1 u (ball 0 R)
  /-- Nonnegativity of `u` on `B_R(0)`. -/
  nonneg : ∀ x ∈ ball 0 R, 0 ≤ u x
  /-- Square-integrability of every weak second partial derivative `g i j` on `B_R(0)`. -/
  hessian_memLp : ∀ i j : Fin n, MemLp (g i j) 2 (volume.restrict (ball 0 R))
  /-- Weak directional derivative identity for `∂_i u` in direction `e_j` on `B_R(0)`. -/
  hessian_weakDeriv : ∀ i j : Fin n,
    TauCeti.HasWeakLineDerivOn volume ⟨ball 0 R, isOpen_ball⟩
      (fun x ↦ fderiv ℝ u x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ))
  /-- Symmetry `g i j = g j i` almost everywhere on `B_R(0)`. -/
  hessian_symm : ∀ i j : Fin n, g i j =ᵐ[volume.restrict (ball 0 R)] g j i
  /-- Normalized obstacle trace identity `∑ i, g i i = 1_{u > 0}` a.e. on `B_R(0)`. -/
  trace_eq_indicator :
    (fun x ↦ ∑ i : Fin n, g i i x) =ᵐ[volume.restrict (ball 0 R)]
      {x | 0 < u x}.indicator (fun _ ↦ (1 : ℝ))

private lemma IsWeakObstacleW22.gradient_eq_zero_of_eq_zero {n : ℕ} {R : ℝ}
    {u : 𝔼[n] → ℝ} {g : Fin n → Fin n → 𝔼[n] → ℝ}
    (hu : IsWeakObstacleW22 R u g) {x : 𝔼[n]} (hx : x ∈ ball 0 R) (hx0 : u x = 0) :
    ∇ u x = 0 := by
  have hmin : IsLocalMin u x := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy; simpa [hx0] using hu.nonneg y hy
  ext i; rw [gradient_apply_single, hmin.fderiv_eq_zero]; simp

private lemma obstacle_green_pair {n : ℕ} (hn : 1 ≤ n) {R : ℝ} {f u : 𝔼[n] → ℝ}
    {g : Fin n → Fin n → 𝔼[n] → ℝ} (hf : ContDiffOn ℝ 1 f (ball 0 R))
    (hu : IsWeakObstacleW22 R u g) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    (∫ x in ball (0 : 𝔼[n]) r, (⟪∇ f x, ∇ u x⟫_ℝ +
        f x * ({y | 0 < u y}.indicator (fun _ ↦ (1 : ℝ)) x))) =
      r⁻¹ * ∫ x in sphere (0 : 𝔼[n]) r, f x * ⟪x, ∇ u x⟫_ℝ ∂μHE[n - 1] := by
  have h := local_green_coord_ball hn hf hu.contDiffOn_one (fun i ↦ hu.hessian_memLp i i)
    (fun i ↦ hu.hessian_weakDeriv i i) hr
  have hae_r : (fun x ↦ ∑ i : Fin n, g i i x) =ᵐ[volume.restrict (ball 0 r)]
      {y | 0 < u y}.indicator (fun _ ↦ (1 : ℝ)) :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr.2.le) hu.trace_eq_indicator
  have hae : (fun x ↦ ⟪∇ f x, ∇ u x⟫_ℝ + f x * ∑ i, g i i x) =ᵐ[volume.restrict (ball 0 r)]
      fun x ↦ ⟪∇ f x, ∇ u x⟫_ℝ + f x * ({y | 0 < u y}.indicator (fun _ ↦ (1 : ℝ)) x) :=
    hae_r.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
  rwa [setIntegral_congr_ae measurableSet_ball ((ae_restrict_iff' measurableSet_ball).mp hae)] at h

private lemma obstacle_green_ball {n : ℕ} (hn : 1 ≤ n) {R : ℝ} {u : 𝔼[n] → ℝ}
    {g : Fin n → Fin n → 𝔼[n] → ℝ} (hu : IsWeakObstacleW22 R u g) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    (∫ x in ball (0 : 𝔼[n]) r, ‖∇ u x‖ ^ 2) + (∫ x in ball (0 : 𝔼[n]) r, u x) =
      r⁻¹ * ∫ x in sphere (0 : 𝔼[n]) r, u x * ⟪x, ∇ u x⟫_ℝ ∂μHE[n - 1] := by
  have h := obstacle_green_pair hn hu.contDiffOn_one hu hr
  have heq : ∫ x in ball (0 : 𝔼[n]) r, (⟪∇ u x, ∇ u x⟫_ℝ +
      u x * ({y | 0 < u y}.indicator (fun _ ↦ (1 : ℝ)) x)) =
      ∫ x in ball (0 : 𝔼[n]) r, (‖∇ u x‖ ^ 2 + u x) :=
    setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
      rw [real_inner_self_eq_norm_sq]; by_cases hpos : 0 < u x
      · have hmem : x ∈ {y : 𝔼[n] | 0 < u y} := hpos; simp [Set.indicator_of_mem hmem]
      · simp [le_antisymm (not_lt.mp hpos) (hu.nonneg x (ball_subset_ball hr.2.le hx))]
  have hgu_c : ContinuousOn (∇ u) (ball 0 R) :=
    continuousOn_gradient_of_contDiffOn isOpen_ball hu.contDiffOn_one
  have hgu2 : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) (ball (0 : 𝔼[n]) r) volume :=
    ((hgu_c.norm.pow 2).mono (closedBall_subset_ball hr.2)).integrableOn_compact
      (isCompact_closedBall 0 r) |>.mono_set ball_subset_closedBall
  have hu_i : IntegrableOn u (ball (0 : 𝔼[n]) r) volume :=
    (hu.contDiffOn_one.continuousOn.mono (closedBall_subset_ball hr.2)).integrableOn_compact
      (isCompact_closedBall 0 r) |>.mono_set ball_subset_closedBall
  rw [heq, integral_add hgu2 hu_i] at h; exact h

/-- Exact derivative formula for the Weiss `2`-homogeneous energy `W_{2,1}(r, u; 0)` on
`r ∈ (0, R)` for a localized `C¹ ∩ W^{2,2}(B_R(0))` obstacle solution. -/
theorem hasDerivAt_weissFunctional_two {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {u : 𝔼[n] → ℝ} {g : Fin n → Fin n → 𝔼[n] → ℝ}
    (hu : IsWeakObstacleW22 R u g) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt (weissFunctional 2 1 u 0) (2 * r ^ (-(n : ℝ) - 4) *
        ∫ x in sphere (0 : 𝔼[n]) r, (⟪x, ∇ u x⟫_ℝ - 2 * u x) ^ 2 ∂μHE[n - 1]) r := by
  have hu_c : ContinuousOn u (ball 0 R) := hu.contDiffOn_one.continuousOn
  have hgu_c : ContinuousOn (∇ u) (ball 0 R) :=
    continuousOn_gradient_of_contDiffOn isOpen_ball hu.contDiffOn_one
  have int_b : ∀ {q : 𝔼[n] → ℝ}, ContinuousOn q (ball 0 R) → IntegrableOn q (ball 0 r) :=
    fun hq ↦ ((hq.mono (closedBall_subset_ball hr.2)).integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have int_s : ∀ {q : 𝔼[n] → ℝ}, ContinuousOn q (ball 0 R) →
      IntegrableOn q (sphere 0 r) μHE[n - 1] := integrableOn_sphere_of_continuousOn hn hr
  have hgreen := obstacle_green_ball hn hu hr
  have hrell_raw := local_rellich_ball_identity hn hu.contDiffOn_one hu.hessian_memLp
    hu.hessian_weakDeriv hu.hessian_symm hr
  have hxtr : (fun x ↦ ⟪x, ∇ u x⟫_ℝ * ∑ i : Fin n, g i i x) =ᵐ[volume.restrict (ball 0 r)]
      fun x ↦ ⟪x, ∇ u x⟫_ℝ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr.2.le)
      hu.trace_eq_indicator, ae_restrict_mem measurableSet_ball] with x hx hxb
    rw [hx]; by_cases hpos : 0 < u x
    · simp [Set.indicator_of_mem, hpos]
    · simp [hu.gradient_eq_zero_of_eq_zero (ball_subset_ball hr.2.le hxb)
        (le_antisymm (not_lt.mp hpos) (hu.nonneg x (ball_subset_ball hr.2.le hxb)))]
  have hrad_u := radial_integral_x_inner_grad hn hu.contDiffOn_one hr
  have hb_xu : IntegrableOn (fun x ↦ ⟪x, ∇ u x⟫_ℝ) (ball 0 r) :=
    int_b (continuousOn_id.inner hgu_c)
  rw [integral_add hb_xu ((int_b hu_c).const_mul (n : ℝ)), integral_const_mul] at hrad_u
  have hrell : r * (∫ x in sphere (0 : 𝔼[n]) r, ‖∇ u x‖ ^ 2 ∂μHE[n - 1]) =
      ((n : ℝ) - 2) * (∫ x in ball (0 : 𝔼[n]) r, ‖∇ u x‖ ^ 2) +
      2 * r⁻¹ * (∫ x in sphere (0 : 𝔼[n]) r, ⟪x, ∇ u x⟫_ℝ ^ 2 ∂μHE[n - 1]) +
      2 * (n : ℝ) * (∫ x in ball (0 : 𝔼[n]) r, u x) -
      2 * r * (∫ x in sphere (0 : 𝔼[n]) r, u x ∂μHE[n - 1]) := by
    rw [setIntegral_congr_ae measurableSet_ball
      ((ae_restrict_iff' measurableSet_ball).mp hxtr)] at hrell_raw; linarith [hrell_raw, hrad_u]
  have hgu2_c : ContinuousOn (fun x ↦ ‖∇ u x‖ ^ 2) (ball 0 R) := hgu_c.norm.pow 2
  have hE_der := hasDerivAt_ball_integral_of_continuousOn hn
    (f := fun x ↦ ‖∇ u x‖ ^ 2 + 2 * 1 * u x)
    (hgu2_c.add ((continuousOn_const.mul continuousOn_const).mul hu_c)) hr
  have hpow1 : HasDerivAt (fun t : ℝ ↦ t ^ (-(n : ℝ) - 2 * 2 + 2))
      ((-(n : ℝ) - 2) * r ^ (-(n : ℝ) - 3)) r := by
    rw [show -(n : ℝ) - 2 * 2 + 2 = -(n : ℝ) - 2 by ring]
    exact (Real.hasDerivAt_rpow_const (x := r) (p := -(n : ℝ) - 2)
      (Or.inl hr.1.ne')).congr_deriv (by congr 2; ring)
  have hinv : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) / t) (-(2 / r ^ 2)) r := by
    simpa [div_eq_mul_inv, pow_two, mul_comm] using (hasDerivAt_inv hr.1.ne').const_mul (2 : ℝ)
  refine (hpow1.mul (hE_der.sub (hinv.mul
    (hasDerivAt_sphereHeight_of_contDiffOn hn hu.contDiffOn_one hr)))).congr_deriv ?_
  simp only [mul_one, Pi.sub_apply, Pi.mul_apply]
  have hs_x2 := int_s ((continuousOn_id.inner hgu_c).pow 2)
  have hs_xu := int_s (hu_c.mul (continuousOn_id.inner hgu_c))
  have hs_u2 := int_s (hu_c.pow 2)
  have hsq_expand : (∫ x in sphere (0 : 𝔼[n]) r, (⟪x, ∇ u x⟫_ℝ - 2 * u x) ^ 2 ∂μHE[n - 1]) =
      (∫ x in sphere 0 r, ⟪x, ∇ u x⟫_ℝ ^ 2 ∂μHE[n - 1]) -
        4 * (∫ x in sphere 0 r, u x * ⟪x, ∇ u x⟫_ℝ ∂μHE[n - 1]) + 4 * sphereHeightEnergy u 0 r := by
    have hs_a := integral_add (Integrable.sub hs_x2 (hs_xu.const_mul 4)) (hs_u2.const_mul 4)
    have hs_b := integral_sub hs_x2 (hs_xu.const_mul 4)
    dsimp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, id_eq] at hs_a hs_b
    rw [show (fun x : 𝔼[n] ↦ (⟪x, ∇ u x⟫_ℝ - 2 * u x) ^ 2) = fun x ↦
        (⟪x, ∇ u x⟫_ℝ ^ 2 - 4 * (u x * ⟪x, ∇ u x⟫_ℝ)) + 4 * u x ^ 2 from by ext x; ring,
      hs_a, hs_b, integral_const_mul, integral_const_mul, sphereHeightEnergy_def]
  rw [integral_add (int_b hgu2_c) ((int_b hu_c).const_mul 2), integral_const_mul,
    integral_add (int_s hgu2_c) ((int_s hu_c).const_mul 2), integral_const_mul, hsq_expand,
    show r ^ (-(n : ℝ) - 3) = r * r ^ (-(n : ℝ) - 4) from by
      rw [← Real.rpow_one_add' hr.1.le (by linarith [Nat.cast_nonneg (α := ℝ) n])]; congr 1; ring,
    show r ^ (-(n : ℝ) - 2 * 2 + 2) = r ^ 2 * r ^ (-(n : ℝ) - 4) from by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr.1]; congr 1; push_cast; ring]
  set D := ∫ x in ball (0 : 𝔼[n]) r, ‖∇ u x‖ ^ 2; set U := ∫ x in ball (0 : 𝔼[n]) r, u x
  set S_g := ∫ x in sphere (0 : 𝔼[n]) r, ‖∇ u x‖ ^ 2 ∂μHE[n - 1]
  set S_u := ∫ x in sphere (0 : 𝔼[n]) r, u x ∂μHE[n - 1]
  set S_xu := ∫ x in sphere (0 : 𝔼[n]) r, u x * ⟪x, ∇ u x⟫_ℝ ∂μHE[n - 1]
  set S_x2 := ∫ x in sphere (0 : 𝔼[n]) r, ⟪x, ∇ u x⟫_ℝ ^ 2 ∂μHE[n - 1]
  rw [show S_g = r⁻¹ * (((n : ℝ) - 2) * D + 2 * r⁻¹ * S_x2 + 2 * (n : ℝ) * U - 2 * r * S_u) from
      by rw [← hrell]; field_simp [hr.1.ne'],
    show S_xu = r * (D + U) from by rw [hgreen]; field_simp [hr.1.ne']]
  field_simp [hr.1.ne']; ring

/-- Weiss monotonicity: `r ↦ W_{2,1}(r, u; 0)` is monotonically non-decreasing on `(0, R)`. -/
theorem monotoneOn_weissFunctional_two {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {u : 𝔼[n] → ℝ} {g : Fin n → Fin n → 𝔼[n] → ℝ}
    (hu : IsWeakObstacleW22 R u g) : MonotoneOn (weissFunctional 2 1 u 0) (Ioo 0 R) :=
  monotoneOn_of_deriv_nonneg (convex_Ioo 0 R)
    (fun r hr ↦ (hasDerivAt_weissFunctional_two hn hu hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hasDerivAt_weissFunctional_two hn hu
      (by rwa [interior_Ioo] at hr)).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by
      have hr' : r ∈ Ioo 0 R := by rwa [interior_Ioo] at hr
      rw [(hasDerivAt_weissFunctional_two hn hu hr').deriv]
      exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hr'.1.le _))
        (setIntegral_nonneg isClosed_sphere.measurableSet fun _ _ ↦ sq_nonneg _))

/-- Rellich–Green regularity package on `(0, R)` for Almgren's frequency formula. -/
structure IsSignoriniRellichRegular {n : ℕ} (R : ℝ) (v : 𝔼[n] → ℝ) : Prop where
  /-- Positivity of the regularity radius `R`. -/
  radius_pos : 0 < R
  /-- Radial derivative identity for the Dirichlet energy `D(r, v)`. -/
  hasDerivAt_dirichlet : ∀ r ∈ Ioo 0 R, HasDerivAt (ballDirichletEnergy v 0)
      (∫ x in sphere (0 : 𝔼[n]) r, ‖∇ v x‖ ^ 2 ∂μHE[n - 1]) r
  /-- Radial derivative identity for the spherical height `H(r, v)`. -/
  hasDerivAt_height : ∀ r ∈ Ioo 0 R, HasDerivAt (sphereHeightEnergy v 0)
      (((n : ℝ) - 1) / r * sphereHeightEnergy v 0 r +
        2 * r⁻¹ * ∫ x in sphere (0 : 𝔼[n]) r, v x * ⟪x, ∇ v x⟫_ℝ ∂μHE[n - 1]) r
  /-- Spherical integrability of `v²`, `⟪x, ∇ v⟫²`, and `v ⟪x, ∇ v⟫` on `∂ B_r(0)`. -/
  integrable_sphere : ∀ r ∈ Ioo 0 R, IntegrableOn (fun x ↦ v x ^ 2) (sphere 0 r) μHE[n - 1] ∧
    IntegrableOn (fun x ↦ ⟪x, ∇ v x⟫_ℝ ^ 2) (sphere 0 r) μHE[n - 1] ∧
    IntegrableOn (fun x ↦ v x * ⟪x, ∇ v x⟫_ℝ) (sphere 0 r) μHE[n - 1]
  /-- Ball Green identity `D(r, v) = r⁻¹ ∫_{∂ B_r(0)} v ⟪x, ∇ v⟫`. -/
  green_eq : ∀ r ∈ Ioo 0 R, ballDirichletEnergy v 0 r =
    r⁻¹ * ∫ x in sphere (0 : 𝔼[n]) r, v x * ⟪x, ∇ v x⟫_ℝ ∂μHE[n - 1]
  /-- Ball Rellich identity relating `∫_{∂ B_r(0)} ‖∇ v‖²` and `∫_{∂ B_r(0)} ⟪x, ∇ v⟫²`. -/
  rellich_eq : ∀ r ∈ Ioo 0 R,
    r * (∫ x in sphere (0 : 𝔼[n]) r, ‖∇ v x‖ ^ 2 ∂μHE[n - 1]) =
      ((n : ℝ) - 2) * ballDirichletEnergy v 0 r +
        2 * r⁻¹ * ∫ x in sphere (0 : 𝔼[n]) r, ⟪x, ∇ v x⟫_ℝ ^ 2 ∂μHE[n - 1]

/-- Any `C²` harmonic function on `B_R(0)` (`1 ≤ n`, `0 < R`) satisfies
`IsSignoriniRellichRegular R v`. -/
theorem IsSignoriniRellichRegular.of_harmonic {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {v : 𝔼[n] → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (ball 0 R))
    (hv_harm : ∀ x ∈ ball 0 R, Δ v x = 0) :
    IsSignoriniRellichRegular R v := by
  have hv_c1 : ContDiffOn ℝ 1 v (ball 0 R) := hv_c2.of_le one_le_two
  have hv_cont : ContinuousOn v (ball 0 R) := hv_c1.continuousOn
  have hgv_cont : ContinuousOn (∇ v) (ball 0 R) :=
    continuousOn_gradient_of_contDiffOn isOpen_ball hv_c1
  refine ⟨hR, fun r hr ↦ hasDerivAt_ball_integral_of_continuousOn hn (hgv_cont.norm.pow 2) hr,
    fun r hr ↦ hasDerivAt_sphereHeight_of_contDiffOn hn hv_c1 hr, fun r hr ↦
      ⟨integrableOn_sphere_of_continuousOn hn hr (hv_cont.pow 2),
        integrableOn_sphere_of_continuousOn hn hr ((continuousOn_id.inner hgv_cont).pow 2),
        integrableOn_sphere_of_continuousOn hn hr (hv_cont.mul (continuousOn_id.inner hgv_cont))⟩,
    fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hg := green_mul_smooth_ball hn hv_c1 hv_c2 hr
    rw [setIntegral_congr_fun measurableSet_ball (g := fun x ↦ ‖∇ v x‖ ^ 2) fun x hx ↦ by
      rw [real_inner_self_eq_norm_sq, hv_harm x (ball_subset_ball hr.2.le hx), mul_zero,
        add_zero]] at hg
    exact hg
  · let R' : ℝ := (r + R) / 2
    have hR'R : R' < R := by dsimp [R']; linarith [hr.2]
    have hrR' : r ∈ Ioo 0 R' := ⟨hr.1, by dsimp [R']; linarith [hr.2]⟩
    obtain ⟨hg_lp, hg_wd, hg_symm, hlap⟩ := c2_ball_hessian_weakDeriv hR'R hv_c2
    have hrell := local_rellich_ball_identity hn (hv_c1.mono (ball_subset_ball hR'R.le))
      hg_lp hg_wd hg_symm hrR'
    have htr0 : ∫ x in ball (0 : 𝔼[n]) r, ⟪x, ∇ v x⟫_ℝ * ∑ i : Fin n,
        fderiv ℝ (fun y ↦ fderiv ℝ v y (PiLp.single 2 i 1)) x (PiLp.single 2 i 1) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [hlap x (ball_subset_ball hrR'.2.le hx), hv_harm x (ball_subset_ball hr.2.le hx),
          mul_zero]
    rw [htr0, mul_zero, sub_zero, ← ballDirichletEnergy_def] at hrell; exact hrell

/-- Exact derivative formula for Almgren's frequency `N(r, v)` on `(0, R)` whenever `H(r, v) > 0`
under `IsSignoriniRellichRegular R v`. -/
theorem hasDerivAt_almgrenFrequency_of_rellich {n : ℕ} {R : ℝ} {v : 𝔼[n] → ℝ}
    (hv : IsSignoriniRellichRegular R v) {r : ℝ} (hr : r ∈ Ioo 0 R)
    (hH : 0 < sphereHeightEnergy v 0 r) :
    HasDerivAt (almgrenFrequency v 0) (2 / (r * sphereHeightEnergy v 0 r ^ 2) *
        (sphereHeightEnergy v 0 r *
            (∫ x in sphere (0 : 𝔼[n]) r, ⟪x, ∇ v x⟫_ℝ ^ 2 ∂μHE[n - 1]) -
          (∫ x in sphere (0 : 𝔼[n]) r, v x * ⟪x, ∇ v x⟫_ℝ ∂μHE[n - 1]) ^ 2)) r := by
  refine (((hasDerivAt_id r).mul (hv.hasDerivAt_dirichlet r hr)).div
    (hv.hasDerivAt_height r hr) hH.ne').congr_deriv ?_
  change ((1 * ballDirichletEnergy v 0 r +
      r * ∫ x in sphere (0 : 𝔼[n]) r, ‖∇ v x‖ ^ 2 ∂μHE[n - 1]) * sphereHeightEnergy v 0 r -
      r * ballDirichletEnergy v 0 r * (((n : ℝ) - 1) / r * sphereHeightEnergy v 0 r +
          2 * r⁻¹ * ∫ x in sphere (0 : 𝔼[n]) r,
            v x * ⟪x, ∇ v x⟫_ℝ ∂μHE[n - 1])) / sphereHeightEnergy v 0 r ^ 2 = _
  rw [hv.rellich_eq r hr, hv.green_eq r hr]; field_simp [hr.1.ne', hH.ne']; ring

/-- Nonnegativity of `deriv (almgrenFrequency v 0) r` via Cauchy–Schwarz on `∂ B_r(0)`. -/
theorem deriv_almgrenFrequency_nonneg {n : ℕ} {R : ℝ} {v : 𝔼[n] → ℝ}
    (hv : IsSignoriniRellichRegular R v) {r : ℝ} (hr : r ∈ Ioo 0 R)
    (hH : 0 < sphereHeightEnergy v 0 r) : 0 ≤ deriv (almgrenFrequency v 0) r := by
  rw [(hasDerivAt_almgrenFrequency_of_rellich hv hr hH).deriv]
  obtain ⟨hi1, hi2, hi3⟩ := hv.integrable_sphere r hr
  have hcs := sq_integral_mul_le_integral_sq_mul hi1 hi2 hi3; rw [← sphereHeightEnergy_def] at hcs
  exact mul_nonneg (div_nonneg zero_le_two (mul_nonneg hr.1.le (sq_nonneg _))) (sub_nonneg.mpr hcs)

/-- Almgren frequency monotonicity `N(r₁, v) ≤ N(r₂, v)` on `[r₁, r₂] ⊂ (0, R)` whenever
`H(r, v) > 0` on `[r₁, r₂]`. -/
theorem almgrenFrequency_le_of_le {n : ℕ} {R : ℝ} {v : 𝔼[n] → ℝ}
    (hv : IsSignoriniRellichRegular R v) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < R)
    (hH : ∀ r ∈ Icc r₁ r₂, 0 < sphereHeightEnergy v 0 r) :
    almgrenFrequency v 0 r₁ ≤ almgrenFrequency v 0 r₂ :=
  have hsub : Icc r₁ r₂ ⊆ Ioo 0 R := fun _ hr ↦ ⟨lt_of_lt_of_le hr₁ hr.1, lt_of_le_of_lt hr.2 hr₂⟩
  monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂)
    (fun r hr ↦ (hasDerivAt_almgrenFrequency_of_rellich hv (hsub hr)
      (hH r hr)).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hasDerivAt_almgrenFrequency_of_rellich hv (hsub (interior_subset hr))
      (hH r (interior_subset hr))).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ deriv_almgrenFrequency_nonneg hv (hsub (interior_subset hr))
      (hH r (interior_subset hr))) ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12

/-- Stationarity of Almgren's frequency at Euler-homogeneous radii: if `⟪x, ∇ v x⟫ = κ v x` on
`∂ B_r(0)`, then `N(r, v) = κ` and `deriv (N(·, v)) r = 0`. -/
theorem almgrenFrequency_eq_and_deriv_eq_zero_of_euler {n : ℕ} {R κ : ℝ}
    {v : 𝔼[n] → ℝ} (hv : IsSignoriniRellichRegular R v)
    {r : ℝ} (hr : r ∈ Ioo 0 R) (hH : 0 < sphereHeightEnergy v 0 r)
    (heuler : ∀ x ∈ sphere (0 : 𝔼[n]) r, ⟪x, ∇ v x⟫_ℝ = κ * v x) :
    almgrenFrequency v 0 r = κ ∧ deriv (almgrenFrequency v 0) r = 0 := by
  have hx1 : (∫ x in sphere (0 : 𝔼[n]) r, v x * ⟪x, ∇ v x⟫_ℝ ∂μHE[n - 1]) =
      κ * sphereHeightEnergy v 0 r := by
    rw [sphereHeightEnergy_def, ← integral_const_mul]
    exact setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by rw [heuler x hx]; ring
  have hx2 : (∫ x in sphere (0 : 𝔼[n]) r, ⟪x, ∇ v x⟫_ℝ ^ 2 ∂μHE[n - 1]) =
      κ ^ 2 * sphereHeightEnergy v 0 r := by
    rw [sphereHeightEnergy_def, ← integral_const_mul]
    exact setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by rw [heuler x hx]; ring
  refine ⟨by rw [almgrenFrequency_def, hv.green_eq r hr, hx1]; field_simp [hr.1.ne', hH.ne'], ?_⟩
  rw [(hasDerivAt_almgrenFrequency_of_rellich hv hr hH).deriv, hx1, hx2]; ring

/-- Monneau monotonicity differential inequality on `(0, R)` comparing a localized `C¹ ∩ W^{2,2}`
obstacle solution `u` against a nonnegative `2`-homogeneous blow-up solution `p`. -/
theorem hasDerivAt_monneauFunctional_two {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {u p : 𝔼[n] → ℝ} {g : Fin n → Fin n → 𝔼[n] → ℝ}
    (hu : IsWeakObstacleW22 R u g) (hp_c2 : ContDiff ℝ 2 p)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_hom : ∀ x, ⟪x, ∇ p x⟫_ℝ = 2 * p x)
    (hp_lap : ∀ x, Δ p x = 1) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    ∃ d : ℝ, HasDerivAt (monneauFunctional 2 u p 0) d r ∧
      (2 / r) * (weissFunctional 2 1 u 0 r - weissFunctional 2 1 p 0 r) ≤ d := by
  set w : 𝔼[n] → ℝ := fun x ↦ u x - p x; have hp_c1 : ContDiff ℝ 1 p := hp_c2.of_le one_le_two
  have hK_der := hasDerivAt_sphereHeight_of_contDiffOn hn (f := w)
    (hu.contDiffOn_one.sub hp_c1.contDiffOn) hr
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (-(n : ℝ) - 2 * 2 + 1))
      ((-(n : ℝ) - 3) * r ^ (-(n : ℝ) - 4)) r := by
    rw [show -(n : ℝ) - 2 * 2 + 1 = -(n : ℝ) - 3 by ring]
    exact (Real.hasDerivAt_rpow_const (x := r) (p := -(n : ℝ) - 3)
      (Or.inl hr.1.ne')).congr_deriv (by congr 2; ring)
  rw [show monneauFunctional 2 u p 0 =
    fun t ↦ t ^ (-(n : ℝ) - 2 * 2 + 1) * sphereHeightEnergy w 0 t from rfl]
  refine ⟨_, hpow.mul hK_der, ?_⟩
  have hgrad_w : ∀ x ∈ ball (0 : 𝔼[n]) R, ∇ w x = ∇ u x - ∇ p x := fun x hx ↦ by
    have hud := (hu.contDiffOn_one.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
      one_ne_zero
    ext i; rw [gradient_apply_single, PiLp.sub_apply, gradient_apply_single, gradient_apply_single,
      show w = u - p from rfl, fderiv_sub hud (hp_c1.differentiable one_ne_zero x), sub_apply]
  have hu_c : ContinuousOn u (ball 0 R) := hu.contDiffOn_one.continuousOn
  have hp_c : ContinuousOn p (ball 0 R) := hp_c2.continuous.continuousOn
  have hgu_c : ContinuousOn (∇ u) (ball 0 R) :=
    continuousOn_gradient_of_contDiffOn isOpen_ball hu.contDiffOn_one
  have hgp_c : ContinuousOn (∇ p) (ball 0 R) :=
    (TauCeti.continuous_gradient_of_contDiff hp_c1).continuousOn
  have int_b : ∀ {q : 𝔼[n] → ℝ}, ContinuousOn q (ball 0 R) → IntegrableOn q (ball 0 r) :=
    fun hq ↦ ((hq.mono (closedBall_subset_ball hr.2)).integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have int_s : ∀ {q : 𝔼[n] → ℝ}, ContinuousOn q (ball 0 R) →
      IntegrableOn q (sphere 0 r) μHE[n - 1] := integrableOn_sphere_of_continuousOn hn hr
  have hgreen_uu := obstacle_green_ball hn hu hr
  have hgreen_pu := obstacle_green_pair hn hp_c1.contDiffOn hu hr
  have hgreen_up : (∫ x in ball (0 : 𝔼[n]) r, (⟪∇ p x, ∇ u x⟫_ℝ + u x)) =
      2 * r⁻¹ * ∫ x in sphere (0 : 𝔼[n]) r, u x * p x ∂μHE[n - 1] := by
    have h := green_mul_smooth_ball hn hu.contDiffOn_one hp_c2.contDiffOn hr
    simp_rw [hp_lap, mul_one, real_inner_comm (∇ p _) (∇ u _), hp_hom,
      show ∀ x, u x * (2 * p x) = 2 * (u x * p x) from fun _ ↦ by ring,
      integral_const_mul] at h; linarith
  have hgreen_pp : (∫ x in ball (0 : 𝔼[n]) r, (‖∇ p x‖ ^ 2 + p x)) =
      2 * r⁻¹ * sphereHeightEnergy p 0 r := by
    have h := green_mul_smooth_ball hn hp_c1.contDiffOn hp_c2.contDiffOn hr
    simp_rw [hp_lap, mul_one, real_inner_self_eq_norm_sq, hp_hom, show ∀ x, p x * (2 * p x) =
      2 * p x ^ 2 from fun _ ↦ by ring, integral_const_mul, ← sphereHeightEnergy_def] at h
    linarith
  have hpos_meas : MeasurableSet {y ∈ ball (0 : 𝔼[n]) R | 0 < u y} :=
    (hu_c.isOpen_inter_preimage isOpen_ball isOpen_Ioi).measurableSet
  have hb_p := int_b hp_c; have hb_gpu := int_b (hgp_c.inner hgu_c)
  have hb_pind : IntegrableOn
      (fun x ↦ p x * ({y | 0 < u y}.indicator (fun _ ↦ (1 : ℝ)) x)) (ball 0 r) :=
    (hb_p.indicator hpos_meas).congr_fun (fun x hx ↦ by
      by_cases hpos : 0 < u x <;>
        simp [hpos, mem_ball_zero_iff.mp (ball_subset_ball hr.2.le hx)]) measurableSet_ball
  have hp_ind_le : (∫ x in ball 0 r, p x * ({y | 0 < u y}.indicator (fun _ ↦ (1 : ℝ)) x)) ≤
      ∫ x in ball 0 r, p x := setIntegral_mono_on hb_pind hb_p measurableSet_ball fun x _ ↦ by
    by_cases hx : 0 < u x <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, hp_nn x]
  have hb_gu2 : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) (ball 0 r) := int_b (hgu_c.norm.pow 2)
  have hb_gp2 : IntegrableOn (fun x ↦ ‖∇ p x‖ ^ 2) (ball 0 r) := int_b (hgp_c.norm.pow 2)
  rw [integral_add hb_gpu hb_pind] at hgreen_pu; rw [integral_add hb_gpu (int_b hu_c)] at hgreen_up
  rw [integral_add hb_gp2 hb_p] at hgreen_pp
  have hs_u2 := int_s (hu_c.pow 2); have hs_p2 := int_s (hp_c.pow 2)
  have hs_up := int_s (hu_c.mul hp_c)
  have hs_uxu := int_s (hu_c.mul (continuousOn_id.inner hgu_c))
  have hs_pxu := int_s (hp_c.mul (continuousOn_id.inner hgu_c))
  have hs_w2 : sphereHeightEnergy w 0 r = sphereHeightEnergy u 0 r -
      2 * (∫ x in sphere 0 r, u x * p x ∂μHE[n - 1]) + sphereHeightEnergy p 0 r := by
    rw [sphereHeightEnergy_def]
    have ha := integral_add (Integrable.sub hs_u2 (hs_up.const_mul 2)) hs_p2
    have hb := integral_sub hs_u2 (hs_up.const_mul 2)
    dsimp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply] at ha hb
    rw [show (fun x : 𝔼[n] ↦ w x ^ 2) = fun x ↦ (u x ^ 2 - 2 * (u x * p x)) + p x ^ 2 from by
      ext x; dsimp only [w]; ring, ha, hb, integral_const_mul,
      sphereHeightEnergy_def, sphereHeightEnergy_def]
  have hs_wxw : (∫ x in sphere (0 : 𝔼[n]) r, w x * ⟪x, ∇ w x⟫_ℝ ∂μHE[n - 1]) =
      (∫ x in sphere 0 r, u x * ⟪x, ∇ u x⟫_ℝ ∂μHE[n - 1]) -
        (∫ x in sphere 0 r, p x * ⟪x, ∇ u x⟫_ℝ ∂μHE[n - 1]) -
        2 * (∫ x in sphere 0 r, u x * p x ∂μHE[n - 1]) + 2 * sphereHeightEnergy p 0 r := by
    have ha := integral_add (Integrable.sub (Integrable.sub hs_uxu hs_pxu)
      (hs_up.const_mul 2)) (hs_p2.const_mul 2)
    have hb := integral_sub (Integrable.sub hs_uxu hs_pxu) (hs_up.const_mul 2)
    have hc := integral_sub hs_uxu hs_pxu
    dsimp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, id_eq] at ha hb hc
    have hcongr : ∫ x in sphere (0 : 𝔼[n]) r, w x * ⟪x, ∇ w x⟫_ℝ ∂μHE[n - 1] =
        ∫ x in sphere (0 : 𝔼[n]) r, ((u x * ⟪x, ∇ u x⟫_ℝ - p x * ⟪x, ∇ u x⟫_ℝ) -
          2 * (u x * p x)) + 2 * p x ^ 2 ∂μHE[n - 1] :=
      setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by
        dsimp only [w]; rw [hgrad_w x (sphere_subset_ball hr.2 hx), inner_sub_right, hp_hom x]; ring
    rw [hcongr, ha, hb, hc, integral_const_mul, integral_const_mul, sphereHeightEnergy_def]
  rw [weissFunctional_def, weissFunctional_def]; simp only [mul_one]
  rw [integral_add hb_gu2 ((int_b hu_c).const_mul 2), integral_const_mul,
    integral_add hb_gp2 (hb_p.const_mul 2), integral_const_mul]
  change _ ≤ (-(n : ℝ) - 3) * r ^ (-(n : ℝ) - 4) * sphereHeightEnergy w 0 r +
    r ^ (-(n : ℝ) - 2 * 2 + 1) * (((n : ℝ) - 1) / r * sphereHeightEnergy w 0 r +
      2 * r⁻¹ * ∫ x in sphere (0 : 𝔼[n]) r, w x * ⟪x, ∇ w x⟫_ℝ ∂μHE[n - 1])
  rw [hs_w2, hs_wxw, show r ^ (-(n : ℝ) - 2 * 2 + 1) = r * r ^ (-(n : ℝ) - 4) from by
      rw [← Real.rpow_one_add' hr.1.le (by linarith [Nat.cast_nonneg (α := ℝ) n])]; congr 1; ring,
    show r ^ (-(n : ℝ) - 2 * 2 + 2) = r ^ 2 * r ^ (-(n : ℝ) - 4) from by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr.1]; congr 1; push_cast; ring]
  set I_gu := ∫ x in ball (0 : 𝔼[n]) r, ‖∇ u x‖ ^ 2; set I_u := ∫ x in ball (0 : 𝔼[n]) r, u x
  set I_gp := ∫ x in ball (0 : 𝔼[n]) r, ‖∇ p x‖ ^ 2; set I_p := ∫ x in ball (0 : 𝔼[n]) r, p x
  set I_pind := ∫ x in ball 0 r, p x * ({y | 0 < u y}.indicator (fun _ ↦ (1 : ℝ)) x)
  set H_u := sphereHeightEnergy u 0 r; set H_p := sphereHeightEnergy p 0 r
  set S_up := ∫ x in sphere (0 : 𝔼[n]) r, u x * p x ∂μHE[n - 1]
  set S_uxu := ∫ x in sphere (0 : 𝔼[n]) r, u x * ⟪x, ∇ u x⟫_ℝ ∂μHE[n - 1]
  set S_pxu := ∫ x in sphere (0 : 𝔼[n]) r, p x * ⟪x, ∇ u x⟫_ℝ ∂μHE[n - 1]
  have hdiff : (-(n : ℝ) - 3) * r ^ (-(n : ℝ) - 4) * (H_u - 2 * S_up + H_p) +
      r * r ^ (-(n : ℝ) - 4) * (((n : ℝ) - 1) / r * (H_u - 2 * S_up + H_p) +
          2 * r⁻¹ * (S_uxu - S_pxu - 2 * S_up + 2 * H_p)) -
      2 / r * (r ^ 2 * r ^ (-(n : ℝ) - 4) * (I_gu + 2 * I_u - 2 / r * H_u) -
        r ^ 2 * r ^ (-(n : ℝ) - 4) * (I_gp + 2 * I_p - 2 / r * H_p)) =
      2 * r * r ^ (-(n : ℝ) - 4) * (I_p - I_pind) := by
    have h1 : S_pxu = r * ((∫ x in ball 0 r, ⟪∇ p x, ∇ u x⟫_ℝ) + I_pind) := by
      rw [hgreen_pu]; field_simp [hr.1.ne']
    have h2 : 2 * S_up = r * ((∫ x in ball 0 r, ⟪∇ p x, ∇ u x⟫_ℝ) + I_u) := by
      rw [hgreen_up]; field_simp [hr.1.ne']
    have h0 : 2 * H_p = r * (I_gp + I_p) := by rw [hgreen_pp]; field_simp [hr.1.ne']
    rw [show S_uxu = r * (I_gu + I_u) from by rw [hgreen_uu]; field_simp [hr.1.ne'],
      show S_pxu = 2 * S_up - r * (I_u - I_pind) from by linarith,
      show H_p = (1 / 2 : ℝ) * r * (I_gp + I_p) from by linarith]
    field_simp [hr.1.ne']; ring
  linarith [mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hr.1.le)
    (Real.rpow_nonneg hr.1.le (-(n : ℝ) - 4))) (sub_nonneg.mpr hp_ind_le : 0 ≤ I_p - I_pind)]

/-- Caffarelli quadratic non-degeneracy: for any normalized classical obstacle solution `u` on `Ω`
and `x₀ ∈ closure {x ∈ Ω | 0 < u x}`, every closed ball `closedBall x₀ r ⊆ Ω` (`r > 0`) satisfies
`sup_{∂ B_r(x₀)} u ≥ r² / (2n)`. -/
theorem classicalObstacle_quadratic_nondegeneracy {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (𝔼[n])} {u : 𝔼[n] → ℝ} (hu : IsClassicalObstacleSol Ω u) {x₀ : 𝔼[n]}
    (hx₀ : x₀ ∈ closure {x ∈ Ω | 0 < u x}) {r : ℝ} (hr : 0 < r) (hball : closedBall x₀ r ⊆ Ω) :
    BddAbove (u '' sphere x₀ r) ∧ (1 / (2 * (n : ℝ))) * r ^ 2 ≤ sSup (u '' sphere x₀ r) := by
  have : NeZero n := ⟨by omega⟩
  have hu_cb : ContinuousOn u (closedBall x₀ r) := hu.contDiffOn_one.continuousOn.mono hball
  have hbdd : BddAbove (u '' sphere x₀ r) :=
    ((isCompact_sphere x₀ r).image_of_continuousOn (hu_cb.mono sphere_subset_closedBall)).bddAbove
  refine ⟨hbdd, ?_⟩; set M := sSup (u '' sphere x₀ r)
  have hfor_eps : ∀ ε ∈ Ioo 0 r, (r - ε) ^ 2 / (2 * (n : ℝ)) ≤ M := by
    rintro ε ⟨hε0, hεr⟩; obtain ⟨x₁, hx₁_pos, hx₁_ball⟩ := Metric.mem_closure_iff.mp hx₀ ε hε0
    rw [dist_comm] at hx₁_ball; set U : Set (𝔼[n]) := {y ∈ ball x₀ r | 0 < u y}
    have hU_open : IsOpen U :=
      (hu_cb.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_Ioi
    have hU_clos : closure U ⊆ closedBall x₀ r :=
      closure_minimal (fun _ hy ↦ ball_subset_closedBall hy.1) isClosed_closedBall
    set w : 𝔼[n] → ℝ := fun y ↦ u y - ‖y - x₁‖ ^ 2 / (2 * (n : ℝ))
    have hw_harm : HarmonicOnNhd w U := (hu.harmonicOnNhd_sub_paraboloid hn x₁).mono fun y hy ↦
      ⟨hball (ball_subset_closedBall hy.1), hy.2⟩
    set K : ℝ := max 0 (M - (r - ε) ^ 2 / (2 * (n : ℝ)))
    have hfr : ∀ y ∈ frontier U, w y ≤ K := fun y hy ↦ by
      have hy_cb := hU_clos hy.1
      have hy_notU : y ∉ U := by have h2 := hy.2; rwa [hU_open.interior_eq] at h2
      by_cases hy_ball : y ∈ ball x₀ r
      · have hu0 : u y ≤ 0 := not_lt.mp fun hpos ↦ hy_notU ⟨hy_ball, hpos⟩
        have hnn_q : 0 ≤ ‖y - x₁‖ ^ 2 / (2 * (n : ℝ)) := by positivity
        exact (show w y ≤ 0 by dsimp [w]; linarith).trans (le_max_left _ _)
      · have hy_sph : y ∈ sphere x₀ r := by
          rw [mem_sphere_iff_norm, dist_eq_norm] at *
          exact le_antisymm (mem_closedBall_iff_norm.mp hy_cb) (not_lt.mp hy_ball)
        have huy_le : u y ≤ M := le_csSup hbdd (mem_image_of_mem u hy_sph)
        have hnorm_ge : r - ε ≤ ‖y - x₁‖ := by
          linarith [mem_sphere_iff_norm.mp hy_sph, mem_ball_iff_norm.mp hx₁_ball,
            norm_sub_le_norm_sub_add_norm_sub y x₁ x₀]
        have hdiv_ge : (r - ε) ^ 2 / (2 * (n : ℝ)) ≤ ‖y - x₁‖ ^ 2 / (2 * (n : ℝ)) :=
          div_le_div_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (y - x₁)]) hnorm_ge)
            (by positivity)
        exact (show w y ≤ M - (r - ε) ^ 2 / (2 * (n : ℝ)) by dsimp [w]; linarith).trans
          (le_max_right _ _)
    have hx₁_le : w x₁ ≤ K := TauCeti.SubharmonicOn.le_of_le_frontier hU_open
      (isBounded_ball.subset fun _ hy ↦ hy.1) hw_harm.subharmonicOn
      ((hu_cb.mono hU_clos).sub (by fun_prop : Continuous fun y : 𝔼[n] ↦
        ‖y - x₁‖ ^ 2 / (2 * (n : ℝ))).continuousOn) (harmonicOnNhd_const K) continuousOn_const
      hfr x₁ (subset_closure ⟨Metric.ball_subset_ball hεr.le hx₁_ball, hx₁_pos.2⟩)
    have hwx₁ : 0 < w x₁ := by simpa [w] using hx₁_pos.2
    rcases max_choice 0 (M - (r - ε) ^ 2 / (2 * (n : ℝ))) with h0 | h1 <;> linarith
  have htend : Tendsto (fun ε : ℝ ↦ (r - ε) ^ 2 / (2 * (n : ℝ))) (𝓝[>] 0)
      (𝓝 ((1 / (2 * (n : ℝ))) * r ^ 2)) := by
    have h0 := ((by fun_prop : Continuous fun ε : ℝ ↦ (r - ε) ^ 2 / (2 * (n : ℝ))).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [show (r - 0) ^ 2 / (2 * (n : ℝ)) = (1 / (2 * (n : ℝ))) * r ^ 2 by ring] at h0
  exact le_of_tendsto htend (eventually_nhdsWithin_iff.mpr
    (Filter.eventually_of_mem (Iio_mem_nhds hr) fun ε hε1 hε0 ↦ hfor_eps ε ⟨hε0, hε1⟩))

/-- Joint summary bundling Almgren monotonicity, localized Weiss monotonicity and derivative formula
on `(0, R)`, and Caffarelli quadratic non-degeneracy. -/
theorem almgren_weiss_monotonicity_nondegeneracy {n : ℕ} (hn : 1 ≤ n)
    {R : ℝ} {v : 𝔼[n] → ℝ} (hv : IsSignoriniRellichRegular R v)
    {u : 𝔼[n] → ℝ} {g : Fin n → Fin n → 𝔼[n] → ℝ} (hu_w22 : IsWeakObstacleW22 R u g)
    {Ω : Set (𝔼[n])} (hu_obs : IsClassicalObstacleSol Ω u) :
    (∀ r ∈ Ioo 0 R, 0 < sphereHeightEnergy v 0 r → 0 ≤ deriv (almgrenFrequency v 0) r) ∧
      MonotoneOn (weissFunctional 2 1 u 0) (Ioo 0 R) ∧
      (∀ r ∈ Ioo 0 R, deriv (weissFunctional 2 1 u 0) r = 2 * r ^ (-(n : ℝ) - 4) *
        ∫ x in sphere (0 : 𝔼[n]) r, (⟪x, ∇ u x⟫_ℝ - 2 * u x) ^ 2 ∂μHE[n - 1]) ∧
      (∀ x₀ ∈ closure {x ∈ Ω | 0 < u x}, ∀ r > 0, closedBall x₀ r ⊆ Ω →
        (1 / (2 * (n : ℝ))) * r ^ 2 ≤ sSup (u '' sphere x₀ r)) :=
  ⟨fun _ hr hH ↦ deriv_almgrenFrequency_nonneg hv hr hH, monotoneOn_weissFunctional_two hn hu_w22,
    fun _ hr ↦ (hasDerivAt_weissFunctional_two hn hu_w22 hr).deriv,
    fun _ hx₀ _ hr hball ↦ (classicalObstacle_quadratic_nondegeneracy hn hu_obs hx₀ hr hball).2⟩

end MonotonicityAndNondegeneracy

end PaperLib.Analysis.PDE
