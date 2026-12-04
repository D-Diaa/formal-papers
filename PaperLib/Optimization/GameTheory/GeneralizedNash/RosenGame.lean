module

public import PaperLib.Analysis.Convex.PseudoContinuity.GeneralizedConvex
public import PaperLib.Optimization.GameTheory.GeneralizedNash.Basic
public import PaperLib.Optimization.GameTheory.GeneralizedNash.SetValuedVI
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Rosen Shared-Constraint Games, Normal-Cone SVI Existence, and Cavazzuti Minty Theory

Existence, variational-inequality, and Minty characterization theory for Rosen's shared-constraint
generalized Nash equilibrium problems (`RGNEP`) on `PiLp 2 E`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Two-player reduction**: `PaperLib.GameTheory.rosenTwoPlayerLoss` and Rosen's convex existence
   theorem (`PaperLib.GameTheory.exists_isRosenGenNashEquilibrium_of_convexOn_via_debreu`) via
   Debreu–Glicksberg–Fan.
2. **Variational and normal-cone operators**: `PaperLib.GameTheory.rosenPseudogradient` ($C^1$
   continuity), `PaperLib.GameTheory.rosenSublevelNormalOp`,
   `PaperLib.GameTheory.rosenStrictNormalOp`, `PaperLib.GameTheory.rosenAdjustedNormalOp`,
   `PaperLib.GameTheory.rosenAdjustedUnitOp`, and `PaperLib.GameTheory.rosenStrictUnitOp`.
3. **Aubin SVI and Scalzo existence**: upper hemicontinuity and equilibrium extraction for
   `PaperLib.GameTheory.rosenStrictUnitOp`, Bueno–Calderón–Cotrina quasiconvex existence
   (`PaperLib.GameTheory.exists_isRosenGenNashEquilibrium_of_quasiconvexOn`) with
   `Subsingleton (E ν)` coordinate reduction, Aussel–Dutta, Facchinei–Fischer–Piccialli,
   pseudo-continuous Scalzo existence, and the Morgan–Scalzo Nash corollary.
4. **Cavazzuti Minty theory**: differentiable equivalence and sufficiency for
   `PaperLib.GameTheory.rosenPseudogradient`, normal-cone Minty necessity and sufficiency (with
   pseudo-continuous variants), and repaired `PaperLib.GameTheory.rosenAdjustedNormalOp`
   equivalences.
5. **Positive and sharpness witnesses**: coupled simplex witness
   (`PaperLib.GameTheory.rosenSimplex`, `PaperLib.GameTheory.rosenSimplexLoss`), non-compactness
   on `Set.univ`, and adjusted normal-cone Minty necessity counterexample.

## Main definitions

- `PaperLib.GameTheory.rosenTwoPlayerLoss`: Rosen's auxiliary two-player loss profile on
  `PiLp 2 (fun _ : Fin 2 ↦ PiLp 2 E)`.
- `PaperLib.GameTheory.rosenPseudogradient`: Rosen's partial Riesz pseudogradient operator on
  `PiLp 2 E`.
- `PaperLib.GameTheory.rosenSublevelNormalOp`, `PaperLib.GameTheory.rosenStrictNormalOp`,
  `PaperLib.GameTheory.rosenAdjustedNormalOp`: product sublevel, strict, and adjusted normal-cone
  correspondences on `PiLp 2 E`.
- `PaperLib.GameTheory.rosenAdjustedUnitOp`, `PaperLib.GameTheory.rosenStrictUnitOp`: Aussel–Dutta
  and Bueno–Calderón–Cotrina unit-truncated normal-cone correspondences.
- `PaperLib.GameTheory.rosenSimplex`, `PaperLib.GameTheory.rosenSimplexLoss`: coupled standard
  `2`-simplex constraint set and non-convex quasiconvex loss profile.

## Main results

- `PaperLib.GameTheory.isRosenGenNashEquilibrium_of_isMinNashEquilibriumOn_rosenTwoPlayerLoss`,
  `PaperLib.GameTheory.exists_isRosenGenNashEquilibrium_of_convexOn_via_debreu`: two-player
  reduction and Rosen's convex existence theorem via Debreu–Glicksberg–Fan.
- `PaperLib.GameTheory.continuous_rosenPseudogradient`,
  `PaperLib.GameTheory.rosenAdjustedUnitOp_subset_rosenStrictUnitOp`,
  `PaperLib.GameTheory.upperHemicontinuousOn_rosenStrictUnitOp`,
  `PaperLib.GameTheory.isRosenGenNashEquilibrium_of_isSetValuedSVISol_rosenStrictUnitOp`:
  operator continuity, inclusions, upper hemicontinuity, and SVI equilibrium extraction.
- `PaperLib.GameTheory.exists_isRosenGenNashEquilibrium_of_quasiconvexOn`,
  `PaperLib.GameTheory.exists_isRosenGenNashEquilibrium_of_isSemiStrictlyQuasiconvexOn`,
  `PaperLib.GameTheory.exists_isRosenGenNashEquilibrium_of_isPseudoConvexOn`,
  `PaperLib.GameTheory.exists_isRosenGenNashEquilibrium_of_isPseudoContinuous_quasiconvexOn`,
  `PaperLib.GameTheory.exists_isMinNashEquilibriumOn_of_isPseudoContinuous_quasiconvexOn`:
  Bueno–Calderón–Cotrina, Aussel–Dutta, Facchinei–Fischer–Piccialli, pseudo-continuous Rosen, and
  Morgan–Scalzo existence theorems.
- `PaperLib.GameTheory.isRosenGenNashEquilibrium_of_isSetValuedMVISol_rosenPseudogradient`,
  `PaperLib.GameTheory.isRosenGenNashEquilibrium_iff_isMVISol_rosenAdjustedNormalOp_cavazzutiCross`,
  and
  `PaperLib.GameTheory.isMVISol_rosenSublevelNormalOp_cavazzutiCross_of_isRosenGenNashEquilibrium`
  alongside the `cavazzutiCross` differentiable equivalence and strict normal-cone Minty theorem
  (`isRosenGenNashEquilibrium_iff_isSetValuedMVISol_rosenPseudogradient_cavazzutiCross`,
  `isRosenGenNashEquilibrium_of_isSetValuedMVISol_rosenStrictNormalOp_cavazzutiCross`):
  Cavazzuti differentiable and normal-cone Minty characterizations.
- `PaperLib.GameTheory.exists_isRosenGenNashEquilibrium_rosenSimplexLoss`,
  `PaperLib.GameTheory.not_exists_isRosenGenNashEquilibrium_univ_coord`,
  `PaperLib.GameTheory.not_isSetValuedMVISol_rosenAdjustedNormalOp_minZeroOneSub`: coupled
  non-convex existence witness, compactness sharpness, and Minty necessity counterexample.

## References

- J. B. Rosen, *Existence and Uniqueness of Equilibrium Points for Concave N-Person Games*,
  Econometrica 33 (1965), 520–534, doi:10.2307/1911749.
- E. Cavazzuti, M. Pappalardo, and M. Passacantando, *Nash Equilibria, Variational Inequalities,
  and Dynamical Systems*, Journal of Optimization Theory and Applications (2002),
  doi:10.1023/a:1016056327692.
- F. Facchinei and C. Kanzow, *Generalized Nash equilibrium problems*,
  4OR 5 (2007), 173–210, doi:10.1007/s10288-007-0054-4.
- F. Facchinei and C. Kanzow, *Generalized Nash Equilibrium Problems*,
  Annals of Operations Research 175 (2009), 177–211, doi:10.1007/s10479-009-0653-x.
- F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer, 2004, doi:10.1007/b97544.
-/

public section

open Filter Set Topology

namespace PaperLib.GameTheory

open PseudoContinuity _root_.GameTheory

/-! ### Rosen's two-player reduction and convex existence -/

section TwoPlayerReduction

variable {N : Type*} [Fintype N] [DecidableEq N] {E : N → Type*}
  [∀ ν, NormedAddCommGroup (E ν)]

/-- Rosen's two-player auxiliary loss on `PiLp 2 (fun _ : Fin 2 ↦ PiLp 2 E)`: player `0`
minimizes `‖p 0 - p 1‖`, while player `1` minimizes
`∑ ν : N, θ ν (playerUpdate (p 0) ν ((p 1) ν))`. -/
noncomputable def rosenTwoPlayerLoss (θ : N → PiLp 2 E → ℝ) (i : Fin 2)
    (p : PiLp 2 (fun _ : Fin 2 ↦ PiLp 2 E)) : ℝ :=
  if i = 0 then ‖p 0 - p 1‖ else ∑ ν : N, θ ν (playerUpdate (p 0) ν ((p 1) ν))

/-- Definitional equality for `PaperLib.GameTheory.rosenTwoPlayerLoss`. -/
theorem rosenTwoPlayerLoss_def (θ : N → PiLp 2 E → ℝ) (i : Fin 2)
    (p : PiLp 2 (fun _ : Fin 2 ↦ PiLp 2 E)) : rosenTwoPlayerLoss θ i p =
      if i = 0 then ‖p 0 - p 1‖ else ∑ ν : N, θ ν (playerUpdate (p 0) ν ((p 1) ν)) := by rfl

/-- Player `0` evaluation of `PaperLib.GameTheory.rosenTwoPlayerLoss`. -/
@[simp, grind =] theorem rosenTwoPlayerLoss_zero (θ : N → PiLp 2 E → ℝ)
    (p : PiLp 2 (fun _ : Fin 2 ↦ PiLp 2 E)) : rosenTwoPlayerLoss θ 0 p = ‖p 0 - p 1‖ := by rfl

/-- Player `1` evaluation of `PaperLib.GameTheory.rosenTwoPlayerLoss`. -/
@[simp, grind =] theorem rosenTwoPlayerLoss_one (θ : N → PiLp 2 E → ℝ)
    (p : PiLp 2 (fun _ : Fin 2 ↦ PiLp 2 E)) :
    rosenTwoPlayerLoss θ 1 p = ∑ ν : N, θ ν (playerUpdate (p 0) ν ((p 1) ν)) := by rfl

/-- Continuity on `piLpStrategySet (fun _ : Fin 2 ↦ X)` for
`PaperLib.GameTheory.rosenTwoPlayerLoss`. -/
theorem continuousOn_rosenTwoPlayerLoss {X : Set (PiLp 2 E)}
    {θ : N → PiLp 2 E → ℝ} (hθ : ∀ ν, ContinuousOn (θ ν) (piLpStrategySet (rosenProj X)))
    (i : Fin 2) :
    ContinuousOn (rosenTwoPlayerLoss θ i) (piLpStrategySet (fun _ : Fin 2 ↦ X)) := by
  fin_cases i
  · refine (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ PiLp 2 E) 0).sub
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ PiLp 2 E) 1)).norm).continuousOn.congr ?_
    intro p _; exact (rosenTwoPlayerLoss_zero θ p).symm
  · refine (continuousOn_finsetSum Finset.univ fun ν _ ↦ ?_).congr fun p _ ↦
        (rosenTwoPlayerLoss_one θ p).symm
    have harg : Continuous
        (fun p : PiLp 2 (fun _ : Fin 2 ↦ PiLp 2 E) ↦ playerUpdate (p 0) ν ((p 1) ν)) :=
      (continuous_playerUpdate ν).comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ PiLp 2 E) 0).prodMk
          ((PiLp.continuous_apply 2 E ν).comp
            (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ PiLp 2 E) 1)))
    refine (hθ ν).comp harg.continuousOn fun p hp ↦ ?_
    rw [mem_piLpStrategySet_iff] at hp
    exact (mem_piLpStrategySet_playerUpdate_iff
      (subset_piLpStrategySet_rosenProj X (hp 0))).mpr (mem_rosenProj_iff.mpr ⟨p 1, hp 1, rfl⟩)

/-- Global continuity of `PaperLib.GameTheory.rosenTwoPlayerLoss` when every `θ ν` is
continuous. -/
theorem continuous_rosenTwoPlayerLoss {θ : N → PiLp 2 E → ℝ}
    (hθ : ∀ ν, Continuous (θ ν)) (i : Fin 2) : Continuous (rosenTwoPlayerLoss θ i) := by
  rw [← continuousOn_univ]
  exact (continuousOn_rosenTwoPlayerLoss (X := Set.univ) (fun ν ↦ (hθ ν).continuousOn) i).mono
    fun _ _ ↦ by simp

/-- Convexity of player `0`'s unilateral section of `PaperLib.GameTheory.rosenTwoPlayerLoss` on
`X`. -/
theorem convexOn_rosenTwoPlayerLoss_zero [∀ ν, NormedSpace ℝ (E ν)] {X : Set (PiLp 2 E)}
    (hX : Convex ℝ X) (θ : N → PiLp 2 E → ℝ) (p : PiLp 2 (fun _ : Fin 2 ↦ PiLp 2 E)) :
    ConvexOn ℝ X (fun y ↦ rosenTwoPlayerLoss θ 0 (playerUpdate p 0 y)) := by
  refine ⟨hX, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [rosenTwoPlayerLoss_zero, playerUpdate_self,
    playerUpdate_of_ne p (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
  have hsplit : (a • y₁ + b • y₂) - p 1 = a • (y₁ - p 1) + b • (y₂ - p 1) := by
    have hp : a • p 1 + b • p 1 = p 1 := by rw [← add_smul, hab, one_smul]
    rw [smul_sub, smul_sub]
    calc (a • y₁ + b • y₂) - p 1 = (a • y₁ + b • y₂) - (a • p 1 + b • p 1) := by rw [hp]
      _ = (a • y₁ - a • p 1) + (b • y₂ - b • p 1) := by abel
  calc ‖(a • y₁ + b • y₂) - p 1‖ = ‖a • (y₁ - p 1) + b • (y₂ - p 1)‖ := by rw [hsplit]
    _ ≤ ‖a • (y₁ - p 1)‖ + ‖b • (y₂ - p 1)‖ := norm_add_le _ _
    _ = a * ‖y₁ - p 1‖ + b * ‖y₂ - p 1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Convexity of player `1`'s unilateral section of `PaperLib.GameTheory.rosenTwoPlayerLoss` on
`X`. -/
theorem convexOn_rosenTwoPlayerLoss_one [∀ ν, NormedSpace ℝ (E ν)] {X : Set (PiLp 2 E)}
    (hX : Convex ℝ X) {θ : N → PiLp 2 E → ℝ} {p : PiLp 2 (fun _ : Fin 2 ↦ PiLp 2 E)}
    (hconv : ∀ ν, ConvexOn ℝ (rosenProj X ν) (fun u ↦ θ ν (playerUpdate (p 0) ν u))) :
    ConvexOn ℝ X (fun y ↦ rosenTwoPlayerLoss θ 1 (playerUpdate p 1 y)) := by
  refine ⟨hX, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  simp only [rosenTwoPlayerLoss_one, playerUpdate_self,
    playerUpdate_of_ne p (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    (hconv ν).2 (mem_rosenProj_iff.mpr ⟨y₁, hy₁, rfl⟩)
      (mem_rosenProj_iff.mpr ⟨y₂, hy₂, rfl⟩) ha hb hab

/-- Any Nash equilibrium `p` of `rosenTwoPlayerLoss θ` on `X × X` satisfies `p 0 = p 1` and
yields a Rosen generalized Nash equilibrium `p 0` on `X`. -/
theorem isRosenGenNashEquilibrium_of_isMinNashEquilibriumOn_rosenTwoPlayerLoss
    {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {p : PiLp 2 (fun _ : Fin 2 ↦ PiLp 2 E)}
    (hp : IsMinNashEquilibriumOn (fun _ : Fin 2 ↦ X) (rosenTwoPlayerLoss θ) p) :
    p 0 = p 1 ∧ IsRosenGenNashEquilibrium X θ (p 0) := by
  have hle0 := hp.le (ν := 0) (y := p 1) (hp.mem 1)
  simp only [rosenTwoPlayerLoss_zero, playerUpdate_self,
    playerUpdate_of_ne p (by decide : (1 : Fin 2) ≠ 0), sub_self, norm_zero] at hle0
  have heq : p 0 = p 1 := sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
  refine ⟨heq, isRosenGenNashEquilibrium_iff.mpr ⟨hp.mem 0, fun ν y hy ↦ ?_⟩⟩
  have hle1 := hp.le (ν := 1) (y := playerUpdate (p 0) ν y) (mem_rosenSlice_iff.mp hy)
  simp only [rosenTwoPlayerLoss_one, playerUpdate_self,
    playerUpdate_of_ne p (by decide : (0 : Fin 2) ≠ 1)] at hle1
  have heq_sum : ∑ μ : N, θ μ (playerUpdate (p 0) μ (p 1 μ)) = ∑ μ : N, θ μ (p 0) :=
    Finset.sum_congr rfl fun μ _ ↦ by rw [← heq, playerUpdate_eq_self]
  have hlhs : ∑ μ : N, θ μ (playerUpdate (p 0) μ (p 1 μ)) =
      θ ν (p 0) + ∑ μ ∈ Finset.univ.erase ν, θ μ (p 0) := by
    rw [heq_sum, ← Finset.add_sum_erase Finset.univ (fun μ ↦ θ μ (p 0)) (Finset.mem_univ ν)]
  have hrhs : ∑ μ : N, θ μ (playerUpdate (p 0) μ (playerUpdate (p 0) ν y μ)) =
      θ ν (playerUpdate (p 0) ν y) + ∑ μ ∈ Finset.univ.erase ν, θ μ (p 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ν), playerUpdate_self]
    refine congrArg (θ ν (playerUpdate (p 0) ν y) + ·) (Finset.sum_congr rfl fun μ hμ ↦ ?_)
    rw [playerUpdate_of_ne (p 0) (Finset.ne_of_mem_erase hμ), playerUpdate_eq_self]
  rw [hlhs, hrhs] at hle1; linarith

end TwoPlayerReduction

section RosenConvexExistence

/-- **Rosen's existence theorem** deduced directly from
`PaperLib.GameTheory.exists_isMinNashEquilibriumOn_of_quasiconvexOn` via
`PaperLib.GameTheory.rosenTwoPlayerLoss`. -/
theorem exists_isRosenGenNashEquilibrium_of_convexOn_via_debreu
    {N : Type*} [Finite N] [DecidableEq N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, NormedSpace ℝ (E ν)] [∀ ν, FiniteDimensional ℝ (E ν)]
    {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hθ_cont : ∀ ν, ContinuousOn (θ ν) (piLpStrategySet (rosenProj X)))
    (hθ_conv : ∀ ν, ∀ x ∈ X, ConvexOn ℝ (rosenProj X ν) (fun y ↦ θ ν (playerUpdate x ν y))) :
    ∃ x, IsRosenGenNashEquilibrium X θ x := by
  let _ : Fintype N := Fintype.ofFinite N
  obtain ⟨p, hp⟩ := exists_isMinNashEquilibriumOn_of_quasiconvexOn
    (K := fun _ : Fin 2 ↦ X) (θ := rosenTwoPlayerLoss θ)
    (fun _ ↦ hX_ne) (fun _ ↦ hX_comp) (continuousOn_rosenTwoPlayerLoss hθ_cont)
    (fun i p hp ↦ by
      fin_cases i
      · exact (convexOn_rosenTwoPlayerLoss_zero hX_conv θ p).quasiconvexOn
      · rw [mem_piLpStrategySet_iff] at hp
        exact (convexOn_rosenTwoPlayerLoss_one hX_conv
          fun ν ↦ hθ_conv ν (p 0) (hp 0)).quasiconvexOn)
  exact ⟨p 0, (isRosenGenNashEquilibrium_of_isMinNashEquilibriumOn_rosenTwoPlayerLoss hp).2⟩

end RosenConvexExistence

/-! ### Rosen pseudogradient and normal-cone variational operators -/

section RosenOperators

variable {N : Type*} [DecidableEq N] {E : N → Type*}
  [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]

/-- Rosen's pseudogradient operator on `PiLp 2 E`, collecting player `ν`'s partial Riesz gradient
`gradient (fun y ↦ θ ν (playerUpdate x ν y)) (x ν)`. -/
noncomputable def rosenPseudogradient [∀ ν, CompleteSpace (E ν)]
    (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) : PiLp 2 E :=
  WithLp.toLp 2 fun ν ↦ gradient (fun y ↦ θ ν (playerUpdate x ν y)) (x ν)

/-- Definitional equality for `PaperLib.GameTheory.rosenPseudogradient`. -/
theorem rosenPseudogradient_def [∀ ν, CompleteSpace (E ν)]
    (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) : rosenPseudogradient θ x =
      WithLp.toLp 2 fun ν ↦ gradient (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) := by rfl

/-- Coordinatewise evaluation of `PaperLib.GameTheory.rosenPseudogradient`. -/
@[simp, grind =]
theorem rosenPseudogradient_apply [∀ ν, CompleteSpace (E ν)]
    (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) (ν : N) :
    rosenPseudogradient θ x ν = gradient (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) := by rfl

/-- Inner product expansion of `rosenPseudogradient θ x` against any vector `z : PiLp 2 E`. -/
theorem inner_rosenPseudogradient_left [Fintype N] [∀ ν, CompleteSpace (E ν)]
    (θ : N → PiLp 2 E → ℝ) (x z : PiLp 2 E) : inner ℝ (rosenPseudogradient θ x) z =
      ∑ ν, inner ℝ (gradient (fun y ↦ θ ν (playerUpdate x ν y)) (x ν)) (z ν) := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [rosenPseudogradient_apply]

/-- Inner product of `rosenPseudogradient θ x` against `playerUpdate x ν y - x`. -/
theorem inner_rosenPseudogradient_sub_self [Fintype N] [∀ ν, CompleteSpace (E ν)]
    (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) (ν : N) (y : E ν) :
    inner ℝ (rosenPseudogradient θ x) (playerUpdate x ν y - x) =
      inner ℝ (gradient (fun w ↦ θ ν (playerUpdate x ν w)) (x ν)) (y - x ν) := by
  rw [inner_playerUpdate_sub_self, rosenPseudogradient_apply]

private noncomputable def playerSingleLinearIsometry [Fintype N] (ν : N) :
    E ν →ₗᵢ[ℝ] PiLp 2 E where
  toFun y := PiLp.single 2 ν y
  map_add' _ _ := PiLp.single_add 2 ν
  map_smul' c y := by
    ext μ; rcases eq_or_ne μ ν with rfl | h <;> [simp; simp [PiLp.single_eq_of_ne 2 h]]
  norm_map' y := PiLp.norm_single 2 E ν y

private lemma hasFDerivAt_playerUpdate [Fintype N] (x : PiLp 2 E) (ν : N) (y₀ : E ν) :
    HasFDerivAt (fun y : E ν ↦ playerUpdate x ν y)
      (playerSingleLinearIsometry (E := E) ν).toContinuousLinearMap y₀ := by
  have heq : (fun y : E ν ↦ playerUpdate x ν y) =
      fun y : E ν ↦ playerUpdate x ν 0 + (playerSingleLinearIsometry (E := E) ν) y := by
    ext y μ; rcases eq_or_ne μ ν with rfl | h <;> simp [playerSingleLinearIsometry, *]
  rw [heq]
  exact ((playerSingleLinearIsometry (E := E) ν).toContinuousLinearMap.hasFDerivAt).const_add _

private lemma gradient_playerUpdate_eq [Fintype N] [∀ ν, CompleteSpace (E ν)]
    {f : PiLp 2 E → ℝ} {x : PiLp 2 E} (ν : N) {y₀ : E ν}
    (hf : DifferentiableAt ℝ f (playerUpdate x ν y₀)) :
    gradient (fun y ↦ f (playerUpdate x ν y)) y₀ = gradient f (playerUpdate x ν y₀) ν := by
  have hcomp : HasFDerivAt (fun y ↦ f (playerUpdate x ν y))
      ((fderiv ℝ f (playerUpdate x ν y₀)).comp
        (playerSingleLinearIsometry (E := E) ν).toContinuousLinearMap) y₀ :=
    hf.hasFDerivAt.comp y₀ (hasFDerivAt_playerUpdate x ν y₀)
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  change (fderiv ℝ f (playerUpdate x ν y₀)) (PiLp.single 2 ν v) =
    inner ℝ (gradient f (playerUpdate x ν y₀) ν) v
  rw [← inner_gradient_left, PiLp.inner_apply, Finset.sum_eq_single ν]
  · simp
  · intro μ _ hμ; simp [PiLp.single_eq_of_ne 2 hμ]
  · intro h; exact absurd (Finset.mem_univ ν) h

/-- Continuity of `PaperLib.GameTheory.rosenPseudogradient` when each objective `θ ν` is `C¹`. -/
theorem continuous_rosenPseudogradient [Fintype N] [∀ ν, CompleteSpace (E ν)]
    {θ : N → PiLp 2 E → ℝ} (hθ : ∀ ν, ContDiff ℝ 1 (θ ν)) :
    Continuous (rosenPseudogradient θ) := by
  refine (PiLp.continuous_toLp 2 E).comp (continuous_pi fun ν ↦ ?_)
  have hgrad : Continuous (fun x : PiLp 2 E ↦ gradient (θ ν) x ν) :=
    (PiLp.continuous_apply 2 E ν).comp
      ((InnerProductSpace.toDual ℝ (PiLp 2 E)).symm.continuous.comp
        ((hθ ν).continuous_fderiv one_ne_zero))
  refine hgrad.congr fun x ↦ ?_
  have hdiff : DifferentiableAt ℝ (θ ν) (playerUpdate x ν (x ν)) := by
    rw [playerUpdate_eq_self]; exact (hθ ν).differentiable one_ne_zero x
  rw [gradient_playerUpdate_eq ν hdiff, playerUpdate_eq_self]

/-- Product of coordinatewise sublevel normal cones `𝒩(x)`. -/
def rosenSublevelNormalOp (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) : Set (PiLp 2 E) :=
  piLpStrategySet fun ν ↦ sublevelNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν)

/-- Definitional equality for `PaperLib.GameTheory.rosenSublevelNormalOp`. -/
theorem rosenSublevelNormalOp_def (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) :
    rosenSublevelNormalOp θ x =
      piLpStrategySet fun ν ↦ sublevelNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) := by
  rfl

/-- Coordinatewise membership characterization for `PaperLib.GameTheory.rosenSublevelNormalOp`. -/
@[grind =] theorem mem_rosenSublevelNormalOp_iff {θ : N → PiLp 2 E → ℝ} {x xStar : PiLp 2 E} :
    xStar ∈ rosenSublevelNormalOp θ x ↔
      ∀ ν, xStar ν ∈ sublevelNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) := Iff.rfl

/-- Product of coordinatewise strict normal cones `𝒩^s(x)`. -/
noncomputable def rosenStrictNormalOp (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) : Set (PiLp 2 E) :=
  piLpStrategySet fun ν ↦ strictNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν)

/-- Definitional equality for `PaperLib.GameTheory.rosenStrictNormalOp`. -/
theorem rosenStrictNormalOp_def (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) : rosenStrictNormalOp θ x =
    piLpStrategySet fun ν ↦ strictNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) := by rfl

/-- Coordinatewise membership characterization for `PaperLib.GameTheory.rosenStrictNormalOp`. -/
@[grind =] theorem mem_rosenStrictNormalOp_iff {θ : N → PiLp 2 E → ℝ} {x xStar : PiLp 2 E} :
    xStar ∈ rosenStrictNormalOp θ x ↔
      ∀ ν, xStar ν ∈ strictNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) := Iff.rfl

/-- Product of coordinatewise adjusted normal cones `𝒩^a(x)`. -/
def rosenAdjustedNormalOp (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) : Set (PiLp 2 E) :=
  piLpStrategySet fun ν ↦ adjustedNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν)

/-- Definitional equality for `PaperLib.GameTheory.rosenAdjustedNormalOp`. -/
theorem rosenAdjustedNormalOp_def (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) :
    rosenAdjustedNormalOp θ x =
      piLpStrategySet fun ν ↦ adjustedNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) := by
  rfl

/-- Coordinatewise membership characterization for `PaperLib.GameTheory.rosenAdjustedNormalOp`. -/
@[grind =] theorem mem_rosenAdjustedNormalOp_iff {θ : N → PiLp 2 E → ℝ} {x xStar : PiLp 2 E} :
    xStar ∈ rosenAdjustedNormalOp θ x ↔
      ∀ ν, xStar ν ∈ adjustedNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) := Iff.rfl

/-- Always `rosenSublevelNormalOp θ x ⊆ rosenAdjustedNormalOp θ x`. -/
theorem rosenSublevelNormalOp_subset_rosenAdjustedNormalOp (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) :
    rosenSublevelNormalOp θ x ⊆ rosenAdjustedNormalOp θ x :=
  fun _ hx ν ↦ sublevelNormalCone_subset_adjustedNormalCone _ _ (hx ν)

/-- Always `rosenAdjustedNormalOp θ x ⊆ rosenStrictNormalOp θ x`. -/
theorem rosenAdjustedNormalOp_subset_rosenStrictNormalOp (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) :
    rosenAdjustedNormalOp θ x ⊆ rosenStrictNormalOp θ x :=
  fun _ hx ν ↦ adjustedNormalCone_subset_strictNormalCone _ _ (hx ν)

/-- Always `rosenSublevelNormalOp θ x ⊆ rosenStrictNormalOp θ x`. -/
theorem rosenSublevelNormalOp_subset_rosenStrictNormalOp (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) :
    rosenSublevelNormalOp θ x ⊆ rosenStrictNormalOp θ x :=
  (rosenSublevelNormalOp_subset_rosenAdjustedNormalOp θ x).trans
    (rosenAdjustedNormalOp_subset_rosenStrictNormalOp θ x)

/-- Under global semi-strict quasiconvexity in each coordinate, `rosenAdjustedNormalOp` coincides
with `rosenSublevelNormalOp`. -/
theorem rosenAdjustedNormalOp_eq_rosenSublevelNormalOp_of_isSemiStrictlyQuasiconvexOn
    {θ : N → PiLp 2 E → ℝ} {x : PiLp 2 E}
    (hssq : ∀ ν, IsSemiStrictlyQuasiconvexOn Set.univ (fun y ↦ θ ν (playerUpdate x ν y))) :
    rosenAdjustedNormalOp θ x = rosenSublevelNormalOp θ x := by
  ext xStar; simp only [mem_rosenAdjustedNormalOp_iff, mem_rosenSublevelNormalOp_iff,
    fun ν ↦ (hssq ν).adjustedNormalCone_eq_sublevelNormalCone (x ν)]

/-- Aussel–Dutta unit-truncated adjusted normal-cone correspondence `T₀(x)` on `PiLp 2 E`. -/
noncomputable def rosenAdjustedUnitOp (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) : Set (PiLp 2 E) :=
  piLpStrategySet fun ν ↦
    have := Classical.propDecidable
      (strictLowerLevelSet (fun y ↦ θ ν (playerUpdate x ν y)) (x ν)).Nonempty
    if (strictLowerLevelSet (fun y ↦ θ ν (playerUpdate x ν y)) (x ν)).Nonempty then
      convexHull ℝ
        (adjustedNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) ∩ Metric.sphere (0 : E ν) 1)
    else Metric.closedBall (0 : E ν) 1

/-- Definitional equality for `PaperLib.GameTheory.rosenAdjustedUnitOp`. -/
theorem rosenAdjustedUnitOp_def (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) : rosenAdjustedUnitOp θ x =
    piLpStrategySet fun ν ↦
      have := Classical.propDecidable
        (strictLowerLevelSet (fun y ↦ θ ν (playerUpdate x ν y)) (x ν)).Nonempty
      if (strictLowerLevelSet (fun y ↦ θ ν (playerUpdate x ν y)) (x ν)).Nonempty then
        convexHull ℝ
          (adjustedNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) ∩ Metric.sphere (0 : E ν) 1)
      else Metric.closedBall (0 : E ν) 1 := by rfl

/-- Coordinatewise membership characterization for `PaperLib.GameTheory.rosenAdjustedUnitOp`. -/
@[grind =] theorem mem_rosenAdjustedUnitOp_iff {θ : N → PiLp 2 E → ℝ} {x xStar : PiLp 2 E} :
    xStar ∈ rosenAdjustedUnitOp θ x ↔ ∀ ν,
      ((strictLowerLevelSet (fun y ↦ θ ν (playerUpdate x ν y)) (x ν)).Nonempty →
        xStar ν ∈ convexHull ℝ (adjustedNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) ∩
          Metric.sphere (0 : E ν) 1)) ∧
      (strictLowerLevelSet (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) = ∅ →
        xStar ν ∈ Metric.closedBall (0 : E ν) 1) := by
  classical
  rw [rosenAdjustedUnitOp_def, mem_piLpStrategySet_iff]
  refine forall_congr' fun ν ↦ ?_
  by_cases hne : (strictLowerLevelSet (fun y ↦ θ ν (playerUpdate x ν y)) (x ν)).Nonempty
  · simp [hne, Set.nonempty_iff_ne_empty.mp hne]
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- Bueno–Calderón–Cotrina unit-truncated strict normal-cone correspondence `T₁(x)`. -/
noncomputable def rosenStrictUnitOp (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) : Set (PiLp 2 E) :=
  piLpStrategySet fun ν ↦ convexHull ℝ
    (strictNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) ∩ Metric.sphere (0 : E ν) 1)

/-- Definitional equality for `PaperLib.GameTheory.rosenStrictUnitOp`. -/
theorem rosenStrictUnitOp_def (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) : rosenStrictUnitOp θ x =
    piLpStrategySet fun ν ↦ convexHull ℝ (strictNormalCone (fun y ↦ θ ν (playerUpdate x ν y))
      (x ν) ∩ Metric.sphere (0 : E ν) 1) := by rfl

/-- Coordinatewise membership characterization for `PaperLib.GameTheory.rosenStrictUnitOp`. -/
@[grind =] theorem mem_rosenStrictUnitOp_iff {θ : N → PiLp 2 E → ℝ} {x xStar : PiLp 2 E} :
    xStar ∈ rosenStrictUnitOp θ x ↔ ∀ ν, xStar ν ∈ convexHull ℝ
      (strictNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) ∩ Metric.sphere (0 : E ν) 1) :=
  Iff.rfl

/-- In nontrivial spaces `E ν`, `rosenAdjustedUnitOp θ x ⊆ rosenStrictUnitOp θ x` everywhere. -/
theorem rosenAdjustedUnitOp_subset_rosenStrictUnitOp [∀ ν, Nontrivial (E ν)]
    (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) : rosenAdjustedUnitOp θ x ⊆ rosenStrictUnitOp θ x := by
  intro xStar hxStar ν
  obtain ⟨hne_mem, hemp_mem⟩ := (mem_rosenAdjustedUnitOp_iff.mp hxStar) ν
  change xStar ν ∈ convexHull ℝ
    (strictNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) ∩ Metric.sphere (0 : E ν) 1)
  by_cases hne : (strictLowerLevelSet (fun y ↦ θ ν (playerUpdate x ν y)) (x ν)).Nonempty
  · exact convexHull_mono (Set.inter_subset_inter_left _
      (adjustedNormalCone_subset_strictNormalCone _ _)) (hne_mem hne)
  · have hemp : strictLowerLevelSet (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [strictNormalCone_of_empty hemp, Set.univ_inter,
      convexHull_sphere_eq_closedBall (0 : E ν) 1]
    exact hemp_mem hemp

/-- Under global semi-strict quasiconvexity and nontriviality,
`rosenAdjustedUnitOp θ x = rosenStrictUnitOp θ x`. -/
theorem rosenAdjustedUnitOp_eq_rosenStrictUnitOp_of_isSemiStrictlyQuasiconvexOn
    [∀ ν, Nontrivial (E ν)] {θ : N → PiLp 2 E → ℝ} {x : PiLp 2 E}
    (hssq : ∀ ν, IsSemiStrictlyQuasiconvexOn Set.univ (fun y ↦ θ ν (playerUpdate x ν y))) :
    rosenAdjustedUnitOp θ x = rosenStrictUnitOp θ x := by
  refine Subset.antisymm (rosenAdjustedUnitOp_subset_rosenStrictUnitOp θ x) fun xStar hxStar ↦ ?_
  rw [mem_rosenAdjustedUnitOp_iff]
  intro ν
  have hν := (mem_rosenStrictUnitOp_iff.mp hxStar) ν
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hemp ↦ ?_⟩
  · have hcone : strictNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) =
        adjustedNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) := by
      refine Subset.antisymm ?_ (adjustedNormalCone_subset_strictNormalCone _ _)
      rw [(hssq ν).adjustedNormalCone_eq_sublevelNormalCone (x ν)]
      intro zStar hzStar y hy
      rcases eq_or_lt_of_le (mem_lowerLevelSet_iff.mp hy) with heq | hlt
      · let wseq : ℕ → E ν := fun n ↦ ((n : ℝ) + 2)⁻¹ • a + (1 - ((n : ℝ) + 2)⁻¹) • y
        have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hwlim : Tendsto wseq atTop (𝓝 y) := by
          have hsum : Tendsto wseq atTop (𝓝 ((0 : ℝ) • a + (1 - (0 : ℝ)) • y)) :=
            (ht0.smul_const a).add ((tendsto_const_nhds.sub ht0).smul_const y)
          simpa using hsum
        have hlim_in : Tendsto (fun n ↦ inner ℝ zStar (wseq n - x ν)) atTop
            (𝓝 (inner ℝ zStar (y - x ν))) :=
          (continuous_const.inner (continuous_id.sub continuous_const)).tendsto y |>.comp hwlim
        refine le_of_tendsto hlim_in (Eventually.of_forall fun n ↦ ?_)
        have hn0 : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        have hn1 : ((n : ℝ) + 2)⁻¹ < 1 :=
          inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact (mem_strictNormalCone_iff.mp hzStar) (wseq n) (by
          rw [mem_strictLowerLevelSet_iff, ← heq]
          exact (hssq ν).lt_of_lt (Set.mem_univ a) (Set.mem_univ y) (heq ▸ ha) hn0 hn1)
      · exact (mem_strictNormalCone_iff.mp hzStar) y hlt
    rwa [← hcone]
  · rw [strictNormalCone_of_empty hemp, Set.univ_inter,
      convexHull_sphere_eq_closedBall (0 : E ν) 1] at hν
    exact hν

end RosenOperators

/-! ### Existence via Aubin SVI and Scalzo representation -/

section RosenSVIExistence

private lemma convexHull_sphere_subset_closedBall {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (S : Set F) :
    convexHull ℝ (S ∩ Metric.sphere (0 : F) 1) ⊆ Metric.closedBall (0 : F) 1 :=
  convexHull_min (Set.inter_subset_right.trans Metric.sphere_subset_closedBall)
    (convex_closedBall (0 : F) 1)

private lemma mem_convexHull_sphere_fin_span {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {S : Set F} {y : F} (hy : y ∈ convexHull ℝ S) :
    ∃ (lam : Fin (Module.finrank ℝ F + 1) → ℝ) (u : Fin (Module.finrank ℝ F + 1) → F),
      (∀ j, lam j ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ j, lam j = 1) ∧ (∀ j, u j ∈ S) ∧
        y = ∑ j, lam j • u j := by
  classical
  set m := Module.finrank ℝ F + 1
  obtain ⟨ι, _, z, w, hzS, haff, hw0, hw1, hspan⟩ := eq_pos_convex_span_of_mem_convexHull hy
  obtain ⟨i₀⟩ : Nonempty ι := by by_contra hemp; simp [not_nonempty_iff.mp hemp] at hw1
  have hcard : Fintype.card ι ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hw_le : ∀ i : ι, w i ≤ 1 := fun i ↦
    hw1 ▸ Finset.single_le_sum (fun j _ ↦ (hw0 j).le) (Finset.mem_univ i)
  refine ⟨Function.extend emb w 0, Function.extend emb z (fun _ ↦ z i₀),
    fun j ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
  · by_cases hj : ∃ i, emb i = j
    · obtain ⟨i, rfl⟩ := hj; rw [emb.injective.extend_apply]; exact ⟨(hw0 i).le, hw_le i⟩
    · rw [Function.extend_apply' _ _ _ hj]; exact ⟨le_rfl, zero_le_one⟩
  · rw [← hw1]; exact (Fintype.sum_of_injective emb emb.injective w (Function.extend emb w 0)
      (fun j hj ↦ Function.extend_apply' w (0 : Fin m → ℝ) j hj)
      fun i ↦ (emb.injective.extend_apply w 0 i).symm).symm
  · by_cases hj : ∃ i, emb i = j
    · obtain ⟨i, rfl⟩ := hj; rw [emb.injective.extend_apply]; exact hzS (Set.mem_range_self i)
    · rw [Function.extend_apply' _ _ _ hj]; exact hzS (Set.mem_range_self i₀)
  · rw [← hspan]; exact Fintype.sum_of_injective emb emb.injective (fun i ↦ w i • z i)
      (fun j ↦ Function.extend emb w 0 j • Function.extend emb z (fun _ ↦ z i₀) j)
      (fun j hj ↦ by simp [Function.extend_apply' w (0 : Fin m → ℝ) j hj])
      fun i ↦ by simp [emb.injective.extend_apply]

private lemma isClosed_graph_strictNormalUnitCoord {N : Type*} [Finite N] [DecidableEq N]
    {E : N → Type*} [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)] {θ : N → PiLp 2 E → ℝ} (hθ : ∀ ν, Continuous (θ ν))
    (ν : N) :
    IsClosed {p : PiLp 2 E × ↥(Metric.closedBall (0 : E ν) 1) |
      (p.2 : E ν) ∈ convexHull ℝ (strictNormalCone (fun y ↦ θ ν (playerUpdate p.1 ν y)) (p.1 ν) ∩
        Metric.sphere (0 : E ν) 1)} := by
  let _ : Fintype N := Fintype.ofFinite N
  rw [← isSeqClosed_iff_isClosed]
  intro pseq p hp_mem hp_tend
  let xseq : ℕ → PiLp 2 E := fun n ↦ (pseq n).1
  have htx : Tendsto xseq atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp_tend
  have hty : Tendsto (fun n ↦ ((pseq n).2 : E ν)) atTop (𝓝 (p.2 : E ν)) :=
    ((continuous_subtype_val.comp continuous_snd).tendsto p).comp hp_tend
  set m := Module.finrank ℝ (E ν) + 1
  choose lam u hlam_mem hlam_sum hu_mem hy_eq using
    fun n ↦ mem_convexHull_sphere_fin_span (hp_mem n)
  let Kprod : Set ((Fin m → ℝ) × (Fin m → E ν)) :=
    (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Metric.sphere (0 : E ν) 1)
  have hK_comp : IsCompact Kprod := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    (isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : E ν) 1)
  obtain ⟨⟨lamLim, uLim⟩, ⟨hlam_lim_mem, hu_lim_sphere⟩, ψ, hψ, hlim⟩ :=
    hK_comp.tendsto_subseq (x := fun n ↦ (lam n, u n))
      fun n ↦ ⟨fun j _ ↦ hlam_mem n j, fun j _ ↦ (hu_mem n j).2⟩
  have hlam_tend (j : Fin m) : Tendsto (fun n ↦ lam (ψ n) j) atTop (𝓝 (lamLim j)) :=
    (((continuous_apply j).comp continuous_fst).tendsto _).comp hlim
  have hu_tend (j : Fin m) : Tendsto (fun n ↦ u (ψ n) j) atTop (𝓝 (uLim j)) :=
    (((continuous_apply j).comp continuous_snd).tendsto _).comp hlim
  have hlam_lim_sum : ∑ j, lamLim j = 1 := tendsto_nhds_unique
    (tendsto_finsetSum Finset.univ fun j _ ↦ hlam_tend j)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hlam_sum (ψ n)).symm))
  have hy_lim : (p.2 : E ν) = ∑ j, lamLim j • uLim j := tendsto_nhds_unique
    (hty.comp hψ.tendsto_atTop)
    ((tendsto_finsetSum Finset.univ fun j _ ↦ (hlam_tend j).smul (hu_tend j)).congr'
      (Eventually.of_forall fun n ↦ (hy_eq (ψ n)).symm))
  have hu_lim_cone (j : Fin m) :
      uLim j ∈ strictNormalCone (fun y ↦ θ ν (playerUpdate p.1 ν y)) (p.1 ν) := by
    rw [mem_strictNormalCone_iff]
    intro z hz
    rw [mem_strictLowerLevelSet_iff, playerUpdate_eq_self] at hz
    have hx_sub : Tendsto (fun n ↦ xseq (ψ n)) atTop (𝓝 p.1) := htx.comp hψ.tendsto_atTop
    have ht_z : Tendsto (fun n ↦ θ ν (playerUpdate (xseq (ψ n)) ν z)) atTop
        (𝓝 (θ ν (playerUpdate p.1 ν z))) := ((hθ ν).comp ((continuous_playerUpdate ν).comp
      (continuous_id.prodMk continuous_const))).tendsto p.1 |>.comp hx_sub
    have ht_x : Tendsto (fun n ↦ θ ν (xseq (ψ n))) atTop (𝓝 (θ ν p.1)) :=
      (hθ ν).tendsto p.1 |>.comp hx_sub
    have hev : ∀ᶠ n in atTop, θ ν (playerUpdate (xseq (ψ n)) ν z) < θ ν (xseq (ψ n)) :=
      ((ht_x.sub ht_z).eventually (lt_mem_nhds (sub_pos.mpr hz))).mono fun _ hn ↦ sub_pos.mp hn
    have hinner_ev : ∀ᶠ n in atTop, inner ℝ (u (ψ n) j) (z - xseq (ψ n) ν) ≤ 0 :=
      hev.mono fun n hn ↦ by
        have hcone := mem_strictNormalCone_iff.mp (hu_mem (ψ n) j).1 z
        rw [mem_strictLowerLevelSet_iff, playerUpdate_eq_self] at hcone
        exact hcone hn
    exact le_of_tendsto ((hu_tend j).inner (tendsto_const_nhds.sub
      (((PiLp.continuous_apply 2 E ν).tendsto p.1).comp hx_sub))) hinner_ev
  rw [Set.mem_ofPred_eq, hy_lim]
  exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ (hlam_lim_mem j (Set.mem_univ j)).1)
    hlam_lim_sum fun j _ ↦ subset_convexHull ℝ _ ⟨hu_lim_cone j, hu_lim_sphere j (Set.mem_univ j)⟩

section StrictUnitProperties

variable {N : Type*} [DecidableEq N] {E : N → Type*}
  [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]

/-- Every value of `rosenStrictUnitOp θ` lies in
`piLpStrategySet (fun ν ↦ Metric.closedBall (0 : E ν) 1)`. -/
theorem rosenStrictUnitOp_subset_closedBall (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) :
    rosenStrictUnitOp θ x ⊆ piLpStrategySet (fun ν ↦ Metric.closedBall (0 : E ν) 1) :=
  fun _ hy ν ↦ convexHull_sphere_subset_closedBall _ (hy ν)

/-- Every value of `rosenStrictUnitOp θ` is convex. -/
theorem convex_rosenStrictUnitOp (θ : N → PiLp 2 E → ℝ) (x : PiLp 2 E) :
    Convex ℝ (rosenStrictUnitOp θ x) :=
  convex_piLpStrategySet fun _ ↦ convex_convexHull ℝ _

/-- When every `E ν` is nontrivial and finite-dimensional, and `fun y ↦ θ ν (playerUpdate x ν y)`
is continuous and globally quasiconvex for each `ν`, `rosenStrictUnitOp θ x` is nonempty. -/
theorem nonempty_rosenStrictUnitOp [∀ ν, FiniteDimensional ℝ (E ν)] [∀ ν, Nontrivial (E ν)]
    {θ : N → PiLp 2 E → ℝ} {x : PiLp 2 E} (hθ : ∀ ν, Continuous (θ ν))
    (hqc : ∀ ν, QuasiconvexOn ℝ Set.univ (fun y ↦ θ ν (playerUpdate x ν y))) :
    (rosenStrictUnitOp θ x).Nonempty := by
  refine nonempty_piLpStrategySet fun ν ↦ ?_
  let f : E ν → ℝ := fun y ↦ θ ν (playerUpdate x ν y)
  by_cases hne : (strictLowerLevelSet f (x ν)).Nonempty
  · have hconv : Convex ℝ (strictLowerLevelSet f (x ν)) :=
      QuasiconvexOn.convex_strictLowerLevelSet (hqc ν) _
    have hopen : IsOpen (strictLowerLevelSet f (x ν)) :=
      (IsUpperPseudoContinuous.of_continuous
        ((hθ ν).comp (continuous_playerUpdate_right x ν))).isOpen_strictLowerLevelSet (x ν)
    obtain ⟨φ, hφ⟩ :=
      geometric_hahn_banach_open_point hconv hopen (self_notMem_strictLowerLevelSet f (x ν))
    let zStar : E ν := (InnerProductSpace.toDual ℝ (E ν)).symm φ
    have hz_sep : ∀ w ∈ strictLowerLevelSet f (x ν), inner ℝ zStar (w - x ν) < 0 := fun w hw ↦ by
      rw [inner_sub_right, InnerProductSpace.toDual_symm_apply,
        InnerProductSpace.toDual_symm_apply, sub_lt_zero]
      exact hφ w hw
    obtain ⟨w₀, hw₀⟩ := hne
    have hz0 : zStar ≠ 0 := fun h ↦ by
      have hlt := hz_sep w₀ hw₀; rw [h, inner_zero_left] at hlt; exact lt_irrefl 0 hlt
    let u : E ν := ‖zStar‖⁻¹ • zStar
    have hu_sph : u ∈ Metric.sphere (0 : E ν) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
    exact ⟨u, subset_convexHull ℝ _ ⟨smul_mem_strictNormalCone (inv_nonneg.mpr (norm_nonneg zStar))
      (mem_strictNormalCone_iff.mpr fun w hw ↦ (hz_sep w hw).le), hu_sph⟩⟩
  · have hemp : strictLowerLevelSet f (x ν) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [strictNormalCone_of_empty hemp, Set.univ_inter,
      convexHull_sphere_eq_closedBall (0 : E ν) 1]
    exact ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- When `N` is finite, every `E ν` is finite-dimensional, and every `θ ν` is continuous,
`rosenStrictUnitOp θ x` is compact at every `x : PiLp 2 E`. -/
theorem isCompact_rosenStrictUnitOp [Finite N] [∀ ν, FiniteDimensional ℝ (E ν)]
    {θ : N → PiLp 2 E → ℝ} (hθ : ∀ ν, Continuous (θ ν)) (x : PiLp 2 E) :
    IsCompact (rosenStrictUnitOp θ x) := by
  refine isCompact_piLpStrategySet fun ν ↦ (isCompact_closedBall (0 : E ν) 1).of_isClosed_subset
    ?_ (convexHull_sphere_subset_closedBall _)
  let B : Set (E ν) := Metric.closedBall (0 : E ν) 1
  have hclosed_sub : IsClosed {y : ↥B |
      (y : E ν) ∈ convexHull ℝ (strictNormalCone (fun w ↦ θ ν (playerUpdate x ν w)) (x ν) ∩
        Metric.sphere (0 : E ν) 1)} :=
    (isClosed_graph_strictNormalUnitCoord hθ ν).preimage (continuous_const.prodMk continuous_id)
  have himg : ((↑) : ↥B → E ν) ''
      {y : ↥B | (y : E ν) ∈ convexHull ℝ
        (strictNormalCone (fun w ↦ θ ν (playerUpdate x ν w)) (x ν) ∩ Metric.sphere (0 : E ν) 1)} =
      convexHull ℝ (strictNormalCone (fun w ↦ θ ν (playerUpdate x ν w)) (x ν) ∩
        Metric.sphere (0 : E ν) 1) := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨convexHull_sphere_subset_closedBall _ hy, hy⟩⟩
  rw [← himg]
  have hB_emb := (isCompact_closedBall (0 : E ν) 1).isClosed.isClosedEmbedding_subtypeVal
  exact hB_emb.isClosed_iff_image_isClosed.mp hclosed_sub

/-- When `N` is finite, every `E ν` is finite-dimensional, and every `θ ν` is continuous,
`rosenStrictUnitOp θ` is `UpperHemicontinuousOn` on every subset `X : Set (PiLp 2 E)`. -/
theorem upperHemicontinuousOn_rosenStrictUnitOp [Finite N] [∀ ν, FiniteDimensional ℝ (E ν)]
    {θ : N → PiLp 2 E → ℝ} (hθ : ∀ ν, Continuous (θ ν)) (X : Set (PiLp 2 E)) :
    UpperHemicontinuousOn (rosenStrictUnitOp θ) X := by
  let L : Set (PiLp 2 E) := piLpStrategySet fun ν ↦ Metric.closedBall (0 : E ν) 1
  refine upperHemicontinuousOn_of_isClosed_subspace_graph
    (isCompact_piLpStrategySet fun ν ↦ isCompact_closedBall (0 : E ν) 1)
    (fun x _ ↦ rosenStrictUnitOp_subset_closedBall θ x) ?_
  have heq : {p : ↥X × ↥L | (p.2 : PiLp 2 E) ∈ rosenStrictUnitOp θ (p.1 : PiLp 2 E)} =
      ⋂ ν : N, (fun p : ↥X × ↥L ↦
        ((p.1 : PiLp 2 E), (⟨(p.2 : PiLp 2 E) ν, p.2.2 ν⟩ : ↥(Metric.closedBall (0 : E ν) 1)))) ⁻¹'
        {q : PiLp 2 E × ↥(Metric.closedBall (0 : E ν) 1) |
          (q.2 : E ν) ∈ convexHull ℝ
            (strictNormalCone (fun y ↦ θ ν (playerUpdate q.1 ν y)) (q.1 ν) ∩
              Metric.sphere (0 : E ν) 1)} := by
    ext p; simp [mem_rosenStrictUnitOp_iff]
  rw [heq]
  refine isClosed_iInter fun ν ↦ (isClosed_graph_strictNormalUnitCoord hθ ν).preimage ?_
  exact (continuous_subtype_val.comp continuous_fst).prodMk
    (((PiLp.continuous_apply 2 E ν).comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
      fun (p : ↥X × ↥L) ↦ p.2.2 ν)

end StrictUnitProperties

private lemma eq_of_svi_cone_sphere {N : Type*} [Fintype N] [DecidableEq N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} (hθ : ∀ ν, Continuous (θ ν))
    {x xStar : PiLp 2 E} (hvi : ∀ y ∈ X, 0 ≤ inner ℝ xStar (y - x))
    {ν : N} {w : E ν} (hw : w ∈ rosenSlice X ν x)
    (hcone : xStar ν ∈ convexHull ℝ
      (strictNormalCone (fun y ↦ θ ν (playerUpdate x ν y)) (x ν) ∩ Metric.sphere (0 : E ν) 1)) :
    θ ν x ≤ θ ν (playerUpdate x ν w) := by
  by_contra! hlt
  let f : E ν → ℝ := fun y ↦ θ ν (playerUpdate x ν y)
  have hcont : Continuous f := (hθ ν).comp (continuous_playerUpdate_right x ν)
  have hopen : IsOpen (strictLowerLevelSet f (x ν)) :=
    (IsUpperPseudoContinuous.of_continuous hcont).isOpen_strictLowerLevelSet (x ν)
  have hw_mem : w ∈ strictLowerLevelSet f (x ν) := by
    dsimp [f]; rw [mem_strictLowerLevelSet_iff, playerUpdate_eq_self]; exact hlt
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen w hw_mem
  have hconv_half : Convex ℝ {v : E ν | inner ℝ v (w - x ν) ≤ -(r / 2)} :=
    fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ by
      simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hv₁ hv₂ ⊢
      nlinarith
  have hsub_half : strictNormalCone f (x ν) ∩ Metric.sphere (0 : E ν) 1 ⊆
      {v : E ν | inner ℝ v (w - x ν) ≤ -(r / 2)} := by
    rintro u ⟨hu_cone, hu_sph⟩
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
    let w' : E ν := w + (r / 2) • u
    have hw'_ball : w' ∈ Metric.ball w r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hr_pos).le, hu_norm, mul_one]
      exact half_lt_self hr_pos
    have hle := mem_strictNormalCone_iff.mp hu_cone w' (hr_ball hw'_ball)
    have hsplit : w' - x ν = (w - x ν) + (r / 2) • u := by dsimp [w']; abel
    rw [hsplit, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
      one_pow, mul_one] at hle
    rw [Set.mem_ofPred_eq]; linarith
  have hxStar_le : inner ℝ (xStar ν) (w - x ν) ≤ -(r / 2) :=
    convexHull_min hsub_half hconv_half hcone
  have hvi_w := hvi (playerUpdate x ν w) (mem_rosenSlice_iff.mp hw)
  rw [inner_playerUpdate_sub_self] at hvi_w
  linarith

/-- Any solution of `SVI(rosenStrictUnitOp θ, X)` for continuous objectives `θ` is a Rosen
generalized Nash equilibrium on `X`. -/
theorem isRosenGenNashEquilibrium_of_isSetValuedSVISol_rosenStrictUnitOp
    {N : Type*} [Fintype N] [DecidableEq N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} (hθ : ∀ ν, Continuous (θ ν))
    {x : PiLp 2 E} (hsvi : IsSetValuedSVISol (rosenStrictUnitOp θ) X x) :
    IsRosenGenNashEquilibrium X θ x :=
  isRosenGenNashEquilibrium_iff.mpr
    ⟨hsvi.mem, fun ν _ hw ↦ eq_of_svi_cone_sphere hθ hsvi.exists_inner_nonneg.choose_spec.2 hw
      ((mem_rosenStrictUnitOp_iff.mp hsvi.exists_inner_nonneg.choose_spec.1) ν)⟩

/-- Any solution of `SVI(rosenAdjustedUnitOp θ, X)` for continuous objectives `θ` is a Rosen
generalized Nash equilibrium on `X`. -/
theorem isRosenGenNashEquilibrium_of_isSetValuedSVISol_rosenAdjustedUnitOp
    {N : Type*} [Fintype N] [DecidableEq N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} (hθ : ∀ ν, Continuous (θ ν))
    {x : PiLp 2 E} (hsvi : IsSetValuedSVISol (rosenAdjustedUnitOp θ) X x) :
    IsRosenGenNashEquilibrium X θ x := by
  obtain ⟨hx, xStar, hxStar, hvi⟩ := isSetValuedSVISol_iff.mp hsvi
  rw [isRosenGenNashEquilibrium_iff]
  refine ⟨hx, fun ν w hw ↦ ?_⟩
  by_cases hne : (strictLowerLevelSet (fun y ↦ θ ν (playerUpdate x ν y)) (x ν)).Nonempty
  · exact eq_of_svi_cone_sphere hθ hvi hw (convexHull_mono
      (Set.inter_subset_inter_left _ (adjustedNormalCone_subset_strictNormalCone _ _))
      (((mem_rosenAdjustedUnitOp_iff.mp hxStar) ν).1 hne))
  · by_contra! hlt
    exact hne ⟨w, by rw [mem_strictLowerLevelSet_iff, playerUpdate_eq_self]; exact hlt⟩

private lemma exists_isRosenGenNashEquilibrium_of_quasiconvexOn_nontrivial
    {N : Type*} [Finite N] [DecidableEq N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)] [∀ ν, Nontrivial (E ν)]
    {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hθ : ∀ ν, Continuous (θ ν))
    (hqc : ∀ ν, ∀ x ∈ X, QuasiconvexOn ℝ Set.univ (fun y ↦ θ ν (playerUpdate x ν y))) :
    ∃ x, IsRosenGenNashEquilibrium X θ x := by
  let _ : Fintype N := Fintype.ofFinite N
  obtain ⟨x, hsvi⟩ := exists_isSetValuedSVISol_of_upperHemicontinuousOn
    hX_ne hX_comp hX_conv (upperHemicontinuousOn_rosenStrictUnitOp hθ X)
    (fun x hx ↦ nonempty_rosenStrictUnitOp hθ fun ν ↦ hqc ν x hx)
    (fun x _ ↦ isCompact_rosenStrictUnitOp hθ x) (fun x _ ↦ convex_rosenStrictUnitOp θ x)
  exact ⟨x, isRosenGenNashEquilibrium_of_isSetValuedSVISol_rosenStrictUnitOp hθ hsvi⟩

/-- **Bueno–Calderón–Cotrina existence theorem** for Rosen shared-constraint games with continuous
globally quasiconvex losses on finite-dimensional real inner product spaces (allowing arbitrary
zero-dimensional `Subsingleton (E ν)` coordinates via reduction to nontrivial players). -/
theorem exists_isRosenGenNashEquilibrium_of_quasiconvexOn
    {N : Type*} [Finite N] [DecidableEq N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)] {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hθ : ∀ ν, Continuous (θ ν))
    (hqc : ∀ ν, ∀ x ∈ X, QuasiconvexOn ℝ Set.univ (fun y ↦ θ ν (playerUpdate x ν y))) :
    ∃ x, IsRosenGenNashEquilibrium X θ x := by
  classical
  let N' := {ν : N // Nontrivial (E ν)}
  by_cases hN' : IsEmpty N'
  · obtain ⟨x₀, hx₀⟩ := hX_ne
    refine ⟨x₀, isRosenGenNashEquilibrium_iff.mpr ⟨hx₀, fun ν y _ ↦ ?_⟩⟩
    have _ : Subsingleton (E ν) :=
      not_nontrivial_iff_subsingleton.mp fun hn ↦ hN'.false ⟨ν, hn⟩
    rw [Subsingleton.elim y (x₀ ν), playerUpdate_eq_self]
  · let fwdLin : PiLp 2 E →ₗ[ℝ] PiLp 2 (fun ν' : N' ↦ E ν'.1) :=
      { toFun := fun x ↦ WithLp.toLp 2 fun ν' ↦ x ν'.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let fwd : PiLp 2 E → PiLp 2 (fun ν' : N' ↦ E ν'.1) := fwdLin
    let bwd : PiLp 2 (fun ν' : N' ↦ E ν'.1) → PiLp 2 E := fun u ↦
      WithLp.toLp 2 fun ν ↦ if h : Nontrivial (E ν) then u ⟨ν, h⟩ else 0
    have hfwd_cont : Continuous fwd :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ν' ↦ PiLp.continuous_apply 2 E ν'.1)
    have hbwd_cont : Continuous bwd := by
      refine (PiLp.continuous_toLp 2 E).comp (continuous_pi fun ν ↦ ?_)
      by_cases h : Nontrivial (E ν)
      · simp only [h, ↓reduceDIte]; exact PiLp.continuous_apply 2 (fun ν' : N' ↦ E ν'.1) ⟨ν, h⟩
      · simp only [h, ↓reduceDIte]; exact continuous_const
    have hbwd_fwd : ∀ x : PiLp 2 E, bwd (fwd x) = x := fun x ↦ by
      ext ν; change (if _ : Nontrivial (E ν) then x ν else 0) = x ν
      by_cases h : Nontrivial (E ν)
      · simp [h]
      · have _ : Subsingleton (E ν) := not_nontrivial_iff_subsingleton.mp h
        simp [h, Subsingleton.elim (0 : E ν) (x ν)]
    have hbwd_upd : ∀ (u : PiLp 2 (fun ν' : N' ↦ E ν'.1)) (ν' : N') (y : E ν'.1),
        bwd (playerUpdate u ν' y) = playerUpdate (bwd u) ν'.1 y := fun u ν' y ↦ by
      ext μ
      rcases eq_or_ne μ ν'.1 with rfl | hμ
      · change (if h : Nontrivial (E ν'.1) then (playerUpdate u ν' y) ⟨ν'.1, h⟩ else 0) =
          playerUpdate (bwd u) ν'.1 y ν'.1
        simp only [ν'.2, ↓reduceDIte, playerUpdate_self]
        change (playerUpdate u ν' y) ν' = y
        exact playerUpdate_self u ν' y
      · by_cases h : Nontrivial (E μ)
        · have hne : (⟨μ, h⟩ : N') ≠ ν' := fun heq ↦ hμ (congrArg Subtype.val heq)
          simp [bwd, h, hμ, hne]
        · have _ : Subsingleton (E μ) := not_nontrivial_iff_subsingleton.mp h
          exact Subsingleton.elim _ _
    have hfwd_upd : ∀ (x : PiLp 2 E) (ν' : N') (y : E ν'.1),
        fwd (playerUpdate x ν'.1 y) = playerUpdate (fwd x) ν' y := fun x ν' y ↦ by
      ext μ'
      rcases eq_or_ne μ' ν' with rfl | hμ'
      · change (playerUpdate x μ'.1 y) μ'.1 = (playerUpdate (fwd x) μ' y) μ'; simp
      · have hne : μ'.1 ≠ ν'.1 := fun heq ↦ hμ' (Subtype.ext heq)
        change (playerUpdate x ν'.1 y) μ'.1 = (playerUpdate (fwd x) ν' y) μ'
        rw [playerUpdate_of_ne x hne, playerUpdate_of_ne (fwd x) hμ']; rfl
    let X' : Set (PiLp 2 (fun ν' : N' ↦ E ν'.1)) := fwd '' X
    let θ' : N' → PiLp 2 (fun ν' : N' ↦ E ν'.1) → ℝ := fun ν' u ↦ θ ν'.1 (bwd u)
    have hqc' : ∀ ν' : N', ∀ u ∈ X',
        QuasiconvexOn ℝ Set.univ (fun y ↦ θ' ν' (playerUpdate u ν' y)) := by
      rintro ν' u ⟨x, hx, rfl⟩
      have heq : (fun y ↦ θ' ν' (playerUpdate (fwd x) ν' y)) =
          fun y ↦ θ ν'.1 (playerUpdate x ν'.1 y) := by
        ext y; simp only [θ', hbwd_upd, hbwd_fwd]
      rw [heq]; exact hqc ν'.1 x hx
    have _ : ∀ ν' : N', Nontrivial (E ν'.1) := fun ν' ↦ ν'.2
    obtain ⟨u, hu_eq⟩ := exists_isRosenGenNashEquilibrium_of_quasiconvexOn_nontrivial
      (hX_ne.image fwd) (hX_comp.image hfwd_cont) (hX_conv.linear_image fwdLin)
      (fun ν' ↦ (hθ ν'.1).comp hbwd_cont) hqc'
    rcases hu_eq.mem with ⟨x₀, hx₀, rfl⟩
    refine ⟨x₀, isRosenGenNashEquilibrium_iff.mpr ⟨hx₀, fun ν y hy ↦ ?_⟩⟩
    by_cases h : Nontrivial (E ν)
    · let ν' : N' := ⟨ν, h⟩
      have hy' : y ∈ rosenSlice X' ν' (fwd x₀) := by
        rw [mem_rosenSlice_iff, ← hfwd_upd x₀ ν' y]
        exact Set.mem_image_of_mem fwd (mem_rosenSlice_iff.mp hy)
      simpa only [θ', Function.comp_def, hbwd_upd, hbwd_fwd] using hu_eq.le hy'
    · have _ : Subsingleton (E ν) := not_nontrivial_iff_subsingleton.mp h
      rw [Subsingleton.elim y (x₀ ν), playerUpdate_eq_self]

/-- **Aussel–Dutta existence theorem** for Rosen shared-constraint games with continuous
semi-strictly quasiconvex losses on finite-dimensional real inner product spaces. -/
theorem exists_isRosenGenNashEquilibrium_of_isSemiStrictlyQuasiconvexOn
    {N : Type*} [Finite N] [DecidableEq N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)] {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hθ : ∀ ν, Continuous (θ ν))
    (hssq : ∀ ν, ∀ x ∈ X,
      IsSemiStrictlyQuasiconvexOn Set.univ (fun y ↦ θ ν (playerUpdate x ν y))) :
    ∃ x, IsRosenGenNashEquilibrium X θ x :=
  exists_isRosenGenNashEquilibrium_of_quasiconvexOn hX_ne hX_comp hX_conv hθ
    fun ν x hx ↦ (hssq ν x hx).quasiconvexOn

/-- Any solution of `VI(X, rosenPseudogradient θ)` when each unilateral objective slice at `x` is
globally pseudoconvex is a Rosen generalized Nash equilibrium on `X`. -/
theorem isRosenGenNashEquilibrium_of_isVariationalInequalitySol_rosenPseudogradient
    {N : Type*} [Fintype N] [DecidableEq N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, CompleteSpace (E ν)] {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ}
    {x : PiLp 2 E} (hvi : IsVariationalInequalitySol X (rosenPseudogradient θ) x)
    (hpc : ∀ ν, IsPseudoConvexOn Set.univ (fun y ↦ θ ν (playerUpdate x ν y))) :
    IsRosenGenNashEquilibrium X θ x := by
  rw [isRosenGenNashEquilibrium_iff]
  refine ⟨hvi.mem, fun ν y hy ↦ ?_⟩
  have hinner := hvi.inner_nonneg (mem_rosenSlice_iff.mp hy)
  rw [inner_rosenPseudogradient_sub_self] at hinner
  simpa only [playerUpdate_eq_self] using
    (hpc ν).le_of_inner_nonneg (Set.mem_univ _) (Set.mem_univ _) hinner

/-- **Facchinei–Fischer–Piccialli existence theorem** for Rosen shared-constraint games with `C¹`
unilaterally pseudoconvex losses on finite-dimensional real inner product spaces. -/
theorem exists_isRosenGenNashEquilibrium_of_isPseudoConvexOn
    {N : Type*} [Fintype N] [DecidableEq N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)] {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hθ : ∀ ν, ContDiff ℝ 1 (θ ν))
    (hpc : ∀ ν, ∀ x ∈ X, IsPseudoConvexOn Set.univ (fun y ↦ θ ν (playerUpdate x ν y))) :
    ∃ x, IsRosenGenNashEquilibrium X θ x := by
  obtain ⟨x, hx⟩ := exists_isVariationalInequalitySol_of_compact_convex
    hX_ne hX_comp hX_conv (continuous_rosenPseudogradient hθ).continuousOn
  exact ⟨x, isRosenGenNashEquilibrium_of_isVariationalInequalitySol_rosenPseudogradient
    hx fun ν ↦ hpc ν x hx.mem⟩

/-- **Pseudo-continuous Rosen existence theorem** (Calderón–Cotrina): on finite-dimensional real
inner product spaces, every shared-constraint game with pseudo-continuous, unilaterally
quasiconvex losses on nonempty compact convex `X` admits a Rosen generalized Nash equilibrium. -/
theorem exists_isRosenGenNashEquilibrium_of_isPseudoContinuous_quasiconvexOn
    {N : Type*} [Finite N] [DecidableEq N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)] {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hθ : ∀ ν, IsPseudoContinuous (θ ν))
    (hqc : ∀ ν, ∀ x ∈ X, QuasiconvexOn ℝ Set.univ (fun y ↦ θ ν (playerUpdate x ν y))) :
    ∃ x, IsRosenGenNashEquilibrium X θ x := by
  let _ : Fintype N := Fintype.ofFinite N
  have _ : PathConnectedSpace (PiLp 2 E) := IsTopologicalAddGroup.pathConnectedSpace
  choose u hu_cont hu_le hu_lt using
    fun ν ↦ exists_continuous_order_equiv_of_isPseudoContinuous (hθ ν)
  have hu_qc : ∀ ν, ∀ x ∈ X, QuasiconvexOn ℝ Set.univ (fun y ↦ u ν (playerUpdate x ν y)) :=
    fun ν x hx ↦ QuasiconvexOn.of_lt_iff_lt (hqc ν x hx) fun _ _ _ _ ↦ hu_lt ν _ _
  obtain ⟨x, hx⟩ := exists_isRosenGenNashEquilibrium_of_quasiconvexOn
    hX_ne hX_comp hX_conv hu_cont hu_qc
  exact ⟨x, isRosenGenNashEquilibrium_iff.mpr ⟨hx.mem, fun ν _ hy ↦ (hu_le ν x _).mp (hx.le hy)⟩⟩

/-- **Morgan–Scalzo Nash equilibrium corollary**: on finite-dimensional real inner product spaces
and nonempty compact convex strategy sets `K ν`, every game with pseudo-continuous losses that are
globally quasiconvex in own coordinates admits a constrained minimization Nash equilibrium. -/
theorem exists_isMinNashEquilibriumOn_of_isPseudoContinuous_quasiconvexOn
    {N : Type*} [Finite N] [DecidableEq N] {E : N → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)] {K : ∀ ν, Set (E ν)} {θ : N → PiLp 2 E → ℝ}
    (hK_ne : ∀ ν, (K ν).Nonempty) (hK_comp : ∀ ν, IsCompact (K ν))
    (hK_conv : ∀ ν, Convex ℝ (K ν)) (hθ : ∀ ν, IsPseudoContinuous (θ ν))
    (hqc : ∀ ν, ∀ x ∈ piLpStrategySet K,
      QuasiconvexOn ℝ Set.univ (fun y ↦ θ ν (playerUpdate x ν y))) :
    ∃ x, IsMinNashEquilibriumOn K θ x := by
  obtain ⟨x, hx⟩ := exists_isRosenGenNashEquilibrium_of_isPseudoContinuous_quasiconvexOn
    (nonempty_piLpStrategySet hK_ne) (isCompact_piLpStrategySet hK_comp)
    (convex_piLpStrategySet hK_conv) hθ hqc
  exact ⟨x, isRosenGenNashEquilibrium_piLpStrategySet_iff.mp hx⟩

end RosenSVIExistence

/-! ### Cavazzuti Minty characterizations -/

section CavazzutiMinty

private lemma hasDerivAt_playerUpdate_segment {N : Type*} [Finite N] [DecidableEq N]
    {E : N → Type*} [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, CompleteSpace (E ν)] {f : PiLp 2 E → ℝ} (hdiff : Differentiable ℝ f)
    (x : PiLp 2 E) (ν : N) (a d : E ν) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (playerUpdate x ν (a + s • d)))
      (inner ℝ (gradient (fun y ↦ f (playerUpdate x ν y)) (a + t • d)) d) t := by
  let _ : Fintype N := Fintype.ofFinite N
  have hline : HasDerivAt (fun s : ℝ ↦ a + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add a
  have hupd_diff : Differentiable ℝ (fun y : E ν ↦ f (playerUpdate x ν y)) := fun y ↦
    (hdiff (playerUpdate x ν y)).comp y (hasFDerivAt_playerUpdate x ν y).differentiableAt
  have hcomp := (hupd_diff (a + t • d)).hasFDerivAt.comp_hasDerivAt t hline
  simpa [Function.comp_def, inner_gradient_left] using hcomp

variable {N : Type*} [Fintype N] [DecidableEq N] {E : N → Type*}
  [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]

/-- **Cavazzuti Minty sufficiency** via the 1D Mean Value Theorem: when `X` is convex and each
`θ ν` is differentiable everywhere (no `C¹` hypothesis required), any solution `xHat` of
`MVI({rosenPseudogradient θ}, cavazzutiCross X xHat)` is a Rosen generalized Nash equilibrium. -/
theorem isRosenGenNashEquilibrium_of_isSetValuedMVISol_rosenPseudogradient_cavazzutiCross
    [∀ ν, CompleteSpace (E ν)] {X : Set (PiLp 2 E)} (hX_conv : Convex ℝ X)
    {θ : N → PiLp 2 E → ℝ} (hdiff : ∀ ν, Differentiable ℝ (θ ν)) {xHat : PiLp 2 E}
    (hmvi : IsSetValuedMVISol (fun z ↦ {rosenPseudogradient θ z}) (cavazzutiCross X xHat) xHat) :
    IsRosenGenNashEquilibrium X θ xHat := by
  rw [isSetValuedMVISol_singleton_iff] at hmvi
  have hxHat : xHat ∈ X := cavazzutiCross_subset X xHat hmvi.1
  rw [isRosenGenNashEquilibrium_iff]
  refine ⟨hxHat, fun ν w hw ↦ ?_⟩
  let d : E ν := w - xHat ν
  let γ : ℝ → E ν := fun t ↦ xHat ν + t • d
  let φ : ℝ → ℝ := fun t ↦ θ ν (playerUpdate xHat ν (γ t))
  have hderiv : ∀ t : ℝ,
      HasDerivAt φ (inner ℝ (gradient (fun y ↦ θ ν (playerUpdate xHat ν y)) (γ t)) d) t :=
    fun t ↦ hasDerivAt_playerUpdate_segment (hdiff ν) xHat ν (xHat ν) d t
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t.1).continuousAt.comp
        continuousAt_subtype_val)
  obtain ⟨t, ht, hslope⟩ :=
    exists_hasDerivAt_eq_slope φ _ zero_lt_one hcont fun t _ ↦ hderiv t
  have hγ_mem : γ t ∈ rosenSlice X ν xHat := by
    have hpt : γ t = (1 - t) • xHat ν + t • w := by dsimp [γ, d]; module
    rw [hpt]
    exact (convex_rosenSlice hX_conv ν xHat) (self_mem_rosenSlice ν hxHat) hw
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hminty := hmvi.2 (playerUpdate xHat ν (γ t))
    (mem_cavazzutiCross_iff.mpr ⟨ν, γ t, hγ_mem, rfl⟩)
  rw [inner_playerUpdate_sub_self, rosenPseudogradient_apply, playerUpdate_self] at hminty
  have hupd_eq : (fun y ↦ θ ν (playerUpdate (playerUpdate xHat ν (γ t)) ν y)) =
      fun y ↦ θ ν (playerUpdate xHat ν y) := by ext y; rw [playerUpdate_idem]
  rw [hupd_eq] at hminty
  have hsub_t : γ t - xHat ν = t • d := by dsimp [γ]; module
  rw [hsub_t, real_inner_smul_right] at hminty
  have hgrad_nonneg : 0 ≤ inner ℝ (gradient (fun y ↦ θ ν (playerUpdate xHat ν y)) (γ t)) d :=
    nonneg_of_mul_nonneg_right hminty ht.1
  have hφ0 : φ 0 = θ ν xHat := by simp [φ, γ]
  have hφ1 : φ 1 = θ ν (playerUpdate xHat ν w) := by simp [φ, γ, d]
  rw [hφ1, hφ0, sub_zero, div_one] at hslope
  linarith

/-- **Cavazzuti Minty necessity**: on nonempty `N`, when each `θ ν` is differentiable everywhere
and each slice `fun y ↦ θ ν (playerUpdate xHat ν y)` is quasiconvex on `rosenSlice X ν xHat`,
every Rosen generalized Nash equilibrium `xHat` solves
`MVI({rosenPseudogradient θ}, cavazzutiCross X xHat)`. -/
theorem isSetValuedMVISol_rosenPseudogradient_cavazzutiCross_of_isRosenGenNashEquilibrium
    [Nonempty N] [∀ ν, CompleteSpace (E ν)] {X : Set (PiLp 2 E)}
    {θ : N → PiLp 2 E → ℝ} (hdiff : ∀ ν, Differentiable ℝ (θ ν)) {xHat : PiLp 2 E}
    (hqc : ∀ ν, QuasiconvexOn ℝ (rosenSlice X ν xHat) (fun y ↦ θ ν (playerUpdate xHat ν y)))
    (heq : IsRosenGenNashEquilibrium X θ xHat) :
    IsSetValuedMVISol (fun z ↦ {rosenPseudogradient θ z}) (cavazzutiCross X xHat) xHat := by
  rw [isSetValuedMVISol_singleton_iff]
  refine ⟨self_mem_cavazzutiCross heq.mem, fun y hy ↦ ?_⟩
  rcases mem_cavazzutiCross_iff.mp hy with ⟨ν, z, hz, rfl⟩
  rw [inner_playerUpdate_sub_self, rosenPseudogradient_apply, playerUpdate_self]
  have hupd_eq : (fun w ↦ θ ν (playerUpdate (playerUpdate xHat ν z) ν w)) =
      fun w ↦ θ ν (playerUpdate xHat ν w) := by ext w; rw [playerUpdate_idem]
  rw [hupd_eq]
  have hderiv := hasDerivAt_playerUpdate_segment (hdiff ν) xHat ν z (xHat ν - z) 0
  simp only [zero_smul, add_zero] at hderiv
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (θ ν (playerUpdate xHat ν (z + t • (xHat ν - z))) -
      θ ν (playerUpdate xHat ν z))) (𝓝[>] (0 : ℝ))
      (𝓝 (inner ℝ (gradient (fun w ↦ θ ν (playerUpdate xHat ν w)) z) (xHat ν - z))) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
    simpa [smul_eq_mul] using h0
  have hnonpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ * (θ ν (playerUpdate xHat ν (z + t • (xHat ν - z))) -
        θ ν (playerUpdate xHat ν z)) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hpt : z + t • (xHat ν - z) = (1 - t) • z + t • xHat ν := by module
    have hqc_le := ((quasiconvexOn_iff_le_max.mp (hqc ν)).2 hz (self_mem_rosenSlice ν heq.mem)
      (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t))
    rw [← hpt, playerUpdate_eq_self] at hqc_le
    rw [max_eq_left (heq.le hz)] at hqc_le
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht0.le) (sub_nonpos.mpr hqc_le)
  have hinner_le : inner ℝ (gradient (fun w ↦ θ ν (playerUpdate xHat ν w)) z) (xHat ν - z) ≤ 0 :=
    le_of_tendsto hslope hnonpos
  have hneg : z - xHat ν = -(xHat ν - z) := by abel
  rw [hneg, inner_neg_right, neg_nonneg]; exact hinner_le

/-- **Cavazzuti Minty equilibrium characterization** (Cavazzuti–Pappalardo–Passacantando). -/
theorem isRosenGenNashEquilibrium_iff_isSetValuedMVISol_rosenPseudogradient_cavazzutiCross
    [Nonempty N] [∀ ν, CompleteSpace (E ν)] {X : Set (PiLp 2 E)} (hX_conv : Convex ℝ X)
    {θ : N → PiLp 2 E → ℝ} (hdiff : ∀ ν, Differentiable ℝ (θ ν)) {xHat : PiLp 2 E}
    (hqc : ∀ ν, QuasiconvexOn ℝ (rosenSlice X ν xHat) (fun y ↦ θ ν (playerUpdate xHat ν y))) :
    IsRosenGenNashEquilibrium X θ xHat ↔
      IsSetValuedMVISol (fun z ↦ {rosenPseudogradient θ z}) (cavazzutiCross X xHat) xHat :=
  ⟨isSetValuedMVISol_rosenPseudogradient_cavazzutiCross_of_isRosenGenNashEquilibrium hdiff hqc,
    isRosenGenNashEquilibrium_of_isSetValuedMVISol_rosenPseudogradient_cavazzutiCross
      hX_conv hdiff⟩

/-- **Cavazzuti global Minty sufficiency**: on convex `X` with differentiable losses `θ ν`, any
solution of `MVI({rosenPseudogradient θ}, X)` is a Rosen generalized Nash equilibrium on `X`. -/
theorem isRosenGenNashEquilibrium_of_isSetValuedMVISol_rosenPseudogradient
    [∀ ν, CompleteSpace (E ν)] {X : Set (PiLp 2 E)} (hX_conv : Convex ℝ X)
    {θ : N → PiLp 2 E → ℝ} (hdiff : ∀ ν, Differentiable ℝ (θ ν)) {xHat : PiLp 2 E}
    (hmvi : IsSetValuedMVISol (fun z ↦ {rosenPseudogradient θ z}) X xHat) :
    IsRosenGenNashEquilibrium X θ xHat := by
  by_cases hN : Nonempty N
  · exact isRosenGenNashEquilibrium_of_isSetValuedMVISol_rosenPseudogradient_cavazzutiCross hX_conv
      hdiff (hmvi.mono_set (cavazzutiCross_subset X xHat) (self_mem_cavazzutiCross hmvi.mem))
  · exact isRosenGenNashEquilibrium_iff.mpr ⟨hmvi.mem, fun ν ↦ (hN ⟨ν⟩).elim⟩

private lemma mvi_cavazzuti_of_coord [Nonempty N] {T : PiLp 2 E → Set (PiLp 2 E)}
    {X : Set (PiLp 2 E)} {xHat : PiLp 2 E} (hxHat : xHat ∈ X)
    (hcoord : ∀ ν z, z ∈ rosenSlice X ν xHat → ∀ yStar ∈ T (playerUpdate xHat ν z),
      0 ≤ inner ℝ (yStar ν) (z - xHat ν)) : IsSetValuedMVISol T (cavazzutiCross X xHat) xHat := by
  rw [isSetValuedMVISol_iff]
  refine ⟨self_mem_cavazzutiCross hxHat, fun y hy yStar hyStar ↦ ?_⟩
  rcases mem_cavazzutiCross_iff.mp hy with ⟨ν, z, hz, rfl⟩
  rw [inner_playerUpdate_sub_self]
  exact hcoord ν z hz yStar hyStar

/-- **Unconditional normal-cone Minty necessity**: on nonempty `N`, every Rosen generalized Nash
equilibrium `xHat` solves `MVI(rosenSublevelNormalOp θ, cavazzutiCross X xHat)`. -/
theorem isMVISol_rosenSublevelNormalOp_cavazzutiCross_of_isRosenGenNashEquilibrium
    [Nonempty N] {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {xHat : PiLp 2 E}
    (heq : IsRosenGenNashEquilibrium X θ xHat) :
    IsSetValuedMVISol (rosenSublevelNormalOp θ) (cavazzutiCross X xHat) xHat :=
  mvi_cavazzuti_of_coord heq.mem fun ν z hz yStar hyStar ↦ by
    have hν := (mem_rosenSublevelNormalOp_iff.mp hyStar) ν
    simp only [playerUpdate_self, playerUpdate_idem] at hν
    exact forall_inner_nonneg_sublevelNormalCone_of_isMinOn
      (fun w hw ↦ by simpa [playerUpdate_eq_self] using heq.le hw) z hz (yStar ν) hν

private lemma inner_nonneg_of_cavazzuti_single_mvi
    {T : PiLp 2 E → Set (PiLp 2 E)} {X : Set (PiLp 2 E)} {xHat : PiLp 2 E}
    (hmvi : IsSetValuedMVISol T (cavazzutiCross X xHat) xHat)
    (ν : N) {z zStar : E ν} (hz : z ∈ rosenSlice X ν xHat)
    (hmem : PiLp.single 2 ν zStar ∈ T (playerUpdate xHat ν z)) :
    0 ≤ inner ℝ zStar (z - xHat ν) := by
  have hyz : playerUpdate xHat ν z ∈ cavazzutiCross X xHat :=
    mem_cavazzutiCross_iff.mpr ⟨ν, z, hz, rfl⟩
  simpa only [inner_playerUpdate_sub_self, PiLp.single_eq_same] using hmvi.inner_nonneg hyz hmem

omit [Fintype N] in
private lemma rosenStrictNormalOp_single_mem {θ : N → PiLp 2 E → ℝ} {xHat : PiLp 2 E} {ν : N}
    {z zStar : E ν} (hz : zStar ∈ strictNormalCone (fun w ↦ θ ν (playerUpdate xHat ν w)) z) :
    PiLp.single 2 ν zStar ∈ rosenStrictNormalOp θ (playerUpdate xHat ν z) := fun μ ↦ by
  rcases eq_or_ne μ ν with rfl | hμ
  · simpa [playerUpdate_idem] using hz
  · simp [PiLp.single_eq_of_ne 2 hμ, mem_strictNormalCone_iff]

omit [Fintype N] in
private lemma rosenAdjustedNormalOp_single_mem {θ : N → PiLp 2 E → ℝ} {xHat : PiLp 2 E} {ν : N}
    {z zStar : E ν} (hz : zStar ∈ adjustedNormalCone (fun w ↦ θ ν (playerUpdate xHat ν w)) z) :
    PiLp.single 2 ν zStar ∈ rosenAdjustedNormalOp θ (playerUpdate xHat ν z) := fun μ ↦ by
  rcases eq_or_ne μ ν with rfl | hμ
  · simpa [playerUpdate_idem] using hz
  · simp [PiLp.single_eq_of_ne 2 hμ, mem_adjustedNormalCone_iff]

/-- **Strict normal-cone Minty sufficiency**: on real Hilbert spaces `E ν` and convex `X`, if
each `θ ν` is continuous and globally quasiconvex in player `ν`'s variable, any solution of
`MVI(rosenStrictNormalOp θ, cavazzutiCross X xHat)` is a Rosen generalized Nash equilibrium. -/
theorem isRosenGenNashEquilibrium_of_isSetValuedMVISol_rosenStrictNormalOp_cavazzutiCross
    [∀ ν, CompleteSpace (E ν)] {X : Set (PiLp 2 E)} (hX_conv : Convex ℝ X)
    {θ : N → PiLp 2 E → ℝ} (hθ : ∀ ν, Continuous (θ ν)) {xHat : PiLp 2 E}
    (hqc : ∀ ν, QuasiconvexOn ℝ Set.univ (fun y ↦ θ ν (playerUpdate xHat ν y)))
    (hmvi : IsSetValuedMVISol (rosenStrictNormalOp θ) (cavazzutiCross X xHat) xHat) :
    IsRosenGenNashEquilibrium X θ xHat := by
  have hxHat : xHat ∈ X := cavazzutiCross_subset X xHat hmvi.mem
  exact isRosenGenNashEquilibrium_iff.mpr ⟨hxHat, fun ν y hy ↦ by
    simpa [playerUpdate_eq_self] using (isMinOn_of_forall_inner_nonneg_strictNormalCone
      (convex_rosenSlice hX_conv ν xHat) ((hθ ν).comp (continuous_playerUpdate_right xHat ν))
      (hqc ν) (self_mem_rosenSlice ν hxHat) fun z hz zStar hzStar ↦
      inner_nonneg_of_cavazzuti_single_mvi hmvi ν hz (rosenStrictNormalOp_single_mem hzStar)) hy⟩

/-- **Pseudo-continuous strict normal-cone Minty sufficiency**. -/
theorem isRosenGenNashEquilibrium_of_isMVISol_rosenStrictNormalOp_of_pseudoContinuous
    [∀ ν, CompleteSpace (E ν)] {X : Set (PiLp 2 E)} (hX_conv : Convex ℝ X)
    {θ : N → PiLp 2 E → ℝ} (hθ : ∀ ν, IsPseudoContinuous (θ ν)) {xHat : PiLp 2 E}
    (hqc : ∀ ν, QuasiconvexOn ℝ Set.univ (fun y ↦ θ ν (playerUpdate xHat ν y)))
    (hmvi : IsSetValuedMVISol (rosenStrictNormalOp θ) (cavazzutiCross X xHat) xHat) :
    IsRosenGenNashEquilibrium X θ xHat := by
  have hxHat : xHat ∈ X := cavazzutiCross_subset X xHat hmvi.mem
  exact isRosenGenNashEquilibrium_iff.mpr ⟨hxHat, fun ν y hy ↦ by
    simpa [playerUpdate_eq_self] using
      (isMinOn_of_forall_inner_nonneg_strictNormalCone_of_isPseudoContinuous
        (convex_rosenSlice hX_conv ν xHat)
        ((hθ ν).comp_continuous (continuous_playerUpdate_right xHat ν)) (hqc ν)
        (self_mem_rosenSlice ν hxHat) fun z hz zStar hzStar ↦
        inner_nonneg_of_cavazzuti_single_mvi hmvi ν hz (rosenStrictNormalOp_single_mem hzStar)) hy⟩

/-- **Adjusted normal-cone Minty sufficiency**: on real Hilbert spaces `E ν` and convex `X`, if
each `θ ν` is continuous and globally quasiconvex in player `ν`'s variable, any solution of
`MVI(rosenAdjustedNormalOp θ, cavazzutiCross X xHat)` is a Rosen generalized Nash equilibrium. -/
theorem isRosenGenNashEquilibrium_of_isMVISol_rosenAdjustedNormalOp_cavazzutiCross
    [∀ ν, CompleteSpace (E ν)] {X : Set (PiLp 2 E)} (hX_conv : Convex ℝ X)
    {θ : N → PiLp 2 E → ℝ} (hθ : ∀ ν, Continuous (θ ν)) {xHat : PiLp 2 E}
    (hqc : ∀ ν, QuasiconvexOn ℝ Set.univ (fun y ↦ θ ν (playerUpdate xHat ν y)))
    (hmvi : IsSetValuedMVISol (rosenAdjustedNormalOp θ) (cavazzutiCross X xHat) xHat) :
    IsRosenGenNashEquilibrium X θ xHat := by
  have hxHat : xHat ∈ X := cavazzutiCross_subset X xHat hmvi.mem
  exact isRosenGenNashEquilibrium_iff.mpr ⟨hxHat, fun ν y hy ↦ by
    simpa [playerUpdate_eq_self] using (isMinOn_of_forall_inner_nonneg_adjustedNormalCone
      (convex_rosenSlice hX_conv ν xHat)
      (show Continuous (fun y ↦ θ ν (playerUpdate xHat ν y)) from
        (hθ ν).comp (continuous_playerUpdate_right xHat ν))
      (hqc ν) (self_mem_rosenSlice ν hxHat) fun z hz zStar hzStar ↦
      inner_nonneg_of_cavazzuti_single_mvi hmvi ν hz
        (rosenAdjustedNormalOp_single_mem hzStar)) hy⟩

/-- **Pseudo-continuous adjusted normal-cone Minty sufficiency**. -/
theorem isRosenGenNashEquilibrium_of_isMVISol_rosenAdjustedNormalOp_of_pseudoContinuous
    [∀ ν, CompleteSpace (E ν)] {X : Set (PiLp 2 E)} (hX_conv : Convex ℝ X)
    {θ : N → PiLp 2 E → ℝ} (hθ : ∀ ν, IsPseudoContinuous (θ ν)) {xHat : PiLp 2 E}
    (hqc : ∀ ν, QuasiconvexOn ℝ Set.univ (fun y ↦ θ ν (playerUpdate xHat ν y)))
    (hmvi : IsSetValuedMVISol (rosenAdjustedNormalOp θ) (cavazzutiCross X xHat) xHat) :
    IsRosenGenNashEquilibrium X θ xHat := by
  have hxHat : xHat ∈ X := cavazzutiCross_subset X xHat hmvi.mem
  exact isRosenGenNashEquilibrium_iff.mpr ⟨hxHat, fun ν y hy ↦ by
    simpa [playerUpdate_eq_self] using
      (isMinOn_of_forall_inner_nonneg_adjustedNormalCone_of_isPseudoContinuous
        (convex_rosenSlice hX_conv ν xHat)
        (show IsPseudoContinuous (fun y ↦ θ ν (playerUpdate xHat ν y)) from
          (hθ ν).comp_continuous (continuous_playerUpdate_right xHat ν))
        (hqc ν) (self_mem_rosenSlice ν hxHat) fun z hz zStar hzStar ↦
        inner_nonneg_of_cavazzuti_single_mvi hmvi ν hz
          (rosenAdjustedNormalOp_single_mem hzStar)) hy⟩

/-- **Repaired necessity for `rosenAdjustedNormalOp` under global semi-strict quasiconvexity**. -/
theorem isMVISol_rosenAdjustedNormalOp_cavazzutiCross_of_isRosenGenNashEquilibrium
    [Nonempty N] {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {xHat : PiLp 2 E}
    (hssq : ∀ ν, IsSemiStrictlyQuasiconvexOn Set.univ (fun y ↦ θ ν (playerUpdate xHat ν y)))
    (heq : IsRosenGenNashEquilibrium X θ xHat) :
    IsSetValuedMVISol (rosenAdjustedNormalOp θ) (cavazzutiCross X xHat) xHat :=
  mvi_cavazzuti_of_coord heq.mem fun ν z hz yStar hyStar ↦ by
    have hν := (mem_rosenAdjustedNormalOp_iff.mp hyStar) ν
    simp only [playerUpdate_self, playerUpdate_idem] at hν
    exact forall_inner_nonneg_adjustedNormalCone_of_isMinOn (hssq ν)
      (fun w hw ↦ by simpa [playerUpdate_eq_self] using heq.le hw) z hz (yStar ν) hν

/-- **Full adjusted normal-cone Minty equivalence** under continuity and global semi-strict
quasiconvexity in each player's coordinate. -/
theorem isRosenGenNashEquilibrium_iff_isMVISol_rosenAdjustedNormalOp_cavazzutiCross
    [Nonempty N] [∀ ν, CompleteSpace (E ν)] {X : Set (PiLp 2 E)} (hX_conv : Convex ℝ X)
    {θ : N → PiLp 2 E → ℝ} (hθ : ∀ ν, Continuous (θ ν)) {xHat : PiLp 2 E}
    (hssq : ∀ ν, IsSemiStrictlyQuasiconvexOn Set.univ (fun y ↦ θ ν (playerUpdate xHat ν y))) :
    IsRosenGenNashEquilibrium X θ xHat ↔
      IsSetValuedMVISol (rosenAdjustedNormalOp θ) (cavazzutiCross X xHat) xHat :=
  ⟨isMVISol_rosenAdjustedNormalOp_cavazzutiCross_of_isRosenGenNashEquilibrium hssq,
    isRosenGenNashEquilibrium_of_isMVISol_rosenAdjustedNormalOp_cavazzutiCross
      hX_conv hθ fun ν ↦ (hssq ν).quasiconvexOn⟩

/-- **Pseudo-continuous adjusted normal-cone Minty equivalence** under global semi-strict
quasiconvexity in each player's coordinate. -/
theorem isRosenGenNashEquilibrium_iff_isMVISol_rosenAdjustedNormalOp_of_pseudoContinuous
    [Nonempty N] [∀ ν, CompleteSpace (E ν)] {X : Set (PiLp 2 E)} (hX_conv : Convex ℝ X)
    {θ : N → PiLp 2 E → ℝ} (hθ : ∀ ν, IsPseudoContinuous (θ ν)) {xHat : PiLp 2 E}
    (hssq : ∀ ν, IsSemiStrictlyQuasiconvexOn Set.univ (fun y ↦ θ ν (playerUpdate xHat ν y))) :
    IsRosenGenNashEquilibrium X θ xHat ↔
      IsSetValuedMVISol (rosenAdjustedNormalOp θ) (cavazzutiCross X xHat) xHat :=
  ⟨isMVISol_rosenAdjustedNormalOp_cavazzutiCross_of_isRosenGenNashEquilibrium hssq,
    isRosenGenNashEquilibrium_of_isMVISol_rosenAdjustedNormalOp_of_pseudoContinuous
      hX_conv hθ fun ν ↦ (hssq ν).quasiconvexOn⟩

/-- **Strict-equilibrium necessity for `rosenAdjustedNormalOp`**. -/
theorem isSetValuedMVISol_rosenAdjustedNormalOp_cavazzutiCross_of_strict
    [Nonempty N] {X : Set (PiLp 2 E)} {θ : N → PiLp 2 E → ℝ} {xHat : PiLp 2 E}
    (hxHat : xHat ∈ X) (hstrict : ∀ ν, ∀ y ∈ rosenSlice X ν xHat,
      y ≠ xHat ν → θ ν xHat < θ ν (playerUpdate xHat ν y)) :
    IsSetValuedMVISol (rosenAdjustedNormalOp θ) (cavazzutiCross X xHat) xHat :=
  mvi_cavazzuti_of_coord hxHat fun ν z hz yStar hyStar ↦ by
    have hν := (mem_rosenAdjustedNormalOp_iff.mp hyStar) ν
    simp only [playerUpdate_self, playerUpdate_idem] at hν
    exact forall_inner_nonneg_adjustedNormalCone_of_strict_isMinOn
      (fun w hw hne ↦ by simpa [playerUpdate_eq_self] using hstrict ν w hw hne) z hz (yStar ν) hν

/-- **Unconstrained necessity for `rosenAdjustedNormalOp` on `Set.univ`**. -/
theorem isSetValuedMVISol_rosenAdjustedNormalOp_cavazzutiCross_univ
    [Nonempty N] {θ : N → PiLp 2 E → ℝ} {xHat : PiLp 2 E}
    (heq : IsRosenGenNashEquilibrium (Set.univ : Set (PiLp 2 E)) θ xHat) :
    IsSetValuedMVISol (rosenAdjustedNormalOp θ) (cavazzutiCross Set.univ xHat) xHat :=
  mvi_cavazzuti_of_coord heq.mem fun ν z _ yStar hyStar ↦ by
    have hν := (mem_rosenAdjustedNormalOp_iff.mp hyStar) ν
    simp only [playerUpdate_self, playerUpdate_idem] at hν
    exact forall_inner_nonneg_adjustedNormalCone_of_isMinOn_univ (fun w _ ↦ by
      simpa [playerUpdate_eq_self] using heq.le (by simp : w ∈ rosenSlice Set.univ ν xHat))
      z (yStar ν) hν

/-- **Unconstrained adjusted normal-cone Minty equivalence on `Set.univ`**. -/
theorem isRosenGenNashEquilibrium_univ_iff_isMVISol_rosenAdjustedNormalOp_cavazzutiCross
    [Nonempty N] [∀ ν, CompleteSpace (E ν)] {θ : N → PiLp 2 E → ℝ}
    (hθ : ∀ ν, IsPseudoContinuous (θ ν)) {xHat : PiLp 2 E}
    (hqc : ∀ ν, QuasiconvexOn ℝ Set.univ (fun y ↦ θ ν (playerUpdate xHat ν y))) :
    IsRosenGenNashEquilibrium (Set.univ : Set (PiLp 2 E)) θ xHat ↔
      IsSetValuedMVISol (rosenAdjustedNormalOp θ) (cavazzutiCross Set.univ xHat) xHat :=
  ⟨isSetValuedMVISol_rosenAdjustedNormalOp_cavazzutiCross_univ,
    isRosenGenNashEquilibrium_of_isMVISol_rosenAdjustedNormalOp_of_pseudoContinuous
      convex_univ hθ hqc⟩

end CavazzutiMinty

/-! ### Concrete positive and sharpness witnesses -/

section RosenWitnesses

/-- The coupled standard `2`-simplex triangle `{(x₀, x₁) | 0 ≤ x₀ ∧ 0 ≤ x₁ ∧ x₀ + x₁ ≤ 1}` in
`EuclideanSpace ℝ (Fin 2)`. -/
def rosenSimplex : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

/-- Definitional equality for `PaperLib.GameTheory.rosenSimplex`. -/
theorem rosenSimplex_def :
    rosenSimplex = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} := by rfl

/-- Membership characterization for `PaperLib.GameTheory.rosenSimplex`. -/
@[grind =]
theorem mem_rosenSimplex_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rosenSimplex ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := Iff.rfl

/-- `rosenSimplex` is strictly smaller than its projection box
`piLpStrategySet (rosenProj rosenSimplex)`. -/
theorem rosenSimplex_ne_box : rosenSimplex ≠ piLpStrategySet (rosenProj rosenSimplex) := by
  intro heq
  have h10 : WithLp.toLp 2 ![1, 0] ∈ rosenSimplex := by norm_num [rosenSimplex]
  have h01 : WithLp.toLp 2 ![0, 1] ∈ rosenSimplex := by norm_num [rosenSimplex]
  have h11 : WithLp.toLp 2 ![1, 1] ∈ piLpStrategySet (rosenProj rosenSimplex) := by
    intro ν; fin_cases ν
    · exact mem_rosenProj_iff.mpr ⟨WithLp.toLp 2 ![1, 0], h10, rfl⟩
    · exact mem_rosenProj_iff.mpr ⟨WithLp.toLp 2 ![0, 1], h01, rfl⟩
  rw [← heq] at h11; norm_num [rosenSimplex] at h11

/-- Non-convex, coupled quasiconvex loss profile on `EuclideanSpace ℝ (Fin 2)`:
`θ₀(x) = min |x₀ - x₁| 1` and `θ₁(x) = (1 / 2 - x₁)^3 + (1 / 2 - x₁)`. -/
noncomputable def rosenSimplexLoss (ν : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ν = 0 then min |x 0 - x 1| 1 else (1 / 2 - x 1) ^ 3 + (1 / 2 - x 1)

/-- Definitional equality for `PaperLib.GameTheory.rosenSimplexLoss`. -/
theorem rosenSimplexLoss_def (ν : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    rosenSimplexLoss ν x =
      if ν = 0 then min |x 0 - x 1| 1 else (1 / 2 - x 1) ^ 3 + (1 / 2 - x 1) := by rfl

/-- Player `0` loss evaluation for `PaperLib.GameTheory.rosenSimplexLoss`. -/
@[simp, grind =]
theorem rosenSimplexLoss_zero (x : EuclideanSpace ℝ (Fin 2)) :
    rosenSimplexLoss 0 x = min |x 0 - x 1| 1 := by rfl

/-- Player `1` loss evaluation for `PaperLib.GameTheory.rosenSimplexLoss`. -/
@[simp, grind =]
theorem rosenSimplexLoss_one (x : EuclideanSpace ℝ (Fin 2)) :
    rosenSimplexLoss 1 x = (1 / 2 - x 1) ^ 3 + (1 / 2 - x 1) := by rfl

/-- **Positive genuinely coupled non-convex RGNEP witness**: `(rosenSimplex, rosenSimplexLoss)`
satisfies every hypothesis of `exists_isRosenGenNashEquilibrium_of_quasiconvexOn`. -/
theorem exists_isRosenGenNashEquilibrium_rosenSimplexLoss :
    (rosenSimplex).Nonempty ∧ IsCompact rosenSimplex ∧ Convex ℝ rosenSimplex ∧
      (∀ ν, Continuous (rosenSimplexLoss ν)) ∧
      (∀ ν, ∀ x ∈ rosenSimplex,
        QuasiconvexOn ℝ Set.univ (fun y ↦ rosenSimplexLoss ν (playerUpdate x ν y))) ∧
      ∃ x, IsRosenGenNashEquilibrium rosenSimplex rosenSimplexLoss x := by
  have hne : rosenSimplex.Nonempty := ⟨0, by norm_num [rosenSimplex]⟩
  have hsub : rosenSimplex ⊆ piLpStrategySet (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    intro x hx ν; have hx' := mem_rosenSimplex_iff.mp hx
    fin_cases ν <;> dsimp <;>
      exact ⟨by linarith [hx'.1, hx'.2.1], by linarith [hx'.1, hx'.2.1, hx'.2.2]⟩
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hclosed : IsClosed rosenSimplex := by
    have heq : rosenSimplex = ({x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩
        {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1}) ∩
        {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 1} := by ext x; simp [rosenSimplex, and_assoc]
    rw [heq]
    exact ((isClosed_le continuous_const h0).inter (isClosed_le continuous_const h1)).inter
      (isClosed_le (h0.add h1) continuous_const)
  have hcomp : IsCompact rosenSimplex :=
    (isCompact_piLpStrategySet fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub
  have hconv : Convex ℝ rosenSimplex := fun x hx y hy a b ha hb _ ↦ by
    have hx' := mem_rosenSimplex_iff.mp hx; have hy' := mem_rosenSimplex_iff.mp hy
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> nlinarith
  have hcont : ∀ ν, Continuous (rosenSimplexLoss ν) := fun ν ↦ by
    fin_cases ν
    · exact ((h0.sub h1).abs).min continuous_const
    · exact ((continuous_const.sub h1).pow 3).add (continuous_const.sub h1)
  have hqc : ∀ ν, ∀ x ∈ rosenSimplex,
      QuasiconvexOn ℝ Set.univ (fun y ↦ rosenSimplexLoss ν (playerUpdate x ν y)) := by
    intro ν x _; fin_cases ν <;> dsimp
    · rw [quasiconvexOn_iff_le_max]
      refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
      simp only [rosenSimplexLoss_zero, playerUpdate_self,
        playerUpdate_of_ne x (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
      have hlin : (a * y₁ + b * y₂) - x 1 = a * (y₁ - x 1) + b * (y₂ - x 1) := by
        calc (a * y₁ + b * y₂) - x 1 = (a * y₁ + b * y₂) - (a + b) * x 1 := by rw [hab, one_mul]
          _ = a * (y₁ - x 1) + b * (y₂ - x 1) := by ring
      have habs : |(a * y₁ + b * y₂) - x 1| ≤ max |y₁ - x 1| |y₂ - x 1| := by
        rw [hlin]; calc |a * (y₁ - x 1) + b * (y₂ - x 1)|
            ≤ |a * (y₁ - x 1)| + |b * (y₂ - x 1)| := abs_add_le _ _
          _ = a * |y₁ - x 1| + b * |y₂ - x 1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * max |y₁ - x 1| |y₂ - x 1| + b * max |y₁ - x 1| |y₂ - x 1| := add_le_add
              (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
          _ = max |y₁ - x 1| |y₂ - x 1| := by rw [← add_mul, hab, one_mul]
      rcases le_total |y₁ - x 1| |y₂ - x 1| with h12 | h21
      · rw [max_eq_right h12] at habs; exact (min_le_min habs le_rfl).trans (le_max_right _ _)
      · rw [max_eq_left h21] at habs; exact (min_le_min habs le_rfl).trans (le_max_left _ _)
    · have hanti : Antitone (fun y : ℝ ↦ (1 / 2 - y) ^ 3 + (1 / 2 - y)) := fun u v huv ↦ by
        have hpow : (1 / 2 - v) ^ 3 ≤ (1 / 2 - u) ^ 3 :=
          ((by decide : Odd 3).strictMono_pow.monotone) (by linarith)
        linarith
      have heq : (fun y : ℝ ↦ rosenSimplexLoss 1 (playerUpdate x 1 y)) =
          fun y : ℝ ↦ (1 / 2 - y) ^ 3 + (1 / 2 - y) := by
        ext y; simp only [rosenSimplexLoss_one, playerUpdate_self]
      change QuasiconvexOn ℝ Set.univ (fun y : ℝ ↦ rosenSimplexLoss 1 (playerUpdate x 1 y))
      rw [heq]; exact hanti.quasiconvexOn
  exact ⟨hne, hcomp, hconv, hcont, hqc,
    exists_isRosenGenNashEquilibrium_of_quasiconvexOn hne hcomp hconv hcont hqc⟩

/-- Explicit coupled boundary equilibrium `(1 / 2, 1 / 2)` for `rosenSimplexLoss` on
`rosenSimplex`. -/
theorem isRosenGenNashEquilibrium_rosenSimplexLoss_midpoint :
    IsRosenGenNashEquilibrium rosenSimplex rosenSimplexLoss (WithLp.toLp 2 ![1 / 2, 1 / 2]) := by
  rw [isRosenGenNashEquilibrium_iff]
  refine ⟨by norm_num [rosenSimplex], fun ν y hy ↦ ?_⟩
  rw [mem_rosenSlice_iff, mem_rosenSimplex_iff] at hy
  fin_cases ν <;> dsimp at hy ⊢
  · simp only [rosenSimplexLoss_zero, playerUpdate_self,
      playerUpdate_of_ne _ (by decide : (1 : Fin 2) ≠ 0)]
    norm_num [le_min_iff]
  · simp only [rosenSimplexLoss_one, playerUpdate_self]
    simp only [playerUpdate_self, playerUpdate_of_ne _ (by decide : (0 : Fin 2) ≠ 1)] at hy
    norm_num at hy ⊢
    have hnonneg : 0 ≤ 1 / 2 - y := by linarith [hy.2]
    positivity

/-- Player `0`'s unilateral slice of `rosenSimplexLoss` at `(0, 0)` fails convexity on `ℝ`. -/
theorem not_convexOn_rosenSimplexLoss_zero : ¬ ConvexOn ℝ Set.univ
    (fun y : ℝ ↦ rosenSimplexLoss 0 (playerUpdate (0 : EuclideanSpace ℝ (Fin 2)) 0 y)) := by
  intro hc
  have h := hc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [rosenSimplexLoss_zero, playerUpdate_self,
    playerUpdate_of_ne (0 : EuclideanSpace ℝ (Fin 2)) (by decide : (1 : Fin 2) ≠ 0),
    PiLp.zero_apply, sub_zero, smul_eq_mul] at h
  norm_num at h

/-- **Compactness sharpness witness**: on `Set.univ : Set (EuclideanSpace ℝ (Fin 2))`, the linear
loss profile `θ ν x = x ν` admits no Rosen generalized Nash equilibrium. -/
theorem not_exists_isRosenGenNashEquilibrium_univ_coord :
    ¬ ∃ x : EuclideanSpace ℝ (Fin 2), IsRosenGenNashEquilibrium Set.univ (fun ν x ↦ x ν) x := by
  rintro ⟨x, hx⟩
  have h := hx.le (ν := 0) (y := x 0 - 1) (by simp)
  simp only [playerUpdate_self] at h
  linarith

/-- **Sharpness witness for adjusted normal-cone Minty necessity**: on `[-1, 1]` in
`EuclideanSpace ℝ (Fin 1)`, `θ 0 x = min 0 (1 - x 0)` attains a Rosen equilibrium at `-1` that
fails `MVI(rosenAdjustedNormalOp θ, cavazzutiCross X xHat)`. -/
theorem not_isSetValuedMVISol_rosenAdjustedNormalOp_minZeroOneSub :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := piLpStrategySet fun _ ↦ Set.Icc (-1 : ℝ) 1
    let θ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ min 0 (1 - x 0)
    let xHat : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ -1
    IsRosenGenNashEquilibrium X θ xHat ∧
      ¬ IsSetValuedMVISol (rosenAdjustedNormalOp θ) (cavazzutiCross X xHat) xHat := by
  intro X θ xHat
  obtain ⟨_, _, _, _, _, w, hw, wStar, hwStar, hw_lt⟩ :=
    not_forall_inner_nonneg_adjustedNormalCone_of_isMinOn_min_zero_one_sub
  refine ⟨isRosenGenNashEquilibrium_iff.mpr
      ⟨fun i ↦ by fin_cases i; norm_num [xHat], fun i y hy ↦ ?_⟩, fun hmvi ↦ ?_⟩
  · fin_cases i; rw [mem_rosenSlice_iff, mem_piLpStrategySet_iff] at hy
    have hy0 : y ∈ Set.Icc (-1 : ℝ) 1 := by simpa using hy 0
    change min 0 (1 - xHat 0) ≤ min 0 (1 - (playerUpdate xHat 0 y) 0); rw [playerUpdate_self]
    have h0 : min 0 (1 - xHat 0) = 0 := by norm_num [xHat]
    have hy' : min 0 (1 - y) = 0 := min_eq_left (by linarith [hy0.2]); linarith
  · have hw_slice : w ∈ rosenSlice X 0 xHat := by
      rw [mem_rosenSlice_iff, mem_piLpStrategySet_iff]; intro i; fin_cases i; simpa using hw
    have hy_mem : playerUpdate xHat 0 w ∈ cavazzutiCross X xHat :=
      mem_cavazzutiCross_iff.mpr ⟨0, w, hw_slice, rfl⟩
    let yStar : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) wStar
    have hyStar_mem : yStar ∈ rosenAdjustedNormalOp θ (playerUpdate xHat 0 w) := by
      intro i; fin_cases i; simpa [yStar, θ, playerUpdate_self] using hwStar
    have hle := hmvi.inner_nonneg hy_mem hyStar_mem
    have hlt' : inner ℝ yStar (playerUpdate xHat 0 w - xHat) < 0 := by
      simpa [yStar, xHat, inner_playerUpdate_sub_self] using hw_lt
    linarith

end RosenWitnesses

end PaperLib.GameTheory

end
