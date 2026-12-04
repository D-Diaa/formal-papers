module

public import PaperLib.AlgebraicGeometry.Arithmetic.ArithmeticHodgeHilbertSamuel.ArakelovHodgeIndex
public import PaperLib.AlgebraicGeometry.Arithmetic.ArithmeticHodgeHilbertSamuel.DeligneArithmeticPairing
public import PaperLib.AlgebraicGeometry.Arithmetic.ArithmeticHodgeHilbertSamuel.FubiniStudyLattice
public import PaperLib.AlgebraicGeometry.Arithmetic.ArithmeticHodgeHilbertSamuel.HilbertSamuelAsymptotic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Arakelov Hilbert–Samuel Synthesis, Ray Differentiability, Small Sections, and Witnesses

This module synthesizes the three arithmetic Hodge and Hilbert–Samuel foundations—Deligne
arithmetic intersection pairings (`IsArithmeticPairing`, `IsArithNefCone`), geometry-of-numbers
arithmetic Hilbert–Samuel asymptotics (`arithEulerChar`, `h0Hat`, `arithVolume`), and arithmetic
Hodge index / Khovanskii–Teissier / Brunn–Minkowski inequalities (`HasArithHodgeIndexAt`,
`HasSignatureOneNeg`, `polarizedBilinForm`, `mixedIntersectionSeq`)—into unified Arakelov
theorems and end-to-end concrete witnesses on $\mathbb{P}^1_{\mathbb{Z}}$:

1. **Unified Arakelov Hilbert–Samuel predicate** (`HasArithHilbertSamuelAt`): couples a symmetric
   multilinear arithmetic pairing at a class `L` with a graded sequence of Euclidean lattices and
   symmetric convex bodies, yielding `tendsto_h0Hat_eq_evalDiag_of_hasArithHilbertSamuelAt`,
   `arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt`, nef-cone nonnegativity and monotonicity,
   and nonnegative constant-metric twist invariance (`hasArithHilbertSamuelAt_add_constTwist`,
   `arithVolume_add_constTwist_eq`).
2. **Chen-type differentiability along rays and metric twists**: polynomial expansion
   `evalDiag_add_smul_eq_sum`, directional derivatives `hasDerivAt_evalDiag_ray` and
   `deriv_evalDiag_ray_zero`, and exact constant-twist differentiation
   `hasDerivAt_evalDiag_constTwist` and `deriv_evalDiag_constTwist_zero`.
3. **Arithmetic bigness, small sections, and Yuan's surface Siu criterion**:
   `tendsto_h0Hat_atTop_of_evalDiag_pos`, `eventually_exp_le_smallSectionCount_of_evalDiag_pos`,
   `eventually_exists_nonzero_smallSection_of_evalDiag_pos`, `surface_sub_evalDiag_pos_of_siu`,
   and `eventually_exists_nonzero_smallSection_sub_of_siu`.
4. **Arithmetic volume Brunn–Minkowski and polarized Hodge index on volume**:
   `arithVolume_brunnMinkowski_of_logConcave`,
   `arithVolume_brunnMinkowski_of_polarizedHodgeIndex`,
   `hasArithHodgeIndexAt_polarized_of_arithVolume_pos`, and
   `polarized_ortho_nonpos_of_arithVolume_pos`.
5. **Integrated witnesses on $\mathbb{P}^1_{\mathbb{Z}}$**:
   - End-to-end Fubini–Study Hilbert–Samuel witness (`hasArithHilbertSamuelAt_p1_fubiniStudy`,
     `p1_fubiniStudy_volume_eq_selfIntersection`, `p1_fubiniStudy_eventually_nonzero_smallSection`).
   - Full arithmetic pairing + signature `(1, 3)` + Khovanskii–Teissier + Brunn–Minkowski +
     arithmetic-volume Brunn–Minkowski + negative-sharpness witness on $\mathbb{P}^1_{\mathbb{Z}}$
     with vertical fibers at distinct primes `p, q` (`p1FubiniStudyMultilinear`,
     `isArithmeticPairing_p1FubiniStudyMultilinear`, `p1FubiniStudy_integrated_witness`,
     `p1FubiniStudy_two_three_integrated_witness`).

All declarations in this module are proved under standard Lean axioms.
-/

namespace PaperLib.AlgebraicGeometry.Arakelov

open _root_.AlgebraicGeometry.Arakelov

public section

open Filter MeasureTheory Module Set Submodule
open scoped Matrix Pointwise Topology

/-! ## Section 1: Unified Arakelov Hilbert–Samuel Predicate and Volume Identities -/

section ArithHilbertSamuel

variable {P PK : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]

/-- Unified Arakelov Hilbert–Samuel predicate coupling a `(d + 1)`-linear arithmetic pairing `B`
at a class `L : P` with a graded sequence of ranks `r`, Euclidean lattices `Λ m`, and symmetric
convex bodies `K m` satisfying polynomial rank growth, subexponential Gromov distortion,
subexponential maximal successive minima, and convergence of normalized arithmetic Euler
characteristics to `B.evalDiag L`. -/
def HasArithHilbertSamuelAt (d : ℕ)
    (B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ) (L : P)
    (r : ℕ → ℕ) (Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m))))
    (K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))) : Prop :=
  (∀ m, (0 : EuclideanSpace ℝ (Fin (r m))) ∈ interior (K m : Set _)) ∧
  (∀ m, ∀ x ∈ K m, -x ∈ K m) ∧
  (∃ C_r : ℝ, 0 < C_r ∧ ∀ᶠ m in Filter.atTop, (r m : ℝ) ≤ C_r * (m : ℝ) ^ d) ∧
  (∃ (C_g : ℕ → ℝ) (M_g : ℝ), 0 < M_g ∧
    (∀ᶠ m in Filter.atTop, 0 < C_g m ∧
      (C_g m)⁻¹ • euclideanUnitBall (r m) ≤ K m ∧
      K m ≤ M_g • euclideanUnitBall (r m)) ∧
    Filter.Tendsto (fun m ↦ Real.log (C_g m) / (m : ℝ)) Filter.atTop (𝓝 0)) ∧
  Filter.Tendsto
    (fun m ↦ Real.log (1 + (r m : ℝ) ^ 2 *
      maxSuccessiveMin (Λ m) (euclideanUnitBall (r m))) / (m : ℝ))
    Filter.atTop (𝓝 0) ∧
  Filter.Tendsto
    (fun m ↦ ((d + 1).factorial : ℝ) * arithEulerChar (Λ m) MeasureTheory.volume /
      ((m : ℝ) ^ (d + 1)))
    Filter.atTop (𝓝 (B.evalDiag L))

/-- Definitional unfolding of `HasArithHilbertSamuelAt`. -/
theorem hasArithHilbertSamuelAt_def (d : ℕ)
    (B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ) (L : P)
    (r : ℕ → ℕ) (Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m))))
    (K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))) :
    HasArithHilbertSamuelAt d B L r Λ K =
      ((∀ m, (0 : EuclideanSpace ℝ (Fin (r m))) ∈ interior (K m : Set _)) ∧
      (∀ m, ∀ x ∈ K m, -x ∈ K m) ∧
      (∃ C_r : ℝ, 0 < C_r ∧ ∀ᶠ m in Filter.atTop, (r m : ℝ) ≤ C_r * (m : ℝ) ^ d) ∧
      (∃ (C_g : ℕ → ℝ) (M_g : ℝ), 0 < M_g ∧
        (∀ᶠ m in Filter.atTop, 0 < C_g m ∧
          (C_g m)⁻¹ • euclideanUnitBall (r m) ≤ K m ∧
          K m ≤ M_g • euclideanUnitBall (r m)) ∧
        Filter.Tendsto (fun m ↦ Real.log (C_g m) / (m : ℝ)) Filter.atTop (𝓝 0)) ∧
      Filter.Tendsto
        (fun m ↦ Real.log (1 + (r m : ℝ) ^ 2 *
          maxSuccessiveMin (Λ m) (euclideanUnitBall (r m))) / (m : ℝ))
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto
        (fun m ↦ ((d + 1).factorial : ℝ) * arithEulerChar (Λ m) MeasureTheory.volume /
          ((m : ℝ) ^ (d + 1)))
        Filter.atTop (𝓝 (B.evalDiag L))) := by
  rfl

/-- Characterization of `HasArithHilbertSamuelAt` in terms of its six defining properties. -/
theorem hasArithHilbertSamuelAt_iff {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ} {L : P}
    {r : ℕ → ℕ} {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))} :
    HasArithHilbertSamuelAt d B L r Λ K ↔
      (∀ m, (0 : EuclideanSpace ℝ (Fin (r m))) ∈ interior (K m : Set _)) ∧
      (∀ m, ∀ x ∈ K m, -x ∈ K m) ∧
      (∃ C_r : ℝ, 0 < C_r ∧ ∀ᶠ m in Filter.atTop, (r m : ℝ) ≤ C_r * (m : ℝ) ^ d) ∧
      (∃ (C_g : ℕ → ℝ) (M_g : ℝ), 0 < M_g ∧
        (∀ᶠ m in Filter.atTop, 0 < C_g m ∧
          (C_g m)⁻¹ • euclideanUnitBall (r m) ≤ K m ∧
          K m ≤ M_g • euclideanUnitBall (r m)) ∧
        Filter.Tendsto (fun m ↦ Real.log (C_g m) / (m : ℝ)) Filter.atTop (𝓝 0)) ∧
      Filter.Tendsto
        (fun m ↦ Real.log (1 + (r m : ℝ) ^ 2 *
          maxSuccessiveMin (Λ m) (euclideanUnitBall (r m))) / (m : ℝ))
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto
        (fun m ↦ ((d + 1).factorial : ℝ) * arithEulerChar (Λ m) MeasureTheory.volume /
          ((m : ℝ) ^ (d + 1)))
        Filter.atTop (𝓝 (B.evalDiag L)) :=
  Iff.rfl

/-- Under `HasArithHilbertSamuelAt`, the normalized log-count of small sections converges to the
top arithmetic self-intersection `B.evalDiag L`. -/
theorem tendsto_h0Hat_eq_evalDiag_of_hasArithHilbertSamuelAt {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ} {L : P}
    {r : ℕ → ℕ} {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))}
    (hHS : HasArithHilbertSamuelAt d B L r Λ K) :
    Filter.Tendsto
      (fun m ↦ ((d + 1).factorial : ℝ) * h0Hat (Λ m) (K m) / ((m : ℝ) ^ (d + 1)))
      Filter.atTop (𝓝 (B.evalDiag L)) := by
  rcases hasArithHilbertSamuelAt_iff.mp hHS with
    ⟨_, _, hr_growth, ⟨C_g, M_g, hM_pos, hCg_ev, hC_subexp⟩, hlam_subexp, hchi⟩
  have hC_pos : ∀ᶠ m in atTop, 0 < C_g m := hCg_ev.mono fun _ h ↦ h.1
  have hgromov : ∀ᶠ m in atTop,
      (C_g m)⁻¹ • euclideanUnitBall (r m) ≤ K m ∧
      K m ≤ M_g • euclideanUnitBall (r m) :=
    hCg_ev.mono fun _ h ↦ h.2
  have hchi' : Tendsto (arithVolumeSeq d (fun m ↦ arithEulerChar (Λ m) volume)) atTop
      (𝓝 (B.evalDiag L)) :=
    hchi.congr fun m ↦ (arithVolumeSeq_def d (fun k ↦ arithEulerChar (Λ k) volume) m).symm
  exact (tendsto_h0Hat_of_tendsto_arithEulerChar Λ K hr_growth hC_pos hM_pos hgromov hC_subexp
    hlam_subexp hchi').congr fun m ↦ arithVolumeSeq_def d (fun k ↦ h0Hat (Λ k) (K k)) m

/-- Under `HasArithHilbertSamuelAt`, the arithmetic volume equals the top arithmetic
self-intersection `B.evalDiag L`. -/
theorem arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ} {L : P}
    {r : ℕ → ℕ} {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))}
    (hHS : HasArithHilbertSamuelAt d B L r Λ K) :
    arithVolume d (fun m ↦ h0Hat (Λ m) (K m)) = B.evalDiag L :=
  arithVolume_eq_of_tendsto <|
    (tendsto_h0Hat_eq_evalDiag_of_hasArithHilbertSamuelAt hHS).congr fun m ↦
      (arithVolumeSeq_def d (fun k ↦ h0Hat (Λ k) (K k)) m).symm

/-- Every class in an arithmetic nef cone has nonnegative arithmetic volume whenever the Arakelov
Hilbert–Samuel asymptotic holds at that class. -/
theorem arithVolume_nonneg_of_mem_arithNefCone {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ}
    {BK : (Fin d → PK) →ₘₗ[ℝ] ℝ}
    {res : P →ₗ[ℝ] PK} {constTwist : ℝ →ₗ[ℝ] P} {S : ConvexCone ℝ P}
    (hS : IsArithNefCone d B BK res constTwist S)
    {L : P} (hL : L ∈ S)
    {r : ℕ → ℕ} {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))}
    (hHS : HasArithHilbertSamuelAt d B L r Λ K) :
    0 ≤ arithVolume d (fun m ↦ h0Hat (Λ m) (K m)) := by
  rw [arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt hHS]
  exact evalDiag_nonneg_of_mem_arithNefCone hS hL

/-- Monotonicity of arithmetic volume on an arithmetic nef cone: if `L ∈ S` and `M - L ∈ S`, then
the arithmetic volume at `L` is at most that at `M`. -/
theorem arithVolume_le_of_sub_mem {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ}
    {BK : (Fin d → PK) →ₘₗ[ℝ] ℝ}
    {res : P →ₗ[ℝ] PK} {constTwist : ℝ →ₗ[ℝ] P} {S : ConvexCone ℝ P}
    (hS : IsArithNefCone d B BK res constTwist S)
    {L M : P} (hL : L ∈ S) (hsub : M - L ∈ S)
    {rL : ℕ → ℕ} {ΛL : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (rL m)))}
    [∀ m, DiscreteTopology (ΛL m)] [∀ m, IsZLattice ℝ (ΛL m)]
    {KL : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (rL m)))}
    (hHSL : HasArithHilbertSamuelAt d B L rL ΛL KL)
    {rM : ℕ → ℕ} {ΛM : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (rM m)))}
    [∀ m, DiscreteTopology (ΛM m)] [∀ m, IsZLattice ℝ (ΛM m)]
    {KM : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (rM m)))}
    (hHSM : HasArithHilbertSamuelAt d B M rM ΛM KM) :
    arithVolume d (fun m ↦ h0Hat (ΛL m) (KL m)) ≤
      arithVolume d (fun m ↦ h0Hat (ΛM m) (KM m)) := by
  rw [arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt hHSL,
    arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt hHSM]
  exact evalDiag_le_of_sub_mem hS hL hsub

/-- Stability of `HasArithHilbertSamuelAt` under a nonnegative constant-metric twist `c ≥ 0`:
scaling the lattices `Λ m` by `exp (-m * c)` realizes the arithmetic Hilbert–Samuel predicate
for `L + constTwist c` whenever the ranks `r m` satisfy the generic-fiber Hilbert–Samuel
asymptotic `d! * r(m) / m^d → BK.evalDiag (res L)`. -/
theorem hasArithHilbertSamuelAt_add_constTwist {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ}
    {BK : (Fin d → PK) →ₘₗ[ℝ] ℝ}
    {res : P →ₗ[ℝ] PK} {constTwist : ℝ →ₗ[ℝ] P}
    (hP : IsArithmeticPairing d B BK res constTwist)
    {L : P} {r : ℕ → ℕ}
    {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))}
    (hHS : HasArithHilbertSamuelAt d B L r Λ K)
    {c : ℝ} (hc : 0 ≤ c)
    (hr : Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * (r m : ℝ) / ((m : ℝ) ^ d))
      atTop (𝓝 (BK.evalDiag (res L)))) :
    HasArithHilbertSamuelAt d B (L + constTwist c) r
      (fun m ↦ Real.exp (-(m : ℝ) * c) • Λ m) K := by
  rcases hasArithHilbertSamuelAt_iff.mp hHS with
    ⟨h0, hsymm, hr_growth, hgromov, hlam, hchi⟩
  refine hasArithHilbertSamuelAt_iff.mpr ⟨h0, hsymm, hr_growth, hgromov, ?_, ?_⟩
  · refine squeeze_zero' ?_ ?_ hlam
    · filter_upwards [eventually_ge_atTop 1] with m _
      refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg m)
      have hnn := maxSuccessiveMin_nonneg
        (Real.exp (-(m : ℝ) * c) • Λ m) (euclideanUnitBall (r m))
      nlinarith [sq_nonneg (r m : ℝ)]
    · filter_upwards [eventually_ge_atTop 1] with m _
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
      rw [maxSuccessiveMin_smul_lattice (Real.exp_pos _)]
      have hexp : Real.exp (-(m : ℝ) * c) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      have hlam_nn := maxSuccessiveMin_nonneg (Λ m) (euclideanUnitBall (r m))
      have hmul := mul_le_mul_of_nonneg_right hexp hlam_nn
      refine Real.log_le_log (by have := Real.exp_pos (-(m : ℝ) * c); positivity) ?_
      nlinarith [sq_nonneg (r m : ℝ)]
  · have hchi' : Tendsto (arithVolumeSeq d (fun m ↦ arithEulerChar (Λ m) volume)) atTop
        (𝓝 (B.evalDiag L)) :=
      hchi.congr fun m ↦ (arithVolumeSeq_def d (fun k ↦ arithEulerChar (Λ k) volume) m).symm
    have htwist := tendsto_arithEulerChar_metricTwist Λ c hr hchi'
    rw [← evalDiag_add_constTwist hP L c] at htwist
    exact htwist.congr fun m ↦ by
      rw [arithVolumeSeq_def, neg_mul]

/-- Twisting the graded lattices by `Real.exp (-(m : ℝ) * c) • Λ m` for `c ≥ 0` shifts
the arithmetic volume to `B.evalDiag (L + constTwist c)`. -/
theorem arithVolume_add_constTwist_eq {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ}
    {BK : (Fin d → PK) →ₘₗ[ℝ] ℝ}
    {res : P →ₗ[ℝ] PK} {constTwist : ℝ →ₗ[ℝ] P}
    (hP : IsArithmeticPairing d B BK res constTwist)
    {L : P} {r : ℕ → ℕ}
    {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))}
    (hHS : HasArithHilbertSamuelAt d B L r Λ K)
    {c : ℝ} (hc : 0 ≤ c)
    (hr : Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * (r m : ℝ) / ((m : ℝ) ^ d))
      atTop (𝓝 (BK.evalDiag (res L)))) :
    arithVolume d (fun m ↦ h0Hat (Real.exp (-(m : ℝ) * c) • Λ m) (K m)) =
      B.evalDiag (L + constTwist c) ∧
    B.evalDiag (L + constTwist c) =
      B.evalDiag L + ((d + 1 : ℕ) : ℝ) * c * BK.evalDiag (res L) := by
  let Λc : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m))) :=
    fun m ↦ Real.exp (-(m : ℝ) * c) • Λ m
  have : ∀ m, NeZero (Real.exp (-(m : ℝ) * c)) := fun m ↦ ⟨(Real.exp_pos _).ne'⟩
  have _ : ∀ m, DiscreteTopology (Λc m) := fun m ↦ inferInstance
  have _ : ∀ m, IsZLattice ℝ (Λc m) := fun m ↦ inferInstance
  refine ⟨arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt
      (hasArithHilbertSamuelAt_add_constTwist hP hHS hc hr),
    evalDiag_add_constTwist hP L c⟩

/-- Equivalent ball-scaling form of `arithVolume_add_constTwist_eq`: scaling the convex bodies
`K m` by `Real.exp ((m : ℝ) * c)` for `c ≥ 0` shifts the arithmetic volume to
`B.evalDiag (L + constTwist c)`. -/
theorem arithVolume_smul_add_constTwist_eq {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ}
    {BK : (Fin d → PK) →ₘₗ[ℝ] ℝ}
    {res : P →ₗ[ℝ] PK} {constTwist : ℝ →ₗ[ℝ] P}
    (hP : IsArithmeticPairing d B BK res constTwist)
    {L : P} {r : ℕ → ℕ}
    {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))}
    (hHS : HasArithHilbertSamuelAt d B L r Λ K)
    {c : ℝ} (hc : 0 ≤ c)
    (hr : Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * (r m : ℝ) / ((m : ℝ) ^ d))
      atTop (𝓝 (BK.evalDiag (res L)))) :
    arithVolume d (fun m ↦ h0Hat (Λ m) (Real.exp ((m : ℝ) * c) • K m)) =
      B.evalDiag (L + constTwist c) := by
  have hfun : (fun m : ℕ ↦ h0Hat (Λ m) (Real.exp ((m : ℝ) * c) • K m)) =
      (fun m : ℕ ↦ h0Hat (Real.exp (-(m : ℝ) * c) • Λ m) (K m)) := by
    ext m
    rw [h0Hat_smul (Real.exp_pos _), neg_mul, Real.exp_neg, inv_inv]
  rw [hfun]
  exact (arithVolume_add_constTwist_eq hP hHS hc hr).1

end ArithHilbertSamuel

/-! ## Section 2: Chen-Type Differentiability Along Rays and Constant Metric Twists -/

section RayDifferentiability

variable {P PK : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]

private theorem card_filter_val_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k).card = k := by
  have hbij :
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k).card = (Finset.univ : Finset (Fin k)).card :=
    Finset.card_bij (fun i hi ↦ ⟨(i : ℕ), (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
        rfl⟩)
  simpa using hbij

/-- Scaling the left argument of `mixedIntersectionSeq B M L k` pulls out `t ^ k` for `k ≤ n`. -/
theorem mixedIntersectionSeq_smul_left {n : ℕ}
    (B : (Fin n → P) →ₘₗ[ℝ] ℝ) (t : ℝ) (M L : P) {k : ℕ} (hk : k ≤ n) :
    mixedIntersectionSeq B (t • M) L k = t ^ k * mixedIntersectionSeq B M L k := by
  rw [mixedIntersectionSeq_def, mixedIntersectionSeq_def]
  have hfn : (fun i : Fin n ↦ if (i : ℕ) < k then t • M else L) =
      fun i : Fin n ↦ (if (i : ℕ) < k then t else 1) • (if (i : ℕ) < k then M else L) := by
    ext i
    split_ifs <;> simp
  rw [hfn, B.map_smul_univ, smul_eq_mul]
  congr 1
  simp only [RingHom.id_apply]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    card_filter_val_lt n k hk]

/-- Binomial polynomial expansion of top self-intersection along any affine ray `t ↦ L + t • M`. -/
theorem evalDiag_add_smul_eq_sum {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (L M : P) (t : ℝ) :
    B.evalDiag (L + t • M) =
      ∑ k ∈ Finset.range (d + 2),
        (Nat.choose (d + 1) k : ℝ) * t ^ k * mixedIntersectionSeq B M L k := by
  rw [add_comm L (t • M), evalDiag_add_eq_sum_mixedIntersectionSeq hB (t • M) L]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [mixedIntersectionSeq_smul_left B t M L (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  ring

private theorem mixedIntersectionSeq_one_eq_cons {d : ℕ}
    (B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ) (M L : P) :
    mixedIntersectionSeq B M L 1 = B (Fin.cons M (fun _ ↦ L)) := by
  rw [mixedIntersectionSeq_def]
  congr 1
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · simp

/-- Chen-type differentiability of top self-intersection at `0` along any ray `t ↦ L + t • M`:
the derivative at `t = 0` is `(d + 1) * B (M, L, ..., L)`. -/
theorem hasDerivAt_evalDiag_ray {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (L M : P) :
    HasDerivAt (fun t : ℝ ↦ B.evalDiag (L + t • M))
      (((d + 1 : ℕ) : ℝ) * B (Fin.cons M (fun _ ↦ L))) 0 := by
  have hfun : (fun t : ℝ ↦ B.evalDiag (L + t • M)) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (d + 2),
        (Nat.choose (d + 1) k : ℝ) * t ^ k * mixedIntersectionSeq B M L k := by
    ext t
    exact evalDiag_add_smul_eq_sum hB L M t
  rw [hfun]
  have hterm : ∀ k ∈ Finset.range (d + 2),
      HasDerivAt (fun t : ℝ ↦ (Nat.choose (d + 1) k : ℝ) * t ^ k * mixedIntersectionSeq B M L k)
        ((Nat.choose (d + 1) k : ℝ) * ((k : ℝ) * (0 : ℝ) ^ (k - 1)) *
          mixedIntersectionSeq B M L k) 0 := by
    intro k _
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * (0 : ℝ) ^ (k - 1)) 0 :=
      hasDerivAt_pow k (0 : ℝ)
    exact (hpow.const_mul (Nat.choose (d + 1) k : ℝ)).mul_const (mixedIntersectionSeq B M L k)
  have hsum := HasDerivAt.fun_sum hterm
  have hval :
      ∑ k ∈ Finset.range (d + 2),
        (Nat.choose (d + 1) k : ℝ) * ((k : ℝ) * (0 : ℝ) ^ (k - 1)) *
          mixedIntersectionSeq B M L k =
      ((d + 1 : ℕ) : ℝ) * B (Fin.cons M (fun _ ↦ L)) := by
    rw [Finset.sum_eq_single 1]
    · simp [mixedIntersectionSeq_one_eq_cons]
    · intro k _ hk1
      rcases k with _ | _ | k
      · simp
      · exact absurd rfl hk1
      · simp
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rwa [hval] at hsum

/-- Exact derivative formula at `0` for `t ↦ B.evalDiag (L + t • M)`. -/
theorem deriv_evalDiag_ray_zero {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (L M : P) :
    deriv (fun t : ℝ ↦ B.evalDiag (L + t • M)) 0 =
      ((d + 1 : ℕ) : ℝ) * B (Fin.cons M (fun _ ↦ L)) :=
  (hasDerivAt_evalDiag_ray hB L M).deriv

/-- Differentiability of `t ↦ B.evalDiag (L + t • M)` at an arbitrary point `t₀ : ℝ`. -/
theorem hasDerivAt_evalDiag_ray_at {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (L M : P) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ B.evalDiag (L + t • M))
      (((d + 1 : ℕ) : ℝ) * B (Fin.cons M (fun _ ↦ L + t₀ • M))) t₀ := by
  have hbase : HasDerivAt (fun s : ℝ ↦ B.evalDiag ((L + t₀ • M) + s • M))
      (((d + 1 : ℕ) : ℝ) * B (Fin.cons M (fun _ ↦ L + t₀ • M))) (t₀ - t₀) := by
    rw [sub_self]
    exact hasDerivAt_evalDiag_ray hB (L + t₀ • M) M
  have hshift : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
  have hcomp := hbase.comp (h := fun t : ℝ ↦ t - t₀) t₀ hshift
  have hfun : (fun t : ℝ ↦ B.evalDiag ((L + t₀ • M) + (t - t₀) • M)) =
      fun t : ℝ ↦ B.evalDiag (L + t • M) := by
    ext t
    congr 1
    rw [sub_smul, add_assoc, add_sub_cancel]
  rw [Function.comp_def, hfun, mul_one] at hcomp
  exact hcomp

/-- Exact derivative formula at any `t₀ : ℝ` for `t ↦ B.evalDiag (L + t • M)`. -/
theorem deriv_evalDiag_ray_at {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    (L M : P) (t₀ : ℝ) :
    deriv (fun t : ℝ ↦ B.evalDiag (L + t • M)) t₀ =
      ((d + 1 : ℕ) : ℝ) * B (Fin.cons M (fun _ ↦ L + t₀ • M)) :=
  (hasDerivAt_evalDiag_ray_at hB L M t₀).deriv

/-- Differentiability of `t ↦ B.evalDiag (L + constTwist t)` at any `t₀ : ℝ`: its derivative is
constantly `(d + 1) * BK.evalDiag (res L)`. -/
theorem hasDerivAt_evalDiag_constTwist_at {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ}
    {BK : (Fin d → PK) →ₘₗ[ℝ] ℝ}
    {res : P →ₗ[ℝ] PK} {constTwist : ℝ →ₗ[ℝ] P}
    (hP : IsArithmeticPairing d B BK res constTwist) (L : P) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ B.evalDiag (L + constTwist t))
      (((d + 1 : ℕ) : ℝ) * BK.evalDiag (res L)) t₀ := by
  have hfun : (fun t : ℝ ↦ B.evalDiag (L + constTwist t)) =
      fun t : ℝ ↦ B.evalDiag L + (((d + 1 : ℕ) : ℝ) * BK.evalDiag (res L)) * t := by
    ext t
    rw [evalDiag_add_constTwist hP]
    ring
  rw [hfun]
  simpa using (hasDerivAt_id t₀).const_mul (((d + 1 : ℕ) : ℝ) * BK.evalDiag (res L))
    |>.const_add (B.evalDiag L)

/-- Differentiability of `t ↦ B.evalDiag (L + constTwist t)` at `t = 0`. -/
theorem hasDerivAt_evalDiag_constTwist {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ}
    {BK : (Fin d → PK) →ₘₗ[ℝ] ℝ}
    {res : P →ₗ[ℝ] PK} {constTwist : ℝ →ₗ[ℝ] P}
    (hP : IsArithmeticPairing d B BK res constTwist) (L : P) :
    HasDerivAt (fun t : ℝ ↦ B.evalDiag (L + constTwist t))
      (((d + 1 : ℕ) : ℝ) * BK.evalDiag (res L)) 0 :=
  hasDerivAt_evalDiag_constTwist_at hP L 0

/-- Exact derivative at `t = 0` of `t ↦ B.evalDiag (L + constTwist t)`. -/
theorem deriv_evalDiag_constTwist_zero {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ}
    {BK : (Fin d → PK) →ₘₗ[ℝ] ℝ}
    {res : P →ₗ[ℝ] PK} {constTwist : ℝ →ₗ[ℝ] P}
    (hP : IsArithmeticPairing d B BK res constTwist) (L : P) :
    deriv (fun t : ℝ ↦ B.evalDiag (L + constTwist t)) 0 =
      ((d + 1 : ℕ) : ℝ) * BK.evalDiag (res L) :=
  (hasDerivAt_evalDiag_constTwist hP L).deriv

/-- Exact derivative at any `t₀ : ℝ` of `t ↦ B.evalDiag (L + constTwist t)`. -/
theorem deriv_evalDiag_constTwist {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ}
    {BK : (Fin d → PK) →ₘₗ[ℝ] ℝ}
    {res : P →ₗ[ℝ] PK} {constTwist : ℝ →ₗ[ℝ] P}
    (hP : IsArithmeticPairing d B BK res constTwist) (L : P) (t₀ : ℝ) :
    deriv (fun t : ℝ ↦ B.evalDiag (L + constTwist t)) t₀ =
      ((d + 1 : ℕ) : ℝ) * BK.evalDiag (res L) :=
  (hasDerivAt_evalDiag_constTwist_at hP L t₀).deriv

end RayDifferentiability

/-! ## Section 3: Arithmetic Bigness, Small Sections, and Yuan's Surface Siu Criterion -/

section BignessAndSmallSections

variable {P : Type*} [AddCommGroup P] [Module ℝ P]

/-- If `HasArithHilbertSamuelAt d B L r Λ K` holds and `0 < B.evalDiag L`, then the log-counts
`h0Hat (Λ m) (K m)` diverge to `+∞`. -/
theorem tendsto_h0Hat_atTop_of_evalDiag_pos {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ} {L : P}
    {r : ℕ → ℕ} {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))}
    (hHS : HasArithHilbertSamuelAt d B L r Λ K) (hpos : 0 < B.evalDiag L) :
    Tendsto (fun m ↦ h0Hat (Λ m) (K m)) atTop atTop := by
  have hlim := tendsto_h0Hat_eq_evalDiag_of_hasArithHilbertSamuelAt hHS
  have hev : ∀ᶠ m in atTop,
      B.evalDiag L / 2 <
        ((d + 1).factorial : ℝ) * h0Hat (Λ m) (K m) / ((m : ℝ) ^ (d + 1)) :=
    hlim.eventually (lt_mem_nhds (half_lt_self hpos))
  have hc_pos : 0 < B.evalDiag L / (2 * ((d + 1).factorial : ℝ)) := by
    positivity
  have hpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (d + 1)) atTop atTop :=
    (tendsto_pow_atTop (Nat.succ_ne_zero d)).comp tendsto_natCast_atTop_atTop
  have hlb : Tendsto (fun m : ℕ ↦ (B.evalDiag L / (2 * ((d + 1).factorial : ℝ))) *
      (m : ℝ) ^ (d + 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc_pos hpow
  refine tendsto_atTop_mono' atTop ?_ hlb
  filter_upwards [hev, eventually_ge_atTop 1] with m hm hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (d + 1) := pow_pos hm_pos (d + 1)
  have hmul : (B.evalDiag L / 2) * (m : ℝ) ^ (d + 1) ≤
      ((d + 1).factorial : ℝ) * h0Hat (Λ m) (K m) :=
    ((lt_div_iff₀ hpow_pos).mp hm).le
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((d + 1).factorial : ℝ))]
  linarith

/-- Quantitative exponential lower bound on the number of small sections under
`HasArithHilbertSamuelAt`: for every `ε > 0`, eventually
`exp ((B.evalDiag L - ε) * m^(d + 1) / (d + 1)!) ≤ smallSectionCount (Λ m) (K m)`. -/
theorem eventually_exp_le_smallSectionCount_of_evalDiag_pos {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ} {L : P}
    {r : ℕ → ℕ} {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))}
    (hHS : HasArithHilbertSamuelAt d B L r Λ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      Real.exp ((B.evalDiag L - ε) * (m : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ)) ≤
        (smallSectionCount (Λ m) (K m) : ℝ) := by
  have h0 := (hasArithHilbertSamuelAt_iff.mp hHS).1
  have hlim := tendsto_h0Hat_eq_evalDiag_of_hasArithHilbertSamuelAt hHS
  have hev : ∀ᶠ m in atTop,
      B.evalDiag L - ε <
        ((d + 1).factorial : ℝ) * h0Hat (Λ m) (K m) / ((m : ℝ) ^ (d + 1)) :=
    hlim.eventually (lt_mem_nhds (sub_lt_self (B.evalDiag L) hε))
  filter_upwards [hev, eventually_ge_atTop 1] with m hm hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (d + 1) := pow_pos hm_pos (d + 1)
  have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (d + 1)
  have hle : (B.evalDiag L - ε) * (m : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) ≤
      h0Hat (Λ m) (K m) := by
    rw [div_le_iff₀ hfac_pos]
    have hmul := ((lt_div_iff₀ hpow_pos).mp hm).le
    linarith
  have hcnt_pos : (0 : ℝ) < (smallSectionCount (Λ m) (K m) : ℝ) := by
    exact_mod_cast smallSectionCount_pos (Λ m) (h0 m)
  calc Real.exp ((B.evalDiag L - ε) * (m : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ))
      ≤ Real.exp (h0Hat (Λ m) (K m)) := Real.exp_le_exp.mpr hle
    _ = (smallSectionCount (Λ m) (K m) : ℝ) := by
        rw [h0Hat_def, Real.exp_log hcnt_pos]

/-- Strict positive-rate exponential growth of small sections whenever `0 < B.evalDiag L`. -/
theorem eventually_exists_exp_le_smallSectionCount_of_evalDiag_pos {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ} {L : P}
    {r : ℕ → ℕ} {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))}
    (hHS : HasArithHilbertSamuelAt d B L r Λ K) (hpos : 0 < B.evalDiag L) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      Real.exp (c * (m : ℝ) ^ (d + 1)) ≤ (smallSectionCount (Λ m) (K m) : ℝ) := by
  refine ⟨(B.evalDiag L / 2) / ((d + 1).factorial : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_exp_le_smallSectionCount_of_evalDiag_pos hHS (half_pos hpos)] with m hm
  have heq : (B.evalDiag L - B.evalDiag L / 2) * (m : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) =
      (B.evalDiag L / 2) / ((d + 1).factorial : ℝ) * (m : ℝ) ^ (d + 1) := by ring
  rwa [heq] at hm

/-- Arithmetic bigness produces nonzero small sections for all sufficiently large tensor powers
`m`. -/
theorem eventually_exists_nonzero_smallSection_of_evalDiag_pos {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ} {L : P}
    {r : ℕ → ℕ} {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))}
    (hHS : HasArithHilbertSamuelAt d B L r Λ K) (hpos : 0 < B.evalDiag L) :
    ∀ᶠ m in atTop,
      ∃ s : EuclideanSpace ℝ (Fin (r m)), s ∈ smallSectionSet (Λ m) (K m) ∧ s ≠ 0 := by
  have h0 := (hasArithHilbertSamuelAt_iff.mp hHS).1
  have hdiv := tendsto_h0Hat_atTop_of_evalDiag_pos hHS hpos
  have hev : ∀ᶠ m in atTop, (0 : ℝ) < h0Hat (Λ m) (K m) :=
    hdiv.eventually (Filter.eventually_gt_atTop (0 : ℝ))
  filter_upwards [hev] with m hm
  rw [h0Hat_def] at hm
  have hcnt_gt : (1 : ℝ) < (smallSectionCount (Λ m) (K m) : ℝ) := by
    by_contra hle
    push Not at hle
    have hcnt_nn : (0 : ℝ) ≤ (smallSectionCount (Λ m) (K m) : ℝ) := Nat.cast_nonneg _
    have hlog_le : Real.log (smallSectionCount (Λ m) (K m) : ℝ) ≤ 0 :=
      Real.log_nonpos hcnt_nn hle
    linarith
  have hncard_gt : 1 < Set.ncard (smallSectionSet (Λ m) (K m)) := by
    rw [← smallSectionCount_def]
    exact_mod_cast hcnt_gt
  have hfin : (smallSectionSet (Λ m) (K m)).Finite := finite_smallSectionSet (Λ m) (h0 m)
  obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard hfin).mp hncard_gt
  by_cases ha0 : a = 0
  · exact ⟨b, hb, fun hb0 ↦ hab (ha0.trans hb0.symm)⟩
  · exact ⟨a, ha, ha0⟩

/-- Surface self-intersection difference identity for a symmetric bilinear pairing `B`. -/
theorem surface_sub_evalDiag_eq {B : (Fin 2 → P) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) (L M : P) :
    B.evalDiag (L - M) = B.evalDiag L - 2 * B ![L, M] + B.evalDiag M := by
  have hsub : L - M = L + (-M) := sub_eq_add_neg L M
  rw [hsub, pairing_surface_evalDiag_add hB L (-M)]
  have hneg1 : B ![L, -M] = -B ![L, M] := by
    have hupd : (![L, -M] : Fin 2 → P) = Function.update ![L, M] 1 (-M) := by
      ext i; fin_cases i <;> simp
    have hself : Function.update ![L, M] 1 M = ![L, M] := by
      ext i; fin_cases i <;> simp
    rw [hupd, B.map_update_neg, hself]
  have hneg2 : B.evalDiag (-M) = B.evalDiag M := by
    have hsmul : (-M : P) = (-1 : ℝ) • M := (neg_one_smul ℝ M).symm
    rw [hsmul, MultilinearMap.evalDiag_smul_arg_fin]
    norm_num
  rw [hneg1, hneg2]
  ring

/-- **Yuan's arithmetic surface Siu criterion**: for a symmetric bilinear arithmetic pairing `B`,
if `0 ≤ B.evalDiag M` and `2 * B ![L, M] < B.evalDiag L`, then `0 < B.evalDiag (L - M)`. -/
theorem surface_sub_evalDiag_pos_of_siu {B : (Fin 2 → P) →ₘₗ[ℝ] ℝ}
    (hB : B.IsSymmetric) {L M : P} (hM : 0 ≤ B.evalDiag M)
    (hsiu : 2 * B ![L, M] < B.evalDiag L) :
    0 < B.evalDiag (L - M) := by
  rw [surface_sub_evalDiag_eq hB L M]
  linarith

/-- Yuan's arithmetic surface Siu criterion produces nonzero small sections for `L - M` in all
sufficiently large tensor powers. -/
theorem eventually_exists_nonzero_smallSection_sub_of_siu
    {B : (Fin 2 → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric)
    {L M : P} (hM : 0 ≤ B.evalDiag M) (hsiu : 2 * B ![L, M] < B.evalDiag L)
    {r : ℕ → ℕ} {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))}
    (hHS : HasArithHilbertSamuelAt 1 B (L - M) r Λ K) :
    ∀ᶠ m in atTop,
      ∃ s : EuclideanSpace ℝ (Fin (r m)), s ∈ smallSectionSet (Λ m) (K m) ∧ s ≠ 0 :=
  eventually_exists_nonzero_smallSection_of_evalDiag_pos hHS
    (surface_sub_evalDiag_pos_of_siu hB hM hsiu)

end BignessAndSmallSections

/-! ## Section 4: Arithmetic Volume Brunn–Minkowski and Polarized Hodge Index on Volume -/

section VolumeBrunnMinkowskiAndHodge

variable {P : Type*} [AddCommGroup P] [Module ℝ P]

/-- General arithmetic volume Brunn–Minkowski inequality in arbitrary relative dimension `d` from
log-concavity of mixed intersection numbers and `HasArithHilbertSamuelAt` for `L`, `M`, `L + M`. -/
theorem arithVolume_brunnMinkowski_of_logConcave {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric) {L M : P}
    {rL : ℕ → ℕ} {ΛL : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (rL m)))}
    [∀ m, DiscreteTopology (ΛL m)] [∀ m, IsZLattice ℝ (ΛL m)]
    {KL : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (rL m)))}
    (hHSL : HasArithHilbertSamuelAt d B L rL ΛL KL)
    {rM : ℕ → ℕ} {ΛM : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (rM m)))}
    [∀ m, DiscreteTopology (ΛM m)] [∀ m, IsZLattice ℝ (ΛM m)]
    {KM : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (rM m)))}
    (hHSM : HasArithHilbertSamuelAt d B M rM ΛM KM)
    {rLM : ℕ → ℕ} {ΛLM : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (rLM m)))}
    [∀ m, DiscreteTopology (ΛLM m)] [∀ m, IsZLattice ℝ (ΛLM m)]
    {KLM : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (rLM m)))}
    (hHSLM : HasArithHilbertSamuelAt d B (L + M) rLM ΛLM KLM)
    (hnonneg : ∀ k ≤ d + 1, 0 ≤ mixedIntersectionSeq B L M k)
    (hlc : ∀ k, 1 ≤ k → k < d + 1 →
      mixedIntersectionSeq B L M (k - 1) * mixedIntersectionSeq B L M (k + 1) ≤
        mixedIntersectionSeq B L M k ^ 2)
    (hnozero : 0 < B.evalDiag M → 0 < B.evalDiag L →
      ∀ k, 1 ≤ k → k < d + 1 → 0 < mixedIntersectionSeq B L M k) :
    (arithVolume d (fun m ↦ h0Hat (ΛL m) (KL m))) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) +
        (arithVolume d (fun m ↦ h0Hat (ΛM m) (KM m))) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤
      (arithVolume d (fun m ↦ h0Hat (ΛLM m) (KLM m))) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
  rw [arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt hHSL,
    arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt hHSM,
    arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt hHSLM]
  exact arithBrunnMinkowski_ineq (Nat.succ_pos d) hB L M hnonneg hlc hnozero

/-- **Arithmetic Volume Brunn–Minkowski Theorem**: under polarized Hodge-index hypotheses and
`HasArithHilbertSamuelAt` for `L`, `M`, and `L + M` in relative dimension `m + 1`, the
`(m + 2)`-th root of arithmetic volume is superadditive. -/
theorem arithVolume_brunnMinkowski_of_polarizedHodgeIndex {m : ℕ}
    {B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric) {L M : P}
    {rL : ℕ → ℕ} {ΛL : ∀ k, Submodule ℤ (EuclideanSpace ℝ (Fin (rL k)))}
    [∀ k, DiscreteTopology (ΛL k)] [∀ k, IsZLattice ℝ (ΛL k)]
    {KL : ∀ k, ConvexBody (EuclideanSpace ℝ (Fin (rL k)))}
    (hHSL : HasArithHilbertSamuelAt (m + 1) B L rL ΛL KL)
    {rM : ℕ → ℕ} {ΛM : ∀ k, Submodule ℤ (EuclideanSpace ℝ (Fin (rM k)))}
    [∀ k, DiscreteTopology (ΛM k)] [∀ k, IsZLattice ℝ (ΛM k)]
    {KM : ∀ k, ConvexBody (EuclideanSpace ℝ (Fin (rM k)))}
    (hHSM : HasArithHilbertSamuelAt (m + 1) B M rM ΛM KM)
    {rLM : ℕ → ℕ} {ΛLM : ∀ k, Submodule ℤ (EuclideanSpace ℝ (Fin (rLM k)))}
    [∀ k, DiscreteTopology (ΛLM k)] [∀ k, IsZLattice ℝ (ΛLM k)]
    {KLM : ∀ k, ConvexBody (EuclideanSpace ℝ (Fin (rLM k)))}
    (hHSLM : HasArithHilbertSamuelAt (m + 1) B (L + M) rLM ΛLM KLM)
    (hnonneg : ∀ k ≤ m + 2, 0 ≤ mixedIntersectionSeq B L M k)
    (hpol : ∀ k, 1 ≤ k → k ≤ m + 1 →
      HasArithHodgeIndexAt
        (polarizedBilinForm B (fun i : Fin m ↦ if (i : ℕ) < k - 1 then L else M)) L) :
    (arithVolume (m + 1) (fun k ↦ h0Hat (ΛL k) (KL k))) ^ ((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) +
        (arithVolume (m + 1) (fun k ↦ h0Hat (ΛM k) (KM k))) ^ ((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) ≤
      (arithVolume (m + 1) (fun k ↦ h0Hat (ΛLM k) (KLM k))) ^ ((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
  rw [arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt hHSL,
    arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt hHSM,
    arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt hHSLM]
  exact arithBrunnMinkowski_of_polarizedHodgeIndex hB L M hnonneg hpol

private theorem evalDiag_eq_polarizedBilinForm_self {m : ℕ}
    (B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ) (L : P) :
    B.evalDiag L = polarizedBilinForm B (fun _ : Fin m ↦ L) L L := by
  rw [MultilinearMap.evalDiag_apply, polarizedBilinForm_apply]
  congr 1
  ext i
  refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i

/-- Transfer of the polarized arithmetic Hodge index property from a reference class `h` to any
class `L` of positive arithmetic volume. -/
theorem hasArithHodgeIndexAt_polarized_of_arithVolume_pos {m : ℕ}
    {B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric) {h L : P}
    {r : ℕ → ℕ} {Λ : ∀ k, Submodule ℤ (EuclideanSpace ℝ (Fin (r k)))}
    [∀ k, DiscreteTopology (Λ k)] [∀ k, IsZLattice ℝ (Λ k)]
    {K : ∀ k, ConvexBody (EuclideanSpace ℝ (Fin (r k)))}
    (hHS : HasArithHilbertSamuelAt (m + 1) B L r Λ K)
    (hvol : 0 < arithVolume (m + 1) (fun k ↦ h0Hat (Λ k) (K k)))
    (hH : HasArithHodgeIndexAt (polarizedBilinForm B (fun _ : Fin m ↦ L)) h) :
    HasArithHodgeIndexAt (polarizedBilinForm B (fun _ : Fin m ↦ L)) L := by
  have hLpos : 0 < polarizedBilinForm B (fun _ : Fin m ↦ L) L L := by
    rw [← evalDiag_eq_polarizedBilinForm_self,
      ← arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt hHS]
    exact hvol
  exact hH.of_self_pos (isSymm_polarizedBilinForm hB _) hLpos

/-- **Polarized Arithmetic Hodge Index on Positive-Volume Classes**: if `L` has positive
arithmetic volume under `HasArithHilbertSamuelAt` and `polarizedBilinForm B (fun _ ↦ L)` satisfies
`HasArithHodgeIndexAt` at some reference class `h`, then every class `M` orthogonal to `L` in the
polarized form satisfies `B (M, M, L, ..., L) ≤ 0`. -/
theorem polarized_ortho_nonpos_of_arithVolume_pos {m : ℕ}
    {B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric) {h L M : P}
    {r : ℕ → ℕ} {Λ : ∀ k, Submodule ℤ (EuclideanSpace ℝ (Fin (r k)))}
    [∀ k, DiscreteTopology (Λ k)] [∀ k, IsZLattice ℝ (Λ k)]
    {K : ∀ k, ConvexBody (EuclideanSpace ℝ (Fin (r k)))}
    (hHS : HasArithHilbertSamuelAt (m + 1) B L r Λ K)
    (hvol : 0 < arithVolume (m + 1) (fun k ↦ h0Hat (Λ k) (K k)))
    (hH : HasArithHodgeIndexAt (polarizedBilinForm B (fun _ : Fin m ↦ L)) h)
    (hortho : B (Fin.cons L (Fin.cons M (fun _ : Fin m ↦ L))) = 0) :
    B (Fin.cons M (Fin.cons M (fun _ : Fin m ↦ L))) ≤ 0 := by
  have hHL := hasArithHodgeIndexAt_polarized_of_arithVolume_pos hB hHS hvol hH
  exact polarized_self_nonpos_of_ortho hHL hortho

/-- Polarized Hodge-index Cauchy–Schwarz inequality expressed directly in terms of `arithVolume`. -/
theorem polarized_mul_le_sq_of_arithVolume_pos {m : ℕ}
    {B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric) {h L M : P}
    {r : ℕ → ℕ} {Λ : ∀ k, Submodule ℤ (EuclideanSpace ℝ (Fin (r k)))}
    [∀ k, DiscreteTopology (Λ k)] [∀ k, IsZLattice ℝ (Λ k)]
    {K : ∀ k, ConvexBody (EuclideanSpace ℝ (Fin (r k)))}
    (hHS : HasArithHilbertSamuelAt (m + 1) B L r Λ K)
    (hvol : 0 < arithVolume (m + 1) (fun k ↦ h0Hat (Λ k) (K k)))
    (hH : HasArithHodgeIndexAt (polarizedBilinForm B (fun _ : Fin m ↦ L)) h) :
    arithVolume (m + 1) (fun k ↦ h0Hat (Λ k) (K k)) *
        B (Fin.cons M (Fin.cons M (fun _ : Fin m ↦ L))) ≤
      B (Fin.cons L (Fin.cons M (fun _ : Fin m ↦ L))) ^ 2 := by
  have hHL := hasArithHodgeIndexAt_polarized_of_arithVolume_pos hB hHS hvol hH
  have hmul := polarized_mul_le_sq hB (M := M) hHL
  rw [arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt hHS,
    evalDiag_eq_polarizedBilinForm_self, polarizedBilinForm_apply]
  exact hmul

end VolumeBrunnMinkowskiAndHodge

/-! ## Section 5: End-to-End Integrated Witnesses on $\mathbb{P}^1_{\mathbb{Z}}$ -/

section IntegratedWitnesses

private theorem tendsto_linear_add_one_div_nat (a : ℝ) :
    Tendsto (fun m : ℕ ↦ (a * (m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 a) := by
  have hinv : Tendsto (fun m : ℕ ↦ a + 1 / (m : ℝ)) atTop (𝓝 (a + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1)
  rw [add_zero] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  field_simp [hm_pos.ne']

private theorem tendsto_log_add_one_div_self_nat :
    Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 0) := by
  have hlo : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
  have hshift : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    hlo.comp hshift
  have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_linear_add_one_div_nat 1
  have hprod : Tendsto (fun m : ℕ ↦
      (Real.log ((m : ℝ) + 1) / ((m : ℝ) + 1)) * (((m : ℝ) + 1) / (m : ℝ))) atTop (𝓝 (0 * 1)) :=
    h1.mul hratio
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  field_simp [hm_pos.ne', hm1_pos.ne']

private theorem tendsto_log_maxSuccessiveMin_fubiniStudy :
    Tendsto (fun m : ℕ ↦
      Real.log (1 + ((m + 1 : ℕ) : ℝ) ^ 2 *
        maxSuccessiveMin (fubiniStudyMonomialLattice m)
          (euclideanUnitBall (m + 1))) / (m : ℝ))
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun m : ℕ ↦
      Real.log 2 / (m : ℝ) + (2 : ℝ) * (Real.log ((m : ℝ) + 1) / (m : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add
      (tendsto_log_add_one_div_self_nat.const_mul (2 : ℝ))
  have hub : Tendsto (fun m : ℕ ↦ Real.log (2 * ((m : ℝ) + 1) ^ 2) / (m : ℝ)) atTop (𝓝 0) :=
    hsum.congr fun m ↦ by
      rw [Real.log_mul two_ne_zero (pow_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1) 2).ne',
        Real.log_pow]
      push_cast
      ring
  refine squeeze_zero' ?_ ?_ hub
  · filter_upwards [eventually_ge_atTop 1] with m _
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg m)
    have hnn := maxSuccessiveMin_nonneg (fubiniStudyMonomialLattice m)
      (euclideanUnitBall (m + 1))
    nlinarith [sq_nonneg ((m + 1 : ℕ) : ℝ)]
  · filter_upwards [eventually_ge_atTop 1] with m _
    refine div_le_div_of_nonneg_right (Real.log_le_log (by
      have hnn := maxSuccessiveMin_nonneg (fubiniStudyMonomialLattice m)
        (euclideanUnitBall (m + 1))
      positivity) ?_) (Nat.cast_nonneg m)
    have hle := maxSuccessiveMin_fubiniStudyMonomialLattice_le_one m
    have hsq : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    push_cast
    nlinarith

/-! ### Witness 1: $\mathbb{P}^1_{\mathbb{Z}}$ Fubini–Study End-to-End -/

/-- End-to-end verification of `HasArithHilbertSamuelAt` for the Fubini–Study metrized hyperplane
bundle $\overline{\mathcal{O}(1)}_{\mathrm{FS}}$ on $\mathbb{P}^1_{\mathbb{Z}}$. -/
theorem hasArithHilbertSamuelAt_p1_fubiniStudy :
    HasArithHilbertSamuelAt 1 (chowArithmeticPairing 1 (projectiveArithDeg 2 0))
      (fubiniStudyHyperplaneClass 1) (fun m ↦ m + 1) fubiniStudyMonomialLattice
      (fun m ↦ euclideanUnitBall (m + 1)) := by
  refine hasArithHilbertSamuelAt_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun m ↦ zero_mem_interior_euclideanUnitBall (m + 1)
  · exact fun m _ hx ↦ neg_mem_euclideanUnitBall hx
  · refine ⟨2, by norm_num, (eventually_ge_atTop 1).mono fun m hm ↦ ?_⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast
    linarith
  · refine ⟨fun _ ↦ 1, 1, zero_lt_one, Eventually.of_forall fun m ↦ ?_, ?_⟩
    · refine ⟨zero_lt_one, ?_, ?_⟩
      · simp
      · simp
    · simp [Real.log_one]
  · exact tendsto_log_maxSuccessiveMin_fubiniStudy
  · rw [chowArithmeticPairing_fubiniStudyHyperplaneClass_one]
    exact tendsto_arithEulerChar_fubiniStudyMonomialLattice.congr fun m ↦ by
      simp [Nat.factorial]

/-- On $\mathbb{P}^1_{\mathbb{Z}}$, the arithmetic volume of
$\overline{\mathcal{O}(1)}_{\mathrm{FS}}$ equals its Deligne self-intersection number $1 / 2$. -/
theorem p1_fubiniStudy_volume_eq_selfIntersection :
    arithVolume 1
        (fun m ↦ h0Hat (fubiniStudyMonomialLattice m) (euclideanUnitBall (m + 1))) =
      (chowArithmeticPairing 1 (projectiveArithDeg 2 0)).evalDiag
        (fubiniStudyHyperplaneClass 1) ∧
    (chowArithmeticPairing 1 (projectiveArithDeg 2 0)).evalDiag
        (fubiniStudyHyperplaneClass 1) = 1 / 2 := by
  have _ : ∀ m, DiscreteTopology (fubiniStudyMonomialLattice m) :=
    discreteTopology_fubiniStudyMonomialLattice
  have _ : ∀ m, IsZLattice ℝ (fubiniStudyMonomialLattice m) :=
    fun m ↦ isZLattice_fubiniStudyMonomialLattice m
  exact ⟨arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt hasArithHilbertSamuelAt_p1_fubiniStudy,
    chowArithmeticPairing_fubiniStudyHyperplaneClass_one⟩

/-- For all sufficiently large $m$, $\overline{\mathcal{O}(m)}_{\mathrm{FS}}$ on
$\mathbb{P}^1_{\mathbb{Z}}$ admits a nonzero small section in the Fubini–Study unit ball. -/
theorem p1_fubiniStudy_eventually_nonzero_smallSection :
    ∀ᶠ m in atTop, ∃ s : EuclideanSpace ℝ (Fin (m + 1)),
      s ∈ smallSectionSet (fubiniStudyMonomialLattice m)
        (euclideanUnitBall (m + 1)) ∧ s ≠ 0 := by
  have _ : ∀ m, DiscreteTopology (fubiniStudyMonomialLattice m) :=
    discreteTopology_fubiniStudyMonomialLattice
  have _ : ∀ m, IsZLattice ℝ (fubiniStudyMonomialLattice m) :=
    fun m ↦ isZLattice_fubiniStudyMonomialLattice m
  have hpos :
      0 < (chowArithmeticPairing 1 (projectiveArithDeg 2 0)).evalDiag
        (fubiniStudyHyperplaneClass 1) := by
    rw [chowArithmeticPairing_fubiniStudyHyperplaneClass_one]
    norm_num
  exact eventually_exists_nonzero_smallSection_of_evalDiag_pos
    hasArithHilbertSamuelAt_p1_fubiniStudy hpos

/-! ### Witness 2: $\mathbb{P}^1_{\mathbb{Z}}$ Arithmetic Pairing with Vertical Fibers at Primes
`p, q` -/

/-- Canonical promotion of a real bilinear form `B : LinearMap.BilinForm ℝ P` to a `2`-linear map
`(Fin 2 → P) →ₘₗ[ℝ] ℝ`. -/
def bilinFormToMultilinear {P : Type*} [AddCommGroup P] [Module ℝ P]
    (B : LinearMap.BilinForm ℝ P) : (Fin 2 → P) →ₘₗ[ℝ] ℝ where
  toFun v := B (v 0) (v 1)
  map_update_add' := by
    intro dec v i x y
    obtain rfl : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
    fin_cases i
    · simp [Function.update]
    · simp [Function.update]
  map_update_smul' := by
    intro dec v i c x
    obtain rfl : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
    fin_cases i
    · simp [Function.update]
    · simp [Function.update]

/-- Evaluation formula for `bilinFormToMultilinear`. -/
@[simp]
theorem bilinFormToMultilinear_apply {P : Type*} [AddCommGroup P] [Module ℝ P]
    (B : LinearMap.BilinForm ℝ P) (v : Fin 2 → P) :
    bilinFormToMultilinear B v = B (v 0) (v 1) := by
  rfl

/-- Diagonal evaluation of `bilinFormToMultilinear B` is `x ↦ B x x`. -/
theorem bilinFormToMultilinear_evalDiag {P : Type*} [AddCommGroup P] [Module ℝ P]
    (B : LinearMap.BilinForm ℝ P) (x : P) :
    (bilinFormToMultilinear B).evalDiag x = B x x := by
  rw [MultilinearMap.evalDiag_apply, bilinFormToMultilinear_apply]

/-- A symmetric bilinear form promotes to a symmetric `2`-linear map. -/
theorem bilinFormToMultilinear_isSymmetric {P : Type*} [AddCommGroup P] [Module ℝ P]
    {B : LinearMap.BilinForm ℝ P} (hB : B.IsSymm) :
    (bilinFormToMultilinear B).IsSymmetric := by
  rw [MultilinearMap.isSymmetric_iff]
  intro σ v
  simp only [bilinFormToMultilinear_apply, Function.comp_apply]
  have h01 : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  match h0 : σ 0, h1 : σ 1 with
  | 0, 0 => exact absurd (h0.trans h1.symm) h01
  | 0, 1 => rfl
  | 1, 0 => exact hB.eq (v 1) (v 0)
  | 1, 1 => exact absurd (h0.trans h1.symm) h01

/-- Polarizing `bilinFormToMultilinear B` with the empty tuple recovers `B`. -/
@[simp]
theorem polarizedBilinForm_bilinFormToMultilinear {P : Type*} [AddCommGroup P] [Module ℝ P]
    (B : LinearMap.BilinForm ℝ P) (H : Fin 0 → P) :
    polarizedBilinForm (bilinFormToMultilinear B) H = B := by
  ext x y
  simp [polarizedBilinForm_apply]

/-- Symmetric `2`-linear arithmetic intersection pairing on `ℝ × ℝ × (Fin 2 → ℝ)` wrapping
`p1FubiniStudyGramForm p q` (hyperplane, constant-metric twist, and two vertical fibers at
primes `p, q`). -/
noncomputable def p1FubiniStudyMultilinear (p q : ℕ) :
    (Fin 2 → ℝ × ℝ × (Fin 2 → ℝ)) →ₘₗ[ℝ] ℝ :=
  bilinFormToMultilinear (p1FubiniStudyGramForm p q)

/-- Definitional unfolding of `p1FubiniStudyMultilinear`. -/
theorem p1FubiniStudyMultilinear_def (p q : ℕ) :
    p1FubiniStudyMultilinear p q = bilinFormToMultilinear (p1FubiniStudyGramForm p q) := by
  rfl

/-- Evaluation formula for `p1FubiniStudyMultilinear`. -/
@[simp]
theorem p1FubiniStudyMultilinear_apply (p q : ℕ) (v : Fin 2 → ℝ × ℝ × (Fin 2 → ℝ)) :
    p1FubiniStudyMultilinear p q v = p1FubiniStudyGramForm p q (v 0) (v 1) := by
  rfl

/-- Diagonal evaluation of `p1FubiniStudyMultilinear`. -/
theorem p1FubiniStudyMultilinear_evalDiag (p q : ℕ) (x : ℝ × ℝ × (Fin 2 → ℝ)) :
    (p1FubiniStudyMultilinear p q).evalDiag x = p1FubiniStudyGramForm p q x x := by
  rw [MultilinearMap.evalDiag_apply, p1FubiniStudyMultilinear_apply]

/-- `p1FubiniStudyMultilinear p q` is symmetric for all `p, q`. -/
theorem isSymmetric_p1FubiniStudyMultilinear (p q : ℕ) :
    (p1FubiniStudyMultilinear p q).IsSymmetric := by
  rw [p1FubiniStudyMultilinear_def]
  exact bilinFormToMultilinear_isSymmetric (by
    rw [p1FubiniStudyGramForm_def]
    exact isSymm_arithSurfaceBlockForm _ _ _)

/-- Generic-fiber `1`-linear degree pairing on `ℝ` for $\mathbb{P}^1_{\mathbb{Q}}$. -/
def p1GenericPairing : (Fin 1 → ℝ) →ₘₗ[ℝ] ℝ :=
  MultilinearMap.mkPiAlgebra ℝ (Fin 1) ℝ

/-- Definitional unfolding of `p1GenericPairing`. -/
theorem p1GenericPairing_def :
    p1GenericPairing = MultilinearMap.mkPiAlgebra ℝ (Fin 1) ℝ := by
  rfl

/-- Evaluation formula for `p1GenericPairing`. -/
@[simp]
theorem p1GenericPairing_apply (v : Fin 1 → ℝ) : p1GenericPairing v = v 0 := by
  simp [p1GenericPairing_def]

/-- Generic-fiber restriction map on `ℝ × ℝ × (Fin 2 → ℝ)`, projecting to the hyperplane degree. -/
def p1GenericRes : (ℝ × ℝ × (Fin 2 → ℝ)) →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ (ℝ × (Fin 2 → ℝ))

/-- Definitional unfolding of `p1GenericRes`. -/
theorem p1GenericRes_def :
    p1GenericRes = LinearMap.fst ℝ ℝ (ℝ × (Fin 2 → ℝ)) := by
  rfl

/-- Evaluation formula for `p1GenericRes`. -/
@[simp]
theorem p1GenericRes_apply (x : ℝ × ℝ × (Fin 2 → ℝ)) : p1GenericRes x = x.1 := by
  rfl

/-- Constant-metric twist embedding `c ↦ (0, c, 0)` into `ℝ × ℝ × (Fin 2 → ℝ)`. -/
def p1ConstTwist : ℝ →ₗ[ℝ] (ℝ × ℝ × (Fin 2 → ℝ)) :=
  (LinearMap.inr ℝ ℝ (ℝ × (Fin 2 → ℝ))).comp (LinearMap.inl ℝ ℝ (Fin 2 → ℝ))

/-- Definitional unfolding of `p1ConstTwist`. -/
theorem p1ConstTwist_def :
    p1ConstTwist = (LinearMap.inr ℝ ℝ (ℝ × (Fin 2 → ℝ))).comp (LinearMap.inl ℝ ℝ (Fin 2 → ℝ)) := by
  rfl

/-- Evaluation formula for `p1ConstTwist`. -/
@[simp]
theorem p1ConstTwist_apply (c : ℝ) : p1ConstTwist c = (0, c, 0) := by
  rfl

/-- The `p1FubiniStudyMultilinear p q` system satisfies all axioms of `IsArithmeticPairing 1`. -/
theorem isArithmeticPairing_p1FubiniStudyMultilinear (p q : ℕ) :
    IsArithmeticPairing 1 (p1FubiniStudyMultilinear p q) p1GenericPairing
      p1GenericRes p1ConstTwist := by
  refine ⟨isSymmetric_p1FubiniStudyMultilinear p q, ?_, ?_, ?_⟩
  · rw [p1GenericPairing_def]
    exact MultilinearMap.isSymmetric_mkPiAlgebra
  · intro c
    simp
  · intro c L
    simp [p1FubiniStudyGramForm_apply]

/-- Self-intersection of the Fubini–Study hyperplane class `(1, 0, 0)` in
`p1FubiniStudyMultilinear p q` equals `1 / 2`. -/
theorem p1FubiniStudyMultilinear_evalDiag_hyperplane (p q : ℕ) :
    (p1FubiniStudyMultilinear p q).evalDiag (1, 0, 0) = 1 / 2 := by
  simp only [p1FubiniStudyMultilinear_evalDiag, p1FubiniStudyGramForm_apply, Pi.zero_apply]
  norm_num

/-- Constant-metric twist formula on `p1FubiniStudyMultilinear p q`:
`evalDiag (1, c, 0) = 1 / 2 + 2 * c`. -/
theorem p1FubiniStudyMultilinear_evalDiag_constTwist (p q : ℕ) (c : ℝ) :
    (p1FubiniStudyMultilinear p q).evalDiag (1, c, 0) = 1 / 2 + 2 * c := by
  have hsum : ((1, c, 0) : ℝ × ℝ × (Fin 2 → ℝ)) = (1, 0, 0) + p1ConstTwist c := by
    ext <;> simp
  rw [hsum, evalDiag_add_constTwist (isArithmeticPairing_p1FubiniStudyMultilinear p q),
    p1FubiniStudyMultilinear_evalDiag_hyperplane]
  simp only [MultilinearMap.evalDiag_apply, p1GenericPairing_apply, p1GenericRes_apply]
  norm_num

/-- Khovanskii–Teissier log-concavity on `(1, 0, 0)` and `(1, 1, 0)` in
`p1FubiniStudyMultilinear p q` for any primes `p, q`. -/
theorem p1FubiniStudyMultilinear_khovanskiiTeissier {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) :
    mixedIntersectionSeq (p1FubiniStudyMultilinear p q) (1, 0, 0) (1, 1, 0) 0 *
        mixedIntersectionSeq (p1FubiniStudyMultilinear p q) (1, 0, 0) (1, 1, 0) 2 ≤
      mixedIntersectionSeq (p1FubiniStudyMultilinear p q) (1, 0, 0) (1, 1, 0) 1 ^ 2 := by
  have hH : HasArithHodgeIndexAt
      (polarizedBilinForm (p1FubiniStudyMultilinear p q)
        (fun i : Fin 0 ↦ if (i : ℕ) < 1 - 1 then ((1, 0, 0) : ℝ × ℝ × (Fin 2 → ℝ))
          else (1, 1, 0))) (1, 0, 0) := by
    rw [p1FubiniStudyMultilinear_def, polarizedBilinForm_bilinFormToMultilinear]
    exact PaperLib.LinearMap.BilinForm.HasHodgeIndexAt.hasArithHodgeIndexAt
      (hasHodgeIndexAt_p1FubiniStudyGramForm_hyperplane hp hq)
  exact khovanskiiTeissier_logConcave (isSymmetric_p1FubiniStudyMultilinear p q)
    (1, 0, 0) (1, 1, 0) le_rfl le_rfl hH

/-- Brunn–Minkowski inequality on `(1, 0, 0)` and `(1, 1, 0)` in `p1FubiniStudyMultilinear p q`
for any primes `p, q`. -/
theorem p1FubiniStudyMultilinear_brunnMinkowski {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) :
    ((p1FubiniStudyMultilinear p q).evalDiag (1, 0, 0)) ^ ((1 : ℝ) / 2) +
        ((p1FubiniStudyMultilinear p q).evalDiag (1, 1, 0)) ^ ((1 : ℝ) / 2) ≤
      ((p1FubiniStudyMultilinear p q).evalDiag ((1, 0, 0) + (1, 1, 0))) ^ ((1 : ℝ) / 2) := by
  have hBM := arithBrunnMinkowski_of_polarizedHodgeIndex (m := 0)
    (isSymmetric_p1FubiniStudyMultilinear p q) ((1, 0, 0) : ℝ × ℝ × (Fin 2 → ℝ)) (1, 1, 0)
    (fun k hk ↦ by
      interval_cases k
      · rw [mixedIntersectionSeq_zero, p1FubiniStudyMultilinear_evalDiag_constTwist]
        norm_num
      · rw [mixedIntersectionSeq_def, p1FubiniStudyMultilinear_apply]
        simp only [Fin.val_zero, zero_lt_one, ↓reduceIte, Fin.val_one, lt_self_iff_false,
          p1FubiniStudyGramForm_apply, Pi.zero_apply]
        norm_num
      · rw [mixedIntersectionSeq_self, p1FubiniStudyMultilinear_evalDiag_hyperplane]
        norm_num)
    (fun k _hk1 _hkm ↦ by
      rw [p1FubiniStudyMultilinear_def, polarizedBilinForm_bilinFormToMultilinear]
      exact PaperLib.LinearMap.BilinForm.HasHodgeIndexAt.hasArithHodgeIndexAt
        (hasHodgeIndexAt_p1FubiniStudyGramForm_hyperplane hp hq))
  simpa using hBM

private theorem tendsto_rank_p1 :
    Tendsto (fun m : ℕ ↦ ((1 : ℕ).factorial : ℝ) * ((m + 1 : ℕ) : ℝ) / ((m : ℝ) ^ 1))
      atTop (𝓝 (1 : ℝ)) := by
  refine (tendsto_linear_add_one_div_nat 1).congr fun m ↦ ?_
  simp

/-- `HasArithHilbertSamuelAt` witness on `p1FubiniStudyMultilinear p q` for any nonnegative
constant-metric twist `(1, c, 0)` (`c ≥ 0`), realized by scaling the Fubini–Study monomial
lattices by `exp (-m * c)`. -/
theorem hasArithHilbertSamuelAt_p1FubiniStudyMultilinear_constTwist (p q : ℕ) {c : ℝ}
    (hc : 0 ≤ c) :
    HasArithHilbertSamuelAt 1 (p1FubiniStudyMultilinear p q) (1, c, 0)
      (fun m ↦ m + 1)
      (fun m ↦ Real.exp (-(m : ℝ) * c) • fubiniStudyMonomialLattice m)
      (fun m ↦ euclideanUnitBall (m + 1)) := by
  have _ : ∀ m, DiscreteTopology (fubiniStudyMonomialLattice m) :=
    discreteTopology_fubiniStudyMonomialLattice
  have _ : ∀ m, IsZLattice ℝ (fubiniStudyMonomialLattice m) :=
    fun m ↦ isZLattice_fubiniStudyMonomialLattice m
  have hbase : HasArithHilbertSamuelAt 1 (p1FubiniStudyMultilinear p q) (1, 0, 0)
      (fun m ↦ m + 1) fubiniStudyMonomialLattice
      (fun m ↦ euclideanUnitBall (m + 1)) := by
    have h0 := hasArithHilbertSamuelAt_iff.mp hasArithHilbertSamuelAt_p1_fubiniStudy
    refine hasArithHilbertSamuelAt_iff.mpr ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, ?_⟩
    rw [p1FubiniStudyMultilinear_evalDiag_hyperplane]
    have hlim := h0.2.2.2.2.2
    rw [chowArithmeticPairing_fubiniStudyHyperplaneClass_one] at hlim
    exact hlim
  have hsum : ((1, c, 0) : ℝ × ℝ × (Fin 2 → ℝ)) = (1, 0, 0) + p1ConstTwist c := by
    ext <;> simp
  rw [hsum]
  refine hasArithHilbertSamuelAt_add_constTwist (isArithmeticPairing_p1FubiniStudyMultilinear p q)
    hbase hc ?_
  simpa [MultilinearMap.evalDiag_apply, p1GenericPairing_apply, p1GenericRes_apply] using
    tendsto_rank_p1

/-- `HasArithHilbertSamuelAt` witness on `p1FubiniStudyMultilinear p q` for the sum class
`(1, 0, 0) + (1, 1, 0) = (2, 1, 0)`, realized by the doubled-degree Fubini–Study monomial
lattices scaled by `exp (-m)`. -/
theorem hasArithHilbertSamuelAt_p1FubiniStudyMultilinear_sum (p q : ℕ) :
    HasArithHilbertSamuelAt 1 (p1FubiniStudyMultilinear p q)
      (((1, 0, 0) : ℝ × ℝ × (Fin 2 → ℝ)) + (1, 1, 0))
      (fun m ↦ 2 * m + 1)
      (fun m ↦ Real.exp (-(m : ℝ)) • fubiniStudyMonomialLattice (2 * m))
      (fun m ↦ euclideanUnitBall (2 * m + 1)) := by
  have _ : ∀ m, DiscreteTopology (fubiniStudyMonomialLattice (2 * m)) :=
    fun m ↦ discreteTopology_fubiniStudyMonomialLattice (2 * m)
  have _ : ∀ m, IsZLattice ℝ (fubiniStudyMonomialLattice (2 * m)) :=
    fun m ↦ isZLattice_fubiniStudyMonomialLattice (2 * m)
  have hmul : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
  refine hasArithHilbertSamuelAt_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun m ↦ zero_mem_interior_euclideanUnitBall (2 * m + 1)
  · exact fun m _ hx ↦ neg_mem_euclideanUnitBall hx
  · refine ⟨3, by norm_num, (eventually_ge_atTop 1).mono fun m hm ↦ ?_⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast
    linarith
  · refine ⟨fun _ ↦ 1, 1, zero_lt_one, Eventually.of_forall fun m ↦ ⟨zero_lt_one, ?_, ?_⟩, ?_⟩
    · simp
    · simp
    · simp [Real.log_one]
  · have hcomp : Tendsto (fun m : ℕ ↦
        (2 : ℝ) * (Real.log (1 + ((2 * m + 1 : ℕ) : ℝ) ^ 2 *
          maxSuccessiveMin (fubiniStudyMonomialLattice (2 * m))
            (euclideanUnitBall (2 * m + 1))) / ((2 * m : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_log_maxSuccessiveMin_fubiniStudy.comp hmul).const_mul (2 : ℝ)
    have hcomp' : Tendsto (fun m : ℕ ↦
        Real.log (1 + ((2 * m + 1 : ℕ) : ℝ) ^ 2 *
          maxSuccessiveMin (fubiniStudyMonomialLattice (2 * m))
            (euclideanUnitBall (2 * m + 1))) / (m : ℝ))
        atTop (𝓝 0) := by
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      push_cast
      field_simp [hm_pos.ne']
    refine squeeze_zero' ?_ ?_ hcomp'
    · filter_upwards [eventually_ge_atTop 1] with m _
      refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg m)
      have hnn := maxSuccessiveMin_nonneg
        (Real.exp (-(m : ℝ)) • fubiniStudyMonomialLattice (2 * m))
        (euclideanUnitBall (2 * m + 1))
      nlinarith [sq_nonneg ((2 * m + 1 : ℕ) : ℝ)]
    · filter_upwards [eventually_ge_atTop 1] with m _
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
      rw [maxSuccessiveMin_smul_lattice (Real.exp_pos _)]
      have hexp : Real.exp (-(m : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hlam_nn := maxSuccessiveMin_nonneg (fubiniStudyMonomialLattice (2 * m))
        (euclideanUnitBall (2 * m + 1))
      have hmul_le := mul_le_mul_of_nonneg_right hexp hlam_nn
      refine Real.log_le_log (by have := Real.exp_pos (-(m : ℝ)); positivity) ?_
      nlinarith [sq_nonneg ((2 * m + 1 : ℕ) : ℝ)]
  · have hdiag : (p1FubiniStudyMultilinear p q).evalDiag
        (((1, 0, 0) : ℝ × ℝ × (Fin 2 → ℝ)) + (1, 1, 0)) = 6 := by
      simp only [p1FubiniStudyMultilinear_evalDiag, Prod.mk_add_mk, add_zero, zero_add,
        p1FubiniStudyGramForm_apply, Pi.zero_apply]
      norm_num
    rw [hdiag]
    have hbase : Tendsto (arithVolumeSeq 1
        (fun m ↦ arithEulerChar (fubiniStudyMonomialLattice m) volume)) atTop (𝓝 (1 / 2 : ℝ)) :=
      tendsto_arithEulerChar_fubiniStudyMonomialLattice.congr fun m ↦ by
        simp [arithVolumeSeq_def, Nat.factorial]
    have h2 : Tendsto (arithVolumeSeq 1
        (fun m ↦ arithEulerChar (fubiniStudyMonomialLattice (2 * m)) volume))
        atTop (𝓝 ((2 : ℝ) ^ 2 * (1 / 2 : ℝ))) :=
      tendsto_arithVolumeSeq_comp_mul (k := 2) (by decide) hbase
    have hr2 : Tendsto (fun m : ℕ ↦ ((1 : ℕ).factorial : ℝ) * ((2 * m + 1 : ℕ) : ℝ) /
        ((m : ℝ) ^ 1)) atTop (𝓝 (2 : ℝ)) := by
      refine (tendsto_linear_add_one_div_nat 2).congr fun m ↦ ?_
      simp
    have htw := tendsto_arithEulerChar_metricTwist
      (fun m ↦ fubiniStudyMonomialLattice (2 * m)) (1 : ℝ) hr2 h2
    have h6 : (2 : ℝ) ^ 2 * (1 / 2 : ℝ) + ((1 + 1 : ℕ) : ℝ) * 1 * 2 = 6 := by norm_num
    rw [h6] at htw
    exact htw.congr fun m ↦ by
      rw [arithVolumeSeq_def, mul_one]

/-- Integrated arithmetic-volume Brunn–Minkowski witness on genuine Fubini–Study lattices for
`(1, 0, 0)`, `(1, 1, 0)`, and `(2, 1, 0)` in `p1FubiniStudyMultilinear p q`. -/
theorem p1FubiniStudyMultilinear_arithVolume_brunnMinkowski {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (arithVolume 1 (fun m ↦ h0Hat (fubiniStudyMonomialLattice m)
        (euclideanUnitBall (m + 1)))) ^ ((1 : ℝ) / 2) +
      (arithVolume 1 (fun m ↦ h0Hat
        (Real.exp (-(m : ℝ)) • fubiniStudyMonomialLattice m)
        (euclideanUnitBall (m + 1)))) ^ ((1 : ℝ) / 2) ≤
      (arithVolume 1 (fun m ↦ h0Hat
        (Real.exp (-(m : ℝ)) • fubiniStudyMonomialLattice (2 * m))
        (euclideanUnitBall (2 * m + 1)))) ^ ((1 : ℝ) / 2) := by
  have _ : ∀ m : ℕ, DiscreteTopology (fubiniStudyMonomialLattice m) :=
    discreteTopology_fubiniStudyMonomialLattice
  have _ : ∀ m : ℕ, IsZLattice ℝ (fubiniStudyMonomialLattice m) :=
    fun m ↦ isZLattice_fubiniStudyMonomialLattice m
  have : ∀ m : ℕ, NeZero (Real.exp (-(m : ℝ) * 1)) := fun m ↦ ⟨(Real.exp_pos _).ne'⟩
  have : ∀ m : ℕ, NeZero (Real.exp (-(m : ℝ))) := fun m ↦ ⟨(Real.exp_pos _).ne'⟩
  have hHSL : HasArithHilbertSamuelAt 1 (p1FubiniStudyMultilinear p q) (1, 0, 0)
      (fun m ↦ m + 1) fubiniStudyMonomialLattice
      (fun m ↦ euclideanUnitBall (m + 1)) := by
    have h0 := hasArithHilbertSamuelAt_p1FubiniStudyMultilinear_constTwist p q le_rfl
    simpa [mul_zero, Real.exp_zero, one_smul] using h0
  have hHSM : HasArithHilbertSamuelAt 1 (p1FubiniStudyMultilinear p q) (1, 1, 0)
      (fun m ↦ m + 1)
      (fun m ↦ Real.exp (-(m : ℝ) * 1) • fubiniStudyMonomialLattice m)
      (fun m ↦ euclideanUnitBall (m + 1)) :=
    hasArithHilbertSamuelAt_p1FubiniStudyMultilinear_constTwist p q zero_le_one
  have hHSLM := hasArithHilbertSamuelAt_p1FubiniStudyMultilinear_sum p q
  have hBM := arithVolume_brunnMinkowski_of_polarizedHodgeIndex (m := 0)
    (isSymmetric_p1FubiniStudyMultilinear p q) hHSL hHSM hHSLM
    (fun k hk ↦ by
      interval_cases k
      · rw [mixedIntersectionSeq_zero, p1FubiniStudyMultilinear_evalDiag_constTwist]
        norm_num
      · rw [mixedIntersectionSeq_def, p1FubiniStudyMultilinear_apply]
        simp only [Fin.val_zero, zero_lt_one, ↓reduceIte, Fin.val_one, lt_self_iff_false,
          p1FubiniStudyGramForm_apply, Pi.zero_apply]
        norm_num
      · rw [mixedIntersectionSeq_self, p1FubiniStudyMultilinear_evalDiag_hyperplane]
        norm_num)
    (fun _ _ _ ↦ by
      rw [p1FubiniStudyMultilinear_def, polarizedBilinForm_bilinFormToMultilinear]
      exact PaperLib.LinearMap.BilinForm.HasHodgeIndexAt.hasArithHodgeIndexAt
        (hasHodgeIndexAt_p1FubiniStudyGramForm_hyperplane hp hq))
  simpa only [mul_one, zero_add, Nat.cast_ofNat] using hBM

/-- Full integrated positive and negative sharpness witness for the $\mathbb{P}^1_{\mathbb{Z}}$
arithmetic intersection system with vertical fibers at any primes `p, q`. -/
private theorem p1FubiniStudy_integrated_witness (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) :
    IsArithmeticPairing 1 (p1FubiniStudyMultilinear p q) p1GenericPairing
        p1GenericRes p1ConstTwist ∧
      HasSignatureOneNeg (p1FubiniStudyGramForm p q) 3 ∧
      (p1FubiniStudyMultilinear p q).evalDiag (1, 0, 0) = 1 / 2 ∧
      (∀ c : ℝ, (p1FubiniStudyMultilinear p q).evalDiag (1, c, 0) = 1 / 2 + 2 * c) ∧
      (mixedIntersectionSeq (p1FubiniStudyMultilinear p q) (1, 0, 0) (1, 1, 0) 0 *
          mixedIntersectionSeq (p1FubiniStudyMultilinear p q) (1, 0, 0) (1, 1, 0) 2 ≤
        mixedIntersectionSeq (p1FubiniStudyMultilinear p q) (1, 0, 0) (1, 1, 0) 1 ^ 2) ∧
      (((p1FubiniStudyMultilinear p q).evalDiag (1, 0, 0)) ^ ((1 : ℝ) / 2) +
          ((p1FubiniStudyMultilinear p q).evalDiag (1, 1, 0)) ^ ((1 : ℝ) / 2) ≤
        ((p1FubiniStudyMultilinear p q).evalDiag ((1, 0, 0) + (1, 1, 0))) ^ ((1 : ℝ) / 2)) ∧
      ((p1FubiniStudyMultilinear p q).evalDiag (1, -1, 0) = -(3 / 2 : ℝ) ∧
        (p1FubiniStudyMultilinear p q).evalDiag (1, -1, 0) < 0) ∧
      ¬ (p1FubiniStudyGramForm p q).HasHodgeIndexAt (0, 1, 0) ∧
      ¬ (p1FubiniStudyGramForm p q).HasHodgeIndexAt (0, 0, ![1, 0]) ∧
      ¬ (p1FubiniStudyGramForm p q).HasHodgeIndexAt (0, 0, ![0, 1]) := by
  refine ⟨isArithmeticPairing_p1FubiniStudyMultilinear p q,
    hasSignatureOneNeg_p1FubiniStudyGramForm hp hq,
    p1FubiniStudyMultilinear_evalDiag_hyperplane p q,
    p1FubiniStudyMultilinear_evalDiag_constTwist p q,
    p1FubiniStudyMultilinear_khovanskiiTeissier hp hq,
    p1FubiniStudyMultilinear_brunnMinkowski hp hq,
    ?_,
    not_hasHodgeIndexAt_p1FubiniStudyGramForm_constTwist p q,
    not_hasHodgeIndexAt_p1FubiniStudyGramForm_vertical_zero hp,
    not_hasHodgeIndexAt_p1FubiniStudyGramForm_vertical_one hq⟩
  have hneg := p1FubiniStudyMultilinear_evalDiag_constTwist p q (-1)
  constructor
  · linarith
  · linarith

/-- Concrete specialization of `p1FubiniStudy_integrated_witness` at distinct primes `p = 2` and
`q = 3`. -/
private theorem p1FubiniStudy_two_three_integrated_witness :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ (2 : ℕ) ≠ 3 ∧
      IsArithmeticPairing 1 (p1FubiniStudyMultilinear 2 3) p1GenericPairing
        p1GenericRes p1ConstTwist ∧
      HasSignatureOneNeg (p1FubiniStudyGramForm 2 3) 3 ∧
      (p1FubiniStudyMultilinear 2 3).evalDiag (1, 0, 0) = 1 / 2 ∧
      (∀ c : ℝ, (p1FubiniStudyMultilinear 2 3).evalDiag (1, c, 0) = 1 / 2 + 2 * c) ∧
      (mixedIntersectionSeq (p1FubiniStudyMultilinear 2 3) (1, 0, 0) (1, 1, 0) 0 *
          mixedIntersectionSeq (p1FubiniStudyMultilinear 2 3) (1, 0, 0) (1, 1, 0) 2 ≤
        mixedIntersectionSeq (p1FubiniStudyMultilinear 2 3) (1, 0, 0) (1, 1, 0) 1 ^ 2) ∧
      (((p1FubiniStudyMultilinear 2 3).evalDiag (1, 0, 0)) ^ ((1 : ℝ) / 2) +
          ((p1FubiniStudyMultilinear 2 3).evalDiag (1, 1, 0)) ^ ((1 : ℝ) / 2) ≤
        ((p1FubiniStudyMultilinear 2 3).evalDiag ((1, 0, 0) + (1, 1, 0))) ^ ((1 : ℝ) / 2)) ∧
      ((p1FubiniStudyMultilinear 2 3).evalDiag (1, -1, 0) = -(3 / 2 : ℝ) ∧
        (p1FubiniStudyMultilinear 2 3).evalDiag (1, -1, 0) < 0) ∧
      ¬ (p1FubiniStudyGramForm 2 3).HasHodgeIndexAt (0, 1, 0) ∧
      ¬ (p1FubiniStudyGramForm 2 3).HasHodgeIndexAt (0, 0, ![1, 0]) ∧
      ¬ (p1FubiniStudyGramForm 2 3).HasHodgeIndexAt (0, 0, ![0, 1]) :=
  ⟨Nat.prime_two, Nat.prime_three, by decide,
    p1FubiniStudy_integrated_witness 2 3 Nat.prime_two Nat.prime_three⟩

end IntegratedWitnesses

end

end PaperLib.AlgebraicGeometry.Arakelov
