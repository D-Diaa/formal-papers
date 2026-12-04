/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.DamekRicci.HType
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Geometry.MetricLieGroup.LeftTrivialization
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# Damek–Ricci Spaces as Solvable Left-Invariant Riemannian Lie Groups

Given an $H$-type Lie algebra $\mathfrak{n} = \mathfrak{v} \oplus \mathfrak{z}$ (`IsHType L`),
this module constructs the associated Damek–Ricci solvable Lie group $S = N \rtimes A$
(`PaperLib.Geometry.DamekRicci L`) on the global chart $\mathfrak{n} \times \mathbb{R}$:

1. **Group law, topology, and real-analytic Lie group structure**: multiplication
   $(n, t)(n', s) = ((\pi_{\mathfrak{v}} n + e^{t/2}\pi_{\mathfrak{v}} n') +
   (\pi_{\mathfrak{z}} n + e^t \pi_{\mathfrak{z}} n' + \tfrac{1}{2} e^{t/2}
   [\pi_{\mathfrak{v}} n, \pi_{\mathfrak{v}} n']), t + s)$, inversion, global diffeomorphism
   `toProdDiffeomorph`, contractibility, simple connectivity, and `LieGroup 𝓘(ℝ, L × ℝ) n`.
2. **Lie algebra and non-unimodularity**: exact differential `mulLeftLinearPart` of left
   translation, Lie bracket formula `bracket_apply` on $T_1 S \cong \mathfrak{n} \times \mathbb{R}$,
   homogeneous dimension $Q = m/2 + k > 0$, $\rho = Q/2 > 0$,
   $\mathrm{tr}(\mathrm{ad}_{(0,1)}) = Q$, and `not_isUnimodular`.
3. **Left-invariant Riemannian metric, completeness, and Haar/Riemannian volume**: extension of
   $\langle (n,\ell), (n',\ell') \rangle = \langle n, n' \rangle + \ell \ell'$ by left
   translation, transitivity of left-translation isometries `mulLeftIsom`, geodesic completeness,
   and exact coordinate volume formulas `lintegral_riemannianVolume`,
   `riemannianVolume_eq_map_withDensity`, and `integral_riemannianVolume` with density $e^{-Q t}$.

## Main definitions

* `PaperLib.Geometry.DamekRicci`, `PaperLib.Geometry.DamekRicci.toProd`,
  `PaperLib.Geometry.DamekRicci.toProdDiffeomorph`, `PaperLib.Geometry.DamekRicci.instGroup`,
  `PaperLib.Geometry.DamekRicci.instLieGroup`,
  `PaperLib.Geometry.DamekRicci.instSimplyConnectedSpace`.
* `PaperLib.Geometry.DamekRicci.mulLeftLinearPart`, `PaperLib.Geometry.DamekRicci.ofProd`,
  `PaperLib.Geometry.DamekRicci.homogeneousDim`, `PaperLib.Geometry.DamekRicci.rho`.
* `PaperLib.Geometry.DamekRicci.prodBilin`, `PaperLib.Geometry.DamekRicci.leftInvariantMetric`,
  `PaperLib.Geometry.DamekRicci.instIsRiemannianManifold`,
  `PaperLib.Geometry.DamekRicci.instCompleteSpace`, `PaperLib.Geometry.DamekRicci.mulLeftIsom`,
  `PaperLib.Geometry.DamekRicci.isPretransitive_isom`.

## Main results

* `PaperLib.Geometry.DamekRicci.bracket_apply`, `PaperLib.Geometry.DamekRicci.trace_ad_reeb`,
  `PaperLib.Geometry.DamekRicci.not_isUnimodular`.
* `PaperLib.Geometry.DamekRicci.measurePreserving_mulLeftIsom`,
  `PaperLib.Geometry.DamekRicci.lintegral_riemannianVolume`,
  `PaperLib.Geometry.DamekRicci.riemannianVolume_eq_map_withDensity`,
  `PaperLib.Geometry.DamekRicci.integral_riemannianVolume`.

## References

* E. Damek, *The geometry of a semi-direct extension of a Heisenberg type nilpotent group*,
  Colloq. Math. 53 (1987), 255–268, DOI `10.4064/cm-53-2-255-268`.
* E. Damek, F. Ricci, *Harmonic analysis on solvable extensions of H-type groups*,
  J. Geom. Anal. 2 (1992), 213–248, DOI `10.1007/bf02921294`.
* J. Berndt, F. Tricerri, L. Vanhecke, *Generalized Heisenberg Groups and Damek–Ricci Harmonic
  Spaces*, Lecture Notes in Mathematics 1598, Springer, Berlin, 1995,
  DOI `10.1007/bfb0076902`.
-/

public section

open Bundle Function LieAlgebra Manifold MeasureTheory Metric PaperLib.LieAlgebra Set TauCeti
  VectorField
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.Geometry

/-- The **Damek–Ricci space** $S = N \rtimes A$ modeled on $\mathfrak{n} \times \mathbb{R}$, with
horizontal coordinate `horiz : L` and logarithmic dilation coordinate `vert : ℝ` ($a_t = e^t$). -/
structure DamekRicci (L : Type*) : Type _ where
  /-- Construct a point of `DamekRicci L` from `(horiz, vert) : L × ℝ`. -/
  mk ::
  /-- Horizontal nilpotent coordinate $n \in \mathfrak{n}$. -/
  horiz : L
  /-- Vertical logarithmic coordinate $t \in \mathbb{R}$. -/
  vert : ℝ

namespace DamekRicci

/-! ### 1. Coordinates, Topology, and Global Chart Structure -/

section BasicCoords

@[ext]
theorem ext {L : Type*} {p q : DamekRicci L} (h₁ : p.horiz = q.horiz) (h₂ : p.vert = q.vert) :
    p = q := by
  cases p; cases q; cases h₁; cases h₂; rfl

/-- Global coordinate equivalence `DamekRicci L ≃ L × ℝ`. -/
@[expose] def toProd (L : Type*) : DamekRicci L ≃ L × ℝ where
  toFun p := (p.horiz, p.vert)
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem horiz_mk {L : Type*} (n : L) (t : ℝ) : (mk n t).horiz = n := rfl

@[simp]
theorem vert_mk {L : Type*} (n : L) (t : ℝ) : (mk n t).vert = t := rfl

theorem horiz_def {L : Type*} (p : DamekRicci L) : p.horiz = (toProd L p).1 := rfl

theorem vert_def {L : Type*} (p : DamekRicci L) : p.vert = (toProd L p).2 := rfl

@[simp]
theorem toProd_mk {L : Type*} (n : L) (t : ℝ) : toProd L (mk n t) = (n, t) := rfl

theorem toProd_symm_apply {L : Type*} (z : L × ℝ) : (toProd L).symm z = mk z.1 z.2 := rfl

@[simp]
theorem horiz_toProd_symm {L : Type*} (z : L × ℝ) : ((toProd L).symm z).horiz = z.1 := rfl

@[simp]
theorem vert_toProd_symm {L : Type*} (z : L × ℝ) : ((toProd L).symm z).vert = z.2 := rfl

end BasicCoords

section NormedCoordinates

variable (L : Type*) [PaperLib.NormedLieRing L]

/-- Identity element $1 = (0, 0)$ of `DamekRicci L`. -/
instance instOne : One (DamekRicci L) := ⟨mk 0 0⟩

theorem one_def : (1 : DamekRicci L) = mk 0 0 := rfl

@[simp]
theorem horiz_one : (1 : DamekRicci L).horiz = 0 := rfl

@[simp]
theorem vert_one : (1 : DamekRicci L).vert = 0 := rfl

@[simp]
theorem toProd_one : toProd L (1 : DamekRicci L) = 0 := rfl

/-- Induced topology on `DamekRicci L` making `toProd L` a homeomorphism. -/
instance instTopologicalSpace : TopologicalSpace (DamekRicci L) :=
  TopologicalSpace.induced (toProd L) inferInstance

/-- Global coordinate homeomorphism `DamekRicci L ≃ₜ L × ℝ`. -/
@[expose] def toProdHomeomorph : DamekRicci L ≃ₜ L × ℝ where
  toEquiv := toProd L
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
theorem coe_toProdHomeomorph : (toProdHomeomorph L : DamekRicci L → L × ℝ) = toProd L := rfl

@[simp]
theorem coe_toProdHomeomorph_symm :
    ((toProdHomeomorph L).symm : L × ℝ → DamekRicci L) = (toProd L).symm := rfl

instance instT3Space : T3Space (DamekRicci L) := (toProdHomeomorph L).symm.t3Space

/-- Borel measurable space on `DamekRicci L`. -/
instance instMeasurableSpace : MeasurableSpace (DamekRicci L) := borel (DamekRicci L)

instance instBorelSpace : BorelSpace (DamekRicci L) := ⟨rfl⟩

/-- Global chart structure on `DamekRicci L` with unique chart `toProdHomeomorph L`. -/
instance instChartedSpace : ChartedSpace (L × ℝ) (DamekRicci L) where
  atlas := {(toProdHomeomorph L).toOpenPartialHomeomorph}
  chartAt _ := (toProdHomeomorph L).toOpenPartialHomeomorph
  mem_chart_source _ := trivial
  chart_mem_atlas _ := Set.mem_singleton _

variable [InnerProductLieAlgebra ℝ L]

/-- The **homogeneous dimension** $Q = m/2 + k$ of `DamekRicci L`. -/
def homogeneousDim : ℝ := (dimV L : ℝ) / 2 + dimZ L

theorem homogeneousDim_def : homogeneousDim L = (dimV L : ℝ) / 2 + dimZ L := by
  unfold homogeneousDim; rfl

/-- Half the homogeneous dimension, $\rho = Q / 2$. -/
def rho : ℝ := homogeneousDim L / 2

theorem rho_def : rho L = homogeneousDim L / 2 := by
  unfold rho; rfl

/-- Euclidean product bilinear form $\langle (n,\ell), (n',\ell') \rangle =
\langle n, n' \rangle + \ell \ell'$ on `L × ℝ`. -/
def prodBilin : (L × ℝ) →L[ℝ] (L × ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v : L × ℝ ↦ ⟪u.1, v.1⟫ + u.2 * v.2)
      (fun u w v ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
      (fun c u v ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]; ring)
      (fun u v w ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
      (fun c u v ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul]; ring))
    2 fun u v ↦ by
      dsimp only [LinearMap.mk₂_apply]
      have h1 : ‖⟪u.1, v.1⟫‖ ≤ ‖u‖ * ‖v‖ :=
        (norm_inner_le_norm u.1 v.1).trans
          (mul_le_mul (le_max_left ‖u.1‖ ‖u.2‖) (le_max_left ‖v.1‖ ‖v.2‖)
            (norm_nonneg _) (norm_nonneg _))
      have h2 : ‖u.2 * v.2‖ ≤ ‖u‖ * ‖v‖ := by
        rw [norm_mul]
        exact mul_le_mul (le_max_right ‖u.1‖ ‖u.2‖) (le_max_right ‖v.1‖ ‖v.2‖)
          (norm_nonneg _) (norm_nonneg _)
      calc ‖⟪u.1, v.1⟫ + u.2 * v.2‖
          ≤ ‖⟪u.1, v.1⟫‖ + ‖u.2 * v.2‖ := norm_add_le _ _
        _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add h1 h2
        _ = 2 * ‖u‖ * ‖v‖ := by ring

@[simp]
theorem prodBilin_apply (u v : L × ℝ) :
    prodBilin L u v = ⟪u.1, v.1⟫ + u.2 * v.2 := by
  unfold prodBilin; rfl

instance instContractibleSpace : ContractibleSpace (DamekRicci L) := by
  refine (contractible_iff_id_nullhomotopic (DamekRicci L)).mpr ⟨1, ⟨{
    toFun := fun p ↦ mk ((1 - (p.1 : ℝ)) • p.2.horiz) ((1 - (p.1 : ℝ)) * p.2.vert)
    continuous_toFun := by
      rw [continuous_induced_rng]
      have ht : Continuous (fun p : unitInterval × DamekRicci L ↦ 1 - (p.1 : ℝ)) :=
        continuous_const.sub (continuous_subtype_val.comp continuous_fst)
      have hh : Continuous (fun p : unitInterval × DamekRicci L ↦ p.2.horiz) :=
        continuous_fst.comp ((toProdHomeomorph L).continuous.comp continuous_snd)
      have hv : Continuous (fun p : unitInterval × DamekRicci L ↦ p.2.vert) :=
        continuous_snd.comp ((toProdHomeomorph L).continuous.comp continuous_snd)
      exact (ht.smul hh).prodMk (ht.mul hv)
    map_zero_left := fun p ↦ by ext <;> simp
    map_one_left := fun p ↦ by ext <;> simp }⟩⟩

instance instSimplyConnectedSpace : SimplyConnectedSpace (DamekRicci L) :=
  SimplyConnectedSpace.ofContractible (DamekRicci L)

/-- `DamekRicci L` is a manifold of every smoothness `n : ℕ∞ω` (in particular real-analytic `ω`
and smooth `∞`). -/
instance instIsManifold (n : ℕ∞ω) : IsManifold 𝓘(ℝ, L × ℝ) n (DamekRicci L) where
  compatible := by
    intro e₁ e₂ he₁ he₂
    rw [Set.mem_singleton_iff.mp he₁, Set.mem_singleton_iff.mp he₂]
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨?_, ?_⟩ <;>
      exact (contDiffOn_id : ContDiffOn ℝ n (fun x : L × ℝ ↦ x) _).congr fun _ _ ↦ rfl

/-- Global smooth diffeomorphism `DamekRicci L ≃ₘ⟮𝓘(ℝ, L × ℝ), 𝓘(ℝ, L × ℝ)⟯ (L × ℝ)`. -/
def toProdDiffeomorph : DamekRicci L ≃ₘ⟮𝓘(ℝ, L × ℝ), 𝓘(ℝ, L × ℝ)⟯ (L × ℝ) where
  toEquiv := toProd L
  contMDiff_toFun x := by
    rw [contMDiffAt_iff]
    refine ⟨(toProdHomeomorph L).continuous.continuousAt, ?_⟩
    exact contDiffWithinAt_id.congr (fun _ _ ↦ rfl) rfl
  contMDiff_invFun y := by
    rw [contMDiffAt_iff]
    refine ⟨(toProdHomeomorph L).symm.continuous.continuousAt, ?_⟩
    exact contDiffWithinAt_id.congr (fun _ _ ↦ rfl) rfl

@[simp]
theorem coe_toProdDiffeomorph :
    (toProdDiffeomorph L : DamekRicci L → L × ℝ) = toProd L := by
  unfold toProdDiffeomorph; rfl

@[simp]
theorem coe_toProdDiffeomorph_symm :
    ((toProdDiffeomorph L).symm : L × ℝ → DamekRicci L) = (toProd L).symm := by
  unfold toProdDiffeomorph; rfl

theorem mfderiv_toProdDiffeomorph (y : DamekRicci L) :
    mfderiv 𝓘(ℝ, L × ℝ) 𝓘(ℝ, L × ℝ) (toProdDiffeomorph L) y =
      (tangentSpaceCastModel 𝓘(ℝ, L × ℝ) y).toContinuousLinearMap := by
  have h : HasMFDerivAt 𝓘(ℝ, L × ℝ) 𝓘(ℝ, L × ℝ) (toProdDiffeomorph L) y
      (tangentSpaceCastModel 𝓘(ℝ, L × ℝ) y).toContinuousLinearMap :=
    ⟨(toProdDiffeomorph L).continuous.continuousAt,
      (hasFDerivAt_id (toProd L y)).hasFDerivWithinAt⟩
  exact h.mfderiv

/-- Canonical continuous linear equivalence identifying `L × ℝ` with
`TangentSpace 𝓘(ℝ, L × ℝ) 1`. -/
@[expose] def ofProd : (L × ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) :=
  (tangentSpaceCastModel 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)).symm

theorem ofProd_symm_apply (w : L × ℝ) : (ofProd L).symm (ofProd L w) = w :=
  (ofProd L).symm_apply_apply w

theorem ofProd_symm_eq (v : TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)) :
    (ofProd L).symm v = tangentSpaceCastModel 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) v := rfl

variable {L}

@[simp]
theorem tangentSpaceCastModel_ofProd (u : L × ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) (ofProd L u) = u := rfl

end NormedCoordinates

section FiniteDimSplit

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

instance instSecondCountableTopology : SecondCountableTopology (DamekRicci L) :=
  (toProdHomeomorph L).secondCountableTopology

instance instLindelofSpace : LindelofSpace (DamekRicci L) := inferInstance

instance instSigmaCompactSpace : SigmaCompactSpace (DamekRicci L) := by
  refine ⟨?_⟩
  rw [← (toProdHomeomorph L).symm.surjective.range_eq, ← Set.image_univ]
  exact isSigmaCompact_univ.image (toProdHomeomorph L).symm.continuous

/-- Dimension of the model space `L × ℝ` is $m + k + 1$. -/
theorem finrank_model : Module.finrank ℝ (L × ℝ) = dimV L + dimZ L + 1 := by
  rw [Module.finrank_prod, finrank_eq_dimV_add_dimZ, Module.finrank_self]

/-- Horizontal $\mathfrak{v}$-component $\pi_{\mathfrak{v}}(n)$ of $p = (n, t) \in S$. -/
def vCoord (p : DamekRicci L) : L := vPart p.horiz

/-- Central $\mathfrak{z}$-component $\pi_{\mathfrak{z}}(n)$ of $p = (n, t) \in S$. -/
def zCoord (p : DamekRicci L) : L := zPart p.horiz

theorem vCoord_def (p : DamekRicci L) : p.vCoord = vPart p.horiz := by
  unfold vCoord; rfl

theorem zCoord_def (p : DamekRicci L) : p.zCoord = zPart p.horiz := by
  unfold zCoord; rfl

@[simp]
theorem vCoord_mk (n : L) (t : ℝ) : (mk n t).vCoord = vPart n := by
  unfold vCoord; rfl

@[simp]
theorem zCoord_mk (n : L) (t : ℝ) : (mk n t).zCoord = zPart n := by
  unfold zCoord; rfl

@[simp]
theorem vCoord_one : (1 : DamekRicci L).vCoord = 0 := map_zero vPart

@[simp]
theorem zCoord_one : (1 : DamekRicci L).zCoord = 0 := map_zero zPart

theorem vCoord_mem_vSubmodule (p : DamekRicci L) : p.vCoord ∈ vSubmodule L :=
  vPart_mem_vSubmodule p.horiz

theorem zCoord_mem_centerSubmodule (p : DamekRicci L) : p.zCoord ∈ centerSubmodule L :=
  zPart_mem_centerSubmodule p.horiz

theorem vCoord_add_zCoord (p : DamekRicci L) : p.vCoord + p.zCoord = p.horiz :=
  vPart_add_zPart p.horiz

/-- Linear part of left multiplication $L_p$ in `L × ℝ` coordinates:
$d(L_p)(u, \tau) = (e^{t/2}\pi_{\mathfrak{v}} u + e^t\pi_{\mathfrak{z}} u +
\tfrac{1}{2} e^{t/2}[\pi_{\mathfrak{v}} n, \pi_{\mathfrak{v}} u], \tau)$. -/
def mulLeftLinearPart (p : DamekRicci L) : (L × ℝ) →L[ℝ] (L × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        (Real.exp (p.vert / 2) • vPart u.1 + Real.exp p.vert • zPart u.1 +
          (Real.exp (p.vert / 2) / 2) • ⁅vPart p.horiz, vPart u.1⁆, u.2)
      map_add' := fun u w ↦ by
        ext
        · simp only [Prod.fst_add, map_add, smul_add, lie_add]; abel
        · rfl
      map_smul' := fun c u ↦ by
        ext
        · simp only [Prod.smul_fst, map_smul, RingHom.id_apply, lie_smul]
          module
        · rfl }

@[simp]
theorem mulLeftLinearPart_apply (p : DamekRicci L) (u : L × ℝ) :
    mulLeftLinearPart p u =
      (Real.exp (p.vert / 2) • vPart u.1 + Real.exp p.vert • zPart u.1 +
        (Real.exp (p.vert / 2) / 2) • ⁅vPart p.horiz, vPart u.1⁆, u.2) := by
  unfold mulLeftLinearPart; rfl

end FiniteDimSplit

/-! ### 2. Group Law and Real-Analytic Lie Group Structure -/

section GroupAndLieGroup

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- Multiplication on `DamekRicci L`:
$(n, t) \cdot (n', s) = ((\pi_{\mathfrak{v}} n + e^{t/2}\pi_{\mathfrak{v}} n') +
(\pi_{\mathfrak{z}} n + e^t\pi_{\mathfrak{z}} n' +
\tfrac{1}{2}e^{t/2}[\pi_{\mathfrak{v}} n, \pi_{\mathfrak{v}} n']), t + s)$. -/
instance instMul : Mul (DamekRicci L) where
  mul p q := mk
    ((p.vCoord + Real.exp (p.vert / 2) • q.vCoord) +
      (p.zCoord + Real.exp p.vert • q.zCoord +
        (Real.exp (p.vert / 2) / 2) • ⁅p.vCoord, q.vCoord⁆))
    (p.vert + q.vert)

/-- Inversion on `DamekRicci L`:
$(n, t)^{-1} = (-e^{-t/2}\pi_{\mathfrak{v}} n - e^{-t}\pi_{\mathfrak{z}} n, -t)$. -/
instance instInv : Inv (DamekRicci L) where
  inv p := mk
    (-Real.exp (-p.vert / 2) • vPart p.horiz - Real.exp (-p.vert) • zPart p.horiz)
    (-p.vert)

@[simp]
theorem horiz_mul (p q : DamekRicci L) :
    (p * q).horiz =
      (p.vCoord + Real.exp (p.vert / 2) • q.vCoord) +
        (p.zCoord + Real.exp p.vert • q.zCoord +
          (Real.exp (p.vert / 2) / 2) • ⁅p.vCoord, q.vCoord⁆) := rfl

@[simp]
theorem vert_mul (p q : DamekRicci L) : (p * q).vert = p.vert + q.vert := rfl

@[simp]
theorem horiz_inv (p : DamekRicci L) :
    p⁻¹.horiz = -Real.exp (-p.vert / 2) • vPart p.horiz - Real.exp (-p.vert) • zPart p.horiz := rfl

@[simp]
theorem vert_inv (p : DamekRicci L) : p⁻¹.vert = -p.vert := rfl

@[simp]
theorem vCoord_inv (p : DamekRicci L) :
    p⁻¹.vCoord = -Real.exp (-p.vert / 2) • p.vCoord := by
  rw [vCoord_def, horiz_inv, map_sub, map_smul, map_smul, vPart_vPart, vPart_zPart, smul_zero,
    sub_zero, vCoord_def]

@[simp]
theorem zCoord_inv (p : DamekRicci L) :
    p⁻¹.zCoord = -Real.exp (-p.vert) • p.zCoord := by
  rw [zCoord_def, horiz_inv, map_sub, map_smul, map_smul, zPart_vPart, zPart_zPart, smul_zero,
    zero_sub, neg_smul, zCoord_def]

variable [IsHType L]

@[simp]
theorem vCoord_mul (p q : DamekRicci L) :
    (p * q).vCoord = p.vCoord + Real.exp (p.vert / 2) • q.vCoord := by
  have hv : p.vCoord + Real.exp (p.vert / 2) • q.vCoord ∈ vSubmodule L :=
    Submodule.add_mem _ (vCoord_mem_vSubmodule p) (Submodule.smul_mem _ _ (vCoord_mem_vSubmodule q))
  have hz : p.zCoord + Real.exp p.vert • q.zCoord +
      (Real.exp (p.vert / 2) / 2) • ⁅p.vCoord, q.vCoord⁆ ∈ centerSubmodule L :=
    Submodule.add_mem _
      (Submodule.add_mem _ (zCoord_mem_centerSubmodule p)
        (Submodule.smul_mem _ _ (zCoord_mem_centerSubmodule q)))
      (Submodule.smul_mem _ _ (bracket_mem_centerSubmodule _ _))
  rw [vCoord_def, horiz_mul, map_add, vPart_of_mem_vSubmodule hv,
    vPart_of_mem_centerSubmodule hz, add_zero]

@[simp]
theorem zCoord_mul (p q : DamekRicci L) :
    (p * q).zCoord = p.zCoord + Real.exp p.vert • q.zCoord +
      (Real.exp (p.vert / 2) / 2) • ⁅p.vCoord, q.vCoord⁆ := by
  have hv : p.vCoord + Real.exp (p.vert / 2) • q.vCoord ∈ vSubmodule L :=
    Submodule.add_mem _ (vCoord_mem_vSubmodule p) (Submodule.smul_mem _ _ (vCoord_mem_vSubmodule q))
  have hz : p.zCoord + Real.exp p.vert • q.zCoord +
      (Real.exp (p.vert / 2) / 2) • ⁅p.vCoord, q.vCoord⁆ ∈ centerSubmodule L :=
    Submodule.add_mem _
      (Submodule.add_mem _ (zCoord_mem_centerSubmodule p)
        (Submodule.smul_mem _ _ (zCoord_mem_centerSubmodule q)))
      (Submodule.smul_mem _ _ (bracket_mem_centerSubmodule _ _))
  rw [zCoord_def, horiz_mul, map_add, zPart_of_mem_vSubmodule hv,
    zPart_of_mem_centerSubmodule hz, zero_add]

/-- Solvable group structure $S = N \rtimes A$ on `DamekRicci L`. -/
instance instGroup : Group (DamekRicci L) where
  mul_assoc p q r := by
    ext
    · rw [horiz_mul, vCoord_mul, zCoord_mul, horiz_mul, vCoord_mul, zCoord_mul]
      have he1 : Real.exp ((p.vert + q.vert) / 2) =
          Real.exp (p.vert / 2) * Real.exp (q.vert / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (p.vert + q.vert) = Real.exp p.vert * Real.exp q.vert :=
        Real.exp_add p.vert q.vert
      have he3 : Real.exp (p.vert / 2) * Real.exp (p.vert / 2) = Real.exp p.vert := by
        rw [← Real.exp_add]; congr 1; ring
      rw [vert_mul, he1, he2]
      simp only [add_lie, lie_add, smul_lie, lie_smul, smul_add]
      have hmid : (Real.exp (p.vert / 2) * Real.exp (q.vert / 2) / 2) •
          (Real.exp (p.vert / 2) • ⁅q.vCoord, r.vCoord⁆) =
          (Real.exp p.vert * (Real.exp (q.vert / 2) / 2)) • ⁅q.vCoord, r.vCoord⁆ := by
        rw [smul_smul]; congr 1
        calc Real.exp (p.vert / 2) * Real.exp (q.vert / 2) / 2 * Real.exp (p.vert / 2)
            = (Real.exp (p.vert / 2) * Real.exp (p.vert / 2)) * (Real.exp (q.vert / 2) / 2) := by
              ring
          _ = Real.exp p.vert * (Real.exp (q.vert / 2) / 2) := by rw [he3]
      rw [hmid]
      module
    · exact add_assoc p.vert q.vert r.vert
  one_mul p := by
    ext
    · simp only [horiz_mul, vCoord_one, zCoord_one, vert_one, zero_div, Real.exp_zero, one_smul,
        zero_add, zero_lie, smul_zero, add_zero]
      exact p.vCoord_add_zCoord
    · exact zero_add p.vert
  mul_one p := by
    ext
    · simp only [horiz_mul, vCoord_one, zCoord_one, smul_zero, add_zero, lie_zero]
      exact p.vCoord_add_zCoord
    · exact add_zero p.vert
  inv_mul_cancel p := by
    ext
    · rw [horiz_mul, vCoord_inv, zCoord_inv, vert_inv]
      simp only [neg_smul, neg_lie, smul_lie, lie_self, smul_zero, neg_zero, add_zero,
        neg_add_cancel, horiz_one]
    · exact neg_add_cancel p.vert

/-- Real-analytic (and $C^n$ for all $n : \mathbb{N}\infty\omega$) Lie group structure on
`DamekRicci L`. -/
instance instLieGroup {n : ℕ∞ω} : LieGroup 𝓘(ℝ, L × ℝ) n (DamekRicci L) where
  contMDiff_mul := by
    let f : (L × ℝ) × (L × ℝ) → L × ℝ := fun pq ↦
      ((vPart pq.1.1 + Real.exp (pq.1.2 / 2) • vPart pq.2.1) +
        (zPart pq.1.1 + Real.exp pq.1.2 • zPart pq.2.1 +
          (Real.exp (pq.1.2 / 2) / 2) • ⁅vPart pq.1.1, vPart pq.2.1⁆),
        pq.1.2 + pq.2.2)
    have hf : ContDiff ℝ n f := by
      have hv1 : ContDiff ℝ n (fun pq : (L × ℝ) × (L × ℝ) ↦ vPart pq.1.1) :=
        vPart.contDiff.comp (contDiff_fst.comp contDiff_fst)
      have hv2 : ContDiff ℝ n (fun pq : (L × ℝ) × (L × ℝ) ↦ vPart pq.2.1) :=
        vPart.contDiff.comp (contDiff_fst.comp contDiff_snd)
      have hz1 : ContDiff ℝ n (fun pq : (L × ℝ) × (L × ℝ) ↦ zPart pq.1.1) :=
        zPart.contDiff.comp (contDiff_fst.comp contDiff_fst)
      have hz2 : ContDiff ℝ n (fun pq : (L × ℝ) × (L × ℝ) ↦ zPart pq.2.1) :=
        zPart.contDiff.comp (contDiff_fst.comp contDiff_snd)
      have ht1 : ContDiff ℝ n (fun pq : (L × ℝ) × (L × ℝ) ↦ pq.1.2) :=
        contDiff_snd.comp contDiff_fst
      have ht2 : ContDiff ℝ n (fun pq : (L × ℝ) × (L × ℝ) ↦ pq.2.2) :=
        contDiff_snd.comp contDiff_snd
      have he_half : ContDiff ℝ n (fun pq : (L × ℝ) × (L × ℝ) ↦ Real.exp (pq.1.2 / 2)) :=
        Real.contDiff_exp.comp (ht1.div_const 2)
      have he_full : ContDiff ℝ n (fun pq : (L × ℝ) × (L × ℝ) ↦ Real.exp pq.1.2) :=
        Real.contDiff_exp.comp ht1
      have hbr : ContDiff ℝ n (fun pq : (L × ℝ) × (L × ℝ) ↦ ⁅vPart pq.1.1, vPart pq.2.1⁆) := by
        simpa only [Function.comp_apply, LieAlgebra.lieBracketBilin_apply] using
          (LieAlgebra.lieBracketBilin.contDiff.comp hv1).clm_apply hv2
      exact (((hv1.add (he_half.smul hv2)).add
        ((hz1.add (he_full.smul hz2)).add ((he_half.div_const 2).smul hbr))).prodMk
        (ht1.add ht2))
    rw [contMDiff_iff]
    refine ⟨?_, fun _ _ ↦ hf.contDiffOn.congr fun _ _ ↦ rfl⟩
    have hcont : Continuous (fun pq : DamekRicci L × DamekRicci L ↦
        (toProdHomeomorph L).symm (f (toProdHomeomorph L pq.1, toProdHomeomorph L pq.2))) :=
      (toProdHomeomorph L).symm.continuous.comp
        (hf.continuous.comp
          (((toProdHomeomorph L).continuous.comp continuous_fst).prodMk
            ((toProdHomeomorph L).continuous.comp continuous_snd)))
    exact hcont.congr fun _ ↦ rfl
  contMDiff_inv := by
    let g : L × ℝ → L × ℝ := fun p ↦
      (-Real.exp (-p.2 / 2) • vPart p.1 - Real.exp (-p.2) • zPart p.1, -p.2)
    have hg : ContDiff ℝ n g := by
      have hv : ContDiff ℝ n (fun p : L × ℝ ↦ vPart p.1) := vPart.contDiff.comp contDiff_fst
      have hz : ContDiff ℝ n (fun p : L × ℝ ↦ zPart p.1) := zPart.contDiff.comp contDiff_fst
      have ht : ContDiff ℝ n (fun p : L × ℝ ↦ p.2) := contDiff_snd
      exact (((((Real.contDiff_exp.comp (ht.neg.div_const 2)).neg).smul hv).sub
        ((Real.contDiff_exp.comp ht.neg).smul hz)).prodMk ht.neg)
    rw [contMDiff_iff]
    refine ⟨?_, fun _ _ ↦ hg.contDiffOn.congr fun _ _ ↦ rfl⟩
    have hcont : Continuous (fun p : DamekRicci L ↦
        (toProdHomeomorph L).symm (g (toProdHomeomorph L p))) :=
      (toProdHomeomorph L).symm.continuous.comp (hg.continuous.comp (toProdHomeomorph L).continuous)
    exact hcont.congr fun _ ↦ rfl

end GroupAndLieGroup

/-! ### 3. Differential of Left Translation, Lie Bracket, and Non-Unimodularity -/

section LieAlgebraAndUnimodularity

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L] [IsHType L]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

omit [IsHType L] in
/-- In `L × ℝ` coordinates, left multiplication by `p` is the affine map
$q \mapsto d(L_p)(q) + (n, t)$. -/
theorem toProd_mul_eq_affine (p : DamekRicci L) (z : L × ℝ) :
    toProd L (p * (toProd L).symm z) = mulLeftLinearPart p z + toProd L p := by
  ext
  · simp only [toProd, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, horiz_mul, vCoord_def, zCoord_def,
      mulLeftLinearPart_apply, Prod.fst_add]
    conv_rhs => rw [eq_vPart_add_zPart p.horiz]
    simp only [map_add, vPart_vPart, vPart_zPart, add_zero]
    abel
  · simp only [toProd, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, vert_mul, mulLeftLinearPart_apply,
      Prod.snd_add, add_comm p.vert z.2]

/-- Exact differential of left translation $L_p$ at every point $q \in S$:
$d(L_p)_q(u, \tau) = \mathrm{mulLeftLinearPart}(p)(u, \tau)$. -/
theorem mfderiv_mul_left_apply (p q : DamekRicci L) (v : TangentSpace 𝓘(ℝ, L × ℝ) q) :
    tangentSpaceCastModel 𝓘(ℝ, L × ℝ) (p * q) (mfderiv 𝓘(ℝ, L × ℝ) 𝓘(ℝ, L × ℝ) (p * ·) q v) =
      mulLeftLinearPart p (tangentSpaceCastModel 𝓘(ℝ, L × ℝ) q v) := by
  have haff : HasFDerivAt (fun z : L × ℝ ↦ mulLeftLinearPart p z + toProd L p)
      (mulLeftLinearPart p) (toProd L q) :=
    (mulLeftLinearPart p).hasFDerivAt.add_const (toProd L p)
  have hcmul : ContMDiff 𝓘(ℝ, L × ℝ) 𝓘(ℝ, L × ℝ) ∞ (p * ·) :=
    contMDiff_const.mul contMDiff_id
  have hmf : HasMFDerivAt 𝓘(ℝ, L × ℝ) 𝓘(ℝ, L × ℝ) (p * ·) q
      ((mulLeftLinearPart p).comp
        (tangentSpaceCastModel 𝓘(ℝ, L × ℝ) q).toContinuousLinearMap) := by
    refine ⟨hcmul.continuous.continuousAt, ?_⟩
    exact (haff.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ toProd_mul_eq_affine p z)).hasFDerivWithinAt
  change mfderiv 𝓘(ℝ, L × ℝ) 𝓘(ℝ, L × ℝ) (p * ·) q v = _
  rw [hmf.mfderiv]
  rfl

/-- Coordinate representation of any left-invariant vector field on `DamekRicci L`. -/
@[simp]
theorem tangentSpaceCastModel_mulInvariantVectorField
    (a : TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)) (y : DamekRicci L) :
    tangentSpaceCastModel 𝓘(ℝ, L × ℝ) y (mulInvariantVectorField a y) =
      mulLeftLinearPart y (tangentSpaceCastModel 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) a) := by
  have h := mfderiv_mul_left_apply y (1 : DamekRicci L) a
  change mfderiv 𝓘(ℝ, L × ℝ) 𝓘(ℝ, L × ℝ) (y * ·) (1 : DamekRicci L) a = _ at h
  exact h

omit [IsHType L] in
private lemma hasFDerivAt_mulLeftLinearPart_zero (v : L × ℝ) :
    HasFDerivAt (fun z : L × ℝ ↦ mulLeftLinearPart ((toProd L).symm z) v)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun u : L × ℝ ↦
             ((1 / 2 : ℝ) • ⁅vPart u.1, vPart v.1⁆ + (u.2 / 2) • vPart v.1 +
               u.2 • zPart v.1, (0 : ℝ))
           map_add' := fun a b ↦ by
             ext
             · dsimp; rw [map_add, add_lie, smul_add, add_div, add_smul, add_smul]; abel
             · simp
           map_smul' := fun (c : ℝ) (a : L × ℝ) ↦ by
             ext
             · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul, RingHom.id_apply,
                 smul_lie, mul_div_assoc]
               module
             · simp } : (L × ℝ) →ₗ[ℝ] (L × ℝ)))
      (0 : L × ℝ) := by
  let sL : (L × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ L ℝ
  have hsnd : HasFDerivAt (fun z : L × ℝ ↦ z.2) sL (0 : L × ℝ) := sL.hasFDerivAt
  have hf1 : HasFDerivAt (fun z : L × ℝ ↦ Real.exp ((1 / 2 : ℝ) * z.2))
      ((1 / 2 : ℝ) • sL) (0 : L × ℝ) := by
    have hlin : HasFDerivAt (fun z : L × ℝ ↦ (1 / 2 : ℝ) * z.2) ((1 / 2 : ℝ) • sL) 0 :=
      hsnd.const_mul (1 / 2 : ℝ)
    have hz0 : (1 / 2 : ℝ) * (0 : L × ℝ).2 = 0 := by simp
    have hexp := (hz0 ▸ Real.hasDerivAt_exp 0).comp_hasFDerivAt (0 : L × ℝ) hlin
    exact hexp.congr_fderiv (by rw [hz0, Real.exp_zero, one_smul])
  have hf1' : HasFDerivAt (fun z : L × ℝ ↦ Real.exp (z.2 / 2)) ((1 / 2 : ℝ) • sL) 0 :=
    hf1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      change Real.exp (z.2 / 2) = Real.exp ((1 / 2 : ℝ) * z.2); ring_nf)
  have hf2 : HasFDerivAt (fun z : L × ℝ ↦ Real.exp z.2) sL (0 : L × ℝ) := by
    have hz0 : (0 : L × ℝ).2 = 0 := rfl
    have hexp := (hz0 ▸ Real.hasDerivAt_exp 0).comp_hasFDerivAt (0 : L × ℝ) hsnd
    exact hexp.congr_fderiv (by rw [hz0, Real.exp_zero, one_smul])
  let Lbr : (L × ℝ) →L[ℝ] L :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z : L × ℝ ↦ ⁅vPart z.1, vPart v.1⁆
        map_add' := fun a b ↦ by simp only [Prod.fst_add, map_add, add_lie]
        map_smul' := fun c a ↦ by simp only [Prod.smul_fst, map_smul, RingHom.id_apply, smul_lie] }
  have hf3 : HasFDerivAt (fun z : L × ℝ ↦ ((1 / 2 : ℝ) * Real.exp (z.2 / 2)) • Lbr z)
      ((1 / 2 : ℝ) • Lbr) (0 : L × ℝ) := by
    have hmul := (hf1'.const_mul (1 / 2 : ℝ)).smul Lbr.hasFDerivAt
    have hz0 : (0 : L × ℝ).2 = 0 := rfl
    have hL0 : Lbr 0 = 0 := map_zero Lbr
    refine hmul.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    rw [add_apply, ContinuousLinearMap.smulRight_apply, hL0, smul_zero, add_zero, hz0, zero_div,
      Real.exp_zero, mul_one]
  have htot := ((hf1'.smul_const (vPart v.1)).add (hf2.smul_const (zPart v.1))).add hf3
  have hprod := htot.prodMk (hasFDerivAt_const v.2 (0 : L × ℝ))
  have hfun : (fun z : L × ℝ ↦ mulLeftLinearPart ((toProd L).symm z) v) =
      fun z : L × ℝ ↦
        (Real.exp (z.2 / 2) • vPart v.1 + Real.exp z.2 • zPart v.1 +
          ((1 / 2 : ℝ) * Real.exp (z.2 / 2)) • Lbr z, v.2) := by
    funext z
    ext
    · simp only [mulLeftLinearPart_apply, vert_toProd_symm, horiz_toProd_symm, Lbr,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [show Real.exp (z.2 / 2) / 2 = (1 / 2 : ℝ) * Real.exp (z.2 / 2) by ring]
    · rfl
  rw [hfun]
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  ext
  · change ((1 / 2 : ℝ) * u.2) • vPart v.1 + u.2 • zPart v.1 +
        (1 / 2 : ℝ) • ⁅vPart u.1, vPart v.1⁆ =
      (1 / 2 : ℝ) • ⁅vPart u.1, vPart v.1⁆ + (u.2 / 2) • vPart v.1 + u.2 • zPart v.1
    rw [show (1 / 2 : ℝ) * u.2 = u.2 / 2 by ring]
    abel
  · rfl

/-- **Lie bracket formula on $\mathfrak{s} = T_1 S \cong \mathfrak{n} \times \mathbb{R}$**:
$[(n_1, \ell_1), (n_2, \ell_2)] = ([\pi_{\mathfrak{v}} n_1, \pi_{\mathfrak{v}} n_2] +
\tfrac{1}{2}(\ell_1 \pi_{\mathfrak{v}} n_2 - \ell_2 \pi_{\mathfrak{v}} n_1) +
(\ell_1 \pi_{\mathfrak{z}} n_2 - \ell_2 \pi_{\mathfrak{z}} n_1), 0)$. -/
theorem bracket_apply (u v : L × ℝ) :
    (ofProd L).symm ⁅(ofProd L u : GroupLieAlgebra 𝓘(ℝ, L × ℝ) (DamekRicci L)),
        (ofProd L v : GroupLieAlgebra 𝓘(ℝ, L × ℝ) (DamekRicci L))⁆ =
      (⁅vPart u.1, vPart v.1⁆ + (1 / 2 : ℝ) • (u.2 • vPart v.1 - v.2 • vPart u.1) +
        (u.2 • zPart v.1 - v.2 • zPart u.1), 0) := by
  let V : Π x : DamekRicci L, TangentSpace 𝓘(ℝ, L × ℝ) x := mulInvariantVectorField (ofProd L u)
  let W : Π x : DamekRicci L, TangentSpace 𝓘(ℝ, L × ℝ) x := mulInvariantVectorField (ofProd L v)
  let Ucoord : L × ℝ → L × ℝ := fun z ↦ mulLeftLinearPart ((toProd L).symm z) u
  let Wcoord : L × ℝ → L × ℝ := fun z ↦ mulLeftLinearPart ((toProd L).symm z) v
  have hmf_ext : mfderiv 𝓘(ℝ, L × ℝ) 𝓘(ℝ, L × ℝ)
      (extChartAt 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)) (1 : DamekRicci L) =
      (tangentSpaceCastModel 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)).toContinuousLinearMap :=
    mfderiv_toProdDiffeomorph L (1 : DamekRicci L)
  have hmf_inv : ∀ z : L × ℝ, mfderivWithin 𝓘(ℝ, L × ℝ) 𝓘(ℝ, L × ℝ)
      (extChartAt 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)).symm (Set.range 𝓘(ℝ, L × ℝ)) z =
      (tangentSpaceCastModel 𝓘(ℝ, L × ℝ) ((toProd L).symm z)).symm.toContinuousLinearMap := by
    intro z
    rw [show Set.range 𝓘(ℝ, L × ℝ) = Set.univ by simp, mfderivWithin_univ]
    have hm : HasMFDerivAt 𝓘(ℝ, L × ℝ) 𝓘(ℝ, L × ℝ) (toProdDiffeomorph L).symm z
        (tangentSpaceCastModel 𝓘(ℝ, L × ℝ) ((toProd L).symm z)).symm.toContinuousLinearMap :=
      ⟨(toProdDiffeomorph L).symm.continuous.continuousAt, (hasFDerivAt_id z).hasFDerivWithinAt⟩
    exact hm.mfderiv
  have hpullV : mpullbackWithin 𝓘(ℝ, L × ℝ) 𝓘(ℝ, L × ℝ)
      (extChartAt 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)).symm V (Set.range 𝓘(ℝ, L × ℝ)) = Ucoord := by
    funext z
    rw [mpullbackWithin_apply, hmf_inv z]
    have hinv : ((tangentSpaceCastModel 𝓘(ℝ, L × ℝ) ((toProd L).symm z)).symm :
        (L × ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, L × ℝ) ((toProd L).symm z)).inverse =
        (tangentSpaceCastModel 𝓘(ℝ, L × ℝ) ((toProd L).symm z)).toContinuousLinearMap := by
      simp
    change ((tangentSpaceCastModel 𝓘(ℝ, L × ℝ) ((toProd L).symm z)).symm :
        (L × ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, L × ℝ) ((toProd L).symm z)).inverse
        (V ((toProd L).symm z)) = Ucoord z
    rw [hinv]
    exact tangentSpaceCastModel_mulInvariantVectorField (ofProd L u) ((toProd L).symm z)
  have hpullW : mpullbackWithin 𝓘(ℝ, L × ℝ) 𝓘(ℝ, L × ℝ)
      (extChartAt 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)).symm W (Set.range 𝓘(ℝ, L × ℝ)) = Wcoord := by
    funext z
    rw [mpullbackWithin_apply, hmf_inv z]
    have hinv : ((tangentSpaceCastModel 𝓘(ℝ, L × ℝ) ((toProd L).symm z)).symm :
        (L × ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, L × ℝ) ((toProd L).symm z)).inverse =
        (tangentSpaceCastModel 𝓘(ℝ, L × ℝ) ((toProd L).symm z)).toContinuousLinearMap := by
      simp
    change ((tangentSpaceCastModel 𝓘(ℝ, L × ℝ) ((toProd L).symm z)).symm :
        (L × ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, L × ℝ) ((toProd L).symm z)).inverse
        (W ((toProd L).symm z)) = Wcoord z
    rw [hinv]
    exact tangentSpaceCastModel_mulInvariantVectorField (ofProd L v) ((toProd L).symm z)
  rw [GroupLieAlgebra.bracket_def, ← mlieBracketWithin_univ, mlieBracketWithin_apply,
    hmf_ext, hpullV, hpullW]
  have hset : (extChartAt 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)).symm ⁻¹' Set.univ ∩
      Set.range 𝓘(ℝ, L × ℝ) = Set.univ := by simp
  have hx0 : extChartAt 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) (1 : DamekRicci L) = (0 : L × ℝ) := rfl
  have hinv1 : ((tangentSpaceCastModel 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) :
      TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) →L[ℝ] (L × ℝ))).inverse =
      (ofProd L).toContinuousLinearMap := by
    change ((tangentSpaceCastModel 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) :
      TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) →L[ℝ] (L × ℝ))).inverse =
      ((tangentSpaceCastModel 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)).symm :
        (L × ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L))
    simp
  rw [hset, hx0, lieBracketWithin_univ]
  change (ofProd L).symm (((tangentSpaceCastModel 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) :
      TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) →L[ℝ] (L × ℝ))).inverse
      (lieBracket ℝ Ucoord Wcoord 0)) = _
  rw [hinv1]
  change (ofProd L).symm (ofProd L (lieBracket ℝ Ucoord Wcoord 0)) = _
  rw [ofProd_symm_apply, lieBracket]
  have hU0 : Ucoord 0 = u := by
    change mulLeftLinearPart (1 : DamekRicci L) u = u
    ext
    · simp only [mulLeftLinearPart_apply, vert_one, zero_div, Real.exp_zero, one_smul, horiz_one,
        map_zero, zero_lie, smul_zero, add_zero, vPart_add_zPart]
    · rfl
  have hW0 : Wcoord 0 = v := by
    change mulLeftLinearPart (1 : DamekRicci L) v = v
    ext
    · simp only [mulLeftLinearPart_apply, vert_one, zero_div, Real.exp_zero, one_smul, horiz_one,
        map_zero, zero_lie, smul_zero, add_zero, vPart_add_zPart]
    · rfl
  rw [(hasFDerivAt_mulLeftLinearPart_zero v).fderiv,
    (hasFDerivAt_mulLeftLinearPart_zero u).fderiv, hU0, hW0]
  ext
  · simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Prod.fst_sub, ← lie_skew (vPart u.1) (vPart v.1), smul_neg]
    have hu2 : (u.2 / 2) • vPart v.1 = (1 / 2 : ℝ) • (u.2 • vPart v.1) := by
      rw [smul_smul]; congr 1; ring
    have hv2 : (v.2 / 2) • vPart u.1 = (1 / 2 : ℝ) • (v.2 • vPart u.1) := by
      rw [smul_smul]; congr 1; ring
    rw [hu2, hv2]
    module
  · simp

/-- Strict positivity of the homogeneous dimension $Q > 0$ when $\mathfrak{n}$ is nontrivial. -/
theorem homogeneousDim_pos [Nontrivial L] : 0 < homogeneousDim L := by
  rw [homogeneousDim_def]
  have hm : (0 : ℝ) ≤ dimV L := Nat.cast_nonneg _
  have hk : (1 : ℝ) ≤ dimZ L := by exact_mod_cast one_le_finrank_centerSubmodule (L := L)
  linarith [hm, hk]

/-- Strict positivity of $\rho = Q/2 > 0$ when $\mathfrak{n}$ is nontrivial. -/
theorem rho_pos [Nontrivial L] : 0 < rho L := by
  rw [rho_def]
  exact half_pos homogeneousDim_pos

private def vONB : OrthonormalBasis (Fin (dimV L)) ℝ (vSubmodule L) :=
  (stdOrthonormalBasis ℝ (vSubmodule L)).reindex
    (finCongr (rfl : Module.finrank ℝ (vSubmodule L) = dimV L))

private def zONB : OrthonormalBasis (Fin (dimZ L)) ℝ (centerSubmodule L) :=
  (stdOrthonormalBasis ℝ (centerSubmodule L)).reindex
    (finCongr (rfl : Module.finrank ℝ (centerSubmodule L) = dimZ L))

/-- Basis of $\mathfrak{s} = T_1 S$ adapted to $\mathfrak{v} \oplus \mathfrak{z} \oplus \mathbb{R}$.
-/
private def lieAlgBasis :
    Module.Basis ((Fin (dimV L) ⊕ Fin (dimZ L)) ⊕ Unit) ℝ
      (GroupLieAlgebra 𝓘(ℝ, L × ℝ) (DamekRicci L)) :=
  let bV : Module.Basis (Fin (dimV L)) ℝ (vSubmodule L) := (vONB (L := L)).toBasis
  let bZ : Module.Basis (Fin (dimZ L)) ℝ (centerSubmodule L) := (zONB (L := L)).toBasis
  let eSplit : (vSubmodule L × centerSubmodule L) ≃ₗ[ℝ] L :=
    { toFun := fun pq ↦ (pq.1 : L) + (pq.2 : L)
      invFun := fun x ↦ (⟨vPart x, vPart_mem_vSubmodule x⟩, ⟨zPart x, zPart_mem_centerSubmodule x⟩)
      left_inv := fun pq ↦ by
        ext <;> simp [vPart_of_mem_vSubmodule pq.1.2, vPart_of_mem_centerSubmodule pq.2.2,
          zPart_of_mem_vSubmodule pq.1.2, zPart_of_mem_centerSubmodule pq.2.2]
      right_inv := fun x ↦ vPart_add_zPart x
      map_add' := fun a b ↦ by dsimp; abel
      map_smul' := fun c a ↦ by dsimp; rw [smul_add] }
  let bL : Module.Basis (Fin (dimV L) ⊕ Fin (dimZ L)) ℝ L := (bV.prod bZ).map eSplit
  let bProd : Module.Basis ((Fin (dimV L) ⊕ Fin (dimZ L)) ⊕ Unit) ℝ (L × ℝ) :=
    bL.prod (Module.Basis.singleton Unit ℝ)
  bProd.map (ofProd L).toLinearEquiv

/-- Trace of $\mathrm{ad}_{(0, 1)}$ on $\mathfrak{s}$ equals the homogeneous dimension $Q$. -/
theorem trace_ad_reeb :
    LinearMap.trace ℝ (GroupLieAlgebra 𝓘(ℝ, L × ℝ) (DamekRicci L))
      (LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, L × ℝ) (DamekRicci L)) (ofProd L (0, 1))) =
      homogeneousDim L := by
  let b := lieAlgBasis (L := L)
  let A := LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, L × ℝ) (DamekRicci L)) (ofProd L (0, 1))
  rw [LinearMap.trace_eq_matrix_trace ℝ b A, Matrix.trace]
  have hdiag_v (i : Fin (dimV L)) :
      LinearMap.toMatrix b b A (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl i)) = 1 / 2 := by
    let x : vSubmodule L := vONB (L := L) i
    have hb_eq : b (Sum.inl (Sum.inl i)) = ofProd L ((x : L), 0) := by
      simp [b, x, lieAlgBasis, Module.Basis.map_apply, Module.Basis.prod_apply,
        OrthonormalBasis.coe_toBasis]
    have hA : A (b (Sum.inl (Sum.inl i))) = (1 / 2 : ℝ) • b (Sum.inl (Sum.inl i)) := by
      rw [hb_eq]
      apply (ofProd L).symm.injective
      change (ofProd L).symm ⁅ofProd L (0, 1), ofProd L ((x : L), 0)⁆ = _
      rw [bracket_apply, map_smul, ofProd_symm_apply]
      simp [vPart_of_mem_vSubmodule x.2, zPart_of_mem_vSubmodule x.2]
    rw [LinearMap.toMatrix_apply, hA, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_eq_same]
  have hdiag_z (j : Fin (dimZ L)) :
      LinearMap.toMatrix b b A (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inr j)) = 1 := by
    let z : centerSubmodule L := zONB (L := L) j
    have hb_eq : b (Sum.inl (Sum.inr j)) = ofProd L ((z : L), 0) := by
      simp [b, z, lieAlgBasis, Module.Basis.map_apply, Module.Basis.prod_apply,
        OrthonormalBasis.coe_toBasis]
    have hA : A (b (Sum.inl (Sum.inr j))) = b (Sum.inl (Sum.inr j)) := by
      rw [hb_eq]
      apply (ofProd L).symm.injective
      change (ofProd L).symm ⁅ofProd L (0, 1), ofProd L ((z : L), 0)⁆ = _
      rw [bracket_apply, ofProd_symm_apply]
      simp [vPart_of_mem_centerSubmodule z.2, zPart_of_mem_centerSubmodule z.2]
    rw [LinearMap.toMatrix_apply, hA, b.repr_self, Finsupp.single_eq_same]
  have hdiag_u : LinearMap.toMatrix b b A (Sum.inr ()) (Sum.inr ()) = 0 := by
    have hb_eq : b (Sum.inr ()) = ofProd L (0, 1) := by
      simp [b, lieAlgBasis, Module.Basis.map_apply, Module.Basis.prod_apply]
    have hA : A (b (Sum.inr ())) = 0 := by
      rw [hb_eq]; exact lie_self _
    rw [LinearMap.toMatrix_apply, hA, map_zero, Finsupp.zero_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hsv : (∑ i : Fin (dimV L), (LinearMap.toMatrix b b A).diag (Sum.inl (Sum.inl i))) =
      (dimV L : ℝ) * (1 / 2) := by
    simp only [Matrix.diag_apply, hdiag_v, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hsz : (∑ j : Fin (dimZ L), (LinearMap.toMatrix b b A).diag (Sum.inl (Sum.inr j))) =
      (dimZ L : ℝ) := by
    simp only [Matrix.diag_apply, hdiag_z, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hsu : (∑ u : Unit, (LinearMap.toMatrix b b A).diag (Sum.inr u)) = 0 := by
    rw [Finset.univ_unique, Finset.sum_singleton, Matrix.diag_apply, hdiag_u]
  rw [hsv, hsz, hsu, homogeneousDim_def]
  ring

/-- **Every Damek–Ricci space over a nontrivial $H$-type Lie algebra is non-unimodular.** -/
theorem not_isUnimodular [Nontrivial L] :
    ¬ LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra 𝓘(ℝ, L × ℝ) (DamekRicci L)) := by
  intro h
  have h0 := LieAlgebra.trace_ad_eq_zero ℝ (GroupLieAlgebra 𝓘(ℝ, L × ℝ) (DamekRicci L))
    (ofProd L (0, 1))
  rw [trace_ad_reeb] at h0
  exact (homogeneousDim_pos (L := L)).ne' h0

end LieAlgebraAndUnimodularity

/-! ### 4. Left-Invariant Riemannian Metric, Isometries, and Completeness -/

section MetricAndCompleteness

variable (L : Type*) [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

/-- Inner-product bilinear form on $T_1 S$ pulled back from `prodBilin L`. -/
def lieAlgebraMetricForm :
    TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) →L[ℝ]
      TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L) →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (ofProd L).symm.toContinuousLinearMap).comp
    ((prodBilin L).comp (ofProd L).symm.toContinuousLinearMap)

@[simp]
theorem lieAlgebraMetricForm_apply
    (v w : TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)) :
    lieAlgebraMetricForm L v w = prodBilin L ((ofProd L).symm v) ((ofProd L).symm w) := by
  unfold lieAlgebraMetricForm; rfl

theorem lieAlgebraMetricForm_symm
    (v w : TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)) :
    lieAlgebraMetricForm L v w = lieAlgebraMetricForm L w v := by
  simp only [lieAlgebraMetricForm_apply, prodBilin_apply, real_inner_comm, mul_comm]

theorem lieAlgebraMetricForm_pos
    (v : TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)) (hv : v ≠ 0) :
    0 < lieAlgebraMetricForm L v v := by
  rw [lieAlgebraMetricForm_apply, prodBilin_apply, real_inner_self_eq_norm_sq, ← sq]
  have hne : (ofProd L).symm v ≠ 0 := (map_ne_zero_iff _ (ofProd L).symm.injective).mpr hv
  rcases ne_or_eq ((ofProd L).symm v).1 0 with h1 | h1
  · have hp : 0 < ‖((ofProd L).symm v).1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
    have hnn : 0 ≤ ((ofProd L).symm v).2 ^ 2 := sq_nonneg _
    linarith
  · have h2 : ((ofProd L).symm v).2 ≠ 0 := fun h2 ↦ hne (Prod.ext h1 h2)
    have hp : 0 < ((ofProd L).symm v).2 ^ 2 := sq_pos_of_ne_zero h2
    have hnn : 0 ≤ ‖((ofProd L).symm v).1‖ ^ 2 := sq_nonneg _
    linarith

variable [FiniteDimensional ℝ L] [IsHType L]

/-- The smooth **left-invariant Riemannian metric** on `DamekRicci L`. -/
@[expose] def leftInvariantMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, L × ℝ) ∞ (L × ℝ)
      (fun x : DamekRicci L ↦ TangentSpace 𝓘(ℝ, L × ℝ) x) :=
  TauCeti.leftInvariantMetric (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L) (m := ∞) (n := ∞) (by simp)
    (lieAlgebraMetricForm L) (lieAlgebraMetricForm_symm L) (lieAlgebraMetricForm_pos L)

variable {L}

instance instRiemannianBundle :
    RiemannianBundle (fun x : DamekRicci L ↦ TangentSpace 𝓘(ℝ, L × ℝ) x) :=
  ⟨(leftInvariantMetric L).toRiemannianMetric⟩

instance instIsContMDiffRiemannianBundle (m : ℕ∞ω) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, L × ℝ) m (L × ℝ)
      (fun x : DamekRicci L ↦ TangentSpace 𝓘(ℝ, L × ℝ) x) :=
  let gₘ := TauCeti.leftInvariantMetric (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L) (m := m) (n := ω)
    le_top (lieAlgebraMetricForm L) (lieAlgebraMetricForm_symm L) (lieAlgebraMetricForm_pos L)
  ⟨gₘ.inner, gₘ.contMDiff, fun x v w ↦ by
    change ((leftInvariantMetric L).inner x) v w = (gₘ.inner x) v w
    rw [leftInvariantMetric, TauCeti.leftInvariantMetric_inner, TauCeti.leftInvariantMetric_inner]⟩

instance instIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle (L × ℝ)
      (fun x : DamekRicci L ↦ TangentSpace 𝓘(ℝ, L × ℝ) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, L × ℝ)) (n := ∞) (F := L × ℝ)
    (V := fun x : DamekRicci L ↦ TangentSpace 𝓘(ℝ, L × ℝ) x)

/-- Riemannian metric-space structure on `DamekRicci L` (whose induced topology is definitionally
equal to the coordinate manifold topology). -/
instance instMetricSpace : MetricSpace (DamekRicci L) :=
  MetricSpace.ofRiemannianMetric 𝓘(ℝ, L × ℝ) (DamekRicci L)

instance instIsRiemannianManifold : IsRiemannianManifold 𝓘(ℝ, L × ℝ) (DamekRicci L) :=
  inferInstance

/-- Inner product at the identity `1 : DamekRicci L`. -/
theorem inner_one_apply (v w : TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)) :
    ⟪v, w⟫ = prodBilin L ((ofProd L).symm v) ((ofProd L).symm w) := by
  change ((leftInvariantMetric L).inner 1) v w = _
  rw [leftInvariantMetric]
  have h := TauCeti.leftInvariantMetric_inner_one (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
    (m := ∞) (n := ∞) (by simp) (lieAlgebraMetricForm L) (lieAlgebraMetricForm_symm L)
    (lieAlgebraMetricForm_pos L)
  exact DFunLike.congr_fun (DFunLike.congr_fun h v) w

@[simp]
theorem inner_ofProd (u v : L × ℝ) :
    ⟪ofProd L u, ofProd L v⟫ = ⟪u.1, v.1⟫ + u.2 * v.2 := by
  rw [inner_one_apply, ofProd_symm_apply, ofProd_symm_apply, prodBilin_apply]

/-- Left-invariant vector fields have constant inner product everywhere on `DamekRicci L`. -/
theorem inner_mulInvariantVectorField (x : DamekRicci L)
    (a b : TangentSpace 𝓘(ℝ, L × ℝ) (1 : DamekRicci L)) :
    ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫ :=
  TauCeti.inner_mulInvariantVectorField_leftInvariantMetric (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
    (m := ∞) (n := ∞) (by simp) (lieAlgebraMetricForm L) (lieAlgebraMetricForm_symm L)
    (lieAlgebraMetricForm_pos L) x a b

private theorem mulLeftLinearPart_inv_mul_self (p : DamekRicci L) (w : L × ℝ) :
    mulLeftLinearPart p⁻¹ (mulLeftLinearPart p w) = w := by
  have he1 : Real.exp (-p.vert / 2) * Real.exp (p.vert / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have he2 : Real.exp (-p.vert) * Real.exp p.vert = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hvp : vPart p⁻¹.horiz = -Real.exp (-p.vert / 2) • vPart p.horiz := p.vCoord_inv
  ext
  · simp only [mulLeftLinearPart_apply, vert_inv]
    rw [hvp]
    simp only [map_add, map_smul, vPart_vPart, vPart_zPart, vPart_lie, zPart_vPart, zPart_zPart,
      zPart_lie, smul_zero, add_zero, zero_add]
    simp only [smul_add, smul_smul, neg_smul, neg_lie, smul_lie, lie_smul]
    have hc1 : Real.exp (-p.vert) * (Real.exp (p.vert / 2) / 2) =
        Real.exp (-p.vert / 2) / 2 := by
      have hp : Real.exp (-p.vert) = Real.exp (-p.vert / 2) * Real.exp (-p.vert / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hp]
      calc (Real.exp (-p.vert / 2) * Real.exp (-p.vert / 2)) * (Real.exp (p.vert / 2) / 2)
          = Real.exp (-p.vert / 2) * (Real.exp (-p.vert / 2) * Real.exp (p.vert / 2)) / 2 := by
            ring
        _ = Real.exp (-p.vert / 2) / 2 := by rw [he1, mul_one]
    have hc2 : Real.exp (-p.vert / 2) / 2 * Real.exp (p.vert / 2) = 1 / 2 := by
      linear_combination (1 / 2) * he1
    have hc3 : (1 / 2 : ℝ) • -(Real.exp (-p.vert / 2) • ⁅vPart p.horiz, vPart w.1⁆) =
        -((Real.exp (-p.vert / 2) / 2) • ⁅vPart p.horiz, vPart w.1⁆) := by
      rw [smul_neg, smul_smul]
      congr 2
      ring
    rw [he1, he2, one_smul, one_smul, hc1, hc2, hc3, ← add_assoc, add_neg_cancel_right]
    exact vPart_add_zPart w.1
  · rfl

/-- Pointwise inner product formula in left-translated coordinates. -/
theorem inner_apply_eq_prodBilin (p : DamekRicci L) (u v : TangentSpace 𝓘(ℝ, L × ℝ) p) :
    ⟪u, v⟫ =
      prodBilin L
        (mulLeftLinearPart p⁻¹ (tangentSpaceCastModel 𝓘(ℝ, L × ℝ) p u))
        (mulLeftLinearPart p⁻¹ (tangentSpaceCastModel 𝓘(ℝ, L × ℝ) p v)) := by
  obtain ⟨a, rfl⟩ := exists_mulInvariantVectorField_eq u
  obtain ⟨c, rfl⟩ := exists_mulInvariantVectorField_eq v
  rw [inner_mulInvariantVectorField, inner_one_apply, ofProd_symm_eq, ofProd_symm_eq,
    tangentSpaceCastModel_mulInvariantVectorField, tangentSpaceCastModel_mulInvariantVectorField,
    mulLeftLinearPart_inv_mul_self, mulLeftLinearPart_inv_mul_self]

/-- Left multiplication by $g \in S$ as a global smooth Riemannian isometry. -/
def mulLeftIsom (g : DamekRicci L) : Isom 𝓘(ℝ, L × ℝ) (DamekRicci L) :=
  TauCeti.mulLeftIsom (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L) inner_mulInvariantVectorField g

@[simp]
theorem mulLeftIsom_apply (g x : DamekRicci L) : mulLeftIsom g x = g * x :=
  TauCeti.mulLeftIsom_apply (I := 𝓘(ℝ, L × ℝ)) (G := DamekRicci L)
    inner_mulInvariantVectorField g x

/-- The Riemannian isometry group acts transitively on `DamekRicci L`. -/
instance isPretransitive_isom :
    MulAction.IsPretransitive (Isom 𝓘(ℝ, L × ℝ) (DamekRicci L)) (DamekRicci L) :=
  TauCeti.isPretransitive_isom_of_inner_mulInvariantVectorField inner_mulInvariantVectorField

/-- **Every Damek–Ricci space is a complete Riemannian manifold.** -/
instance instCompleteSpace : CompleteSpace (DamekRicci L) :=
  TauCeti.completeSpace_of_inner_mulInvariantVectorField inner_mulInvariantVectorField

end MetricAndCompleteness

/-! ### 5. Exact Left Haar and Riemannian Volume Formulas -/

private def adaptedIndexEquiv (L : Type*) [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L] :
    ((Fin (dimV L) ⊕ Fin (dimZ L)) ⊕ Unit) ≃ Fin (dimV L + dimZ L + 1) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.equivPUnit (Fin 1)).symm).trans finSumFinEquiv

section HaarAndVolume

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L] [IsHType L]

/-- Left translations preserve the Riemannian volume measure (so $\mathrm{vol}_S$ is a left Haar
measure on $S$). -/
theorem measurePreserving_mulLeftIsom (g : DamekRicci L) :
    MeasurePreserving (mulLeftIsom g)
      (TauCeti.riemannianVolume 𝓘(ℝ, L × ℝ) (DamekRicci L))
      (TauCeti.riemannianVolume 𝓘(ℝ, L × ℝ) (DamekRicci L)) :=
  (mulLeftIsom g).measurePreserving_riemannianVolume

private def adaptedVec (idx : (Fin (dimV L) ⊕ Fin (dimZ L)) ⊕ Unit) : WithLp 2 (L × ℝ) :=
  WithLp.toLp 2 <|
    match idx with
    | Sum.inl (Sum.inl i) => ((vONB (L := L) i : L), 0)
    | Sum.inl (Sum.inr j) => ((zONB (L := L) j : L), 0)
    | Sum.inr () => (0, 1)

private def adaptedOrthonormalBasis :
    OrthonormalBasis (Fin (dimV L + dimZ L + 1)) ℝ (WithLp 2 (L × ℝ)) := by
  let vec : Fin (dimV L + dimZ L + 1) → WithLp 2 (L × ℝ) :=
    fun k ↦ adaptedVec (L := L) ((adaptedIndexEquiv L).symm k)
  have horth : Orthonormal ℝ vec := by
    rw [orthonormal_iff_ite]
    intro r s
    dsimp only [vec]
    have heq_iff : (r = s) ↔ (adaptedIndexEquiv L).symm r = (adaptedIndexEquiv L).symm s :=
      ((adaptedIndexEquiv L).symm.apply_eq_iff_eq).symm
    simp only [heq_iff]
    set a := (adaptedIndexEquiv L).symm r
    set b := (adaptedIndexEquiv L).symm s
    rcases a with (i | j) | ⟨⟩ <;> rcases b with (i' | j') | ⟨⟩
    · rw [WithLp.prod_inner_apply]
      change ⟪vONB (L := L) i, vONB (L := L) i'⟫ + ⟪(0 : ℝ), 0⟫ =
        if Sum.inl (Sum.inl i) = Sum.inl (Sum.inl i') then 1 else 0
      rw [inner_zero_left, add_zero]
      simp only [Sum.inl.injEq]
      exact (vONB (L := L)).inner_eq_ite i i'
    · rw [WithLp.prod_inner_apply]
      change ⟪(vONB (L := L) i : L), (zONB (L := L) j' : L)⟫ + ⟪(0 : ℝ), 0⟫ =
        if (Sum.inl (Sum.inl i) : (Fin (dimV L) ⊕ Fin (dimZ L)) ⊕ Unit) =
          Sum.inl (Sum.inr j') then 1 else 0
      rw [inner_zero_left, add_zero]
      simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_v_of_mem_center (vONB (L := L) i).2 (zONB (L := L) j').2
    · simp [adaptedVec]
    · rw [WithLp.prod_inner_apply]
      change ⟪(zONB (L := L) j : L), (vONB (L := L) i' : L)⟫ + ⟪(0 : ℝ), 0⟫ =
        if (Sum.inl (Sum.inr j) : (Fin (dimV L) ⊕ Fin (dimZ L)) ⊕ Unit) =
          Sum.inl (Sum.inl i') then 1 else 0
      rw [inner_zero_left, add_zero]
      simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_center_of_mem_v (zONB (L := L) j).2 (vONB (L := L) i').2
    · rw [WithLp.prod_inner_apply]
      change ⟪zONB (L := L) j, zONB (L := L) j'⟫ + ⟪(0 : ℝ), 0⟫ =
        if Sum.inl (Sum.inr j) = Sum.inl (Sum.inr j') then 1 else 0
      rw [inner_zero_left, add_zero]
      simp only [Sum.inl.injEq, Sum.inr.injEq]
      exact (zONB (L := L)).inner_eq_ite j j'
    · simp [adaptedVec]
    · simp [adaptedVec]
    · simp [adaptedVec]
    · simp [adaptedVec]
  have hcard : Fintype.card (Fin (dimV L + dimZ L + 1)) =
      Module.finrank ℝ (WithLp 2 (L × ℝ)) := by
    rw [Fintype.card_fin, (WithLp.linearEquiv 2 ℝ (L × ℝ)).finrank_eq, finrank_model]
  exact OrthonormalBasis.mk horth
    (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card horth.linearIndependent).trans hcard)).ge

omit [IsHType L] in
private theorem adaptedOrthonormalBasis_apply (k : Fin (dimV L + dimZ L + 1)) :
    adaptedOrthonormalBasis (L := L) k = adaptedVec ((adaptedIndexEquiv L).symm k) := by
  dsimp only [adaptedOrthonormalBasis]
  rw [OrthonormalBasis.coe_mk]

private theorem riemannianJacobian_toProd_symm (x : L × ℝ) :
    let b := (adaptedOrthonormalBasis (L := L)).toBasis.map (WithLp.linearEquiv 2 ℝ (L × ℝ))
    TauCeti.riemannianJacobian (I := 𝓘(ℝ, L × ℝ)) b (toProd L).symm x =
      Real.exp (-homogeneousDim L * x.2) := by
  intro b
  set o := adaptedOrthonormalBasis (L := L)
  set p : DamekRicci L := (toProd L).symm x
  set eLp := WithLp.linearEquiv 2 ℝ (L × ℝ)
  let T : WithLp 2 (L × ℝ) →ₗ[ℝ] WithLp 2 (L × ℝ) :=
    eLp.symm.toLinearMap ∘ₗ (mulLeftLinearPart p⁻¹).toLinearMap ∘ₗ eLp.toLinearMap
  set M : Matrix (Fin (dimV L + dimZ L + 1)) (Fin (dimV L + dimZ L + 1)) ℝ :=
    LinearMap.toMatrix o.toBasis o.toBasis T
  have hM_entry (r c : Fin (dimV L + dimZ L + 1)) : M r c = ⟪o r, T (o c)⟫ := by
    change LinearMap.toMatrix o.toBasis o.toBasis T r c = ⟪o r, T (o c)⟫
    rw [LinearMap.toMatrix_apply, o.coe_toBasis_repr_apply, o.repr_apply_apply, o.coe_toBasis]
  have hmf (u : L × ℝ) :
      tangentSpaceCastModel 𝓘(ℝ, L × ℝ) p
          (mfderiv 𝓘(ℝ, L × ℝ) 𝓘(ℝ, L × ℝ) (toProd L).symm x u) = u := by
    have heq : (toProd L).symm = (toProdDiffeomorph L).symm := rfl
    rw [heq]
    have hm : HasMFDerivAt 𝓘(ℝ, L × ℝ) 𝓘(ℝ, L × ℝ) (toProdDiffeomorph L).symm x
        (ContinuousLinearMap.id ℝ (L × ℝ)) :=
      ⟨(toProdDiffeomorph L).symm.continuous.continuousAt, (hasFDerivAt_id x).hasFDerivWithinAt⟩
    change mfderiv 𝓘(ℝ, L × ℝ) 𝓘(ℝ, L × ℝ) (toProdDiffeomorph L).symm x u = u
    rw [hm.mfderiv]; rfl
  have hpb (r c : Fin (dimV L + dimZ L + 1)) :
      prodBilin L (mulLeftLinearPart p⁻¹ (b r)) (mulLeftLinearPart p⁻¹ (b c)) =
        ⟪T (o r), T (o c)⟫ := by
    have hbr : b r = eLp (o r) := by
      change (o.toBasis.map eLp) r = eLp (o r)
      rw [Module.Basis.map_apply, o.coe_toBasis]
    have hbc : b c = eLp (o c) := by
      change (o.toBasis.map eLp) c = eLp (o c)
      rw [Module.Basis.map_apply, o.coe_toBasis]
    rw [hbr, hbc]
    let u₁ : L × ℝ := mulLeftLinearPart p⁻¹ (eLp (o r))
    let u₂ : L × ℝ := mulLeftLinearPart p⁻¹ (eLp (o c))
    change prodBilin L u₁ u₂ = ⟪WithLp.toLp 2 u₁, WithLp.toLp 2 u₂⟫
    rw [prodBilin_apply, WithLp.prod_inner_apply]
    change ⟪u₁.1, u₂.1⟫ + u₁.2 * u₂.2 = ⟪u₁.1, u₂.1⟫ + ⟪u₁.2, u₂.2⟫
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hMtM (r c : Fin (dimV L + dimZ L + 1)) :
      (M.transpose * M) r c = ∑ i, ⟪o i, T (o r)⟫ * ⟪o i, T (o c)⟫ := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, hM_entry i r, hM_entry i c]
  have hgram : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, L × ℝ) 𝓘(ℝ, L × ℝ) (toProd L).symm x (b i)) =
      M.transpose * M := by
    refine Matrix.ext fun r c ↦ ?_
    rw [Matrix.gram_apply, inner_apply_eq_prodBilin, hmf, hmf, hpb r c, hMtM r c]
    conv_lhs => rw [← o.sum_repr' (T (o r))]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]
  have had_v (i : Fin (dimV L)) : (adaptedIndexEquiv L (Sum.inl (Sum.inl i))).1 = i.1 := by
    simp [adaptedIndexEquiv]
  have had_z (j : Fin (dimZ L)) :
      (adaptedIndexEquiv L (Sum.inl (Sum.inr j))).1 = dimV L + j.1 := by
    simp [adaptedIndexEquiv]
  have had_u : (adaptedIndexEquiv L (Sum.inr ())).1 = dimV L + dimZ L := by
    simp [adaptedIndexEquiv]
  have hlower : M.IsLowerTriangular := by
    intro r c hlt
    change r.1 < c.1 at hlt
    obtain ⟨ir, rfl⟩ := (adaptedIndexEquiv L).surjective r
    obtain ⟨ic, rfl⟩ := (adaptedIndexEquiv L).surjective c
    rw [hM_entry, adaptedOrthonormalBasis_apply, adaptedOrthonormalBasis_apply,
      (adaptedIndexEquiv L).symm_apply_apply, (adaptedIndexEquiv L).symm_apply_apply]
    rcases ic with (i' | j') | ⟨⟩
    · have hi'_lt : i'.1 < dimV L := i'.isLt
      rcases ir with (i | j) | ⟨⟩
      · rw [had_v, had_v] at hlt
        have hne : i ≠ i' := fun h ↦ by subst h; omega
        let vi : L := (vONB (L := L) i : L)
        let vi' : L := (vONB (L := L) i' : L)
        rw [WithLp.prod_inner_apply]
        change ⟪vi, Real.exp (p⁻¹.vert / 2) • vPart vi' + Real.exp p⁻¹.vert • zPart vi' +
          (Real.exp (p⁻¹.vert / 2) / 2) • ⁅vPart p⁻¹.horiz, vPart vi'⁆⟫ + ⟪(0 : ℝ), 0⟫ = 0
        rw [inner_zero_left, add_zero,
          vPart_of_mem_vSubmodule (vONB (L := L) i').2,
          zPart_of_mem_vSubmodule (vONB (L := L) i').2]
        simp only [smul_zero, add_zero]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          inner_eq_zero_of_mem_v_of_mem_center (vONB (L := L) i).2
            (bracket_mem_centerSubmodule _ _)]
        have horth_i : ⟪vi, vi'⟫ = 0 := by
          change ⟪vONB (L := L) i, vONB (L := L) i'⟫ = 0
          rw [(vONB (L := L)).inner_eq_ite]
          simp [hne]
        rw [horth_i]; ring
      · rw [had_z, had_v] at hlt; omega
      · rw [had_u, had_v] at hlt; omega
    · have hj'_lt : j'.1 < dimZ L := j'.isLt
      rcases ir with (i | j) | ⟨⟩
      · let vi : L := (vONB (L := L) i : L)
        let zj' : L := (zONB (L := L) j' : L)
        rw [WithLp.prod_inner_apply]
        change ⟪vi, Real.exp (p⁻¹.vert / 2) • vPart zj' + Real.exp p⁻¹.vert • zPart zj' +
          (Real.exp (p⁻¹.vert / 2) / 2) • ⁅vPart p⁻¹.horiz, vPart zj'⁆⟫ + ⟪(0 : ℝ), 0⟫ = 0
        rw [inner_zero_left, add_zero,
          vPart_of_mem_centerSubmodule (zONB (L := L) j').2,
          zPart_of_mem_centerSubmodule (zONB (L := L) j').2]
        simp only [lie_zero, smul_zero, zero_add, add_zero]
        rw [real_inner_smul_right,
          inner_eq_zero_of_mem_v_of_mem_center (vONB (L := L) i).2 (zONB (L := L) j').2]
        ring
      · rw [had_z, had_z] at hlt
        have hne : j ≠ j' := fun h ↦ by subst h; omega
        let zj : L := (zONB (L := L) j : L)
        let zj' : L := (zONB (L := L) j' : L)
        rw [WithLp.prod_inner_apply]
        change ⟪zj, Real.exp (p⁻¹.vert / 2) • vPart zj' + Real.exp p⁻¹.vert • zPart zj' +
          (Real.exp (p⁻¹.vert / 2) / 2) • ⁅vPart p⁻¹.horiz, vPart zj'⁆⟫ + ⟪(0 : ℝ), 0⟫ = 0
        rw [inner_zero_left, add_zero,
          vPart_of_mem_centerSubmodule (zONB (L := L) j').2,
          zPart_of_mem_centerSubmodule (zONB (L := L) j').2]
        simp only [lie_zero, smul_zero, zero_add, add_zero]
        rw [real_inner_smul_right]
        have horth_j : ⟪zj, zj'⟫ = 0 := by
          change ⟪zONB (L := L) j, zONB (L := L) j'⟫ = 0
          rw [(zONB (L := L)).inner_eq_ite]
          simp [hne]
        rw [horth_j]; ring
      · rw [had_u, had_z] at hlt; omega
    · rcases ir with (i | j) | ⟨⟩
      · simp [adaptedVec, T, eLp, mulLeftLinearPart_apply]
      · simp [adaptedVec, T, eLp, mulLeftLinearPart_apply]
      · rw [had_u] at hlt; omega
  have hdet_M : M.det = Real.exp (-homogeneousDim L * x.2) := by
    rw [Matrix.det_of_isLowerTriangular M hlower, ← (adaptedIndexEquiv L).prod_comp]
    have hdiag_v (i : Fin (dimV L)) :
        M (adaptedIndexEquiv L (Sum.inl (Sum.inl i)))
          (adaptedIndexEquiv L (Sum.inl (Sum.inl i))) = Real.exp (-x.2 / 2) := by
      let vi : L := (vONB (L := L) i : L)
      rw [hM_entry, adaptedOrthonormalBasis_apply, (adaptedIndexEquiv L).symm_apply_apply,
        WithLp.prod_inner_apply]
      change ⟪vi, Real.exp (p⁻¹.vert / 2) • vPart vi + Real.exp p⁻¹.vert • zPart vi +
        (Real.exp (p⁻¹.vert / 2) / 2) • ⁅vPart p⁻¹.horiz, vPart vi⁆⟫ + ⟪(0 : ℝ), 0⟫ = _
      rw [inner_zero_left, add_zero,
        vPart_of_mem_vSubmodule (vONB (L := L) i).2,
        zPart_of_mem_vSubmodule (vONB (L := L) i).2]
      simp only [smul_zero, add_zero]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_eq_zero_of_mem_v_of_mem_center (vONB (L := L) i).2
          (bracket_mem_centerSubmodule _ _)]
      have h1 : ⟪vi, vi⟫ = 1 := by
        change ⟪vONB (L := L) i, vONB (L := L) i⟫ = 1
        rw [(vONB (L := L)).inner_eq_ite]
        simp
      have hpv : p⁻¹.vert = -x.2 := rfl
      rw [h1, hpv]; ring
    have hdiag_z (j : Fin (dimZ L)) :
        M (adaptedIndexEquiv L (Sum.inl (Sum.inr j)))
          (adaptedIndexEquiv L (Sum.inl (Sum.inr j))) = Real.exp (-x.2) := by
      let zj : L := (zONB (L := L) j : L)
      rw [hM_entry, adaptedOrthonormalBasis_apply, (adaptedIndexEquiv L).symm_apply_apply,
        WithLp.prod_inner_apply]
      change ⟪zj, Real.exp (p⁻¹.vert / 2) • vPart zj + Real.exp p⁻¹.vert • zPart zj +
        (Real.exp (p⁻¹.vert / 2) / 2) • ⁅vPart p⁻¹.horiz, vPart zj⁆⟫ + ⟪(0 : ℝ), 0⟫ = _
      rw [inner_zero_left, add_zero,
        vPart_of_mem_centerSubmodule (zONB (L := L) j).2,
        zPart_of_mem_centerSubmodule (zONB (L := L) j).2]
      simp only [lie_zero, smul_zero, zero_add, add_zero]
      rw [real_inner_smul_right]
      have h1 : ⟪zj, zj⟫ = 1 := by
        change ⟪zONB (L := L) j, zONB (L := L) j⟫ = 1
        rw [(zONB (L := L)).inner_eq_ite]
        simp
      have hpv : p⁻¹.vert = -x.2 := rfl
      rw [h1, hpv]; ring
    have hdiag_u :
        M (adaptedIndexEquiv L (Sum.inr ())) (adaptedIndexEquiv L (Sum.inr ())) = 1 := by
      rw [hM_entry, adaptedOrthonormalBasis_apply, (adaptedIndexEquiv L).symm_apply_apply]
      simp [adaptedVec, T, eLp, mulLeftLinearPart_apply]
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    have hpv : (∏ i : Fin (dimV L),
        M (adaptedIndexEquiv L (Sum.inl (Sum.inl i)))
          (adaptedIndexEquiv L (Sum.inl (Sum.inl i)))) =
        Real.exp ((dimV L : ℝ) * (-x.2 / 2)) := by
      simp only [hdiag_v, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    have hpz : (∏ j : Fin (dimZ L),
        M (adaptedIndexEquiv L (Sum.inl (Sum.inr j)))
          (adaptedIndexEquiv L (Sum.inl (Sum.inr j)))) =
        Real.exp ((dimZ L : ℝ) * (-x.2)) := by
      simp only [hdiag_z, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    have hpu : (∏ u : Unit,
        M (adaptedIndexEquiv L (Sum.inr u)) (adaptedIndexEquiv L (Sum.inr u))) = 1 := by
      rw [Finset.univ_unique, Finset.prod_singleton, hdiag_u]
    rw [hpv, hpz, hpu, mul_one, ← Real.exp_add, homogeneousDim_def]
    congr 1; ring
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, hgram, Matrix.det_mul, Matrix.det_transpose,
    ← sq, hdet_M, Real.sqrt_sq (Real.exp_pos _).le]

omit [IsHType L] in
private theorem addHaar_adaptedBasis [MeasurableSpace L] [BorelSpace L] :
    ((adaptedOrthonormalBasis (L := L)).toBasis.map (WithLp.linearEquiv 2 ℝ (L × ℝ))).addHaar =
      (volume : Measure (L × ℝ)) := by
  let e := (WithLp.linearEquiv 2 ℝ (L × ℝ)).toContinuousLinearEquiv
  have hb : (adaptedOrthonormalBasis (L := L)).toBasis.map (WithLp.linearEquiv 2 ℝ (L × ℝ)) =
      (adaptedOrthonormalBasis (L := L)).toBasis.map e.toLinearEquiv := rfl
  rw [hb, ← Module.Basis.map_addHaar _ e, OrthonormalBasis.addHaar_eq_volume]
  exact (WithLp.volume_preserving_ofLp (U := L) (V := ℝ)).map_eq

/-- **Exact `lintegral` formula for the Riemannian volume on `DamekRicci L`**:
$\int_S \varphi(x)\,d\mathrm{vol}_S(x) = \int_{\mathfrak{n}\times\mathbb{R}}
e^{-Q t}\,\varphi(n, t)\,dn\,dt$ (valid for all $\varphi \colon S \to [0, \infty]$). -/
theorem lintegral_riemannianVolume [MeasurableSpace L] [BorelSpace L]
    (φ : DamekRicci L → ℝ≥0∞) :
    ∫⁻ x, φ x ∂TauCeti.riemannianVolume 𝓘(ℝ, L × ℝ) (DamekRicci L) =
      ∫⁻ p : L × ℝ, ENNReal.ofReal (Real.exp (-homogeneousDim L * p.2)) *
        φ (mk p.1 p.2) ∂volume := by
  let b := (adaptedOrthonormalBasis (L := L)).toBasis.map (WithLp.linearEquiv 2 ℝ (L × ℝ))
  have himg : (toProd L).symm '' (Set.univ : Set (L × ℝ)) = Set.univ :=
    Set.image_univ_of_surjective (toProd L).symm.surjective
  have hcov := b.setLIntegral_riemannianVolume_image_of_injOn
    (I := 𝓘(ℝ, L × ℝ)) (M := DamekRicci L) rfl MeasurableSet.univ
    (toProd L).symm.injective.injOn
    (fun _ _ ↦ (toProdDiffeomorph L).symm.contMDiff.mdifferentiableAt (by simp)) φ
  rw [himg, setLIntegral_univ, setLIntegral_univ, addHaar_adaptedBasis] at hcov
  rw [hcov]
  refine lintegral_congr fun p ↦ ?_
  rw [riemannianJacobian_toProd_symm, toProd_symm_apply]

/-- Measure-level characterization of `riemannianVolume` on `DamekRicci L` as the pushforward of
$e^{-Q t}\,dn\,dt$ under `(toProd L).symm`. -/
theorem riemannianVolume_eq_map_withDensity [MeasurableSpace L] [BorelSpace L] :
    TauCeti.riemannianVolume 𝓘(ℝ, L × ℝ) (DamekRicci L) =
      (volume.withDensity (fun p : L × ℝ ↦
        ENNReal.ofReal (Real.exp (-homogeneousDim L * p.2)))).map (toProd L).symm := by
  have hemb : MeasurableEmbedding (toProd L).symm :=
    (toProdHomeomorph L).symm.measurableEmbedding
  ext s hs
  have lhs_eq : TauCeti.riemannianVolume 𝓘(ℝ, L × ℝ) (DamekRicci L) s =
      ∫⁻ x, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x
        ∂TauCeti.riemannianVolume 𝓘(ℝ, L × ℝ) (DamekRicci L) := by
    rw [lintegral_indicator hs, setLIntegral_one]
  rw [lhs_eq, lintegral_riemannianVolume, Measure.map_apply hemb.measurable hs,
    withDensity_apply _ (hemb.measurable hs), ← lintegral_indicator (hemb.measurable hs)]
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : mk p.1 p.2 ∈ s
  · have hp' : p ∈ (toProd L).symm ⁻¹' s := hp
    simp [hp, hp']
  · have hp' : p ∉ (toProd L).symm ⁻¹' s := hp
    simp [hp, hp']

/-- **Exact Bochner integral formula for the Riemannian volume on `DamekRicci L`**:
$\int_S f(x)\,d\mathrm{vol}_S(x) = \int_{\mathfrak{n}\times\mathbb{R}} e^{-Q t}\,f(n, t)\,dn\,dt$.
-/
theorem integral_riemannianVolume [MeasurableSpace L] [BorelSpace L]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : DamekRicci L → F) :
    ∫ x, f x ∂TauCeti.riemannianVolume 𝓘(ℝ, L × ℝ) (DamekRicci L) =
      ∫ p : L × ℝ, Real.exp (-homogeneousDim L * p.2) • f (mk p.1 p.2) ∂volume := by
  have hemb : MeasurableEmbedding (toProd L).symm :=
    (toProdHomeomorph L).symm.measurableEmbedding
  have hmeas_w : Measurable (fun p : L × ℝ ↦
      ENNReal.ofReal (Real.exp (-homogeneousDim L * p.2))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd))
  rw [riemannianVolume_eq_map_withDensity, hemb.integral_map,
    integral_withDensity_eq_integral_toReal_smul hmeas_w
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, toProd_symm_apply]

end HaarAndVolume

end DamekRicci

end PaperLib.Geometry
