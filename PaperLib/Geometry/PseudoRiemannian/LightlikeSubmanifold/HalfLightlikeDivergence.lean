module

public import PaperLib.Geometry.Contact.IndefiniteFlatKenmotsu
public import PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold.HalfLightlikeGauss
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom

import PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold.HalfLightlikeIdentities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Trace
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Divergences, Stokes Flux, and Flat Half-Lightlike Models

This module establishes the trace-divergence calculus, SSNM divergence-flux shift, closed-manifold
Stokes formula, and concrete `3`D $\to$ `5`D tilted half-lightlike model on smooth codimension-`2`
**half-lightlike submanifolds** $\iota : M \to (N, \overline{g})$ under standard Lean axioms:

1. **Intrinsic and screen divergences of vector and endomorphism fields** (`screenRadBasis`,
   `exists_screen_pseudoOrthonormalBasis`, `divInduced`, `divScreen`, `covDerivEndo`,
   `divEndoInduced`, `screenCovDerivEndo`, `divEndoScreen`): proves existence of pseudo-orthonormal
   screen frames, extends them by $E_x$ to $g_{\mathrm{sr}}$-pseudo-orthonormal tangent bases,
   establishes $\mathrm{div}^\nabla Y = \mathrm{div}^S Y + \lambda(\nabla_E Y)$, and proves
   quasi-orthonormal frame formulas for vector and endomorphism divergences.
2. **Levi-Civita & semi-symmetric non-metric divergence shift and closed-manifold Stokes formula**
   (`divInduced_eq_divVec_screenRadMetric_of_lc`, `divInduced_eq_divVec_screenRadMetric_of_ssnm`,
   `integral_divInduced_of_ssnm`, `integral_divInduced_eq_zero_of_ssnm_flux_eq_zero`): compares
   $\mathrm{div}^\nabla Y$ against the screen-radical Levi-Civita divergence when
   $\overline{\nabla}$ is Levi-Civita or a semi-symmetric non-metric connection of an indefinite
   almost contact metric manifold, deducing the global Stokes flux identity on compact boundaryless
   half-lightlike submanifolds.
3. **Concrete `3`D $\to$ `5`D tilted half-lightlike model** (`flatModel5HalfLightlike`): constructs
   a smooth `1`-parameter family of half-lightlike submanifolds in `(Fin 5 → ℝ,
   flatCosymplecticMetric5)` with tilted screen parameter $a \in \mathbb{R}$, verifying its Reeb
   components and constant semi-symmetric non-metric divergence shift.

## Main declarations

- `Manifold.HalfLightlikeSubmanifold.screenRadBasis`,
  `Manifold.HalfLightlikeSubmanifold.exists_screen_pseudoOrthonormalBasis`,
  `Manifold.HalfLightlikeSubmanifold.screenRadMetric_screenRadBasis`,
  `Manifold.HalfLightlikeSubmanifold.screenProj_eq_sum_pseudoOrthonormal`
- `Manifold.HalfLightlikeSubmanifold.divInduced`, `Manifold.HalfLightlikeSubmanifold.divScreen`,
  `Manifold.HalfLightlikeSubmanifold.divInduced_eq_divScreen_add`,
  `Manifold.HalfLightlikeSubmanifold.divScreen_eq_sum_pseudoOrthonormal`
- `Manifold.HalfLightlikeSubmanifold.covDerivEndo`,
  `Manifold.HalfLightlikeSubmanifold.divEndoInduced`,
  `Manifold.HalfLightlikeSubmanifold.screenCovDerivEndo`,
  `Manifold.HalfLightlikeSubmanifold.divEndoScreen`,
  `Manifold.HalfLightlikeSubmanifold.screenProj_covDerivEndo_eq`
- `Manifold.HalfLightlikeSubmanifold.divInduced_eq_divVec_screenRadMetric_of_lc`,
  `Manifold.HalfLightlikeSubmanifold.divInduced_eq_divVec_screenRadMetric_of_ssnm`,
  `Manifold.HalfLightlikeSubmanifold.integral_divInduced_of_ssnm`,
  `Manifold.HalfLightlikeSubmanifold.integral_divInduced_eq_zero_of_ssnm_flux_eq_zero`
- `Manifold.HalfLightlikeSubmanifold.flatModel5HalfLightlike`,
  `Manifold.HalfLightlikeSubmanifold.divInduced_flatModel5HalfLightlike_ssnm`
-/

public section

open Bundle CovariantDerivative FiberBundle Function MeasureTheory Set TauCeti.Manifold VectorField
open scoped BigOperators ContDiff Manifold Matrix Submodule Topology

noncomputable section

namespace Manifold

namespace HalfLightlikeSubmanifold

/-! ### 1. Screen-Radical Bases and Intrinsic & Screen Divergences -/

section Divergences
variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N] {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}
  (H : HalfLightlikeSubmanifold I M J N gAmb)
  (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma screenProj_eq_self_of_mem_ker_radForm (x : M)
    {u : TangentSpace I x} (hu : u ∈ LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)) :
    H.screenProj x u = u := by
  have hu0 : H.radForm x u = 0 := hu
  conv_rhs => rw [H.eq_screenProj_add_radForm_smul x u]
  rw [hu0, zero_smul, add_zero]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma isCompl_ker_radForm_radSpan (x : M) :
    IsCompl (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)) (ℝ ∙ H.radSec x) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]; intro u ⟨huK, huR⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp huR
    have h1 : H.radForm x (c • H.radSec x) = 0 := huK
    rw [map_smul, H.radForm_radSec, smul_eq_mul, mul_one] at h1
    rw [h1, zero_smul]; exact Submodule.zero_mem _
  · rw [eq_top_iff]; intro u _
    rw [H.eq_screenProj_add_radForm_smul x u]
    exact Submodule.add_mem_sup (H.radForm_screenProj x u)
      (Submodule.mem_span_singleton.mpr ⟨H.radForm x u, rfl⟩)

/-- **Existence of a pseudo-orthonormal screen basis** at any point $x \in M$: the screen fiber
$\ker \lambda_x \subseteq T_x M$ admits a finite basis $\{Z_i\}$ with signs $\varepsilon_i \in
\{-1, +1\}$ satisfying $g_x(Z_i, Z_j) = \varepsilon_i \delta_{ij}$. -/
theorem exists_screen_pseudoOrthonormalBasis (x : M) :
    ∃ (b : Module.Basis
        (Fin (Module.finrank ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)))) ℝ
        (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)))
      (ε : Fin (Module.finrank ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ))) → ℝ),
      (∀ i, ε i ^ 2 = 1) ∧
        ∀ i j, H.inducedMetric x (b i) (b j) = if i = j then ε i else 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let Sx := LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)
  let gS : LinearMap.BilinForm ℝ Sx := (H.inducedMetric x).toBilinForm.restrict Sx
  have hS_orth : ∀ (s : Sx), (∀ t : Sx, gS s t = 0) → s = 0 := fun s hs ↦ Subtype.ext <|
    (H.screenRadMetric.nondegenerate x).1 s.1 fun v ↦ by
      have hs0 : H.radForm x s.1 = 0 := s.2
      change H.screenRadMetric x s.1 v = 0
      rw [H.screenRadMetric_apply, hs0, zero_mul, add_zero, ← H.inducedMetric_screenProj_right]
      exact hs ⟨H.screenProj x v, H.radForm_screenProj x v⟩
  have hgS_nd : gS.Nondegenerate := ⟨hS_orth, fun s hs ↦ hS_orth s fun t ↦ by
    change H.inducedMetric x s.1 t.1 = 0
    rw [H.inducedMetric_comm x s.1 t.1]
    exact hs t⟩
  obtain ⟨v, hv_ortho⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (B := gS) ⟨fun u v ↦ H.inducedMetric_comm x u.1 v.1⟩
  have hv_ne (i) : gS (v i) (v i) ≠ 0 :=
    LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate hv_ortho hgS_nd i
  let c : Fin (Module.finrank ℝ Sx) → ℝˣ := fun i ↦ Units.mk0 (Real.sqrt |gS (v i) (v i)|)⁻¹
    (inv_ne_zero (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (hv_ne i))))
  let ε : Fin (Module.finrank ℝ Sx) → ℝ := fun i ↦ if 0 < gS (v i) (v i) then 1 else -1
  refine ⟨v.unitsSMul c, ε, fun i ↦ by dsimp only [ε]; split_ifs <;> norm_num, fun i j ↦ ?_⟩
  change gS ((v.unitsSMul c) i) ((v.unitsSMul c) j) = if i = j then ε i else 0
  simp only [Module.Basis.unitsSMul_apply, Units.smul_def, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    have hsq : (c i : ℝ) * ((c i : ℝ) * gS (v i) (v i)) = |gS (v i) (v i)|⁻¹ * gS (v i) (v i) := by
      change (Real.sqrt |gS (v i) (v i)|)⁻¹ * ((Real.sqrt |gS (v i) (v i)|)⁻¹ * gS (v i) (v i)) = _
      rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt (abs_nonneg _)]
    rw [hsq]; dsimp only [ε]; split_ifs with hp
    · rw [abs_of_pos hp, inv_mul_cancel₀ (hv_ne i)]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) (hv_ne i)), inv_neg, neg_mul,
        inv_mul_cancel₀ (hv_ne i)]
  · rw [ite_eq_right hij, hv_ortho hij, mul_zero, mul_zero]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Screen-radical tangent basis** adjoining `none ↦ H.radSec x` to any basis `some i ↦ b i` of
$\ker \lambda_x$. -/
def screenRadBasis (x : M) {ι : Type*}
    (b : Module.Basis ι ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ))) :
    Module.Basis (Option ι) ℝ (TangentSpace I x) :=
  let bRad : Module.Basis Unit ℝ (ℝ ∙ H.radSec x) :=
    (Module.Basis.singleton Unit ℝ).map
      (LinearEquiv.toSpanNonzeroSingleton ℝ (TangentSpace I x) (H.radSec x) (H.radSec_ne_zero x))
  ((b.prod bRad).map
    (Submodule.prodEquivOfIsCompl _ _ (H.isCompl_ker_radForm_radSpan x))).reindex
    (Equiv.optionEquivSumPUnit ι).symm

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem screenRadBasis_none (x : M) {ι : Type*}
    (b : Module.Basis ι ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ))) :
    H.screenRadBasis x b none = H.radSec x := by simp [screenRadBasis, Equiv.optionEquivSumPUnit]

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem screenRadBasis_some (x : M) {ι : Type*}
    (b : Module.Basis ι ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ))) (i : ι) :
    H.screenRadBasis x b (some i) = (b i : TangentSpace I x) := by
  simp [screenRadBasis, Equiv.optionEquivSumPUnit]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unapplied characterization of `H.screenRadBasis x b` on `Option ι`. -/
theorem screenRadBasis_def (x : M) {ι : Type*}
    (b : Module.Basis ι ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)))
    (o : Option ι) :
    H.screenRadBasis x b o = o.elim (H.radSec x) (fun i ↦ (b i : TangentSpace I x)) := by
  cases o <;> simp

/-- Any `H.inducedMetric x`-pseudo-orthonormal basis `b` of $\ker \lambda_x$ extends via
`H.screenRadBasis x b` to an `H.screenRadMetric x`-pseudo-orthonormal basis of `TangentSpace I x`
with causal signs `o.elim 1 ε`. -/
theorem screenRadMetric_screenRadBasis (x : M) {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)))
    (ε : ι → ℝ) (hb : ∀ i j, H.inducedMetric x (b i) (b j) = if i = j then ε i else 0)
    (o₁ o₂ : Option ι) :
    H.screenRadMetric x (H.screenRadBasis x b o₁) (H.screenRadBasis x b o₂) =
      if o₁ = o₂ then o₁.elim 1 ε else 0 := by
  cases o₁ with
  | none => cases o₂ <;> simp [H.screenRadMetric_radSec_self, H.screenRadMetric_radSec_left]
  | some i => cases o₂ with
    | none => simp [H.screenRadMetric_radSec_right]
    | some j =>
      simp only [H.screenRadBasis_some, H.screenRadMetric_apply,
        show H.radForm x (b i) = 0 from (b i).2, zero_mul, add_zero, hb i j, Option.some.injEq,
        Option.elim_some]

private lemma screenRadBasis_pseudoOrthonormal_props (x : M) {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)))
    (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, H.inducedMetric x (b i) (b j) = if i = j then ε i else 0) :
    (∀ o : Option ι, o.elim 1 ε ^ 2 = 1) ∧
      ∀ o₁ o₂ : Option ι, H.screenRadMetric x (H.screenRadBasis x b o₁)
        (H.screenRadBasis x b o₂) = if o₁ = o₂ then o₁.elim 1 ε else 0 :=
  ⟨fun o ↦ by cases o <;> simp [hε], H.screenRadMetric_screenRadBasis x b ε hb⟩

/-- Pseudo-orthonormal expansion of `H.screenProj x v` in a screen basis `b`. -/
theorem screenProj_eq_sum_pseudoOrthonormal (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)))
    (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, H.inducedMetric x (b i) (b j) = if i = j then ε i else 0)
    (v : TangentSpace I x) :
    H.screenProj x v = ∑ i, (ε i * H.inducedMetric x v (b i)) • (b i : TangentSpace I x) := by
  obtain ⟨hη, hB⟩ := H.screenRadBasis_pseudoOrthonormal_props x b ε hε hb
  have hrepr (o : Option ι) :
      (H.screenRadBasis x b).repr v o =
        o.elim 1 ε * H.screenRadMetric x v (H.screenRadBasis x b o) := by
    have hpair : H.screenRadMetric x
        (∑ o', (H.screenRadBasis x b).repr v o' • H.screenRadBasis x b o')
        (H.screenRadBasis x b o) = o.elim 1 ε * (H.screenRadBasis x b).repr v o := by
      simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, hB]
      rw [Finset.sum_eq_single o (fun o' _ ho' ↦ by simp [ho'])
        (fun ho ↦ False.elim (ho (Finset.mem_univ o)))]; simp [mul_comm]
    rw [(H.screenRadBasis x b).sum_repr v] at hpair
    calc (H.screenRadBasis x b).repr v o
        = o.elim 1 ε * (o.elim 1 ε * (H.screenRadBasis x b).repr v o) := by
          rw [← mul_assoc, ← sq, hη o, one_mul]
      _ = o.elim 1 ε * H.screenRadMetric x v (H.screenRadBasis x b o) := by rw [hpair]
  have hv := ((H.screenRadBasis x b).sum_repr v).symm; rw [Fintype.sum_option] at hv
  have h0 := congrArg (H.screenProj x) hv
  rw [map_add, map_smul, H.screenRadBasis_none, H.screenProj_radSec, smul_zero, zero_add, map_sum]
    at h0
  refine h0.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_smul, H.screenRadBasis_some, H.screenProj_eq_self_of_mem_ker_radForm x (b i).2,
    hrepr (some i), H.screenRadBasis_some, ← H.screenProj_eq_self_of_mem_ker_radForm x (b i).2,
    H.screenRadMetric_screenProj_right, H.screenProj_eq_self_of_mem_ker_radForm x (b i).2]; rfl

/-- **Induced divergence** $\mathrm{div}^\nabla Y(x) = \mathrm{tr}_{T_x M}(u \mapsto \nabla_u Y)$
of a tangent vector field `Y` on `M`. -/
def divInduced (Y : Π y : M, TangentSpace I y) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x) (H.inducedConn covAmb Y x).toLinearMap

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unapplied definition of `H.divInduced covAmb`. -/
theorem divInduced_def (Y : Π y : M, TangentSpace I y) (x : M) :
    H.divInduced covAmb Y x =
      LinearMap.trace ℝ (TangentSpace I x) (H.inducedConn covAmb Y x).toLinearMap := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Agreement of `H.divInduced covAmb` with `TauCeti.Manifold.divVec (H.inducedConn covAmb)`. -/
theorem divInduced_eq_divVec (Y : Π y : M, TangentSpace I y) (x : M) :
    H.divInduced covAmb Y x = divVec (H.inducedConn covAmb) Y x := by
  rw [divInduced_def, divVec_def]

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem divInduced_zero (x : M) :
    H.divInduced covAmb (0 : Π y : M, TangentSpace I y) x = 0 := by
  rw [divInduced_eq_divVec, divVec_zero]

/-- **Screen divergence** $\mathrm{div}^S Y(x) = \mathrm{tr}_{T_x M}(u \mapsto
P_x(\nabla_{P_x u} Y))$ of a tangent vector field `Y` on `M`. -/
def divScreen (Y : Π y : M, TangentSpace I y) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x) ((H.screenProj x).toLinearMap.comp
    ((H.inducedConn covAmb Y x).toLinearMap.comp (H.screenProj x).toLinearMap))

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unapplied definition of `H.divScreen covAmb`. -/
theorem divScreen_def (Y : Π y : M, TangentSpace I y) (x : M) :
    H.divScreen covAmb Y x = LinearMap.trace ℝ (TangentSpace I x) ((H.screenProj x).toLinearMap.comp
      ((H.inducedConn covAmb Y x).toLinearMap.comp (H.screenProj x).toLinearMap)) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem divScreen_zero (x : M) :
    H.divScreen covAmb (0 : Π y : M, TangentSpace I y) x = 0 := by
  rw [divScreen_def, (H.inducedConn covAmb).zero]; simp

omit [T2Space M] in
/-- **Decomposition of induced divergence** into screen divergence plus the radical component
$\lambda_x(\nabla_{E_x} Y)$, valid unconditionally for every vector field $Y$. -/
theorem divInduced_eq_divScreen_add (Y : Π y : M, TangentSpace I y) (x : M) :
    H.divInduced covAmb Y x =
      H.divScreen covAmb Y x + H.radForm x (H.inducedConn covAmb Y x (H.radSec x)) := by
  let P : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (H.screenProj x).toLinearMap
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (H.inducedConn covAmb Y x).toLinearMap
  let Q : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    LinearMap.toSpanSingleton ℝ (TangentSpace I x) (H.radSec x) ∘ₗ (H.radForm x).toLinearMap
  have htrP : LinearMap.trace ℝ (TangentSpace I x) (P ∘ₗ L) = H.divScreen covAmb Y x := by
    rw [divScreen_def]
    calc LinearMap.trace ℝ (TangentSpace I x) (P ∘ₗ L)
        = LinearMap.trace ℝ (TangentSpace I x) (L ∘ₗ P) := LinearMap.trace_comp_comm' ..
      _ = LinearMap.trace ℝ (TangentSpace I x) ((L ∘ₗ P) ∘ₗ P) := by
          congr 1; ext u
          change L (H.screenProj x u) = L (H.screenProj x (H.screenProj x u))
          rw [H.screenProj_idem x]
      _ = LinearMap.trace ℝ (TangentSpace I x) (P ∘ₗ (L ∘ₗ P)) := LinearMap.trace_comp_comm' ..
  have htrQ : LinearMap.trace ℝ (TangentSpace I x) (Q ∘ₗ L) =
      H.radForm x (H.inducedConn covAmb Y x (H.radSec x)) := by
    dsimp only [Q]
    rw [LinearMap.comp_assoc, LinearMap.trace_comp_comm' ((H.radForm x).toLinearMap ∘ₗ L)
        (LinearMap.toSpanSingleton ℝ (TangentSpace I x) (H.radSec x)),
      LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.singleton Unit ℝ)]; simp [Matrix.trace]; rfl
  have hsum : P ∘ₗ L + Q ∘ₗ L = L :=
    LinearMap.ext fun u ↦ (H.eq_screenProj_add_radForm_smul x (L u)).symm
  rw [divInduced_def]; change LinearMap.trace ℝ (TangentSpace I x) L = _
  rw [← hsum, map_add, htrP, htrQ]

/-- **Quasi-orthonormal frame formula for `divScreen`**: in any pseudo-orthonormal basis `b` of
$\ker \lambda_x$, $\mathrm{div}^S Y(x) = \sum_i \varepsilon_i g_x(\nabla_{Z_i} Y, Z_i)$. -/
theorem divScreen_eq_sum_pseudoOrthonormal (Y : Π y : M, TangentSpace I y) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)))
    (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, H.inducedMetric x (b i) (b j) = if i = j then ε i else 0) :
    H.divScreen covAmb Y x =
      ∑ i, ε i * H.inducedMetric x (H.inducedConn covAmb Y x (b i)) (b i) := by
  obtain ⟨hη, hB⟩ := H.screenRadBasis_pseudoOrthonormal_props x b ε hε hb
  have hfull := divVec_eq_sum_pseudoOrthonormal (H.inducedConn covAmb) H.screenRadMetric Y x
    (H.screenRadBasis x b) (fun o ↦ o.elim 1 ε) hη hB
  rw [← H.divInduced_eq_divVec, H.divInduced_eq_divScreen_add, Fintype.sum_option] at hfull
  simp only [Option.elim_none, one_mul, H.screenRadBasis_none, H.screenRadMetric_radSec_right,
    Option.elim_some, H.screenRadBasis_some] at hfull
  have hscr : ∑ i, ε i * H.screenRadMetric x (H.inducedConn covAmb Y x (b i)) (b i) =
      ∑ i, ε i * H.inducedMetric x (H.inducedConn covAmb Y x (b i)) (b i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← H.screenProj_eq_self_of_mem_ker_radForm x (b i).2,
        H.screenRadMetric_screenProj_right, H.screenProj_eq_self_of_mem_ker_radForm x (b i).2]
  rw [hscr] at hfull; linarith

/-- For a screen-valued vector field `Y` (`∀ y, H.screenProj y (Y y) = Y y`), `divScreen` equals
$\sum_i \varepsilon_i g_x(\nabla^*_{Z_i} Y, Z_i)$. -/
theorem divScreen_of_screenProj_eq {Y : Π y : M, TangentSpace I y}
    (hYscr : ∀ y, H.screenProj y (Y y) = Y y) (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)))
    (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, H.inducedMetric x (b i) (b j) = if i = j then ε i else 0) :
    H.divScreen covAmb Y x =
      ∑ i, ε i * H.inducedMetric x (H.screenConnOp covAmb Y x (b i)) (b i) := by
  rw [H.divScreen_eq_sum_pseudoOrthonormal covAmb Y x b ε hε hb]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [H.screenConnOp_def, funext hYscr, H.inducedMetric_screenProj_left]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- For a screen-valued vector field `Y`, `divScreen` coincides with the trace of
`u ↦ H.screenConnOp covAmb Y x (H.screenProj x u)`. -/
theorem divScreen_eq_trace_screenConnOp_of_screenProj_eq {Y : Π y : M, TangentSpace I y}
    (hYscr : ∀ y, H.screenProj y (Y y) = Y y) (x : M) :
    H.divScreen covAmb Y x =
      LinearMap.trace ℝ (TangentSpace I x) (((H.screenProj x).comp
        ((H.inducedConn covAmb (fun y ↦ H.screenProj y (Y y)) x).comp
          (H.screenProj x))).toLinearMap) := by simp only [divScreen_def, funext hYscr]; rfl

/-- **Induced covariant derivative of a tangent endomorphism field** $T \in \Gamma(\mathrm{End}(
TM))$: $(\nabla_u T) v = (((\nabla).\mathrm{hom}\ \nabla)\ T)_x\ u\ v$. -/
def covDerivEndo (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  ((H.inducedConn covAmb).hom (H.inducedConn covAmb)) T x

omit [T2Space M] in
/-- Unapplied definition of `H.covDerivEndo covAmb`. -/
theorem covDerivEndo_def (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) (x : M) :
    have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    H.covDerivEndo covAmb T x = ((H.inducedConn covAmb).hom (H.inducedConn covAmb)) T x := by rfl

omit [T2Space M] in
/-- Evaluation of `H.covDerivEndo covAmb` on an endomorphism field `T` and vector field `Y`
differentiable at `x`. -/
theorem covDerivEndo_apply_of_mdiffAt {T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    {Y : Π y : M, TangentSpace I y} {x : M}
    (hT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x)
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    H.covDerivEndo covAmb T x u (Y x) =
      H.inducedConn covAmb (fun y ↦ T y (Y y)) x u - T x (H.inducedConn covAmb Y x u) := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact (H.inducedConn covAmb).hom_apply (H.inducedConn covAmb) hT hY u

omit [T2Space M] in
/-- Pointwise evaluation of `H.covDerivEndo covAmb T x u v` via `FiberBundle.extend E v`. -/
theorem covDerivEndo_apply_eq_extend {T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    {x : M}
    (hT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x)
    (u v : TangentSpace I x) :
    H.covDerivEndo covAmb T x u v =
      H.inducedConn covAmb (fun y ↦ T y (extend E v y)) x u -
        T x (H.inducedConn covAmb (extend E v) x u) := by
  simpa using H.covDerivEndo_apply_of_mdiffAt covAmb hT (mdifferentiableAt_extend I E v) u

/-- Smoothness of `H.covDerivEndo covAmb T` whenever `T` and `covAmb` are smooth over Hausdorff
`N`. -/
theorem contMDiff_covDerivEndo [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    {T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (T x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) x
      (H.covDerivEndo covAmb T x)) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact (H.inducedConn covAmb).contMDiff_hom (H.inducedConn covAmb) hT

/-- **Induced endomorphism divergence** $\mathrm{div}^\nabla T(x) \in T_x M$, contracting
`(u, v) ↦ H.covDerivEndo covAmb T x u v` against `H.screenRadMetric`. -/
def divEndoInduced (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) (x : M) :
    TangentSpace I x :=
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  H.screenRadMetric.divEndo (H.inducedConn covAmb) T x

/-- Unapplied definition of `H.divEndoInduced covAmb`. -/
theorem divEndoInduced_def (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) (x : M) :
    have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    H.divEndoInduced covAmb T x = H.screenRadMetric.divEndo (H.inducedConn covAmb) T x := by rfl

/-- **Quasi-orthonormal frame formula for `divEndoInduced`**:
$\mathrm{div}^\nabla T(x) = (\nabla_{E_x} T) E_x + \sum_i \varepsilon_i (\nabla_{Z_i} T) Z_i$. -/
theorem divEndoInduced_eq_add_sum_pseudoOrthonormal
    (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)))
    (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, H.inducedMetric x (b i) (b j) = if i = j then ε i else 0) :
    H.divEndoInduced covAmb T x =
      H.covDerivEndo covAmb T x (H.radSec x) (H.radSec x) +
        ∑ i, ε i • H.covDerivEndo covAmb T x (b i) (b i) := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨hη, hB⟩ := H.screenRadBasis_pseudoOrthonormal_props x b ε hε hb
  rw [divEndoInduced_def, H.screenRadMetric.divEndo_eq_sum_pseudoOrthonormal
      (H.inducedConn covAmb) T x (H.screenRadBasis x b) (fun o ↦ o.elim 1 ε) hη hB,
    Fintype.sum_option]
  simp only [Option.elim_none, one_smul, H.screenRadBasis_none, Option.elim_some,
    H.screenRadBasis_some]; rfl

private def screenCovDerivEndoAux (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y)
    (Y : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (H.screenProj x).comp
    (H.inducedConn covAmb (fun y ↦ H.screenProj y (T y (H.screenProj y (Y y)))) x) -
    ((H.screenProj x).comp (T x)).comp
      ((H.screenProj x).comp (H.inducedConn covAmb (fun y ↦ H.screenProj y (Y y)) x))

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma tensorialAt_screenCovDerivEndoAux
    {T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {x : M}
    (hT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x) :
    TensorialAt I E (fun Y ↦ screenCovDerivEndoAux H covAmb T Y x) x where
  add {Y Z} hY hZ := by
    have hP := H.contMDiff_screenProj.mdifferentiable (by simp) x
    have hPY := hP.clm_bundle_apply hY; have hPZ := hP.clm_bundle_apply hZ
    have h1 : (fun y ↦ H.screenProj y (T y (H.screenProj y ((Y + Z) y)))) =
        (fun y ↦ H.screenProj y (T y (H.screenProj y (Y y)))) +
          fun y ↦ H.screenProj y (T y (H.screenProj y (Z y))) := funext fun _ ↦ by simp [map_add]
    have h2 : (fun y ↦ H.screenProj y ((Y + Z) y)) =
        (fun y ↦ H.screenProj y (Y y)) + fun y ↦ H.screenProj y (Z y) :=
      funext fun _ ↦ map_add _ _ _
    ext u
    simp only [screenCovDerivEndoAux, sub_apply, ContinuousLinearMap.comp_apply, h1, h2,
      (H.inducedConn covAmb).isCovariantDerivativeOnUniv.add
        (hP.clm_bundle_apply (hT.clm_bundle_apply hPY))
        (hP.clm_bundle_apply (hT.clm_bundle_apply hPZ)),
      (H.inducedConn covAmb).isCovariantDerivativeOnUniv.add hPY hPZ, add_apply, map_add]; abel
  smul {f Y} hf hY := by
    have hP := H.contMDiff_screenProj.mdifferentiable (by simp) x
    have hPY := hP.clm_bundle_apply hY
    have h1 : (fun y ↦ H.screenProj y (T y (H.screenProj y ((f • Y) y)))) =
        f • fun y ↦ H.screenProj y (T y (H.screenProj y (Y y))) :=
      funext fun _ ↦ by simp [map_smul]
    have h2 : (fun y ↦ H.screenProj y ((f • Y) y)) = f • fun y ↦ H.screenProj y (Y y) :=
      funext fun _ ↦ map_smul _ _ _
    ext u
    simp only [screenCovDerivEndoAux, sub_apply, ContinuousLinearMap.comp_apply, h1, h2,
      (H.inducedConn covAmb).isCovariantDerivativeOnUniv.leibniz
        (hP.clm_bundle_apply (hT.clm_bundle_apply hPY)) hf,
      (H.inducedConn covAmb).isCovariantDerivativeOnUniv.leibniz hPY hf,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      H.screenProj_idem]; module

/-- **Screen covariant derivative of a tangent endomorphism field** $T \in \Gamma(\mathrm{End}(
TM))$, characterized on differentiable sections $Y$ at $x$ by
$(\nabla^*_u T)(Y_x) = \nabla^*_u(T(PY)) - P_x(T_x(\nabla^*_u Y))$ and zero where $T$ is not
differentiable. -/
def screenCovDerivEndo (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x := by
  classical
  let _ := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
  exact if hT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x then
    (TensorialAt.mkHom (fun Y ↦ screenCovDerivEndoAux H covAmb T Y x) x
      (H.tensorialAt_screenCovDerivEndoAux covAmb hT)).flip
  else 0

omit [T2Space M] in
/-- Evaluation of `H.screenCovDerivEndo covAmb` on differentiable `T` and `Y` at `x`. -/
theorem screenCovDerivEndo_apply_of_mdiffAt
    {T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {Y : Π y : M, TangentSpace I y} {x : M}
    (hT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x)
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    H.screenCovDerivEndo covAmb T x u (Y x) =
      H.screenConnOp covAmb (fun y ↦ T y (H.screenProj y (Y y))) x u -
        H.screenProj x (T x (H.screenConnOp covAmb Y x u)) := by
  classical
  have hd : H.screenCovDerivEndo covAmb T x =
      (let _ := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
       (TensorialAt.mkHom (fun Y ↦ screenCovDerivEndoAux H covAmb T Y x) x
         (H.tensorialAt_screenCovDerivEndoAux covAmb hT)).flip) := by
    rw [screenCovDerivEndo, dite_eq_left hT]
  rw [hd]; simp only [ContinuousLinearMap.flip_apply, TensorialAt.mkHom_apply _ hY,
    screenCovDerivEndoAux, sub_apply, ContinuousLinearMap.comp_apply, screenConnOp_def]

omit [T2Space M] in
/-- Evaluation of `H.screenCovDerivEndo covAmb` on a screen-valued differentiable vector field `Y`
(`∀ y, H.screenProj y (Y y) = Y y`). -/
theorem screenCovDerivEndo_apply_of_screenProj_eq
    {T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {Y : Π y : M, TangentSpace I y} {x : M}
    (hT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x)
    (hY : MDiffAt (T% Y) x) (hYscr : ∀ y, H.screenProj y (Y y) = Y y) (u : TangentSpace I x) :
    H.screenCovDerivEndo covAmb T x u (Y x) =
      H.screenConnOp covAmb (fun y ↦ T y (Y y)) x u -
        H.screenProj x (T x (H.screenConnOp covAmb Y x u)) := by
  rw [H.screenCovDerivEndo_apply_of_mdiffAt covAmb hT hY u]; simp only [hYscr]

omit [T2Space M] in
/-- Pointwise evaluation of `H.screenCovDerivEndo covAmb T x u v` via `FiberBundle.extend E v`. -/
theorem screenCovDerivEndo_apply_eq_extend
    {T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {x : M}
    (hT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x)
    (u v : TangentSpace I x) :
    H.screenCovDerivEndo covAmb T x u v =
      H.screenConnOp covAmb (fun y ↦ T y (H.screenProj y (extend E v y))) x u -
        H.screenProj x (T x (H.screenConnOp covAmb (extend E v) x u)) := by
  simpa using H.screenCovDerivEndo_apply_of_mdiffAt covAmb hT (mdifferentiableAt_extend I E v) u

omit [T2Space M] in
@[simp, grind =] theorem screenCovDerivEndo_radSec_right
    (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) (x : M) (u : TangentSpace I x) :
    H.screenCovDerivEndo covAmb T x u (H.radSec x) = 0 := by
  classical
  by_cases hT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x
  · rw [H.screenCovDerivEndo_apply_of_mdiffAt covAmb hT
      (H.contMDiff_radSec.mdifferentiable (by simp) x) u]
    have h0₁ : (fun y ↦ H.screenProj y (T y (H.screenProj y (H.radSec y)))) = 0 :=
      funext fun _ ↦ by simp [H.screenProj_radSec]
    have h0₂ : (fun y ↦ H.screenProj y (H.radSec y)) = 0 := funext H.screenProj_radSec
    simp [screenConnOp_def, h0₁, h0₂, (H.inducedConn covAmb).zero]
  · rw [screenCovDerivEndo, dite_eq_right hT]; rfl

omit [T2Space M] in
@[simp, grind =] theorem screenCovDerivEndo_screenProj_right
    (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) (x : M) (u v : TangentSpace I x) :
    H.screenCovDerivEndo covAmb T x u (H.screenProj x v) = H.screenCovDerivEndo covAmb T x u v := by
  obtain ⟨c, hc⟩ := H.exists_eq_screenProj_add_smul_radSec x v
  conv_rhs => rw [hc]; simp [map_add, map_smul]

omit [T2Space M] in
@[simp, grind =] theorem screenProj_screenCovDerivEndo
    (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) (x : M) (u v : TangentSpace I x) :
    H.screenProj x (H.screenCovDerivEndo covAmb T x u v) = H.screenCovDerivEndo covAmb T x u v := by
  classical
  by_cases hT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x
  · rw [H.screenCovDerivEndo_apply_eq_extend covAmb hT u v, map_sub, H.screenProj_screenConnOp,
      H.screenProj_idem]
  · rw [screenCovDerivEndo, dite_eq_right hT]; simp

omit [T2Space M] in
@[simp, grind =] theorem radForm_screenCovDerivEndo
    (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) (x : M) (u v : TangentSpace I x) :
    H.radForm x (H.screenCovDerivEndo covAmb T x u v) = 0 := by
  rw [← H.screenProj_screenCovDerivEndo covAmb T x u v, H.radForm_screenProj]

omit [T2Space M] in
/-- **Screen projection of `covDerivEndo` on screen vectors**: when $T$ is screen-valued
(`∀ y w, H.screenProj y (T y w) = T y w`) and differentiable at $x$, and $P_x s = s$, one has
$P_x((\nabla_u T) s) = (\nabla^*_u T) s - C_x(u, s) T_x E_x$. -/
theorem screenProj_covDerivEndo_eq {T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {x : M}
    (hT : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x)
    (hTscr : ∀ (y : M) (w : TangentSpace I y), H.screenProj y (T y w) = T y w)
    (u s : TangentSpace I x) (hs : H.screenProj x s = s) :
    H.screenProj x (H.covDerivEndo covAmb T x u s) =
      H.screenCovDerivEndo covAmb T x u s - H.screenSecondFFC covAmb x u s • T x (H.radSec x) := by
  let S : Π y : M, TangentSpace I y := fun y ↦ H.screenProj y (extend E s y)
  have hS : MDiffAt (T% S) x :=
    (H.contMDiff_screenProj.mdifferentiable (by simp) x).clm_bundle_apply
      (mdifferentiableAt_extend I E s)
  have hSx : S x = s := by simp [S, hs]
  have hSscr (y : M) : H.screenProj y (S y) = S y := H.screenProj_idem y _
  have hgauss : H.inducedConn covAmb S x u =
      H.screenConnOp covAmb S x u + H.screenSecondFFC covAmb x u (S x) • H.radSec x := by
    simpa only [funext hSscr] using H.screen_gauss_eq covAmb hS u
  rw [← hSx, H.covDerivEndo_apply_of_mdiffAt covAmb hT hS u,
    H.screenCovDerivEndo_apply_of_screenProj_eq covAmb hT hS hSscr u, map_sub, hgauss, map_add,
    map_smul, map_add, map_smul, hTscr x (H.radSec x), H.screenConnOp_def,
    show (fun y ↦ H.screenProj y (S y)) = S from funext hSscr, hSx]
  simp only [hTscr]
  rw [show H.screenProj x (H.inducedConn covAmb (fun y ↦ T y (S y)) x u) =
      H.screenConnOp covAmb (fun y ↦ T y (S y)) x u by
    rw [H.screenConnOp_def]
    exact congrArg (fun f ↦ H.screenProj x (H.inducedConn covAmb f x u))
      (funext fun y ↦ (hTscr y (S y)).symm)]; abel

/-- **Screen endomorphism divergence** $\mathrm{div}^{\nabla^*} T(x) \in S(T_x M)$, contracting
`(u, v) ↦ H.screenCovDerivEndo covAmb T x (H.screenProj x u) v` against `H.screenRadMetric`. -/
def divEndoScreen (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) (x : M) :
    TangentSpace I x :=
  (H.screenRadMetric x).toBilinForm.metricContract (H.screenRadMetric.nondegenerate x)
    (((H.screenCovDerivEndo covAmb T x).comp (H.screenProj x)).toLinearMap₁₂)

/-- Unapplied definition of `H.divEndoScreen covAmb`. -/
theorem divEndoScreen_def (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) (x : M) :
    H.divEndoScreen covAmb T x = (H.screenRadMetric x).toBilinForm.metricContract
      (H.screenRadMetric.nondegenerate x)
      (((H.screenCovDerivEndo covAmb T x).comp (H.screenProj x)).toLinearMap₁₂) := by rfl

@[simp, grind =] theorem screenProj_divEndoScreen
    (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) (x : M) :
    H.screenProj x (H.divEndoScreen covAmb T x) = H.divEndoScreen covAmb T x := by
  rw [divEndoScreen_def]; change (H.screenProj x).toLinearMap _ = _
  rw [LinearMap.BilinForm.map_metricContract]; congr 1; ext u v
  exact H.screenProj_screenCovDerivEndo covAmb T x (H.screenProj x u) v

@[simp, grind =] theorem radForm_divEndoScreen
    (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) (x : M) :
    H.radForm x (H.divEndoScreen covAmb T x) = 0 := by
  rw [← H.screenProj_divEndoScreen covAmb T x, H.radForm_screenProj]

/-- **Quasi-orthonormal frame formula for `divEndoScreen`**:
$\mathrm{div}^{\nabla^*} T(x) = \sum_i \varepsilon_i (\nabla^*_{Z_i} T) Z_i$. -/
theorem divEndoScreen_eq_sum_pseudoOrthonormal
    (T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ)))
    (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, H.inducedMetric x (b i) (b j) = if i = j then ε i else 0) :
    H.divEndoScreen covAmb T x = ∑ i, ε i • H.screenCovDerivEndo covAmb T x (b i) (b i) := by
  obtain ⟨hη, hB⟩ := H.screenRadBasis_pseudoOrthonormal_props x b ε hε hb
  rw [divEndoScreen_def, LinearMap.BilinForm.metricContract_eq_sum_pseudoOrthonormal _
      (H.screenRadMetric.nondegenerate x) _ (H.screenRadBasis x b) (fun o ↦ o.elim 1 ε) hη
      (fun o₁ o₂ ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hB o₁ o₂),
    Fintype.sum_option]
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coeLMₛₗ_apply, ContinuousLinearMap.coe_coe, Option.elim_none, one_smul,
    H.screenRadBasis_none, Option.elim_some, H.screenRadBasis_some]
  change (H.screenCovDerivEndo covAmb T x (H.screenProj x (H.radSec x))) (H.radSec x) +
      ∑ i, ε i • H.screenCovDerivEndo covAmb T x (H.screenProj x (b i)) (b i) = _
  rw [H.screenProj_radSec, map_zero, zero_apply, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [H.screenProj_eq_self_of_mem_ker_radForm x (b i).2]

end Divergences

/-! ### 2. Levi-Civita and SSNM Divergence Shifts and Closed-Manifold Stokes Formula -/

section DivergenceStokes
variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N] {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}
  (H : HalfLightlikeSubmanifold I M J N gAmb)

private lemma divInduced_eq_divVec_screenRadMetric_aux
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (ηTan : TangentSpace I x → ℝ) (a₀ : ℝ)
    (htor : ∀ u : TangentSpace I x,
      H.inducedConn covAmb Y x u - H.inducedConn covAmb (extend E u) x (Y x) -
        mlieBracket I (extend E u) Y x = ηTan (Y x) • u - ηTan u • Y x)
    (hg : ∀ u : TangentSpace I x,
      mvfderiv I (fun y ↦ H.inducedMetric y (extend E u y) (extend E u y)) x (Y x) -
          2 * H.inducedMetric x (H.inducedConn covAmb (extend E u) x (Y x)) u =
        2 * H.secondFFB covAmb x (Y x) u * H.radForm x u -
          2 * ηTan u * H.inducedMetric x (Y x) u)
    (hlam : ∀ u : TangentSpace I x,
      mvfderiv I (fun y ↦ H.radForm y (extend E u y)) x (Y x) -
          H.radForm x (H.inducedConn covAmb (extend E u) x (Y x)) =
        -H.inducedMetric x (H.shapeN covAmb x (Y x)) u +
          H.formTau covAmb x (Y x) * H.radForm x u -
          a₀ * H.inducedMetric x (Y x) u - ηTan u * H.radForm x (Y x))
    (hBE : H.secondFFB covAmb x (Y x) (H.radSec x) = 0) :
    H.divInduced covAmb Y x =
      divVec H.screenRadMetric.leviCivitaConnection Y x +
        (Module.finrank ℝ E : ℝ) * ηTan (Y x) - H.formTau covAmb x (Y x) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let covSR := H.screenRadMetric.leviCivitaConnection
  have hLC_SR := H.screenRadMetric.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨b, ε, hε, hb⟩ := H.exists_screen_pseudoOrthonormalBasis x
  obtain ⟨hη, hB⟩ := H.screenRadBasis_pseudoOrthonormal_props x b ε hε hb
  let B := H.screenRadBasis x b
  have hdiff_pt (u : TangentSpace I x) (hu0 : u = H.radSec x ∨ H.radForm x u = 0) :
      H.screenRadMetric x (H.inducedConn covAmb Y x u) u - H.screenRadMetric x (covSR Y x u) u =
        ηTan (Y x) * H.screenRadMetric x u u - H.formTau covAmb x (Y x) * H.radForm x u ^ 2 := by
    let U := extend E u
    have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E u
    have hUx : U x = u := extend_apply_self ..
    have htor_SR : covSR Y x u - covSR U x (Y x) - mlieBracket I U Y x = 0 :=
      sub_eq_zero.mpr <| by
        simpa only [hUx] using (covSR.torsion_eq_zero_iff.mp hLC_SR.torsion) hU hY
    have hdiffV : H.inducedConn covAmb Y x u - covSR Y x u =
        H.inducedConn covAmb U x (Y x) - covSR U x (Y x) + (ηTan (Y x) • u - ηTan u • Y x) := by
      have h1 := htor u
      calc H.inducedConn covAmb Y x u - covSR Y x u
          = (H.inducedConn covAmb Y x u - H.inducedConn covAmb U x (Y x) - mlieBracket I U Y x) -
              (covSR Y x u - covSR U x (Y x) - mlieBracket I U Y x) +
              (H.inducedConn covAmb U x (Y x) - covSR U x (Y x)) := by abel
        _ = _ := by rw [h1, htor_SR, sub_zero]; abel
    have hmSR : mvfderiv I (fun y ↦ H.screenRadMetric y (U y) (U y)) x (Y x) =
        2 * (H.inducedMetric x (covSR U x (Y x)) u +
          H.radForm x (covSR U x (Y x)) * H.radForm x u) := by
      refine (hLC_SR.isMetricCompatible.mvfderiv_eq hU hU (Y x)).trans ?_
      rw [hUx, H.screenRadMetric_apply, H.screenRadMetric_apply, H.inducedMetric_comm x u _]; ring
    have hrad_diff := H.mdifferentiableAt_radForm_apply hU
    have hm_sq : mvfderiv I (fun y ↦ H.radForm y (U y) * H.radForm y (U y)) x (Y x) =
        2 * H.radForm x u * mvfderiv I (fun y ↦ H.radForm y (U y)) x (Y x) := by
      have hf : ((fun y ↦ H.radForm y (U y)) * fun y ↦ H.radForm y (U y)) =
          fun y ↦ H.radForm y (U y) * H.radForm y (U y) := funext fun _ ↦ Pi.mul_apply _ _ _
      have hmul := congrArg (· (Y x)) (mvfderiv_mul hrad_diff hrad_diff)
      rw [hf] at hmul; simp only [add_apply, smul_apply, smul_eq_mul, hUx] at hmul; rw [hmul]; ring
    have hm_sum : mvfderiv I (fun y ↦ H.screenRadMetric y (U y) (U y)) x (Y x) =
        mvfderiv I (fun y ↦ H.inducedMetric y (U y) (U y)) x (Y x) +
          mvfderiv I (fun y ↦ H.radForm y (U y) * H.radForm y (U y)) x (Y x) := by
      have hf : ((fun y ↦ H.inducedMetric y (U y) (U y)) +
          ((fun y ↦ H.radForm y (U y)) * fun y ↦ H.radForm y (U y))) =
          fun y ↦ H.screenRadMetric y (U y) (U y) :=
        funext fun y ↦ (H.screenRadMetric_apply y (U y) (U y)).symm
      have hadd := congrArg (· (Y x))
        (mvfderiv_add (H.mdifferentiableAt_inducedMetric_apply hU hU) (hrad_diff.mul hrad_diff))
      rw [hf] at hadd; exact hadd
    have hp := congrArg (fun v ↦ H.screenRadMetric x v u) hdiffV
    have hg0 := hg u; have hlam0 := hlam u
    simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
      H.screenRadMetric_apply] at hp
    rw [hmSR, hm_sq] at hm_sum
    have hbnd : H.radForm x u * H.inducedMetric x (H.shapeN covAmb x (Y x)) u -
        H.radForm x u * H.secondFFB covAmb x (Y x) u +
        a₀ * H.radForm x u * H.inducedMetric x (Y x) u = 0 := by
      rcases hu0 with rfl | hlamu
      · simp only [H.inducedMetric_radSec_right, hBE, mul_zero, sub_self, zero_add]
      · simp only [hlamu, zero_mul, mul_zero, sub_self, add_zero]
    dsimp only [U] at hm_sum hp
    simp only [H.screenRadMetric_apply, sq] at hp ⊢
    linear_combination hp - hm_sum / 2 - hg0 / 2 - H.radForm x u * hlam0 + hbnd
  have hd1 := divVec_eq_sum_pseudoOrthonormal (H.inducedConn covAmb) H.screenRadMetric Y x B
    (fun o ↦ o.elim 1 ε) hη hB
  have hd2 := divVec_eq_sum_pseudoOrthonormal covSR H.screenRadMetric Y x B
    (fun o ↦ o.elim 1 ε) hη hB
  rw [← H.divInduced_eq_divVec] at hd1
  have hsub : H.divInduced covAmb Y x - divVec covSR Y x =
      ∑ o : Option _, (o.elim 1 ε) *
        (ηTan (Y x) * H.screenRadMetric x (B o) (B o) -
          H.formTau covAmb x (Y x) * H.radForm x (B o) ^ 2) := by
    rw [hd1, hd2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    have ho : B o = H.radSec x ∨ H.radForm x (B o) = 0 := by
      cases o with
      | none => exact Or.inl (H.screenRadBasis_none x b)
      | some i => exact Or.inr (by simp [B])
    rw [← mul_sub, hdiff_pt (B o) ho]
  have hdim : Fintype.card (Option
      (Fin (Module.finrank ℝ (LinearMap.ker (H.radForm x : TangentSpace I x →ₗ[ℝ] ℝ))))) =
      Module.finrank ℝ E := by
    have hcomp := Submodule.finrank_add_eq_of_isCompl (H.isCompl_ker_radForm_radSpan x)
    have hE : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
    rw [finrank_span_singleton (H.radSec_ne_zero x), hE] at hcomp
    simpa [Fintype.card_option] using hcomp
  have hsum1 : ∑ o, (o.elim 1 ε) * (ηTan (Y x) * H.screenRadMetric x (B o) (B o)) =
      (Module.finrank ℝ E : ℝ) * ηTan (Y x) := by
    calc ∑ o, (o.elim 1 ε) * (ηTan (Y x) * H.screenRadMetric x (B o) (B o))
        = ∑ _o : Option (Fin _), ηTan (Y x) := Finset.sum_congr rfl fun o _ ↦ by
            have hsq : o.elim 1 ε * o.elim 1 ε = 1 := by simpa [sq] using hη o
            rw [hB o o, ite_eq_left rfl]; linear_combination ηTan (Y x) * hsq
      _ = (Module.finrank ℝ E : ℝ) * ηTan (Y x) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdim]
  have hsum2 : ∑ o, (o.elim 1 ε) * (H.formTau covAmb x (Y x) * H.radForm x (B o) ^ 2) =
      H.formTau covAmb x (Y x) := by
    rw [Fintype.sum_option]; simp [B, H.screenRadBasis_none, H.screenRadBasis_some]
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hsub
  rw [hsum1, hsum2] at hsub; linarith

/-- **Levi-Civita divergence comparison**: for a Levi-Civita connection `cov₀` of `(N, gAmb)`,
$\mathrm{div}^{\nabla^0} Y(x) = \mathrm{div}^{\nabla^{g_{\mathrm{sr}}}} Y(x) - \tau^0_x(Y_x)$. -/
theorem divInduced_eq_divVec_screenRadMetric_of_lc
    {cov₀ : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hLC : gAmb.IsLeviCivitaConnection cov₀) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) :
    H.divInduced cov₀ Y x =
      divVec H.screenRadMetric.leviCivitaConnection Y x - H.formTau cov₀ x (Y x) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hTF0 : (have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp);
      cov₀.IsTorsionFree) :=
    (cov₀.isTorsionFree_iff).mpr ((cov₀.torsion_eq_zero_iff).mp hLC.torsion)
  simpa only [mul_zero, add_zero] using H.divInduced_eq_divVec_screenRadMetric_aux cov₀ hY
    (fun _ ↦ 0) 0
    (fun u ↦ by
      have h := ((H.inducedConn cov₀).isTorsionFree_iff.mp
        (H.inducedConn_isTorsionFree hTF0)) (mdifferentiableAt_extend I E u) hY
      simpa only [extend_apply_self, zero_smul, sub_self] using sub_eq_zero.mpr h)
    (fun u ↦ by
      have h := H.mvfderiv_inducedMetric_of_isMetricCompatible hLC.isMetricCompatible
        (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E u) (Y x)
      simp only [extend_apply_self, H.inducedMetric_comm x u] at h; linarith)
    (fun u ↦ by
      have h := H.mvfderiv_radForm_of_isMetricCompatible hLC.isMetricCompatible
        (mdifferentiableAt_extend I E u) (Y x)
      simp only [extend_apply_self] at h; linarith)
    (H.secondFFB_radSec_right_of_isMetricCompatible hLC.isMetricCompatible x (Y x))

/-- **SSNM divergence comparison**: for a semi-symmetric non-metric connection `covAmb` of
`SAmb`, $\mathrm{div}^\nabla Y(x) = \mathrm{div}^{\nabla^{g_{\mathrm{sr}}}} Y(x) +
(\dim M)\,\eta(d\iota_x Y_x) - \tau_x(Y_x)$. -/
theorem divInduced_eq_divVec_screenRadMetric_of_ssnm
    {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) :
    H.divInduced covAmb Y x =
      divVec H.screenRadMetric.leviCivitaConnection Y x +
        (Module.finrank ℝ E : ℝ) * SAmb.η (H.imm x) (mfderiv I J H.imm x (Y x)) -
        H.formTau covAmb x (Y x) :=
  H.divInduced_eq_divVec_screenRadMetric_aux covAmb hY
    (fun u ↦ SAmb.η (H.imm x) (mfderiv I J H.imm x u)) (H.reebA SAmb x)
    (fun u ↦ by
      simpa only [extend_apply_self] using
        H.inducedConn_torsion_of_ssnm hSSNM (mdifferentiableAt_extend I E u) hY)
    (fun u ↦ by
      have h := H.mvfderiv_inducedMetric_of_ssnm hSSNM
        (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E u) (Y x)
      simp only [extend_apply_self, H.inducedMetric_comm x u] at h; linarith)
    (fun u ↦ by
      have h := H.mvfderiv_radForm_of_ssnm hSSNM (mdifferentiableAt_extend I E u) (Y x)
      simp only [extend_apply_self] at h; linarith)
    (H.secondFFB_radSec_right_of_ssnm hSSNM x (Y x))

/-- **Closed-manifold Stokes formula** for the induced connection of an ambient SSNM connection on
a compact boundaryless half-lightlike submanifold:
$\int_M \mathrm{div}^\nabla Y\, d\mu_M = \int_M ((\dim M)\,\eta(d\iota Y) - \tau(Y))\, d\mu_M$. -/
theorem integral_divInduced_of_ssnm [I.Boundaryless] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) :
    ∫ x, H.divInduced covAmb Y x ∂H.volumeMeasure =
      ∫ x, ((Module.finrank ℝ E : ℝ) * SAmb.η (H.imm x) (mfderiv I J H.imm x (Y x)) -
        H.formTau covAmb x (Y x)) ∂H.volumeMeasure := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hY1 : ContMDiff I I.tangent 1 (T% Y) := hY.of_le (by simp)
  rw [H.volumeMeasure_def]
  have hdiv_int : Integrable (divVec H.screenRadMetric.leviCivitaConnection Y)
      H.screenRadMetric.volume :=
    H.screenRadMetric.integrable_divVec hY1 (HasCompactSupport.of_compactSpace _)
  have hξpb : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F
      (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x (SAmb.ξ (H.imm x))) :=
    (Bundle.Pullback.contMDiff_iff H.imm H.imm.contMDiff).mpr
      ⟨contMDiff_id, SAmb.contMDiff_ξ_section.comp H.imm.contMDiff⟩
  have hη_cont : Continuous (fun x ↦ SAmb.η (H.imm x) (mfderiv I J H.imm x (Y x))) := by
    simpa only [SAmb.apply_ξ_left] using
      (H.contMDiff_gAmb_apply hξpb (H.contMDiff_mfderiv_section hY)).continuous
  have hτ_cont : Continuous (fun x ↦ H.formTau covAmb x (Y x)) := by
    have hτ := H.contMDiff_formTau covAmb
    have hpair : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ H.formTau covAmb x (Y x)) := fun x ↦ by
      simpa [Trivial.fiberBundle_trivializationAt'] using
        (contMDiffAt_totalSpace_iff.mp (hτ.clm_bundle_apply (F₂ := ℝ) (E₂ := Trivial M ℝ) hY x)).2
    exact hpair.continuous
  let f : M → ℝ := fun x ↦
    (Module.finrank ℝ E : ℝ) * SAmb.η (H.imm x) (mfderiv I J H.imm x (Y x)) -
      H.formTau covAmb x (Y x)
  have hf_int : Integrable f H.screenRadMetric.volume :=
    ((continuous_const.mul hη_cont).sub hτ_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq : (fun x ↦ H.divInduced covAmb Y x) =
      (fun x ↦ divVec H.screenRadMetric.leviCivitaConnection Y x + f x) :=
    funext fun x ↦ by
      simpa [f, add_sub_assoc] using
        H.divInduced_eq_divVec_screenRadMetric_of_ssnm hSSNM (hY.mdifferentiable (by simp) x)
  rw [heq, integral_add hdiv_int hf_int,
    H.screenRadMetric.integral_divVec_eq_zero_of_compactSpace hY1, zero_add]

/-- Zero-flux specialization of `integral_divInduced_of_ssnm`. -/
theorem integral_divInduced_eq_zero_of_ssnm_flux_eq_zero [I.Boundaryless] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    (hflux : ∫ x, ((Module.finrank ℝ E : ℝ) * SAmb.η (H.imm x) (mfderiv I J H.imm x (Y x)) -
      H.formTau covAmb x (Y x)) ∂H.volumeMeasure = 0) :
    ∫ x, H.divInduced covAmb Y x ∂H.volumeMeasure = 0 :=
  (H.integral_divInduced_of_ssnm hSSNM hY).trans hflux

end DivergenceStokes

/-! ### 3. Concrete 3D → 5D Tilted Half-Lightlike Model -/

section FlatModel5Witness

private def flatModel5Lin : (Fin 3 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ![u 0, 0, u 0, u 1, u 2]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }

private lemma flatModel5Lin_apply (u : Fin 3 → ℝ) :
    flatModel5Lin u = ![u 0, 0, u 0, u 1, u 2] := rfl

private def flatModel5Left : (Fin 5 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![v 0, v 3, v 4]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }

private def flatModel5Imm :
    C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 5 → ℝ), Fin 5 → ℝ⟯ :=
  ⟨flatModel5Lin, flatModel5Lin.contMDiff⟩

private lemma flatModel5Imm_mfderiv (x : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) flatModel5Imm x = flatModel5Lin :=
  flatModel5Lin.mfderiv_eq

private lemma flatModel5_pullback_const (s : Fin 5 → ℝ) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, Fin 5 → ℝ)) ∞
      (fun x : Fin 3 → ℝ ↦ TotalSpace.mk' (Fin 5 → ℝ)
        (E := (flatModel5Imm : (Fin 3 → ℝ) → (Fin 5 → ℝ)) *ᵖ
          (TangentSpace 𝓘(ℝ, Fin 5 → ℝ) : (Fin 5 → ℝ) → Type _)) x s) :=
  let hconst : ContMDiff 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent ∞
      (fun y : Fin 5 → ℝ ↦
        TotalSpace.mk' (Fin 5 → ℝ) (E := TangentSpace 𝓘(ℝ, Fin 5 → ℝ)) y s) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  (Bundle.Pullback.contMDiff_iff flatModel5Imm flatModel5Imm.contMDiff).mpr
    ⟨contMDiff_id, hconst.comp flatModel5Imm.contMDiff⟩

private lemma flatCosymplecticModel5_η_apply (x : Fin 5 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :
    flatCosymplecticModel5.η x u = (u : Fin 5 → ℝ) 4 := by
  rw [flatCosymplecticModel5_def]
  exact flatAlmostContact_η_apply (![-1, 1] : Fin 2 → ℝ) isCausal_sign5 x u

private lemma flatCosymplecticModel5_ξ_apply (x : Fin 5 → ℝ) :
    flatCosymplecticModel5.ξ x = ![0, 0, 0, 0, 1] := by
  have h : (flatAlmostContact (![-1, 1] : Fin 2 → ℝ) isCausal_sign5).ξ x =
      (Pi.single (Fin.last 4) 1 : Fin 5 → ℝ) :=
    flatAlmostContact_ξ (![-1, 1] : Fin 2 → ℝ) isCausal_sign5 x
  rw [flatCosymplecticModel5_def]
  refine h.trans ?_
  change (Pi.single (Fin.last 4) (1 : ℝ) : Fin 5 → ℝ) = ![0, 0, 0, 0, 1]
  ext i; fin_cases i <;> simp [Fin.ext_iff]

private lemma flatCosymplecticMetric5_vec_apply (x : Fin 5 → ℝ)
    (u v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :
    flatCosymplecticMetric5 x u v =
      -u 0 * v 0 - u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 :=
  (flatCosymplecticMetric5_apply x u v).trans (LinearMap.BilinForm.lightlikeModel5Bilin_apply u v)

private lemma flatModel5Imm_mfderiv_vec (x : Fin 3 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) flatModel5Imm x u : Fin 5 → ℝ) =
      ![(u : Fin 3 → ℝ) 0, 0, (u : Fin 3 → ℝ) 0, (u : Fin 3 → ℝ) 1, (u : Fin 3 → ℝ) 2] :=
  congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] (Fin 5 → ℝ) ↦ L u) (flatModel5Imm_mfderiv x)

/-- Smooth `1`-parameter family of `3`-dimensional tilted half-lightlike submanifolds
$(t, s, z) \mapsto (t, 0, t, s, z)$ inside `(Fin 5 → ℝ, flatCosymplecticMetric5)` with radical
field `(1, 0, 0)`, screen-transversal `W = (0, 1, 0, 0, 0)` ($\varepsilon = -1$), and null
transversal `N = (-(1 + a^2)/2, 0, (1 - a^2)/2, 0, a)`. -/
def flatModel5HalfLightlike (a : ℝ) :
    HalfLightlikeSubmanifold 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)
      𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ) flatCosymplecticMetric5 :=
  ofNullTransSec flatCosymplecticMetric5 flatModel5Imm
    (ContinuousLinearMap.HasLeftInverse.isImmersion
      ⟨flatModel5Left, fun u ↦ by ext i; fin_cases i <;> rfl⟩)
    (fun x : Fin 3 → ℝ ↦ (![1, 0, 0] : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x))
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const)
    (fun x : Fin 3 → ℝ ↦ (![0, 1, 0, 0, 0] : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (flatModel5Imm x)))
    (flatModel5_pullback_const ![0, 1, 0, 0, 0])
    (fun x : Fin 3 → ℝ ↦
      (![-(1 + a ^ 2) / 2, 0, (1 - a ^ 2) / 2, 0, a] :
        TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (flatModel5Imm x)))
    (flatModel5_pullback_const ![-(1 + a ^ 2) / 2, 0, (1 - a ^ 2) / 2, 0, a])
    (-1) (by norm_num) (by simp)
    (fun x u ↦ by
      have hE : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) flatModel5Imm x ![1, 0, 0] =
          (![1, 0, 1, 0, 0] : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (flatModel5Imm x)) := by
        refine (flatModel5Imm_mfderiv_vec x ![1, 0, 0]).trans ?_
        change (![1, 0, 1, 0, 0] : Fin 5 → ℝ) = ![1, 0, 1, 0, 0]; ext i; fin_cases i <;> rfl
      refine (congrArg (fun w ↦ flatCosymplecticMetric5 (flatModel5Imm x) w _) hE).trans ?_
      refine (flatCosymplecticMetric5_vec_apply (flatModel5Imm x) _ _).trans ?_
      rw [flatModel5Imm_mfderiv_vec]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one])
    (fun x u ↦ by
      refine (flatCosymplecticMetric5_vec_apply (flatModel5Imm x) _ _).trans ?_
      rw [flatModel5Imm_mfderiv_vec]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one])
    (fun x ↦ by
      refine (flatCosymplecticMetric5_vec_apply (flatModel5Imm x) _ _).trans ?_
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one])
    (fun x ↦ by
      have hE : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) flatModel5Imm x ![1, 0, 0] =
          (![1, 0, 1, 0, 0] : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (flatModel5Imm x)) := by
        refine (flatModel5Imm_mfderiv_vec x ![1, 0, 0]).trans ?_
        change (![1, 0, 1, 0, 0] : Fin 5 → ℝ) = ![1, 0, 1, 0, 0]; ext i; fin_cases i <;> rfl
      refine (congrArg (fun w ↦ flatCosymplecticMetric5 (flatModel5Imm x) w _) hE).trans ?_
      refine (flatCosymplecticMetric5_vec_apply (flatModel5Imm x) _ _).trans ?_
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
    (fun x ↦ by
      refine (flatCosymplecticMetric5_vec_apply (flatModel5Imm x) _ _).trans ?_
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
    (fun x ↦ by
      refine (flatCosymplecticMetric5_vec_apply (flatModel5Imm x) _ _).trans ?_
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one])

@[simp, grind =] theorem flatModel5HalfLightlike_nullTransSec (a : ℝ) (x : Fin 3 → ℝ) :
    (flatModel5HalfLightlike a).nullTransSec x = ![-(1 + a ^ 2) / 2, 0, (1 - a ^ 2) / 2, 0, a] :=
  nullTransSec_ofNullTransSec ..

@[simp, grind =] theorem flatModel5HalfLightlike_reebA (a : ℝ) (x : Fin 3 → ℝ) :
    (flatModel5HalfLightlike a).reebA flatCosymplecticModel5 x = a := by
  rw [reebA_apply, flatModel5HalfLightlike_nullTransSec]
  refine (flatCosymplecticModel5_η_apply ((flatModel5HalfLightlike a).imm x) _).trans ?_
  rfl

@[simp, grind =] theorem flatModel5HalfLightlike_reebB (a : ℝ) (x : Fin 3 → ℝ) :
    (flatModel5HalfLightlike a).reebB flatCosymplecticModel5 x = 0 := by
  rw [reebB_apply]
  refine (flatCosymplecticModel5_η_apply ((flatModel5HalfLightlike a).imm x) _).trans ?_
  refine (congrFun (flatModel5Imm_mfderiv_vec x ![1, 0, 0]) 4).trans ?_
  rfl

@[simp, grind =] theorem flatModel5HalfLightlike_reebE (a : ℝ) (x : Fin 3 → ℝ) :
    (flatModel5HalfLightlike a).reebE flatCosymplecticModel5 x = 0 := by
  rw [reebE_apply]
  refine mul_eq_zero.mpr (Or.inr ((flatCosymplecticModel5_η_apply _ _).trans ?_))
  rfl

@[simp, grind =] theorem flatModel5HalfLightlike_reebScreen (a : ℝ) (x : Fin 3 → ℝ) :
    (flatModel5HalfLightlike a).reebScreen flatCosymplecticModel5 x = ![-a, 0, 1] := by
  have hdec := (flatModel5HalfLightlike a).reeb_decomp_eq flatCosymplecticModel5 x
  rw [flatModel5HalfLightlike_reebA, flatModel5HalfLightlike_reebB,
    flatModel5HalfLightlike_reebE, zero_smul, zero_smul, add_zero, add_zero] at hdec
  refine (flatModel5HalfLightlike a).mfderiv_injective x ?_
  have hrad : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) (flatModel5HalfLightlike a).imm x
      ((flatModel5HalfLightlike a).radSec x) : Fin 5 → ℝ) = ![1, 0, 1, 0, 0] := by
    refine (flatModel5Imm_mfderiv_vec x ![1, 0, 0]).trans ?_
    change (![1, 0, 1, 0, 0] : Fin 5 → ℝ) = ![1, 0, 1, 0, 0]; ext i; fin_cases i <;> rfl
  have hL : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) (flatModel5HalfLightlike a).imm x
      ((flatModel5HalfLightlike a).reebScreen flatCosymplecticModel5 x) : Fin 5 → ℝ) =
      (![0, 0, 0, 0, 1] : Fin 5 → ℝ) - a • (![1, 0, 1, 0, 0] : Fin 5 → ℝ) := by
    rw [← hrad, ← flatCosymplecticModel5_ξ_apply ((flatModel5HalfLightlike a).imm x)]
    exact eq_sub_of_add_eq hdec.symm
  have hR : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) (flatModel5HalfLightlike a).imm x
      ![-a, 0, 1] : Fin 5 → ℝ) =
      (![0, 0, 0, 0, 1] : Fin 5 → ℝ) - a • (![1, 0, 1, 0, 0] : Fin 5 → ℝ) := by
    refine (flatModel5Imm_mfderiv_vec x ![-a, 0, 1]).trans ?_
    change (![-a, 0, -a, 0, 1] : Fin 5 → ℝ) = _; ext i; fin_cases i <;> simp
  exact hL.trans hR.symm

/-- On the tilted flat model `flatModel5HalfLightlike a` equipped with the ambient SSNM connection
of `flatCosymplecticModel5`, the constant tangent vector field `Y₀ = (0, 0, 1)` satisfies
`divInduced = 3` everywhere. -/
theorem divInduced_flatModel5HalfLightlike_ssnm (a : ℝ) (x : Fin 3 → ℝ) :
    (flatModel5HalfLightlike a).divInduced
        (flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5)
        (fun _ ↦ ![0, 0, 1]) x = 3 := by
  let H := flatModel5HalfLightlike a
  let covS := flatCosymplecticModel5.semiSymmetricNonMetricConn flatCosymplecticLC5
  let Y₀ : Π y : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y := fun _ ↦ ![0, 0, 1]
  have hlin : (H.inducedConn covS Y₀ x).toLinearMap = LinearMap.id := by
    ext u
    have hξeq : (fun y : Fin 3 → ℝ ↦ mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) H.imm y (Y₀ y)) =
        fun y ↦ flatCosymplecticModel5.ξ (H.imm y) := funext fun y ↦ by
      rw [flatCosymplecticModel5_ξ_apply]
      refine (flatModel5Imm_mfderiv_vec y ![0, 0, 1]).trans ?_
      change (![0, 0, 0, 0, 1] : Fin 5 → ℝ) = ![0, 0, 0, 0, 1]; ext i; fin_cases i <;> rfl
    have hpb : H.pullbackConn covS (fun y ↦ flatCosymplecticModel5.ξ (H.imm y)) x u =
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) H.imm x u := by
      rw [H.pullbackConn_comp_apply covS (H.imm.contMDiff.mdifferentiable (by simp) x)
        (flatCosymplecticModel5.mdifferentiableAt_ξ (H.imm x)) u,
        flatCosymplecticModel5.semiSymmetricNonMetricConn_apply, flatCosymplecticLC5_def,
        flatAlmostContactLC_apply, flatCosymplecticModel5.η_ξ, one_smul]
      have hconst : flatCosymplecticModel5.ξ = fun _ ↦ (![0, 0, 0, 0, 1] : Fin 5 → ℝ) :=
        funext flatCosymplecticModel5_ξ_apply
      let v : Fin 5 → ℝ := mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) H.imm x u
      let w : Fin 5 → ℝ := mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 5 → ℝ) H.imm x u
      have hfd : fderiv ℝ flatCosymplecticModel5.ξ (H.imm x) v = 0 := by
        rw [hconst, fderiv_const_apply]; rfl
      exact (congrArg (· + w) hfd).trans (zero_add w)
    change (H.inducedConn covS Y₀ x u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) = u
    rw [H.inducedConn_apply covS Y₀ x u, hξeq, hpb, H.ambientTanProj_mfderiv]
  change LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x)
    (H.inducedConn covS Y₀ x).toLinearMap = 3
  rw [hlin, LinearMap.trace_id]
  change (Module.finrank ℝ (Fin 3 → ℝ) : ℝ) = 3
  rw [Module.finrank_pi, Fintype.card_fin]; norm_num

end FlatModel5Witness

end HalfLightlikeSubmanifold

end Manifold
