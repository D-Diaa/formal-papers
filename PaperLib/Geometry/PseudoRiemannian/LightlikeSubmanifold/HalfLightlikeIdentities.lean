module

public import PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold.HalfLightlikeGauss
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Screen-Change Laws, Torsion Projections, and Pairing Identities on Half-Lightlike Submanifolds

This module develops structural transformation, torsion, and pairing identities for the
Duggal–Bejancu Gauss–Weingarten operators on a smooth half-lightlike submanifold
$\iota : M \to (N, \overline{g})$ of codimension `2`:

1. **Screen-independence and screen-change operator formulas**: screen-independence of
   `pullbackConn`, `inducedMetric`, `secondFFB`, and `secondFFD`, plus shifts for `radForm`,
   `ambientTanProj`, `inducedConn`, `shapeEStar`, and `formDelta` along `W_S`.
2. **Ambient torsion projection and symmetry of $B$ and $D$**: projects ambient torsion
   $\overline{T}(d\iota X, d\iota Y)$ for torsion-free and SSNM ambient connections.
3. **Metric-compatible and SSNM pairing identities**: covariant derivatives of `inducedMetric` and
   `radForm`, `formScreenTransSelf = 0`, two-term Weingarten equation for `W`, radical evaluations
   of $B, D$, and pairing/self-adjointness laws for `shapeEStar`, `shapeW`, `shapeN`, and
   `formDelta`.

All declarations in this module hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Set TauCeti.Manifold VectorField
open scoped BigOperators ContDiff Manifold Matrix Submodule Topology

noncomputable section

namespace Manifold

namespace HalfLightlikeSubmanifold

/-! ### 1. Screen-Independence and Screen-Change Transformation Laws -/

section ScreenChange
variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N] {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}
  (H : HalfLightlikeSubmanifold I M J N gAmb)
  (W_S : Π x : M, TangentSpace I x) (hWS : CMDiff ∞ (T% W_S))
  (hscr : ∀ x, H.screenProj x (W_S x) = W_S x)
  (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))

/-- Changing the screen distribution leaves `pullbackConn` unchanged. -/
@[simp, grind =] theorem pullbackConn_changeScreen :
    (H.changeScreen W_S hWS hscr).pullbackConn covAmb = H.pullbackConn covAmb := by
  rw [pullbackConn_eq_pullback, pullbackConn_eq_pullback]; rfl

omit [FiniteDimensional ℝ F] in
/-- Changing the screen distribution leaves `inducedMetric` unchanged. -/
@[simp, grind =] theorem inducedMetric_changeScreen (x : M) :
    (H.changeScreen W_S hWS hscr).inducedMetric x = H.inducedMetric x := rfl

/-- **Screen-independence of `secondFFB`**: $B$ is independent of the screen distribution. -/
@[simp, grind =] theorem secondFFB_changeScreen (x : M) :
    (H.changeScreen W_S hWS hscr).secondFFB covAmb x = H.secondFFB covAmb x := by
  ext u v; rw [(H.changeScreen W_S hWS hscr).secondFFB_apply_eq_extend covAmb x u v,
    H.secondFFB_apply_eq_extend covAmb x u v, pullbackConn_changeScreen]; rfl

/-- **Screen-independence of `secondFFD`**: $D$ is independent of the screen distribution. -/
@[simp, grind =] theorem secondFFD_changeScreen (x : M) :
    (H.changeScreen W_S hWS hscr).secondFFD covAmb x = H.secondFFD covAmb x := by
  ext u v; rw [(H.changeScreen W_S hWS hscr).secondFFD_apply_eq_extend covAmb x u v,
    H.secondFFD_apply_eq_extend covAmb x u v, pullbackConn_changeScreen]; rfl

/-- **Screen-change transformation of `radForm`**:
$\lambda'_x(u) = \lambda_x(u) + g_x(W_S(x), u)$. -/
theorem radForm_changeScreen_apply (x : M) (u : TangentSpace I x) :
    (H.changeScreen W_S hWS hscr).radForm x u =
      H.radForm x u + H.inducedMetric x (W_S x) u := by
  rw [(H.changeScreen W_S hWS hscr).radForm_apply, changeScreen_imm,
    H.nullTransSec_changeScreen W_S hWS hscr x]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
    H.apply_radSec_mfderiv, mul_zero, sub_zero, ← H.radForm_apply, ← H.inducedMetric_apply]

/-- **Screen-change transformation of `ambientTanProj`** (Duggal–Bejancu projection shift):
$\Pi'_x v = \Pi_x v + \overline{g}(v, d\iota_x E_x)
  \left(\frac{1}{2} g_x(W_S(x), W_S(x)) E_x - W_S(x)\right)$. -/
theorem ambientTanProj_changeScreen_apply (x : M) (v : TangentSpace J (H.imm x)) :
    (H.changeScreen W_S hWS hscr).ambientTanProj x v =
      H.ambientTanProj x v + gAmb (H.imm x) v (mfderiv I J H.imm x (H.radSec x)) •
        ((1 / 2 * H.inducedMetric x (W_S x) (W_S x)) • H.radSec x - W_S x) := by
  refine H.mfderiv_injective x ?_
  have hsub : mfderiv I J H.imm x ((H.changeScreen W_S hWS hscr).ambientTanProj x v) =
      v - gAmb (H.imm x) v (mfderiv I J H.imm x (H.radSec x)) •
          (H.nullTransSec x - (1 / 2 * H.inducedMetric x (W_S x) (W_S x)) •
            mfderiv I J H.imm x (H.radSec x) + mfderiv I J H.imm x (W_S x)) -
        (H.screenTransSign * gAmb (H.imm x) v (H.screenTransSec x)) • H.screenTransSec x := by
    have h0 := (H.changeScreen W_S hWS hscr).mfderiv_ambientTanProj_eq_sub x v
    rw [H.nullTransSec_changeScreen W_S hWS hscr x] at h0; exact h0
  rw [hsub, map_add, H.mfderiv_ambientTanProj_eq_sub, map_smul, map_sub, map_smul]; module

/-- **Screen-change transformation of `inducedConn`** (Duggal–Bejancu connection formula):
$\nabla'_u Y = \nabla_u Y + B_x(u, Y_x)\left(\frac{1}{2} g_x(W_S(x), W_S(x)) E_x - W_S(x)\right)$.
-/
theorem inducedConn_changeScreen_apply {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    (H.changeScreen W_S hWS hscr).inducedConn covAmb Y x u =
      H.inducedConn covAmb Y x u + H.secondFFB covAmb x u (Y x) •
        ((1 / 2 * H.inducedMetric x (W_S x) (W_S x)) • H.radSec x - W_S x) := by
  let sY : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J H.imm y (Y y)
  have h1 : (H.changeScreen W_S hWS hscr).inducedConn covAmb Y x u =
      (H.changeScreen W_S hWS hscr).ambientTanProj x (H.pullbackConn covAmb sY x u) := by
    rw [(H.changeScreen W_S hWS hscr).inducedConn_apply]
    change (H.changeScreen W_S hWS hscr).ambientTanProj x
      (((H.changeScreen W_S hWS hscr).pullbackConn covAmb) sY x u) = _
    rw [pullbackConn_changeScreen]; rfl
  let w : TangentSpace J (H.imm x) := H.pullbackConn covAmb sY x u
  rw [h1, show (H.changeScreen W_S hWS hscr).ambientTanProj x (H.pullbackConn covAmb sY x u) =
      (H.changeScreen W_S hWS hscr).ambientTanProj x w from rfl,
    H.ambientTanProj_changeScreen_apply W_S hWS hscr x w,
    ← (H.secondFFB_apply_of_mdiffAt covAmb hY u), ← H.inducedConn_apply covAmb Y x u]

/-- **Screen-change transformation of `shapeEStar`** whenever $B_x(u, E_x) = 0$:
$(A_E^*)' u = A_E^* u - g_x(W_S(x), A_E^* u) E_x$. -/
theorem shapeEStar_changeScreen_apply (x : M) {u : TangentSpace I x}
    (hB : H.secondFFB covAmb x u (H.radSec x) = 0) :
    (H.changeScreen W_S hWS hscr).shapeEStar covAmb x u =
      H.shapeEStar covAmb x u -
        H.inducedMetric x (W_S x) (H.shapeEStar covAmb x u) • H.radSec x := by
  have hconn : (H.changeScreen W_S hWS hscr).inducedConn covAmb H.radSec x u =
      H.inducedConn covAmb H.radSec x u := by
    rw [H.inducedConn_changeScreen_apply W_S hWS hscr covAmb
      (H.contMDiff_radSec.mdifferentiable (by simp) x) u, hB, zero_smul, add_zero]
  rw [(H.changeScreen W_S hWS hscr).shapeEStar_apply, changeScreen_radSec, hconn,
    changeScreen_screenProj_apply, H.rad_weingarten_eq covAmb x u]
  simp only [map_sub, map_neg, map_smul, H.screenProj_shapeEStar, H.screenProj_radSec,
    smul_zero, sub_zero, H.inducedMetric_radSec_right]; module

/-- **Duggal–Bejancu `secondFFB` form of `shapeEStar_changeScreen_apply`**: when $B_x(u, E_x) = 0$
and $g_x(A_E^* u, W_S(x)) = B_x(u, W_S(x))$, $(A_E^*)' u = A_E^* u - B_x(u, W_S(x)) E_x$. -/
theorem shapeEStar_changeScreen_eq_sub_secondFFB (x : M) {u : TangentSpace I x}
    (hB : H.secondFFB covAmb x u (H.radSec x) = 0)
    (hpair : H.inducedMetric x (H.shapeEStar covAmb x u) (W_S x) =
      H.secondFFB covAmb x u (W_S x)) :
    (H.changeScreen W_S hWS hscr).shapeEStar covAmb x u =
      H.shapeEStar covAmb x u - H.secondFFB covAmb x u (W_S x) • H.radSec x := by
  rw [H.shapeEStar_changeScreen_apply W_S hWS hscr covAmb x hB,
    H.inducedMetric_comm x (W_S x) (H.shapeEStar covAmb x u), hpair]

/-- **Screen-change transformation of `formDelta`** whenever $B_x(u, E_x) = 0$:
$\delta'_x(u) = \delta_x(u) + g_x(W_S(x), A_E^* u)$. -/
theorem formDelta_changeScreen_apply (x : M) {u : TangentSpace I x}
    (hB : H.secondFFB covAmb x u (H.radSec x) = 0) :
    (H.changeScreen W_S hWS hscr).formDelta covAmb x u =
      H.formDelta covAmb x u + H.inducedMetric x (W_S x) (H.shapeEStar covAmb x u) := by
  have hconn : (H.changeScreen W_S hWS hscr).inducedConn covAmb H.radSec x u =
      H.inducedConn covAmb H.radSec x u := by
    rw [H.inducedConn_changeScreen_apply W_S hWS hscr covAmb
      (H.contMDiff_radSec.mdifferentiable (by simp) x) u, hB, zero_smul, add_zero]
  rw [(H.changeScreen W_S hWS hscr).formDelta_apply, changeScreen_radSec, hconn,
    H.radForm_changeScreen_apply W_S hWS hscr x, neg_add, ← H.formDelta_apply]
  conv_lhs => rw [H.rad_weingarten_eq covAmb x u]
  rw [map_sub, map_neg, map_smul, H.inducedMetric_radSec_right, smul_zero, sub_zero, neg_neg]

end ScreenChange

/-! ### 2. Ambient Torsion Projection and Symmetry of `secondFFB` and `secondFFD` -/

section TorsionAndSymmetry
variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N] {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}
  (H : HalfLightlikeSubmanifold I M J N gAmb)
  (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))

omit [T2Space M] in
/-- **Pullback torsion identity** along `H.imm`: for any vector fields `X, Y` on `M` differentiable
at `x`, $\overline{\nabla}_{X_x}(d\iota Y) - \overline{\nabla}_{Y_x}(d\iota X) - d\iota_x([X, Y]_x)
= \overline{T}_{\iota(x)}(d\iota_x X_x, d\iota_x Y_x)$. -/
theorem pullbackConn_torsion_mfderiv_eq {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    id (α := TangentSpace J (H.imm x))
          (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (Y y)) x (X x)) -
        id (α := TangentSpace J (H.imm x))
          (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (X y)) x (Y x)) -
        mfderiv I J H.imm x (mlieBracket I X Y x) =
      (have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp);
      covAmb.torsion (H.imm x) (mfderiv I J H.imm x (X x)) (mfderiv I J H.imm x (Y x))) := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  set z₀ := H.imm x
  set e_N := trivializationAt F (TangentSpace J) z₀
  set bF := Module.finBasis ℝ F
  have hmem_chart : z₀ ∈ (chartAt HN z₀).source := mem_chart_source HN z₀
  have hmem_base : z₀ ∈ e_N.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) z₀
  let ψ : M → F := extChartAt J z₀ ∘ H.imm
  have hψ : ContMDiffAt I 𝓘(ℝ, F) ∞ ψ x :=
    (contMDiffAt_extChartAt' (I := J) (n := ∞) hmem_chart).comp x H.imm.contMDiff.contMDiffAt
  have hf_diff : MDiffAt H.imm x := H.imm.contMDiff.mdifferentiable (by simp) x
  have h_eq : ∀ᶠ y in 𝓝 x, ∀ w : TangentSpace I y,
      e_N.continuousLinearMapAt ℝ (H.imm y) (mfderiv I J H.imm y w) = mvfderiv I ψ y w := by
    have hpre : {y : M | H.imm y ∈ (chartAt HN z₀).source} ∈ 𝓝 x :=
      H.imm.contMDiff.continuous.continuousAt.preimage_mem_nhds
        ((chartAt HN z₀).open_source.mem_nhds hmem_chart)
    filter_upwards [hpre] with y hy_chart w
    have hy_diff : MDiffAt H.imm y := H.imm.contMDiff.mdifferentiable (by simp) y
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := J) (x₀ := z₀) (x := H.imm y)
      hy_chart]
    exact (mfderiv_comp_apply y (mdifferentiableAt_extChartAt hy_chart) hy_diff w).symm
  let sX : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J H.imm y (X y)
  let sY : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J H.imm y (Y y)
  have h_evX : (fun y ↦ e_N.continuousLinearMapAt ℝ (H.imm y) (sX y)) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I ψ y (X y) := h_eq.mono fun y hy ↦ hy (X y)
  have h_evY : (fun y ↦ e_N.continuousLinearMapAt ℝ (H.imm y) (sY y)) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I ψ y (Y y) := h_eq.mono fun y hy ↦ hy (Y y)
  apply (e_N.continuousLinearEquivAt ℝ z₀ hmem_base).injective
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem_base]
  change e_N.continuousLinearMapAt ℝ z₀
      (id (α := TangentSpace J z₀) (H.pullbackConn covAmb sY x (X x)) -
        id (α := TangentSpace J z₀) (H.pullbackConn covAmb sX x (Y x)) -
        mfderiv I J H.imm x (mlieBracket I X Y x)) =
    e_N.continuousLinearMapAt ℝ z₀
      (covAmb.torsion z₀ (mfderiv I J H.imm x (X x)) (mfderiv I J H.imm x (Y x)))
  rw [map_sub, map_sub]
  have hpbY : e_N.continuousLinearMapAt ℝ z₀
      (id (α := TangentSpace J z₀) (H.pullbackConn covAmb sY x (X x))) =
      mvfderiv I (fun y ↦ e_N.continuousLinearMapAt ℝ (H.imm y) (sY y)) x (X x) +
        christoffelMap bF (covAmb.isCovariantDerivativeOn (s := e_N.baseSet)) z₀
          (e_N.continuousLinearMapAt ℝ z₀ (sY x))
          (e_N.continuousLinearMapAt ℝ z₀ (mfderiv I J H.imm x (X x))) := by
    rw [H.pullbackConn_eq_pullback]
    exact continuousLinearMapAt_pullback_tangentSpace_apply covAmb H.imm e_N hmem_base hf_diff
      (H.mdifferentiableAt_mfderiv_section hY) (X x)
  have hpbX : e_N.continuousLinearMapAt ℝ z₀
      (id (α := TangentSpace J z₀) (H.pullbackConn covAmb sX x (Y x))) =
      mvfderiv I (fun y ↦ e_N.continuousLinearMapAt ℝ (H.imm y) (sX y)) x (Y x) +
        christoffelMap bF (covAmb.isCovariantDerivativeOn (s := e_N.baseSet)) z₀
          (e_N.continuousLinearMapAt ℝ z₀ (sX x))
          (e_N.continuousLinearMapAt ℝ z₀ (mfderiv I J H.imm x (Y x))) := by
    rw [H.pullbackConn_eq_pullback]
    exact continuousLinearMapAt_pullback_tangentSpace_apply covAmb H.imm e_N hmem_base hf_diff
      (H.mdifferentiableAt_mfderiv_section hX) (Y x)
  rw [hpbY, hpbX, h_evY.mvfderiv_eq, h_evX.mvfderiv_eq,
    h_eq.self_of_nhds (mlieBracket I X Y x), mvfderiv_mlieBracket hψ (by simp) hX hY]
  let u₀ : TangentSpace J z₀ := mfderiv I J H.imm x (X x)
  let v₀ : TangentSpace J z₀ := mfderiv I J H.imm x (Y x)
  let uF : F := e_N.continuousLinearMapAt ℝ z₀ u₀
  let vF : F := e_N.continuousLinearMapAt ℝ z₀ v₀
  let uExt : Π z : N, TangentSpace J z := fun z ↦ e_N.symm z uF
  let vExt : Π z : N, TangentSpace J z := fun z ↦ e_N.symm z vF
  have huExt : uExt z₀ = u₀ := by
    change e_N.symm z₀ (e_N.continuousLinearMapAt ℝ z₀ u₀) = u₀
    rw [e_N.continuousLinearMapAt_apply_of_mem ℝ hmem_base u₀, e_N.symm_apply_apply_mk hmem_base]
  have hvExt : vExt z₀ = v₀ := by
    change e_N.symm z₀ (e_N.continuousLinearMapAt ℝ z₀ v₀) = v₀
    rw [e_N.continuousLinearMapAt_apply_of_mem ℝ hmem_base v₀, e_N.symm_apply_apply_mk hmem_base]
  have huExt_eq : uExt = FiberBundle.extend F u₀ := by
    funext z; rw [extend_eq_trivializationAt_symm (I := J) (x := z₀) u₀]
    change e_N.symm z (e_N.continuousLinearMapAt ℝ z₀ u₀) = e_N.symm z u₀
    rw [continuousLinearMapAt_trivializationAt_self z₀]
  have hvExt_eq : vExt = FiberBundle.extend F v₀ := by
    funext z; rw [extend_eq_trivializationAt_symm (I := J) (x := z₀) v₀]
    change e_N.symm z (e_N.continuousLinearMapAt ℝ z₀ v₀) = e_N.symm z v₀
    rw [continuousLinearMapAt_trivializationAt_self z₀]
  have huExt_m : MDiffAt (T% uExt) z₀ := huExt_eq ▸ mdifferentiableAt_extend J F u₀
  have hvExt_m : MDiffAt (T% vExt) z₀ := hvExt_eq ▸ mdifferentiableAt_extend J F v₀
  have hbr0 : mlieBracket J uExt vExt z₀ = 0 :=
    mlieBracket_symm_trivializationAt z₀ (mem_extChartAt_source z₀) uF vF
  have htu : covAmb uExt z₀ v₀ =
      e_N.symm z₀ (christoffelMap bF (covAmb.isCovariantDerivativeOn (s := e_N.baseSet)) z₀
        uF vF) := by
    rw [huExt_eq]; simpa [uF, vF, e_N, z₀, continuousLinearMapAt_trivializationAt_self z₀,
      TangentBundle.trivializationAt_symm_apply_self] using
      covariantDerivative_extend_eq_christoffelMap (cov := covAmb) bF v₀ u₀
  have htv : covAmb vExt z₀ u₀ =
      e_N.symm z₀ (christoffelMap bF (covAmb.isCovariantDerivativeOn (s := e_N.baseSet)) z₀
        vF uF) := by
    rw [hvExt_eq]; simpa [uF, vF, e_N, z₀, continuousLinearMapAt_trivializationAt_self z₀,
      TangentBundle.trivializationAt_symm_apply_self] using
      covariantDerivative_extend_eq_christoffelMap (cov := covAmb) bF u₀ v₀
  have hsu : e_N.continuousLinearMapAt ℝ z₀ (sX x) = uF := rfl
  have hsv : e_N.continuousLinearMapAt ℝ z₀ (sY x) = vF := rfl
  have htor := covAmb.torsion_apply huExt_m hvExt_m
  rw [huExt, hvExt, hbr0, sub_zero] at htor
  have hclm_u : e_N.continuousLinearMapAt ℝ z₀ (covAmb uExt z₀ v₀) =
      christoffelMap bF (covAmb.isCovariantDerivativeOn (s := e_N.baseSet)) z₀ uF vF := by
    rw [htu, e_N.continuousLinearMapAt_apply_of_mem ℝ hmem_base, e_N.apply_mk_symm hmem_base]
  have hclm_v : e_N.continuousLinearMapAt ℝ z₀ (covAmb vExt z₀ u₀) =
      christoffelMap bF (covAmb.isCovariantDerivativeOn (s := e_N.baseSet)) z₀ vF uF := by
    rw [htv, e_N.continuousLinearMapAt_apply_of_mem ℝ hmem_base, e_N.apply_mk_symm hmem_base]
  change _ = e_N.continuousLinearMapAt ℝ z₀ (covAmb.torsion z₀ u₀ v₀)
  rw [htor, map_sub, hclm_v, hclm_u, hsu, hsv]; abel

omit [T2Space M] in
/-- **Gauss decomposition of the ambient torsion** along `H.imm`: decomposes
$\overline{T}(d\iota_x X_x, d\iota_x Y_x)$ into its tangential torsion part, $(B(X, Y) - B(Y, X))N$,
and $(D(X, Y) - D(Y, X))W$. -/
theorem torsion_mfderiv_decomp_eq {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    (have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp);
      covAmb.torsion (H.imm x) (mfderiv I J H.imm x (X x)) (mfderiv I J H.imm x (Y x))) =
      mfderiv I J H.imm x
          (H.inducedConn covAmb Y x (X x) - H.inducedConn covAmb X x (Y x) -
            mlieBracket I X Y x) +
        (H.secondFFB covAmb x (X x) (Y x) - H.secondFFB covAmb x (Y x) (X x)) • H.nullTransSec x +
        (H.secondFFD covAmb x (X x) (Y x) - H.secondFFD covAmb x (Y x) (X x)) •
          H.screenTransSec x := by
  have hpb := (H.pullbackConn_torsion_mfderiv_eq covAmb hX hY).symm
  rw [H.gauss_eq covAmb hY (X x), H.gauss_eq covAmb hX (Y x)] at hpb
  dsimp only [id_eq] at hpb; rw [hpb, map_sub, map_sub]; module

omit [T2Space M] in
/-- Tangential projection of the ambient torsion yields the torsion of `H.inducedConn covAmb` on
differentiable vector fields `X, Y`. -/
theorem inducedConn_torsion_eq_ambientTanProj {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    H.inducedConn covAmb Y x (X x) - H.inducedConn covAmb X x (Y x) - mlieBracket I X Y x =
      (have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp);
      H.ambientTanProj x
        (covAmb.torsion (H.imm x) (mfderiv I J H.imm x (X x)) (mfderiv I J H.imm x (Y x)))) :=
  ((H.eq_ambientTanProj_and_coeffs_iff x _ _ _ _).mp
    (H.torsion_mfderiv_decomp_eq covAmb hX hY)).1.symm

omit [T2Space M] in
/-- Pointwise formula for `(H.inducedConn covAmb).torsion x u v` as the tangential projection of
`covAmb.torsion (H.imm x) (mfderiv I J H.imm x u) (mfderiv I J H.imm x v)`. -/
theorem inducedConn_torsion_apply (x : M) (u v : TangentSpace I x) :
    (have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp);
      (H.inducedConn covAmb).torsion x u v) =
      (have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp);
      H.ambientTanProj x
        (covAmb.torsion (H.imm x) (mfderiv I J H.imm x u) (mfderiv I J H.imm x v))) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  rw [(H.inducedConn covAmb).torsion_apply_eq_extend u v,
    H.inducedConn_torsion_eq_ambientTanProj covAmb (mdifferentiableAt_extend I E u)
      (mdifferentiableAt_extend I E v), extend_apply_self, extend_apply_self]

omit [T2Space M] in
/-- Antisymmetric part of `secondFFB` in terms of the radical pairing of `covAmb.torsion`. -/
theorem secondFFB_sub_swap_eq_torsion (x : M) (u v : TangentSpace I x) :
    H.secondFFB covAmb x u v - H.secondFFB covAmb x v u =
      (have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp);
      gAmb (H.imm x) (covAmb.torsion (H.imm x) (mfderiv I J H.imm x u) (mfderiv I J H.imm x v))
        (mfderiv I J H.imm x (H.radSec x))) := by
  have h := ((H.eq_ambientTanProj_and_coeffs_iff x _ _ _ _).mp
    (H.torsion_mfderiv_decomp_eq covAmb (mdifferentiableAt_extend I E u)
      (mdifferentiableAt_extend I E v))).2.1
  simpa only [extend_apply_self] using h.symm

omit [T2Space M] in
/-- Antisymmetric part of `secondFFD` in terms of the screen-transversal pairing of
`covAmb.torsion`. -/
theorem secondFFD_sub_swap_eq_torsion (x : M) (u v : TangentSpace I x) :
    H.secondFFD covAmb x u v - H.secondFFD covAmb x v u =
      (have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp);
      H.screenTransSign * gAmb (H.imm x)
        (covAmb.torsion (H.imm x) (mfderiv I J H.imm x u) (mfderiv I J H.imm x v))
        (H.screenTransSec x)) := by
  have h := ((H.eq_ambientTanProj_and_coeffs_iff x _ _ _ _).mp
    (H.torsion_mfderiv_decomp_eq covAmb (mdifferentiableAt_extend I E u)
      (mdifferentiableAt_extend I E v))).2.2
  simpa only [extend_apply_self] using h.symm

omit [T2Space M] in
/-- **Torsion-freeness of `inducedConn`** when `covAmb` is torsion-free. -/
theorem inducedConn_isTorsionFree {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hTF : (have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp); covAmb.IsTorsionFree)) :
    (have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp);
    (H.inducedConn covAmb).IsTorsionFree) := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have htor0 : covAmb.torsion = 0 := (covAmb.isTorsionFree_iff_torsion_eq_zero).mp hTF
  refine (H.inducedConn covAmb).isTorsionFree_iff.mpr fun hX hY ↦ ?_
  have h := H.inducedConn_torsion_eq_ambientTanProj covAmb hX hY
  simp only [htor0, Pi.zero_apply, zero_apply, map_zero] at h; exact sub_eq_zero.mp h

omit [T2Space M] in
/-- Bundled `torsion = 0` form of `inducedConn_isTorsionFree`. -/
theorem inducedConn_torsion_eq_zero_of_isTorsionFree
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hTF : (have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp); covAmb.IsTorsionFree)) :
    (have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp);
    (H.inducedConn covAmb).torsion = 0) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact ((H.inducedConn covAmb).isTorsionFree_iff_torsion_eq_zero).mp
    (H.inducedConn_isTorsionFree hTF)

omit [T2Space M] in
/-- **Symmetry of `secondFFB`** for any torsion-free ambient connection. -/
theorem secondFFB_symm_of_isTorsionFree
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hTF : (have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp); covAmb.IsTorsionFree))
    (x : M) (u v : TangentSpace I x) :
    H.secondFFB covAmb x u v = H.secondFFB covAmb x v u := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have htor0 : covAmb.torsion = 0 := (covAmb.isTorsionFree_iff_torsion_eq_zero).mp hTF
  have h := H.secondFFB_sub_swap_eq_torsion covAmb x u v
  simp only [htor0, Pi.zero_apply, zero_apply, map_zero] at h; exact sub_eq_zero.mp h

omit [T2Space M] in
/-- **Symmetry of `secondFFD`** for any torsion-free ambient connection. -/
theorem secondFFD_symm_of_isTorsionFree
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hTF : (have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp); covAmb.IsTorsionFree))
    (x : M) (u v : TangentSpace I x) :
    H.secondFFD covAmb x u v = H.secondFFD covAmb x v u := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have htor0 : covAmb.torsion = 0 := (covAmb.isTorsionFree_iff_torsion_eq_zero).mp hTF
  have h := H.secondFFD_sub_swap_eq_torsion covAmb x u v
  simp only [htor0, Pi.zero_apply, zero_apply, map_zero, mul_zero] at h; exact sub_eq_zero.mp h

omit [T2Space M] in
private lemma torsion_apply_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (z : N) (u₀ v₀ : TangentSpace J z) :
    covAmb.torsion z u₀ v₀ = SAmb.η z v₀ • u₀ - SAmb.η z u₀ • v₀ := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  rw [covAmb.torsion_apply_eq_extend u₀ v₀,
    hSSNM.torsion_eq (mdifferentiableAt_extend J F u₀) (mdifferentiableAt_extend J F v₀),
    extend_apply_self, extend_apply_self]

omit [T2Space M] in
/-- **Induced semi-symmetric torsion formula** under a semi-symmetric non-metric ambient connection
(holding unconditionally without requiring $\xi$ to be tangent to $M$). -/
theorem inducedConn_torsion_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    {X Y : Π y : M, TangentSpace I y} {x : M} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    H.inducedConn covAmb Y x (X x) - H.inducedConn covAmb X x (Y x) - mlieBracket I X Y x =
      SAmb.η (H.imm x) (mfderiv I J H.imm x (Y x)) • X x -
        SAmb.η (H.imm x) (mfderiv I J H.imm x (X x)) • Y x := by
  have h1 := H.inducedConn_torsion_eq_ambientTanProj covAmb hX hY
  have h2 := torsion_apply_of_ssnm hSSNM (H.imm x) (mfderiv I J H.imm x (X x))
    (mfderiv I J H.imm x (Y x)); dsimp only at h1 h2
  rw [h1, h2, map_sub, map_smul, map_smul, H.ambientTanProj_mfderiv, H.ambientTanProj_mfderiv]

omit [T2Space M] in
/-- Pointwise `(H.inducedConn covAmb).torsion x u v` formula under a semi-symmetric non-metric
ambient connection. -/
theorem inducedConn_torsion_apply_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u v : TangentSpace I x) :
    (have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp);
      (H.inducedConn covAmb).torsion x u v) =
      SAmb.η (H.imm x) (mfderiv I J H.imm x v) • u -
        SAmb.η (H.imm x) (mfderiv I J H.imm x u) • v := by
  have h1 := H.inducedConn_torsion_apply covAmb x u v
  have h2 := torsion_apply_of_ssnm hSSNM (H.imm x) (mfderiv I J H.imm x u)
    (mfderiv I J H.imm x v); dsimp only at h1 h2
  rw [h1, h2, map_sub, map_smul, map_smul, H.ambientTanProj_mfderiv, H.ambientTanProj_mfderiv]

omit [T2Space M] in
/-- **Unconditional symmetry of `secondFFB`** under a semi-symmetric non-metric ambient connection
(without requiring $\xi$ to be tangent to $M$). -/
theorem secondFFB_symm_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u v : TangentSpace I x) :
    H.secondFFB covAmb x u v = H.secondFFB covAmb x v u := by
  have h := H.secondFFB_sub_swap_eq_torsion covAmb x u v
  have h2 := torsion_apply_of_ssnm hSSNM (H.imm x) (mfderiv I J H.imm x u)
    (mfderiv I J H.imm x v); dsimp only at h h2
  rw [h2, map_sub, map_smul, map_smul, sub_apply, smul_apply, smul_apply, H.apply_mfderiv_radSec,
    H.apply_mfderiv_radSec, smul_zero, smul_zero, sub_self] at h; exact sub_eq_zero.mp h

omit [T2Space M] in
/-- **Unconditional symmetry of `secondFFD`** under a semi-symmetric non-metric ambient connection
(without requiring $\xi$ to be tangent to $M$). -/
theorem secondFFD_symm_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u v : TangentSpace I x) :
    H.secondFFD covAmb x u v = H.secondFFD covAmb x v u := by
  have h := H.secondFFD_sub_swap_eq_torsion covAmb x u v
  have h2 := torsion_apply_of_ssnm hSSNM (H.imm x) (mfderiv I J H.imm x u)
    (mfderiv I J H.imm x v); dsimp only at h h2
  rw [h2, map_sub, map_smul, map_smul, sub_apply, smul_apply, smul_apply,
    H.apply_mfderiv_screenTransSec, H.apply_mfderiv_screenTransSec, smul_zero, smul_zero,
    sub_self, mul_zero] at h; exact sub_eq_zero.mp h

end TorsionAndSymmetry

/-! ### 3. Metric-Compatible and SSNM Pairing Identities -/

section PairingIdentities
variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N] {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}
  (H : HalfLightlikeSubmanifold I M J N gAmb)

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
private lemma mdifferentiableAt_comp_imm_section {σ : Π z : N, TangentSpace J z} {x : M}
    (hσ : MDiffAt (T% σ) (H.imm x)) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F
      (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y (σ (H.imm y))) x := by
  let s : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y := fun y ↦ σ (H.imm y)
  have hlift : MDifferentiableAt I (J.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := TangentSpace J) (H.imm y) (s y)) x :=
    hσ.comp x (H.imm.contMDiff.mdifferentiable (by simp) x)
  change MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (s y)) x
  rw [mdifferentiableAt_section]; rw [mdifferentiableAt_totalSpace] at hlift; exact hlift.2

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma mvfderiv_gAmb_sub_pullbackConn_eq
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    {s₁ s₂ : Π y : M, TangentSpace J (H.imm y)} {x : M}
    (hs₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F
      (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₁ y)) x)
    (hs₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F
      (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₂ y)) x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ gAmb (H.imm y) (s₁ y) (s₂ y)) x u -
        gAmb (H.imm x) (H.pullbackConn covAmb s₁ x u) (s₂ x) -
        gAmb (H.imm x) (s₁ x) (H.pullbackConn covAmb s₂ x u) =
      (have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
      have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
      have : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
        TangentBundle.contMDiffVectorBundle
      covAmb.derivBilinearTensor (fun z ↦ gAmb z) (H.imm x) (s₁ x) (s₂ x)
        (mfderiv I J H.imm x u)) := by
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let bPull : (y : M) → ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y →L[ℝ]
      ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y →L[ℝ] ℝ := fun y ↦ gAmb (H.imm y)
  have hbPull : ∀ ⦃σ τ : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y⦄,
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F
        (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y (σ y)) x →
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F
        (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y (τ y)) x →
      MDiffAt (fun y ↦ bPull y (σ y) (τ y)) x :=
    fun _ _ hσ hτ ↦ H.mdifferentiableAt_gAmb_apply hσ hτ
  have hlhs := (H.pullbackConn covAmb).derivBilinearTensor_apply hbPull hs₁ hs₂ u
  let σ : Π z : N, TangentSpace J z := extend F (s₁ x)
  let τ : Π z : N, TangentSpace J z := extend F (s₂ x)
  have hσ : MDiffAt (T% σ) (H.imm x) := mdifferentiableAt_extend J F (s₁ x)
  have hτ : MDiffAt (T% τ) (H.imm x) := mdifferentiableAt_extend J F (s₂ x)
  have hext := (H.pullbackConn covAmb).derivBilinearTensor_apply hbPull
    (H.mdifferentiableAt_comp_imm_section hσ) (H.mdifferentiableAt_comp_imm_section hτ) u
  have hσx : σ (H.imm x) = s₁ x := extend_apply_self F (s₁ x)
  have hτx : τ (H.imm x) = s₂ x := extend_apply_self F (s₂ x)
  rw [hσx, hτx] at hext
  have hf_diff : MDiffAt H.imm x := H.imm.contMDiff.mdifferentiable (by simp) x
  have hchain : mvfderiv I (fun y ↦ bPull y (σ (H.imm y)) (τ (H.imm y))) x u =
      mvfderiv J (fun z ↦ gAmb z (σ z) (τ z)) (H.imm x) (mfderiv I J H.imm x u) :=
    mvfderiv_comp_apply x (gAmb.mdifferentiableAt_apply hσ hτ) hf_diff u
  have hrhs := covAmb.derivBilinearTensor_apply (fun _ _ ↦ gAmb.mdifferentiableAt_apply) hσ hτ
    (mfderiv I J H.imm x u)
  rw [hσx, hτx] at hrhs
  refine hlhs.symm.trans (hext.trans ?_)
  change mvfderiv I (fun y ↦ bPull y (σ (H.imm y)) (τ (H.imm y))) x u -
      gAmb (H.imm x) (H.pullbackConn covAmb (fun y ↦ σ (H.imm y)) x u :
        TangentSpace J (H.imm x)) (s₂ x) -
      gAmb (H.imm x) (s₁ x) (H.pullbackConn covAmb (fun y ↦ τ (H.imm y)) x u :
        TangentSpace J (H.imm x)) = _
  rw [hchain, H.pullbackConn_comp_apply covAmb hf_diff hσ u,
    H.pullbackConn_comp_apply covAmb hf_diff hτ u]
  exact hrhs.symm

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Product rule for `gAmb` along `H.pullbackConn covAmb` when `gAmb.IsMetricCompatible covAmb`. -/
theorem mvfderiv_gAmb_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) {s₁ s₂ : Π y : M, TangentSpace J (H.imm y)} {x : M}
    (hs₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F
      (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₁ y)) x)
    (hs₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F
      (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₂ y)) x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ gAmb (H.imm y) (s₁ y) (s₂ y)) x u =
      gAmb (H.imm x) (H.pullbackConn covAmb s₁ x u) (s₂ x) +
        gAmb (H.imm x) (s₁ x) (H.pullbackConn covAmb s₂ x u) := by
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have h0 : covAmb.derivBilinearTensor (fun z ↦ gAmb z) (H.imm x) = 0 :=
    (gAmb.isMetricCompatible_iff_derivBilinearTensor_eq_zero.mp hMC) (H.imm x)
  have hm := H.mvfderiv_gAmb_sub_pullbackConn_eq covAmb hs₁ hs₂ u
  dsimp only at hm
  rw [h0, zero_apply, zero_apply, zero_apply, sub_sub, sub_eq_zero] at hm
  exact hm

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Non-metricity derivative law for `gAmb` along `H.pullbackConn covAmb` under an ambient
semi-symmetric non-metric connection. -/
theorem mvfderiv_gAmb_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    {s₁ s₂ : Π y : M, TangentSpace J (H.imm y)} {x : M}
    (hs₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F
      (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₁ y)) x)
    (hs₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F
      (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₂ y)) x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ gAmb (H.imm y) (s₁ y) (s₂ y)) x u -
        gAmb (H.imm x) (H.pullbackConn covAmb s₁ x u) (s₂ x) -
        gAmb (H.imm x) (s₁ x) (H.pullbackConn covAmb s₂ x u) =
      -SAmb.η (H.imm x) (s₁ x) * gAmb (H.imm x) (mfderiv I J H.imm x u) (s₂ x) -
        SAmb.η (H.imm x) (s₂ x) * gAmb (H.imm x) (mfderiv I J H.imm x u) (s₁ x) :=
  (H.mvfderiv_gAmb_sub_pullbackConn_eq covAmb hs₁ hs₂ u).trans
    (hSSNM.derivBilinearTensor_eq (H.imm x) (mfderiv I J H.imm x u) (s₁ x) (s₂ x))

/-! #### 3.1. Induced Metric and Radical `1`-Form Covariant Derivatives -/

omit [T2Space M] in
private lemma mvfderiv_inducedMetric_aux
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    {Y Z : Π y : M, TangentSpace I y} {x : M} (η₀ : TangentSpace J (H.imm x) → ℝ)
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (u : TangentSpace I x)
    (hm : mvfderiv I (fun y ↦ gAmb (H.imm y) (mfderiv I J H.imm y (Y y))
        (mfderiv I J H.imm y (Z y))) x u -
      gAmb (H.imm x) (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (Y y)) x u)
        (mfderiv I J H.imm x (Z x)) -
      gAmb (H.imm x) (mfderiv I J H.imm x (Y x))
        (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (Z y)) x u) =
      -η₀ (mfderiv I J H.imm x (Y x)) * H.inducedMetric x u (Z x) -
        η₀ (mfderiv I J H.imm x (Z x)) * H.inducedMetric x u (Y x)) :
    mvfderiv I (fun y ↦ H.inducedMetric y (Y y) (Z y)) x u -
        H.inducedMetric x (H.inducedConn covAmb Y x u) (Z x) -
        H.inducedMetric x (Y x) (H.inducedConn covAmb Z x u) =
      H.secondFFB covAmb x u (Y x) * H.radForm x (Z x) +
        H.secondFFB covAmb x u (Z x) * H.radForm x (Y x) -
        η₀ (mfderiv I J H.imm x (Y x)) * H.inducedMetric x u (Z x) -
        η₀ (mfderiv I J H.imm x (Z x)) * H.inducedMetric x u (Y x) := by
  have hfn : mvfderiv I (fun y ↦ gAmb (H.imm y) (mfderiv I J H.imm y (Y y))
      (mfderiv I J H.imm y (Z y))) x u = mvfderiv I (fun y ↦ H.inducedMetric y (Y y) (Z y)) x u :=
    rfl
  rw [hfn, H.gauss_eq covAmb hY u, H.gauss_eq covAmb hZ u] at hm
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, H.apply_screenTransSec_mfderiv,
    H.apply_mfderiv_screenTransSec, mul_zero, add_zero, ← H.radForm_apply, ← H.radForm_apply_symm,
    ← H.inducedMetric_apply] at hm
  linear_combination hm

omit [T2Space M] in
/-- **Induced metric covariant derivative** for a $\overline{g}$-compatible ambient connection:
$(\nabla_u g)_x(Y_x, Z_x) = B_x(u, Y_x)\lambda_x(Z_x) + B_x(u, Z_x)\lambda_x(Y_x)$. -/
theorem mvfderiv_inducedMetric_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) {Y Z : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ H.inducedMetric y (Y y) (Z y)) x u -
        H.inducedMetric x (H.inducedConn covAmb Y x u) (Z x) -
        H.inducedMetric x (Y x) (H.inducedConn covAmb Z x u) =
      H.secondFFB covAmb x u (Y x) * H.radForm x (Z x) +
        H.secondFFB covAmb x u (Z x) * H.radForm x (Y x) := by
  have h := H.mvfderiv_inducedMetric_aux covAmb (fun _ ↦ 0) hY hZ u (by
    rw [H.mvfderiv_gAmb_of_isMetricCompatible hMC (H.mdifferentiableAt_mfderiv_section hY)
      (H.mdifferentiableAt_mfderiv_section hZ) u]; ring)
  simpa using h

omit [T2Space M] in
/-- Bundled `derivBilinearTensor` form of `mvfderiv_inducedMetric_of_isMetricCompatible`. -/
theorem derivBilinearTensor_inducedMetric_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) (x : M) (u v w : TangentSpace I x) :
    (have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    (H.inducedConn covAmb).derivBilinearTensor H.inducedMetric x v w u) =
      H.secondFFB covAmb x u v * H.radForm x w + H.secondFFB covAmb x u w * H.radForm x v := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  rw [(H.inducedConn covAmb).derivBilinearTensor_apply_eq_extend
    (fun _ _ hσ hτ ↦ H.mdifferentiableAt_inducedMetric_apply hσ hτ) v w u]
  simpa only [extend_apply_self] using H.mvfderiv_inducedMetric_of_isMetricCompatible hMC
    (mdifferentiableAt_extend I E v) (mdifferentiableAt_extend I E w) u

omit [T2Space M] in
/-- **Induced metric covariant derivative** under a semi-symmetric non-metric ambient connection:
$(\nabla_u g)(Y, Z) = B(u, Y)\lambda(Z) + B(u, Z)\lambda(Y) - \eta(d\iota Y)g(u, Z)
- \eta(d\iota Z)g(u, Y)$. -/
theorem mvfderiv_inducedMetric_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) {Y Z : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ H.inducedMetric y (Y y) (Z y)) x u -
        H.inducedMetric x (H.inducedConn covAmb Y x u) (Z x) -
        H.inducedMetric x (Y x) (H.inducedConn covAmb Z x u) =
      H.secondFFB covAmb x u (Y x) * H.radForm x (Z x) +
        H.secondFFB covAmb x u (Z x) * H.radForm x (Y x) -
        SAmb.η (H.imm x) (mfderiv I J H.imm x (Y x)) * H.inducedMetric x u (Z x) -
        SAmb.η (H.imm x) (mfderiv I J H.imm x (Z x)) * H.inducedMetric x u (Y x) :=
  H.mvfderiv_inducedMetric_aux covAmb (SAmb.η (H.imm x)) hY hZ u
    (H.mvfderiv_gAmb_of_ssnm hSSNM (H.mdifferentiableAt_mfderiv_section hY)
      (H.mdifferentiableAt_mfderiv_section hZ) u)

omit [T2Space M] in
/-- Bundled `derivBilinearTensor` form of `mvfderiv_inducedMetric_of_ssnm`. -/
theorem derivBilinearTensor_inducedMetric_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u v w : TangentSpace I x) :
    (have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    (H.inducedConn covAmb).derivBilinearTensor H.inducedMetric x v w u) =
      H.secondFFB covAmb x u v * H.radForm x w + H.secondFFB covAmb x u w * H.radForm x v -
        SAmb.η (H.imm x) (mfderiv I J H.imm x v) * H.inducedMetric x u w -
        SAmb.η (H.imm x) (mfderiv I J H.imm x w) * H.inducedMetric x u v := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  rw [(H.inducedConn covAmb).derivBilinearTensor_apply_eq_extend
    (fun _ _ hσ hτ ↦ H.mdifferentiableAt_inducedMetric_apply hσ hτ) v w u]
  simpa only [extend_apply_self] using H.mvfderiv_inducedMetric_of_ssnm hSSNM
    (mdifferentiableAt_extend I E v) (mdifferentiableAt_extend I E w) u

omit [T2Space M] in
private lemma mvfderiv_radForm_aux
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    {Y : Π y : M, TangentSpace I y} {x : M} (η₀ : TangentSpace J (H.imm x) → ℝ)
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x)
    (hm : mvfderiv I (fun y ↦ gAmb (H.imm y) (H.nullTransSec y) (mfderiv I J H.imm y (Y y))) x u -
      gAmb (H.imm x) (H.pullbackConn covAmb H.nullTransSec x u) (mfderiv I J H.imm x (Y x)) -
      gAmb (H.imm x) (H.nullTransSec x)
        (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (Y y)) x u) =
      -η₀ (H.nullTransSec x) * H.inducedMetric x u (Y x) -
        η₀ (mfderiv I J H.imm x (Y x)) * H.radForm x u) :
    mvfderiv I (fun y ↦ H.radForm y (Y y)) x u - H.radForm x (H.inducedConn covAmb Y x u) =
      -H.inducedMetric x (H.shapeN covAmb x u) (Y x) + H.formTau covAmb x u * H.radForm x (Y x) -
        η₀ (H.nullTransSec x) * H.inducedMetric x u (Y x) -
        η₀ (mfderiv I J H.imm x (Y x)) * H.radForm x u := by
  have hfn : mvfderiv I (fun y ↦ gAmb (H.imm y) (H.nullTransSec y)
      (mfderiv I J H.imm y (Y y))) x u = mvfderiv I (fun y ↦ H.radForm y (Y y)) x u := rfl
  rw [hfn, H.weingarten_nullTransSec_eq covAmb x u, H.gauss_eq covAmb hY u] at hm
  simp only [map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply, smul_eq_mul,
    H.apply_screenTransSec_mfderiv, H.apply_nullTransSec_self, H.apply_nullTransSec_screenTransSec,
    mul_zero, add_zero, ← H.radForm_apply, ← H.inducedMetric_apply] at hm
  linear_combination hm

/-- **Covariant derivative of `radForm`** for a $\overline{g}$-compatible ambient connection:
$d(\lambda(Y))_x(u) - \lambda_x(\nabla_u Y) = -g_x(A_N u, Y_x) + \tau_x(u)\lambda_x(Y_x)$. -/
theorem mvfderiv_radForm_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ H.radForm y (Y y)) x u - H.radForm x (H.inducedConn covAmb Y x u) =
      -H.inducedMetric x (H.shapeN covAmb x u) (Y x) +
        H.formTau covAmb x u * H.radForm x (Y x) := by
  have hN := H.contMDiff_nullTransSec.mdifferentiable (by simp) x
  have h := H.mvfderiv_radForm_aux covAmb (fun _ ↦ 0) hY u (by
    rw [H.mvfderiv_gAmb_of_isMetricCompatible hMC hN (H.mdifferentiableAt_mfderiv_section hY) u]
    ring)
  simpa using h

/-- **Covariant derivative of `radForm`** under a semi-symmetric non-metric ambient connection:
$d(\lambda(Y))_x(u) - \lambda_x(\nabla_u Y) = -g_x(A_N u, Y_x) + \tau_x(u)\lambda_x(Y_x)
- a(x)g_x(u, Y_x) - \eta(d\iota_x Y_x)\lambda_x(u)$. -/
theorem mvfderiv_radForm_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ H.radForm y (Y y)) x u - H.radForm x (H.inducedConn covAmb Y x u) =
      -H.inducedMetric x (H.shapeN covAmb x u) (Y x) +
        H.formTau covAmb x u * H.radForm x (Y x) -
        H.reebA SAmb x * H.inducedMetric x u (Y x) -
        SAmb.η (H.imm x) (mfderiv I J H.imm x (Y x)) * H.radForm x u := by
  have hN := H.contMDiff_nullTransSec.mdifferentiable (by simp) x
  have hm := H.mvfderiv_gAmb_of_ssnm hSSNM hN (H.mdifferentiableAt_mfderiv_section hY) u
  rw [← H.inducedMetric_apply, ← H.radForm_apply_symm] at hm
  have h := H.mvfderiv_radForm_aux covAmb (SAmb.η (H.imm x)) hY u hm
  simpa only [H.reebA_apply] using h

/-! #### 3.2. Vanishing of `formScreenTransSelf` (`ω^W = 0`) and Reduced Weingarten Equation -/

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma formScreenTransSelf_eq_zero_aux
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) (x : M) (u : TangentSpace I x)
    (h0 : gAmb (H.imm x) (H.pullbackConn covAmb H.screenTransSec x u) (H.screenTransSec x) +
      gAmb (H.imm x) (H.screenTransSec x) (H.pullbackConn covAmb H.screenTransSec x u) = 0) :
    H.formScreenTransSelf covAmb x u = 0 := by
  have hcomm := gAmb.apply_comm (H.imm x) (H.screenTransSec x)
    (H.pullbackConn covAmb H.screenTransSec x u)
  rw [H.formScreenTransSelf_apply]
  have hp : gAmb (H.imm x) (H.pullbackConn covAmb H.screenTransSec x u) (H.screenTransSec x) = 0 :=
    by linarith
  rw [hp, mul_zero]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Vanishing of `formScreenTransSelf`** ($\omega^W = 0$) for any $\overline{g}$-compatible
ambient connection. -/
theorem formScreenTransSelf_eq_zero_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) (x : M) (u : TangentSpace I x) :
    H.formScreenTransSelf covAmb x u = 0 := by
  have hW := H.contMDiff_screenTransSec.mdifferentiable (by simp) x
  have hm := H.mvfderiv_gAmb_of_isMetricCompatible hMC hW hW u
  rw [show (fun y ↦ gAmb (H.imm y) (H.screenTransSec y) (H.screenTransSec y)) = fun _ ↦
    H.screenTransSign from funext H.apply_screenTransSec_self, mvfderiv_const, zero_apply] at hm
  exact H.formScreenTransSelf_eq_zero_aux covAmb x u hm.symm

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Vanishing of `formScreenTransSelf`** ($\omega^W = 0$) under a semi-symmetric non-metric
ambient connection (since $\overline{g}(d\iota_x u, W_x) = 0$). -/
theorem formScreenTransSelf_eq_zero_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u : TangentSpace I x) :
    H.formScreenTransSelf covAmb x u = 0 := by
  have hW := H.contMDiff_screenTransSec.mdifferentiable (by simp) x
  have hm := H.mvfderiv_gAmb_of_ssnm hSSNM hW hW u
  rw [show (fun y ↦ gAmb (H.imm y) (H.screenTransSec y) (H.screenTransSec y)) = fun _ ↦
    H.screenTransSign from funext H.apply_screenTransSec_self, mvfderiv_const, zero_apply,
    H.apply_mfderiv_screenTransSec, mul_zero] at hm
  exact H.formScreenTransSelf_eq_zero_aux covAmb x u (by linarith)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Two-term Weingarten equation for `W`** under a $\overline{g}$-compatible ambient connection:
$\overline{\nabla}_u W = -d\iota_x(A_W u) + \phi_x(u) N_x$. -/
theorem weingarten_screenTransSec_eq_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) (x : M) (u : TangentSpace I x) :
    H.pullbackConn covAmb H.screenTransSec x u =
      -mfderiv I J H.imm x (H.shapeW covAmb x u) + H.formPhi covAmb x u • H.nullTransSec x := by
  rw [H.weingarten_screenTransSec_eq_general covAmb x u,
    H.formScreenTransSelf_eq_zero_of_isMetricCompatible hMC x u, zero_smul, add_zero]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Two-term Weingarten equation for `W`** under a semi-symmetric non-metric ambient connection:
$\overline{\nabla}_u W = -d\iota_x(A_W u) + \phi_x(u) N_x$. -/
theorem weingarten_screenTransSec_eq_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u : TangentSpace I x) :
    H.pullbackConn covAmb H.screenTransSec x u =
      -mfderiv I J H.imm x (H.shapeW covAmb x u) + H.formPhi covAmb x u • H.nullTransSec x := by
  rw [H.weingarten_screenTransSec_eq_general covAmb x u,
    H.formScreenTransSelf_eq_zero_of_ssnm hSSNM x u, zero_smul, add_zero]

/-! #### 3.3. Radical Evaluations of `secondFFB` and `secondFFD` -/

omit [T2Space M] in
private lemma secondFFB_radSec_right_aux
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) (x : M) (u : TangentSpace I x)
    (h0 : gAmb (H.imm x) (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (H.radSec y)) x u)
        (mfderiv I J H.imm x (H.radSec x)) +
      gAmb (H.imm x) (mfderiv I J H.imm x (H.radSec x))
        (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (H.radSec y)) x u) = 0) :
    H.secondFFB covAmb x u (H.radSec x) = 0 := by
  have hE := H.contMDiff_radSec.mdifferentiable (by simp) x
  have hB := (H.secondFFB_apply_of_mdiffAt covAmb hE u).symm
  have hcomm := gAmb.apply_comm (H.imm x) (mfderiv I J H.imm x (H.radSec x))
    (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (H.radSec y)) x u)
  rw [hcomm, hB] at h0; linarith

omit [T2Space M] in
/-- Right radical annihilation $B_x(u, E_x) = 0$ for any $\overline{g}$-compatible ambient
connection. -/
theorem secondFFB_radSec_right_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) (x : M) (u : TangentSpace I x) :
    H.secondFFB covAmb x u (H.radSec x) = 0 := by
  have hdE := H.mdifferentiableAt_mfderiv_section (H.contMDiff_radSec.mdifferentiable (by simp) x)
  have hm := H.mvfderiv_gAmb_of_isMetricCompatible hMC hdE hdE u
  rw [show (fun y ↦ gAmb (H.imm y) (mfderiv I J H.imm y (H.radSec y))
    (mfderiv I J H.imm y (H.radSec y))) = fun _ ↦ (0 : ℝ) from funext fun y ↦
    H.apply_radSec_mfderiv y (H.radSec y), mvfderiv_const, zero_apply] at hm
  exact H.secondFFB_radSec_right_aux covAmb x u hm.symm

omit [T2Space M] in
/-- Right radical annihilation $B_x(u, E_x) = 0$ under a semi-symmetric non-metric ambient
connection. -/
theorem secondFFB_radSec_right_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u : TangentSpace I x) :
    H.secondFFB covAmb x u (H.radSec x) = 0 := by
  have hdE := H.mdifferentiableAt_mfderiv_section (H.contMDiff_radSec.mdifferentiable (by simp) x)
  have hm := H.mvfderiv_gAmb_of_ssnm hSSNM hdE hdE u
  rw [show (fun y ↦ gAmb (H.imm y) (mfderiv I J H.imm y (H.radSec y))
    (mfderiv I J H.imm y (H.radSec y))) = fun _ ↦ (0 : ℝ) from funext fun y ↦
    H.apply_radSec_mfderiv y (H.radSec y), mvfderiv_const, zero_apply,
    H.apply_mfderiv_radSec, mul_zero] at hm
  exact H.secondFFB_radSec_right_aux covAmb x u (by linarith)

omit [T2Space M] in
/-- Left radical annihilation $B_x(E_x, u) = 0$ for the ambient Levi-Civita connection. -/
theorem secondFFB_radSec_left_of_isLeviCivitaConnection
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hLC : gAmb.IsLeviCivitaConnection covAmb) (x : M) (u : TangentSpace I x) :
    H.secondFFB covAmb x (H.radSec x) u = 0 := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  rw [H.secondFFB_symm_of_isTorsionFree (covAmb.isTorsionFree_iff_torsion_eq_zero.mpr hLC.torsion)]
  exact H.secondFFB_radSec_right_of_isMetricCompatible hLC.isMetricCompatible x u

omit [T2Space M] in
/-- Left radical annihilation $B_x(E_x, u) = 0$ under a semi-symmetric non-metric ambient
connection. -/
theorem secondFFB_radSec_left_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u : TangentSpace I x) :
    H.secondFFB covAmb x (H.radSec x) u = 0 :=
  (H.secondFFB_symm_of_ssnm hSSNM x (H.radSec x) u).trans
    (H.secondFFB_radSec_right_of_ssnm hSSNM x u)

omit [T2Space M] in
private lemma secondFFD_radSec_right_aux
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) (x : M) (u : TangentSpace I x)
    (h0 : gAmb (H.imm x) (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (H.radSec y)) x u)
        (H.screenTransSec x) +
      gAmb (H.imm x) (mfderiv I J H.imm x (H.radSec x))
        (H.pullbackConn covAmb H.screenTransSec x u) = 0) :
    H.secondFFD covAmb x u (H.radSec x) = -H.screenTransSign * H.formPhi covAmb x u := by
  have hE := H.contMDiff_radSec.mdifferentiable (by simp) x
  have hφ : gAmb (H.imm x) (mfderiv I J H.imm x (H.radSec x))
      (H.pullbackConn covAmb H.screenTransSec x u) = H.formPhi covAmb x u :=
    (gAmb.apply_comm _ _ _).trans (H.formPhi_apply covAmb x u).symm
  rw [hφ] at h0
  rw [H.secondFFD_apply_of_mdiffAt covAmb hE u, show gAmb (H.imm x) (H.pullbackConn covAmb
    (fun y ↦ mfderiv I J H.imm y (H.radSec y)) x u) (H.screenTransSec x) =
      -H.formPhi covAmb x u from by linarith]; ring

omit [T2Space M] in
/-- Right radical evaluation $D_x(u, E_x) = -\varepsilon\,\phi_x(u)$ for any
$\overline{g}$-compatible ambient connection. -/
theorem secondFFD_radSec_right_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) (x : M) (u : TangentSpace I x) :
    H.secondFFD covAmb x u (H.radSec x) = -H.screenTransSign * H.formPhi covAmb x u := by
  have hdE := H.mdifferentiableAt_mfderiv_section (H.contMDiff_radSec.mdifferentiable (by simp) x)
  have hW := H.contMDiff_screenTransSec.mdifferentiable (by simp) x
  have hm := H.mvfderiv_gAmb_of_isMetricCompatible hMC hdE hW u
  rw [show (fun y ↦ gAmb (H.imm y) (mfderiv I J H.imm y (H.radSec y)) (H.screenTransSec y)) =
    fun _ ↦ (0 : ℝ) from funext fun y ↦ H.apply_mfderiv_screenTransSec y (H.radSec y),
    mvfderiv_const, zero_apply] at hm
  exact H.secondFFD_radSec_right_aux covAmb x u hm.symm

omit [T2Space M] in
/-- Specialization of `secondFFD_radSec_right_of_isMetricCompatible` when `H.screenTransSign = 1`.
-/
theorem secondFFD_radSec_right_of_isMetricCompatible_of_screenTransSign_eq_one
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) (hsign : H.screenTransSign = 1) (x : M)
    (u : TangentSpace I x) :
    H.secondFFD covAmb x u (H.radSec x) = -H.formPhi covAmb x u := by
  rw [H.secondFFD_radSec_right_of_isMetricCompatible hMC x u, hsign, neg_one_mul]

omit [T2Space M] in
/-- Right radical evaluation $D_x(u, E_x) = -\varepsilon\,\phi_x(u)$ under a semi-symmetric
non-metric ambient connection. -/
theorem secondFFD_radSec_right_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u : TangentSpace I x) :
    H.secondFFD covAmb x u (H.radSec x) = -H.screenTransSign * H.formPhi covAmb x u := by
  have hdE := H.mdifferentiableAt_mfderiv_section (H.contMDiff_radSec.mdifferentiable (by simp) x)
  have hW := H.contMDiff_screenTransSec.mdifferentiable (by simp) x
  have hm := H.mvfderiv_gAmb_of_ssnm hSSNM hdE hW u
  rw [show (fun y ↦ gAmb (H.imm y) (mfderiv I J H.imm y (H.radSec y)) (H.screenTransSec y)) =
    fun _ ↦ (0 : ℝ) from funext fun y ↦ H.apply_mfderiv_screenTransSec y (H.radSec y),
    mvfderiv_const, zero_apply, H.apply_mfderiv_screenTransSec, H.apply_mfderiv_radSec,
    mul_zero] at hm
  exact H.secondFFD_radSec_right_aux covAmb x u (by linarith)

omit [T2Space M] in
/-- Specialization of `secondFFD_radSec_right_of_ssnm` to a spacelike unit screen-transversal
(`H.screenTransSign = 1`): $D_x(u, E_x) = -\phi_x(u)$. -/
theorem secondFFD_radSec_right_of_screenTransSign_eq_one
    {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (hsign : H.screenTransSign = 1) (x : M)
    (u : TangentSpace I x) :
    H.secondFFD covAmb x u (H.radSec x) = -H.formPhi covAmb x u := by
  rw [H.secondFFD_radSec_right_of_ssnm hSSNM x u, hsign, neg_one_mul]

omit [T2Space M] in
/-- Left radical evaluation $D_x(E_x, u) = -\varepsilon\,\phi_x(u)$ for the ambient Levi-Civita
connection. -/
theorem secondFFD_radSec_left_of_isLeviCivitaConnection
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hLC : gAmb.IsLeviCivitaConnection covAmb) (x : M) (u : TangentSpace I x) :
    H.secondFFD covAmb x (H.radSec x) u = -H.screenTransSign * H.formPhi covAmb x u := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  rw [H.secondFFD_symm_of_isTorsionFree (covAmb.isTorsionFree_iff_torsion_eq_zero.mpr hLC.torsion)]
  exact H.secondFFD_radSec_right_of_isMetricCompatible hLC.isMetricCompatible x u

omit [T2Space M] in
/-- Left radical evaluation $D_x(E_x, u) = -\varepsilon\,\phi_x(u)$ under a semi-symmetric
non-metric ambient connection. -/
theorem secondFFD_radSec_left_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u : TangentSpace I x) :
    H.secondFFD covAmb x (H.radSec x) u = -H.screenTransSign * H.formPhi covAmb x u :=
  (H.secondFFD_symm_of_ssnm hSSNM x (H.radSec x) u).trans
    (H.secondFFD_radSec_right_of_ssnm hSSNM x u)

/-! #### 3.4. Shape-Operator Pairing, Self-Adjointness, and `formDelta` Identities -/

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
private lemma eq_zero_of_screenProj_eq_of_inducedMetric_eq_zero {x : M} {w : TangentSpace I x}
    (hP : H.screenProj x w = w) (horth : ∀ v : TangentSpace I x, H.inducedMetric x w v = 0) :
    w = 0 := by
  have hscr : ∀ s : (H.toSplitting x).screen, gAmb (H.imm x) (mfderiv I J H.imm x w) s = 0 := by
    rintro ⟨_, ⟨z, rfl⟩⟩; exact horth (H.screenProj x z)
  have h0 : mfderiv I J H.imm x w = 0 :=
    congrArg Subtype.val <| (H.toSplitting x).nondegenerate_restrict_screen.1
      ⟨mfderiv I J H.imm x w, ⟨w, by simp [hP]⟩⟩ hscr
  exact H.mfderiv_injective x (by simpa using h0)

omit [T2Space M] in
private lemma pullback_radSec_pairing_eq
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (x : M) (u v : TangentSpace I x) (hB : H.secondFFB covAmb x u (H.radSec x) = 0) :
    gAmb (H.imm x) (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (H.radSec y)) x u)
        (mfderiv I J H.imm x v) +
      gAmb (H.imm x) (mfderiv I J H.imm x (H.radSec x))
        (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (extend E v y)) x u) =
      -H.inducedMetric x (H.shapeEStar covAmb x u) v + H.secondFFB covAmb x u v := by
  have hE := H.contMDiff_radSec.mdifferentiable (by simp) x
  have hY := mdifferentiableAt_extend I E v
  have hB1 : gAmb (H.imm x) (mfderiv I J H.imm x (H.radSec x))
      (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (extend E v y)) x u) =
      H.secondFFB covAmb x u v := by
    have hcomm := gAmb.apply_comm (H.imm x) (mfderiv I J H.imm x (H.radSec x))
      (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (extend E v y)) x u)
    rw [hcomm, ← H.secondFFB_apply_of_mdiffAt covAmb hY u, extend_apply_self]
  rw [H.gauss_eq covAmb hE u, hB, zero_smul, add_zero, H.rad_weingarten_eq covAmb x u, hB1]
  simp only [map_add, map_sub, map_neg, map_smul, add_apply, sub_apply, neg_apply, smul_apply,
    smul_eq_mul, H.apply_radSec_mfderiv, H.apply_screenTransSec_mfderiv, mul_zero, sub_zero,
    add_zero, ← H.inducedMetric_apply]

omit [T2Space M] in
/-- **Radical shape-operator pairing** for any $\overline{g}$-compatible ambient connection:
$g_x(A_E^* u, v) = B_x(u, v)$. -/
theorem inducedMetric_shapeEStar_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) (x : M) (u v : TangentSpace I x) :
    H.inducedMetric x (H.shapeEStar covAmb x u) v = H.secondFFB covAmb x u v := by
  have hdE := H.mdifferentiableAt_mfderiv_section (H.contMDiff_radSec.mdifferentiable (by simp) x)
  have hdY := H.mdifferentiableAt_mfderiv_section (mdifferentiableAt_extend I E v)
  have hm := H.mvfderiv_gAmb_of_isMetricCompatible hMC hdE hdY u
  rw [show (fun y ↦ gAmb (H.imm y) (mfderiv I J H.imm y (H.radSec y))
    (mfderiv I J H.imm y (extend E v y))) = fun _ ↦ (0 : ℝ) from funext fun y ↦
    H.apply_radSec_mfderiv y (extend E v y), mvfderiv_const, zero_apply, extend_apply_self] at hm
  have hsum := H.pullback_radSec_pairing_eq covAmb x u v
    (H.secondFFB_radSec_right_of_isMetricCompatible hMC x u)
  linarith

omit [T2Space M] in
/-- **Radical shape-operator pairing** under a semi-symmetric non-metric ambient connection:
$g_x(A_E^* u, v) = B_x(u, v) - b(x)\,g_x(u, v)$. -/
theorem inducedMetric_shapeEStar_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u v : TangentSpace I x) :
    H.inducedMetric x (H.shapeEStar covAmb x u) v =
      H.secondFFB covAmb x u v - H.reebB SAmb x * H.inducedMetric x u v := by
  have hdE := H.mdifferentiableAt_mfderiv_section (H.contMDiff_radSec.mdifferentiable (by simp) x)
  have hdY := H.mdifferentiableAt_mfderiv_section (mdifferentiableAt_extend I E v)
  have hm := H.mvfderiv_gAmb_of_ssnm hSSNM hdE hdY u
  rw [show (fun y ↦ gAmb (H.imm y) (mfderiv I J H.imm y (H.radSec y))
    (mfderiv I J H.imm y (extend E v y))) = fun _ ↦ (0 : ℝ) from funext fun y ↦
    H.apply_radSec_mfderiv y (extend E v y), mvfderiv_const, zero_apply, extend_apply_self,
    H.apply_mfderiv_radSec, mul_zero, ← H.reebB_apply, ← H.inducedMetric_apply] at hm
  have hsum := H.pullback_radSec_pairing_eq covAmb x u v
    (H.secondFFB_radSec_right_of_ssnm hSSNM x u)
  linarith

omit [T2Space M] in
/-- **Radical annihilation of `shapeEStar`** ($A_E^* E_x = 0$) for the ambient Levi-Civita
connection. -/
theorem shapeEStar_radSec_of_isLeviCivitaConnection
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hLC : gAmb.IsLeviCivitaConnection covAmb) (x : M) :
    H.shapeEStar covAmb x (H.radSec x) = 0 :=
  H.eq_zero_of_screenProj_eq_of_inducedMetric_eq_zero (H.screenProj_shapeEStar covAmb x _)
    fun v ↦ (H.inducedMetric_shapeEStar_of_isMetricCompatible hLC.isMetricCompatible x _ v).trans
      (H.secondFFB_radSec_left_of_isLeviCivitaConnection hLC x v)

omit [T2Space M] in
/-- **Radical annihilation of `shapeEStar`** ($A_E^* E_x = 0$) under a semi-symmetric non-metric
ambient connection. -/
theorem shapeEStar_radSec_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) :
    H.shapeEStar covAmb x (H.radSec x) = 0 :=
  H.eq_zero_of_screenProj_eq_of_inducedMetric_eq_zero (H.screenProj_shapeEStar covAmb x _) fun v ↦
    by rw [H.inducedMetric_shapeEStar_of_ssnm hSSNM, H.secondFFB_radSec_left_of_ssnm hSSNM,
      H.inducedMetric_radSec_left, mul_zero, sub_zero]

omit [T2Space M] in
/-- **`inducedMetric`-self-adjointness of `shapeEStar`** on $TM$ for the ambient Levi-Civita
connection. -/
theorem inducedMetric_shapeEStar_symm_of_isLeviCivitaConnection
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hLC : gAmb.IsLeviCivitaConnection covAmb) (x : M) (u v : TangentSpace I x) :
    H.inducedMetric x (H.shapeEStar covAmb x u) v =
      H.inducedMetric x u (H.shapeEStar covAmb x v) := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  rw [H.inducedMetric_shapeEStar_of_isMetricCompatible hLC.isMetricCompatible,
    H.inducedMetric_comm x u,
    H.inducedMetric_shapeEStar_of_isMetricCompatible hLC.isMetricCompatible]
  exact H.secondFFB_symm_of_isTorsionFree
    (covAmb.isTorsionFree_iff_torsion_eq_zero.mpr hLC.torsion) x u v

omit [T2Space M] in
/-- **`inducedMetric`-self-adjointness of `shapeEStar`** on $TM$ under a semi-symmetric non-metric
ambient connection. -/
theorem inducedMetric_shapeEStar_symm_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u v : TangentSpace I x) :
    H.inducedMetric x (H.shapeEStar covAmb x u) v =
      H.inducedMetric x u (H.shapeEStar covAmb x v) := by
  rw [H.inducedMetric_shapeEStar_of_ssnm hSSNM, H.inducedMetric_comm x u (H.shapeEStar covAmb x v),
    H.inducedMetric_shapeEStar_of_ssnm hSSNM, H.secondFFB_symm_of_ssnm hSSNM x u v,
    H.inducedMetric_comm x u v]

omit [T2Space M] in
private lemma pullback_screenTransSec_pairing_eq
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (x : M) (u v : TangentSpace I x)
    (hw : H.pullbackConn covAmb H.screenTransSec x u =
      -mfderiv I J H.imm x (H.shapeW covAmb x u) + H.formPhi covAmb x u • H.nullTransSec x) :
    gAmb (H.imm x) (H.pullbackConn covAmb H.screenTransSec x u) (mfderiv I J H.imm x v) +
      gAmb (H.imm x) (H.screenTransSec x)
        (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (extend E v y)) x u) =
      -H.inducedMetric x (H.shapeW covAmb x u) v + H.formPhi covAmb x u * H.radForm x v +
        H.screenTransSign * H.secondFFD covAmb x u v := by
  have hD : gAmb (H.imm x) (H.screenTransSec x)
      (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (extend E v y)) x u) =
      H.screenTransSign * H.secondFFD covAmb x u v := by
    have hD0 := H.secondFFD_apply_of_mdiffAt covAmb (mdifferentiableAt_extend I E v) u
    rw [extend_apply_self] at hD0
    have hcomm := gAmb.apply_comm (H.imm x) (H.screenTransSec x)
      (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (extend E v y)) x u)
    rw [hcomm, hD0]
    linear_combination -gAmb (H.imm x)
      (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (extend E v y)) x u)
      (H.screenTransSec x) * H.screenTransSign_sq
  rw [hw, hD]
  simp only [map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply, smul_eq_mul,
    ← H.radForm_apply, ← H.inducedMetric_apply]

omit [T2Space M] in
/-- **Screen-transversal shape-operator pairing** for any $\overline{g}$-compatible ambient
connection: $g_x(A_W u, v) = \varepsilon\,D_x(u, v) + \phi_x(u)\,\lambda_x(v)$. -/
theorem inducedMetric_shapeW_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) (x : M) (u v : TangentSpace I x) :
    H.inducedMetric x (H.shapeW covAmb x u) v =
      H.screenTransSign * H.secondFFD covAmb x u v + H.formPhi covAmb x u * H.radForm x v := by
  have hW := H.contMDiff_screenTransSec.mdifferentiable (by simp) x
  have hdY := H.mdifferentiableAt_mfderiv_section (mdifferentiableAt_extend I E v)
  have hm := H.mvfderiv_gAmb_of_isMetricCompatible hMC hW hdY u
  rw [show (fun y ↦ gAmb (H.imm y) (H.screenTransSec y) (mfderiv I J H.imm y (extend E v y))) =
    fun _ ↦ (0 : ℝ) from funext fun y ↦ H.apply_screenTransSec_mfderiv y (extend E v y),
    mvfderiv_const, zero_apply, extend_apply_self] at hm
  have hsum := H.pullback_screenTransSec_pairing_eq covAmb x u v
    (H.weingarten_screenTransSec_eq_of_isMetricCompatible hMC x u)
  linarith

omit [T2Space M] in
/-- **Screen-transversal shape-operator pairing** under a semi-symmetric non-metric ambient
connection:
$g_x(A_W u, v) = \varepsilon\,D_x(u, v) - \varepsilon\,e(x)\,g_x(u, v) + \phi_x(u)\,\lambda_x(v)$.
-/
theorem inducedMetric_shapeW_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u v : TangentSpace I x) :
    H.inducedMetric x (H.shapeW covAmb x u) v =
      H.screenTransSign * H.secondFFD covAmb x u v -
        H.screenTransSign * H.reebE SAmb x * H.inducedMetric x u v +
        H.formPhi covAmb x u * H.radForm x v := by
  have hW := H.contMDiff_screenTransSec.mdifferentiable (by simp) x
  have hdY := H.mdifferentiableAt_mfderiv_section (mdifferentiableAt_extend I E v)
  have hm := H.mvfderiv_gAmb_of_ssnm hSSNM hW hdY u
  have hηW : SAmb.η (H.imm x) (H.screenTransSec x) = H.screenTransSign * H.reebE SAmb x := by
    rw [H.reebE_apply]; linear_combination -SAmb.η (H.imm x) (H.screenTransSec x) *
      H.screenTransSign_sq
  rw [show (fun y ↦ gAmb (H.imm y) (H.screenTransSec y) (mfderiv I J H.imm y (extend E v y))) =
    fun _ ↦ (0 : ℝ) from funext fun y ↦ H.apply_screenTransSec_mfderiv y (extend E v y),
    mvfderiv_const, zero_apply, extend_apply_self, hηW, H.apply_mfderiv_screenTransSec, mul_zero,
    ← H.inducedMetric_apply] at hm
  have hsum := H.pullback_screenTransSec_pairing_eq covAmb x u v
    (H.weingarten_screenTransSec_eq_of_ssnm hSSNM x u)
  linarith

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma pullback_screenTrans_null_pairing_eq
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (x : M) (u : TangentSpace I x)
    (hw : H.pullbackConn covAmb H.screenTransSec x u =
      -mfderiv I J H.imm x (H.shapeW covAmb x u) + H.formPhi covAmb x u • H.nullTransSec x) :
    gAmb (H.imm x) (H.pullbackConn covAmb H.screenTransSec x u) (H.nullTransSec x) +
      gAmb (H.imm x) (H.screenTransSec x) (H.pullbackConn covAmb H.nullTransSec x u) =
      -H.radForm x (H.shapeW covAmb x u) + H.screenTransSign * H.formRho covAmb x u := by
  have hρ : gAmb (H.imm x) (H.screenTransSec x) (H.pullbackConn covAmb H.nullTransSec x u) =
      H.screenTransSign * H.formRho covAmb x u := by
    have hcomm := gAmb.apply_comm (H.imm x) (H.screenTransSec x)
      (H.pullbackConn covAmb H.nullTransSec x u)
    rw [hcomm, H.formRho_apply]
    linear_combination -gAmb (H.imm x) (H.pullbackConn covAmb H.nullTransSec x u)
      (H.screenTransSec x) * H.screenTransSign_sq
  rw [hw, hρ]
  simp only [map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply, smul_eq_mul,
    H.apply_nullTransSec_self, mul_zero, add_zero, ← H.radForm_apply_symm]

/-- Radical component of `shapeW` for any $\overline{g}$-compatible ambient connection:
$\lambda_x(A_W u) = \varepsilon\,\rho_x(u)$. -/
theorem radForm_shapeW_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) (x : M) (u : TangentSpace I x) :
    H.radForm x (H.shapeW covAmb x u) = H.screenTransSign * H.formRho covAmb x u := by
  have hW := H.contMDiff_screenTransSec.mdifferentiable (by simp) x
  have hN := H.contMDiff_nullTransSec.mdifferentiable (by simp) x
  have hm := H.mvfderiv_gAmb_of_isMetricCompatible hMC hW hN u
  rw [show (fun y ↦ gAmb (H.imm y) (H.screenTransSec y) (H.nullTransSec y)) = fun _ ↦ (0 : ℝ) from
    funext H.apply_screenTransSec_nullTransSec, mvfderiv_const, zero_apply] at hm
  have hsum := H.pullback_screenTrans_null_pairing_eq covAmb x u
    (H.weingarten_screenTransSec_eq_of_isMetricCompatible hMC x u)
  linarith

/-- Radical component of `shapeW` under a semi-symmetric non-metric ambient connection:
$\lambda_x(A_W u) = \varepsilon\,\rho_x(u) - \varepsilon\,e(x)\,\lambda_x(u)$. -/
theorem radForm_shapeW_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u : TangentSpace I x) :
    H.radForm x (H.shapeW covAmb x u) =
      H.screenTransSign * H.formRho covAmb x u -
        H.screenTransSign * H.reebE SAmb x * H.radForm x u := by
  have hW := H.contMDiff_screenTransSec.mdifferentiable (by simp) x
  have hN := H.contMDiff_nullTransSec.mdifferentiable (by simp) x
  have hm := H.mvfderiv_gAmb_of_ssnm hSSNM hW hN u
  have hηW : SAmb.η (H.imm x) (H.screenTransSec x) = H.screenTransSign * H.reebE SAmb x := by
    rw [H.reebE_apply]; linear_combination -SAmb.η (H.imm x) (H.screenTransSec x) *
      H.screenTransSign_sq
  rw [show (fun y ↦ gAmb (H.imm y) (H.screenTransSec y) (H.nullTransSec y)) = fun _ ↦ (0 : ℝ) from
    funext H.apply_screenTransSec_nullTransSec, mvfderiv_const, zero_apply, hηW,
    H.apply_mfderiv_screenTransSec, mul_zero, ← H.radForm_apply_symm] at hm
  have hsum := H.pullback_screenTrans_null_pairing_eq covAmb x u
    (H.weingarten_screenTransSec_eq_of_ssnm hSSNM x u)
  linarith

omit [T2Space M] in
private lemma inducedMetric_shapeN_screenProj_aux
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (x : M) (u v : TangentSpace I x) (c₀ c₁ : ℝ)
    (hm : -H.radForm x (H.inducedConn covAmb (fun y ↦ H.screenProj y (extend E v y)) x u) =
      -H.inducedMetric x (H.shapeN covAmb x u) (H.screenProj x v) -
        c₀ * H.inducedMetric x u (H.screenProj x v) -
        c₁ * H.radForm x u) :
    H.inducedMetric x (H.shapeN covAmb x u) (H.screenProj x v) =
      H.screenSecondFFC covAmb x u (H.screenProj x v) -
        c₀ * H.inducedMetric x u (H.screenProj x v) - c₁ * H.radForm x u := by
  let Y : Π y : M, TangentSpace I y := fun y ↦ H.screenProj y (extend E v y)
  have hC : H.radForm x (H.inducedConn covAmb Y x u) =
      H.screenSecondFFC covAmb x u (H.screenProj x v) := by
    rw [H.screenSecondFFC_screenProj_right]
    simpa [Y] using (H.screenSecondFFC_apply_eq_extend covAmb x u v).symm
  rw [hC] at hm; linarith

/-- **Null shape-operator screen pairing** for any $\overline{g}$-compatible ambient connection:
$g_x(A_N u, P_x v) = C_x(u, P_x v)$. -/
theorem inducedMetric_shapeN_screenProj_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) (x : M) (u v : TangentSpace I x) :
    H.inducedMetric x (H.shapeN covAmb x u) (H.screenProj x v) =
      H.screenSecondFFC covAmb x u (H.screenProj x v) := by
  let Y : Π y : M, TangentSpace I y := fun y ↦ H.screenProj y (extend E v y)
  have hY : MDiffAt (T% Y) x :=
    (H.contMDiff_screenProj.mdifferentiable (by simp) x).clm_bundle_apply
      (mdifferentiableAt_extend I E v)
  have hm := H.mvfderiv_radForm_of_isMetricCompatible hMC hY u
  rw [show (fun y ↦ H.radForm y (Y y)) = fun _ ↦ (0 : ℝ) from funext fun y ↦
    H.radForm_screenProj y (extend E v y), mvfderiv_const, zero_apply,
    show Y x = H.screenProj x v by simp [Y], H.radForm_screenProj, mul_zero, add_zero,
    zero_sub] at hm
  simpa using H.inducedMetric_shapeN_screenProj_aux covAmb x u v 0 0 (by simpa [Y] using hm)

/-- Full tangential pairing $g_x(A_N u, v) = C_x(u, v)$ for any $\overline{g}$-compatible ambient
connection. -/
theorem inducedMetric_shapeN_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) (x : M) (u v : TangentSpace I x) :
    H.inducedMetric x (H.shapeN covAmb x u) v = H.screenSecondFFC covAmb x u v := by
  rw [← H.inducedMetric_screenProj_right x (H.shapeN covAmb x u) v,
    H.inducedMetric_shapeN_screenProj_of_isMetricCompatible hMC x u v,
    H.screenSecondFFC_screenProj_right]

/-- **Null shape-operator screen pairing** under a semi-symmetric non-metric ambient connection:
$g_x(A_N u, P_x v) = C_x(u, P_x v) - a(x)\,g_x(u, P_x v) - \lambda_x(u)\,\eta(d\iota_x P_x v)$. -/
theorem inducedMetric_shapeN_screenProj_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u v : TangentSpace I x) :
    H.inducedMetric x (H.shapeN covAmb x u) (H.screenProj x v) =
      H.screenSecondFFC covAmb x u (H.screenProj x v) -
        H.reebA SAmb x * H.inducedMetric x u (H.screenProj x v) -
        H.radForm x u * SAmb.η (H.imm x) (mfderiv I J H.imm x (H.screenProj x v)) := by
  let Y : Π y : M, TangentSpace I y := fun y ↦ H.screenProj y (extend E v y)
  have hY : MDiffAt (T% Y) x :=
    (H.contMDiff_screenProj.mdifferentiable (by simp) x).clm_bundle_apply
      (mdifferentiableAt_extend I E v)
  have hm := H.mvfderiv_radForm_of_ssnm hSSNM hY u
  rw [show (fun y ↦ H.radForm y (Y y)) = fun _ ↦ (0 : ℝ) from funext fun y ↦
    H.radForm_screenProj y (extend E v y), mvfderiv_const, zero_apply,
    show Y x = H.screenProj x v by simp [Y], H.radForm_screenProj, mul_zero, add_zero,
    zero_sub] at hm
  have haux := H.inducedMetric_shapeN_screenProj_aux covAmb x u v (H.reebA SAmb x)
    (SAmb.η (H.imm x) (mfderiv I J H.imm x (H.screenProj x v)))
    (by simpa only [Y, mul_comm (H.radForm x u)] using hm)
  rwa [mul_comm (H.radForm x u)]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma pullback_nullTrans_self_pairing_eq
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (x : M) (u : TangentSpace I x) :
    gAmb (H.imm x) (H.pullbackConn covAmb H.nullTransSec x u) (H.nullTransSec x) =
      -H.radForm x (H.shapeN covAmb x u) ∧
    gAmb (H.imm x) (H.nullTransSec x) (H.pullbackConn covAmb H.nullTransSec x u) =
      -H.radForm x (H.shapeN covAmb x u) := by
  have h1 : gAmb (H.imm x) (H.pullbackConn covAmb H.nullTransSec x u) (H.nullTransSec x) =
      -H.radForm x (H.shapeN covAmb x u) := by
    rw [H.weingarten_nullTransSec_eq covAmb x u]
    simp only [map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply, smul_eq_mul,
      H.apply_nullTransSec_self, H.apply_screenTransSec_nullTransSec, mul_zero, add_zero,
      ← H.radForm_apply_symm]
  exact ⟨h1, (gAmb.apply_comm _ _ _).trans h1⟩

/-- Vanishing of the radical component of `shapeN` ($\lambda_x(A_N u) = 0$) for any
$\overline{g}$-compatible ambient connection. -/
theorem radForm_shapeN_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) (x : M) (u : TangentSpace I x) :
    H.radForm x (H.shapeN covAmb x u) = 0 := by
  have hN := H.contMDiff_nullTransSec.mdifferentiable (by simp) x
  have hm := H.mvfderiv_gAmb_of_isMetricCompatible hMC hN hN u
  obtain ⟨h1, h2⟩ := H.pullback_nullTrans_self_pairing_eq covAmb x u
  rw [show (fun y ↦ gAmb (H.imm y) (H.nullTransSec y) (H.nullTransSec y)) = fun _ ↦ (0 : ℝ) from
    funext H.apply_nullTransSec_self, mvfderiv_const, zero_apply, h1, h2] at hm
  linarith

/-- Screen-valuedness $P_x(A_N u) = A_N u$ for any $\overline{g}$-compatible ambient connection. -/
theorem screenProj_shapeN_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) (x : M) (u : TangentSpace I x) :
    H.screenProj x (H.shapeN covAmb x u) = H.shapeN covAmb x u := by
  conv_rhs => rw [H.eq_screenProj_add_radForm_smul x (H.shapeN covAmb x u)]
  rw [H.radForm_shapeN_of_isMetricCompatible hMC x u, zero_smul, add_zero]

/-- Radical component of `shapeN` under a semi-symmetric non-metric ambient connection:
$\lambda_x(A_N u) = -a(x)\,\lambda_x(u)$. -/
theorem radForm_shapeN_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u : TangentSpace I x) :
    H.radForm x (H.shapeN covAmb x u) = -H.reebA SAmb x * H.radForm x u := by
  have hN := H.contMDiff_nullTransSec.mdifferentiable (by simp) x
  have hm := H.mvfderiv_gAmb_of_ssnm hSSNM hN hN u
  obtain ⟨h1, h2⟩ := H.pullback_nullTrans_self_pairing_eq covAmb x u
  rw [show (fun y ↦ gAmb (H.imm y) (H.nullTransSec y) (H.nullTransSec y)) = fun _ ↦ (0 : ℝ) from
    funext H.apply_nullTransSec_self, mvfderiv_const, zero_apply, h1, h2, ← H.radForm_apply_symm,
    ← H.reebA_apply] at hm
  linarith

omit [T2Space M] in
private lemma pullback_radSec_nullTrans_pairing_eq
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (x : M) (u : TangentSpace I x) :
    gAmb (H.imm x) (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (H.radSec y)) x u)
        (H.nullTransSec x) +
      gAmb (H.imm x) (mfderiv I J H.imm x (H.radSec x))
        (H.pullbackConn covAmb H.nullTransSec x u) =
      -H.formDelta covAmb x u + H.formTau covAmb x u := by
  have hE := H.contMDiff_radSec.mdifferentiable (by simp) x
  have hτ : gAmb (H.imm x) (mfderiv I J H.imm x (H.radSec x))
      (H.pullbackConn covAmb H.nullTransSec x u) = H.formTau covAmb x u :=
    (gAmb.apply_comm _ _ _).trans (H.formTau_apply covAmb x u).symm
  rw [H.gauss_eq covAmb hE u, hτ]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, H.apply_nullTransSec_self,
    H.apply_screenTransSec_nullTransSec, mul_zero, add_zero, ← H.radForm_apply_symm,
    H.formDelta_apply]; ring

/-- Identification $\delta_x(u) = \tau_x(u)$ for any $\overline{g}$-compatible ambient connection.
-/
theorem formDelta_eq_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) (x : M) (u : TangentSpace I x) :
    H.formDelta covAmb x u = H.formTau covAmb x u := by
  have hdE := H.mdifferentiableAt_mfderiv_section (H.contMDiff_radSec.mdifferentiable (by simp) x)
  have hN := H.contMDiff_nullTransSec.mdifferentiable (by simp) x
  have hm := H.mvfderiv_gAmb_of_isMetricCompatible hMC hdE hN u
  rw [show (fun y ↦ gAmb (H.imm y) (mfderiv I J H.imm y (H.radSec y)) (H.nullTransSec y)) =
    fun _ ↦ (1 : ℝ) from funext H.apply_radSec_nullTransSec, mvfderiv_const, zero_apply] at hm
  have hsum := H.pullback_radSec_nullTrans_pairing_eq covAmb x u; linarith

/-- Identification $\delta_x(u) = \tau_x(u) - b(x)\,\lambda_x(u)$ under a semi-symmetric non-metric
ambient connection. -/
theorem formDelta_eq_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (x : M) (u : TangentSpace I x) :
    H.formDelta covAmb x u = H.formTau covAmb x u - H.reebB SAmb x * H.radForm x u := by
  have hdE := H.mdifferentiableAt_mfderiv_section (H.contMDiff_radSec.mdifferentiable (by simp) x)
  have hN := H.contMDiff_nullTransSec.mdifferentiable (by simp) x
  have hm := H.mvfderiv_gAmb_of_ssnm hSSNM hdE hN u
  rw [show (fun y ↦ gAmb (H.imm y) (mfderiv I J H.imm y (H.radSec y)) (H.nullTransSec y)) =
    fun _ ↦ (1 : ℝ) from funext H.apply_radSec_nullTransSec, mvfderiv_const, zero_apply,
    H.apply_mfderiv_radSec, mul_zero, ← H.radForm_apply_symm, ← H.reebB_apply] at hm
  have hsum := H.pullback_radSec_nullTrans_pairing_eq covAmb x u; linarith

/-- Screen-change transformation of `shapeEStar` for any $\overline{g}$-compatible ambient
connection: $(A_E^*)' u = A_E^* u - B_x(u, W_S(x)) E_x$. -/
theorem shapeEStar_changeScreen_of_isMetricCompatible
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) (W_S : Π x : M, TangentSpace I x)
    (hWS : CMDiff ∞ (T% W_S)) (hscr : ∀ x, H.screenProj x (W_S x) = W_S x) (x : M)
    (u : TangentSpace I x) :
    (H.changeScreen W_S hWS hscr).shapeEStar covAmb x u =
      H.shapeEStar covAmb x u - H.secondFFB covAmb x u (W_S x) • H.radSec x :=
  H.shapeEStar_changeScreen_eq_sub_secondFFB W_S hWS hscr covAmb x
    (H.secondFFB_radSec_right_of_isMetricCompatible hMC x u)
    (H.inducedMetric_shapeEStar_of_isMetricCompatible hMC x u (W_S x))

/-- Screen-change transformation of `shapeEStar` under a semi-symmetric non-metric ambient
connection: $(A_E^*)' u = A_E^* u - (B_x(u, W_S(x)) - b(x)\,g_x(u, W_S(x))) E_x$. -/
theorem shapeEStar_changeScreen_of_ssnm {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (W_S : Π x : M, TangentSpace I x)
    (hWS : CMDiff ∞ (T% W_S)) (hscr : ∀ x, H.screenProj x (W_S x) = W_S x) (x : M)
    (u : TangentSpace I x) :
    (H.changeScreen W_S hWS hscr).shapeEStar covAmb x u =
      H.shapeEStar covAmb x u -
        (H.secondFFB covAmb x u (W_S x) - H.reebB SAmb x * H.inducedMetric x u (W_S x)) •
          H.radSec x := by
  rw [H.shapeEStar_changeScreen_apply W_S hWS hscr covAmb x
      (H.secondFFB_radSec_right_of_ssnm hSSNM x u),
    H.inducedMetric_comm x (W_S x), H.inducedMetric_shapeEStar_of_ssnm hSSNM]

end PairingIdentities

end HalfLightlikeSubmanifold

end Manifold
