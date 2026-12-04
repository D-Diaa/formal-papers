module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BoundaryGeometry
public import PaperLib.Analysis.MicrolocalRadialPropagation.CollarGeometry
public import PaperLib.Analysis.MicrolocalRadialPropagation.SymplecticBracket
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Measure

/-!
# Smooth $\mathrm{b}$-Vector Field Geometry and Collar Scaling Endomorphism

Constructs the collar scaling profiles $\lambda$ and $\mu$, the global $\mathrm{b}$-tangent
scaling endomorphism $\Phi : TX \to TX$ adapted to a `RhoCollar` with interior inverse $\Phi^{-1}$,
and identifies smooth real $\mathrm{b}$-vector fields with smooth sections of $TX$.

## Main declarations

- `Microlocal.collarEps`, `Microlocal.collarLam`, `Microlocal.collarMu`, `Microlocal.bMap`,
  `Microlocal.bMapInv`: collar scaling functions and the global bundle endomorphism
  $\Phi : TX \to TX$ with interior inverse $\Phi^{-1}$.
- `Microlocal.contMDiff_bMap_apply`: global smoothness of $x \mapsto \Phi_x(W(x))$.
- `Microlocal.realBVectorFieldSection`, `Microlocal.contMDiff_realBVectorFieldSection`:
  identification of smooth real $\mathrm{b}$-vector fields with smooth sections of $TX$.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: $\mathrm{b}$-tangent bundle
  identification supporting the proof of `Microlocal.melrose_bCalculus_exists`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Bundle Function
open scoped Manifold ContDiff RealInnerProductSpace

namespace Microlocal

universe u

/-! ### Section 1: Collar Scaling $\lambda$, $\mu$, and Global Bundle Endomorphism $\Phi$ -/

section CollarEndomorphism

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Clamped collar height $\varepsilon_0 = \min(\varepsilon, 1) \in (0, 1]$. -/
def collarEps (c : RhoCollar ρ) : ℝ := min c.eps 1

lemma collarEps_pos (c : RhoCollar ρ) : 0 < collarEps c :=
  lt_min c.eps_pos one_pos

lemma collarEps_le_eps (c : RhoCollar ρ) : collarEps c ≤ c.eps := min_le_left _ _

lemma collarEps_le_one (c : RhoCollar ρ) : collarEps c ≤ 1 := min_le_right _ _

/-- Smooth radial cutoff $\chi_{\mathrm{col}} : \mathbb{R} \to \mathbb{R}$ equal to `1` on
`[-ε₀/3, ε₀/3]` and `0` outside `(-2ε₀/3, 2ε₀/3)`. -/
def collarBump (c : RhoCollar ρ) : ContDiffBump (0 : ℝ) :=
  ⟨collarEps c / 3, 2 * collarEps c / 3,
    by linarith [collarEps_pos c], by linarith [collarEps_pos c]⟩

/-- Smooth radial scaling profile $\lambda(t) = \chi_{\mathrm{col}}(t) t +
(1 - \chi_{\mathrm{col}}(t))$. -/
def collarLam (c : RhoCollar ρ) (t : ℝ) : ℝ :=
  (collarBump c).toFun t * t + (1 - (collarBump c).toFun t)

lemma contDiff_collarLam (c : RhoCollar ρ) : ContDiff ℝ ∞ (collarLam c) := by
  have hb : ContDiff ℝ ∞ (collarBump c).toFun := (collarBump c).contDiff (n := (⊤ : ℕ∞))
  exact (hb.mul contDiff_id).add (contDiff_const.sub hb)

lemma collarLam_eq_self (c : RhoCollar ρ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ collarEps c / 3) :
    collarLam c t = t := by
  have h1 : (collarBump c).toFun t = 1 :=
    (collarBump c).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
      exact ht)
  simp [collarLam, h1]

lemma collarLam_eq_one (c : RhoCollar ρ) {t : ℝ} (ht : 2 * collarEps c / 3 ≤ t) :
    collarLam c t = 1 := by
  have h0 : (collarBump c).toFun t = 0 :=
    (collarBump c).zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [collarEps_pos c])]
      exact ht)
  simp [collarLam, h0]

lemma collarLam_pos (c : RhoCollar ρ) {t : ℝ} (ht : 0 < t) : 0 < collarLam c t := by
  have hge : 0 ≤ (collarBump c).toFun t := (collarBump c).nonneg (x := t)
  have hle : (collarBump c).toFun t ≤ 1 := (collarBump c).le_one (x := t)
  by_cases h1 : (collarBump c).toFun t = 1
  · simp [collarLam, h1, ht]
  · have hlt : (collarBump c).toFun t < 1 := lt_of_le_of_ne hle h1
    have hterm1 : 0 ≤ (collarBump c).toFun t * t := mul_nonneg hge ht.le
    have hterm2 : 0 < 1 - (collarBump c).toFun t := sub_pos.mpr hlt
    dsimp only [collarLam]
    linarith

@[simp] lemma collarLam_zero (c : RhoCollar ρ) : collarLam c 0 = 0 :=
  collarLam_eq_self c le_rfl (by linarith [collarEps_pos c])

/-- Smooth strictly positive ratio $\mu(x) = \lambda(\rho(x)) / \rho(x)$ (with $\mu = 1$ on
$\{\rho \le \varepsilon_0 / 3\}$). -/
def collarMu (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) :
    C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
  ⟨fun x ↦ if 0 < ρ x then collarLam c (ρ x) / ρ x else 1, fun x₀ ↦ by
    by_cases hpos : 0 < ρ x₀
    · have hopen : IsOpen {x : X | 0 < ρ x} := isOpen_lt continuous_const ρ.contMDiff.continuous
      have hlam_at : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
          (fun x ↦ collarLam c (ρ x)) x₀ :=
        (contDiff_collarLam c).contMDiff.contMDiffAt.comp x₀ (ρ.contMDiff x₀)
      have hinv_at : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun x ↦ (ρ x)⁻¹) x₀ :=
        (contDiffAt_inv (𝕜 := ℝ) hpos.ne').contMDiffAt.comp x₀ (ρ.contMDiff x₀)
      have hsm : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
          (fun x ↦ collarLam c (ρ x) / ρ x) x₀ :=
        (hlam_at.mul hinv_at).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv])
      refine hsm.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hpos] with x hx
      simp [hx]
    · have hρ0 : ρ x₀ = 0 := le_antisymm (not_lt.mp hpos) (hρ.nonneg x₀)
      have hopen : IsOpen {x : X | ρ x < collarEps c / 3} :=
        isOpen_lt ρ.contMDiff.continuous continuous_const
      have hmem : x₀ ∈ {x : X | ρ x < collarEps c / 3} := by
        change ρ x₀ < collarEps c / 3
        rw [hρ0]; linarith [collarEps_pos c]
      refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hmem] with x hx
      by_cases hxpos : 0 < ρ x
      · simp [hxpos, collarLam_eq_self c hxpos.le (le_of_lt hx), div_self hxpos.ne']
      · simp [hxpos]⟩

lemma collarMu_pos (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) (x : X) :
    0 < collarMu c hρ x := by
  change 0 < if 0 < ρ x then collarLam c (ρ x) / ρ x else 1
  split_ifs with h
  · exact div_pos (collarLam_pos c h) h
  · exact one_pos

lemma rho_mul_collarMu (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) (x : X) :
    ρ x * collarMu c hρ x = collarLam c (ρ x) := by
  change ρ x * (if 0 < ρ x then collarLam c (ρ x) / ρ x else 1) = collarLam c (ρ x)
  split_ifs with h
  · exact mul_div_cancel₀ _ h.ne'
  · have h0 : ρ x = 0 := le_antisymm (not_lt.mp h) (hρ.nonneg x)
    rw [h0, zero_mul, collarLam_zero]

lemma collarMu_eq_one_of_le (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {x : X}
    (hx : ρ x ≤ collarEps c / 3) : collarMu c hρ x = 1 := by
  change (if 0 < ρ x then collarLam c (ρ x) / ρ x else 1) = 1
  split_ifs with h
  · rw [collarLam_eq_self c h.le hx, div_self h.ne']
  · rfl

private lemma mem_collarOpens_of_lt_eps (c : RhoCollar ρ) {x : X} (hx : ρ x < c.eps) :
    x ∈ c.collarOpens := by
  change x ∈ (c.collarOpens : Set X)
  rw [c.collarOpens_eq]
  exact hx

private lemma rho_lt_eps_of_mem_collarOpens (c : RhoCollar ρ) {x : X} (hx : x ∈ c.collarOpens) :
    ρ x < c.eps := by
  have hx' : x ∈ (c.collarOpens : Set X) := hx
  rwa [c.collarOpens_eq] at hx'

/-- Derivative of the collar diffeomorphism at `x : c.collarOpens`, viewed on `TangentSpace X x`. -/
def collarDeriv (c : RhoCollar ρ) (x : c.collarOpens) :
    TangentSpace (𝓡∂ (n + 1)) x.1 →L[ℝ]
      TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (c.toDiffeomorph x) :=
  mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) c.toDiffeomorph x

/-- Inverse derivative of the collar diffeomorphism at `x : c.collarOpens`. -/
def collarDerivInv (c : RhoCollar ρ) (x : c.collarOpens) :
    TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (c.toDiffeomorph x) →L[ℝ]
      TangentSpace (𝓡∂ (n + 1)) x.1 :=
  mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm (c.toDiffeomorph x)

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
lemma hasMFDerivAt_opens_subtype_val {U : TopologicalSpace.Opens X} (x : U) :
    HasMFDerivAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Subtype.val : U → X) x
      (ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ (n + 1)) x)) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h1 : HasFDerivWithinAt id (ContinuousLinearMap.id ℝ (Euc n))
      (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) x x) :=
    hasFDerivWithinAt_id _ _
  refine h1.congr_of_eventuallyEq ?_ ?_
  · have hmem : (extChartAt (𝓡∂ (n + 1)) x).target ∈
        𝓝[range (𝓡∂ (n + 1))] (extChartAt (𝓡∂ (n + 1)) x x) :=
      extChartAt_target_mem_nhdsWithin x
    filter_upwards [hmem] with z hz
    have hsymm := (extChartAt (𝓡∂ (n + 1)) x).right_inv hz
    change extChartAt (𝓡∂ (n + 1)) x.1 ((extChartAt (𝓡∂ (n + 1)) x).symm z).1 = z
    have heq : ∀ y : U, extChartAt (𝓡∂ (n + 1)) x.1 y.1 =
        extChartAt (𝓡∂ (n + 1)) x y := fun _ ↦ rfl
    rw [heq]
    exact hsymm
  · change extChartAt (𝓡∂ (n + 1)) x.1 ((extChartAt (𝓡∂ (n + 1)) x).symm
      (extChartAt (𝓡∂ (n + 1)) x x)).1 = extChartAt (𝓡∂ (n + 1)) x x
    rw [(extChartAt (𝓡∂ (n + 1)) x).left_inv (mem_extChartAt_source x)]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
lemma tangentMap_opens_subtype_val {U : TopologicalSpace.Opens X}
    (p : TangentBundle (𝓡∂ (n + 1)) U) :
    tangentMap (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Subtype.val : U → X) p =
      TotalSpace.mk' (Euc n) p.1.1 p.2 := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Subtype.val : U → X) p.1 p.2 = p.2
  rw [(hasMFDerivAt_opens_subtype_val p.1).mfderiv]
  rfl

lemma collarDerivInv_comp_collarDeriv (c : RhoCollar ρ) (x : c.collarOpens) :
    (collarDerivInv c x).comp (collarDeriv c x) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ (n + 1)) x.1) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have h1 : MDifferentiableAt (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) c.toDiffeomorph x :=
    (c.toDiffeomorph.contMDiff.mdifferentiable (by simp)) x
  have h2 : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm
      (c.toDiffeomorph x) :=
    (c.toDiffeomorph.symm.contMDiff.mdifferentiable (by simp)) (c.toDiffeomorph x)
  have hcomp := mfderiv_comp x h2 h1
  have hid : (c.toDiffeomorph.symm ∘ c.toDiffeomorph) = id := funext c.toDiffeomorph.left_inv
  rw [hid, mfderiv_id] at hcomp
  exact hcomp.symm

lemma collarDeriv_comp_collarDerivInv (c : RhoCollar ρ) (x : c.collarOpens) :
    (collarDeriv c x).comp (collarDerivInv c x) =
      ContinuousLinearMap.id ℝ
        (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (c.toDiffeomorph x)) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have h1 : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm
      (c.toDiffeomorph x) :=
    (c.toDiffeomorph.symm.contMDiff.mdifferentiable (by simp)) (c.toDiffeomorph x)
  have h2 : MDifferentiableAt (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) c.toDiffeomorph x :=
    (c.toDiffeomorph.contMDiff.mdifferentiable (by simp)) x
  have h2' : HasMFDerivAt (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) c.toDiffeomorph
      (c.toDiffeomorph.symm (c.toDiffeomorph x)) (collarDeriv c x) := by
    rw [c.toDiffeomorph.symm_apply_apply x]
    exact h2.hasMFDerivAt
  have hcomp := (h2'.comp (c.toDiffeomorph x) h1.hasMFDerivAt).mfderiv
  have hid : (c.toDiffeomorph ∘ c.toDiffeomorph.symm) = id := funext c.toDiffeomorph.right_inv
  rw [hid, mfderiv_id] at hcomp
  exact hcomp.symm

/-- Scaling linear map `(v_∂, v_n) ↦ (v_∂, r • v_n)` on the collar product tangent space. -/
def collarTangentScale (c : RhoCollar ρ) (x : c.collarOpens) (r : ℝ) :
    TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (c.toDiffeomorph x) →L[ℝ]
      TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (c.toDiffeomorph x) :=
  ContinuousLinearMap.prodMap
    (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) (c.toDiffeomorph x).1))
    (r • ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 1) (c.toDiffeomorph x).2))

/-- Global smooth $\mathrm{b}$-tangent bundle endomorphism $\Phi_x : T_x X \to T_x X$ scaling the
collar normal direction by $\lambda(\rho(x))$ and acting as the identity on
$\{\rho \ge 2 \varepsilon_0 / 3\}$. -/
def bMap (c : RhoCollar ρ) (x : X) :
    TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] TangentSpace (𝓡∂ (n + 1)) x :=
  @dite _ (x ∈ c.collarOpens) (Classical.propDecidable _)
    (fun hx ↦ ((collarDerivInv c ⟨x, hx⟩).comp
      (collarTangentScale c ⟨x, hx⟩ (collarLam c (ρ x)))).comp
      (collarDeriv c ⟨x, hx⟩))
    (fun _ ↦ ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ (n + 1)) x))

/-- Interior inverse $\Phi_x^{-1} : T_x X \to T_x X$ of `bMap c x` on $X^\circ = \{\rho > 0\}$. -/
def bMapInv (c : RhoCollar ρ) (x : X) :
    TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] TangentSpace (𝓡∂ (n + 1)) x :=
  @dite _ (x ∈ c.collarOpens) (Classical.propDecidable _)
    (fun hx ↦ ((collarDerivInv c ⟨x, hx⟩).comp
      (collarTangentScale c ⟨x, hx⟩ (collarLam c (ρ x))⁻¹)).comp
      (collarDeriv c ⟨x, hx⟩))
    (fun _ ↦ ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ (n + 1)) x))

lemma collarTangentScale_one (c : RhoCollar ρ) (x : c.collarOpens) :
    collarTangentScale c x 1 =
      ContinuousLinearMap.id ℝ
        (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (c.toDiffeomorph x)) := by
  ext ⟨v, w⟩
  exact Prod.ext rfl (one_smul ℝ w)

lemma collarTangentScale_comp (c : RhoCollar ρ) (x : c.collarOpens) (a b : ℝ) :
    (collarTangentScale c x a).comp (collarTangentScale c x b) =
      collarTangentScale c x (a * b) := by
  ext ⟨v, w⟩
  exact Prod.ext rfl (smul_smul a b w)

lemma bMap_eq_id_of_ge (c : RhoCollar ρ) {x : X} (hx : 2 * collarEps c / 3 ≤ ρ x) :
    bMap c x = ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ (n + 1)) x) := by
  dsimp only [bMap]
  by_cases hcol : x ∈ c.collarOpens
  · rw [dite_eq_left hcol, collarLam_eq_one c hx, collarTangentScale_one,
      ContinuousLinearMap.comp_id, collarDerivInv_comp_collarDeriv]
  · rw [dite_eq_right hcol]

lemma bMapInv_eq_id_of_ge (c : RhoCollar ρ) {x : X} (hx : 2 * collarEps c / 3 ≤ ρ x) :
    bMapInv c x = ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ (n + 1)) x) := by
  dsimp only [bMapInv]
  by_cases hcol : x ∈ c.collarOpens
  · rw [dite_eq_left hcol, collarLam_eq_one c hx, inv_one, collarTangentScale_one,
      ContinuousLinearMap.comp_id, collarDerivInv_comp_collarDeriv]
  · rw [dite_eq_right hcol]

lemma bMap_comp_bMapInv (c : RhoCollar ρ) {x : X} (hx : 0 < ρ x) :
    (bMap c x).comp (bMapInv c x) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ (n + 1)) x) := by
  dsimp only [bMap, bMapInv]
  by_cases hcol : x ∈ c.collarOpens
  · rw [dite_eq_left hcol, dite_eq_left hcol]
    have hpos := (collarLam_pos c hx).ne'
    calc
      (((collarDerivInv c ⟨x, hcol⟩).comp
            (collarTangentScale c ⟨x, hcol⟩ (collarLam c (ρ x)))).comp
          (collarDeriv c ⟨x, hcol⟩)).comp
        (((collarDerivInv c ⟨x, hcol⟩).comp
            (collarTangentScale c ⟨x, hcol⟩ (collarLam c (ρ x))⁻¹)).comp
          (collarDeriv c ⟨x, hcol⟩))
        = (collarDerivInv c ⟨x, hcol⟩).comp
            (((collarTangentScale c ⟨x, hcol⟩ (collarLam c (ρ x))).comp
              (((collarDeriv c ⟨x, hcol⟩).comp (collarDerivInv c ⟨x, hcol⟩)).comp
                (collarTangentScale c ⟨x, hcol⟩ (collarLam c (ρ x))⁻¹))).comp
              (collarDeriv c ⟨x, hcol⟩)) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (collarDerivInv c ⟨x, hcol⟩).comp (collarDeriv c ⟨x, hcol⟩) := by
          rw [collarDeriv_comp_collarDerivInv, ContinuousLinearMap.id_comp,
            collarTangentScale_comp, mul_inv_cancel₀ hpos, collarTangentScale_one,
            ContinuousLinearMap.id_comp]
      _ = ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ (n + 1)) x) :=
          collarDerivInv_comp_collarDeriv c ⟨x, hcol⟩
  · rw [dite_eq_right hcol, dite_eq_right hcol, ContinuousLinearMap.comp_id]

lemma bMapInv_comp_bMap (c : RhoCollar ρ) {x : X} (hx : 0 < ρ x) :
    (bMapInv c x).comp (bMap c x) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ (n + 1)) x) := by
  dsimp only [bMap, bMapInv]
  by_cases hcol : x ∈ c.collarOpens
  · rw [dite_eq_left hcol, dite_eq_left hcol]
    have hpos := (collarLam_pos c hx).ne'
    calc
      (((collarDerivInv c ⟨x, hcol⟩).comp
            (collarTangentScale c ⟨x, hcol⟩ (collarLam c (ρ x))⁻¹)).comp
          (collarDeriv c ⟨x, hcol⟩)).comp
        (((collarDerivInv c ⟨x, hcol⟩).comp
            (collarTangentScale c ⟨x, hcol⟩ (collarLam c (ρ x)))).comp
          (collarDeriv c ⟨x, hcol⟩))
        = (collarDerivInv c ⟨x, hcol⟩).comp
            (((collarTangentScale c ⟨x, hcol⟩ (collarLam c (ρ x))⁻¹).comp
              (((collarDeriv c ⟨x, hcol⟩).comp (collarDerivInv c ⟨x, hcol⟩)).comp
                (collarTangentScale c ⟨x, hcol⟩ (collarLam c (ρ x))))).comp
              (collarDeriv c ⟨x, hcol⟩)) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (collarDerivInv c ⟨x, hcol⟩).comp (collarDeriv c ⟨x, hcol⟩) := by
          rw [collarDeriv_comp_collarDerivInv, ContinuousLinearMap.id_comp,
            collarTangentScale_comp, inv_mul_cancel₀ hpos, collarTangentScale_one,
            ContinuousLinearMap.id_comp]
      _ = ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ (n + 1)) x) :=
          collarDerivInv_comp_collarDeriv c ⟨x, hcol⟩
  · rw [dite_eq_right hcol, dite_eq_right hcol, ContinuousLinearMap.comp_id]

lemma collarDeriv_snd_zero_eq_mvfderiv_rho (c : RhoCollar ρ) (x : c.collarOpens)
    (v : TangentSpace (𝓡∂ (n + 1)) x.1) :
    ((collarDeriv c x v).2 : EuclideanSpace ℝ (Fin 1)) 0 =
      mvfderiv (𝓡∂ (n + 1)) ρ x.1 v := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let proj0 : ↥((𝓡∂ (n + 1)).boundary X) ×
      TauCeti.EuclideanHalfSpace.normalIioOpens c.eps → ℝ :=
    fun p ↦ (p.2 : EuclideanHalfSpace 1).1 0
  have hproj0 : HasMFDerivAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ) proj0 (c.toDiffeomorph x)
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
          (ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 1) (c.toDiffeomorph x).2))).comp
        (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 n) (c.toDiffeomorph x).1)
          (TangentSpace (𝓡∂ 1) (c.toDiffeomorph x).2))) := by
    have hsnd : HasMFDerivAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ 1) Prod.snd (c.toDiffeomorph x)
        (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 n) (c.toDiffeomorph x).1)
          (TangentSpace (𝓡∂ 1) (c.toDiffeomorph x).2)) :=
      hasMFDerivAt_snd (I := 𝓡 n) (I' := 𝓡∂ 1) (c.toDiffeomorph x)
    have hval : HasMFDerivAt (𝓡∂ 1) (𝓡∂ 1)
        (Subtype.val : TauCeti.EuclideanHalfSpace.normalIioOpens c.eps → EuclideanHalfSpace 1)
        (c.toDiffeomorph x).2 (ContinuousLinearMap.id ℝ _) := by
      refine ⟨continuous_subtype_val.continuousAt, ?_⟩
      have h1 : HasFDerivWithinAt id (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
          (range (𝓡∂ 1))
          (extChartAt (𝓡∂ 1) (c.toDiffeomorph x).2 (c.toDiffeomorph x).2) :=
        hasFDerivWithinAt_id _ _
      refine h1.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [extChartAt_target_mem_nhdsWithin (c.toDiffeomorph x).2] with z hz
        exact (extChartAt (𝓡∂ 1) (c.toDiffeomorph x).2).right_inv hz
      · change ((extChartAt (𝓡∂ 1) (c.toDiffeomorph x).2).symm
            (extChartAt (𝓡∂ 1) (c.toDiffeomorph x).2 (c.toDiffeomorph x).2) :
            EuclideanHalfSpace 1).1 = _
        rw [(extChartAt (𝓡∂ 1) (c.toDiffeomorph x).2).left_inv (mem_extChartAt_source _)]
        rfl
    have hcoord : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ)
        (fun z : EuclideanHalfSpace 1 ↦ z.1 0) ((c.toDiffeomorph x).2 : EuclideanHalfSpace 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by
      refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.comp
        continuous_subtype_val.continuousAt, ?_⟩
      have hp : HasFDerivWithinAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (range (𝓡∂ 1))
          ((c.toDiffeomorph x).2 : EuclideanHalfSpace 1).1 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.hasFDerivWithinAt
      refine hp.congr (fun z hz ↦ ?_) ?_
      · rcases hz with ⟨w, rfl⟩
        change (((𝓡∂ 1).symm ((𝓡∂ 1) w) : EuclideanHalfSpace 1).1 0) = ((𝓡∂ 1) w) 0
        rw [(𝓡∂ 1).left_inv w]
        rfl
      · change (((𝓡∂ 1).symm ((𝓡∂ 1) ((c.toDiffeomorph x).2 : EuclideanHalfSpace 1)) :
            EuclideanHalfSpace 1).1 0) = _
        rw [(𝓡∂ 1).left_inv]
    exact (hcoord.comp (c.toDiffeomorph x).2 hval).comp (c.toDiffeomorph x) hsnd
  have hκ : MDifferentiableAt (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) c.toDiffeomorph x :=
    (c.toDiffeomorph.contMDiff.mdifferentiable (by simp)) x
  have hcomp := (hproj0.comp x hκ.hasMFDerivAt).mfderiv
  have hfn : proj0 ∘ c.toDiffeomorph = fun y : c.collarOpens ↦ ρ y.1 := by
    ext y; exact c.snd_eq_rho y
  rw [hfn] at hcomp
  have hsub := hasMFDerivAt_opens_subtype_val (n := n) x
  have hρd : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) ρ x.1 :=
    (ρ.contMDiff.mdifferentiable (by simp)) x.1
  have hcomp2 := (hρd.hasMFDerivAt.comp x hsub).mfderiv
  have hval1 := congrArg (fun T : TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] ℝ ↦ T v) hcomp
  have hval2 := congrArg (fun T : TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] ℝ ↦ T v) hcomp2
  have hfinal := hval1.symm.trans hval2
  rw [mvfderiv_apply_eq_mfderiv_apply]
  exact hfinal

/-- Restricting a smooth section of `TX` to an open subset `U : Opens X` yields a smooth section of
`TU`. -/
lemma contMDiff_section_restrict {U : TopologicalSpace.Opens X}
    {W : (x : X) → TangentSpace (𝓡∂ (n + 1)) x}
    (hW : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞ (T% W)) :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun x : U ↦ (⟨x, W x.1⟩ : TangentBundle (𝓡∂ (n + 1)) U)) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  intro x
  let W' : (y : U) → TangentSpace (𝓡∂ (n + 1)) y := fun y ↦ W y.1
  change ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞ (T% W') x
  rw [contMDiffAt_section_iff]
  have htr := (contMDiffAt_section_iff (IB := 𝓡∂ (n + 1)) (x₀ := x.1)).mp (hW x.1)
  have hcomp := htr.comp x (contMDiff_subtype_val (I := 𝓡∂ (n + 1)) (U := U) x)
  refine hcomp.congr_of_eventuallyEq ?_
  have hmem : (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x).baseSet ∈ 𝓝 x :=
    (trivializationAt _ _ x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x)
  filter_upwards [hmem] with y hy
  have hy_chart : y ∈ (chartAt (EuclideanHalfSpace (n + 1)) x).source := by
    simpa [TangentBundle.trivializationAt_baseSet] using hy
  have hy1_chart : y.1 ∈ (chartAt (EuclideanHalfSpace (n + 1)) x.1).source := hy_chart.2
  have hy1_triv :
      y.1 ∈ (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x.1).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hy1_chart
  have h1 := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x) hy (W' y)
  have h2 := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x.1) hy1_triv (W y.1)
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hy] at h1
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hy1_triv] at h2
  have hmd :
      MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, Euc n) (extChartAt (𝓡∂ (n + 1)) x.1) y.1 :=
    mdifferentiableAt_extChartAt hy1_chart
  have hder := (hmd.hasMFDerivAt.comp y (hasMFDerivAt_opens_subtype_val (n := n) y)).mfderiv
  have hfn : extChartAt (𝓡∂ (n + 1)) x.1 ∘ (Subtype.val : U → X) =
      extChartAt (𝓡∂ (n + 1)) x := rfl
  rw [hfn] at hder
  have hval :=
    congrArg (fun T : TangentSpace (𝓡∂ (n + 1)) y →L[ℝ] Euc n ↦ T (W y.1)) hder
  rw [← h1]
  exact hval.trans h2

private lemma trivializationAt_prod_snd {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
    (a b : M₁ × M₂)
    (hb : b ∈ (trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂)) a).baseSet)
    (v : TangentSpace (I₁.prod I₂) b) :
    (trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂)) a ⟨b, v⟩).2 =
      ((trivializationAt E₁ (TangentSpace I₁) a.1 ⟨b.1, v.1⟩).2,
        (trivializationAt E₂ (TangentSpace I₂) a.2 ⟨b.2, v.2⟩).2) := by
  have hb_chart : b ∈ (chartAt (ModelProd H₁ H₂) a).source := by
    simpa [TangentBundle.trivializationAt_baseSet] using hb
  have hb1 : b.1 ∈ (trivializationAt E₁ (TangentSpace I₁) a.1).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hb_chart.1
  have hb2 : b.2 ∈ (trivializationAt E₂ (TangentSpace I₂) a.2).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hb_chart.2
  have h := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂)) a) hb v
  have h1 := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (trivializationAt E₁ (TangentSpace I₁) a.1) hb1 v.1
  have h2 := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (trivializationAt E₂ (TangentSpace I₂) a.2) hb2 v.2
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hb] at h
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hb1] at h1
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hb2] at h2
  rw [← h, ← h1, ← h2]
  have hmd := mdifferentiableAt_extChartAt (I := I₁.prod I₂) hb_chart
  have hmd1 := mdifferentiableAt_extChartAt (I := I₁) hb_chart.1
  have hmd2 := mdifferentiableAt_extChartAt (I := I₂) hb_chart.2
  refine Prod.ext ?_ ?_
  · have hfst : HasMFDerivAt 𝓘(ℝ, E₁ × E₂) 𝓘(ℝ, E₁) Prod.fst
        (extChartAt (I₁.prod I₂) a b) (ContinuousLinearMap.fst ℝ E₁ E₂) :=
      hasMFDerivAt_fst (I := 𝓘(ℝ, E₁)) (I' := 𝓘(ℝ, E₂))
        (extChartAt (I₁.prod I₂) a b)
    have hcomp1 := (hfst.comp b hmd.hasMFDerivAt).mfderiv
    have hcomp2 := (hmd1.hasMFDerivAt.comp b (hasMFDerivAt_fst (I := I₁) (I' := I₂) b)).mfderiv
    have hfn : Prod.fst ∘ extChartAt (I₁.prod I₂) a = extChartAt I₁ a.1 ∘ Prod.fst := rfl
    rw [hfn] at hcomp1
    exact congrArg (fun T : TangentSpace (I₁.prod I₂) b →L[ℝ] E₁ ↦ T v)
      (hcomp1.symm.trans hcomp2)
  · have hsnd : HasMFDerivAt 𝓘(ℝ, E₁ × E₂) 𝓘(ℝ, E₂) Prod.snd
        (extChartAt (I₁.prod I₂) a b) (ContinuousLinearMap.snd ℝ E₁ E₂) :=
      hasMFDerivAt_snd (I := 𝓘(ℝ, E₁)) (I' := 𝓘(ℝ, E₂))
        (extChartAt (I₁.prod I₂) a b)
    have hcomp1 := (hsnd.comp b hmd.hasMFDerivAt).mfderiv
    have hcomp2 := (hmd2.hasMFDerivAt.comp b (hasMFDerivAt_snd (I := I₁) (I' := I₂) b)).mfderiv
    have hfn : Prod.snd ∘ extChartAt (I₁.prod I₂) a = extChartAt I₂ a.2 ∘ Prod.snd := rfl
    rw [hfn] at hcomp1
    exact congrArg (fun T : TangentSpace (I₁.prod I₂) b →L[ℝ] E₂ ↦ T v)
      (hcomp1.symm.trans hcomp2)

private lemma contMDiff_collar_pullback [IsManifold (𝓡∂ (n + 1)) 1 X]
    [IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X)]
    (c : RhoCollar ρ)
    [IsManifold (𝓡∂ 1) 1 (TauCeti.EuclideanHalfSpace.normalIioOpens c.eps)]
    (s : c.collarOpens →
      TangentBundle ((𝓡 n).prod (𝓡∂ 1))
        (↥((𝓡∂ (n + 1)).boundary X) × TauCeti.EuclideanHalfSpace.normalIioOpens c.eps))
    (hbase : ∀ x, (s x).1 = c.toDiffeomorph x)
    (hs : ContMDiff (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)).tangent ∞ s) :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun x : c.collarOpens ↦
        (⟨x.1, collarDerivInv c x (s x).2⟩ : TangentBundle (𝓡∂ (n + 1)) X)) := by
  have hpull : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun x : c.collarOpens ↦ tangentMap (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
        (Subtype.val : c.collarOpens → X)
        (tangentMap ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm (s x))) :=
    (ContMDiff.contMDiff_tangentMap
      (contMDiff_subtype_val (I := 𝓡∂ (n + 1)) (U := c.collarOpens) (n := ∞))
      (m := ∞) (by simp)).comp
      ((c.toDiffeomorph.symm.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hs)
  refine hpull.congr fun y ↦ ?_
  rw [tangentMap_opens_subtype_val]
  have hb1 : c.toDiffeomorph.symm (s y).1 = y := by
    rw [hbase y]; exact c.toDiffeomorph.symm_apply_apply y
  refine TotalSpace.ext (congrArg Subtype.val hb1.symm) ?_
  change HEq
    (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm
      (c.toDiffeomorph y) (s y).2)
    (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm (s y).1 (s y).2)
  rw [hbase y]

/-- Smoothness of `x ↦ (x, bMap c x (W x))` for any smooth vector field `W` on `X`. -/
theorem contMDiff_bMap_apply (c : RhoCollar ρ)
    {W : (x : X) → TangentSpace (𝓡∂ (n + 1)) x}
    (hW : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞ (T% W)) :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (T% (fun x ↦ bMap c x (W x))) := by
  intro x₀
  by_cases hcol : x₀ ∈ c.collarOpens
  · rw [← contMDiffAt_subtype_iff (U := c.collarOpens) (x := ⟨x₀, hcol⟩)]
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
      TauCeti.isManifold_boundary (n := n) (k := ∞) (M := X)
    let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
      IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    let _ : IsManifold (𝓡∂ 1) 1 (TauCeti.EuclideanHalfSpace.normalIioOpens c.eps) :=
      IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    let scaled : c.collarOpens → TangentBundle ((𝓡 n).prod (𝓡∂ 1))
        (↥((𝓡∂ (n + 1)).boundary X) × TauCeti.EuclideanHalfSpace.normalIioOpens c.eps) :=
      fun x ↦ ⟨c.toDiffeomorph x,
        collarTangentScale c x (collarLam c (ρ x.1)) (collarDeriv c x (W x.1))⟩
    have hpull := contMDiff_collar_pullback c scaled (fun _ ↦ rfl) (by
      have hWcol := contMDiff_section_restrict (U := c.collarOpens) hW
      have hpush : ContMDiff (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)).tangent ∞
          (fun x : c.collarOpens ↦ tangentMap (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1))
            c.toDiffeomorph (⟨x, W x.1⟩ : TangentBundle (𝓡∂ (n + 1)) c.collarOpens)) :=
        (c.toDiffeomorph.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hWcol
      intro x
      rw [contMDiffAt_totalSpace_iff]
      refine ⟨c.toDiffeomorph.contMDiff x, ?_⟩
      have hpush_triv := (contMDiffAt_totalSpace_iff.mp (hpush x)).2
      have hlam_sm : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
          (fun y : c.collarOpens ↦ collarLam c (ρ y.1)) x :=
        (((contDiff_collarLam c).contMDiff.comp ρ.contMDiff).comp
          (contMDiff_subtype_val (I := 𝓡∂ (n + 1)) (U := c.collarOpens))) x
      have hprod_sm : ContMDiffAt (𝓡∂ (n + 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) ∞
          (fun y : c.collarOpens ↦
            ((trivializationAt (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
                (TangentSpace ((𝓡 n).prod (𝓡∂ 1))) (c.toDiffeomorph x)
                (tangentMap (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) c.toDiffeomorph
                  (⟨y, W y.1⟩ : TangentBundle (𝓡∂ (n + 1)) c.collarOpens))).2.1,
              collarLam c (ρ y.1) •
                (trivializationAt (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
                  (TangentSpace ((𝓡 n).prod (𝓡∂ 1))) (c.toDiffeomorph x)
                  (tangentMap (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) c.toDiffeomorph
                    (⟨y, W y.1⟩ : TangentBundle (𝓡∂ (n + 1)) c.collarOpens))).2.2)) x :=
        (contDiff_fst.contMDiff.contMDiffAt.comp _ hpush_triv).prodMk_space
          (hlam_sm.smul (contDiff_snd.contMDiff.contMDiffAt.comp _ hpush_triv))
      refine hprod_sm.congr_of_eventuallyEq ?_
      have hsrc : ∀ᶠ y in 𝓝 x, c.toDiffeomorph y ∈
          (trivializationAt (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
            (TangentSpace ((𝓡 n).prod (𝓡∂ 1))) (c.toDiffeomorph x)).baseSet :=
        c.toDiffeomorph.continuous.continuousAt.preimage_mem_nhds
          ((trivializationAt _ _ (c.toDiffeomorph x)).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt _ _ _))
      filter_upwards [hsrc] with y hy
      have htr1 := trivializationAt_prod_snd (I₁ := 𝓡 n) (I₂ := 𝓡∂ 1)
        (c.toDiffeomorph x) (c.toDiffeomorph y) hy
        (collarTangentScale c y (collarLam c (ρ y.1)) (collarDeriv c y (W y.1)))
      have htr2 := trivializationAt_prod_snd (I₁ := 𝓡 n) (I₂ := 𝓡∂ 1)
        (c.toDiffeomorph x) (c.toDiffeomorph y) hy (collarDeriv c y (W y.1))
      let tr := trivializationAt (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
        (TangentSpace ((𝓡 n).prod (𝓡∂ 1))) (c.toDiffeomorph x)
      change (tr ⟨c.toDiffeomorph y,
            collarTangentScale c y (collarLam c (ρ y.1)) (collarDeriv c y (W y.1))⟩).2 =
        ((tr ⟨c.toDiffeomorph y, collarDeriv c y (W y.1)⟩).2.1,
          collarLam c (ρ y.1) • (tr ⟨c.toDiffeomorph y, collarDeriv c y (W y.1)⟩).2.2)
      dsimp only [tr]
      rw [htr1, htr2]
      refine Prod.ext rfl ?_
      exact ((trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡∂ 1))
        (c.toDiffeomorph x).2).linear ℝ hy.2).map_smul _ _)
    refine (hpull ⟨x₀, hcol⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    dsimp [bMap, scaled]
    rw [dite_eq_left y.2]
    rfl
  · have hge : 2 * collarEps c / 3 < ρ x₀ := by
      have hnot : ¬ ρ x₀ < c.eps := fun h ↦ hcol (mem_collarOpens_of_lt_eps c h)
      linarith [collarEps_le_eps c, collarEps_pos c]
    have hopen : IsOpen {x : X | 2 * collarEps c / 3 < ρ x} :=
      isOpen_lt continuous_const ρ.contMDiff.continuous
    refine (hW x₀).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hge] with x hx
    exact TotalSpace.ext rfl (heq_of_eq (by rw [bMap_eq_id_of_ge c hx.le]; rfl))

end CollarEndomorphism

/-! ### Section 2: Smooth $\mathrm{b}$-Vector Field Correspondence -/

section BVectorFields

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Real $\mathrm{b}$-vector field predicate: a real derivation $\delta$ of
$C^\infty(X; \mathbb{R})$ with $\delta(\rho) \in \rho \cdot C^\infty(X; \mathbb{R})$. -/
def IsRealBVectorField (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    Prop :=
  ∃ h : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯, δ ρ = ρ * h

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
lemma isRealBVectorField_re
    {V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _}
    (hV : IsBVectorField ρ V) : IsRealBVectorField ρ V.re := by
  rcases hV with ⟨g, hg⟩
  refine ⟨g.re, ?_⟩
  ext x
  have hx := congrArg (fun f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦ (f x).re) hg
  simpa [Derivation.re_apply] using hx

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
lemma isRealBVectorField_im
    {V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _}
    (hV : IsBVectorField ρ V) : IsRealBVectorField ρ V.im := by
  rcases hV with ⟨g, hg⟩
  refine ⟨g.im, ?_⟩
  ext x
  have hx := congrArg (fun f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦ (f x).im) hg
  simpa [Derivation.im_apply] using hx

/-- Globally smooth tangent section $W \in \Gamma^\infty(TX)$ corresponding to a real
$\mathrm{b}$-vector field $\delta$ via $\Phi_x(W(x)) = \mathrm{vec}(\delta)(x)$. -/
def realBVectorFieldSection [T2Space X] (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (x : X) : TangentSpace (𝓡∂ (n + 1)) x :=
  @dite _ (x ∈ c.collarOpens) (Classical.propDecidable _)
    (fun hx ↦ collarDerivInv c ⟨x, hx⟩
      ((collarDeriv c ⟨x, hx⟩ (realDerivationVectorField δ x)).1,
        EuclideanSpace.single (0 : Fin 1) (hδ.choose x / collarMu c hρ x)))
    (fun _ ↦ realDerivationVectorField δ x)

lemma bMap_realBVectorFieldSection [T2Space X] (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (x : X) :
    bMap c x (realBVectorFieldSection c hρ δ hδ x) = realDerivationVectorField δ x := by
  dsimp only [bMap, realBVectorFieldSection]
  by_cases hx : x ∈ c.collarOpens
  · rw [dite_eq_left hx, dite_eq_left hx]
    simp only [ContinuousLinearMap.comp_apply]
    have hmid : collarDeriv c ⟨x, hx⟩
        (collarDerivInv c ⟨x, hx⟩
          ((collarDeriv c ⟨x, hx⟩ (realDerivationVectorField δ x)).1,
            EuclideanSpace.single (0 : Fin 1) (hδ.choose x / collarMu c hρ x))) =
        ((collarDeriv c ⟨x, hx⟩ (realDerivationVectorField δ x)).1,
          EuclideanSpace.single (0 : Fin 1) (hδ.choose x / collarMu c hρ x)) := by
      simpa using congrArg (fun T : _ →L[ℝ] _ ↦ T _)
        (collarDeriv_comp_collarDerivInv c ⟨x, hx⟩)
    rw [hmid]
    have hsnd : collarLam c (ρ x) •
        EuclideanSpace.single (0 : Fin 1) (hδ.choose x / collarMu c hρ x) =
        (collarDeriv c ⟨x, hx⟩ (realDerivationVectorField δ x)).2 := by
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [collarDeriv_snd_zero_eq_mvfderiv_rho, mvfderiv_realDerivationVectorField]
      have hchoose : δ ρ x = ρ x * hδ.choose x := by
        simpa using congrArg (fun f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ ↦ f x) hδ.choose_spec
      rw [hchoose, ← rho_mul_collarMu c hρ x]
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true]
      have hmu : collarMu c hρ x ≠ 0 := (collarMu_pos c hρ x).ne'
      field_simp [hmu]
    have hpair : collarTangentScale c ⟨x, hx⟩ (collarLam c (ρ x))
        ((collarDeriv c ⟨x, hx⟩ (realDerivationVectorField δ x)).1,
          EuclideanSpace.single (0 : Fin 1) (hδ.choose x / collarMu c hρ x)) =
        collarDeriv c ⟨x, hx⟩ (realDerivationVectorField δ x) :=
      Prod.ext rfl hsnd
    rw [hpair]
    simpa using congrArg (fun T : _ →L[ℝ] _ ↦ T (realDerivationVectorField δ x))
      (collarDerivInv_comp_collarDeriv c ⟨x, hx⟩)
  · rw [dite_eq_right hx, dite_eq_right hx]
    rfl

lemma realBVectorFieldSection_eq_bMapInv [T2Space X] (c : RhoCollar ρ)
    (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) {x : X} (hx : 0 < ρ x) :
    realBVectorFieldSection c hρ δ hδ x = bMapInv c x (realDerivationVectorField δ x) := by
  have h1 := congrArg (bMapInv c x) (bMap_realBVectorFieldSection c hρ δ hδ x)
  have h2 := congrArg (fun T : _ →L[ℝ] _ ↦ T (realBVectorFieldSection c hρ δ hδ x))
    (bMapInv_comp_bMap c hx)
  exact h2.symm.trans h1

private lemma trivializationAt_normalIio_snd {ε : ℝ}
    [IsManifold (𝓡∂ 1) 1 (TauCeti.EuclideanHalfSpace.normalIioOpens ε)]
    (a b : TauCeti.EuclideanHalfSpace.normalIioOpens ε)
    (hb : b ∈
      (trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡∂ 1)) a).baseSet)
    (v : EuclideanSpace ℝ (Fin 1)) :
    (trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡∂ 1)) a
      ⟨b, v⟩).2 = v := by
  have h := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡∂ 1)) a) hb v
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hb] at h
  have hb_src : b ∈ (extChartAt (𝓡∂ 1) a).source := by
    simpa [TangentBundle.trivializationAt_baseSet] using hb
  have hmf : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (extChartAt (𝓡∂ 1) a) b (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
    refine ⟨(continuousOn_extChartAt _).continuousAt
      ((isOpen_extChartAt_source _).mem_nhds hb_src), ?_⟩
    have hid : HasFDerivWithinAt id
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
        (range (𝓡∂ 1)) (extChartAt (𝓡∂ 1) b b) :=
      hasFDerivWithinAt_id _ _
    refine hid.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin b] with z hz
      exact (extChartAt (𝓡∂ 1) b).right_inv hz
    · change ((extChartAt (𝓡∂ 1) b).symm (extChartAt (𝓡∂ 1) b b) :
          EuclideanHalfSpace 1).1 = _
      rw [(extChartAt (𝓡∂ 1) b).left_inv (mem_extChartAt_source _)]
      rfl
  rw [hmf.mfderiv] at h
  exact h.symm

/-- Smoothness of `realBVectorFieldSection` across the entire manifold including $\partial X$. -/
theorem contMDiff_realBVectorFieldSection [T2Space X] (c : RhoCollar ρ)
    (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (T% (realBVectorFieldSection c hρ δ hδ)) := by
  have hV : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (T% (realDerivationVectorField δ)) := contMDiff_realDerivationVectorField δ
  intro x₀
  by_cases hcol : x₀ ∈ c.collarOpens
  · rw [← contMDiffAt_subtype_iff (U := c.collarOpens) (x := ⟨x₀, hcol⟩)]
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
      TauCeti.isManifold_boundary (n := n) (k := ∞) (M := X)
    let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
      IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    let _ : IsManifold (𝓡∂ 1) 1 (TauCeti.EuclideanHalfSpace.normalIioOpens c.eps) :=
      IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    let qfun : c.collarOpens → ℝ := fun x ↦ hδ.choose x.1 / collarMu c hρ x.1
    let lifted : c.collarOpens → TangentBundle ((𝓡 n).prod (𝓡∂ 1))
        (↥((𝓡∂ (n + 1)).boundary X) × TauCeti.EuclideanHalfSpace.normalIioOpens c.eps) :=
      fun x ↦ ⟨c.toDiffeomorph x,
        ((collarDeriv c x (realDerivationVectorField δ x.1)).1,
          EuclideanSpace.single (0 : Fin 1) (qfun x))⟩
    have hpull := contMDiff_collar_pullback c lifted (fun _ ↦ rfl) (by
      have hVcol := contMDiff_section_restrict (U := c.collarOpens) hV
      have hpush : ContMDiff (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)).tangent ∞
          (fun x : c.collarOpens ↦ tangentMap (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1))
            c.toDiffeomorph (⟨x, realDerivationVectorField δ x.1⟩ :
              TangentBundle (𝓡∂ (n + 1)) c.collarOpens)) :=
        (c.toDiffeomorph.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hVcol
      have hqfun : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ qfun := fun x ↦ by
        have hinv : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
            (fun y : X ↦ (collarMu c hρ y)⁻¹) x.1 :=
          (contDiffAt_inv (𝕜 := ℝ) (collarMu_pos c hρ x.1).ne').contMDiffAt.comp x.1
            ((collarMu c hρ).contMDiff x.1)
        have hq_at : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
            (fun y : X ↦ hδ.choose y / collarMu c hρ y) x.1 :=
          ((hδ.choose.contMDiff x.1).mul hinv).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv])
        exact hq_at.comp x (contMDiff_subtype_val (I := 𝓡∂ (n + 1)) x)
      intro x
      rw [contMDiffAt_totalSpace_iff]
      refine ⟨c.toDiffeomorph.contMDiff x, ?_⟩
      have hpush_triv := (contMDiffAt_totalSpace_iff.mp (hpush x)).2
      have hsingle : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
          (fun y : c.collarOpens ↦ EuclideanSpace.single (0 : Fin 1) (qfun y)) x := by
        have hlin : ContDiff ℝ ∞
            (fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
          contDiff_id.smul contDiff_const
        have hsm := hlin.contMDiff.contMDiffAt.comp x (hqfun x)
        refine hsm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
        ext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp
      have hpair_sm : ContMDiffAt (𝓡∂ (n + 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) ∞
          (fun y : c.collarOpens ↦
            ((trivializationAt (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
                (TangentSpace ((𝓡 n).prod (𝓡∂ 1))) (c.toDiffeomorph x)
                (tangentMap (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) c.toDiffeomorph
                  (⟨y, realDerivationVectorField δ y.1⟩ :
                    TangentBundle (𝓡∂ (n + 1)) c.collarOpens))).2.1,
              EuclideanSpace.single (0 : Fin 1) (qfun y))) x :=
        (contDiff_fst.contMDiff.contMDiffAt.comp _ hpush_triv).prodMk_space hsingle
      refine hpair_sm.congr_of_eventuallyEq ?_
      have hsrc : ∀ᶠ y in 𝓝 x, c.toDiffeomorph y ∈
          (trivializationAt (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
            (TangentSpace ((𝓡 n).prod (𝓡∂ 1))) (c.toDiffeomorph x)).baseSet :=
        c.toDiffeomorph.continuous.continuousAt.preimage_mem_nhds
          ((trivializationAt _ _ (c.toDiffeomorph x)).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt _ _ _))
      filter_upwards [hsrc] with y hy
      have htr1 := trivializationAt_prod_snd (I₁ := 𝓡 n) (I₂ := 𝓡∂ 1)
        (c.toDiffeomorph x) (c.toDiffeomorph y) hy
        ((collarDeriv c y (realDerivationVectorField δ y.1)).1,
          EuclideanSpace.single (0 : Fin 1) (qfun y))
      have htr2 := trivializationAt_prod_snd (I₁ := 𝓡 n) (I₂ := 𝓡∂ 1)
        (c.toDiffeomorph x) (c.toDiffeomorph y) hy
        (collarDeriv c y (realDerivationVectorField δ y.1))
      let tr := trivializationAt (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
        (TangentSpace ((𝓡 n).prod (𝓡∂ 1))) (c.toDiffeomorph x)
      change (tr ⟨c.toDiffeomorph y,
            ((collarDeriv c y (realDerivationVectorField δ y.1)).1,
              EuclideanSpace.single (0 : Fin 1) (qfun y))⟩).2 =
        ((tr ⟨c.toDiffeomorph y, collarDeriv c y (realDerivationVectorField δ y.1)⟩).2.1,
          EuclideanSpace.single (0 : Fin 1) (qfun y))
      dsimp only [tr]
      rw [htr1, htr2]
      refine Prod.ext rfl ?_
      exact trivializationAt_normalIio_snd (c.toDiffeomorph x).2 (c.toDiffeomorph y).2
        hy.2 (EuclideanSpace.single (0 : Fin 1) (qfun y)))
    refine (hpull ⟨x₀, hcol⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    dsimp [realBVectorFieldSection, lifted, qfun]
    rw [dite_eq_left y.2]
  · have hge : 2 * collarEps c / 3 < ρ x₀ := by
      have hnot : ¬ ρ x₀ < c.eps := fun h ↦ hcol (mem_collarOpens_of_lt_eps c h)
      linarith [collarEps_le_eps c, collarEps_pos c]
    have hopen : IsOpen {x : X | 2 * collarEps c / 3 < ρ x} :=
      isOpen_lt continuous_const ρ.contMDiff.continuous
    refine (hV x₀).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hge] with x hx
    have hpos : 0 < ρ x := by linarith [collarEps_pos c]
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    rw [realBVectorFieldSection_eq_bMapInv c hρ δ hδ hpos, bMapInv_eq_id_of_ge c hx.le]
    rfl

lemma realBVectorFieldSection_unique (hρ : IsSmoothBoundaryDefFun ρ)
    {W₁ W₂ : (x : X) → TangentSpace (𝓡∂ (n + 1)) x}
    (hW₁ : Continuous (T% W₁)) (hW₂ : Continuous (T% W₂))
    (heq : ∀ x : X, 0 < ρ x → W₁ x = W₂ x) :
    ∀ x : X, W₁ x = W₂ x := by
  let _ : MeasurableSpace (Euc n) := borel _
  have _ : BorelSpace (Euc n) := ⟨rfl⟩
  have hdense : Dense ((𝓡∂ (n + 1)).boundary X)ᶜ :=
    (TauCeti.isNullSet_boundary (I := 𝓡∂ (n + 1)) (M := X)).dense_compl
  intro x
  let tr := trivializationAt (Euc n) (TangentSpace (𝓡∂ (n + 1))) x
  let f₁ : X → Euc n := fun y ↦ (tr (T% W₁ y)).2
  let f₂ : X → Euc n := fun y ↦ (tr (T% W₂ y)).2
  have hcont : ∀ (W : (y : X) → TangentSpace (𝓡∂ (n + 1)) y), Continuous (T% W) →
      ContinuousAt (fun y ↦ (tr (T% W y)).2) x := fun W hW ↦ by
    have hmem : (T% W x) ∈ tr.source := by
      rw [tr.mem_source]; exact mem_baseSet_trivializationAt _ _ _
    have htr : ContinuousAt (fun p ↦ (tr p).2) (T% W x) :=
      continuous_snd.continuousAt.comp
        (tr.continuousOn.continuousAt (tr.open_source.mem_nhds hmem))
    exact ContinuousAt.comp (f := T% W) (g := fun p ↦ (tr p).2) htr hW.continuousAt
  have hf₁ : ContinuousAt f₁ x := hcont W₁ hW₁
  have hf₂ : ContinuousAt f₂ x := hcont W₂ hW₂
  have hfx : f₁ x = f₂ x := by
    by_contra hne
    obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hdisj⟩ := t2_separation hne
    have hnhds : f₁ ⁻¹' U₁ ∩ f₂ ⁻¹' U₂ ∈ 𝓝 x :=
      Filter.inter_mem (hf₁.preimage_mem_nhds (hU₁.mem_nhds hx₁))
        (hf₂.preimage_mem_nhds (hU₂.mem_nhds hx₂))
    obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hnhds
    obtain ⟨y, hyV, hyint⟩ := hdense.inter_open_nonempty V hVopen ⟨x, hxV⟩
    have hint : (𝓡∂ (n + 1)).IsInteriorPoint y :=
      ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint y).mpr hyint
    have hpos : 0 < ρ y := (hρ.pos_iff_isInteriorPoint y).mpr hint
    have hy_eq : f₁ y = f₂ y := by simp [f₁, f₂, heq y hpos]
    have hmem := hVsub hyV
    exact Set.disjoint_left.mp hdisj hmem.1 (hy_eq ▸ hmem.2)
  have hmem_x : x ∈ tr.baseSet := mem_baseSet_trivializationAt _ _ _
  have h1 := tr.left_inv (x := (T% W₁ x)) (by rwa [tr.mem_source])
  have h2 := tr.left_inv (x := (T% W₂ x)) (by rwa [tr.mem_source])
  have hproj1 : (tr (T% W₁ x)).1 = x := tr.coe_fst (by rwa [tr.mem_source])
  have hproj2 : (tr (T% W₂ x)).1 = x := tr.coe_fst (by rwa [tr.mem_source])
  have htr_eq : tr.toOpenPartialHomeomorph (T% W₁ x) =
      tr.toOpenPartialHomeomorph (T% W₂ x) :=
    Prod.ext (hproj1.trans hproj2.symm) hfx
  have hmk : (T% W₁ x) = (T% W₂ x) := by rw [← h1, htr_eq, h2]
  exact eq_of_heq (TotalSpace.mk.inj hmk).2

end BVectorFields

end Microlocal

