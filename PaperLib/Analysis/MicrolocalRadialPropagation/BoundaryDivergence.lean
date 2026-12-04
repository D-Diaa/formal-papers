module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BDivergence
public import PaperLib.Analysis.MicrolocalRadialPropagation.CollarMetric

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity

/-!
# Boundary Restriction of $\mathrm{b}$-Vector Fields and $\mathrm{b}$-Divergence

Restricts smooth $\mathrm{b}$-vector fields and $\mathrm{b}$-divergences on a compact smooth
manifold with boundary $(X, \rho)$ equipped with a collar product metric to the boundary manifold
$\partial X$.

## Main declarations

- `Microlocal.restrictToBoundaryReal`, `Microlocal.restrictToBoundary`: smooth restriction of
  real- and complex-valued smooth functions from $X$ to $\partial X$.
- `Microlocal.collarExtendBoundaryReal`, `Microlocal.collarExtendBoundary`: smooth collar extension
  of smooth functions from $\partial X$ to $X$.
- `Microlocal.bdryVectorField`, `Microlocal.contMDiff_bdryVectorField`: the smooth tangent vector
  field on $\partial X$ induced by a real $\mathrm{b}$-vector field.
- `Microlocal.restrictRealBVectorField`, `Microlocal.restrictBVectorField`: boundary restrictions
  of real and complex $\mathrm{b}$-vector fields as derivations on $C^\infty(\partial X)$.
- `Microlocal.bDiv_restrict_boundary`: under a collar product metric, the boundary value of the
  $\mathrm{b}$-divergence $\mathrm{div}_{\mathrm{b}}(\delta)|_{\partial X}$ equals the boundary
  Riemannian divergence $\mathrm{div}_{\partial X}(\delta|_{\partial X})$.
- `Microlocal.bdryInner_restrictBVectorField_eq`: formal-adjoint identity on $\partial X$ matching
  the restriction of `bVectorFieldFormalAdjoint`.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: boundary restriction and
  formal-adjoint compatibility for `mellinNormalOp_formalAdjoint` in
  `Microlocal.melrose_bCalculus_exists`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace Microlocal

open PaperLib.Analysis.MicrolocalRadialPropagation

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-! ### Section 1: Boundary Restriction and Smooth Collar Extension -/

section Restriction

variable [IsManifold (𝓡∂ (n + 1)) ∞ X]

/-- Smooth restriction of a real-valued smooth function on $X$ to the boundary $\partial X$. -/
@[expose] def restrictToBoundaryReal (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); ℝ⟯ :=
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  ⟨fun y ↦ f y.1,
    f.contMDiff.comp
      (TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := n) (k := ∞) X).contMDiff⟩

@[simp]
lemma restrictToBoundaryReal_apply (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (y : ↥((𝓡∂ (n + 1)).boundary X)) :
    restrictToBoundaryReal f y = f y.1 := rfl

/-- Smooth restriction of a complex-valued smooth function on $X$ to the boundary $\partial X$. -/
@[expose] def restrictToBoundary (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ :=
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  ⟨fun y ↦ f y.1,
    f.contMDiff.comp
      (TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := n) (k := ∞) X).contMDiff⟩

@[simp]
lemma restrictToBoundary_apply (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (y : ↥((𝓡∂ (n + 1)).boundary X)) :
    restrictToBoundary f y = f y.1 := rfl

@[simp]
lemma restrictToBoundary_zero :
    restrictToBoundary (n := n) (X := X) 0 = 0 := rfl

@[simp]
lemma restrictToBoundary_one :
    restrictToBoundary (n := n) (X := X) 1 = 1 := rfl

@[simp]
lemma restrictToBoundary_add (f g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    restrictToBoundary (f + g) = restrictToBoundary f + restrictToBoundary g := rfl

@[simp]
lemma restrictToBoundary_sub (f g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    restrictToBoundary (f - g) = restrictToBoundary f - restrictToBoundary g := rfl

@[simp]
lemma restrictToBoundary_neg (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    restrictToBoundary (-f) = -restrictToBoundary f := rfl

@[simp]
lemma restrictToBoundary_mul (f g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    restrictToBoundary (f * g) = restrictToBoundary f * restrictToBoundary g := rfl

@[simp]
lemma restrictToBoundary_smul (c : ℂ) (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    restrictToBoundary (c • f) = c • restrictToBoundary f := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  ext y
  simp

@[simp]
lemma restrictToBoundary_conj (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    restrictToBoundary (ContMDiffMap.conj f) = ContMDiffMap.conj (restrictToBoundary f) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  ext y
  simp

@[simp]
lemma restrictToBoundary_ofReal (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    restrictToBoundary (ContMDiffMap.ofReal f) =
      ContMDiffMap.ofReal (restrictToBoundaryReal f) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  ext y
  simp

private def collarCut (c : RhoCollar ρ) (t : ℝ) : ℝ :=
  1 - Real.smoothTransition (4 * t / c.eps - 2)

private lemma contDiff_collarCut (c : RhoCollar ρ) : ContDiff ℝ ∞ (collarCut c) :=
  contDiff_const.sub <| Real.smoothTransition.contDiff.comp <|
    ((contDiff_const.mul contDiff_id).div_const c.eps).sub contDiff_const

private lemma collarCut_eq_one_of_le (c : RhoCollar ρ) {t : ℝ} (ht : t ≤ c.eps / 2) :
    collarCut c t = 1 := by
  have hle : 4 * t / c.eps - 2 ≤ 0 := by
    have hdiv : 4 * t / c.eps ≤ 2 := by
      rw [div_le_iff₀ c.eps_pos]
      linarith
    linarith
  simp [collarCut, Real.smoothTransition.zero_of_nonpos hle]

private lemma collarCut_eq_zero_of_ge (c : RhoCollar ρ) {t : ℝ} (ht : 3 * c.eps / 4 ≤ t) :
    collarCut c t = 0 := by
  have hge : 1 ≤ 4 * t / c.eps - 2 := by
    have hdiv : 3 ≤ 4 * t / c.eps := by
      rw [le_div_iff₀ c.eps_pos]
      linarith
    linarith
  simp [collarCut, Real.smoothTransition.one_of_one_le hge]

/-- Smooth collar extension of a real-valued smooth boundary function $h \in C^\infty(\partial X)$
to $X$, constant along normal rays on $\{\rho \le \varepsilon / 2\}$ and vanishing on
$\{\rho \ge 3 \varepsilon / 4\}$. -/
def collarExtendBoundaryReal (c : RhoCollar ρ)
    (h : let _ : IsManifold (𝓡∂ (n + 1)) 1 X :=
        IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); ℝ⟯) :
    C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ := by
  classical
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  refine ⟨fun x ↦ if hx : x ∈ c.collarOpens then
      collarCut c (ρ x) * h (c.toDiffeomorph ⟨x, hx⟩).1 else 0, ?_⟩
  intro x
  by_cases hx : x ∈ c.collarOpens
  · let F : c.collarOpens → ℝ := fun z ↦ collarCut c (ρ z.1) * h (c.toDiffeomorph z).1
    have hF_cd : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ F :=
      ((contDiff_collarCut c).contMDiff.comp (ρ.contMDiff.comp contMDiff_subtype_val)).mul
        (h.contMDiff.comp (contMDiff_fst.comp c.toDiffeomorph.contMDiff))
    rw [← contMDiffAt_subtype_iff (U := c.collarOpens) (x := ⟨x, hx⟩)]
    exact (hF_cd ⟨x, hx⟩).congr_of_eventuallyEq
      (Eventually.of_forall fun z : c.collarOpens ↦ by simp [z.2, F])
  · have hge : c.eps ≤ ρ x := by
      have hnot : ¬ ρ x < c.eps := fun hlt ↦
        hx (by change x ∈ (c.collarOpens : Set X); rw [c.collarOpens_eq]; exact hlt)
      exact le_of_not_gt hnot
    have hlt_x : 3 * c.eps / 4 < ρ x := by linarith [c.eps_pos]
    have hnhds : {y : X | 3 * c.eps / 4 < ρ y} ∈ 𝓝 x :=
      (isOpen_lt (f := fun _ : X ↦ 3 * c.eps / 4) continuous_const
        ρ.contMDiff.continuous).mem_nhds hlt_x
    refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y hy
    by_cases hy' : y ∈ c.collarOpens
    · simp only [hy', ↓reduceDIte, collarCut_eq_zero_of_ge c (le_of_lt hy), zero_mul]
    · simp only [hy', ↓reduceDIte]

private lemma collarExtendBoundaryReal_apply_of_mem (c : RhoCollar ρ)
    (h : let _ : IsManifold (𝓡∂ (n + 1)) 1 X :=
        IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); ℝ⟯)
    {x : X} (hx : x ∈ c.collarOpens) :
    collarExtendBoundaryReal c h x =
      collarCut c (ρ x) * h (c.toDiffeomorph ⟨x, hx⟩).1 := by
  classical
  change (if hx' : x ∈ c.collarOpens then
    collarCut c (ρ x) * h (c.toDiffeomorph ⟨x, hx'⟩).1 else 0) = _
  simp only [hx, ↓reduceDIte]

lemma collarExtendBoundaryReal_apply_of_le_half (c : RhoCollar ρ)
    (h : let _ : IsManifold (𝓡∂ (n + 1)) 1 X :=
        IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); ℝ⟯)
    {x : X} (hx : ρ x ≤ c.eps / 2) :
    have hx_mem : x ∈ c.collarOpens := by
      change x ∈ (c.collarOpens : Set X)
      rw [c.collarOpens_eq]
      exact lt_of_le_of_lt hx (by linarith [c.eps_pos])
    collarExtendBoundaryReal c h x = h (c.toDiffeomorph ⟨x, hx_mem⟩).1 := by
  intro hx_mem
  rw [collarExtendBoundaryReal_apply_of_mem c h hx_mem, collarCut_eq_one_of_le c hx, one_mul]

lemma collarExtendBoundaryReal_collarParam (c : RhoCollar ρ)
    (h : let _ : IsManifold (𝓡∂ (n + 1)) 1 X :=
        IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); ℝ⟯)
    (y : ↥((𝓡∂ (n + 1)).boundary X)) {t : ℝ} (ht : t ∈ Ico 0 c.eps)
    (ht_half : t ≤ c.eps / 2) :
    collarExtendBoundaryReal c h (collarParam c y ht) = h y := by
  have hρt : ρ (collarParam c y ht) ≤ c.eps / 2 := by
    rw [rho_collarParam c y ht]
    exact ht_half
  rw [collarExtendBoundaryReal_apply_of_le_half c h hρt]
  congr 1
  have hsub : (⟨collarParam c y ht, by
      change collarParam c y ht ∈ (c.collarOpens : Set X)
      rw [c.collarOpens_eq]
      exact lt_of_le_of_lt hρt (by linarith [c.eps_pos])⟩ : c.collarOpens) =
      c.toDiffeomorph.symm (y, ⟨TauCeti.EuclideanHalfSpace.normalRay t, by
        rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
          TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left ht.1]
        exact ht.2⟩) := Subtype.ext (collarParam_eq c y ht)
  rw [hsub, c.toDiffeomorph.apply_symm_apply]

lemma restrictToBoundaryReal_collarExtendBoundaryReal (c : RhoCollar ρ)
    (hρ : IsSmoothBoundaryDefFun ρ)
    (h : let _ : IsManifold (𝓡∂ (n + 1)) 1 X :=
        IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); ℝ⟯) :
    restrictToBoundaryReal (collarExtendBoundaryReal c h) = h := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  ext y
  have h0 : ρ y.1 = 0 := (hρ.eq_zero_iff y.1).mpr y.2
  have hle : ρ y.1 ≤ c.eps / 2 := by linarith [c.eps_pos]
  rw [restrictToBoundaryReal_apply, collarExtendBoundaryReal_apply_of_le_half c h hle,
    c.apply_boundary y]

/-- Complex smooth collar extension of $h \in C^\infty(\partial X; \mathbb{C})$ to $X$. -/
def collarExtendBoundary (c : RhoCollar ρ)
    (h : let _ : IsManifold (𝓡∂ (n + 1)) 1 X :=
        IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  ContMDiffMap.ofReal (collarExtendBoundaryReal c h.re) +
    Complex.I • ContMDiffMap.ofReal (collarExtendBoundaryReal c h.im)

lemma restrictToBoundary_collarExtendBoundary (c : RhoCollar ρ)
    (hρ : IsSmoothBoundaryDefFun ρ)
    (h : let _ : IsManifold (𝓡∂ (n + 1)) 1 X :=
        IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    restrictToBoundary (collarExtendBoundary c h) = h := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  ext y
  simp only [collarExtendBoundary, restrictToBoundary_add, restrictToBoundary_smul,
    restrictToBoundary_ofReal, restrictToBoundaryReal_collarExtendBoundaryReal c hρ,
    ContMDiffMap.coe_add, ContMDiffMap.complex_smul_apply, ContMDiffMap.ofReal_apply,
    ContMDiffMap.re_apply, ContMDiffMap.im_apply, Pi.add_apply]
  rw [mul_comm Complex.I]
  exact Complex.re_add_im (h y)

end Restriction

/-! ### Section 2: Boundary Restriction of $\mathrm{b}$-Vector Fields -/

section BVectorRestriction

variable [IsManifold (𝓡∂ (n + 1)) ∞ X] [T2Space X]

omit [T2Space X] in
lemma mem_collarOpens_of_boundary (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (y : ↥((𝓡∂ (n + 1)).boundary X)) : y.1 ∈ c.collarOpens := by
  change y.1 ∈ (c.collarOpens : Set X)
  rw [c.collarOpens_eq]
  change ρ y.1 < c.eps
  rw [(hρ.eq_zero_iff y.1).mpr y.2]
  exact c.eps_pos

/-- Boundary inclusion into the open collar `c.collarOpens`. -/
def bdryToCollar (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (y : ↥((𝓡∂ (n + 1)).boundary X)) : c.collarOpens :=
  ⟨y.1, mem_collarOpens_of_boundary c hρ y⟩

private def zeroNormalHalf (c : RhoCollar ρ) :
    TauCeti.EuclideanHalfSpace.normalIioOpens c.eps :=
  ⟨TauCeti.EuclideanHalfSpace.normalRay 0, by
    rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
      TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_self]
    exact c.eps_pos⟩

omit [T2Space X] in
private lemma toDiffeomorph_bdryToCollar (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (y : ↥((𝓡∂ (n + 1)).boundary X)) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    c.toDiffeomorph (bdryToCollar c hρ y) = (y, zeroNormalHalf c) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have h1 := c.apply_boundary y (mem_collarOpens_of_boundary c hρ y)
  have h2 := c.snd_eq_rho (bdryToCollar c hρ y)
  have hρy : ρ (bdryToCollar c hρ y).1 = 0 := (hρ.eq_zero_iff y.1).mpr y.2
  rw [hρy] at h2
  refine Prod.ext h1 (Subtype.ext (Subtype.ext ?_))
  ext i
  fin_cases i
  simpa [zeroNormalHalf, TauCeti.EuclideanHalfSpace.normalRay_coe_apply] using h2

omit [T2Space X] in
private lemma contMDiff_bdryToCollar (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (bdryToCollar c hρ) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  exact (ContMDiff.subtypeVal_comp_iff c.collarOpens _).mp
    (TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := n) (k := ∞) X).contMDiff

/-- The smooth tangent vector field on $\partial X$ obtained by restricting a smooth real
$\mathrm{b}$-vector field $\delta$ to the boundary. -/
def bdryVectorField (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    (y : ↥((𝓡∂ (n + 1)).boundary X)) → TangentSpace (𝓡 n) y :=
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  fun y ↦ (collarDeriv c (bdryToCollar c hρ y) (realDerivationVectorField δ y.1)).1

theorem contMDiff_bdryVectorField (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
      TauCeti.isManifold_boundary (n := n) (k := 1) X
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% (bdryVectorField c hρ δ)) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := ∞) X
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := 1) X
  let projB : c.collarOpens → ↥((𝓡∂ (n + 1)).boundary X) := fun x ↦ (c.toDiffeomorph x).1
  have hproj_cd : ContMDiff (𝓡∂ (n + 1)) (𝓡 n) ∞ projB :=
    contMDiff_fst.comp c.toDiffeomorph.contMDiff
  have hW_res : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun x : c.collarOpens ↦
        (⟨x, realDerivationVectorField δ x.1⟩ :
          TangentBundle (𝓡∂ (n + 1)) c.collarOpens)) :=
    contMDiff_section_restrict (contMDiff_realDerivationVectorField δ)
  have hF_cd : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦
        tangentMap (𝓡∂ (n + 1)) (𝓡 n) projB
          (⟨bdryToCollar c hρ y, realDerivationVectorField δ y.1⟩ :
            TangentBundle (𝓡∂ (n + 1)) c.collarOpens)) :=
    (hproj_cd.contMDiff_tangentMap le_rfl).comp (hW_res.comp (contMDiff_bdryToCollar c hρ))
  refine hF_cd.congr fun y ↦ ?_
  have hproj : projB (bdryToCollar c hρ y) = y :=
    c.apply_boundary y (mem_collarOpens_of_boundary c hρ y)
  refine TotalSpace.ext hproj.symm (heq_of_eq ?_)
  have hmd1 : MDifferentiableAt (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) c.toDiffeomorph
      (bdryToCollar c hρ y) :=
    (c.toDiffeomorph.contMDiff.mdifferentiable (by simp)) (bdryToCollar c hρ y)
  have hcomp := (hasMFDerivAt_fst (I := 𝓡 n) (I' := 𝓡∂ 1)
    (c.toDiffeomorph (bdryToCollar c hρ y))).comp (bdryToCollar c hρ y) hmd1.hasMFDerivAt
  have hval := congrArg (fun L : TangentSpace (𝓡∂ (n + 1)) (bdryToCollar c hρ y) →L[ℝ]
      TangentSpace (𝓡 n) (c.toDiffeomorph (bdryToCollar c hρ y)).1 ↦
      L (realDerivationVectorField δ y.1)) hcomp.mfderiv
  exact hval.symm

lemma mfderiv_subtypeVal_bdryVectorField (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (y : ↥((𝓡∂ (n + 1)).boundary X)) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : ↥((𝓡∂ (n + 1)).boundary X) → X) y
      (bdryVectorField c hρ δ y) = realDerivationVectorField δ y.1 := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := ∞) X
  let κ : ↥((𝓡∂ (n + 1)).boundary X) →
      ↥((𝓡∂ (n + 1)).boundary X) × TauCeti.EuclideanHalfSpace.normalIioOpens c.eps :=
    fun z ↦ (z, zeroNormalHalf c)
  have hκ_d : HasMFDerivAt (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) κ y
      ((ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) y)).prod
        (0 : TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡∂ 1) (zeroNormalHalf c))) :=
    (hasMFDerivAt_id (I := 𝓡 n) y).prodMk (hasMFDerivAt_const (zeroNormalHalf c) y)
  have hsymm_d : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1))
      c.toDiffeomorph.symm (κ y) :=
    (c.toDiffeomorph.symm.contMDiff.mdifferentiable (by simp)) (κ y)
  have hsub_d := hasMFDerivAt_opens_subtype_val (n := n) (X := X) (U := c.collarOpens)
    (c.toDiffeomorph.symm (κ y))
  have hcomp_eq : (Subtype.val : c.collarOpens → X) ∘ c.toDiffeomorph.symm ∘ κ =
      (Subtype.val : ↥((𝓡∂ (n + 1)).boundary X) → X) := by
    ext z
    change (c.toDiffeomorph.symm (κ z)).1 = z.1
    dsimp only [κ, zeroNormalHalf]
    rw [← collarParam_eq c z ⟨le_rfl, c.eps_pos⟩]
    exact collarParam_zero c hρ z
  have hchain := ((hsub_d.comp (κ y) hsymm_d.hasMFDerivAt).comp y hκ_d).mfderiv
  rw [show (Subtype.val ∘ c.toDiffeomorph.symm) ∘ κ =
      (Subtype.val : ↥((𝓡∂ (n + 1)).boundary X) → X) from hcomp_eq] at hchain
  have happ : mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : ↥((𝓡∂ (n + 1)).boundary X) → X) y
      (bdryVectorField c hρ δ y) =
      mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm (κ y)
        (bdryVectorField c hρ δ y, 0) :=
    congrArg (fun L : TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡∂ (n + 1)) y.1 ↦
      L (bdryVectorField c hρ δ y)) hchain
  dsimp only
  rw [happ]
  have htd := toDiffeomorph_bdryToCollar c hρ y
  have hsnd_zero :
      (collarDeriv c (bdryToCollar c hρ y)
        (realDerivationVectorField δ (bdryToCollar c hρ y).1)).2 = 0 := by
    have h0 : ((collarDeriv c (bdryToCollar c hρ y))
        (realDerivationVectorField δ (bdryToCollar c hρ y).1)).2.ofLp 0 = 0 := by
      rw [collarDeriv_snd_zero_eq_mvfderiv_rho, mvfderiv_realDerivationVectorField,
        ← rho_mul_bCoeff δ hδ, ContMDiffMap.coe_mul, Pi.mul_apply,
        show ρ (bdryToCollar c hρ y).1 = 0 from (hρ.eq_zero_iff y.1).mpr y.2, zero_mul]
    ext i
    fin_cases i
    exact h0
  let v0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) :=
    (bdryVectorField c hρ δ y, 0)
  have hpair : v0 =
      collarDeriv c (bdryToCollar c hρ y)
        (realDerivationVectorField δ (bdryToCollar c hρ y).1) :=
    Prod.ext rfl hsnd_zero.symm
  have hinv : collarDerivInv c (bdryToCollar c hρ y)
      (collarDeriv c (bdryToCollar c hρ y)
        (realDerivationVectorField δ (bdryToCollar c hρ y).1)) =
      realDerivationVectorField δ (bdryToCollar c hρ y).1 :=
    congrArg (fun L : TangentSpace (𝓡∂ (n + 1)) (bdryToCollar c hρ y).1 →L[ℝ]
        TangentSpace (𝓡∂ (n + 1)) (bdryToCollar c hρ y).1 ↦
        L (realDerivationVectorField δ (bdryToCollar c hρ y).1))
      (collarDerivInv_comp_collarDeriv c (bdryToCollar c hρ y))
  have hmv : mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm (κ y) v0 =
      collarDerivInv c (bdryToCollar c hρ y) v0 := by
    change mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm (κ y) v0 =
      mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm
        (c.toDiffeomorph (bdryToCollar c hρ y)) v0
    rw [htd]
  change mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm (κ y) v0 =
    realDerivationVectorField δ (bdryToCollar c hρ y).1
  rw [hmv, hpair]
  exact hinv

lemma mvfderiv_restrictToBoundaryReal_bdryVectorField (c : RhoCollar ρ)
    (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (y : ↥((𝓡∂ (n + 1)).boundary X)) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    mvfderiv (𝓡 n) (restrictToBoundaryReal f) y (bdryVectorField c hρ δ y) = δ f y.1 := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hf_d : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) f y.1 :=
    (f.contMDiff y.1).mdifferentiableAt (by simp)
  have hsub_d : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1))
      (Subtype.val : ↥((𝓡∂ (n + 1)).boundary X) → X) y :=
    ((TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := n) (k := ∞) X).contMDiff y)
      |>.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp y hf_d hsub_d
  have happ := congrArg (fun L : TangentSpace (𝓡 n) y →L[ℝ] ℝ ↦
      L (bdryVectorField c hρ δ y)) hcomp
  change mvfderiv (𝓡 n) (restrictToBoundaryReal f) y (bdryVectorField c hρ δ y) =
    mvfderiv (𝓡∂ (n + 1)) f y.1
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : ↥((𝓡∂ (n + 1)).boundary X) → X) y
        (bdryVectorField c hρ δ y)) at happ
  dsimp only
  rw [happ, mfderiv_subtypeVal_bdryVectorField c hρ δ hδ y, mvfderiv_realDerivationVectorField]

/-- Boundary restriction of a smooth real $\mathrm{b}$-vector field as a derivation on
$C^\infty(\partial X; \mathbb{R})$. -/
def restrictRealBVectorField (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    Derivation ℝ C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); ℝ⟯
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); ℝ⟯ :=
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := ∞) X
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := 1) X
  TauCeti.vectorFieldDerivation
    ⟨bdryVectorField c hρ δ, contMDiff_bdryVectorField c hρ δ⟩

@[simp]
lemma restrictRealBVectorField_apply (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (h : let _ : IsManifold (𝓡∂ (n + 1)) 1 X :=
        IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); ℝ⟯)
    (y : ↥((𝓡∂ (n + 1)).boundary X)) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    restrictRealBVectorField c hρ δ h y =
      mvfderiv (𝓡 n) h y (bdryVectorField c hρ δ y) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := ∞) X
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    TauCeti.isManifold_boundary (n := n) (k := 1) X
  exact ContMDiffSection.vectorFieldDerivation_apply_apply
    ⟨bdryVectorField c hρ δ, contMDiff_bdryVectorField c hρ δ⟩ h y

lemma restrictRealBVectorField_restrictToBoundaryReal (c : RhoCollar ρ)
    (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    restrictRealBVectorField c hρ δ (restrictToBoundaryReal f) =
      restrictToBoundaryReal (δ f) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  ext y
  rw [restrictRealBVectorField_apply,
    mvfderiv_restrictToBoundaryReal_bdryVectorField c hρ δ hδ f y]
  rfl

/-- Boundary restriction of a complex $\mathrm{b}$-vector field as a complex derivation on
$C^\infty(\partial X; \mathbb{C})$. -/
def restrictBVectorField (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    Derivation ℂ C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ :=
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  Derivation.complexify (restrictRealBVectorField c hρ V.re) +
    Complex.I • Derivation.complexify (restrictRealBVectorField c hρ V.im)

lemma restrictBVectorField_restrictToBoundary (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    restrictBVectorField c hρ V (restrictToBoundary f) = restrictToBoundary (V f) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hdec : V = Derivation.complexify V.re + Complex.I • Derivation.complexify V.im := by
    apply Derivation.ext_re_im <;> simp
  ext y
  have hV_y := congrArg (fun D : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦ D f y.1) hdec
  rw [restrictToBoundary_apply, hV_y]
  have hre : (restrictToBoundary f).re = restrictToBoundaryReal f.re := by ext z; simp
  have him : (restrictToBoundary f).im = restrictToBoundaryReal f.im := by ext z; simp
  have hre_re := restrictRealBVectorField_restrictToBoundaryReal c hρ V.re
    (isRealBVectorField_re hV) f.re
  have hre_im := restrictRealBVectorField_restrictToBoundaryReal c hρ V.re
    (isRealBVectorField_re hV) f.im
  have him_re := restrictRealBVectorField_restrictToBoundaryReal c hρ V.im
    (isRealBVectorField_im hV) f.re
  have him_im := restrictRealBVectorField_restrictToBoundaryReal c hρ V.im
    (isRealBVectorField_im hV) f.im
  simp only [restrictBVectorField, add_apply, smul_apply, ContMDiffMap.coe_add,
    ContMDiffMap.complex_smul_apply, Pi.add_apply, Derivation.complexify_apply, hre, him,
    hre_re, hre_im, him_re, him_im, ContMDiffMap.ofReal_apply, restrictToBoundaryReal_apply]

lemma restrictBVectorField_conjBVectorField (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V)
    (h : let _ : IsManifold (𝓡∂ (n + 1)) 1 X :=
        IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    restrictBVectorField c hρ (conjBVectorField V) h =
      -Derivation.complexify (restrictRealBVectorField c hρ V.re) h +
        Complex.I • Derivation.complexify (restrictRealBVectorField c hρ V.im) h := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have h1 := restrictBVectorField_restrictToBoundary c hρ (conjBVectorField V)
    (isBVectorField_conjBVectorField hV) (collarExtendBoundary c h)
  rw [restrictToBoundary_collarExtendBoundary c hρ h] at h1
  rw [h1]
  ext y
  have hre : restrictToBoundaryReal (collarExtendBoundary c h).re = h.re := by
    ext z
    rw [restrictToBoundaryReal_apply, ContMDiffMap.re_apply, ContMDiffMap.re_apply]
    exact congrArg Complex.re
      (congrArg (fun k : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ ↦ k z)
        (restrictToBoundary_collarExtendBoundary c hρ h))
  have him : restrictToBoundaryReal (collarExtendBoundary c h).im = h.im := by
    ext z
    rw [restrictToBoundaryReal_apply, ContMDiffMap.im_apply, ContMDiffMap.im_apply]
    exact congrArg Complex.im
      (congrArg (fun k : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯ ↦ k z)
        (restrictToBoundary_collarExtendBoundary c hρ h))
  have hre_re := restrictRealBVectorField_restrictToBoundaryReal c hρ V.re
    (isRealBVectorField_re hV) (collarExtendBoundary c h).re
  have hre_im := restrictRealBVectorField_restrictToBoundaryReal c hρ V.re
    (isRealBVectorField_re hV) (collarExtendBoundary c h).im
  have him_re := restrictRealBVectorField_restrictToBoundaryReal c hρ V.im
    (isRealBVectorField_im hV) (collarExtendBoundary c h).re
  have him_im := restrictRealBVectorField_restrictToBoundaryReal c hρ V.im
    (isRealBVectorField_im hV) (collarExtendBoundary c h).im
  simp only [restrictToBoundary_apply, conjBVectorField_def, add_apply, neg_apply, smul_apply,
    ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.complex_smul_apply, Pi.add_apply,
    Pi.neg_apply, Derivation.complexify_apply, ContMDiffMap.ofReal_apply, ← hre, ← him,
    hre_re, hre_im, him_re, him_im]
  rfl

end BVectorRestriction

/-! ### Section 3: Boundary Value of $\mathrm{b}$-Divergence under a Collar Product Metric -/

section CollarParamHalf

variable [IsManifold (𝓡∂ (n + 1)) ∞ X]

private def collarParamHalf (c : RhoCollar ρ)
    (p : ↥((𝓡∂ (n + 1)).boundary X) × Icc (0 : ℝ) (c.eps / 2)) : X :=
  collarParam c p.1 ⟨p.2.2.1, lt_of_le_of_lt p.2.2.2 (by linarith [c.eps_pos])⟩

private lemma continuous_collarParamHalf (c : RhoCollar ρ) : Continuous (collarParamHalf c) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have h1 : Continuous (fun p : ↥((𝓡∂ (n + 1)).boundary X) × Icc (0 : ℝ) (c.eps / 2) ↦
      (p.1, (⟨TauCeti.EuclideanHalfSpace.normalRay p.2.1, by
        rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
          TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left p.2.2.1]
        exact lt_of_le_of_lt p.2.2.2 (by linarith [c.eps_pos])⟩ :
        TauCeti.EuclideanHalfSpace.normalIioOpens c.eps))) :=
    continuous_fst.prodMk <|
      (TauCeti.EuclideanHalfSpace.continuous_normalRay.comp
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have heq : collarParamHalf c =
      (Subtype.val : c.collarOpens → X) ∘ c.toDiffeomorph.symm ∘
        fun p : ↥((𝓡∂ (n + 1)).boundary X) × Icc (0 : ℝ) (c.eps / 2) ↦
          (p.1, (⟨TauCeti.EuclideanHalfSpace.normalRay p.2.1, by
            rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
              TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left p.2.2.1]
            exact lt_of_le_of_lt p.2.2.2 (by linarith [c.eps_pos])⟩ :
            TauCeti.EuclideanHalfSpace.normalIioOpens c.eps)) :=
    funext fun p ↦ collarParam_eq c p.1 _
  rw [heq]
  exact continuous_subtype_val.comp (c.toDiffeomorph.symm.continuous.comp h1)

end CollarParamHalf

section BoundaryDiv

variable [IsManifold (𝓡∂ (n + 1)) ∞ X] [T2Space X] [SecondCountableTopology X]
  [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma bdry_low_reg :
    IsManifold (𝓡∂ (n + 1)) 2 X ∧ IsManifold (𝓡∂ (n + 1)) 1 X ∧
      IsManifold (𝓡 n) 2 ↥((𝓡∂ (n + 1)).boundary X) ∧
      IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) ∧
      IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc n)
        (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x) ∧
      IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
        (fun z : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) z) :=
  ⟨IsManifold.of_le (by simp : (2 : ℕ∞ω) ≤ ∞), IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞),
    IsManifold.of_le (by simp : (2 : ℕ∞ω) ≤ ∞), IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞),
    IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ∞),
    IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)⟩

private lemma tendsto_collar_rescale_integral (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (hc : IsCollarProductMetric c (c.eps / 4)) {F : X → ℝ} (hF : Continuous F)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ s : ℝ, s ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ψ s = 0) :
    Tendsto
      (fun k : ℕ ↦ (c.eps / (8 * ((k : ℝ) + 1)))⁻¹ *
        ∫ x, ψ (ρ x / (c.eps / (8 * ((k : ℝ) + 1)))) * F x
          ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) X)
      atTop
      (𝓝 ((∫ s in Ioo (0 : ℝ) 1, ψ s) *
        ∫ y : ↥((𝓡∂ (n + 1)).boundary X), F y.1
          ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X))) := by
  have ⟨_, _, _, _, _, _⟩ := bdry_low_reg (n := n) (X := X)
  let _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
  let μX := TauCeti.riemannianVolume (𝓡∂ (n + 1)) X
  let μB := TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X)
  let _ : IsLocallyFiniteMeasure μX :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡∂ (n + 1))
  let _ : IsLocallyFiniteMeasure μB :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡 n)
  let lam : ℕ → ℝ := fun k ↦ c.eps / (8 * ((k : ℝ) + 1))
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ div_pos c.eps_pos (by positivity)
  have hlam_lt : ∀ k, lam k < c.eps / 4 := fun k ↦ by
    dsimp only [lam]
    have hk : (4 : ℝ) < 8 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact div_lt_div_of_pos_left c.eps_pos (by positivity) hk
  have hlam_tendsto : Tendsto lam atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (8 : ℝ) * ((k : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop h1
  have hF_bd : ∃ MF : ℝ, 0 ≤ MF ∧ ∀ x : X, |F x| ≤ MF := by
    obtain ⟨MF, hMF⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    exact ⟨max MF 0, le_max_right _ _, fun x ↦ (hMF x (mem_univ x)).trans (le_max_left _ _)⟩
  obtain ⟨MF, hMF0, hMF⟩ := hF_bd
  have hψ_bd : ∃ Mψ : ℝ, 0 ≤ Mψ ∧ ∀ s : ℝ, |ψ s| ≤ Mψ := by
    obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hψ_cont.continuousOn
    refine ⟨max Mψ 0, le_max_right _ _, fun s ↦ ?_⟩
    by_cases hs : s ∈ Ioo (1 / 4 : ℝ) (3 / 4)
    · exact (hMψ s ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans (le_max_left _ _)
    · rw [hψ_supp s hs, abs_zero]
      exact le_max_right _ _
  obtain ⟨Mψ, hMψ0, hMψ⟩ := hψ_bd
  let H : ℕ → ↥((𝓡∂ (n + 1)).boundary X) → ℝ → ℝ := fun k y s ↦
    if hs : s ∈ Ioo (0 : ℝ) 1 then
      ψ s * F (collarParam c y
        ⟨mul_nonneg (hlam_pos k).le hs.1.le,
          (mul_lt_of_lt_one_right (hlam_pos k) hs.2).trans
            ((hlam_lt k).trans (by linarith [c.eps_pos]))⟩)
    else 0
  have hstep : ∀ k : ℕ,
      (lam k)⁻¹ * ∫ x, ψ (ρ x / lam k) * F x ∂μX =
        ∫ y : ↥((𝓡∂ (n + 1)).boundary X),
          (∫ s in Ioo (0 : ℝ) 1, H k y s) ∂μB := fun k ↦ by
    have hint : Integrable (fun x ↦ ψ (ρ x / lam k) * F x) μX :=
      ((hψ_cont.comp (ρ.contMDiff.continuous.div_const (lam k))).mul hF)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsupp : ∀ x : X, ¬ ρ x < c.eps / 4 → ψ (ρ x / lam k) * F x = 0 := fun x hx ↦ by
      have hge : 1 ≤ ρ x / lam k := by
        rw [one_le_div (hlam_pos k)]
        exact (hlam_lt k).le.trans (not_lt.mp hx)
      rw [hψ_supp _ fun h ↦ not_lt.mpr hge (h.2.trans (by norm_num)), zero_mul]
    rw [integral_collar_eq c (by linarith [c.eps_pos]) (by linarith [c.eps_pos])
        hc hint hsupp,
      ← integral_const_mul (lam k)⁻¹]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hsub_t : (∫ t in Ioo (0 : ℝ) (c.eps / 4),
        if ht : t ∈ Ico (0 : ℝ) c.eps then
          ψ (ρ (collarParam c y ht) / lam k) * F (collarParam c y ht) else 0) =
        ∫ t in (0 : ℝ)..(lam k),
          if ht : t ∈ Ico (0 : ℝ) c.eps then
            ψ (t / lam k) * F (collarParam c y ht) else 0 := by
      have h1 : (∫ t in Ioo (0 : ℝ) (c.eps / 4),
          if ht : t ∈ Ico (0 : ℝ) c.eps then
            ψ (ρ (collarParam c y ht) / lam k) * F (collarParam c y ht) else 0) =
          ∫ t in Ioo (0 : ℝ) (lam k),
            if ht : t ∈ Ico (0 : ℝ) c.eps then
              ψ (t / lam k) * F (collarParam c y ht) else 0 := by
        rw [← integral_indicator measurableSet_Ioo,
          ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        by_cases ht1 : t ∈ Ioo (0 : ℝ) (lam k)
        · have ht2 : t ∈ Ioo (0 : ℝ) (c.eps / 4) := ⟨ht1.1, ht1.2.trans (hlam_lt k)⟩
          have ht3 : t ∈ Ico (0 : ℝ) c.eps :=
            ⟨ht1.1.le, ht2.2.trans (by linarith [c.eps_pos])⟩
          simp only [indicator_of_mem ht1, indicator_of_mem ht2, ht3, ↓reduceDIte,
            rho_collarParam c y ht3]
        · rw [indicator_of_notMem ht1]
          by_cases ht2 : t ∈ Ioo (0 : ℝ) (c.eps / 4)
          · have hge : lam k ≤ t := by
              by_contra hlt
              exact ht1 ⟨ht2.1, not_le.mp hlt⟩
            have ht3 : t ∈ Ico (0 : ℝ) c.eps :=
              ⟨ht2.1.le, ht2.2.trans (by linarith [c.eps_pos])⟩
            have hdiv : 1 ≤ t / lam k := (one_le_div (hlam_pos k)).mpr hge
            simp only [indicator_of_mem ht2, ht3, ↓reduceDIte, rho_collarParam c y ht3,
              hψ_supp _ fun h ↦ not_lt.mpr hdiv (h.2.trans (by norm_num)), zero_mul]
          · rw [indicator_of_notMem ht2]
      rw [h1, intervalIntegral.integral_of_le (hlam_pos k).le, integral_Ioc_eq_integral_Ioo]
    dsimp only
    rw [hsub_t]
    have hch : (lam k)⁻¹ * ∫ t in (0 : ℝ)..(lam k),
        (if ht : t ∈ Ico (0 : ℝ) c.eps then ψ (t / lam k) * F (collarParam c y ht) else 0) =
        ∫ s in (0 : ℝ)..1,
          if ht : lam k * s ∈ Ico (0 : ℝ) c.eps then
            ψ (lam k * s / lam k) * F (collarParam c y ht) else 0 := by
      have hsm := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (f := fun t ↦ if ht : t ∈ Ico (0 : ℝ) c.eps then
          ψ (t / lam k) * F (collarParam c y ht) else 0) (lam k)
      simp only [mul_zero, mul_one, smul_eq_mul] at hsm
      rw [← hsm, inv_mul_cancel_left₀ (hlam_pos k).ne']
    rw [hch, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : lam k * s ∈ Ico (0 : ℝ) c.eps :=
      ⟨mul_nonneg (hlam_pos k).le hs.1.le,
        (mul_lt_of_lt_one_right (hlam_pos k) hs.2).trans
          ((hlam_lt k).trans (by linarith [c.eps_pos]))⟩
    simp only [H, hs, hts, ↓reduceDIte, mul_div_cancel_left₀ _ (hlam_pos k).ne']
  have hH_meas : ∀ k y,
      AEStronglyMeasurable (H k y) (volume.restrict (Ioo (0 : ℝ) 1)) := fun k y ↦ by
    have hcont_on : ContinuousOn (H k y) (Ioo (0 : ℝ) 1) := by
      have hmap : ContinuousOn (fun s : ℝ ↦
          collarParamHalf c (y, ⟨min (max (lam k * s) 0) (c.eps / 2),
            ⟨le_min (le_max_right _ _) (by linarith [c.eps_pos]), min_le_right _ _⟩⟩))
          (Ioo (0 : ℝ) 1) :=
        ((continuous_collarParamHalf c).comp
          (continuous_const.prodMk
            (((continuous_const.mul continuous_id).max continuous_const).min
              continuous_const |>.subtype_mk _))).continuousOn
      refine (hψ_cont.continuousOn.mul (hF.comp_continuousOn hmap)).congr fun s hs ↦ ?_
      have h0 : 0 ≤ lam k * s := mul_nonneg (hlam_pos k).le hs.1.le
      have hle : lam k * s ≤ c.eps / 2 :=
        ((mul_lt_of_lt_one_right (hlam_pos k) hs.2).trans
          ((hlam_lt k).trans (by linarith [c.eps_pos]))).le
      simp only [H, hs, ↓reduceDIte, collarParamHalf, Pi.mul_apply, Function.comp_apply,
        max_eq_left h0, min_eq_left hle]
    exact hcont_on.aestronglyMeasurable measurableSet_Ioo
  have hG_tendsto : ∀ y : ↥((𝓡∂ (n + 1)).boundary X),
      Tendsto (fun k ↦ ∫ s in Ioo (0 : ℝ) 1, H k y s) atTop
        (𝓝 ((∫ s in Ioo (0 : ℝ) 1, ψ s) * F y.1)) := fun y ↦ by
    rw [← integral_mul_const]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mψ * MF)
      (fun k ↦ hH_meas k y)
      (integrable_const _)
      (fun k ↦ (ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦ by
        simp only [H, hs, ↓reduceDIte, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hMψ s) (hMF _) (abs_nonneg _) hMψ0)
      ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦ ?_)
    have hpt : Tendsto (fun k ↦
        collarParamHalf c (y, ⟨lam k * s,
          ⟨mul_nonneg (hlam_pos k).le hs.1.le,
            ((mul_lt_of_lt_one_right (hlam_pos k) hs.2).trans
              ((hlam_lt k).trans (by linarith [c.eps_pos]))).le⟩⟩))
        atTop (𝓝 (collarParamHalf c (y, ⟨0, ⟨le_rfl, by linarith [c.eps_pos]⟩⟩))) := by
      refine (continuous_collarParamHalf c).continuousAt.tendsto.comp ?_
      refine tendsto_const_nhds.prodMk_nhds ?_
      rw [tendsto_subtype_rng]
      simpa using hlam_tendsto.mul_const s
    have hzero : collarParamHalf c (y, ⟨0, ⟨le_rfl, by linarith [c.eps_pos]⟩⟩) = y.1 :=
      collarParam_zero c hρ y
    rw [hzero] at hpt
    have hFt := (hF.continuousAt.tendsto.comp hpt).const_mul (ψ s)
    refine hFt.congr fun k ↦ ?_
    simp only [H, hs, ↓reduceDIte, collarParamHalf, Function.comp_apply]
  have houter_meas : ∀ k, AEStronglyMeasurable
      (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦
        ∫ s in Ioo (0 : ℝ) 1, H k y s) μB := fun k ↦ by
    have hcont_y : Continuous (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦
        ∫ s in Ioo (0 : ℝ) 1, H k y s) := by
      refine continuous_of_dominated (bound := fun _ ↦ Mψ * MF) (fun y ↦ hH_meas k y)
        (fun y ↦ (ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦ by
          simp only [H, hs, ↓reduceDIte, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hMψ s) (hMF _) (abs_nonneg _) hMψ0)
        (integrable_const _)
        ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦ ?_)
      have hc1 : Continuous (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦
          ψ s * F (collarParamHalf c (y, ⟨lam k * s,
            ⟨mul_nonneg (hlam_pos k).le hs.1.le,
              ((mul_lt_of_lt_one_right (hlam_pos k) hs.2).trans
                ((hlam_lt k).trans (by linarith [c.eps_pos]))).le⟩⟩))) :=
        continuous_const.mul (hF.comp ((continuous_collarParamHalf c).comp
          (continuous_id.prodMk continuous_const)))
      refine hc1.congr fun y ↦ ?_
      simp only [H, hs, ↓reduceDIte, collarParamHalf]
    exact hcont_y.aestronglyMeasurable
  have hlim_outer : Tendsto (fun k ↦ ∫ y : ↥((𝓡∂ (n + 1)).boundary X),
        (∫ s in Ioo (0 : ℝ) 1, H k y s) ∂μB) atTop
      (𝓝 (∫ y : ↥((𝓡∂ (n + 1)).boundary X),
        (∫ s in Ioo (0 : ℝ) 1, ψ s) * F y.1 ∂μB)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Mψ * MF)
      houter_meas
      (integrable_const _)
      (fun k ↦ ae_of_all _ fun y ↦ by
        calc ‖∫ s in Ioo (0 : ℝ) 1, H k y s‖
            ≤ ∫ s in Ioo (0 : ℝ) 1, ‖H k y s‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Ioo (0 : ℝ) 1, (Mψ * MF) := by
              have hintH : IntegrableOn (fun s ↦ ‖H k y s‖) (Ioo (0 : ℝ) 1) volume :=
                (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := Mψ * MF)).mono'
                  (hH_meas k y).norm
                  ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦ by
                    simp only [H, hs, ↓reduceDIte, Real.norm_eq_abs, abs_abs, abs_mul]
                    exact mul_le_mul (hMψ s) (hMF _) (abs_nonneg _) hMψ0)
              refine setIntegral_mono_on hintH
                (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun s hs ↦ ?_
              simp only [H, hs, ↓reduceDIte, Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hMψ s) (hMF _) (abs_nonneg _) hMψ0
          _ = Mψ * MF := by simp)
      (ae_of_all _ hG_tendsto)
  rw [integral_const_mul] at hlim_outer
  exact hlim_outer.congr fun k ↦ (hstep k).symm

private lemma exists_normalized_unit_bump :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ s : ℝ, s ∉ Ioo (3 / 8 : ℝ) (5 / 8) → φ s = 0) ∧
      (∫ s in Ioo (0 : ℝ) 1, φ s) = 1 ∧
      (∫ s in Ioo (0 : ℝ) 1, s * deriv φ s) = -1 := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  have hb_supp : ∀ s : ℝ, s ∉ Ioo (3 / 8 : ℝ) (5 / 8) → b s = 0 := fun s hs ↦ by
    by_contra hne
    have hmem : s ∈ Metric.ball (1 / 2 : ℝ) (1 / 8) := by
      rw [← b.support_eq]; exact hne
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    exact hs ⟨by linarith, by linarith⟩
  have hb_int_pos : 0 < ∫ s in Ioo (0 : ℝ) 1, b s := by
    have hsub : Icc (7 / 16 : ℝ) (9 / 16) ⊆ Ioo (0 : ℝ) 1 := fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 : (∫ _ in Icc (7 / 16 : ℝ) (9 / 16), (1 : ℝ)) ≤
        ∫ s in Icc (7 / 16 : ℝ) (9 / 16), b s := by
      refine setIntegral_mono_on (integrable_const _) b.continuous.integrableOn_Icc
        measurableSet_Icc fun s hs ↦ ?_
      have hcb : s ∈ Metric.closedBall (1 / 2 : ℝ) (1 / 16) := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [b.one_of_mem_closedBall hcb]
    have h2 : ∫ s in Icc (7 / 16 : ℝ) (9 / 16), b s ≤ ∫ s in Ioo (0 : ℝ) 1, b s :=
      setIntegral_mono_set (b.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_of_all _ fun s ↦ b.nonneg' s) (Eventually.of_forall hsub)
    have hval : ∫ _ in Icc (7 / 16 : ℝ) (9 / 16), (1 : ℝ) = 1 / 8 := by
      simp; norm_num
    linarith
  let c₀ : ℝ := (∫ s in Ioo (0 : ℝ) 1, b s)⁻¹
  let φ : ℝ → ℝ := fun s ↦ c₀ * b s
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_const.mul b.contDiff
  have hφ_supp : ∀ s : ℝ, s ∉ Ioo (3 / 8 : ℝ) (5 / 8) → φ s = 0 := fun s hs ↦ by
    simp [φ, hb_supp s hs]
  have hφ_int : ∫ s in Ioo (0 : ℝ) 1, φ s = 1 := by
    simp only [φ, integral_const_mul, c₀, inv_mul_cancel₀ hb_int_pos.ne']
  have hφ_ftc : ∫ s in Ioo (0 : ℝ) 1, s * deriv φ s = -1 := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ t * φ t) (φ s + s * deriv φ s) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id' s
      have h2 := ((hφ_cd.differentiable (by simp)) s).hasDerivAt
      exact (h1.mul h2).congr_deriv (by ring)
    have hint_sum : IntervalIntegrable (fun s ↦ φ s + s * deriv φ s) volume 0 1 :=
      (hφ_cd.continuous.add (continuous_id.mul (hφ_cd.continuous_deriv (by simp))))
        |>.intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sum
    have h0 : φ 0 = 0 := hφ_supp 0 (by simp; norm_num)
    have h1 : φ 1 = 0 := hφ_supp 1 (by simp; norm_num)
    simp only [zero_mul, one_mul, h0, h1, sub_self] at hftc
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hftc
    have hi1 : IntegrableOn φ (Ioo (0 : ℝ) 1) volume :=
      hφ_cd.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun s ↦ s * deriv φ s) (Ioo (0 : ℝ) 1) volume :=
      (continuous_id.mul (hφ_cd.continuous_deriv (by simp))).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [integral_add hi1 hi2, hφ_int] at hftc
    linarith
  exact ⟨φ, hφ_cd, hφ_supp, hφ_int, hφ_ftc⟩

/-- Under a collar product metric, the boundary value of the $\mathrm{b}$-divergence
$\mathrm{div}_{\mathrm{b}}(\delta)|_{\partial X}$ equals the boundary Riemannian divergence
$\mathrm{div}_{\partial X}(\delta|_{\partial X})$. -/
theorem bDiv_restrict_boundary (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (hc : IsCollarProductMetric c (c.eps / 4))
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ) (y : ↥((𝓡∂ (n + 1)).boundary X)) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    let _ : IsManifold (𝓡 n) 2 ↥((𝓡∂ (n + 1)).boundary X) :=
      IsManifold.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
    let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
        (fun z : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) z) :=
      IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    bDiv δ hδ y.1 =
      TauCeti.Manifold.divergence (𝓡 n) (bdryVectorField c hρ δ) y := by
  have ⟨_, _, _, _, _, _⟩ := bdry_low_reg (n := n) (X := X)
  let _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
  let μX := TauCeti.riemannianVolume (𝓡∂ (n + 1)) X
  let μB := TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X)
  let _ : IsLocallyFiniteMeasure μX :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡∂ (n + 1))
  let _ : IsLocallyFiniteMeasure μB :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡 n)
  let W := realDerivationVectorField δ
  have hW_sm : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞ (T% W) :=
    contMDiff_realDerivationVectorField δ
  let Wb := bdryVectorField c hρ δ
  have hWb_sm : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% Wb) :=
    contMDiff_bdryVectorField c hρ δ
  have hdivX_cont : Continuous (TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W) :=
    (TauCeti.Manifold.contMDiff_divergence (I := 𝓡∂ (n + 1)) (n := 0) (m := 2) (k := 1)
      (by norm_num) (by norm_num) (hW_sm.of_le (by simp))).continuous
  have hdivB_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (TauCeti.Manifold.divergence (𝓡 n) Wb) :=
    TauCeti.Manifold.contMDiff_divergence (I := 𝓡 n) (n := ∞) (m := ∞) (k := ∞)
      (by simp) (by simp) hWb_sm
  obtain ⟨φ, hφ_cd, hφ_supp38, hφ_int, hφ_ftc⟩ := exists_normalized_unit_bump
  have hφ_supp : ∀ s : ℝ, s ∉ Ioo (1 / 4 : ℝ) (3 / 4) → φ s = 0 := fun s hs ↦
    hφ_supp38 s fun h ↦ hs ⟨by linarith [h.1], by linarith [h.2]⟩
  have hderiv_supp : ∀ s : ℝ, s ∉ Ioo (1 / 4 : ℝ) (3 / 4) → s * deriv φ s = 0 := fun s hs ↦ by
    have hev : φ =ᶠ[𝓝 s] (fun _ ↦ (0 : ℝ)) := by
      rcases not_and_or.mp hs with hle | hge
      · exact Filter.eventually_of_mem (Iio_mem_nhds (by linarith [not_lt.mp hle])) fun t ht ↦
          hφ_supp38 t fun h ↦ not_lt.mpr ht.le h.1
      · exact Filter.eventually_of_mem (Ioi_mem_nhds (by linarith [not_lt.mp hge])) fun t ht ↦
          hφ_supp38 t fun h ↦ not_lt.mpr ht.le h.2
    rw [hev.deriv_eq, deriv_const, mul_zero]
  have htest : ∀ h : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); ℝ⟯,
      ∫ z, h z * (bDiv δ hδ z.1 -
        TauCeti.Manifold.divergence (𝓡 n) Wb z) ∂μB = 0 := fun h ↦ by
    let Hext := collarExtendBoundaryReal c h
    let lam : ℕ → ℝ := fun k ↦ c.eps / (8 * ((k : ℝ) + 1))
    have hlam_pos : ∀ k, 0 < lam k := fun k ↦ div_pos c.eps_pos (by positivity)
    have hstep : ∀ k : ℕ,
        (lam k)⁻¹ * ∫ x, φ (ρ x / lam k) *
              (Hext x * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W x) ∂μX =
          -((lam k)⁻¹ * ∫ x, φ (ρ x / lam k) * δ Hext x ∂μX +
            (lam k)⁻¹ * ∫ x, ((ρ x / lam k) * deriv φ (ρ x / lam k)) *
              (Hext x * bCoeff δ hδ x) ∂μX) := fun k ↦ by
      let fk : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
        ⟨fun x ↦ Hext x * φ (ρ x / lam k),
          Hext.contMDiff.mul (hφ_cd.contMDiff.comp (ρ.contMDiff.div_const (lam k)))⟩
      have hfk_int : tsupport (fk : X → ℝ) ⊆ {x : X | 0 < ρ x} := by
        have hsub : Function.support (fk : X → ℝ) ⊆ {x : X | lam k / 4 ≤ ρ x} := by
          intro x hx
          by_contra hlt
          change ¬ lam k / 4 ≤ ρ x at hlt
          have hdiv : ρ x / lam k < 1 / 4 := by
            rw [div_lt_iff₀ (hlam_pos k)]
            linarith [not_le.mp hlt]
          exact hx (by
            change Hext x * φ (ρ x / lam k) = 0
            rw [hφ_supp _ fun h ↦ not_lt.mpr h.1.le hdiv, mul_zero])
        exact (closure_minimal hsub (isClosed_le continuous_const ρ.contMDiff.continuous)).trans
          fun x hx ↦ lt_of_lt_of_le (div_pos (hlam_pos k) (by norm_num)) hx
      have hibp := integral_mul_divergence_of_tsupport_subset_interior hρ
        (fk.contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace _) hfk_int
        (hW_sm.of_le (by simp))
      have hmvf : ∀ x, mvfderiv (𝓡∂ (n + 1)) fk x (W x) =
          φ (ρ x / lam k) * δ Hext x +
            ((ρ x / lam k) * deriv φ (ρ x / lam k)) * (Hext x * bCoeff δ hδ x) := fun x ↦ by
        have hd1 : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) Hext x :=
          (Hext.contMDiff x).mdifferentiableAt (by simp)
        have hd2 : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) (fun z ↦ φ (ρ z / lam k)) x :=
          ((hφ_cd.contMDiff.comp (ρ.contMDiff.div_const (lam k))) x).mdifferentiableAt (by simp)
        have hmul := congrArg (fun L : TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] ℝ ↦ L (W x))
          (mvfderiv_mul hd1 hd2)
        have hcomp_d : mvfderiv (𝓡∂ (n + 1)) (fun z ↦ φ (ρ z / lam k)) x (W x) =
            (deriv φ (ρ x / lam k) / lam k) * mvfderiv (𝓡∂ (n + 1)) ρ x (W x) := by
          have hch := mfderiv_comp x
            (((hφ_cd.comp (contDiff_id.div_const (lam k))).differentiable (by simp) (ρ x))
              |>.mdifferentiableAt)
            ((ρ.contMDiff x).mdifferentiableAt (by simp))
          have happ := congrArg
            (fun L : TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] ℝ ↦ L (W x)) hch
          rw [mfderiv_eq_fderiv] at happ
          change mvfderiv (𝓡∂ (n + 1)) (fun z ↦ φ (ρ z / lam k)) x (W x) =
            fderiv ℝ (fun t ↦ φ (t / lam k)) (ρ x)
              (mvfderiv (𝓡∂ (n + 1)) ρ x (W x)) at happ
          have hd_sc : HasDerivAt (fun t ↦ φ (t / lam k))
              (deriv φ (ρ x / lam k) / lam k) (ρ x) := by
            have h1 : HasDerivAt (fun t : ℝ ↦ t / lam k) (1 / lam k) (ρ x) :=
              (hasDerivAt_id' (ρ x)).div_const (lam k)
            have h2 := ((hφ_cd.differentiable (by simp)) (ρ x / lam k)).hasDerivAt
            have h3 : HasDerivAt (fun t : ℝ ↦ φ (t / lam k))
                (deriv φ (ρ x / lam k) * (1 / lam k)) (ρ x) := h2.comp (ρ x) h1
            convert h3 using 1
            ring
          rw [happ, fderiv_eq_smul_deriv, hd_sc.deriv, smul_eq_mul, mul_comm]
        have hW_H : mvfderiv (𝓡∂ (n + 1)) Hext x (W x) = δ Hext x :=
          mvfderiv_realDerivationVectorField δ Hext x
        have hW_ρ : mvfderiv (𝓡∂ (n + 1)) ρ x (W x) = ρ x * bCoeff δ hδ x := by
          rw [mvfderiv_realDerivationVectorField δ ρ x, ← rho_mul_bCoeff δ hδ]; rfl
        change mvfderiv (𝓡∂ (n + 1)) (⇑Hext * fun z ↦ φ (ρ z / lam k)) x (W x) = _
        rw [hmul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hcomp_d, hW_H, hW_ρ]
        ring
      have hi1 : Integrable (fun x ↦ φ (ρ x / lam k) * δ Hext x) μX :=
        ((hφ_cd.continuous.comp (ρ.contMDiff.continuous.div_const (lam k))).mul
          (δ Hext).contMDiff.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun x ↦ ((ρ x / lam k) * deriv φ (ρ x / lam k)) *
          (Hext x * bCoeff δ hδ x)) μX :=
        (((ρ.contMDiff.continuous.div_const (lam k)).mul
            ((hφ_cd.continuous_deriv (by simp)).comp
              (ρ.contMDiff.continuous.div_const (lam k)))).mul
          (Hext.contMDiff.continuous.mul (bCoeff δ hδ).contMDiff.continuous))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hlhs : ∫ x, φ (ρ x / lam k) *
            (Hext x * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W x) ∂μX =
          ∫ x, fk x * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W x ∂μX :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          change _ = (Hext x * φ (ρ x / lam k)) * _; ring)
      rw [hlhs, hibp, integral_congr_ae (ae_of_all _ hmvf), integral_add hi1 hi2]
      ring
    have hL := tendsto_collar_rescale_integral c hρ hc
      (show Continuous (fun x ↦ Hext x * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W x) from
        Hext.contMDiff.continuous.mul hdivX_cont)
      hφ_cd.continuous hφ_supp
    have hR1 := tendsto_collar_rescale_integral c hρ hc (δ Hext).contMDiff.continuous
      hφ_cd.continuous hφ_supp
    have hR2 := tendsto_collar_rescale_integral c hρ hc
      (show Continuous (fun x ↦ Hext x * bCoeff δ hδ x) from
        Hext.contMDiff.continuous.mul (bCoeff δ hδ).contMDiff.continuous)
      (show Continuous (fun s : ℝ ↦ s * deriv φ s) from
        continuous_id.mul (hφ_cd.continuous_deriv (by simp))) hderiv_supp
    rw [hφ_int, one_mul] at hL hR1
    rw [hφ_ftc] at hR2
    have hR := (hR1.add hR2).neg
    have heq := tendsto_nhds_unique hL (hR.congr fun k ↦ (hstep k).symm)
    have hHext_bdry : ∀ z : ↥((𝓡∂ (n + 1)).boundary X), Hext z.1 = h z := fun z ↦
      congrArg (fun k : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); ℝ⟯ ↦ k z)
        (restrictToBoundaryReal_collarExtendBoundaryReal c hρ h)
    have hδHext_bdry : ∀ z : ↥((𝓡∂ (n + 1)).boundary X),
        δ Hext z.1 = mvfderiv (𝓡 n) h z (Wb z) := fun z ↦ by
      have h1 := mvfderiv_restrictToBoundaryReal_bdryVectorField c hρ δ hδ Hext z
      rw [restrictToBoundaryReal_collarExtendBoundaryReal c hρ h] at h1
      exact h1.symm
    have hibpB : ∫ z, mvfderiv (𝓡 n) h z (Wb z) ∂μB =
        -∫ z, h z * TauCeti.Manifold.divergence (𝓡 n) Wb z ∂μB := by
      have h1 := TauCeti.Manifold.integral_mul_divergence (I := 𝓡 n)
        (h.contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace _)
        (hWb_sm.of_le (by simp))
      linarith
    have h1 : ∫ z, Hext z.1 * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W z.1 ∂μB =
        ∫ z, h z * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W z.1 ∂μB :=
      integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hHext_bdry])
    have h2 : ∫ z, δ Hext z.1 ∂μB =
        -∫ z, h z * TauCeti.Manifold.divergence (𝓡 n) Wb z ∂μB := by
      rw [integral_congr_ae (ae_of_all _ hδHext_bdry), hibpB]
    have h3 : ∫ z, Hext z.1 * bCoeff δ hδ z.1 ∂μB = ∫ z, h z * bCoeff δ hδ z.1 ∂μB :=
      integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hHext_bdry])
    rw [h1, h2, h3] at heq
    have hiA : Integrable (fun z : ↥((𝓡∂ (n + 1)).boundary X) ↦
        h z * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W z.1) μB :=
      (h.contMDiff.continuous.mul (hdivX_cont.comp continuous_subtype_val))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiB : Integrable (fun z : ↥((𝓡∂ (n + 1)).boundary X) ↦
        h z * bCoeff δ hδ z.1) μB :=
      (h.contMDiff.continuous.mul
        ((bCoeff δ hδ).contMDiff.continuous.comp continuous_subtype_val))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiC : Integrable (fun z : ↥((𝓡∂ (n + 1)).boundary X) ↦
        h z * TauCeti.Manifold.divergence (𝓡 n) Wb z) μB :=
      (h.contMDiff.continuous.mul hdivB_sm.continuous)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hrew : (fun z : ↥((𝓡∂ (n + 1)).boundary X) ↦
        h z * (bDiv δ hδ z.1 - TauCeti.Manifold.divergence (𝓡 n) Wb z)) =
        fun z ↦ (h z * TauCeti.Manifold.divergence (𝓡∂ (n + 1)) W z.1 -
          h z * bCoeff δ hδ z.1) - h z * TauCeti.Manifold.divergence (𝓡 n) Wb z := by
      ext z; rw [bDiv_apply]; ring
    have hsub1 := integral_sub hiA hiB
    have hsub2 := integral_sub (hiA.sub hiB) hiC
    simp only [Pi.sub_apply] at hsub1 hsub2
    rw [hrew, hsub2, hsub1]
    linarith
  let divB_fn : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); ℝ⟯ :=
    ⟨TauCeti.Manifold.divergence (𝓡 n) Wb, hdivB_sm⟩
  let diff : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); ℝ⟯ :=
    restrictToBoundaryReal (bDiv δ hδ) - divB_fn
  have hdiff_apply : ∀ z : ↥((𝓡∂ (n + 1)).boundary X),
      diff z = bDiv δ hδ z.1 - TauCeti.Manifold.divergence (𝓡 n) Wb z := fun z ↦ by
    change (restrictToBoundaryReal (bDiv δ hδ) - divB_fn) z = _
    rw [ContMDiffMap.coe_sub, Pi.sub_apply, restrictToBoundaryReal_apply]
    rfl
  have hsq0 : ∫ z, (diff z) ^ 2 ∂μB = 0 := by
    have h1 := htest diff
    have hrew : (fun z : ↥((𝓡∂ (n + 1)).boundary X) ↦
        diff z * (bDiv δ hδ z.1 - TauCeti.Manifold.divergence (𝓡 n) Wb z)) =
        fun z ↦ (diff z) ^ 2 := by
      ext z
      rw [hdiff_apply z]
      ring
    rwa [hrew] at h1
  have hdiff0 : diff y = 0 := by
    by_contra hne
    have hpos : 0 < (diff y) ^ 2 := sq_pos_of_ne_zero hne
    have hlpos := TauCeti.lintegral_riemannianVolume_pos (I := 𝓡 n)
      (show Continuous (fun z : ↥((𝓡∂ (n + 1)).boundary X) ↦ (diff z) ^ 2) from
        diff.contMDiff.continuous.pow 2) ⟨y, hpos⟩
    have hint : Integrable (fun z ↦ (diff z) ^ 2) μB :=
      (diff.contMDiff.continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _), hsq0,
      ENNReal.ofReal_zero] at hlpos
    exact lt_irrefl 0 hlpos
  exact sub_eq_zero.mp hdiff0

/-- Boundary integration by parts for the restriction of a real $\mathrm{b}$-vector field against
`bdryInt`. -/
theorem bdryInt_restrictRealBVectorField (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (hc : IsCollarProductMetric c (c.eps / 4))
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ)
    (g : let _ : IsManifold (𝓡∂ (n + 1)) 1 X :=
        IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    bdryInt (Derivation.complexify (restrictRealBVectorField c hρ δ) g) =
      -bdryInt (ContMDiffMap.ofReal (restrictToBoundaryReal (bDiv δ hδ)) * g) := by
  have ⟨_, _, _, _, _, _⟩ := bdry_low_reg (n := n) (X := X)
  let _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
  let μB := TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X)
  let _ : IsLocallyFiniteMeasure μB :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡 n)
  let Wb := bdryVectorField c hρ δ
  have hWb_sm : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% Wb) := contMDiff_bdryVectorField c hρ δ
  have hreal : ∀ h : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); ℝ⟯,
      ∫ z, restrictRealBVectorField c hρ δ h z ∂μB =
        -∫ z, bDiv δ hδ z.1 * h z ∂μB := fun h ↦ by
    have hibp := TauCeti.Manifold.integral_mul_divergence (I := 𝓡 n)
      (h.contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace _)
      (hWb_sm.of_le (by simp))
    have h1 : ∫ z, restrictRealBVectorField c hρ δ h z ∂μB =
        ∫ z, mvfderiv (𝓡 n) h z (Wb z) ∂μB :=
      integral_congr_ae (ae_of_all _ fun z ↦ restrictRealBVectorField_apply c hρ δ h z)
    have h2 : ∫ z, bDiv δ hδ z.1 * h z ∂μB =
        ∫ z, h z * TauCeti.Manifold.divergence (𝓡 n) Wb z ∂μB :=
      integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only; rw [bDiv_restrict_boundary c hρ hc δ hδ z, mul_comm])
    rw [h1, h2]
    linarith
  have hiL : Integrable
      (fun z ↦ Derivation.complexify (restrictRealBVectorField c hρ δ) g z) μB :=
    (Derivation.complexify (restrictRealBVectorField c hρ δ) g).contMDiff.continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiR : Integrable (fun z ↦
      (ContMDiffMap.ofReal (restrictToBoundaryReal (bDiv δ hδ)) * g) z) μB :=
    (ContMDiffMap.ofReal (restrictToBoundaryReal (bDiv δ hδ)) * g).contMDiff.continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [bdryInt_def]
  apply Complex.ext
  · have hcre1 := Complex.reCLM.integral_comp_comm hiL
    have hcre2 := Complex.reCLM.integral_comp_comm hiR
    simp only [Complex.reCLM_apply] at hcre1 hcre2
    change (∫ z, Derivation.complexify (restrictRealBVectorField c hρ δ) g z ∂μB).re =
      -(∫ z, (ContMDiffMap.ofReal (restrictToBoundaryReal (bDiv δ hδ)) * g) z ∂μB).re
    rw [← hcre1, ← hcre2]
    simp_rw [show ∀ z, (Derivation.complexify (restrictRealBVectorField c hρ δ) g z).re =
        restrictRealBVectorField c hρ δ g.re z from fun z ↦ by
          simp [Derivation.complexify_apply],
      show ∀ z, ((ContMDiffMap.ofReal (restrictToBoundaryReal (bDiv δ hδ)) * g) z).re =
        bDiv δ hδ z.1 * g.re z from fun z ↦ by simp]
    exact hreal g.re
  · have hcim1 := Complex.imCLM.integral_comp_comm hiL
    have hcim2 := Complex.imCLM.integral_comp_comm hiR
    simp only [Complex.imCLM_apply] at hcim1 hcim2
    change (∫ z, Derivation.complexify (restrictRealBVectorField c hρ δ) g z ∂μB).im =
      -(∫ z, (ContMDiffMap.ofReal (restrictToBoundaryReal (bDiv δ hδ)) * g) z ∂μB).im
    rw [← hcim1, ← hcim2]
    simp_rw [show ∀ z, (Derivation.complexify (restrictRealBVectorField c hρ δ) g z).im =
        restrictRealBVectorField c hρ δ g.im z from fun z ↦ by
          simp [Derivation.complexify_apply],
      show ∀ z, ((ContMDiffMap.ofReal (restrictToBoundaryReal (bDiv δ hδ)) * g) z).im =
        bDiv δ hδ z.1 * g.im z from fun z ↦ by simp]
    exact hreal g.im

/-- Formal-adjoint identity on $\partial X$ for the boundary restriction of a complex
$\mathrm{b}$-vector field with respect to `bdryInner`, matching the restriction of
`bVectorFieldFormalAdjoint`. -/
theorem bdryInner_restrictBVectorField_eq (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (hc : IsCollarProductMetric c (c.eps / 4))
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V)
    (g h : let _ : IsManifold (𝓡∂ (n + 1)) 1 X :=
        IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    bdryInner g (restrictBVectorField c hρ V h) =
      bdryInner
        (restrictBVectorField c hρ (conjBVectorField V) g -
          ContMDiffMap.conj (restrictToBoundary (complexBDiv V hV)) * g) h := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hreal : ∀ (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
      (hδ : IsRealBVectorField ρ δ),
      bdryInner g (Derivation.complexify (restrictRealBVectorField c hρ δ) h) =
        bdryInner (-Derivation.complexify (restrictRealBVectorField c hρ δ) g -
          ContMDiffMap.ofReal (restrictToBoundaryReal (bDiv δ hδ)) * g) h := fun δ hδ ↦ by
    have hconj_d : Derivation.complexify (restrictRealBVectorField c hρ δ)
        (ContMDiffMap.conj g) =
        ContMDiffMap.conj (Derivation.complexify (restrictRealBVectorField c hρ δ) g) := by
      ext z; apply Complex.ext <;> simp [Derivation.complexify_apply]
    have hleib : ContMDiffMap.conj g *
        Derivation.complexify (restrictRealBVectorField c hρ δ) h =
        Derivation.complexify (restrictRealBVectorField c hρ δ) (ContMDiffMap.conj g * h) -
          ContMDiffMap.conj
            (Derivation.complexify (restrictRealBVectorField c hρ δ) g) * h := by
      rw [(Derivation.complexify (restrictRealBVectorField c hρ δ)).leibniz, hconj_d]
      simp only [smul_eq_mul]
      ring
    have hsub_int : ∀ a b : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary X); 𝓘(ℝ, ℂ), ℂ⟯,
        bdryInt (a - b) = bdryInt a - bdryInt b := fun a b ↦ by
      let _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
      let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
        IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      let _ : IsLocallyFiniteMeasure
          (TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X)) :=
        TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡 n)
      exact integral_sub
        (a.contMDiff.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (b.contMDiff.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    have h1 : bdryInner g (Derivation.complexify (restrictRealBVectorField c hρ δ) h) =
        -bdryInt (ContMDiffMap.ofReal (restrictToBoundaryReal (bDiv δ hδ)) *
            (ContMDiffMap.conj g * h)) -
          bdryInt (ContMDiffMap.conj
            (Derivation.complexify (restrictRealBVectorField c hρ δ) g) * h) := by
      rw [bdryInner_eq_bdryInt, hleib, hsub_int, bdryInt_restrictRealBVectorField c hρ hc δ hδ]
    have h2 : bdryInner (-Derivation.complexify (restrictRealBVectorField c hρ δ) g -
          ContMDiffMap.ofReal (restrictToBoundaryReal (bDiv δ hδ)) * g) h =
        -bdryInt (ContMDiffMap.conj
            (Derivation.complexify (restrictRealBVectorField c hρ δ) g) * h) -
          bdryInt (ContMDiffMap.ofReal (restrictToBoundaryReal (bDiv δ hδ)) *
            (ContMDiffMap.conj g * h)) := by
      have heq : ContMDiffMap.conj
            (-Derivation.complexify (restrictRealBVectorField c hρ δ) g -
              ContMDiffMap.ofReal (restrictToBoundaryReal (bDiv δ hδ)) * g) * h =
          -(ContMDiffMap.conj
              (Derivation.complexify (restrictRealBVectorField c hρ δ) g) * h) -
            ContMDiffMap.ofReal (restrictToBoundaryReal (bDiv δ hδ)) *
              (ContMDiffMap.conj g * h) := by
        ext z; simp; ring
      rw [bdryInner_eq_bdryInt, heq, hsub_int]
      have hneg : bdryInt (-(ContMDiffMap.conj
          (Derivation.complexify (restrictRealBVectorField c hρ δ) g) * h)) =
          -bdryInt (ContMDiffMap.conj
            (Derivation.complexify (restrictRealBVectorField c hρ δ) g) * h) := by
        simp only [bdryInt_def, ContMDiffMap.coe_neg, Pi.neg_apply, integral_neg]
      rw [hneg]
    rw [h1, h2]
    ring
  rw [restrictBVectorField, add_apply, smul_apply, bdryInner_add_right hρ, bdryInner_smul_right,
    hreal V.re (isRealBVectorField_re hV), hreal V.im (isRealBVectorField_im hV),
    show Complex.I = starRingEnd ℂ (-Complex.I) by simp, ← bdryInner_smul_left (-Complex.I),
    ← bdryInner_add_left hρ]
  congr 1
  rw [restrictBVectorField_conjBVectorField c hρ V hV g]
  ext z
  simp only [complexBDiv_def, restrictToBoundary_add, restrictToBoundary_smul,
    restrictToBoundary_ofReal, ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_neg,
    ContMDiffMap.coe_mul, ContMDiffMap.complex_smul_apply, ContMDiffMap.ofReal_apply,
    ContMDiffMap.conj_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply,
    Complex.star_def, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

end BoundaryDiv

end Microlocal
