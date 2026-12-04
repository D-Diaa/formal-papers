module

public import PaperLib.Geometry.AffineDifferentialGeometry.AffineSphere
public import Mathlib.LinearAlgebra.Alternating.Curry

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Blaschke Equiaffine Normals, Volume Apolarity, and Second-Fundamental Determinants

This module develops Blaschke's equiaffine hypersurface normal theory, Nomizu–Sasaki volume
apolarity, and the second-fundamental determinant power identity:

- **Induced volume forms and Nomizu–Sasaki apolarity**: contraction `Affine.inducedVolumeForm` of
  an ambient top alternating form `vol` with a transversal vector field `ξ`, the induced covariant
  derivative `Affine.covDerivVolumeForm` on top forms, the identity
  `covDerivVolumeForm = θ_{i,ξ}(x)(u) * θ_{vol}(x)(v)`, the apolarity equivalence
  `covDerivVolumeForm = 0 ↔ IsEquiaffineAt`, and the equiaffine curve-variation formula.
- **Blaschke (equiaffine) normal existence, uniqueness, smoothness, and equivariance**:
  basis-independent volume matching `Affine.IsBlaschkeVolumeMatchedAt`, Blaschke normals
  `Affine.IsBlaschkeNormalAt`, strict failure of volume matching under non-unit normal rescaling
  `c • ξ` (`|c| ≠ 1`), the constructive Blaschke scale `Affine.blaschkeScale` and normal field
  `Affine.blaschkeNormal`, local `C^k` smoothness, local uniqueness up to sign (and exact
  uniqueness under co-orientation), and unimodular affine equivariance.
- **Second-fundamental determinant power identity**: the ambient second-fundamental determinant
  matrix `Affine.secondFundDetMatrix` and scalar `Affine.secondFundDetScalar`, Gauss
  factorization, and the Blaschke power law `L(x, v) = (θ_{vol}(x)(v)) ^ (m + 2)`.
- **Monge graph volume form and quadric witnesses**: the canonical product volume form
  `Affine.mongeGraphVolumeForm`, the unimodular Hessian characterization
  `Affine.isBlaschkeNormalAt_mongeGraph_verticalNormal_iff`, elliptic and hyperbolic paraboloid
  Blaschke normal witnesses on `EuclideanSpace ℝ (Fin 2)`, and non-unit rescaling negative
  witnesses.

## Main declarations

- `Affine.inducedVolumeForm`, `Affine.covDerivVolumeForm`,
  `Affine.covDerivVolumeForm_inducedVolumeForm`,
  `Affine.covDerivVolumeForm_inducedVolumeForm_eq_zero_iff`,
  `Affine.deriv_alternatingMap_cons_equiaffine`.
- `Affine.IsBlaschkeVolumeMatchedAt`, `Affine.IsBlaschkeNormalAt`,
  `Affine.not_isBlaschkeVolumeMatchedAt_smul_of_abs_ne_one`,
  `Affine.not_isBlaschkeNormalAt_smul_of_abs_ne_one`, `Affine.blaschkeScale`,
  `Affine.blaschkeNormal`, `Affine.isBlaschkeNormalAt_blaschkeNormal`,
  `Affine.contDiffAt_blaschkeNormal`, `Affine.eq_or_eq_neg_of_eventually_isBlaschkeNormalAt`,
  `Affine.eq_of_eventually_isBlaschkeNormalAt_of_conormalForm_pos`,
  `Affine.blaschkeNormal_affineEquiv_comp_of_abs_det_eq_one`.
- `Affine.secondFundDetMatrix`, `Affine.secondFundDetScalar`,
  `Affine.secondFundDetScalar_eq_pow_of_isBlaschkeNormalAt`, `Affine.secondFundDetScalar_smul`.
- `Affine.mongeGraphVolumeForm`, `Affine.isBlaschkeNormalAt_mongeGraph_verticalNormal_iff`,
  `Affine.isBlaschkeNormalAt_ellipticParaboloid`,
  `Affine.isBlaschkeNormalAt_hyperbolicParaboloid`,
  `Affine.not_isBlaschkeVolumeMatchedAt_two_smul_ellipticParaboloid`,
  `Affine.exists_isBlaschkeNormalAt_euclidean`,
  `Affine.exists_not_isBlaschkeVolumeMatchedAt_euclidean`.
-/

public section
open Filter Metric Module Set TauCeti
open scoped BigOperators ContDiff Matrix Pointwise RealInnerProductSpace Submodule Topology
noncomputable section

namespace Affine

/-! ### Section 1: Induced volume form, covariant derivative of top forms, and apolarity -/

section InducedVolumeAndApolarity

variable {m : ℕ} {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Induced volume `m`-form** `θ_{vol}^{i,ξ}(x)` on `V` obtained by contracting `vol` with `ξ(x)`
in the first slot and pulling back the remaining `m` slots along `Di(x)`. -/
def inducedVolumeForm (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i ξ : V → E) (x : V) :
    AlternatingMap ℝ V ℝ (Fin m) :=
  (vol.curryLeft (ξ x)).compLinearMap (fderiv ℝ i x : V →ₗ[ℝ] E)

/-- Definitional unfolding of `inducedVolumeForm`. -/
theorem inducedVolumeForm_def (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i ξ : V → E) (x : V) :
    inducedVolumeForm vol i ξ x =
      (vol.curryLeft (ξ x)).compLinearMap (fderiv ℝ i x : V →ₗ[ℝ] E) := (rfl)

/-- Pointwise evaluation of `inducedVolumeForm` on `v : Fin m → V`. -/
@[simp, grind =]
theorem inducedVolumeForm_apply (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i ξ : V → E) (x : V)
    (v : Fin m → V) :
    inducedVolumeForm vol i ξ x v = vol (Fin.cons (ξ x) (fun k ↦ fderiv ℝ i x (v k))) := (rfl)

/-- Rescaling the transversal field `ξ` by `φ` scales `inducedVolumeForm` by `φ x`. -/
@[simp]
theorem inducedVolumeForm_smul_normal (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i ξ : V → E)
    (φ : V → ℝ) (x : V) :
    inducedVolumeForm vol i (fun y ↦ φ y • ξ y) x = φ x • inducedVolumeForm vol i ξ x := by
  ext v; simp [inducedVolumeForm_def, map_smul]

/-- **Covariant derivative of a field of alternating `m`-forms** `μ` along `u` at `x` with respect
to `affineConnectionForm i ξ`. -/
def covDerivVolumeForm (i ξ : V → E) (x u : V) (μ : V → AlternatingMap ℝ V ℝ (Fin m))
    (v : Fin m → V) : ℝ :=
  fderiv ℝ (fun y ↦ μ y v) x u -
    ∑ k : Fin m, μ x (Function.update v k (affineConnectionForm i ξ x u (v k)))

/-- Definitional unfolding of `covDerivVolumeForm`. -/
theorem covDerivVolumeForm_def (i ξ : V → E) (x u : V) (μ : V → AlternatingMap ℝ V ℝ (Fin m))
    (v : Fin m → V) :
    covDerivVolumeForm i ξ x u μ v = fderiv ℝ (fun y ↦ μ y v) x u -
      ∑ k : Fin m, μ x (Function.update v k (affineConnectionForm i ξ x u (v k))) := (rfl)

/-- Pointwise evaluation of `covDerivVolumeForm`. -/
@[simp, grind =]
theorem covDerivVolumeForm_apply (i ξ : V → E) (x u : V) (μ : V → AlternatingMap ℝ V ℝ (Fin m))
    (v : Fin m → V) :
    covDerivVolumeForm i ξ x u μ v = fderiv ℝ (fun y ↦ μ y v) x u -
      ∑ k : Fin m, μ x (Function.update v k (affineConnectionForm i ξ x u (v k))) := (rfl)

variable [FiniteDimensional ℝ V]

/-- Any `(m + 1)`-tuple of tangent vectors in `im(Di(x))` is annihilated by `vol` when
`dim_ℝ V = m`. -/
theorem alternatingMap_cons_fderiv_eq_zero (hdim : Module.finrank ℝ V = m)
    (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i : V → E) (x : V) {w : E}
    (hw : w ∈ LinearMap.range (fderiv ℝ i x : V →ₗ[ℝ] E)) (v : Fin m → V) :
    vol (Fin.cons w (fun k ↦ fderiv ℝ i x (v k))) = 0 := by
  rcases hw with ⟨v₀, rfl⟩
  have hdep : ¬ LinearIndependent ℝ (Fin.cons v₀ v) := fun hli ↦ by
    have hcard := hli.fintype_card_le_finrank; simp [hdim] at hcard
  have hcomp : vol (Fin.cons (fderiv ℝ i x v₀) (fun k ↦ fderiv ℝ i x (v k))) =
      (vol.compLinearMap (fderiv ℝ i x : V →ₗ[ℝ] E)) (Fin.cons v₀ v) := by
    simp only [AlternatingMap.compLinearMap_apply]
    congr 1; ext j; cases j using Fin.cases <;> rfl
  exact hcomp ▸ (vol.compLinearMap (fderiv ℝ i x : V →ₗ[ℝ] E)).map_linearDependent _ hdep

private theorem vol_cons_add {m : ℕ} (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (a b : E)
    (u : Fin m → E) : vol (Fin.cons (a + b) u) = vol (Fin.cons a u) + vol (Fin.cons b u) :=
  congrArg (fun f : AlternatingMap ℝ E ℝ (Fin m) ↦ f u) (vol.curryLeft.map_add a b)

private theorem vol_cons_smul {m : ℕ} (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (c : ℝ) (a : E)
    (u : Fin m → E) : vol (Fin.cons (c • a) u) = c * vol (Fin.cons a u) :=
  congrArg (fun f : AlternatingMap ℝ E ℝ (Fin m) ↦ f u) (vol.curryLeft.map_smul c a)

/-- Adding a tangential vector `Di(y)(Z y)` to `φ y • ξ y` leaves `inducedVolumeForm` equal to
`φ x • inducedVolumeForm vol i ξ x`. -/
theorem inducedVolumeForm_smul_add_fderiv (hdim : Module.finrank ℝ V = m)
    (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i ξ : V → E) (φ : V → ℝ) (Z : V → V) (x : V) :
    inducedVolumeForm vol i (fun y ↦ φ y • ξ y + fderiv ℝ i y (Z y)) x =
      φ x • inducedVolumeForm vol i ξ x := by
  ext v
  simp only [inducedVolumeForm_apply, smul_apply, smul_eq_mul, vol_cons_add, vol_cons_smul]
  have hz := alternatingMap_cons_fderiv_eq_zero hdim vol i x ⟨Z x, rfl⟩ v
  rw [show vol (Fin.cons (fderiv ℝ i x (Z x)) (fun k ↦ fderiv ℝ i x (v k))) = 0 from hz,
    add_zero]

private theorem bijective_splitting_of_transversal {i ξ : V → E} {x : V}
    (ht : IsTransversalAt i ξ x) :
    Function.Bijective ((fderiv ℝ i x).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (ξ x))) := by
  refine ⟨fun p q hpq ↦ ?_, fun z ↦ ⟨(tangentialProj i ξ x z, conormalForm i ξ x z),
      ht.fderiv_tangentialProj_add_conormalForm_smul z⟩⟩
  have hsub : fderiv ℝ i x (p.1 - q.1) = (q.2 - p.2) • ξ x := by
    have h0 : (fderiv ℝ i x p.1 + p.2 • ξ x) - (fderiv ℝ i x q.1 + q.2 • ξ x) = 0 :=
      sub_eq_zero.mpr hpq
    rw [map_sub, sub_smul]; exact eq_of_sub_eq_zero (by abel_nf at h0 ⊢; exact h0)
  have hmem : (q.2 - p.2) • ξ x ∈ (⊥ : Submodule ℝ E) :=
    ht.disjoint.eq_bot ▸ ⟨⟨p.1 - q.1, hsub⟩, Submodule.mem_span_singleton.mpr ⟨q.2 - p.2, rfl⟩⟩
  have hc : q.2 - p.2 = 0 :=
    (smul_eq_zero.mp ((Submodule.mem_bot ℝ).mp hmem)).resolve_right ht.ne_zero
  exact Prod.ext (sub_eq_zero.mp (ht.injective_fderiv (by rw [hsub, hc, zero_smul, map_zero])))
    (sub_eq_zero.mp hc).symm

private theorem finiteDimensional_and_finrank_of_transversal (hdim : Module.finrank ℝ V = m)
    {i ξ : V → E} {x : V} (ht : IsTransversalAt i ξ x) :
    ∃ (_ : FiniteDimensional ℝ E), Module.finrank ℝ E = m + 1 := by
  have hbij := bijective_splitting_of_transversal ht
  let e := LinearEquiv.ofBijective
    ((fderiv ℝ i x).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (ξ x))).toLinearMap hbij
  have : FiniteDimensional ℝ E := Module.Finite.of_surjective _ hbij.2
  exact ⟨inferInstance, by rw [← e.finrank_eq, Module.finrank_prod, hdim, Module.finrank_self]⟩

private def toContinuousAlternating (hdimE : Module.finrank ℝ E = m + 1) [FiniteDimensional ℝ E]
    (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) : E [⋀^Fin (m + 1)]→L[ℝ] ℝ :=
  let bE := (Module.finBasis ℝ E).reindex (finCongr hdimE)
  vol bE • bE.continuousDet

private theorem coe_toContinuousAlternating (hdimE : Module.finrank ℝ E = m + 1)
    [FiniteDimensional ℝ E] (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (w : Fin (m + 1) → E) :
    toContinuousAlternating hdimE vol w = vol w := by
  let bE := (Module.finBasis ℝ E).reindex (finCongr hdimE)
  change (vol bE • bE.continuousDet) w = vol w
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Module.Basis.continuousDet_apply]
  conv_rhs => rw [vol.eq_smul_basis_det bE]
  rfl

/-- At a transversal point with `vol ≠ 0`, `inducedVolumeForm vol i ξ x` is nonzero on every
`ℝ`-basis `b` of `V`. -/
theorem inducedVolumeForm_basis_ne_zero {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))} (hvol : vol ≠ 0)
    {i ξ : V → E} {x : V} (ht : IsTransversalAt i ξ x) (b : Module.Basis (Fin m) ℝ V) :
    inducedVolumeForm vol i ξ x b ≠ 0 := by
  have hdim : Module.finrank ℝ V = m := by simpa using Module.finrank_eq_card_basis b
  obtain ⟨_, hdimE⟩ := finiteDimensional_and_finrank_of_transversal hdim ht
  let w : Fin (m + 1) → E := Fin.cons (ξ x) (fun k ↦ fderiv ℝ i x (b k))
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc; rw [Fin.sum_univ_succ] at hc
    have htan : fderiv ℝ i x (∑ k : Fin m, c k.succ • b k) =
        ∑ k : Fin m, c k.succ • fderiv ℝ i x (b k) := by simp [map_sum, map_smul]
    have hmem : (-c 0) • ξ x ∈ (⊥ : Submodule ℝ E) := by
      rw [← ht.disjoint.eq_bot]
      refine ⟨⟨∑ k : Fin m, c k.succ • b k, ?_⟩, Submodule.mem_span_singleton.mpr ⟨-c 0, rfl⟩⟩
      change fderiv ℝ i x (∑ k : Fin m, c k.succ • b k) = (-c 0) • ξ x
      rw [htan, neg_smul]; exact eq_neg_of_add_eq_zero_right hc
    have hc0 : c 0 = 0 :=
      neg_eq_zero.mp ((smul_eq_zero.mp ((Submodule.mem_bot ℝ).mp hmem)).resolve_right ht.ne_zero)
    have hsum0 : ∑ k : Fin m, c k.succ • b k = 0 := ht.injective_fderiv (by
      rw [htan, map_zero]; simpa [hc0, w] using hc)
    intro j; cases j using Fin.cases with
    | zero => exact hc0
    | succ k =>
      exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun l ↦ c l.succ) hsum0 k
  let bw : Module.Basis (Fin (m + 1)) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank' (K := ℝ) w hli (by simp [hdimE])
  have hbw : (bw : Fin (m + 1) → E) = w :=
    coe_basisOfLinearIndependentOfCardEqFinrank' w hli (by simp [hdimE])
  change vol w ≠ 0
  rw [← hbw]
  exact (vol.map_basis_ne_zero_iff bw).mpr hvol

/-- At a transversal point with `dim_ℝ V = m` and `vol ≠ 0`, `inducedVolumeForm vol i ξ x ≠ 0`. -/
theorem inducedVolumeForm_ne_zero (hdim : Module.finrank ℝ V = m)
    {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))} (hvol : vol ≠ 0) {i ξ : V → E} {x : V}
    (ht : IsTransversalAt i ξ x) : inducedVolumeForm vol i ξ x ≠ 0 := fun h0 ↦
  inducedVolumeForm_basis_ne_zero hvol ht ((Module.finBasis ℝ V).reindex (finCongr hdim))
    (by simp [h0])

omit [FiniteDimensional ℝ V] in
/-- **Affine covariance of `inducedVolumeForm`**: under an affine equivalence `A : E ≃ᵃ[ℝ] E` when
`dim_ℝ E = m + 1`, `inducedVolumeForm` scales by `det A.linear`. -/
theorem inducedVolumeForm_affineEquiv_comp [FiniteDimensional ℝ E]
    (hdimE : Module.finrank ℝ E = m + 1) (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i ξ : V → E)
    (A : E ≃ᵃ[ℝ] E) (x : V) :
    inducedVolumeForm vol (A ∘ i) (A.linear ∘ ξ) x =
      LinearMap.det A.linear.toLinearMap • inducedVolumeForm vol i ξ x := by
  let L : E ≃L[ℝ] E := A.linear.toContinuousLinearEquiv
  have hfderiv : fderiv ℝ (A ∘ i) x = (L : E →L[ℝ] E).comp (fderiv ℝ i x) := by
    have hcomp : A ∘ i = fun z ↦ (L ∘ i) z + A (0 : E) := funext fun z ↦ by
      have hv := A.map_vadd (0 : E) (i z)
      rwa [vadd_eq_add, add_zero, vadd_eq_add] at hv
    rw [hcomp, fderiv_add_const, L.comp_fderiv]
  ext v
  simp only [inducedVolumeForm_apply, smul_apply, smul_eq_mul, hfderiv,
    ContinuousLinearMap.comp_apply, Function.comp_apply]
  let w : Fin (m + 1) → E := Fin.cons (ξ x) (fun k ↦ fderiv ℝ i x (v k))
  have hcons : Fin.cons (A.linear (ξ x)) (fun k ↦ (L : E →L[ℝ] E) (fderiv ℝ i x (v k))) =
      fun j ↦ A.linear.toLinearMap (w j) := by
    ext j; cases j using Fin.cases <;> rfl
  have hdet := congrArg (fun α : AlternatingMap ℝ E ℝ (Fin (m + 1)) ↦ α w)
    (AlternatingMap.compLinearMap_eq_det_smul ((Module.finBasis ℝ E).reindex (finCongr hdimE))
      vol A.linear.toLinearMap)
  rw [hcons]; simpa only [AlternatingMap.compLinearMap_apply, smul_apply, smul_eq_mul] using hdet

/-- **Nomizu–Sasaki volume covariant derivative identity**:
`covDerivVolumeForm i ξ x u (inducedVolumeForm vol i ξ) v = θ_{i,ξ}(x)(u) * θ_{vol}^{i,ξ}(x)(v)`. -/
theorem covDerivVolumeForm_inducedVolumeForm (hdim : Module.finrank ℝ V = m)
    (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) {i ξ : V → E} {x : V}
    (ht : IsTransversalAt i ξ x) (hi : ContDiffAt ℝ 2 i x) (hξ : DifferentiableAt ℝ ξ x)
    (u : V) (v : Fin m → V) :
    covDerivVolumeForm i ξ x u (inducedVolumeForm vol i ξ) v =
      transversalOneForm i ξ x u * inducedVolumeForm vol i ξ x v := by
  obtain ⟨_, hdimE⟩ := finiteDimensional_and_finrank_of_transversal hdim ht
  let volL := toContinuousAlternating hdimE vol
  let g : Fin (m + 1) → V → E := Fin.cons ξ (fun k y ↦ fderiv ℝ i y (v k))
  have hg : ∀ j, DifferentiableAt ℝ (g j) x := fun j ↦ by
    cases j using Fin.cases with
    | zero => exact hξ
    | succ k => exact (hi.hasFDerivAt_fderiv_apply le_rfl (v k)).differentiableAt
  have hfun : (fun y ↦ inducedVolumeForm vol i ξ y v) = fun y ↦ volL (g · y) := funext fun y ↦ by
    rw [coe_toContinuousAlternating, inducedVolumeForm_apply]
    congr 1; ext j; cases j using Fin.cases <;> rfl
  have hfderiv : fderiv ℝ (fun y ↦ volL (g · y)) x u =
      ∑ j : Fin (m + 1), vol (Function.update (g · x) j (fderiv ℝ (g j) x u)) := by
    have h1 := fderiv_continuousAlternatingMap_apply_apply (f := fun _ : V ↦ volL)
      (differentiableAt_const volL) hg u
    have hz : (fderiv ℝ (fun _ : V ↦ volL) x u) (g · x) = 0 := by rw [fderiv_const_apply]; rfl
    rw [h1, hz, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ coe_toContinuousAlternating hdimE vol _
  rw [covDerivVolumeForm_apply, hfun, hfderiv, Fin.sum_univ_succ]
  have h0 : vol (Function.update (g · x) 0 (fderiv ℝ (g 0) x u)) =
      transversalOneForm i ξ x u * inducedVolumeForm vol i ξ x v := by
    have hcons0 : Function.update (g · x) 0 (fderiv ℝ (g 0) x u) =
        Fin.cons (fderiv ℝ ξ x u) (fun k ↦ fderiv ℝ i x (v k)) := by
      ext j; cases j using Fin.cases <;> simp [g]
    rw [hcons0, ht.fderiv_normal_eq_weingarten u, vol_cons_add, vol_cons_smul,
      alternatingMap_cons_fderiv_eq_zero hdim vol i x ⟨-affineShapeOperator i ξ x u, by simp⟩ v,
      zero_add, inducedVolumeForm_apply]
  have hsucc : ∀ k : Fin m,
      vol (Function.update (g · x) k.succ (fderiv ℝ (g k.succ) x u)) =
        inducedVolumeForm vol i ξ x (Function.update v k (affineConnectionForm i ξ x u (v k))) := by
    intro k
    have hgk : fderiv ℝ (g k.succ) x u = fderiv ℝ (fderiv ℝ i) x u (v k) := by
      change fderiv ℝ (fun y ↦ fderiv ℝ i y (v k)) x u = _
      exact fderiv_clm_apply_const_apply (hi.hasFDerivAt_fderiv le_rfl).differentiableAt (v k) u
    have hzero : vol (Function.update (g · x) k.succ (ξ x)) = 0 := by
      refine vol.map_eq_zero_of_eq _ ?_ (Fin.succ_ne_zero k)
      simp [Function.update_of_ne (Fin.succ_ne_zero k).symm, g]
    rw [hgk, ht.fderiv_fderiv_eq_gauss u (v k), vol.map_update_add, vol.map_update_smul,
      smul_eq_mul, hzero, mul_zero, add_zero, inducedVolumeForm_apply]
    congr 1; ext j; cases j using Fin.cases with
    | zero => simp [Function.update_of_ne (Fin.succ_ne_zero k).symm, g]
    | succ l =>
      by_cases hlk : l = k
      · subst hlk; simp
      · simp [g, hlk, Fin.succ_inj.not.mpr hlk]
  rw [h0, Finset.sum_congr rfl fun k _ ↦ hsucc k, add_sub_cancel_right]

/-- **Apolarity equivalence**: when `vol ≠ 0` and `(i, ξ)` is transversal at `x`, vanishing of the
induced volume covariant derivative is equivalent to `IsEquiaffineAt i ξ x`. -/
theorem covDerivVolumeForm_inducedVolumeForm_eq_zero_iff (hdim : Module.finrank ℝ V = m)
    {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))} (hvol : vol ≠ 0) {i ξ : V → E} {x : V}
    (ht : IsTransversalAt i ξ x) (hi : ContDiffAt ℝ 2 i x) (hξ : DifferentiableAt ℝ ξ x) :
    (∀ (u : V) (v : Fin m → V),
      covDerivVolumeForm i ξ x u (inducedVolumeForm vol i ξ) v = 0) ↔
      IsEquiaffineAt i ξ x := by
  rw [isEquiaffineAt_iff, and_iff_right ht, ContinuousLinearMap.ext_iff]
  have hb := inducedVolumeForm_basis_ne_zero hvol ht ((Module.finBasis ℝ V).reindex (finCongr hdim))
  refine ⟨fun h u ↦ ?_, fun h u v ↦ ?_⟩
  · have hu := h u ((Module.finBasis ℝ V).reindex (finCongr hdim))
    rw [covDerivVolumeForm_inducedVolumeForm hdim vol ht hi hξ] at hu
    rw [zero_apply]; exact (mul_eq_zero.mp hu).resolve_right hb
  · rw [covDerivVolumeForm_inducedVolumeForm hdim vol ht hi hξ, h u, zero_apply, zero_mul]

/-- **Equiaffine curve-variation formula**: along a differentiable base curve `c : ℝ → V` and
differentiable vector curves `η : Fin m → ℝ → E` starting at `η k 0 = Di(c 0)(v k)`, if `(i, ξ)`
is equiaffine at `c 0`, the `ξ`-variation term drops out of
`d/dt|_{t=0} vol(ξ(c t), η_0 t, ...)`. -/
theorem deriv_alternatingMap_cons_equiaffine (hdim : Module.finrank ℝ V = m)
    (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) {i ξ : V → E} {c : ℝ → V} {η : Fin m → ℝ → E}
    (v : Fin m → V) (heq : IsEquiaffineAt i ξ (c 0)) (hξ : DifferentiableAt ℝ ξ (c 0))
    (hc : DifferentiableAt ℝ c 0) (hη : ∀ k, DifferentiableAt ℝ (η k) 0)
    (hη0 : ∀ k, η k 0 = fderiv ℝ i (c 0) (v k)) :
    deriv (fun t ↦ vol (Fin.cons (ξ (c t)) (fun k ↦ η k t))) 0 =
      ∑ k : Fin m,
        vol (Fin.cons (ξ (c 0)) (Function.update (fun j ↦ η j 0) k (deriv (η k) 0))) := by
  obtain ⟨_, hdimE⟩ := finiteDimensional_and_finrank_of_transversal hdim heq.isTransversalAt
  let volL := toContinuousAlternating hdimE vol
  let g : Fin (m + 1) → ℝ → E := Fin.cons (fun t ↦ ξ (c t)) η
  have hg : ∀ j, DifferentiableAt ℝ (g j) 0 := fun j ↦ by
    cases j using Fin.cases with
    | zero => exact hξ.comp 0 hc
    | succ k => exact hη k
  have hfun : (fun t ↦ vol (Fin.cons (ξ (c t)) (fun k ↦ η k t))) = fun t ↦ volL (g · t) :=
    funext fun t ↦ by
      rw [coe_toContinuousAlternating]; congr 1; ext j; cases j using Fin.cases <;> rfl
  rw [hfun, ← fderiv_apply_one_eq_deriv]
  have hfderiv : fderiv ℝ (fun t ↦ volL (g · t)) 0 1 =
      ∑ j : Fin (m + 1), vol (Function.update (g · 0) j (fderiv ℝ (g j) 0 1)) := by
    have h1 := fderiv_continuousAlternatingMap_apply_apply (f := fun _ : ℝ ↦ volL)
      (differentiableAt_const volL) hg 1
    have hz : (fderiv ℝ (fun _ : ℝ ↦ volL) 0 1) (g · 0) = 0 := by rw [fderiv_const_apply]; rfl
    rw [h1, hz, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ coe_toContinuousAlternating hdimE vol _
  rw [hfderiv, Fin.sum_univ_succ]
  have h0 : vol (Function.update (g · 0) 0 (fderiv ℝ (g 0) 0 1)) = 0 := by
    have hd0 : fderiv ℝ (g 0) 0 1 = fderiv ℝ ξ (c 0) (deriv c 0) := by
      change fderiv ℝ (ξ ∘ c) 0 1 = _
      rw [fderiv_comp 0 hξ hc, ContinuousLinearMap.comp_apply, fderiv_apply_one_eq_deriv]
    have hw := heq.isTransversalAt.fderiv_normal_eq_weingarten (deriv c 0)
    rw [heq.transversalOneForm_eq_zero, zero_apply, zero_smul, add_zero] at hw
    have hupd0 : Function.update (g · 0) 0 (fderiv ℝ (g 0) 0 1) =
        Fin.cons (-fderiv ℝ i (c 0) (affineShapeOperator i ξ (c 0) (deriv c 0)))
          (fun k ↦ fderiv ℝ i (c 0) (v k)) := by
      ext j; cases j using Fin.cases with
      | zero => rw [Function.update_self, Fin.cons_zero, hd0, hw]
      | succ k => rw [Function.update_of_ne (Fin.succ_ne_zero k), Fin.cons_succ]; exact hη0 k
    exact hupd0 ▸ alternatingMap_cons_fderiv_eq_zero hdim vol i (c 0)
      ⟨-affineShapeOperator i ξ (c 0) (deriv c 0), by simp⟩ v
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; ext j; cases j using Fin.cases with
  | zero => rw [Function.update_of_ne (Fin.succ_ne_zero k).symm, Fin.cons_zero]; rfl
  | succ l =>
    by_cases hlk : l = k
    · subst hlk; rw [Function.update_self, Fin.cons_succ, Function.update_self]; rfl
    · rw [Function.update_of_ne (Fin.succ_inj.not.mpr hlk), Fin.cons_succ,
        Function.update_of_ne hlk]; rfl

end InducedVolumeAndApolarity

/-! ### Section 2: Blaschke normal existence, uniqueness, smoothness, and equivariance -/

section BlaschkeNormalTheory

variable {m : ℕ} {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Basis-change law for `bilinFormDet`: `det_{b₂} B = (b₁.det b₂)² * det_{b₁} B`. -/
theorem bilinFormDet_basis_change {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ b₂ : Module.Basis ι ℝ V) (B : V →L[ℝ] V →L[ℝ] ℝ) :
    bilinFormDet b₂ B = (b₁.det b₂) ^ 2 * bilinFormDet b₁ B := by
  let P : Matrix ι ι ℝ := b₁.toMatrix b₂
  have hmat : (Matrix.of fun p q : ι ↦ B (b₂ p) (b₂ q)) =
      Pᵀ * (Matrix.of fun r s : ι ↦ B (b₁ r) (b₁ s)) * P := by
    ext p q
    have hp : b₂ p = ∑ r : ι, b₁.repr (b₂ p) r • b₁ r := (b₁.sum_repr (b₂ p)).symm
    have hq : b₂ q = ∑ s : ι, b₁.repr (b₂ q) s • b₁ s := (b₁.sum_repr (b₂ q)).symm
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, P, Basis.toMatrix_apply,
      Finset.sum_mul]
    conv_lhs => rw [hp, hq]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [bilinFormDet_def, bilinFormDet_def, hmat, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Basis.det_apply]
  ring

private theorem isInvertible_flip_of_bilinFormDet_ne_zero [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin m) ℝ V) {B : V →L[ℝ] V →L[ℝ] ℝ} (hdet : bilinFormDet b B ≠ 0) :
    B.flip.IsInvertible := by
  have hinj : Function.Injective B.flip := fun v₁ v₂ hv ↦ by
    have hsub : B.flip (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun p q ↦ B (b p) (b q)
    have hMdet : M.det ≠ 0 := by rwa [← bilinFormDet_def]
    have hmul : M.mulVec (fun q ↦ b.repr (v₁ - v₂) q) = 0 := by
      ext p
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
      have hp := congrArg (fun φ : V →L[ℝ] ℝ ↦ φ (b p)) hsub
      simp only [ContinuousLinearMap.flip_apply, zero_apply] at hp
      conv at hp => lhs; rw [← b.sum_repr (v₁ - v₂)]
      simpa [map_sum, map_smul, smul_eq_mul, mul_comm] using hp
    have hrepr := Matrix.eq_zero_of_mulVec_eq_zero hMdet hmul
    exact sub_eq_zero.mp (b.repr.injective (by ext q; simpa using congrFun hrepr q))
  have hdim_eq : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).finrank_eq,
      Subspace.dual_finrank_eq]
  have hbij : Function.Bijective B.flip.toLinearMap :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩
  exact ⟨(LinearEquiv.ofBijective B.flip.toLinearMap hbij).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- `(i, ξ)` is **Blaschke volume-matched** at `x` relative to `vol` if on every `ℝ`-basis `b` of
`V`, `(inducedVolumeForm vol i ξ x b)² = |bilinFormDet b (affineFundamentalForm i ξ x)|`. -/
def IsBlaschkeVolumeMatchedAt (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i ξ : V → E)
    (x : V) : Prop :=
  ∀ b : Module.Basis (Fin m) ℝ V,
    (inducedVolumeForm vol i ξ x b) ^ 2 = |bilinFormDet b (affineFundamentalForm i ξ x)|

/-- Definitional unfolding of `IsBlaschkeVolumeMatchedAt`. -/
theorem isBlaschkeVolumeMatchedAt_def (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i ξ : V → E)
    (x : V) : IsBlaschkeVolumeMatchedAt vol i ξ x = ∀ b : Module.Basis (Fin m) ℝ V,
      (inducedVolumeForm vol i ξ x b) ^ 2 = |bilinFormDet b (affineFundamentalForm i ξ x)| := (rfl)

/-- Characterization of `IsBlaschkeVolumeMatchedAt`. -/
@[simp, grind =]
theorem isBlaschkeVolumeMatchedAt_iff {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))} {i ξ : V → E}
    {x : V} : IsBlaschkeVolumeMatchedAt vol i ξ x ↔ ∀ b : Module.Basis (Fin m) ℝ V,
      (inducedVolumeForm vol i ξ x b) ^ 2 = |bilinFormDet b (affineFundamentalForm i ξ x)| :=
  Iff.rfl

/-- **Single-basis criterion**: if the Blaschke volume-matching identity holds for one `ℝ`-basis
`b` of `V`, then it holds for every `ℝ`-basis of `V`. -/
theorem isBlaschkeVolumeMatchedAt_of_basis {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))}
    {i ξ : V → E} {x : V} (b : Module.Basis (Fin m) ℝ V)
    (hb : (inducedVolumeForm vol i ξ x b) ^ 2 = |bilinFormDet b (affineFundamentalForm i ξ x)|) :
    IsBlaschkeVolumeMatchedAt vol i ξ x := fun b' ↦ by
  let μ := inducedVolumeForm vol i ξ x
  have hμ : μ b' = b.det b' * μ b := by
    conv_lhs => rw [μ.eq_smul_basis_det b]
    simp [mul_comm]
  rw [show (inducedVolumeForm vol i ξ x b') ^ 2 = (b.det b') ^ 2 * (μ b) ^ 2 by rw [hμ]; ring,
    bilinFormDet_basis_change b b', abs_mul, abs_sq, hb]

/-- `(i, ξ)` is a **Blaschke normal** (or **equiaffine normal**) at `x` with respect to `vol` if it
is both equiaffine and Blaschke volume-matched at `x`. -/
def IsBlaschkeNormalAt (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i ξ : V → E) (x : V) : Prop :=
  IsEquiaffineAt i ξ x ∧ IsBlaschkeVolumeMatchedAt vol i ξ x

/-- Definitional unfolding of `IsBlaschkeNormalAt`. -/
theorem isBlaschkeNormalAt_def (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i ξ : V → E) (x : V) :
    IsBlaschkeNormalAt vol i ξ x =
      (IsEquiaffineAt i ξ x ∧ IsBlaschkeVolumeMatchedAt vol i ξ x) := (rfl)

/-- Characterization of `IsBlaschkeNormalAt`. -/
@[simp, grind =]
theorem isBlaschkeNormalAt_iff {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))} {i ξ : V → E} {x : V} :
    IsBlaschkeNormalAt vol i ξ x ↔ IsEquiaffineAt i ξ x ∧ IsBlaschkeVolumeMatchedAt vol i ξ x :=
  Iff.rfl

/-- A Blaschke normal at `x` is equiaffine at `x`. -/
theorem IsBlaschkeNormalAt.isEquiaffineAt {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))}
    {i ξ : V → E} {x : V} (h : IsBlaschkeNormalAt vol i ξ x) : IsEquiaffineAt i ξ x := h.1

/-- A Blaschke normal at `x` is transversal at `x`. -/
theorem IsBlaschkeNormalAt.isTransversalAt {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))}
    {i ξ : V → E} {x : V} (h : IsBlaschkeNormalAt vol i ξ x) : IsTransversalAt i ξ x :=
  h.1.isTransversalAt

/-- A Blaschke normal at `x` is Blaschke volume-matched at `x`. -/
theorem IsBlaschkeNormalAt.isBlaschkeVolumeMatchedAt {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))}
    {i ξ : V → E} {x : V} (h : IsBlaschkeNormalAt vol i ξ x) :
    IsBlaschkeVolumeMatchedAt vol i ξ x := h.2

/-- On any `h_{i,ξ}(x)`-orthonormal basis `e` of `V`, a Blaschke normal satisfies
`|inducedVolumeForm vol i ξ x e| = 1`. -/
theorem abs_inducedVolumeForm_eq_one_of_isBlaschkeNormalAt
    {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))} {i ξ : V → E} {x : V}
    (h : IsBlaschkeNormalAt vol i ξ x) (e : Module.Basis (Fin m) ℝ V)
    (horth : ∀ j k : Fin m, affineFundamentalForm i ξ x (e j) (e k) = if j = k then 1 else 0) :
    |inducedVolumeForm vol i ξ x e| = 1 := by
  have hm := h.isBlaschkeVolumeMatchedAt e
  have hdet : bilinFormDet e (affineFundamentalForm i ξ x) = 1 := by
    rw [bilinFormDet_def, show (Matrix.of fun j k ↦ affineFundamentalForm i ξ x (e j) (e k)) = 1 by
      ext j k; simp [horth, Matrix.one_apply]]
    exact Matrix.det_one
  rw [hdet, abs_one, ← sq_abs] at hm
  nlinarith [abs_nonneg (inducedVolumeForm vol i ξ x e)]

variable [FiniteDimensional ℝ V]

private theorem isTransversalAt_add_fderiv {i ξ : V → E} {Z : V → V} {x : V}
    (ht : IsTransversalAt i ξ x) :
    IsTransversalAt i (fun y ↦ ξ y + fderiv ℝ i y (Z y)) x := by
  refine isTransversalAt_iff.mpr ⟨ht.injective_fderiv, fun h0 ↦ ?_,
    isCompl_iff.mpr ⟨Submodule.disjoint_def.mpr ?_,
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun z ↦ ?_)⟩⟩
  · exact ht.notMem_range ⟨-Z x, by
      change fderiv ℝ i x (-Z x) = ξ x
      rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h0).symm⟩
  · rintro _ ⟨v, rfl⟩ hspan
    rcases Submodule.mem_span_singleton.mp hspan with ⟨c, hc⟩
    have hmem : c • ξ x ∈ (⊥ : Submodule ℝ E) := by
      rw [← ht.disjoint.eq_bot]
      refine ⟨⟨v - c • Z x, ?_⟩, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩
      change fderiv ℝ i x (v - c • Z x) = c • ξ x
      rw [map_sub, map_smul]; exact sub_eq_of_eq_add (by simpa [smul_add, add_comm] using hc.symm)
    have hc0 : c = 0 := (smul_eq_zero.mp ((Submodule.mem_bot ℝ).mp hmem)).resolve_right ht.ne_zero
    simp [← hc, hc0]
  · refine Submodule.mem_sup.mpr ⟨fderiv ℝ i x (tangentialProj i ξ x z -
        conormalForm i ξ x z • Z x), ⟨_, rfl⟩,
      conormalForm i ξ x z • (ξ x + fderiv ℝ i x (Z x)),
      Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, ?_⟩
    rw [map_sub, map_smul, smul_add]; abel_nf
    exact ht.fderiv_tangentialProj_add_conormalForm_smul z

private theorem conormal_and_fundamental_add_fderiv {i ξ : V → E} {Z : V → V} {x : V}
    (ht : IsTransversalAt i ξ x) :
    conormalForm i (fun y ↦ ξ y + fderiv ℝ i y (Z y)) x = conormalForm i ξ x ∧
      affineFundamentalForm i (fun y ↦ ξ y + fderiv ℝ i y (Z y)) x =
        affineFundamentalForm i ξ x := by
  have ht' := isTransversalAt_add_fderiv ht (Z := Z)
  have hpair := ht'.eq_tangentialProj_and_conormalForm_of_decomp
    (τ' := tangentialProj i ξ x - (conormalForm i ξ x).smulRight (Z x))
    (ν' := conormalForm i ξ x) fun z ↦ by
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, map_sub, map_smul, smul_add]
      abel_nf; exact ht.fderiv_tangentialProj_add_conormalForm_smul z
  exact ⟨hpair.2.symm, ContinuousLinearMap.ext fun v ↦
    ContinuousLinearMap.ext fun w ↦ by simp [affineFundamentalForm_apply, hpair.2.symm]⟩

private theorem transversalOneForm_add_fderiv {i ξ : V → E} {Z : V → V} {x : V}
    (ht : IsTransversalAt i ξ x) (hi : ContDiffAt ℝ 2 i x)
    (hξ : DifferentiableAt ℝ ξ x) (hZ : DifferentiableAt ℝ Z x) (u : V) :
    transversalOneForm i (fun y ↦ ξ y + fderiv ℝ i y (Z y)) x u =
      transversalOneForm i ξ x u + affineFundamentalForm i ξ x u (Z x) := by
  have hdZ : DifferentiableAt ℝ (fun y ↦ fderiv ℝ i y (Z y)) x :=
    (hi.hasFDerivAt_fderiv le_rfl).differentiableAt.clm_apply hZ
  rw [transversalOneForm_apply, (conormal_and_fundamental_add_fderiv ht).1,
    (hξ.hasFDerivAt.fun_add hdZ.hasFDerivAt).fderiv, add_apply, map_add,
    ht.fderiv_fderiv_vectorField_eq hi hZ u, map_add, map_smul,
    ht.conormalForm_fderiv, ht.conormalForm_normal, smul_eq_mul, mul_one, zero_add,
    ← transversalOneForm_apply]

/-- **Basis-independent Blaschke scale factor**
`φ_{\mathrm{Bl}}(x) = (|det_b h_{i,ξ₀}(x)| / (θ_{vol}^{i,ξ₀}(x)(b))²)^{1 / (m + 2)}` when
`dim_ℝ V = m` (`0` otherwise). -/
def blaschkeScale (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i ξ₀ : V → E) (x : V) : ℝ :=
  if h : Module.finrank ℝ V = m then
    let b := (Module.finBasis ℝ V).reindex (finCongr h)
    (|bilinFormDet b (affineFundamentalForm i ξ₀ x)| /
      (inducedVolumeForm vol i ξ₀ x b) ^ 2) ^ ((1 : ℝ) / ((m : ℝ) + 2))
  else 0

/-- Definitional unfolding of `blaschkeScale`. -/
theorem blaschkeScale_def (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i ξ₀ : V → E) (x : V) :
    blaschkeScale vol i ξ₀ x =
      if h : Module.finrank ℝ V = m then
        let b := (Module.finBasis ℝ V).reindex (finCongr h)
        (|bilinFormDet b (affineFundamentalForm i ξ₀ x)| /
          (inducedVolumeForm vol i ξ₀ x b) ^ 2) ^ ((1 : ℝ) / ((m : ℝ) + 2))
      else 0 := (rfl)

/-- Evaluation of `blaschkeScale` in any `ℝ`-basis `b : Module.Basis (Fin m) ℝ V`. -/
theorem blaschkeScale_eq_of_basis (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i ξ₀ : V → E) (x : V)
    (b : Module.Basis (Fin m) ℝ V) :
    blaschkeScale vol i ξ₀ x =
      (|bilinFormDet b (affineFundamentalForm i ξ₀ x)| /
        (inducedVolumeForm vol i ξ₀ x b) ^ 2) ^ ((1 : ℝ) / ((m : ℝ) + 2)) := by
  have hdim : Module.finrank ℝ V = m := by simpa using Module.finrank_eq_card_basis b
  let b₀ := (Module.finBasis ℝ V).reindex (finCongr hdim)
  have hdet_ne : (b₀.det b) ^ 2 ≠ 0 :=
    pow_ne_zero 2 ((b₀.det.map_basis_ne_zero_iff b).mpr b₀.det_ne_zero)
  let μ := inducedVolumeForm vol i ξ₀ x
  have hμ : (μ b) ^ 2 = (b₀.det b) ^ 2 * (μ b₀) ^ 2 := by
    have h1 : μ b = b₀.det b * μ b₀ := by
      conv_lhs => rw [μ.eq_smul_basis_det b₀]
      simp [mul_comm]
    rw [h1]; ring
  simp only [blaschkeScale_def, hdim, ↓reduceDIte]
  congr 1
  rw [bilinFormDet_basis_change b₀ b, abs_mul, abs_sq, hμ, mul_div_mul_left _ _ hdet_ne]

/-- Positivity of `blaschkeScale` at a transversal nondegenerate point with `vol ≠ 0`. -/
theorem blaschkeScale_pos {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))} (hvol : vol ≠ 0)
    {i ξ₀ : V → E} {x : V} (b : Module.Basis (Fin m) ℝ V)
    (ht : IsTransversalAt i ξ₀ x) (hdet : bilinFormDet b (affineFundamentalForm i ξ₀ x) ≠ 0) :
    0 < blaschkeScale vol i ξ₀ x := by
  rw [blaschkeScale_eq_of_basis vol i ξ₀ x b]
  exact Real.rpow_pos_of_pos
    (div_pos (abs_pos.mpr hdet) (sq_pos_of_ne_zero (inducedVolumeForm_basis_ne_zero hvol ht b))) _

/-- **Constructive Blaschke (equiaffine) normal field** co-oriented with a reference transversal
normal `ξ₀`: rescales `ξ₀` by `blaschkeScale vol i ξ₀` and subtracts the unique tangent shift
solving `h₁(·, Z) = θ₁`. -/
def blaschkeNormal (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i ξ₀ : V → E) (x : V) : E :=
  let ξ₁ : V → E := fun y ↦ blaschkeScale vol i ξ₀ y • ξ₀ y
  ξ₁ x - fderiv ℝ i x ((affineFundamentalForm i ξ₁ x).flip.inverse (transversalOneForm i ξ₁ x))

/-- Definitional unfolding of `blaschkeNormal`. -/
theorem blaschkeNormal_def (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i ξ₀ : V → E) (x : V) :
    blaschkeNormal vol i ξ₀ x = let ξ₁ : V → E := fun y ↦ blaschkeScale vol i ξ₀ y • ξ₀ y
      ξ₁ x - fderiv ℝ i x ((affineFundamentalForm i ξ₁ x).flip.inverse
        (transversalOneForm i ξ₁ x)) := (rfl)

/-- Pointwise evaluation formula for `blaschkeNormal`. -/
@[simp, grind =]
theorem blaschkeNormal_apply (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i ξ₀ : V → E) (x : V) :
    blaschkeNormal vol i ξ₀ x =
      blaschkeScale vol i ξ₀ x • ξ₀ x -
        fderiv ℝ i x
          ((affineFundamentalForm i (fun y ↦ blaschkeScale vol i ξ₀ y • ξ₀ y) x).flip.inverse
            (transversalOneForm i (fun y ↦ blaschkeScale vol i ξ₀ y • ξ₀ y) x)) := (rfl)

private theorem contDiffAt_conormal_and_tangential {k : ℕ∞ω} {i ξ₀ : V → E} {x : V}
    (ht : IsTransversalAt i ξ₀ x) (hi : ContDiffAt ℝ (k + 1) i x) (hξ₀ : ContDiffAt ℝ k ξ₀ x) :
    (∀ᶠ y in 𝓝 x, IsTransversalAt i ξ₀ y) ∧
      ContDiffAt ℝ k (tangentialProj i ξ₀) x ∧ ContDiffAt ℝ k (conormalForm i ξ₀) x := by
  obtain ⟨_, _⟩ := finiteDimensional_and_finrank_of_transversal rfl ht
  let S : V → (V × ℝ) →L[ℝ] E := fun y ↦
    (fderiv ℝ i y).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (ξ₀ y))
  have hS_cd : ContDiffAt ℝ k S x := by
    have hsmul : ContDiffAt ℝ k (fun y ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (ξ₀ y)) x :=
      (ContinuousLinearMap.smulRightL ℝ ℝ E
        (ContinuousLinearMap.id ℝ ℝ)).contDiff.contDiffAt.comp x hξ₀
    exact ((ContinuousLinearMap.coprodEquivL ℝ :
      ((V →L[ℝ] E) × (ℝ →L[ℝ] E)) ≃L[ℝ] ((V × ℝ) →L[ℝ] E)).contDiff.contDiffAt.comp x
        ((hi.fderiv_right le_rfl).prodMk hsmul)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl)
  have hSx_inv : (S x).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (S x).toLinearMap (bijective_splitting_of_transversal ht)
      ).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩
  have hSinv_cd : ContDiffAt ℝ k (fun y ↦ (S y).inverse) x := hS_cd.clm_inverse hSx_inv
  have hev_inv : ∀ᶠ y in 𝓝 x, (S y).IsInvertible :=
    hSx_inv.eventually_of_tendsto_inverse hSinv_cd.continuousAt
  have hev_tr : ∀ᶠ y in 𝓝 x, IsTransversalAt i ξ₀ y := by
    filter_upwards [hev_inv] with y ⟨e, he⟩
    have hbij : Function.Bijective (S y) := he ▸ e.bijective
    refine isTransversalAt_iff.mpr ⟨fun u v huv ↦
        (Prod.ext_iff.mp (hbij.1 (show S y (u, 0) = S y (v, 0) by simp [S, huv]))).1,
      fun h0 ↦ one_ne_zero
        (Prod.ext_iff.mp (hbij.1 (show S y (0, 1) = S y (0, 0) by simp [S, h0]))).2,
      isCompl_iff.mpr ⟨Submodule.disjoint_def.mpr ?_,
        codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun z ↦ ?_)⟩⟩
    · rintro _ ⟨v, rfl⟩ hsp
      rcases Submodule.mem_span_singleton.mp hsp with ⟨c, hc⟩
      have hSc : S y (v, -c) = S y (0, 0) := by
        change fderiv ℝ i y v + (-c) • ξ₀ y = fderiv ℝ i y 0 + (0 : ℝ) • ξ₀ y
        rw [neg_smul, map_zero, zero_smul, add_zero]
        exact add_neg_eq_zero.mpr hc.symm
      have hv0 : v = 0 := (Prod.ext_iff.mp (hbij.1 hSc)).1
      simp [hv0]
    · obtain ⟨⟨v, c⟩, rfl⟩ := hbij.2 z
      exact Submodule.mem_sup.mpr ⟨fderiv ℝ i y v, ⟨v, rfl⟩, c • ξ₀ y,
        Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, rfl⟩
  exact ⟨hev_tr,
    ((contDiffAt_const (c := ContinuousLinearMap.fst ℝ V ℝ)).clm_comp
      hSinv_cd).congr_of_eventuallyEq (hev_tr.and hev_inv |>.mono fun y ⟨hy, hyi⟩ ↦
        ContinuousLinearMap.ext fun z ↦
          hy.tangentialProj_eq_of_decomp (v := ((S y).inverse z).1) (c := ((S y).inverse z).2)
            (hyi.self_apply_inverse z)),
    ((contDiffAt_const (c := ContinuousLinearMap.snd ℝ V ℝ)).clm_comp
      hSinv_cd).congr_of_eventuallyEq (hev_tr.and hev_inv |>.mono fun y ⟨hy, hyi⟩ ↦
        ContinuousLinearMap.ext fun z ↦
          hy.conormalForm_eq_of_decomp (v := ((S y).inverse z).1) (c := ((S y).inverse z).2)
            (hyi.self_apply_inverse z))⟩

private theorem contDiffAt_fundamental_and_oneForm {k : ℕ∞ω} {i ξ : V → E} {x : V}
    (ht : IsTransversalAt i ξ x) (hi : ContDiffAt ℝ (k + 2) i x) :
    (ContDiffAt ℝ k ξ x → ContDiffAt ℝ k (affineFundamentalForm i ξ) x) ∧
      (ContDiffAt ℝ (k + 1) ξ x → ContDiffAt ℝ k (transversalOneForm i ξ) x) := by
  have hk2 : (k + 1) + 1 ≤ k + 2 := by rw [add_assoc]; gcongr; norm_num
  have hi1 : ContDiffAt ℝ (k + 1) i x := hi.of_le (le_self_add.trans hk2)
  refine ⟨fun hξ ↦ ?_, fun hξ1 ↦ ?_⟩
  · obtain ⟨_, _, hν_cd⟩ := contDiffAt_conormal_and_tangential ht hi1 hξ
    have hDi2 : ContDiffAt ℝ k (fderiv ℝ (fderiv ℝ i)) x :=
      (hi.fderiv_right hk2).fderiv_right le_rfl
    exact (((ContinuousLinearMap.compL ℝ V E ℝ).contDiff.contDiffAt.comp x hν_cd).clm_comp
      hDi2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ affineFundamentalForm_def i ξ y)
  · obtain ⟨_, _, hν_cd⟩ := contDiffAt_conormal_and_tangential ht hi1 (hξ1.of_le le_self_add)
    exact (hν_cd.clm_comp (hξ1.fderiv_right le_rfl)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ transversalOneForm_def i ξ y)

private theorem contDiffAt_blaschkeScale {k : ℕ∞ω} {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))}
    (hvol : vol ≠ 0) {i ξ₀ : V → E} {x : V} (b : Module.Basis (Fin m) ℝ V)
    (ht : IsTransversalAt i ξ₀ x) (hdet : bilinFormDet b (affineFundamentalForm i ξ₀ x) ≠ 0)
    (hi : ContDiffAt ℝ (k + 2) i x) (hξ₀ : ContDiffAt ℝ k ξ₀ x) :
    ContDiffAt ℝ k (blaschkeScale vol i ξ₀) x := by
  have hdim : Module.finrank ℝ V = m := by simpa using Module.finrank_eq_card_basis b
  obtain ⟨_, hdimE⟩ := finiteDimensional_and_finrank_of_transversal hdim ht
  have hh_cd : ContDiffAt ℝ k (affineFundamentalForm i ξ₀) x :=
    (contDiffAt_fundamental_and_oneForm ht hi).1 hξ₀
  have hdet_cd : ContDiffAt ℝ k (fun y ↦ bilinFormDet b (affineFundamentalForm i ξ₀ y)) x := by
    have heq : (fun y ↦ bilinFormDet b (affineFundamentalForm i ξ₀ y)) = fun y ↦
        ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
          ∏ p : Fin m, affineFundamentalForm i ξ₀ y (b (σ p)) (b p) :=
      funext fun y ↦ by rw [bilinFormDet_def, Matrix.det_apply']; simp
    rw [heq]
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun p _ ↦
      (hh_cd.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  have habs_cd : ContDiffAt ℝ k (fun y ↦ |bilinFormDet b (affineFundamentalForm i ξ₀ y)|) x := by
    by_cases hpos : 0 < bilinFormDet b (affineFundamentalForm i ξ₀ x)
    · exact hdet_cd.congr_of_eventuallyEq
        ((hdet_cd.continuousAt.eventually (lt_mem_nhds hpos)).mono fun y hy ↦ abs_of_pos hy)
    · have hneg : bilinFormDet b (affineFundamentalForm i ξ₀ x) < 0 :=
        lt_of_le_of_ne (not_lt.mp hpos) hdet
      exact hdet_cd.neg.congr_of_eventuallyEq
        ((hdet_cd.continuousAt.eventually (gt_mem_nhds hneg)).mono fun y hy ↦ abs_of_neg hy)
  let volL := toContinuousAlternating hdimE vol
  have hi1 : ContDiffAt ℝ (k + 1) i x :=
    hi.of_le (by change k + 1 ≤ k + (1 + 1); rw [← add_assoc]; exact le_self_add)
  have hvol_cd : ContDiffAt ℝ k (fun y ↦ inducedVolumeForm vol i ξ₀ y b) x := by
    have heq : (fun y ↦ inducedVolumeForm vol i ξ₀ y b) =
        fun y ↦ volL.toContinuousMultilinearMap (Fin.cons (ξ₀ y) (fun l ↦ fderiv ℝ i y (b l))) :=
      funext fun y ↦ (coe_toContinuousAlternating hdimE vol _).symm
    rw [heq]
    refine volL.toContinuousMultilinearMap.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr fun j ↦ ?_)
    cases j using Fin.cases with
    | zero => exact hξ₀
    | succ l => exact (hi1.fderiv_right le_rfl).clm_apply contDiffAt_const
  have hvol_ne : (inducedVolumeForm vol i ξ₀ x b) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (inducedVolumeForm_basis_ne_zero hvol ht b)
  have hquot_cd : ContDiffAt ℝ k
      (fun y ↦ |bilinFormDet b (affineFundamentalForm i ξ₀ y)| /
        (inducedVolumeForm vol i ξ₀ y b) ^ 2) x :=
    habs_cd.div (hvol_cd.pow 2) hvol_ne
  have hquot_ne : |bilinFormDet b (affineFundamentalForm i ξ₀ x)| /
      (inducedVolumeForm vol i ξ₀ x b) ^ 2 ≠ 0 := div_ne_zero (abs_ne_zero.mpr hdet) hvol_ne
  exact (hquot_cd.rpow_const_of_ne (p := (1 : ℝ) / ((m : ℝ) + 2)) hquot_ne).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ blaschkeScale_eq_of_basis vol i ξ₀ y b)

/-- **Smoothness of `blaschkeNormal`**: if `i` is `C^{k+3}` at `x` and `ξ₀` is `C^{k+1}` at `x`
(including `k = ∞` where `∞ + 3 = ∞`), then `blaschkeNormal vol i ξ₀` is `C^k` at `x`. -/
theorem contDiffAt_blaschkeNormal (k : ℕ∞ω) {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))}
    (hvol : vol ≠ 0) {i ξ₀ : V → E} {x : V} (b : Module.Basis (Fin m) ℝ V)
    (ht : IsTransversalAt i ξ₀ x) (hdet : bilinFormDet b (affineFundamentalForm i ξ₀ x) ≠ 0)
    (hi : ContDiffAt ℝ (k + 3) i x) (hξ₀ : ContDiffAt ℝ (k + 1) ξ₀ x) :
    ContDiffAt ℝ k (blaschkeNormal vol i ξ₀) x := by
  have hi_k12 : ContDiffAt ℝ ((k + 1) + 2) i x := by
    simpa only [add_assoc, show (1 : ℕ∞ω) + 2 = 3 by norm_num] using hi
  have hφ_cd : ContDiffAt ℝ (k + 1) (blaschkeScale vol i ξ₀) x :=
    contDiffAt_blaschkeScale hvol b ht hdet hi_k12 hξ₀
  let ξ₁ : V → E := fun y ↦ blaschkeScale vol i ξ₀ y • ξ₀ y
  have hξ₁_cd : ContDiffAt ℝ (k + 1) ξ₁ x := hφ_cd.smul hξ₀
  have hφ_pos : 0 < blaschkeScale vol i ξ₀ x := blaschkeScale_pos hvol b ht hdet
  have ht₁ : IsTransversalAt i ξ₁ x := ht.smul_normal hφ_pos.ne'
  have hi_k2 : ContDiffAt ℝ (k + 2) i x := hi_k12.of_le (by gcongr; exact le_self_add)
  have hi_k1 : ContDiffAt ℝ (k + 1) i x := hi_k2.of_le (by
    change k + 1 ≤ k + (1 + 1); rw [← add_assoc]; exact le_self_add)
  have hfo := contDiffAt_fundamental_and_oneForm ht₁ hi_k2
  have hflip_cd : ContDiffAt ℝ k (fun y ↦ (affineFundamentalForm i ξ₁ y).flip) x :=
    (ContinuousLinearMap.flipₗᵢ (𝕜 := ℝ) (E := V) (Fₗ := V) (Gₗ := ℝ)
      ).toContinuousLinearEquiv.contDiff.contDiffAt.comp x (hfo.1 (hξ₁_cd.of_le le_self_add))
  have hdet₁ : bilinFormDet b (affineFundamentalForm i ξ₁ x) ≠ 0 := by
    rw [affineFundamentalForm_smul_normal ht hφ_pos.ne', bilinFormDet_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hφ_pos.ne')) hdet
  have hZ_cd : ContDiffAt ℝ k
      (fun y ↦ (affineFundamentalForm i ξ₁ y).flip.inverse (transversalOneForm i ξ₁ y)) x :=
    (hflip_cd.clm_inverse (isInvertible_flip_of_bilinFormDet_ne_zero b hdet₁)).clm_apply
      (hfo.2 hξ₁_cd)
  exact (hξ₁_cd.of_le le_self_add).sub ((hi_k1.fderiv_right le_rfl).clm_apply hZ_cd)

/-- **Constructive existence of the Blaschke normal**: when `i` is `C⁴` at `x` and `ξ₀` is `C²` at
`x` (`IsTransversalAt i ξ₀ x`, nondegenerate `h_{i,ξ₀}(x)`), `blaschkeNormal vol i ξ₀` is a Blaschke
normal at `x` co-oriented with `ξ₀`. -/
theorem isBlaschkeNormalAt_blaschkeNormal {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))}
    (hvol : vol ≠ 0) {i ξ₀ : V → E} {x : V} (b : Module.Basis (Fin m) ℝ V)
    (ht : IsTransversalAt i ξ₀ x) (hdet : bilinFormDet b (affineFundamentalForm i ξ₀ x) ≠ 0)
    (hi : ContDiffAt ℝ 4 i x) (hξ₀ : ContDiffAt ℝ 2 ξ₀ x) :
    IsBlaschkeNormalAt vol i (blaschkeNormal vol i ξ₀) x ∧
      0 < conormalForm i ξ₀ x (blaschkeNormal vol i ξ₀ x) := by
  have hdim : Module.finrank ℝ V = m := by simpa using Module.finrank_eq_card_basis b
  let φ := blaschkeScale vol i ξ₀
  let ξ₁ : V → E := fun y ↦ φ y • ξ₀ y
  let Z : V → V := fun y ↦
    -((affineFundamentalForm i ξ₁ y).flip.inverse (transversalOneForm i ξ₁ y))
  have hΞ_eq : blaschkeNormal vol i ξ₀ = fun y ↦ ξ₁ y + fderiv ℝ i y (Z y) := by
    ext y; simp [blaschkeNormal_apply, ξ₁, φ, Z, sub_eq_add_neg]
  have hφ_pos : 0 < φ x := blaschkeScale_pos hvol b ht hdet
  have hξ₁_cd : ContDiffAt ℝ 2 ξ₁ x :=
    (contDiffAt_blaschkeScale (k := 2) hvol b ht hdet (by norm_num; exact hi) hξ₀).smul hξ₀
  have ht₁ : IsTransversalAt i ξ₁ x := ht.smul_normal hφ_pos.ne'
  have hdet₁ : bilinFormDet b (affineFundamentalForm i ξ₁ x) ≠ 0 := by
    rw [affineFundamentalForm_smul_normal ht hφ_pos.ne', bilinFormDet_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hφ_pos.ne')) hdet
  have hinv₁ := isInvertible_flip_of_bilinFormDet_ne_zero b hdet₁
  have hfo := contDiffAt_fundamental_and_oneForm (k := 1) ht₁ (hi.of_le (by norm_num))
  have hZ_diff : DifferentiableAt ℝ Z x := by
    have hflip_cd : ContDiffAt ℝ 1 (fun y ↦ (affineFundamentalForm i ξ₁ y).flip) x :=
      (ContinuousLinearMap.flipₗᵢ (𝕜 := ℝ) (E := V) (Fₗ := V) (Gₗ := ℝ)
        ).toContinuousLinearEquiv.contDiff.contDiffAt.comp x (hfo.1 (hξ₁_cd.of_le (by norm_num)))
    exact ((hflip_cd.clm_inverse hinv₁).clm_apply
      (hfo.2 (by norm_num; exact hξ₁_cd))).neg.differentiableAt one_ne_zero
  have hθ0 : transversalOneForm i (blaschkeNormal vol i ξ₀) x = 0 := by
    rw [hΞ_eq]; ext u
    rw [transversalOneForm_add_fderiv ht₁ (hi.of_le (by norm_num))
      (hξ₁_cd.differentiableAt (by norm_num)) hZ_diff u]
    have hZ_app : affineFundamentalForm i ξ₁ x u (Z x) = -transversalOneForm i ξ₁ x u := by
      change (affineFundamentalForm i ξ₁ x).flip (Z x) u = _
      simp only [Z, map_neg, neg_apply]; rw [hinv₁.self_apply_inverse]
    rw [hZ_app, add_neg_cancel, zero_apply]
  have hvm : IsBlaschkeVolumeMatchedAt vol i (blaschkeNormal vol i ξ₀) x := by
    refine isBlaschkeVolumeMatchedAt_of_basis b ?_
    rw [hΞ_eq, (conormal_and_fundamental_add_fderiv ht₁ (Z := Z)).2,
      show (fun y ↦ ξ₁ y + fderiv ℝ i y (Z y)) = fun y ↦ φ y • ξ₀ y + fderiv ℝ i y (Z y) from rfl,
      inducedVolumeForm_smul_add_fderiv hdim vol i ξ₀ φ Z x, smul_apply, smul_eq_mul,
      affineFundamentalForm_smul_normal ht hφ_pos.ne', bilinFormDet_smul, hdim,
      abs_mul, abs_pow, abs_inv, abs_of_pos hφ_pos]
    set V₀ := (inducedVolumeForm vol i ξ₀ x b) ^ 2
    set D₀ := |bilinFormDet b (affineFundamentalForm i ξ₀ x)|
    have hV₀ : 0 < V₀ := sq_pos_of_ne_zero (inducedVolumeForm_basis_ne_zero hvol ht b)
    have hD₀ : 0 < D₀ := abs_pos.mpr hdet
    have hφ_pow : (φ x) ^ (m + 2) = D₀ / V₀ := by
      rw [show φ x = (D₀ / V₀) ^ ((1 : ℝ) / ((m : ℝ) + 2)) from
          blaschkeScale_eq_of_basis vol i ξ₀ x b,
        ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hD₀.le hV₀.le),
        Nat.cast_add, Nat.cast_ofNat, one_div_mul_cancel (by positivity), Real.rpow_one]
    have h1 : (φ x * inducedVolumeForm vol i ξ₀ x b) ^ 2 = (φ x) ^ 2 * V₀ := by ring
    rw [h1, inv_pow, inv_mul_eq_div, eq_div_iff (pow_pos hφ_pos m).ne']
    calc (φ x) ^ 2 * V₀ * (φ x) ^ m
        = (φ x) ^ (m + 2) * V₀ := by ring
      _ = D₀ := by rw [hφ_pow, div_mul_cancel₀ _ hV₀.ne']
  have hcon : conormalForm i ξ₀ x (blaschkeNormal vol i ξ₀ x) = φ x := by
    rw [blaschkeNormal_apply, map_sub, map_smul, ht.conormalForm_normal, smul_eq_mul, mul_one,
      ht.conormalForm_fderiv, sub_zero]
  exact ⟨⟨isEquiaffineAt_iff.mpr ⟨hΞ_eq ▸ isTransversalAt_add_fderiv ht₁, hθ0⟩, hvm⟩,
    hcon ▸ hφ_pos⟩

/-- **Local uniqueness of the Blaschke normal up to sign**: any two normal fields (`C¹` and
differentiable at `x`) that are Blaschke normals on a neighborhood of `x` (with nondegenerate
`h_{i,ξ₁}(x)`) satisfy `ξ₂ x = ξ₁ x` or `ξ₂ x = -ξ₁ x`. -/
theorem eq_or_eq_neg_of_eventually_isBlaschkeNormalAt {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))}
    (hvol : vol ≠ 0) {i ξ₁ ξ₂ : V → E} {x : V} (b : Module.Basis (Fin m) ℝ V)
    (h₁ : ∀ᶠ y in 𝓝 x, IsBlaschkeNormalAt vol i ξ₁ y)
    (h₂ : ∀ᶠ y in 𝓝 x, IsBlaschkeNormalAt vol i ξ₂ y)
    (hdet : bilinFormDet b (affineFundamentalForm i ξ₁ x) ≠ 0)
    (hi : ContDiffAt ℝ 2 i x) (hξ₁ : ContDiffAt ℝ 1 ξ₁ x) (hξ₂ : DifferentiableAt ℝ ξ₂ x) :
    ξ₂ x = ξ₁ x ∨ ξ₂ x = -ξ₁ x := by
  have hdim : Module.finrank ℝ V = m := by simpa using Module.finrank_eq_card_basis b
  have hx₁ := h₁.self_of_nhds
  let φ : V → ℝ := fun y ↦ conormalForm i ξ₁ y (ξ₂ y)
  let Z : V → V := fun y ↦ tangentialProj i ξ₁ y (ξ₂ y)
  obtain ⟨_, hτ_cd, hν_cd⟩ :=
    contDiffAt_conormal_and_tangential (k := 1) hx₁.isTransversalAt hi hξ₁
  have hφ_diff : DifferentiableAt ℝ φ x := (hν_cd.differentiableAt one_ne_zero).clm_apply hξ₂
  have hZ_diff : DifferentiableAt ℝ Z x := (hτ_cd.differentiableAt one_ne_zero).clm_apply hξ₂
  have hev_eq : ξ₂ =ᶠ[𝓝 x] fun y ↦ φ y • ξ₁ y + fderiv ℝ i y (Z y) := by
    filter_upwards [h₁] with y hy
    rw [add_comm]
    exact (hy.isTransversalAt.fderiv_tangentialProj_add_conormalForm_smul (ξ₂ y)).symm
  have hev_abs : ∀ᶠ y in 𝓝 x, |φ y| = 1 := by
    filter_upwards [h₁, h₂] with y hy₁ hy₂
    have hdecomp : ξ₂ y = φ y • ξ₁ y + fderiv ℝ i y (Z y) := by
      rw [add_comm]
      exact (hy₁.isTransversalAt.fderiv_tangentialProj_add_conormalForm_smul (ξ₂ y)).symm
    have hφ_ne : φ y ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, zero_add] at hdecomp
      exact hy₂.isTransversalAt.notMem_range ⟨Z y, hdecomp.symm⟩
    have hm₂ := hy₂.isBlaschkeVolumeMatchedAt b
    have hvol₂ : inducedVolumeForm vol i ξ₂ y b = φ y * inducedVolumeForm vol i ξ₁ y b := by
      have hvol_eq := congrArg (fun g : AlternatingMap ℝ V ℝ (Fin m) ↦ g b)
        (inducedVolumeForm_smul_add_fderiv hdim vol i ξ₁ φ Z y)
      exact (show inducedVolumeForm vol i ξ₂ y b =
        inducedVolumeForm vol i (fun w ↦ φ w • ξ₁ w + fderiv ℝ i w (Z w)) y b by
          simp only [inducedVolumeForm_apply, hdecomp]).trans hvol_eq
    have hh₂ : affineFundamentalForm i ξ₂ y = (φ y)⁻¹ • affineFundamentalForm i ξ₁ y := by
      let ξw : V → E := fun w ↦ φ w • ξ₁ w + fderiv ℝ i w (Z w)
      have hc2 : conormalForm i ξ₂ y = conormalForm i ξw y := by
        have htr' : IsTransversalAt i ξw y :=
          isTransversalAt_add_fderiv (hy₁.isTransversalAt.smul_normal hφ_ne)
        exact (hy₂.isTransversalAt.eq_tangentialProj_and_conormalForm_of_decomp
          (τ' := tangentialProj i ξw y) (ν' := conormalForm i ξw y) fun z ↦ by
            simpa only [ξw, ← hdecomp] using
              htr'.fderiv_tangentialProj_add_conormalForm_smul z).2.symm
      have hh_eq : affineFundamentalForm i ξ₂ y = affineFundamentalForm i ξw y := by
        ext u v; simp [affineFundamentalForm_apply, hc2]
      rw [hh_eq, (conormal_and_fundamental_add_fderiv (hy₁.isTransversalAt.smul_normal hφ_ne)).2,
        affineFundamentalForm_smul_normal hy₁.isTransversalAt hφ_ne]
    rw [hvol₂, hh₂, bilinFormDet_smul, hdim, abs_mul, abs_pow, abs_inv,
      ← hy₁.isBlaschkeVolumeMatchedAt b, mul_pow, ← sq_abs] at hm₂
    have hV_pos : 0 < (inducedVolumeForm vol i ξ₁ y b) ^ 2 :=
      sq_pos_of_ne_zero (inducedVolumeForm_basis_ne_zero hvol hy₁.isTransversalAt b)
    have h2 : |φ y| ^ 2 = |φ y|⁻¹ ^ m := mul_right_cancel₀ hV_pos.ne' hm₂
    have hpow : |φ y| ^ (m + 2) = 1 := by
      calc |φ y| ^ (m + 2) = |φ y| ^ 2 * |φ y| ^ m := by ring
        _ = |φ y|⁻¹ ^ m * |φ y| ^ m := by rw [h2]
        _ = (|φ y|⁻¹ * |φ y|) ^ m := (mul_pow _ _ _).symm
        _ = 1 := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr hφ_ne), one_pow]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by positivity)).mp hpow
  have hφx_abs : |φ x| = 1 := hev_abs.self_of_nhds
  have hφ_const : φ =ᶠ[𝓝 x] fun _ ↦ φ x := by
    rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp hφx_abs with hφ1 | hφn1
    · have hev_pos := hφ_diff.continuousAt.eventually (lt_mem_nhds (by linarith : 0 < φ x))
      filter_upwards [hev_abs, hev_pos] with y hy hypos
      rw [hφ1, ← abs_of_pos hypos, hy]
    · have hev_neg := hφ_diff.continuousAt.eventually (gt_mem_nhds (by linarith : φ x < 0))
      filter_upwards [hev_abs, hev_neg] with y hy hyneg
      rw [hφn1, ← neg_eq_iff_eq_neg.mpr (abs_of_neg hyneg), hy]
  have hdφ0 : fderiv ℝ φ x = 0 := hφ_const.fderiv_eq.trans (fderiv_const_apply (φ x))
  have hφx_ne : φ x ≠ 0 := fun h0 ↦ by simp [h0] at hφx_abs
  have hθ₂ := h₂.self_of_nhds.isEquiaffineAt.transversalOneForm_eq_zero
  have hZ0 : Z x = 0 := by
    let ξ₁' : V → E := fun y ↦ φ y • ξ₁ y
    have ht₁' : IsTransversalAt i ξ₁' x := hx₁.isTransversalAt.smul_normal hφx_ne
    have hξ₁'_diff : DifferentiableAt ℝ ξ₁' x :=
      hφ_diff.smul (hξ₁.differentiableAt one_ne_zero)
    have hθ_eq : transversalOneForm i ξ₂ x =
        transversalOneForm i (fun y ↦ ξ₁' y + fderiv ℝ i y (Z y)) x := by
      have htr' : IsTransversalAt i (fun y ↦ ξ₁' y + fderiv ℝ i y (Z y)) x :=
        isTransversalAt_add_fderiv ht₁'
      have hc_eq : conormalForm i ξ₂ x = conormalForm i (fun y ↦ ξ₁' y + fderiv ℝ i y (Z y)) x :=
        (h₂.self_of_nhds.isTransversalAt.eq_tangentialProj_and_conormalForm_of_decomp
          (τ' := tangentialProj i (fun y ↦ ξ₁' y + fderiv ℝ i y (Z y)) x)
          (ν' := conormalForm i (fun y ↦ ξ₁' y + fderiv ℝ i y (Z y)) x) fun z ↦ by
            simpa only [hev_eq.self_of_nhds, ξ₁'] using
              htr'.fderiv_tangentialProj_add_conormalForm_smul z).2.symm
      ext u; rw [transversalOneForm_apply, transversalOneForm_apply, hc_eq, hev_eq.fderiv_eq]
    have hinv := isInvertible_flip_of_bilinFormDet_ne_zero b hdet
    have hflip0 : (affineFundamentalForm i ξ₁ x).flip (Z x) = 0 := by
      ext u
      have hu := congrArg (fun α : V →L[ℝ] ℝ ↦ α u) (hθ_eq.symm.trans hθ₂)
      rw [zero_apply, transversalOneForm_add_fderiv ht₁' hi hξ₁'_diff hZ_diff u,
        transversalOneForm_smul_normal hx₁.isTransversalAt hφx_ne
          (hξ₁.differentiableAt one_ne_zero) hφ_diff u,
        hx₁.isEquiaffineAt.transversalOneForm_eq_zero, zero_apply,
        hdφ0, zero_apply, mul_zero, add_zero, zero_add,
        affineFundamentalForm_smul_normal hx₁.isTransversalAt hφx_ne,
        smul_apply, smul_apply, smul_eq_mul] at hu
      rw [zero_apply]; exact (mul_eq_zero.mp hu).resolve_left (inv_ne_zero hφx_ne)
    simpa [hflip0] using (hinv.inverse_apply_self (Z x)).symm
  have hdecomp_x : ξ₂ x = φ x • ξ₁ x + fderiv ℝ i x (Z x) := hev_eq.self_of_nhds
  rw [hZ0, map_zero, add_zero] at hdecomp_x
  rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp hφx_abs with hφ1 | hφn1
  · exact Or.inl (by rw [hdecomp_x, hφ1, one_smul])
  · exact Or.inr (by rw [hdecomp_x, hφn1, neg_one_smul])

/-- **Exact uniqueness of the co-oriented Blaschke normal**: if `ξ₁` and `ξ₂` are Blaschke normals
near `x` with `0 < conormalForm i ξ₁ x (ξ₂ x)`, then `ξ₂ x = ξ₁ x`. -/
theorem eq_of_eventually_isBlaschkeNormalAt_of_conormalForm_pos
    {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))} (hvol : vol ≠ 0) {i ξ₁ ξ₂ : V → E} {x : V}
    (b : Module.Basis (Fin m) ℝ V)
    (h₁ : ∀ᶠ y in 𝓝 x, IsBlaschkeNormalAt vol i ξ₁ y)
    (h₂ : ∀ᶠ y in 𝓝 x, IsBlaschkeNormalAt vol i ξ₂ y)
    (hdet : bilinFormDet b (affineFundamentalForm i ξ₁ x) ≠ 0)
    (hi : ContDiffAt ℝ 2 i x) (hξ₁ : ContDiffAt ℝ 1 ξ₁ x) (hξ₂ : DifferentiableAt ℝ ξ₂ x)
    (hpos : 0 < conormalForm i ξ₁ x (ξ₂ x)) :
    ξ₂ x = ξ₁ x := by
  rcases eq_or_eq_neg_of_eventually_isBlaschkeNormalAt hvol b h₁ h₂ hdet hi hξ₁ hξ₂ with h | h
  · exact h
  · rw [h, map_neg, h₁.self_of_nhds.isTransversalAt.conormalForm_normal] at hpos; linarith

/-- **Non-unit normal rescaling destroys Blaschke volume matching**: if `(i, ξ)` is transversal and
Blaschke volume-matched at `x` with `vol ≠ 0`, then for every nonzero `c : ℝ` with `|c| ≠ 1`,
`(i, fun y ↦ c • ξ y)` fails `IsBlaschkeVolumeMatchedAt` at `x`. -/
theorem not_isBlaschkeVolumeMatchedAt_smul_of_abs_ne_one
    {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))} (hvol : vol ≠ 0) {i ξ : V → E} {x : V}
    (b : Module.Basis (Fin m) ℝ V) (ht : IsTransversalAt i ξ x)
    (hvm : IsBlaschkeVolumeMatchedAt vol i ξ x) {c : ℝ} (hc0 : c ≠ 0) (hc1 : |c| ≠ 1) :
    ¬ IsBlaschkeVolumeMatchedAt vol i (fun y ↦ c • ξ y) x := fun hvm' ↦ by
  have hdim : Module.finrank ℝ V = m := by simpa using Module.finrank_eq_card_basis b
  have hm' := hvm' b
  rw [inducedVolumeForm_smul_normal vol i ξ (fun _ ↦ c) x, smul_apply, smul_eq_mul,
    affineFundamentalForm_smul_normal ht hc0, bilinFormDet_smul, hdim,
    abs_mul, abs_pow, abs_inv, ← hvm b, mul_pow, ← sq_abs] at hm'
  have hV_pos : 0 < (inducedVolumeForm vol i ξ x b) ^ 2 :=
    sq_pos_of_ne_zero (inducedVolumeForm_basis_ne_zero hvol ht b)
  have h2 : |c| ^ 2 = |c|⁻¹ ^ m := mul_right_cancel₀ hV_pos.ne' hm'
  have hpow : |c| ^ (m + 2) = 1 := by
    calc |c| ^ (m + 2) = |c| ^ 2 * |c| ^ m := by ring
      _ = |c|⁻¹ ^ m * |c| ^ m := by rw [h2]
      _ = (|c|⁻¹ * |c|) ^ m := (mul_pow _ _ _).symm
      _ = 1 := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr hc0), one_pow]
  exact hc1 ((pow_eq_one_iff_of_nonneg (abs_nonneg c) (by positivity)).mp hpow)

/-- **Non-unit normal rescaling fails `IsBlaschkeNormalAt`**: if `(i, ξ)` is transversal and
Blaschke volume-matched at `x` with `vol ≠ 0`, then for every `c : ℝ` with `|c| ≠ 1`,
`(i, fun y ↦ c • ξ y)` is not a Blaschke normal at `x`. -/
theorem not_isBlaschkeNormalAt_smul_of_abs_ne_one
    {vol : AlternatingMap ℝ E ℝ (Fin (m + 1))} (hvol : vol ≠ 0) {i ξ : V → E} {x : V}
    (b : Module.Basis (Fin m) ℝ V) (ht : IsTransversalAt i ξ x)
    (hvm : IsBlaschkeVolumeMatchedAt vol i ξ x) {c : ℝ} (hc1 : |c| ≠ 1) :
    ¬ IsBlaschkeNormalAt vol i (fun y ↦ c • ξ y) x := fun hB ↦ by
  by_cases hc0 : c = 0
  · exact hB.isTransversalAt.ne_zero (by simp [hc0])
  · exact not_isBlaschkeVolumeMatchedAt_smul_of_abs_ne_one hvol b ht hvm hc0 hc1
      hB.isBlaschkeVolumeMatchedAt

section UnimodularEquivariance

variable [FiniteDimensional ℝ E]

/-- **Unimodular affine invariance of `IsBlaschkeNormalAt`**: for `A : E ≃ᵃ[ℝ] E` with
`|det A.linear| = 1`, `(A ∘ i, A.linear ∘ ξ)` is a Blaschke normal at `x` iff `(i, ξ)` is. -/
theorem isBlaschkeNormalAt_affineEquiv_comp_iff (hdimE : Module.finrank ℝ E = m + 1)
    (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) {i ξ : V → E} {x : V} (A : E ≃ᵃ[ℝ] E)
    (hdetA : |LinearMap.det A.linear.toLinearMap| = 1) (hi : ContDiffAt ℝ 2 i x)
    (hξ : DifferentiableAt ℝ ξ x) :
    IsBlaschkeNormalAt vol (A ∘ i) (A.linear ∘ ξ) x ↔ IsBlaschkeNormalAt vol i ξ x := by
  have hsq : (LinearMap.det A.linear.toLinearMap) ^ 2 = 1 := by rw [← sq_abs, hdetA, one_pow]
  refine and_congr ?_ (forall_congr' fun b ↦ ?_)
  · rw [isEquiaffineAt_iff, isEquiaffineAt_iff, isTransversalAt_affineEquiv_comp_iff,
      transversalOneForm_affineEquiv_comp A hξ]
  · rw [inducedVolumeForm_affineEquiv_comp hdimE vol i ξ A x, smul_apply,
      smul_eq_mul, mul_pow, hsq, one_mul, affineFundamentalForm_affineEquiv_comp A hi]

/-- **Unimodular affine equivariance of `blaschkeNormal`**: for `A : E ≃ᵃ[ℝ] E` with
`|det A.linear| = 1`,
`blaschkeNormal vol (A ∘ i) (A.linear ∘ ξ₀) x = A.linear (blaschkeNormal vol i ξ₀ x)`. -/
theorem blaschkeNormal_affineEquiv_comp_of_abs_det_eq_one (hdim : Module.finrank ℝ V = m)
    (hdimE : Module.finrank ℝ E = m + 1) (vol : AlternatingMap ℝ E ℝ (Fin (m + 1)))
    {i ξ₀ : V → E} {x : V} (A : E ≃ᵃ[ℝ] E) (hdetA : |LinearMap.det A.linear.toLinearMap| = 1)
    (hi : ContDiffAt ℝ 3 i x) (hξ₀ : ContDiffAt ℝ 1 ξ₀ x) :
    blaschkeNormal vol (A ∘ i) (A.linear ∘ ξ₀) x = A.linear (blaschkeNormal vol i ξ₀ x) := by
  let b := (Module.finBasis ℝ V).reindex (finCongr hdim)
  have hsq : (LinearMap.det A.linear.toLinearMap) ^ 2 = 1 := by rw [← sq_abs, hdetA, one_pow]
  have hscale : blaschkeScale vol (A ∘ i) (A.linear ∘ ξ₀) =ᶠ[𝓝 x] blaschkeScale vol i ξ₀ := by
    filter_upwards [(hi.of_le (m := 2) (by norm_num)).eventually (by simp)] with y hy
    rw [blaschkeScale_eq_of_basis vol (A ∘ i) (A.linear ∘ ξ₀) y b,
      blaschkeScale_eq_of_basis vol i ξ₀ y b,
      affineFundamentalForm_affineEquiv_comp A hy,
      inducedVolumeForm_affineEquiv_comp hdimE vol i ξ₀ A y, smul_apply,
      smul_eq_mul, mul_pow, hsq, one_mul]
  let ξ₁ : V → E := fun y ↦ blaschkeScale vol i ξ₀ y • ξ₀ y
  let ξ₁A : V → E := fun y ↦ blaschkeScale vol (A ∘ i) (A.linear ∘ ξ₀) y • (A.linear ∘ ξ₀) y
  have hξ₁A_ev : ξ₁A =ᶠ[𝓝 x] A.linear ∘ ξ₁ := hscale.mono fun y hy ↦ by simp [ξ₁A, ξ₁, hy]
  have hcA : conormalForm (A ∘ i) ξ₁A x = conormalForm (A ∘ i) (A.linear ∘ ξ₁) x := by
    have htr_iff : IsTransversalAt (A ∘ i) ξ₁A x ↔ IsTransversalAt (A ∘ i) (A.linear ∘ ξ₁) x := by
      simp only [isTransversalAt_iff, hξ₁A_ev.self_of_nhds]
    by_cases htr : IsTransversalAt (A ∘ i) (A.linear ∘ ξ₁) x
    · exact ((htr_iff.mpr htr).eq_tangentialProj_and_conormalForm_of_decomp
        (τ' := tangentialProj (A ∘ i) (A.linear ∘ ξ₁) x)
        (ν' := conormalForm (A ∘ i) (A.linear ∘ ξ₁) x) fun z ↦ by
          simpa only [hξ₁A_ev.self_of_nhds] using
            htr.fderiv_tangentialProj_add_conormalForm_smul z).2.symm
    · rw [conormalForm_of_not_isTransversalAt (mt htr_iff.mp htr),
        conormalForm_of_not_isTransversalAt htr]
  have hhA : affineFundamentalForm (A ∘ i) ξ₁A x = affineFundamentalForm i ξ₁ x := by
    ext u v
    simpa only [affineFundamentalForm_apply, hcA] using
      congrArg (fun B ↦ B u v) (affineFundamentalForm_affineEquiv_comp (ξ := ξ₁) A
        (hi.of_le (by norm_num)))
  have hθA : transversalOneForm (A ∘ i) ξ₁A x = transversalOneForm i ξ₁ x := by
    by_cases ht₁ : IsTransversalAt i ξ₁ x
    · have hφ_ne : blaschkeScale vol i ξ₀ x ≠ 0 := fun h0 ↦ ht₁.ne_zero (by simp [ξ₁, h0])
      have ht₀ : IsTransversalAt i ξ₀ x := by
        by_contra hnt₀
        cases m with
        | zero =>
          have : Subsingleton V := Module.finrank_zero_iff.mp hdim
          have hξ0 : ξ₀ x = 0 := by
            by_contra hξ0
            exact hnt₀ ((isTransversalAt_iff_of_finrank_eq_add_one
              (by rw [hdim, hdimE])).mpr ⟨Function.injective_of_subsingleton _, fun ⟨v, hv⟩ ↦
                hξ0 (by rw [Subsingleton.elim v 0, map_zero] at hv; exact hv.symm)⟩)
          exact ht₁.ne_zero (by simp [ξ₁, hξ0])
        | succ m' =>
          have hh0 : affineFundamentalForm i ξ₀ x = 0 := by
            ext u v; simp [affineFundamentalForm_apply, conormalForm_of_not_isTransversalAt hnt₀]
          have hM0 : (Matrix.of fun p q : Fin (m' + 1) ↦
              (0 : V →L[ℝ] V →L[ℝ] ℝ) (b p) (b q)) = 0 := by ext p q; rfl
          apply hφ_ne
          rw [blaschkeScale_eq_of_basis vol i ξ₀ x b, hh0, bilinFormDet_def, hM0,
            Matrix.det_zero, abs_zero, zero_div, Real.zero_rpow (by positivity)]
      have hdet₀ : bilinFormDet b (affineFundamentalForm i ξ₀ x) ≠ 0 := fun h0 ↦
        hφ_ne (by rw [blaschkeScale_eq_of_basis vol i ξ₀ x b, h0, abs_zero, zero_div,
          Real.zero_rpow (by positivity)])
      have hvol_ne : vol ≠ 0 := fun h0 ↦ hφ_ne (by
        rw [blaschkeScale_eq_of_basis vol i ξ₀ x b, h0, inducedVolumeForm_apply,
          zero_apply, zero_pow two_ne_zero, div_zero, Real.zero_rpow (by positivity)])
      have hξ₁_diff : DifferentiableAt ℝ ξ₁ x :=
        ((contDiffAt_blaschkeScale (k := 1) hvol_ne b ht₀ hdet₀
          (by norm_num; exact hi) hξ₀).smul hξ₀).differentiableAt one_ne_zero
      ext u
      rw [transversalOneForm_apply, hcA, hξ₁A_ev.fderiv_eq, ← transversalOneForm_apply,
        transversalOneForm_affineEquiv_comp A hξ₁_diff]
    · have ht₁A : ¬ IsTransversalAt (A ∘ i) ξ₁A x := fun h ↦ ht₁ <|
        (isTransversalAt_affineEquiv_comp_iff A).mp
          (by simpa only [isTransversalAt_iff, hξ₁A_ev.self_of_nhds] using h)
      ext u
      simp [transversalOneForm_apply, conormalForm_of_not_isTransversalAt ht₁,
        conormalForm_of_not_isTransversalAt ht₁A]
  let L : E ≃L[ℝ] E := A.linear.toContinuousLinearEquiv
  have hfderivA : ∀ w : V, fderiv ℝ (A ∘ i) x w = A.linear (fderiv ℝ i x w) := fun w ↦ by
    have hcomp : A ∘ i = fun z ↦ (L ∘ i) z + A (0 : E) := funext fun z ↦ by
      have hv := A.map_vadd (0 : E) (i z)
      rwa [vadd_eq_add, add_zero, vadd_eq_add] at hv
    rw [hcomp, fderiv_add_const, L.comp_fderiv]; rfl
  simp only [blaschkeNormal_apply, show (fun y ↦ blaschkeScale vol i ξ₀ y • ξ₀ y) = ξ₁ from rfl,
    show (fun y ↦ blaschkeScale vol (A ∘ i) (A.linear ∘ ξ₀) y • (A.linear ∘ ξ₀) y) = ξ₁A from rfl,
    hhA, hθA, hfderivA, map_sub]
  exact congrArg (· - _) hξ₁A_ev.self_of_nhds

end UnimodularEquivariance

end BlaschkeNormalTheory

/-! ### Section 3: Second-fundamental determinant form `L_{j,k}` and `L = det(Ξ, ·)^{m+2}` -/

section SecondFundDet

variable {m : ℕ} {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Second-fundamental determinant matrix** `L^{vol}_i(x, v)` with `(j, k)`-entry
`vol(D²i(x)(v_j, v_k), Di(x) v_0, ..., Di(x) v_{m-1})`. -/
def secondFundDetMatrix (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i : V → E) (x : V)
    (v : Fin m → V) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k ↦
    vol (Fin.cons (fderiv ℝ (fderiv ℝ i) x (v j) (v k)) (fun l ↦ fderiv ℝ i x (v l)))

/-- Definitional unfolding of `secondFundDetMatrix`. -/
theorem secondFundDetMatrix_def (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i : V → E) (x : V)
    (v : Fin m → V) :
    secondFundDetMatrix vol i x v = Matrix.of fun j k ↦
      vol (Fin.cons (fderiv ℝ (fderiv ℝ i) x (v j) (v k)) (fun l ↦ fderiv ℝ i x (v l))) := (rfl)

/-- Entrywise evaluation of `secondFundDetMatrix`. -/
@[simp, grind =]
theorem secondFundDetMatrix_apply (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i : V → E) (x : V)
    (v : Fin m → V) (j k : Fin m) :
    secondFundDetMatrix vol i x v j k =
      vol (Fin.cons (fderiv ℝ (fderiv ℝ i) x (v j) (v k)) (fun l ↦ fderiv ℝ i x (v l))) := (rfl)

/-- Symmetry of `secondFundDetMatrix` at a `C²` point of `i`. -/
theorem secondFundDetMatrix_symm (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) {i : V → E} {x : V}
    (hi : ContDiffAt ℝ 2 i x) (v : Fin m → V) :
    (secondFundDetMatrix vol i x v).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, secondFundDetMatrix_apply,
    (hi.isSymmSndFDerivAt (by simp)).eq (v k) (v j)]

/-- **Second-fundamental determinant scalar**
`L^{vol}_{det, i}(x, v) = det (secondFundDetMatrix vol i x v)`. -/
def secondFundDetScalar (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i : V → E) (x : V)
    (v : Fin m → V) : ℝ := (secondFundDetMatrix vol i x v).det

/-- Definitional unfolding of `secondFundDetScalar`. -/
theorem secondFundDetScalar_def (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i : V → E) (x : V)
    (v : Fin m → V) : secondFundDetScalar vol i x v = (secondFundDetMatrix vol i x v).det := (rfl)

/-- Frame-scaling homogeneity of `secondFundDetScalar`: scaling each `v_k` by `lam k` multiplies
`secondFundDetScalar` by `∏ k, (lam k) ^ (m + 2)`. -/
theorem secondFundDetScalar_smul (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) (i : V → E) (x : V)
    (lam : Fin m → ℝ) (v : Fin m → V) :
    secondFundDetScalar vol i x (fun k ↦ lam k • v k) =
      (∏ k : Fin m, (lam k) ^ (m + 2)) * secondFundDetScalar vol i x v := by
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal lam
  have hmat : secondFundDetMatrix vol i x (fun k ↦ lam k • v k) =
      (∏ l : Fin m, lam l) • (D * secondFundDetMatrix vol i x v * D) := by
    ext j k
    have hD : (D * secondFundDetMatrix vol i x v * D) j k =
        lam j * secondFundDetMatrix vol i x v j k * lam k := by
      simp [D, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
    rw [Matrix.smul_apply, smul_eq_mul, hD, secondFundDetMatrix_apply, secondFundDetMatrix_apply]
    have h1 : fderiv ℝ (fderiv ℝ i) x (lam j • v j) (lam k • v k) =
        (lam j * lam k) • fderiv ℝ (fderiv ℝ i) x (v j) (v k) := by
      simp [map_smul, smul_smul, mul_comm]
    have htail : vol (Fin.cons (fderiv ℝ (fderiv ℝ i) x (v j) (v k))
          (fun l : Fin m ↦ fderiv ℝ i x (lam l • v l))) =
        (∏ l : Fin m, lam l) *
          vol (Fin.cons (fderiv ℝ (fderiv ℝ i) x (v j) (v k)) (fun l ↦ fderiv ℝ i x (v l))) := by
      let α := vol.curryLeft (fderiv ℝ (fderiv ℝ i) x (v j) (v k))
      change α (fun l : Fin m ↦ fderiv ℝ i x (lam l • v l)) =
        (∏ l : Fin m, lam l) * α (fun l ↦ fderiv ℝ i x (v l))
      rw [show (fun l : Fin m ↦ fderiv ℝ i x (lam l • v l)) =
        fun l : Fin m ↦ lam l • fderiv ℝ i x (v l) by ext l; simp [map_smul],
        α.map_smul_univ, smul_eq_mul]
    rw [h1, vol_cons_smul, htail]
    ring
  rw [secondFundDetScalar_def, secondFundDetScalar_def, hmat, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← Finset.prod_pow]
  have hprod : (∏ l : Fin m, (lam l) ^ m) * ((∏ l : Fin m, lam l) *
      (secondFundDetMatrix vol i x v).det * (∏ l : Fin m, lam l)) =
      ((∏ l : Fin m, (lam l) ^ m) * (∏ l : Fin m, lam l) * (∏ l : Fin m, lam l)) *
        (secondFundDetMatrix vol i x v).det := by ring
  rw [hprod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    show (∏ k : Fin m, (lam k) ^ m * lam k * lam k) = ∏ k : Fin m, (lam k) ^ (m + 2) from
      Finset.prod_congr rfl fun k _ ↦ by ring]

variable [FiniteDimensional ℝ V]

/-- **Vector-field independence of `secondFundDetMatrix`**: replacing `D²i(x)(v_j, v_k)` by the
ambient directional derivative `D(y ↦ Di(y)(X y))(x)(v_j)` of any differentiable vector field `X`
with `X x = v_k` gives the same entry. -/
theorem secondFundDetMatrix_eq_of_vectorField (hdim : Module.finrank ℝ V = m)
    (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) {i : V → E} {x : V} (hi : ContDiffAt ℝ 2 i x)
    (v : Fin m → V) (j k : Fin m) {X : V → V} (hX : DifferentiableAt ℝ X x) (hXx : X x = v k) :
    vol (Fin.cons (fderiv ℝ (fun y ↦ fderiv ℝ i y (X y)) x (v j)) (fun l ↦ fderiv ℝ i x (v l))) =
      secondFundDetMatrix vol i x v j k := by
  rw [fderiv_clm_apply (hi.hasFDerivAt_fderiv le_rfl).differentiableAt hX,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hXx,
    vol_cons_add]
  have hz := alternatingMap_cons_fderiv_eq_zero hdim vol i x ⟨fderiv ℝ X x (v j), rfl⟩ v
  rw [show vol (Fin.cons (fderiv ℝ i x (fderiv ℝ X x (v j))) (fun l ↦ fderiv ℝ i x (v l))) = 0
      from hz, zero_add, secondFundDetMatrix_apply]

/-- **Gauss factorization of `secondFundDetMatrix`** relative to any transversal normal `ξ`:
`L_{j,k}(x, v) = θ_{vol}^{i,ξ}(x)(v) * h_{i,ξ}(x)(v_j, v_k)`. -/
theorem secondFundDetMatrix_eq_mul_affineFundamentalForm (hdim : Module.finrank ℝ V = m)
    (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) {i ξ : V → E} {x : V}
    (ht : IsTransversalAt i ξ x) (v : Fin m → V) (j k : Fin m) :
    secondFundDetMatrix vol i x v j k =
      inducedVolumeForm vol i ξ x v * affineFundamentalForm i ξ x (v j) (v k) := by
  rw [secondFundDetMatrix_apply, ht.fderiv_fderiv_eq_gauss (v j) (v k),
    vol_cons_add, vol_cons_smul]
  have hz := alternatingMap_cons_fderiv_eq_zero hdim vol i x
    ⟨affineConnectionForm i ξ x (v j) (v k), rfl⟩ v
  rw [show vol (Fin.cons (fderiv ℝ i x (affineConnectionForm i ξ x (v j) (v k)))
        (fun l ↦ fderiv ℝ i x (v l))) = 0 from hz,
    zero_add, inducedVolumeForm_apply, mul_comm]

/-- **Determinant factorization of `secondFundDetScalar`**:
`L(x, v) = (θ_{vol}^{i,ξ}(x)(v))^m * det (h_{i,ξ}(x)(v_j, v_k))`. -/
theorem secondFundDetScalar_eq_pow_mul_det (hdim : Module.finrank ℝ V = m)
    (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) {i ξ : V → E} {x : V}
    (ht : IsTransversalAt i ξ x) (v : Fin m → V) :
    secondFundDetScalar vol i x v =
      (inducedVolumeForm vol i ξ x v) ^ m *
        (Matrix.of fun j k ↦ affineFundamentalForm i ξ x (v j) (v k)).det := by
  rw [secondFundDetScalar_def, show secondFundDetMatrix vol i x v =
      inducedVolumeForm vol i ξ x v • Matrix.of fun j k ↦ affineFundamentalForm i ξ x (v j) (v k) by
    ext j k; exact secondFundDetMatrix_eq_mul_affineFundamentalForm hdim vol ht v j k,
    Matrix.det_smul, Fintype.card_fin]

/-- **Blaschke power law (`L(x, v) = (θ_{vol}^{i,Ξ}(x)(v)) ^ (m + 2)`)**: for any Blaschke normal
`ξ` with positive semidefinite affine fundamental form `h_{i,ξ}(x)` at a `C²` point `x`,
`secondFundDetScalar vol i x v = (inducedVolumeForm vol i ξ x v) ^ (m + 2)` for `v : Fin m → V`. -/
theorem secondFundDetScalar_eq_pow_of_isBlaschkeNormalAt (hdim : Module.finrank ℝ V = m)
    (vol : AlternatingMap ℝ E ℝ (Fin (m + 1))) {i ξ : V → E} {x : V}
    (hB : IsBlaschkeNormalAt vol i ξ x) (hi : ContDiffAt ℝ 2 i x)
    (hpsd : ∀ u : V, 0 ≤ affineFundamentalForm i ξ x u u) (v : Fin m → V) :
    secondFundDetScalar vol i x v = (inducedVolumeForm vol i ξ x v) ^ (m + 2) := by
  rw [secondFundDetScalar_eq_pow_mul_det hdim vol hB.isTransversalAt v]
  by_cases hli : LinearIndependent ℝ v
  · let bv : Module.Basis (Fin m) ℝ V :=
      basisOfLinearIndependentOfCardEqFinrank' (K := ℝ) v hli (by simp [hdim])
    have hbv : (bv : Fin m → V) = v :=
      coe_basisOfLinearIndependentOfCardEqFinrank' v hli (by simp [hdim])
    let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j k ↦ affineFundamentalForm i ξ x (v j) (v k)
    have hM_psd : M.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
      · ext j k
        simp only [Matrix.conjTranspose_apply, star_trivial, M, Matrix.of_apply,
          affineFundamentalForm_comm hi (v k) (v j)]
      · have hquad : star c ⬝ᵥ M.mulVec c =
            affineFundamentalForm i ξ x (∑ j, c j • v j) (∑ k, c k • v k) := by
          simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, star_trivial,
            map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ ↦ congrArg (c j * ·)
            (Finset.sum_congr rfl fun k _ ↦ by
              rw [affineFundamentalForm_comm hi (v j) (v k), mul_comm])
        rw [hquad]; exact hpsd _
    have hdet_eq : M.det = (inducedVolumeForm vol i ξ x v) ^ 2 := by
      have hm := hB.isBlaschkeVolumeMatchedAt bv
      rw [bilinFormDet_def, hbv, abs_of_nonneg hM_psd.det_nonneg] at hm
      exact hm.symm
    change (inducedVolumeForm vol i ξ x v) ^ m * M.det = _
    rw [hdet_eq, ← pow_add]
  · have hm : m ≠ 0 := by rintro rfl; exact hli linearIndependent_empty_type
    have hvol0 : inducedVolumeForm vol i ξ x v = 0 :=
      (inducedVolumeForm vol i ξ x).map_linearDependent v hli
    rw [hvol0, zero_pow hm, zero_mul, zero_pow (by positivity)]

end SecondFundDet

/-! ### Section 4: Monge graph volume form and nontrivial Blaschke normal witnesses -/

section MongeGraphAndWitnesses

/-- **Canonical product volume `(m + 1)`-form on `V × ℝ`** induced by an `ℝ`-basis `b` of `V`,
normalized so that `((0, 1), (b 0, 0), ..., (b (m - 1), 0))` has unit volume `1`. -/
def mongeGraphVolumeForm {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin m) ℝ V) : AlternatingMap ℝ (V × ℝ) ℝ (Fin (m + 1)) :=
  (Pi.basisFun ℝ (Fin (m + 1))).det.compLinearMap
    (LinearMap.pi (Fin.cons (LinearMap.snd ℝ V ℝ)
      (fun k ↦ (b.coord k).comp (LinearMap.fst ℝ V ℝ))))

/-- Definitional unfolding of `mongeGraphVolumeForm`. -/
theorem mongeGraphVolumeForm_def {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin m) ℝ V) :
    mongeGraphVolumeForm b =
      (Pi.basisFun ℝ (Fin (m + 1))).det.compLinearMap
        (LinearMap.pi (Fin.cons (LinearMap.snd ℝ V ℝ)
          (fun k ↦ (b.coord k).comp (LinearMap.fst ℝ V ℝ)))) := (rfl)

/-- Pointwise evaluation of `mongeGraphVolumeForm` as a `(m + 1) × (m + 1)` matrix determinant. -/
@[simp, grind =]
theorem mongeGraphVolumeForm_apply {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin m) ℝ V) (w : Fin (m + 1) → V × ℝ) :
    mongeGraphVolumeForm b w =
      ((Pi.basisFun ℝ (Fin (m + 1))).det
        (fun j ↦ Fin.cons (w j).2 (fun k ↦ b.repr (w j).1 k))) := by
  rw [mongeGraphVolumeForm_def, AlternatingMap.compLinearMap_apply]
  congr 1; ext j r; cases r using Fin.cases <;> rfl

/-- On any `(0, 1)`-headed tangent lift `Fin.cons (0, 1) (fun k ↦ (b k, s k))`,
`mongeGraphVolumeForm b` evaluates to `1`. -/
theorem mongeGraphVolumeForm_cons_vertical {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin m) ℝ V) (s : Fin m → ℝ) :
    mongeGraphVolumeForm b (Fin.cons ((0 : V), (1 : ℝ)) (fun k ↦ (b k, s k))) = 1 := by
  rw [mongeGraphVolumeForm_apply, Basis.det_apply]
  let w : Fin (m + 1) → V × ℝ := Fin.cons ((0 : V), (1 : ℝ)) (fun k ↦ (b k, s k))
  let A := (Pi.basisFun ℝ (Fin (m + 1))).toMatrix
    (fun j : Fin (m + 1) ↦ Fin.cons (w j).2 (fun k ↦ b.repr (w j).1 k))
  change A.det = 1
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hA00 : A 0 0 = 1 := by simp [A, w, Basis.toMatrix_apply]
  have hA_col0 : ∀ k : Fin m, A k.succ 0 = 0 := fun k ↦ by simp [A, w, Basis.toMatrix_apply]
  have hsub : A.submatrix Fin.succ Fin.succ = 1 := by
    ext j k
    simp [A, w, Matrix.submatrix_apply, Basis.toMatrix_apply, Matrix.one_apply,
      Finsupp.single_apply, eq_comm]
  simp [hA00, hA_col0, hsub]

/-- `mongeGraphVolumeForm b` is nonzero for every basis `b : Module.Basis (Fin m) ℝ V`. -/
theorem mongeGraphVolumeForm_ne_zero {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin m) ℝ V) : mongeGraphVolumeForm b ≠ 0 := fun h0 ↦
  one_ne_zero ((mongeGraphVolumeForm_cons_vertical b 0).symm.trans (by simp [h0]))

/-- Along any differentiable Monge graph `(mongeGraph f, verticalNormal)`, the induced volume of
`b` with respect to `mongeGraphVolumeForm b` is identically `1`. -/
theorem inducedVolumeForm_mongeGraph_verticalNormal {m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (b : Module.Basis (Fin m) ℝ V) {f : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) :
    inducedVolumeForm (mongeGraphVolumeForm b) (mongeGraph f) verticalNormal x b = 1 := by
  have hfd : fderiv ℝ (mongeGraph f) x = (ContinuousLinearMap.id ℝ V).prod (fderiv ℝ f x) :=
    (mongeGraph_def f ▸ ((hasFDerivAt_id x).prodMk hf.hasFDerivAt)).fderiv
  rw [inducedVolumeForm_apply, verticalNormal_apply, hfd]
  exact mongeGraphVolumeForm_cons_vertical b (fun k ↦ fderiv ℝ f x (b k))

/-- **Unimodular Monge–Ampère characterization of `IsBlaschkeNormalAt` for Monge graphs**: for a
`C²` function `f : V → ℝ` and basis `b : Module.Basis (Fin m) ℝ V`, `verticalNormal` is a Blaschke
normal for `mongeGraph f` at `x` relative to `mongeGraphVolumeForm b` if and only if
`|bilinFormDet b (fderiv ℝ (fderiv ℝ f) x)| = 1`. -/
theorem isBlaschkeNormalAt_mongeGraph_verticalNormal_iff {m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin m) ℝ V) {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) :
    IsBlaschkeNormalAt (mongeGraphVolumeForm b) (mongeGraph f) verticalNormal x ↔
      |bilinFormDet b (fderiv ℝ (fderiv ℝ f) x)| = 1 := by
  have hfd : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  rw [isBlaschkeNormalAt_iff, and_iff_right (isEquiaffineAt_mongeGraph_verticalNormal hfd)]
  refine ⟨fun hvm ↦ ?_, fun hdet ↦ isBlaschkeVolumeMatchedAt_of_basis b ?_⟩
  · have hb := hvm b
    rwa [inducedVolumeForm_mongeGraph_verticalNormal b hfd,
      blaschke_volume_matching_verticalNormal_iff b hf] at hb
  · rwa [inducedVolumeForm_mongeGraph_verticalNormal b hfd,
      blaschke_volume_matching_verticalNormal_iff b hf]

private theorem contDiffAt_two_ellipticParaboloidFn (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ 2 ellipticParaboloidFn x := by
  let p0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let p1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  exact ellipticParaboloidFn_def ▸
    (((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).div_const 2).contDiffAt

private theorem contDiffAt_two_hyperbolicParaboloidFn (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ 2 hyperbolicParaboloidFn x := by
  let p0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let p1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  exact hyperbolicParaboloidFn_def ▸
    (((p0.contDiff.pow 2).sub (p1.contDiff.pow 2)).div_const 2).contDiffAt

/-- **Positive definite Blaschke normal witness on `EuclideanSpace ℝ (Fin 2)`**: the elliptic
paraboloid Monge graph equipped with `verticalNormal` is a Blaschke normal at every point. -/
theorem isBlaschkeNormalAt_ellipticParaboloid (x : EuclideanSpace ℝ (Fin 2)) :
    IsBlaschkeNormalAt (mongeGraphVolumeForm (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
      (mongeGraph ellipticParaboloidFn) verticalNormal x := by
  rw [isBlaschkeNormalAt_mongeGraph_verticalNormal_iff _ (contDiffAt_two_ellipticParaboloidFn x),
    bilinFormDet_hessian_ellipticParaboloid, abs_one]

/-- **Indefinite Blaschke normal witness on `EuclideanSpace ℝ (Fin 2)`**: the hyperbolic
paraboloid Monge graph equipped with `verticalNormal` is a Blaschke normal at every point. -/
theorem isBlaschkeNormalAt_hyperbolicParaboloid (x : EuclideanSpace ℝ (Fin 2)) :
    IsBlaschkeNormalAt (mongeGraphVolumeForm (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
      (mongeGraph hyperbolicParaboloidFn) verticalNormal x := by
  rw [isBlaschkeNormalAt_mongeGraph_verticalNormal_iff _ (contDiffAt_two_hyperbolicParaboloidFn x),
    bilinFormDet_hessian_hyperbolicParaboloid, abs_neg, abs_one]

/-- **Negative volume-matching witness on `EuclideanSpace ℝ (Fin 2)`**: rescaling `verticalNormal`
by `2` preserves equiaffinity of the elliptic paraboloid Monge graph while violating
`IsBlaschkeVolumeMatchedAt` at every point. -/
theorem not_isBlaschkeVolumeMatchedAt_two_smul_ellipticParaboloid
    (x : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsBlaschkeVolumeMatchedAt (mongeGraphVolumeForm (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
      (mongeGraph ellipticParaboloidFn) (fun y ↦ (2 : ℝ) • verticalNormal y) x := by
  have hB := isBlaschkeNormalAt_ellipticParaboloid x
  exact not_isBlaschkeVolumeMatchedAt_smul_of_abs_ne_one
    (mongeGraphVolumeForm_ne_zero _) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    hB.isTransversalAt hB.isBlaschkeVolumeMatchedAt two_ne_zero (by norm_num)

/-- **Nontrivial positive witness for `IsBlaschkeNormalAt`** on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isBlaschkeNormalAt_euclidean :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (vol : AlternatingMap ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) ℝ (Fin 3))
        (i ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) × ℝ),
        vol ≠ 0 ∧ ∀ x, IsBlaschkeNormalAt vol i ξ x :=
  ⟨inferInstance, _, _, _, mongeGraphVolumeForm_ne_zero _, isBlaschkeNormalAt_ellipticParaboloid⟩

/-- **Nontrivial negative witness for `IsBlaschkeVolumeMatchedAt` and `IsBlaschkeNormalAt`** on
`EuclideanSpace ℝ (Fin 2)`: an equiaffine immersion failing Blaschke volume matching everywhere. -/
theorem exists_not_isBlaschkeVolumeMatchedAt_euclidean :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (vol : AlternatingMap ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) ℝ (Fin 3))
        (i ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) × ℝ),
        vol ≠ 0 ∧ (∀ x, IsEquiaffineAt i ξ x) ∧
          ∀ x, ¬ IsBlaschkeVolumeMatchedAt vol i ξ x ∧ ¬ IsBlaschkeNormalAt vol i ξ x := by
  refine ⟨inferInstance, mongeGraphVolumeForm (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    mongeGraph ellipticParaboloidFn, fun y ↦ (2 : ℝ) • verticalNormal y,
    mongeGraphVolumeForm_ne_zero _, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hd := (contDiffAt_two_ellipticParaboloidFn x).differentiableAt (by norm_num)
    exact isEquiaffineAt_iff.mpr
      ⟨(isTransversalAt_mongeGraph_verticalNormal hd).smul_normal two_ne_zero, by
        ext u; simp [transversalOneForm_apply]⟩
  · have hnv := not_isBlaschkeVolumeMatchedAt_two_smul_ellipticParaboloid x
    exact ⟨hnv, fun hB ↦ hnv hB.isBlaschkeVolumeMatchedAt⟩

end MongeGraphAndWitnesses
end Affine
