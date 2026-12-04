module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Contact.Symplectization.Basic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Symplectic.Liouville.Embedding
public import TauCeti.Geometry.Symplectic.Liouville.Radial
public import TauCeti.Geometry.Symplectic.Liouville.Reeb

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Complex.Pseudoconvex
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.DC
import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Symplectic.Liouville.Collar
import TauCeti.Geometry.Symplectic.Liouville.Completion
import TauCeti.Geometry.Symplectic.Liouville.CylindricalEnd
import TauCeti.Geometry.Symplectic.Liouville.Domain
import TauCeti.Geometry.Symplectic.Liouville.Flow.Out
import TauCeti.Geometry.Symplectic.Liouville.LinearAtInfinity
import TauCeti.Geometry.Symplectic.Liouville.RadialHamiltonian
import TauCeti.Geometry.Symplectic.Liouville.Scaling
import TauCeti.Geometry.Symplectic.Liouville.Symplectization
import TauCeti.Geometry.Symplectic.Liouville.VectorField
import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Symplectic.StandardCompatible
import TauCeti.Geometry.Symplectic.SymplecticTransport
import TauCeti.Topology.IsLocalHomeomorph

/-!
# Liouville Domain Cylindrical Completions, Symplectization Collars, and Transfer

Foundational theory (verified under standard Lean axioms) for cylindrical completions of
Liouville domains, restricted contact-type boundaries, exponential scaling under the Liouville
flow, radial Hamiltonian dynamics and action formulas, exact Liouville subdomain collar embeddings
with Viterbo-style directed cofinal slope systems, and Stein radial plurisubharmonic `-d^c φ`
Liouville structures:

1. **Cylindrical completions & restricted contact boundaries** (`LiouvilleCollarCompletion`,
   `liouvilleCollarCompletion_iff`, `boundaryContactForm`, `isContactForm_boundaryContactForm`,
   `reebField`, `apply_reebField`, `mextDeriv_reebField_left`, `eq_reebField_iff`, `radialCoord`,
   `collarMap`, `collarParam`, `mpullback_collarMap_eq_symplectization`,
   `mpullback_collarMap_mextDerivₗ`, `radialCoord_collarParam`, `bijOn_collarParam_Ioi`,
   `bijOn_collarParam_Ici`): a Liouville completion equipped with an embedded compact boundary
   manifold `ι : S → M` onto `frontier W` carries the restricted contact 1-form `α_∂ = ι^* α`
   and Reeb field `R_α`, and its flow-out identifies `(0, ∞) × S` (and `[1, ∞) × S` via
   `r = e^t`) with the symplectization end `(e^t α_∂, d(e^t α_∂))`.
2. **Liouville flow & exponential scaling** (`liouvilleFlow_exponentialSymplecticScaling`):
   `ℒ_Z ω = ω`, `ℒ_Z α = α`, `(ψ_t)^* α = e^t α`, `(ψ_t)^* ω = e^t ω`, and
   `r(ψ_t(x)) = e^t r(x)` on the cylindrical end.
3. **Radial Hamiltonian correspondence & action** (`radialHamiltonianAction`,
   `radialHamiltonianVectorField_eq_neg_deriv_reeb`, `pathIntegral_radialOrbit_eq`,
   `radialHamiltonianAction_eq`, `radialHamiltonian_reebPeriodSlope_corresp`): under `TauCeti`'s
   sign convention `ι_{X_H} ω = dH`, the radial coordinate vector field `X_r` satisfies
   `α(X_r) = -r` and pulls back via `(ψ_t ∘ ι)⁻¹` to `-R_α`, so a radial Hamiltonian `H = h ∘ r`
   has `X_H = h'(r) X_r` pushing `-h'(r) R_α` and `α(X_H) = -r h'(r)`. Consequently, `1`-periodic
   orbits of `H` at level `c > R` correspond to `h'(c)`-periodic Reeb orbits of `α_∂`, with
   action `radialHamiltonianAction α H δ = -(pathIntegral α.1 δ 0 1) - ∫₀¹ H(δ(t)) dt =
   c h'(c) - h(c)`, and when the asymptotic slope `a ≠ 0` is not a Reeb period, all `1`-periodic
   orbits remain in a compact subset.
4. **Exact Liouville embeddings & directed cofinal slopes**
   (`exactLiouvilleEmbedding_pathIntegral_closed`, `exactLiouvilleEmbedding_collar_openEmbedding`,
   `exists_smoothTransition_radialHamiltonian`, `cofinalRadialSlope_dominates`,
   `cofinalRadialSlope_dominates_pair`): closed-loop primitive invariance, open collar embeddings of
   `(-ε, ε) × S` into `interior W'`, and smooth radial Hamiltonians built from
   `Real.smoothTransition` dominating any continuous linear-at-infinity Hamiltonian with a strictly
   larger slope.
5. **Stein `-d^c φ` Liouville structures** (`steinLiouvilleForm`, `steinSymplecticForm`,
   `steinSymplecticForm_tames_of_strictlyPlurisubharmonic`,
   `steinSymplecticForm_isSymplectic_of_strictlyPlurisubharmonic`): `-d^c φ` satisfies
   `d(-d^c φ)(v, Jv) = 4 Re(L_φ(v, v))`, hence tames `J` and is symplectic whenever `φ` is strictly
   plurisubharmonic.
6. **Non-vacuity positive & negative witnesses**: Euclidean unit disk in `EuclideanSpace ℝ (Fin 2)`
   with `stdSymplecticForm` and `radialPrimitive`, quadratic potential `‖z‖^2 / 4` on `ℂ`, and
   sharpness refutations for constant potentials, empty domains, and zero two-forms.
-/

public section

noncomputable section

namespace Geometry.LiouvilleMaslovMixedS1

open Bundle Complex Filter Function Module Set TauCeti
open scoped Manifold Topology TauCeti.ComplexManifold

/-! ### 1. Cylindrical Completions and Restricted Contact Boundaries -/

section LiouvilleCollar

section MinimalDefs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The Liouville radial coordinate `r = e^τ` associated to `(Z, W)`. -/
def radialCoord (Z : (x : M) → TangentSpace I x) (W : Set M) (x : M) : ℝ :=
  liouvilleRadialCoordinate Z W x

/-- Definitional equality for `radialCoord`. -/
theorem radialCoord_def (Z : (x : M) → TangentSpace I x) (W : Set M) :
    radialCoord Z W = liouvilleRadialCoordinate Z W := (rfl)

/-- Pointwise evaluation equality for `radialCoord`. -/
@[simp]
theorem radialCoord_apply (Z : (x : M) → TangentSpace I x) (W : Set M) (x : M) :
    radialCoord Z W x = liouvilleRadialCoordinate Z W x := (rfl)

variable {S : Type*}

/-- The flow-out collar map `(t, s) ↦ ψ_t(ι s)` on `ℝ × S`. -/
def collarMap (Z : (x : M) → TangentSpace I x) (ι : S → M) (p : ℝ × S) : M :=
  flowOf Z p.1 (ι p.2)

/-- Definitional equality for `collarMap`. -/
theorem collarMap_def (Z : (x : M) → TangentSpace I x) (ι : S → M) :
    collarMap Z ι = fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2) := (rfl)

/-- Pointwise evaluation equality for `collarMap`. -/
@[simp]
theorem collarMap_apply (Z : (x : M) → TangentSpace I x) (ι : S → M) (p : ℝ × S) :
    collarMap Z ι p = flowOf Z p.1 (ι p.2) := (rfl)

/-- The radial collar parametrization `(r, s) ↦ ψ_{log r}(ι s)` for `r ∈ [1, ∞)`. -/
def collarParam (Z : (x : M) → TangentSpace I x) (ι : S → M) (p : ℝ × S) : M :=
  flowOf Z (Real.log p.1) (ι p.2)

/-- Definitional equality for `collarParam`. -/
theorem collarParam_def (Z : (x : M) → TangentSpace I x) (ι : S → M) :
    collarParam Z ι = fun p : ℝ × S ↦ flowOf Z (Real.log p.1) (ι p.2) := (rfl)

/-- Pointwise evaluation equality for `collarParam`. -/
@[simp]
theorem collarParam_apply (Z : (x : M) → TangentSpace I x) (ι : S → M) (p : ℝ × S) :
    collarParam Z ι p = flowOf Z (Real.log p.1) (ι p.2) := (rfl)

end MinimalDefs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace S] [ChartedSpace H' S]

/-- A **cylindrical Liouville completion with embedded boundary manifold**: a Liouville completion
`(M, ω, α, W)` equipped with its Liouville vector field `Z` (`ι_Z ω = α`) and a smooth injective
immersion `ι : S → M` of a compact boundaryless manifold `S` of codimension `1` onto `frontier W`.
-/
structure LiouvilleCollarCompletion (ω : SmoothTwoForm I M) (α : SmoothForm I M ℝ 1)
    (W : Set M) (Z : (x : M) → TangentSpace I x) (ι : S → M) : Prop extends
    IsLiouvilleCompletion ω α W where
  /-- The vector field `Z` satisfies the Liouville contraction equation `ι_Z ω = α`. -/
  interior_eq : RoughForm.interior Z ω.1 = α.1
  /-- The boundary parameterization `ι : S → M` is smooth. -/
  contMDiff_boundary : ContMDiff J I (⊤ : ℕ∞) ι
  /-- Every point of `S` maps into the topological frontier `∂W`. -/
  mem_frontier : ∀ s, ι s ∈ frontier W
  /-- The boundary parameterization is an immersion (`dι_s` is injective). -/
  injective_mfderiv : ∀ s, Function.Injective (mfderiv J I ι s)
  /-- The boundary has codimension `1` in `M`. -/
  finrank_boundary_add_one : Module.finrank ℝ E' + 1 = Module.finrank ℝ E
  /-- The boundary parameterization is globally injective. -/
  injective_boundary : Function.Injective ι
  /-- The boundary parameterization covers `frontier W`. -/
  frontier_subset_range : frontier W ⊆ Set.range ι

variable {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  {Z : (x : M) → TangentSpace I x} {ι : S → M}

/-- Unfolding characterization of `LiouvilleCollarCompletion`. -/
theorem liouvilleCollarCompletion_iff :
    LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι ↔
      IsLiouvilleCompletion ω α W ∧ RoughForm.interior Z ω.1 = α.1 ∧
        ContMDiff J I (⊤ : ℕ∞) ι ∧ (∀ s, ι s ∈ frontier W) ∧
        (∀ s, Function.Injective (mfderiv J I ι s)) ∧
        Module.finrank ℝ E' + 1 = Module.finrank ℝ E ∧
        Function.Injective ι ∧ frontier W ⊆ Set.range ι :=
  ⟨fun h ↦ ⟨h.toIsLiouvilleCompletion, h.interior_eq, h.contMDiff_boundary, h.mem_frontier,
      h.injective_mfderiv, h.finrank_boundary_add_one, h.injective_boundary,
      h.frontier_subset_range⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- The image of the boundary parameterization equals `frontier W`. -/
theorem LiouvilleCollarCompletion.range_boundary
    (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) :
    Set.range ι = frontier W :=
  Set.Subset.antisymm (Set.range_subset_iff.2 h.mem_frontier) h.frontier_subset_range

section BoundaryForms

variable [IsManifold J (⊤ : ℕ∞) S]

/-- The restricted contact `1`-form `α_∂ = ι^* α` on the boundary `S`. -/
def boundaryContactForm (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) :
    SmoothForm J S ℝ 1 :=
  SmoothForm.mpullback ι h.contMDiff_boundary α

/-- Definitional equality for `boundaryContactForm`. -/
theorem boundaryContactForm_def (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) :
    boundaryContactForm h = SmoothForm.mpullback ι h.contMDiff_boundary α := (rfl)

/-- Evaluation of the restricted contact form `α_∂` at `(s, v)`. -/
@[simp]
theorem boundaryContactForm_apply (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι)
    (s : S) (v : TangentSpace J s) :
    (boundaryContactForm h).1 s ![v] = α.1 (ι s) ![mfderiv J I ι s v] := by
  have hv : (fun i : Fin 1 ↦ mfderiv J I ι s (![v] i)) = ![mfderiv J I ι s v] :=
    funext fun i ↦ by fin_cases i; rfl
  rw [boundaryContactForm_def, SmoothForm.mpullback_apply, hv]

/-- The Reeb vector field `R_α` of the restricted contact form `boundaryContactForm h`. -/
def reebField (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) (s : S) :
    TangentSpace J s :=
  (boundaryContactForm h).reebVectorField s

/-- Definitional equality for `reebField`. -/
theorem reebField_def (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) :
    reebField h = (boundaryContactForm h).reebVectorField := (rfl)

/-- Pointwise evaluation equality for `reebField`. -/
@[simp]
theorem reebField_apply (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) (s : S) :
    reebField h s = (boundaryContactForm h).reebVectorField s := (rfl)

section ContactReebProps

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- The restricted primitive `ι^* α` on the boundary of a Liouville collar completion is a contact
form. -/
theorem isContactForm_boundaryContactForm
    (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) :
    (boundaryContactForm h).IsContactForm :=
  h.toIsLiouvilleCompletion.isContactForm_mpullback h.interior_eq h.contMDiff_boundary
    h.mem_frontier h.injective_mfderiv h.finrank_boundary_add_one

section ReebProps

variable [FiniteDimensional ℝ E']

/-- The boundary contact form evaluates to `1` on its Reeb vector field: `α_∂(R_α) = 1`. -/
theorem apply_reebField (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) (s : S) :
    (boundaryContactForm h).1 s ![reebField h s] = 1 :=
  (isContactForm_boundaryContactForm h).apply_reebVectorField s

/-- Contracting `dα_∂` on the left with the Reeb field vanishes: `ι_{R_α} dα_∂ = 0`. -/
theorem mextDeriv_reebField_left (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι)
    (s : S) (w : TangentSpace J s) :
    mextDeriv (boundaryContactForm h).1 s ![reebField h s, w] = 0 :=
  (isContactForm_boundaryContactForm h).mextDeriv_reebVectorField_left s w

/-- Uniqueness characterization of the Reeb field `R_α` of `boundaryContactForm h`. -/
theorem eq_reebField_iff (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι)
    {s : S} {v : TangentSpace J s} :
    v = reebField h s ↔
      (boundaryContactForm h).1 s ![v] = 1 ∧
        ∀ w : TangentSpace J s, mextDeriv (boundaryContactForm h).1 s ![v, w] = 0 :=
  (isContactForm_boundaryContactForm h).eq_reebVectorField_iff

end ReebProps

end ContactReebProps

end BoundaryForms

section CollarProps

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- Smoothness of `collarMap` on `ℝ × S` for a Liouville collar completion. -/
theorem contMDiff_collarMap (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) :
    ContMDiff (𝓘(ℝ).prod J) I (⊤ : ℕ∞) (collarMap Z ι) := by
  have hZs := h.contMDiff_of_interior_eq h.interior_eq
  have hc := h.isCompleteVectorField h.interior_eq
  have heq : collarMap Z ι =
      fun p : ℝ × S ↦ globalFlow Z (hZs.of_le (by simp)) hc p.1 (ι p.2) :=
    funext fun p ↦ by rw [collarMap_apply, flowOf_eq_globalFlow]
  rw [heq]
  exact (contMDiff_globalFlow_uncurry hc le_top hZs).comp
    (contMDiff_fst.prodMk (h.contMDiff_boundary.comp contMDiff_snd))

section CollarPullbacks

variable [IsManifold J (⊤ : ℕ∞) S]

/-- The flow-out collar map pulls the primitive `α` back to the symplectization form
`e^t (ι^* α)` on `ℝ × S`. -/
theorem mpullback_collarMap_eq_symplectization
    (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) :
    SmoothForm.mpullback (collarMap Z ι) (contMDiff_collarMap h) α =
      (boundaryContactForm h).symplectization := by
  have hZs := h.contMDiff_of_interior_eq h.interior_eq
  have hc := h.isCompleteVectorField h.interior_eq
  have hZα : (mextDeriv α.1).interior Z = α.1 := by rw [h.mextDeriv_eq, h.interior_eq]
  have hsym := TauCeti.mpullback_globalFlow_comp_eq_symplectization hc hZs hZα
    (h.contMDiff_boundary.of_le (by simp))
  apply Subtype.ext
  funext p
  have heq : collarMap Z ι =
      fun q : ℝ × S ↦ globalFlow Z (hZs.of_le (by simp)) hc q.1 (ι q.2) :=
    funext fun q ↦ by rw [collarMap_apply, flowOf_eq_globalFlow]
  have hp := congrArg (fun f : SmoothForm (𝓘(ℝ).prod J) (ℝ × S) ℝ 1 ↦ f.1 p) hsym
  rw [SmoothForm.coe_mpullback] at hp
  rw [boundaryContactForm_def, SmoothForm.coe_mpullback]
  simpa only [heq] using hp

/-- The flow-out collar map pulls `dα = ω` back to `d(e^t (ι^* α))` on `ℝ × S`. -/
theorem mpullback_collarMap_mextDerivₗ
    (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) :
    SmoothForm.mpullback (collarMap Z ι) (contMDiff_collarMap h) (mextDerivₗ I 1 α) =
      mextDerivₗ (𝓘(ℝ).prod J) 1 (boundaryContactForm h).symplectization := by
  rw [← SmoothForm.mextDerivₗ_mpullback, mpullback_collarMap_eq_symplectization h]

end CollarPullbacks

/-- Evaluating `radialCoord Z W` on `collarParam Z ι (r, s)` recovers `r` for all `1 ≤ r`. -/
theorem radialCoord_collarParam (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι)
    {r : ℝ} (hr : 1 ≤ r) (s : S) :
    radialCoord Z W (collarParam Z ι (r, s)) = r := by
  rw [radialCoord_apply, collarParam_apply,
    h.toIsLiouvilleCompletion.liouvilleRadialCoordinate_flowOf h.interior_eq (h.mem_frontier s)
      (Real.log_nonneg hr),
    Real.exp_log (zero_lt_one.trans_le hr)]

/-- `collarParam` maps `(1, ∞) × S` bijectively onto the open cylindrical end `Wᶜ`. -/
theorem bijOn_collarParam_Ioi (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) :
    BijOn (collarParam Z ι) (Ioi 1 ×ˢ univ) Wᶜ := by
  have hlog : BijOn (Prod.map Real.log (id : S → S)) (Ioi (1 : ℝ) ×ˢ (univ : Set S))
      (Ioi (0 : ℝ) ×ˢ (univ : Set S)) := by
    refine ⟨fun p hp ↦ ⟨Real.log_pos hp.1, mem_univ _⟩, ?_, fun q hq ↦ ?_⟩
    · intro p₁ hp₁ p₂ hp₂ hp
      rcases Prod.mk.inj hp with ⟨h1, h2⟩
      exact Prod.ext (Real.log_injOn_pos (zero_lt_one.trans hp₁.1)
        (zero_lt_one.trans hp₂.1) h1) h2
    · refine ⟨(Real.exp q.1, q.2), ⟨Real.one_lt_exp_iff.2 hq.1, mem_univ _⟩, ?_⟩
      simp [Real.log_exp]
  have hflow := h.toIsLiouvilleCompletion.bijOn_flowOf_comp h.interior_eq h.injective_boundary
    h.range_boundary
  exact hflow.comp hlog

/-- `collarParam` maps `[1, ∞) × S` bijectively onto the closed cylindrical end `(interior W)ᶜ`.
-/
theorem bijOn_collarParam_Ici (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) :
    BijOn (collarParam Z ι) (Ici 1 ×ˢ univ) (interior W)ᶜ := by
  have hlog : BijOn (Prod.map Real.log (id : S → S)) (Ici (1 : ℝ) ×ˢ (univ : Set S))
      (Ici (0 : ℝ) ×ˢ (univ : Set S)) := by
    refine ⟨fun p hp ↦ ⟨Real.log_nonneg hp.1, mem_univ _⟩, ?_, fun q hq ↦ ?_⟩
    · intro p₁ hp₁ p₂ hp₂ hp
      rcases Prod.mk.inj hp with ⟨h1, h2⟩
      exact Prod.ext (Real.log_injOn_pos (zero_lt_one.trans_le hp₁.1)
        (zero_lt_one.trans_le hp₂.1) h1) h2
    · refine ⟨(Real.exp q.1, q.2), ⟨Real.one_le_exp hq.1, mem_univ _⟩, ?_⟩
      simp [Real.log_exp]
  have hbd : BijOn (Prod.map (id : ℝ → ℝ) ι) (Ici (0 : ℝ) ×ˢ (univ : Set S))
      (Ici (0 : ℝ) ×ˢ frontier W) := by
    have := (bijOn_id (Ici (0 : ℝ))).prodMap (h.injective_boundary.bijOn_image (s := univ))
    rwa [image_univ, h.range_boundary] at this
  have hflow := h.toIsLiouvilleCompletion.bijOn_flowOf_Ici_prod_frontier h.interior_eq
  exact hflow.comp (hbd.comp hlog)

end CollarProps

end LiouvilleCollar

/-! ### 2. Liouville Vector Field and Exponential Scaling -/

section ExponentialScaling

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace S] [ChartedSpace H' S]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  {Z : (x : M) → TangentSpace I x} {ι : S → M}

/-- The Lie derivative of the symplectic form along the Liouville field equals `ω`: `ℒ_Z ω = ω`.
-/
theorem mlieDerivForm_symplectic (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) :
    mlieDerivForm Z ω.1 = ω.1 :=
  isLiouvilleVectorField_iff.mp (h.isLiouvilleVectorField h.interior_eq)

/-- The Lie derivative of the primitive along the Liouville field equals `α`: `ℒ_Z α = α`. -/
theorem mlieDerivForm_primitive (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) :
    mlieDerivForm Z α.1 = α.1 :=
  mlieDerivForm_eq_self_of_interior_eq α.mdifferentiable
    ((h.contMDiff_of_interior_eq h.interior_eq).mdifferentiable (by simp))
    (by rw [h.mextDeriv_eq, h.interior_eq])

section ScalingProps

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- The global Liouville flow rescales the primitive exponentially: `(ψ_t)^* α = e^t α`. -/
theorem mpullback_globalFlowDiffeomorph_primitive
    (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) (t : ℝ) :
    SmoothForm.mpullback
        (globalFlowDiffeomorph (h.isCompleteVectorField h.interior_eq) le_top
          (h.contMDiff_of_interior_eq h.interior_eq) t)
        (globalFlowDiffeomorph (h.isCompleteVectorField h.interior_eq) le_top
          (h.contMDiff_of_interior_eq h.interior_eq) t).contMDiff α =
      Real.exp t • α := by
  have hZs := h.contMDiff_of_interior_eq h.interior_eq
  have hc := h.isCompleteVectorField h.interior_eq
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, Submodule.coe_smul,
    ← h.toIsLiouvilleCompletion.flowOf_eq_globalFlowDiffeomorph h.interior_eq,
    flowOf_eq_globalFlow (hZs.of_le (by simp)) hc]
  exact mpullback_globalFlow_eq_exp_smul_of_interior_eq hc (hZs.of_le (by simp))
    α.mdifferentiable h.mextDeriv_eq h.interior_eq t

/-- **Exponential symplectic scaling along a Liouville completion flow**:
the Liouville field satisfies `ℒ_Z ω = ω` and `ℒ_Z α = α`, its complete flow diffeomorphisms
satisfy `(ψ_t)^* α = e^t α` and `(ψ_t)^* ω = e^t ω`, and the radial coordinate rescales via
`r(ψ_t(x)) = e^t r(x)` on the cylindrical end. -/
theorem liouvilleFlow_exponentialSymplecticScaling
    (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι) :
    mlieDerivForm Z ω.1 = ω.1 ∧
      mlieDerivForm Z α.1 = α.1 ∧
      (∀ t : ℝ, SmoothForm.mpullback
        (globalFlowDiffeomorph (h.isCompleteVectorField h.interior_eq) le_top
          (h.contMDiff_of_interior_eq h.interior_eq) t)
        (globalFlowDiffeomorph (h.isCompleteVectorField h.interior_eq) le_top
          (h.contMDiff_of_interior_eq h.interior_eq) t).contMDiff α = Real.exp t • α) ∧
      (∀ t : ℝ, SmoothForm.mpullback
        (globalFlowDiffeomorph (h.isCompleteVectorField h.interior_eq) le_top
          (h.contMDiff_of_interior_eq h.interior_eq) t)
        (globalFlowDiffeomorph (h.isCompleteVectorField h.interior_eq) le_top
          (h.contMDiff_of_interior_eq h.interior_eq) t).contMDiff ω = Real.exp t • ω) ∧
      (∀ (t : ℝ) (x : M), x ∉ W → flowOf Z t x ∉ W →
        liouvilleRadialCoordinate Z W (flowOf Z t x) =
          Real.exp t * liouvilleRadialCoordinate Z W x) :=
  ⟨mlieDerivForm_symplectic h, mlieDerivForm_primitive h,
    fun t ↦ mpullback_globalFlowDiffeomorph_primitive h t,
    fun t ↦ h.toIsLiouvilleCompletion.mpullback_globalFlowDiffeomorph_eq_exp_smul
      h.interior_eq t,
    fun _ _ hx htx ↦
      h.toIsLiouvilleCompletion.liouvilleRadialCoordinate_flowOf_of_notMem h.interior_eq hx htx⟩

end ScalingProps

end ExponentialScaling

/-! ### 3. Radial Hamiltonian Correspondence and Action -/

section RadialHamiltonianAction

/-- The Hamiltonian action functional `𝒜_H(δ) = -∫_δ α - ∫₀¹ H(δ(t)) dt` adapted to `TauCeti`'s
Hamiltonian vector field sign convention `ι_{X_H} ω = dH`. Under this convention, `X_r` maps to
`-R_α` along `(ψ_t ∘ ι)⁻¹`, so `X_{h(r)} = h'(r) X_r` pushes `-h'(r) R_α` and `α(X_H) = -r h'(r)`,
yielding `radialHamiltonianAction α H δ = r h'(r) - h(r)` on orbits at level `r`. -/
def radialHamiltonianAction {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (α : SmoothForm I M ℝ 1) (Ham : M → ℝ) (δ : ℝ → M) : ℝ :=
  -(pathIntegral α.1 δ 0 1) - ∫ t in (0 : ℝ)..1, Ham (δ t)

/-- Definitional characterization of `radialHamiltonianAction`. -/
theorem radialHamiltonianAction_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (α : SmoothForm I M ℝ 1) (Ham : M → ℝ) (δ : ℝ → M) :
    radialHamiltonianAction α Ham δ = -(pathIntegral α.1 δ 0 1) - ∫ t in (0 : ℝ)..1, Ham (δ t) :=
  (rfl)

/-- Adding a constant `b` to the Hamiltonian shifts `radialHamiltonianAction` by `-b`. -/
theorem radialHamiltonianAction_add_const {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (α : SmoothForm I M ℝ 1) {Ham : M → ℝ} {δ : ℝ → M} (b : ℝ)
    (hInt : IntervalIntegrable (fun t ↦ Ham (δ t)) MeasureTheory.volume 0 1) :
    radialHamiltonianAction α (fun x ↦ Ham x + b) δ = radialHamiltonianAction α Ham δ - b := by
  simp only [radialHamiltonianAction_def]
  rw [intervalIntegral.integral_add hInt intervalIntegrable_const, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, one_mul]
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace S] [ChartedSpace H' S]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  {Z : (x : M) → TangentSpace I x} {ι : S → M}

/-- On the level `{r = c}` (`c > R ≥ 1`) where `Ham = φ ∘ r`, the Hamiltonian vector field
`X_{Ham}` equals the pushforward of `-φ'(c) • R_α` under `s ↦ collarParam Z ι (c, s)`. -/
theorem radialHamiltonianVectorField_eq_neg_deriv_reeb [IsManifold J (⊤ : ℕ∞) S]
    (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι)
    {Ham : M → ℝ} {φ : ℝ → ℝ} {R c : ℝ} (hR : 1 ≤ R)
    (hH : ∀ y, R < radialCoord Z W y → Ham y = φ (radialCoord Z W y))
    (hc : R < c) (hφ : DifferentiableAt ℝ φ c) (s : S) :
    ω.hamiltonianVectorField Ham (collarParam Z ι (c, s)) =
      (-deriv φ c) • mfderiv J I (fun u ↦ collarParam Z ι (c, u)) s (reebField h s) := by
  have hc1 : 1 < c := hR.trans_lt hc
  have ht : 0 < Real.log c := Real.log_pos hc1
  have hr : liouvilleRadialCoordinate Z W (flowOf Z (Real.log c) (ι s)) = c := by
    simpa [radialCoord_apply, collarParam_apply] using radialCoord_collarParam h hc1.le s
  have hnotW : flowOf Z (Real.log c) (ι s) ∉ W :=
    (h.one_lt_liouvilleRadialCoordinate_iff h.interior_eq).1 (by rw [hr]; exact hc1)
  have hev : Ham =ᶠ[𝓝 (flowOf Z (Real.log c) (ι s))] φ ∘ liouvilleRadialCoordinate Z W := by
    have hopen : IsOpen {y : M | R < liouvilleRadialCoordinate Z W y} :=
      isOpen_lt continuous_const (h.continuous_liouvilleRadialCoordinate h.interior_eq)
    have hmem : R < liouvilleRadialCoordinate Z W (flowOf Z (Real.log c) (ι s)) := by
      rw [hr]; exact hc
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact hH y hy
  have hXH := h.toIsLiouvilleCompletion.hamiltonianVectorField_eq_smul_of_eventuallyEq
    h.interior_eq hnotW hev (by rw [hr]; exact hφ)
  have hReeb := h.toIsLiouvilleCompletion.mfderiv_flowOf_comp_reebVectorField h.interior_eq
    h.contMDiff_boundary h.mem_frontier h.injective_mfderiv h.finrank_boundary_add_one ht s
  change ω.hamiltonianVectorField Ham (flowOf Z (Real.log c) (ι s)) =
    (-deriv φ c) • mfderiv J I (flowOf Z (Real.log c) ∘ ι) s (reebField h s)
  rw [reebField_apply, boundaryContactForm_def, hReeb, hXH, hr]
  simp only [neg_smul, smul_neg, neg_neg]

/-- Along an integral curve `δ` of `X_{Ham}` confined to the level `{r = c}` (`c > R ≥ 1`) where
`Ham = φ ∘ r`, the line integral of the primitive `α` over `[0, 1]` equals `-(c * φ'(c))`. -/
theorem pathIntegral_radialOrbit_eq
    (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι)
    {Ham : M → ℝ} {φ : ℝ → ℝ} {R c : ℝ} (hR : 1 ≤ R)
    (hH : ∀ y, R < radialCoord Z W y → Ham y = φ (radialCoord Z W y))
    (hc : R < c) (hφ : DifferentiableAt ℝ φ c)
    {δ : ℝ → M} (hδ : IsMIntegralCurve δ (ω.hamiltonianVectorField Ham))
    (hδc : ∀ t, radialCoord Z W (δ t) = c) :
    pathIntegral α.1 δ 0 1 = -(c * deriv φ c) := by
  have hc1 : 1 < c := hR.trans_lt hc
  have hvel := TauCeti.Manifold.isMIntegralCurve_iff_curveVelocity_eq.mp hδ
  have hopen : IsOpen {y : M | R < liouvilleRadialCoordinate Z W y} :=
    isOpen_lt continuous_const (h.continuous_liouvilleRadialCoordinate h.interior_eq)
  have hconst : ∀ t, α.1 (δ t) (fun _ ↦ Manifold.curveVelocity I δ t) = -(c * deriv φ c) := by
    intro t
    have hrt : liouvilleRadialCoordinate Z W (δ t) = c := hδc t
    have hnotW : δ t ∉ W :=
      (h.one_lt_liouvilleRadialCoordinate_iff h.interior_eq).1 (hrt ▸ hc1)
    have hev : Ham =ᶠ[𝓝 (δ t)] φ ∘ liouvilleRadialCoordinate Z W := by
      filter_upwards [hopen.mem_nhds (by simpa [hrt] using hc)] with y hy
      exact hH y hy
    have happ := h.toIsLiouvilleCompletion.apply_hamiltonianVectorField_of_eventuallyEq
      h.interior_eq hnotW hev (hrt ▸ hφ)
    rw [hrt] at happ
    have hvec : (fun _ : Fin 1 ↦ Manifold.curveVelocity I δ t) =
        ![ω.hamiltonianVectorField Ham (δ t)] :=
      funext fun i ↦ by fin_cases i; exact (hvel t).2
    rw [hvec, happ]
  rw [pathIntegral_def, intervalIntegral.integral_congr fun t _ ↦ hconst t,
    intervalIntegral.integral_const]
  simp

/-- Along an integral curve `δ` of `X_{Ham}` confined to `{r = c}` (`c > R ≥ 1`) where
`Ham = φ ∘ r`, the radial Hamiltonian action equals `c * φ'(c) - φ(c)`. -/
theorem radialHamiltonianAction_eq
    (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι)
    {Ham : M → ℝ} {φ : ℝ → ℝ} {R c : ℝ} (hR : 1 ≤ R)
    (hH : ∀ y, R < radialCoord Z W y → Ham y = φ (radialCoord Z W y))
    (hc : R < c) (hφ : DifferentiableAt ℝ φ c)
    {δ : ℝ → M} (hδ : IsMIntegralCurve δ (ω.hamiltonianVectorField Ham))
    (hδc : ∀ t, radialCoord Z W (δ t) = c) :
    radialHamiltonianAction α Ham δ = c * deriv φ c - φ c := by
  have hpi := pathIntegral_radialOrbit_eq h hR hH hc hφ hδ hδc
  have hval : ∀ t, Ham (δ t) = φ c := fun t ↦ by
    have hrt : radialCoord Z W (δ t) = c := hδc t
    rw [hH (δ t) (hrt ▸ hc), hrt]
  rw [radialHamiltonianAction_def, hpi,
    intervalIntegral.integral_congr fun t _ ↦ hval t, intervalIntegral.integral_const]
  simp

section CompactReebCorresp

variable [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J (⊤ : ℕ∞) S] [CompactSpace S]

/-- When the asymptotic slope `a ≠ 0` of a Hamiltonian linear at infinity is not a Reeb period of
the boundary contact form, all `1`-periodic orbits of `X_G` lie in a compact subset of `M`. -/
theorem exists_isCompact_orbits_of_slope_not_reebPeriod
    (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι)
    {G : M → ℝ} {a : ℝ} (hG : IsLinearAtInfinity Z W G a) (ha : a ≠ 0)
    (hper : ¬∃ γ : ℝ → S, IsMIntegralCurve γ (reebField h) ∧ Function.Periodic γ a) :
    ∃ K : Set M, IsCompact K ∧ ∀ γ : ℝ → M, IsMIntegralCurve γ (ω.hamiltonianVectorField G) →
      Function.Periodic γ 1 → ∀ t, γ t ∈ K :=
  hG.exists_isCompact_forall_mem_of_reebVectorField h.toIsLiouvilleCompletion h.interior_eq
    h.contMDiff_boundary h.mem_frontier h.injective_mfderiv h.finrank_boundary_add_one
    h.injective_boundary h.frontier_subset_range ha hper

/-- **Radial Hamiltonian / Reeb period correspondence and action formula**:
on a Liouville collar completion, for a radial Hamiltonian `Ham` equal to `φ ∘ r` on `{r > R}`
(`R ≥ 1`) at a level `c > R` with `φ'(c) ≠ 0`:
1. `X_{Ham}` pushes back along `s ↦ collarParam Z ι (c, s)` to `-φ'(c) • R_α`;
2. `1`-periodic orbits of `X_{Ham}` on `{r = c}` exist iff `φ'(c)`-periodic Reeb orbits of
   `boundaryContactForm h` exist;
3. every integral curve of `X_{Ham}` on `{r = c}` has action `c φ'(c) - φ(c)`;
4. for any Hamiltonian `G` linear at infinity whose slope `a ≠ 0` is not a Reeb period of
   `boundaryContactForm h`, all `1`-periodic orbits of `X_G` lie in a compact subset of `M`. -/
theorem radialHamiltonian_reebPeriodSlope_corresp
    (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι)
    {Ham : M → ℝ} {φ : ℝ → ℝ} {R c : ℝ} (hR : 1 ≤ R)
    (hH : ∀ y, R < radialCoord Z W y → Ham y = φ (radialCoord Z W y))
    (hc : R < c) (hφ : DifferentiableAt ℝ φ c) (hφc : deriv φ c ≠ 0) :
    (∀ s : S, ω.hamiltonianVectorField Ham (collarParam Z ι (c, s)) =
        (-deriv φ c) • mfderiv J I (fun u ↦ collarParam Z ι (c, u)) s (reebField h s)) ∧
      ((∃ γ : ℝ → M, IsMIntegralCurve γ (ω.hamiltonianVectorField Ham) ∧
          Function.Periodic γ 1 ∧ ∀ t, radialCoord Z W (γ t) = c) ↔
        ∃ γ : ℝ → S, IsMIntegralCurve γ (reebField h) ∧
          Function.Periodic γ (deriv φ c)) ∧
      (∀ δ : ℝ → M, IsMIntegralCurve δ (ω.hamiltonianVectorField Ham) →
        (∀ t, radialCoord Z W (δ t) = c) →
        radialHamiltonianAction α Ham δ = c * deriv φ c - φ c) ∧
      (∀ {G : M → ℝ} {a : ℝ}, IsLinearAtInfinity Z W G a → a ≠ 0 →
        (¬∃ γ : ℝ → S, IsMIntegralCurve γ (reebField h) ∧ Function.Periodic γ a) →
        ∃ K : Set M, IsCompact K ∧ ∀ γ : ℝ → M, IsMIntegralCurve γ (ω.hamiltonianVectorField G) →
          Function.Periodic γ 1 → ∀ t, γ t ∈ K) := by
  have hc1 : 1 < c := hR.trans_lt hc
  refine ⟨fun s ↦ radialHamiltonianVectorField_eq_neg_deriv_reeb h hR hH hc hφ s, ?_,
    fun δ hδ hδc ↦ radialHamiltonianAction_eq h hR hH hc hφ hδ hδc,
    fun hG ha hper ↦ exists_isCompact_orbits_of_slope_not_reebPeriod h hG ha hper⟩
  have h1 := h.toIsLiouvilleCompletion.exists_periodic_hamiltonianVectorField_iff h.interior_eq
    hR hH hc hφ hφc hc1
  have h2 := h.toIsLiouvilleCompletion.exists_periodic_hamiltonianVectorField_iff_reebVectorField
    h.interior_eq h.contMDiff_boundary h.mem_frontier h.injective_mfderiv
    h.finrank_boundary_add_one h.injective_boundary h.frontier_subset_range hc1
      (T := deriv φ c)
  exact h1.trans h2

end CompactReebCorresp

end RadialHamiltonianAction

/-! ### 4. Liouville Subdomain Collar Embeddings and Directed Cofinal Slope Systems -/

section EmbeddingsAndCofinalSlopes

section ExactEmbeddings

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' (⊤ : ℕ∞) M']

/-- **Closed-orbit primitive invariance under exact Liouville embeddings**: if `φ` is an exact
Liouville embedding of `(W, α)` into `(W', α')` (`φ^* α' = α + dh` near `W`), then for any
closed `C¹` loop `γ : ℝ → M` inside `W`, `∫_{φ ∘ γ} α' = ∫_γ α`. -/
theorem exactLiouvilleEmbedding_pathIntegral_closed
    {α : SmoothForm I M ℝ 1} {W : Set M} {α' : SmoothForm I' M' ℝ 1} {W' : Set M'}
    {φ : M → M'} {hprim : M → ℝ} (hφ : IsExactLiouvilleEmbedding α W α' W' φ hprim)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hγW : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W) (hclosed : γ 1 = γ 0) :
    pathIntegral α'.1 (φ ∘ γ) 0 1 = pathIntegral α.1 γ 0 1 := by
  have hev : ∀ᶠ x in 𝓝ˢ W,
      mpullback I I' φ α'.1 x = α.1 x + mextDeriv (RoughForm.ofFunction I hprim) x :=
    hφ.eventually_mpullback_eq
  have hmem := eventually_nhdsSet_iff_forall.mp hev
  rw [← pathIntegral_mpullback α'.1 (fun t _ ↦ hφ.contMDiff.mdifferentiableAt (by simp))
    (fun t _ ↦ (hγ t).mdifferentiableAt one_ne_zero)]
  have hcongr : pathIntegral (mpullback I I' φ α'.1) γ 0 1 =
      pathIntegral (α.1 + mextDeriv (RoughForm.ofFunction I hprim)) γ 0 1 :=
    pathIntegral_congr fun t ht ↦
      (hmem (γ t) (hγW t (by simpa [uIcc_of_le zero_le_one] using ht))).self_of_nhds
  have hdh : IsSmoothForm I 0 (mextDeriv (RoughForm.ofFunction I hprim)) :=
    isSmoothForm_mextDeriv (n := 0) (isSmoothForm_ofFunction_iff.mpr hφ.contMDiff_primitive)
      (by simp)
  have hαint := (α.isSmoothForm.of_le (by simp)).intervalIntegrable_apply_curveVelocity hγ 0 1
  rw [hcongr, pathIntegral_add hαint (hdh.intervalIntegrable_apply_curveVelocity hγ 0 1),
    pathIntegral_mextDeriv_ofFunction (hφ.contMDiff_primitive.of_le (by simp)) hγ 0 1,
    hclosed, sub_self, add_zero]

end ExactEmbeddings

section CollarEmbedding

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {E₁ H₁ S : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {J : ModelWithCorners ℝ E₁ H₁} [J.Boundaryless]
  [TopologicalSpace S] [ChartedSpace H₁ S] [IsManifold J (⊤ : ℕ∞) S] [CompactSpace S]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' (⊤ : ℕ∞) M'] [T2Space M']

/-- **Liouville subdomain collar embedding**: combining `TauCeti.exists_pos_injOn_flowOf_comp` and
`TauCeti.IsExactLiouvilleEmbedding.exists_isOpen_injOn`, for any Liouville collar completion
`(W, ω, α, Z, ι)` and exact Liouville embedding `φ : (W, α) → (W', α')`, there exists `ε > 0`
such that `φ ∘ collarMap Z ι` maps `(-ε, ε) × S` injectively as a local diffeomorphism and open
embedding into `interior W'`. -/
theorem exactLiouvilleEmbedding_collar_openEmbedding
    {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
    {Z : (x : M) → TangentSpace I x} {ι : S → M}
    (h : LiouvilleCollarCompletion (I := I) (J := J) ω α W Z ι)
    {α' : SmoothForm I' M' ℝ 1} {W' : Set M'} {φ : M → M'} {hprim : M → ℝ}
    (hφ : IsExactLiouvilleEmbedding α W α' W' φ hprim) :
    ∃ ε : ℝ, 0 < ε ∧
      MapsTo (φ ∘ collarMap Z ι) (Ioo (-ε) ε ×ˢ univ) (interior W') ∧
      InjOn (φ ∘ collarMap Z ι) (Ioo (-ε) ε ×ˢ univ) ∧
      IsLocalDiffeomorphOn (𝓘(ℝ).prod J) I' (⊤ : ℕ∞) (φ ∘ collarMap Z ι) (Ioo (-ε) ε ×ˢ univ) ∧
      Topology.IsOpenEmbedding
        (fun p : (Ioo (-ε) ε ×ˢ (univ : Set S)) ↦ φ (collarMap Z ι p.1)) := by
  have hZs := h.contMDiff_of_interior_eq h.interior_eq
  have hZα : (mextDeriv α.1).interior Z = α.1 := by rw [h.mextDeriv_eq, h.interior_eq]
  obtain ⟨ε₀, hε₀, _, hinjC, hlocC⟩ := TauCeti.exists_pos_injOn_flowOf_comp hZs
    (h.contMDiff_boundary.of_le (by simp)) h.finrank_boundary_add_one hZα
    (h.toIsLiouvilleCompletion.isContactForm_mpullback h.interior_eq h.contMDiff_boundary
      h.mem_frontier h.injective_mfderiv h.finrank_boundary_add_one) h.injective_boundary
  obtain ⟨U, hUo, hWU, hinjφ, hlocφ⟩ := hφ.exists_isOpen_injOn h.isCompact
  let V : Set M := U ∩ φ ⁻¹' interior W'
  have hVo : IsOpen V := hUo.inter (isOpen_interior.preimage hφ.contMDiff.continuous)
  have hWV : W ⊆ V := subset_inter hWU hφ.mapsTo_interior
  have h0V : ({0} : Set ℝ) ×ˢ (univ : Set S) ⊆ (collarMap Z ι) ⁻¹' V := by
    rintro ⟨t, s⟩ ⟨rfl, -⟩
    exact hWV (by simpa [collarMap_apply] using h.isClosed.frontier_subset (h.mem_frontier s))
  obtain ⟨u, v, hu, -, h0u, hSv, huv⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (hVo.preimage (contMDiff_collarMap h).continuous) h0V
  obtain ⟨δ, hδ, hδu⟩ := Metric.isOpen_iff.mp hu 0 (h0u rfl)
  let ε := min ε₀ δ
  have hε : 0 < ε := lt_min hε₀ hδ
  let O : Set (ℝ × S) := Ioo (-ε) ε ×ˢ univ
  have hOo : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hO_sub₀ : O ⊆ Ioo (-ε₀) ε₀ ×ˢ univ :=
    prod_mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)) Subset.rfl
  have hO_subV : MapsTo (collarMap Z ι) O V := fun p hp ↦ by
    have hp1 : p.1 ∈ u := hδu (by
      simpa [Real.ball_eq_Ioo] using
        Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) hp.1)
    exact huv ⟨hp1, hSv (mem_univ _)⟩
  have hmaps : MapsTo (φ ∘ collarMap Z ι) O (interior W') := fun p hp ↦ (hO_subV hp).2
  have hinj : InjOn (φ ∘ collarMap Z ι) O := by
    intro p hp q hq hpq
    exact hinjC (hO_sub₀ hp) (hO_sub₀ hq)
      (hinjφ (hO_subV hp).1 (hO_subV hq).1 hpq)
  have hloc : IsLocalDiffeomorphOn (𝓘(ℝ).prod J) I' (⊤ : ℕ∞) (φ ∘ collarMap Z ι) O :=
    fun p ↦ IsLocalDiffeomorphAt.comp (K := I') (P := M') (hlocC ⟨p.1, hO_sub₀ p.2⟩)
      (hlocφ ⟨collarMap Z ι p.1, (hO_subV p.2).1⟩)
  refine ⟨ε, hε, hmaps, hinj, hloc, ?_⟩
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hloc.contMDiffOn.continuousOn.domRestrict) hinj.injective ?_
  intro Wsub hWsub
  rw [isOpen_induced_iff] at hWsub
  obtain ⟨G, hGo, rfl⟩ := hWsub
  have himg : (fun p : O ↦ φ (collarMap Z ι p.1)) '' ((Subtype.val : O → ℝ × S) ⁻¹' G) =
      (φ ∘ collarMap Z ι) '' (O ∩ G) := by
    ext y
    constructor
    · rintro ⟨⟨p, hp⟩, hpG, rfl⟩
      exact ⟨p, ⟨hp, hpG⟩, rfl⟩
    · rintro ⟨p, ⟨hpO, hpG⟩, rfl⟩
      exact ⟨⟨p, hpO⟩, hpG, rfl⟩
  rw [himg]
  have hlocOG : IsLocalDiffeomorphOn (𝓘(ℝ).prod J) I' (⊤ : ℕ∞) (φ ∘ collarMap Z ι) (O ∩ G) :=
    fun p ↦ hloc ⟨p.1, p.2.1⟩
  exact hlocOG.isLocalHomeomorphOn.isOpen_image (hOo.inter hGo)

end CollarEmbedding

section CofinalSlopes

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  {Z : (x : M) → TangentSpace I x}

/-- **Smooth radial transition Hamiltonian**: given `1 < R₁ < R₂`, a core value `c₀`, target
slope `s`, and intercept `b₁`, there exists a globally smooth Hamiltonian `H : M → ℝ` equal to
`c₀` on `{r ≤ R₁}`, equal to `s * r + b₁` on `{R₂ ≤ r}`, linear at infinity with slope `s`, and
pointwise a convex combination of `c₀` and `s * r(x) + b₁`. -/
theorem exists_smoothTransition_radialHamiltonian
    (h : IsLiouvilleCompletion (I := I) ω α W) (hZ : RoughForm.interior Z ω.1 = α.1)
    {R₁ R₂ : ℝ} (hR₁ : 1 < R₁) (hR₁₂ : R₁ < R₂) (s c₀ b₁ : ℝ) :
    ∃ Ham : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) Ham ∧
      (∀ x, liouvilleRadialCoordinate Z W x ≤ R₁ → Ham x = c₀) ∧
      (∀ x, R₂ ≤ liouvilleRadialCoordinate Z W x →
        Ham x = s * liouvilleRadialCoordinate Z W x + b₁) ∧
      IsLinearAtInfinity Z W Ham s ∧
      (∀ x, ∃ τ ∈ Icc (0 : ℝ) 1,
        Ham x = (1 - τ) * c₀ + τ * (s * liouvilleRadialCoordinate Z W x + b₁)) := by
  have hr := h.continuous_liouvilleRadialCoordinate hZ
  have hΔ : 0 < R₂ - R₁ := sub_pos.2 hR₁₂
  let τfn : ℝ → ℝ := fun u ↦ Real.smoothTransition ((u - R₁) / (R₂ - R₁))
  let φ : ℝ → ℝ := fun u ↦ (1 - τfn u) * c₀ + τfn u * (s * u + b₁)
  have hτ_smooth : ContDiff ℝ (⊤ : ℕ∞) τfn :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (R₂ - R₁))
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
    ((contDiff_const.sub hτ_smooth).mul contDiff_const).add
      (hτ_smooth.mul ((contDiff_const.mul contDiff_id).add contDiff_const))
  have hφ_low : ∀ u ≤ R₁, φ u = c₀ := fun u hu ↦ by
    have h0 : τfn u = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hu) hΔ.le)
    simp [φ, h0]
  have hφ_high : ∀ u, R₂ ≤ u → φ u = s * u + b₁ := fun u hu ↦ by
    have h1 : τfn u = 1 := Real.smoothTransition.one_of_one_le
      (by rw [le_div_iff₀ hΔ]; linarith)
    simp [φ, h1]
  refine ⟨φ ∘ liouvilleRadialCoordinate Z W, fun x ↦ ?_,
    fun x hx ↦ hφ_low _ hx, fun x hx ↦ hφ_high _ hx, ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ W
    · have hrx : liouvilleRadialCoordinate Z W x < R₁ := by
        rw [(h.liouvilleRadialCoordinate_eq_one_iff hZ).2 hx]
        exact hR₁
      refine contMDiffAt_const (c := c₀).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hr continuous_const).mem_nhds hrx] with y hy
      exact hφ_low _ hy.le
    · exact hφ_smooth.contDiffAt.comp_contMDiffAt
        (h.contMDiffAt_liouvilleRadialCoordinate hZ hx)
  · exact (h.isLinearAtInfinity_iff hZ).2 ⟨R₂, b₁, fun x hx ↦ hφ_high _ hx⟩
  · exact ⟨τfn (liouvilleRadialCoordinate Z W x),
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩

/-- **Cofinal slope domination**: for any continuous Hamiltonian `G` linear at infinity with slope
`a₀` and any strictly larger target slope `s > a₀`, there exists a smooth radial Hamiltonian `H`
linear at infinity with slope `s` (`H = s * r + b` for large `r`) dominating `G` everywhere:
`∀ x, G x ≤ H x`. -/
theorem cofinalRadialSlope_dominates
    (h : IsLiouvilleCompletion (I := I) ω α W) (hZ : RoughForm.interior Z ω.1 = α.1)
    {G : M → ℝ} {a₀ s : ℝ} (hGc : Continuous G) (hG : IsLinearAtInfinity Z W G a₀)
    (has : a₀ < s) :
    ∃ Ham : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) Ham ∧
      IsLinearAtInfinity Z W Ham s ∧
      (∃ R b : ℝ, ∀ x, R ≤ liouvilleRadialCoordinate Z W x →
        Ham x = s * liouvilleRadialCoordinate Z W x + b) ∧
      (∀ x, G x ≤ Ham x) := by
  obtain ⟨R₀, b₀, hb₀⟩ := (h.isLinearAtInfinity_iff hZ).1 hG
  let R₁ := max R₀ 2
  let R₂ := R₁ + 1
  have hR₁ : 1 < R₁ := by linarith [le_max_right R₀ 2]
  have hR₁₂ : R₁ < R₂ := lt_add_one R₁
  have hK_cpt : IsCompact {x : M | liouvilleRadialCoordinate Z W x ≤ R₁} :=
    h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R₁
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ x, liouvilleRadialCoordinate Z W x ≤ R₁ → G x ≤ M₀ := by
    by_cases hne : ({x : M | liouvilleRadialCoordinate Z W x ≤ R₁}).Nonempty
    · obtain ⟨M₀, hM₀⟩ := (hK_cpt.image hGc).bddAbove
      exact ⟨M₀, fun x hx ↦ hM₀ (mem_image_of_mem G hx)⟩
    · refine ⟨0, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  let C := max M₀ (max (a₀ * R₁ + b₀) (a₀ * R₂ + b₀))
  let b₁ := b₀ - (s - a₀) * R₁
  obtain ⟨Ham, hHs, hHlow, hHhigh, hHlin, hHconv⟩ :=
    exists_smoothTransition_radialHamiltonian h hZ hR₁ hR₁₂ s C b₁
  refine ⟨Ham, hHs, hHlin, ⟨R₂, b₁, hHhigh⟩, fun x ↦ ?_⟩
  rcases le_or_gt (liouvilleRadialCoordinate Z W x) R₁ with hx1 | hx1
  · rw [hHlow x hx1]
    exact (hM₀ x hx1).trans (le_max_left _ _)
  · have hGx : G x = a₀ * liouvilleRadialCoordinate Z W x + b₀ :=
      hb₀ x ((le_max_left R₀ 2).trans hx1.le)
    have hsb : G x ≤ s * liouvilleRadialCoordinate Z W x + b₁ := by
      rw [hGx]
      have hpos : 0 ≤ (s - a₀) * (liouvilleRadialCoordinate Z W x - R₁) :=
        mul_nonneg (sub_pos.2 has).le (sub_pos.2 hx1).le
      linarith
    rcases le_or_gt R₂ (liouvilleRadialCoordinate Z W x) with hx2 | hx2
    · rw [hHhigh x hx2]
      exact hsb
    · have hGC : G x ≤ C := by
        rw [hGx]
        have hlin : a₀ * liouvilleRadialCoordinate Z W x + b₀ ≤
            max (a₀ * R₁ + b₀) (a₀ * R₂ + b₀) := by
          rcases le_total 0 a₀ with ha0 | ha0
          · exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hx2.le ha0) le_rfl)
              (le_max_right _ _)
          · exact le_trans (add_le_add (mul_le_mul_of_nonpos_left hx1.le ha0) le_rfl)
              (le_max_left _ _)
        exact hlin.trans (le_max_right _ _)
      obtain ⟨τ, ⟨hτ0, hτ1⟩, hτeq⟩ := hHconv x
      rw [hτeq]
      nlinarith

/-- **Directedness of cofinal radial slopes**: for any two continuous Hamiltonians `G₁, G₂` linear
at infinity with slopes `a₁, a₂` and any target slope `s > max a₁ a₂`, there exists a smooth
radial Hamiltonian `H` linear at infinity with slope `s` dominating both `G₁` and `G₂`. -/
theorem cofinalRadialSlope_dominates_pair
    (h : IsLiouvilleCompletion (I := I) ω α W) (hZ : RoughForm.interior Z ω.1 = α.1)
    {G₁ G₂ : M → ℝ} {a₁ a₂ s : ℝ} (hG₁c : Continuous G₁) (hG₂c : Continuous G₂)
    (hG₁ : IsLinearAtInfinity Z W G₁ a₁) (hG₂ : IsLinearAtInfinity Z W G₂ a₂)
    (has : max a₁ a₂ < s) :
    ∃ Ham : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) Ham ∧
      IsLinearAtInfinity Z W Ham s ∧
      ∀ x, G₁ x ≤ Ham x ∧ G₂ x ≤ Ham x := by
  obtain ⟨R₁, b₁, hb₁⟩ := (h.isLinearAtInfinity_iff hZ).1 hG₁
  obtain ⟨R₂, b₂, hb₂⟩ := (h.isLinearAtInfinity_iff hZ).1 hG₂
  let Rstar := max (max R₁ R₂) 2
  let Rtop := Rstar + 1
  have hRstar : 1 < Rstar := by linarith [le_max_right (max R₁ R₂) 2]
  have hRtop : Rstar < Rtop := lt_add_one Rstar
  let a := max a₁ a₂
  let b := max b₁ b₂
  have hK_cpt : IsCompact {x : M | liouvilleRadialCoordinate Z W x ≤ Rstar} :=
    h.isCompact_setOf_liouvilleRadialCoordinate_le hZ Rstar
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ,
      ∀ x, liouvilleRadialCoordinate Z W x ≤ Rstar → max (G₁ x) (G₂ x) ≤ M₀ := by
    by_cases hne : ({x : M | liouvilleRadialCoordinate Z W x ≤ Rstar}).Nonempty
    · obtain ⟨M₀, hM₀⟩ := (hK_cpt.image (hG₁c.max hG₂c)).bddAbove
      exact ⟨M₀, fun x hx ↦ hM₀ (mem_image_of_mem (fun y ↦ max (G₁ y) (G₂ y)) hx)⟩
    · refine ⟨0, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  let C := max M₀ (max (a * Rstar + b) (a * Rtop + b))
  let bint := b - (s - a) * Rstar
  obtain ⟨Ham, hHs, hHlow, hHhigh, hHlin, hHconv⟩ :=
    exists_smoothTransition_radialHamiltonian h hZ hRstar hRtop s C bint
  refine ⟨Ham, hHs, hHlin, fun x ↦ ?_⟩
  suffices hmax : max (G₁ x) (G₂ x) ≤ Ham x from ⟨(le_max_left _ _).trans hmax,
    (le_max_right _ _).trans hmax⟩
  rcases le_or_gt (liouvilleRadialCoordinate Z W x) Rstar with hx1 | hx1
  · rw [hHlow x hx1]
    exact (hM₀ x hx1).trans (le_max_left _ _)
  · have hr_nonneg : 0 ≤ liouvilleRadialCoordinate Z W x :=
      zero_le_one.trans (one_le_liouvilleRadialCoordinate Z W x)
    have hle₁ : G₁ x ≤ a * liouvilleRadialCoordinate Z W x + b := by
      rw [hb₁ x ((le_max_left R₁ R₂ |>.trans (le_max_left _ _)).trans hx1.le)]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_nonneg) (le_max_left _ _)
    have hle₂ : G₂ x ≤ a * liouvilleRadialCoordinate Z W x + b := by
      rw [hb₂ x ((le_max_right R₁ R₂ |>.trans (le_max_left _ _)).trans hx1.le)]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hr_nonneg)
        (le_max_right _ _)
    have hGmax : max (G₁ x) (G₂ x) ≤ a * liouvilleRadialCoordinate Z W x + b :=
      max_le hle₁ hle₂
    have hsb : a * liouvilleRadialCoordinate Z W x + b ≤
        s * liouvilleRadialCoordinate Z W x + bint := by
      have hpos : 0 ≤ (s - a) * (liouvilleRadialCoordinate Z W x - Rstar) :=
        mul_nonneg (sub_pos.2 has).le (sub_pos.2 hx1).le
      linarith
    rcases le_or_gt Rtop (liouvilleRadialCoordinate Z W x) with hx2 | hx2
    · rw [hHhigh x hx2]
      exact hGmax.trans hsb
    · have hGC : a * liouvilleRadialCoordinate Z W x + b ≤ C := by
        have hlin : a * liouvilleRadialCoordinate Z W x + b ≤
            max (a * Rstar + b) (a * Rtop + b) := by
          rcases le_total 0 a with ha0 | ha0
          · exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hx2.le ha0) le_rfl)
              (le_max_right _ _)
          · exact le_trans (add_le_add (mul_le_mul_of_nonpos_left hx1.le ha0) le_rfl)
              (le_max_left _ _)
        exact hlin.trans (le_max_right _ _)
      obtain ⟨τ, ⟨hτ0, hτ1⟩, hτeq⟩ := hHconv x
      rw [hτeq]
      exact hGmax.trans (by nlinarith)

end CofinalSlopes

end EmbeddingsAndCofinalSlopes

/-! ### 5. Stein Radial Plurisubharmonic `-d^c φ` Liouville Structures -/

section SteinLiouville

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) (⊤ : ℕ∞) V]

/-- The Stein Liouville `1`-form associated to a smooth real function `φ : V → ℝ`, defined via
`TauCeti`'s `dC = i(∂bar - ∂) = -d ∘ J` so that `θ_φ(v) = -dφ(I • v)` (matching the textbook
Stein Liouville primitive `-d^c φ` with `d^c = d ∘ J`). -/
def steinLiouvilleForm (φ : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), V; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm 𝓘(ℝ, E) V ℝ 1 :=
  SmoothForm.mapCoeff Complex.reCLM
    ((SmoothAlmostComplexStructure.ofComplexManifold E V).dC
      (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ)))

/-- Pointwise evaluation of the Stein Liouville `1`-form:
`(steinLiouvilleForm φ).1 x ![v] = -dφ_x(J_x v)`. -/
@[simp, grind =]
theorem steinLiouvilleForm_apply (φ : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), V; 𝓘(ℝ, ℝ), ℝ⟯)
    (x : V) (v : TangentSpace 𝓘(ℝ, E) x) :
    (steinLiouvilleForm φ).1 x ![v] =
      -mvfderiv 𝓘(ℝ, E) φ x (SmoothAlmostComplexStructure.ofComplexManifold E V x v) := by
  let f : SmoothForm 𝓘(ℝ, E) V ℂ 0 :=
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ)
  have hf_val : (fun y ↦ f.1 y 0) = Complex.ofRealCLM ∘ φ := by funext y; simp [f]
  have hd (w : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ f.1 y 0) x w = (mvfderiv 𝓘(ℝ, E) φ x w : ℂ) := by
    rw [hf_val]
    exact Complex.ofRealCLM.mvfderiv_comp_apply (φ.contMDiff.mdifferentiableAt (by simp)) w
  change (SmoothForm.mapCoeff Complex.reCLM
    ((SmoothAlmostComplexStructure.ofComplexManifold E V).dC f)).1 x ![v] = _
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    SmoothAlmostComplexStructure.dC_apply]
  simp only [SmoothForm.smul_toRoughForm, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply]
  rw [SmoothAlmostComplexStructure.delBar_apply_apply,
    SmoothAlmostComplexStructure.del_apply_apply, hd, hd]
  have hcalc : Complex.I • ((2 : ℂ)⁻¹ • ((mvfderiv 𝓘(ℝ, E) φ x v : ℂ) +
      Complex.I • (mvfderiv 𝓘(ℝ, E) φ x
        (SmoothAlmostComplexStructure.ofComplexManifold E V x v) : ℂ)) -
    (2 : ℂ)⁻¹ • ((mvfderiv 𝓘(ℝ, E) φ x v : ℂ) -
      Complex.I • (mvfderiv 𝓘(ℝ, E) φ x
        (SmoothAlmostComplexStructure.ofComplexManifold E V x v) : ℂ))) =
    -((mvfderiv 𝓘(ℝ, E) φ x
        (SmoothAlmostComplexStructure.ofComplexManifold E V x v) : ℝ) : ℂ) := by
    simp only [smul_eq_mul]; ring_nf; simp [Complex.I_sq]
  rw [hcalc, Complex.reCLM_apply, Complex.neg_re, Complex.ofReal_re]

/-- Exterior derivative formula for `steinLiouvilleForm φ` on tangent vectors `(v, w)`. -/
theorem mextDerivₗ_steinLiouvilleForm_eval₂
    (φ : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), V; 𝓘(ℝ, ℝ), ℝ⟯)
    (x : V) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (mextDerivₗ 𝓘(ℝ, E) 1 (steinLiouvilleForm φ)).eval₂ x v w =
      criticalHessian 𝓘(ℝ, E) φ x w
          (SmoothAlmostComplexStructure.ofComplexManifold E V x v) -
        criticalHessian 𝓘(ℝ, E) φ x v
          (SmoothAlmostComplexStructure.ofComplexManifold E V x w) := by
  let L : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
  let θ₀ : E → E [⋀^Fin 1]→L[ℝ] ℝ := fun z ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ 0
      (-(fderiv ℝ (φ ∘ (chartAt E x).symm) z).comp L)
  have hθ_eq : RoughForm.inChartAt (steinLiouvilleForm φ).1 x =ᶠ[𝓝 (chartAt E x x)] θ₀ := by
    filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz
    have hDc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) (⊤ : ℕ∞) (chartAt E x).symm z :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (n := (⊤ : ℕ∞)) z hz).contMDiffAt
        ((chartAt E x).open_target.mem_nhds hz)
    have hD : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x).symm z :=
      hDc.mdifferentiableAt (by simp)
    have hDR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z := by
      have hDcR : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) (⊤ : ℕ∞) (chartAt E x).symm z := by
        simpa using hDc.restrictScalars ℝ
      exact hDcR.mdifferentiableAt (by simp)
    have hφd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) φ ((chartAt E x).symm z) :=
      φ.contMDiff.mdifferentiableAt (by simp)
    ext u
    have hu : u = ![u 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hu, RoughForm.inChartAt_apply]
    simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
    let dfz : E →L[ℝ] TangentSpace 𝓘(ℝ, E) ((chartAt E x).symm z) :=
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z
    have hcomm : SmoothAlmostComplexStructure.ofComplexManifold E V ((chartAt E x).symm z)
        (dfz (u 0)) = dfz (L (u 0)) := by
      have hc := (isPseudoholomorphicAt_ofComplexManifold_iff.mpr hD)
      have hc' := (isPseudoholomorphicAt_iff_mfderiv.mp hc).2 (u 0)
      dsimp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hc'
      have hE : SmoothAlmostComplexStructure.ofComplexManifold E E z (u 0) = L (u 0) := by
        simpa [L] using SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) z (u 0)
      exact hc'.symm.trans (congrArg dfz hE)
    have hvec : (fun i : Fin 1 ↦ dfz (![u 0] i)) = ![dfz (u 0)] :=
      funext fun i ↦ by fin_cases i; rfl
    change (steinLiouvilleForm φ).1 ((chartAt E x).symm z) (fun i : Fin 1 ↦ dfz (![u 0] i)) =
      θ₀ z ![u 0]
    rw [hvec, steinLiouvilleForm_apply, hcomm]
    change -mvfderiv 𝓘(ℝ, E) φ ((chartAt E x).symm z)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z
        ((NormedSpace.fromTangentSpace z).symm (L (u 0)))) = θ₀ z ![u 0]
    rw [← mvfderiv_comp_apply z hφd hDR, TauCeti.mvfderiv_eq_fderiv_apply,
      NormedSpace.fromTangentSpace_symm_apply]
    simp [θ₀, L]
  have hφ2 : ContDiffAt ℝ 2 (φ ∘ (chartAt E x).symm) (chartAt E x x) :=
    ((φ.contMDiff x).of_le (by simp)).contDiffAt_comp_chartAt_symm
  have hfd : DifferentiableAt ℝ (fderiv ℝ (φ ∘ (chartAt E x).symm)) (chartAt E x x) :=
    (hφ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdiff : DifferentiableAt ℝ θ₀ (chartAt E x x) := by
    let C : (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
        (ι := Fin 1) 0).toContinuousLinearEquiv
    let R : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.precomp ℝ L
    exact (C.comp (-R)).differentiableAt.comp (chartAt E x x) hfd
  have hcomp (a : E) : (fun z ↦ θ₀ z fun _ ↦ a) =
      -fun z ↦ fderiv ℝ (φ ∘ (chartAt E x).symm) z (L a) := by funext z; simp [θ₀]
  have hderiv_eval (a b : E) :
      fderiv ℝ (fun z ↦ θ₀ z fun _ ↦ a) (chartAt E x x) b =
        -fderiv ℝ (fderiv ℝ (φ ∘ (chartAt E x).symm)) (chartAt E x x) b (L a) := by
    rw [hcomp, fderiv_neg, neg_apply, fderiv_clm_apply hfd (differentiableAt_const _)]; simp
  rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, mextDeriv_def]
  simp only [extChartAt_model_apply_eq_chartAt_apply, modelWithCornersSelf_coe, range_id,
    extDerivWithin_univ]
  rw [hθ_eq.extDeriv_eq]
  let vE : E := v; let wE : E := w
  change extDeriv θ₀ (chartAt E x x) ![vE, wE] = _
  rw [extDeriv_apply_pair_of_differentiableAt hdiff vE wE, hderiv_eval wE vE, hderiv_eval vE wE]
  have h1 : fderiv ℝ (fderiv ℝ (φ ∘ (chartAt E x).symm)) (chartAt E x x) vE (L wE) =
      criticalHessian 𝓘(ℝ, E) φ x v
        (SmoothAlmostComplexStructure.ofComplexManifold E V x w) := by
    rw [TauCeti.fderiv_fderiv_comp_chartAt_symm]
    have hwJ : (L wE : E) = SmoothAlmostComplexStructure.ofComplexManifold E V x w :=
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x w).symm
    exact congrArg (fun a : E ↦ criticalHessian 𝓘(ℝ, E) φ x v a) hwJ
  have h2 : fderiv ℝ (fderiv ℝ (φ ∘ (chartAt E x).symm)) (chartAt E x x) wE (L vE) =
      criticalHessian 𝓘(ℝ, E) φ x w
        (SmoothAlmostComplexStructure.ofComplexManifold E V x v) := by
    rw [TauCeti.fderiv_fderiv_comp_chartAt_symm]
    have hvJ : (L vE : E) = SmoothAlmostComplexStructure.ofComplexManifold E V x v :=
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x v).symm
    exact congrArg (fun a : E ↦ criticalHessian 𝓘(ℝ, E) φ x w a) hvJ
  rw [h1, h2]; ring

/-- On `(v, J_x v)`, the exterior derivative of `steinLiouvilleForm φ` equals
`4 * (manifoldLeviForm E φ x v v).re`. -/
theorem mextDerivₗ_steinLiouvilleForm_eval₂_I
    (φ : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), V; 𝓘(ℝ, ℝ), ℝ⟯)
    (x : V) (v : TangentSpace 𝓘(ℝ, E) x) :
    (mextDerivₗ 𝓘(ℝ, E) 1 (steinLiouvilleForm φ)).eval₂ x v
        (SmoothAlmostComplexStructure.ofComplexManifold E V x v) =
      4 * (manifoldLeviForm E φ x v v).re := by
  let vE : E := v
  have hbase := mextDerivₗ_steinLiouvilleForm_eval₂ φ x v
    (SmoothAlmostComplexStructure.ofComplexManifold E V x v)
  have hvJ : SmoothAlmostComplexStructure.ofComplexManifold E V x v = Complex.I • vE :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x v
  have hJJ : SmoothAlmostComplexStructure.ofComplexManifold E V x
      (SmoothAlmostComplexStructure.ofComplexManifold E V x v) = -vE := by
    rw [hvJ, SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x (Complex.I • vE),
      smul_smul, Complex.I_mul_I, neg_one_smul]
  have hA : criticalHessian 𝓘(ℝ, E) φ x
      (SmoothAlmostComplexStructure.ofComplexManifold E V x v)
      (SmoothAlmostComplexStructure.ofComplexManifold E V x v) =
      criticalHessian 𝓘(ℝ, E) φ x (Complex.I • vE) (Complex.I • vE) :=
    congrArg₂ (fun a b : E ↦ criticalHessian 𝓘(ℝ, E) φ x a b) hvJ hvJ
  have hB : criticalHessian 𝓘(ℝ, E) φ x v
      (SmoothAlmostComplexStructure.ofComplexManifold E V x
        (SmoothAlmostComplexStructure.ofComplexManifold E V x v)) =
      -(criticalHessian 𝓘(ℝ, E) φ x vE vE) := by
    have h1 : criticalHessian 𝓘(ℝ, E) φ x v
        (SmoothAlmostComplexStructure.ofComplexManifold E V x
          (SmoothAlmostComplexStructure.ofComplexManifold E V x v)) =
        criticalHessian 𝓘(ℝ, E) φ x vE (-vE) :=
      congrArg (fun a : E ↦ criticalHessian 𝓘(ℝ, E) φ x vE a) hJJ
    exact h1.trans (map_neg (criticalHessian 𝓘(ℝ, E) φ x vE) vE)
  rw [hbase, hA, hB, show manifoldLeviForm E φ x v v = manifoldLeviForm E φ x vE vE from rfl,
    re_manifoldLeviForm_apply]
  ring

/-- The Stein `2`-form `ω_φ = d(-d^c φ) = d(steinLiouvilleForm φ)` associated to a smooth real
function `φ : V → ℝ` on a complex manifold. -/
def steinSymplecticForm (φ : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), V; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothTwoForm 𝓘(ℝ, E) V :=
  mextDerivₗ 𝓘(ℝ, E) 1 (steinLiouvilleForm φ)

/-- Definitional equality for `steinSymplecticForm`. -/
theorem steinSymplecticForm_def (φ : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), V; 𝓘(ℝ, ℝ), ℝ⟯) :
    steinSymplecticForm φ = mextDerivₗ 𝓘(ℝ, E) 1 (steinLiouvilleForm φ) := (rfl)

/-- Evaluation of `steinSymplecticForm φ` on `(v, w)`. -/
theorem steinSymplecticForm_eval₂ (φ : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), V; 𝓘(ℝ, ℝ), ℝ⟯)
    (x : V) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (steinSymplecticForm φ).eval₂ x v w =
      criticalHessian 𝓘(ℝ, E) φ x w
          (SmoothAlmostComplexStructure.ofComplexManifold E V x v) -
        criticalHessian 𝓘(ℝ, E) φ x v
          (SmoothAlmostComplexStructure.ofComplexManifold E V x w) :=
  mextDerivₗ_steinLiouvilleForm_eval₂ φ x v w

/-- On `(v, J v)`, `steinSymplecticForm φ` evaluates to `4 Re(L_φ(v, v))`. -/
theorem steinSymplecticForm_eval₂_I (φ : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), V; 𝓘(ℝ, ℝ), ℝ⟯)
    (x : V) (v : TangentSpace 𝓘(ℝ, E) x) :
    (steinSymplecticForm φ).eval₂ x v
        (SmoothAlmostComplexStructure.ofComplexManifold E V x v) =
      4 * (manifoldLeviForm E φ x v v).re :=
  mextDerivₗ_steinLiouvilleForm_eval₂_I φ x v

/-- `steinSymplecticForm φ` is always `d`-closed. -/
theorem steinSymplecticForm_isClosed (φ : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), V; 𝓘(ℝ, ℝ), ℝ⟯) :
    (steinSymplecticForm φ).IsClosed :=
  SmoothForm.isClosed_mextDerivₗ (steinLiouvilleForm φ)

/-- If `φ` is strictly plurisubharmonic everywhere on `V`, then `steinSymplecticForm φ` tames the
canonical almost complex structure `ofComplexManifold E V`. -/
theorem steinSymplecticForm_tames_of_strictlyPlurisubharmonic
    {φ : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), V; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : ∀ x : V, IsManifoldStrictlyPlurisubharmonicAt E φ x) :
    (steinSymplecticForm φ).Tames (SmoothAlmostComplexStructure.ofComplexManifold E V) := by
  rw [SmoothTwoForm.tames_iff]
  intro x v hv
  rw [steinSymplecticForm_eval₂_I]
  have hpos := isManifoldStrictlyPlurisubharmonicAt_iff.mp (hφ x) v hv
  linarith

/-- If `φ` is strictly plurisubharmonic everywhere on `V`, then `steinSymplecticForm φ` is a
symplectic form on `V`. -/
theorem steinSymplecticForm_isSymplectic_of_strictlyPlurisubharmonic
    {φ : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), V; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : ∀ x : V, IsManifoldStrictlyPlurisubharmonicAt E φ x) :
    (steinSymplecticForm φ).IsSymplectic :=
  ⟨steinSymplecticForm_isClosed φ,
    (steinSymplecticForm_tames_of_strictlyPlurisubharmonic hφ).isNondegenerate⟩

end SteinLiouville

/-! ### 6. Non-Vacuity Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- Standard linear symplectic form on `EuclideanSpace ℝ (Fin 2)` transported from
`TauCeti.stdSymplecticForm` on `EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)`. -/
def stdEuclideanSymplecticForm : SymplecticForm (EuclideanSpace ℝ (Fin 2)) :=
  (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 1))).transport
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 1)).symm.toLinearEquiv

/-- Explicit coordinate formula for `stdEuclideanSymplecticForm`. -/
@[simp]
theorem stdEuclideanSymplecticForm_apply (u w : EuclideanSpace ℝ (Fin 2)) :
    stdEuclideanSymplecticForm u w = u 0 * w 1 - u 1 * w 0 := by
  have h1 : ∀ x : EuclideanSpace ℝ (Fin 2),
      ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 1)).symm.toLinearEquiv.symm x).1
        0 = x 0 := fun _ ↦ rfl
  have h2 : ∀ x : EuclideanSpace ℝ (Fin 2),
      ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 1)).symm.toLinearEquiv.symm x).2
        0 = x 1 := fun _ ↦ rfl
  simp only [stdEuclideanSymplecticForm, SymplecticForm.transport_apply, stdSymplecticForm_apply,
    PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, h1, h2]
  ring

private theorem radialField_complete_and_flow {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] :
    let Z : (x : V) → TangentSpace 𝓘(ℝ, V) x := fun x ↦ (2⁻¹ : ℝ) • x
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent (⊤ : ℕ∞) (T% Z) ∧
      IsCompleteVectorField (I := 𝓘(ℝ, V)) Z ∧
      ∀ (t : ℝ) (x : V), flowOf (I := 𝓘(ℝ, V)) Z t x = Real.exp (t / 2) • x := by
  intro Z
  have hZ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent (⊤ : ℕ∞) (T% Z) :=
    contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_const.smul contDiff_id)
  have hcurve (x : V) :
      IsMIntegralCurve (I := 𝓘(ℝ, V)) (fun t : ℝ ↦ Real.exp (t / 2) • x) Z := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t := by
      simpa using ((hasDerivAt_id t).div_const 2).exp
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2) • x) ((2⁻¹ : ℝ) • (Real.exp (t / 2) • x))
        t := by
      simpa [smul_smul, mul_comm, one_div] using h1.smul_const x
    exact h2.hasFDerivAt.hasMFDerivAt
  have hcomp : IsCompleteVectorField Z := by
    rw [isCompleteVectorField_iff_exists_isMIntegralCurve (hZ.of_le (by simp))]
    exact fun x ↦ ⟨fun t ↦ Real.exp (t / 2) • x, by simp, hcurve x⟩
  refine ⟨hZ, hcomp, fun t x ↦ ?_⟩
  simpa using flowOf_eq_of_isMIntegralCurve (hZ.of_le (by simp)) (hcurve x) t

/-- **Positive witness**: the Euclidean closed unit disk in `EuclideanSpace ℝ (Fin 2)`, equipped
with `stdEuclideanSymplecticForm.constSmooth`, `stdEuclideanSymplecticForm.radialPrimitive`,
outward radial field `Z(x) = 2⁻¹ • x`, and unit circle `sphere 0 1`, is a
`LiouvilleCollarCompletion`. -/
theorem liouvilleCollarCompletion_euclideanTwoUnitDisk :
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
      ⟨by simp⟩
    LiouvilleCollarCompletion (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (J := 𝓡 1)
      stdEuclideanSymplecticForm.constSmooth
      stdEuclideanSymplecticForm.radialPrimitive
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2⁻¹ : ℝ) • x)
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  let σ := stdEuclideanSymplecticForm
  let Z : (x : EuclideanSpace ℝ (Fin 2)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
    fun x ↦ (2⁻¹ : ℝ) • x
  obtain ⟨hZ, hcomp, hflow⟩ := radialField_complete_and_flow (V := EuclideanSpace ℝ (Fin 2))
  have hnd : σ.constSmooth.IsNondegenerate :=
    (SymplecticForm.isSymplectic_constSmooth σ).isNondegenerate
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ 1} := by
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq]
    constructor <;> intro hx <;> nlinarith [norm_nonneg x]
  have hcompl : IsLiouvilleCompletion σ.constSmooth σ.radialPrimitive
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    refine ⟨⟨hnd, σ.mextDeriv_radialPrimitive, isCompact_closedBall 0 1,
        by simp [ModelWithCorners.interior_eq_univ], Z, hZ, σ.constSmooth_interior_two_inv_smul,
        fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2, 1, continuous_norm.pow 2, hball,
        fun x hx ↦ ?_⟩,
      Z, σ.constSmooth_interior_two_inv_smul, hcomp, fun x ↦ ?_⟩
    · refine ⟨(contDiff_norm_sq ℝ).contMDiff.contMDiffAt, ?_⟩
      rw [mvfderiv_eq_fderiv_apply, fderiv_norm_sq_apply]
      simp only [Z, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
        inner_smul_right, real_inner_self_eq_norm_sq, hx]
      norm_num
    · refine ⟨-2 * Real.log (‖x‖ + 1), ?_⟩
      have hpos : 0 < ‖x‖ + 1 := by linarith [norm_nonneg x]
      rw [hflow, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _),
        show (-2 * Real.log (‖x‖ + 1)) / 2 = -Real.log (‖x‖ + 1) by ring,
        Real.exp_neg, Real.exp_log hpos, inv_mul_le_iff₀ hpos, mul_one]
      linarith
  have hfront : frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    frontier_closedBall 0 one_ne_zero
  refine ⟨hcompl, σ.constSmooth_interior_two_inv_smul, contMDiff_coe_sphere,
    fun s ↦ by rw [hfront]; exact s.2, fun s v w hvw ↦ ?_, by simp,
    Subtype.val_injective, ?_⟩
  · apply injective_mvfderiv_subtypeVal_sphere (n := 1) s
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply, hvw]
  · intro x hx
    rw [hfront] at hx; exact ⟨⟨x, hx⟩, rfl⟩

/-- The canonical quadratic potential `φ(z) = ‖z‖^2 / 4` on `ℂ`. -/
def steinQuadraticPotential : C^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z : ℂ ↦ ‖z‖ ^ 2 / 4, (((contDiff_norm_sq ℝ).div_const 4).of_le le_top).contMDiff⟩

/-- **Positive Stein witness**: `steinQuadraticPotential` is strictly plurisubharmonic at every
point of `ℂ`. -/
theorem steinQuadraticPotential_strictlyPlurisubharmonic (z : ℂ) :
    IsManifoldStrictlyPlurisubharmonicAt ℂ steinQuadraticPotential z := by
  have hbase : IsStrictlyPlurisubharmonicAt (fun y : ℂ ↦ ‖y - 0‖ ^ 2) z :=
    isStrictlyPlurisubharmonicAt_norm_sq_sub_comp contDiffAt_id (by simp [Function.Injective])
  have hcomp : IsStrictlyPlurisubharmonicAt ((fun t : ℝ ↦ t / 4) ∘ fun y : ℂ ↦ ‖y - 0‖ ^ 2) z :=
    hbase.scalar_comp ((contDiffAt_id.div_const 4).of_le le_top)
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le le_top)
      (by simp) (by
        have h1 : deriv (fun t : ℝ ↦ t / 4) = fun _ ↦ (4⁻¹ : ℝ) := by
          funext t; simp [div_eq_mul_inv]
        rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_const'])
  have heq : (steinQuadraticPotential : ℂ → ℝ) =
      ((fun t : ℝ ↦ t / 4) ∘ fun y : ℂ ↦ ‖y - 0‖ ^ 2) := by
    funext y; simp [steinQuadraticPotential]
  rw [isManifoldStrictlyPlurisubharmonicAt_iff, heq, manifoldLeviForm_eq_leviForm]
  exact isStrictlyPlurisubharmonicAt_iff.mp hcomp

/-- **Positive Stein witness**: `steinSymplecticForm steinQuadraticPotential` is symplectic on `ℂ`.
-/
theorem steinSymplecticForm_steinQuadraticPotential_isSymplectic :
    (steinSymplecticForm steinQuadraticPotential).IsSymplectic :=
  steinSymplecticForm_isSymplectic_of_strictlyPlurisubharmonic
    steinQuadraticPotential_strictlyPlurisubharmonic

/-- **Negative sharpness witness**: a constant potential `φ ≡ c` on `ℂ` has vanishing Stein form
`steinSymplecticForm φ = 0`. -/
theorem steinSymplecticForm_const_eq_zero (c : ℝ) :
    steinSymplecticForm
        (ContMDiffMap.const c : C^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯) = 0 := by
  apply SmoothBundleForm.ext_eval₂
  intro x v w
  rw [steinSymplecticForm_eval₂]
  have hconst : ((ContMDiffMap.const c :
      C^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯) : ℂ → ℝ) = fun _ ↦ c := rfl
  let v0 : ℂ := v; let w0 : ℂ := w
  let Jv : ℂ := (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ).toEndomorphism x v
  let Jw : ℂ := (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ).toEndomorphism x w
  have hz (a b : ℂ) : criticalHessian 𝓘(ℝ, ℂ)
      (ContMDiffMap.const c : C^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯) x a b = 0 := by
    rw [criticalHessian_modelSpace, hconst]
    change fderiv ℝ (fderiv ℝ (fun _ : ℂ ↦ c)) x a b = 0
    have hfd : fderiv ℝ (fun _ : ℂ ↦ c) = fun _ ↦ (0 : ℂ →L[ℝ] ℝ) :=
      funext fun _ ↦ fderiv_const_apply c
    rw [hfd, fderiv_const_apply (0 : ℂ →L[ℝ] ℝ)]
    simp
  change criticalHessian 𝓘(ℝ, ℂ)
      (ContMDiffMap.const c : C^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯) x w0 Jv -
    criticalHessian 𝓘(ℝ, ℂ)
      (ContMDiffMap.const c : C^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯) x v0 Jw =
    (0 : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ).eval₂ x v w
  rw [hz w0 Jv, hz v0 Jw, sub_self]; simp

/-- **Negative sharpness witness**: a constant potential on `ℂ` does not induce a symplectic
Stein form. -/
theorem not_isSymplectic_steinSymplecticForm_const (c : ℝ) :
    ¬(steinSymplecticForm
        (ContMDiffMap.const c : C^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯)).IsSymplectic := by
  intro hsym
  have hne := hsym.isNondegenerate.apply_ne_zero (0 : ℂ)
  rw [steinSymplecticForm_const_eq_zero c] at hne; exact hne rfl

/-- **Negative sharpness witness**: the empty set `∅ ⊆ EuclideanSpace ℝ (Fin 2)` cannot be a
`LiouvilleCollarCompletion`. -/
theorem not_liouvilleCollarCompletion_empty :
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
      ⟨by simp⟩
    ¬LiouvilleCollarCompletion (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (J := 𝓡 1)
      stdEuclideanSymplecticForm.constSmooth
      stdEuclideanSymplecticForm.radialPrimitive
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2⁻¹ : ℝ) • x)
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) := by
  intro _ h
  obtain ⟨Z', -, -, hW⟩ := h.exists_isCompleteVectorField
  obtain ⟨t, ht⟩ := hW 0
  exact ht

/-- **Negative sharpness witness**: the zero two-form `ω = 0` on `EuclideanSpace ℝ (Fin 2)` cannot
form a `LiouvilleCollarCompletion`. -/
theorem not_liouvilleCollarCompletion_zero_form :
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
      ⟨by simp⟩
    ¬LiouvilleCollarCompletion (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (J := 𝓡 1)
      (0 : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      0 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 0
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) := by
  intro _ h
  have hne := h.isNondegenerate.apply_ne_zero (0 : EuclideanSpace ℝ (Fin 2))
  exact hne rfl

end Witnesses

end Geometry.LiouvilleMaslovMixedS1
