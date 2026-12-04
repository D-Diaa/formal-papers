module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Parity Subspaces of Bessel Potential and `L²` Spaces

This module develops three reusable components over standard Lean axioms:

1. In `namespace BesselPotentialSpace`, the canonical continuous linear embedding
   `BesselPotentialSpace.toLpCLM : H^{s}(E) →L[ℂ] Lp ℂ 2 volume` for `0 ≤ s`, together with its
   contraction bound, injectivity, Schwartz compatibility, density of range, and distributional
   identification.
2. In `namespace SobolevParity`, the abstract Hilbert-space parity decomposition associated with a
   unitary involution `S : H ≃ₗᵢ[ℂ] H`: the closed even/odd eigenspaces `paritySubspace S σ`, the
   orthogonal projectors `parityProj S σ`, algebraic identities, orthogonality, norm bounds, and
   identification with `Submodule.starProjection`.
3. Orthogonal pullbacks on `Lp ℂ 2` and `H^{s}(E)` for any linear isometry equivalence
   `U : E ≃ₗᵢ[ℝ] E`, specialized to 1D reflection `x ↦ -x` on `ℝ` and 2D reflection
   `(x, y) ↦ (-x, y)` on `EuclideanSpace ℝ (Fin 2)`, together with dense injective embeddings
   between parity-restricted Sobolev and `L²` spaces and concrete nonzero witnesses.
-/

open MeasureTheory Filter Topology
open scoped BesselPotentialSpace ComplexInnerProductSpace ENNReal FourierTransform SchwartzMap
open scoped TemperedDistribution

public noncomputable section

/-! ## Canonical `H^{s}(E) →L[ℂ] L²(E)` Embedding -/

namespace BesselPotentialSpace

section ToLpCLM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The canonical continuous linear embedding `H^{s}(E) →L[ℂ] Lp ℂ 2 volume` for `0 ≤ s`,
defined by composing the Sobolev inclusion `H^{s}(E) →L[ℂ] H^{0}(E)` with the isometric
identification `H^{0}(E) ≃ₗᵢ[ℂ] Lp ℂ 2 volume`. -/
def toLpCLM (s : ℝ) (hs : 0 ≤ s) : H^{s}(E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (toLpₗᵢ E ℂ 0 2 : H^{0}(E) →L[ℂ] Lp ℂ 2 (volume : Measure E)).comp (inclusion hs)

/-- Unfolding identity for `BesselPotentialSpace.toLpCLM`. -/
theorem toLpCLM_def (s : ℝ) (hs : 0 ≤ s) :
    toLpCLM (E := E) s hs =
      (toLpₗᵢ E ℂ 0 2 : H^{0}(E) →L[ℂ] Lp ℂ 2 (volume : Measure E)).comp (inclusion hs) := by
  rfl

/-- Pointwise evaluation formula for `BesselPotentialSpace.toLpCLM`. -/
@[simp]
theorem toLpCLM_apply (s : ℝ) (hs : 0 ≤ s) (u : H^{s}(E)) :
    toLpCLM s hs u = (inclusion hs u).toLp := by
  rw [toLpCLM_def, ContinuousLinearMap.comp_apply]
  exact toLpₗᵢ_apply (inclusion hs u)

/-- The embedding `H^{s}(E) →L[ℂ] Lp ℂ 2 volume` is a contraction. -/
theorem norm_toLpCLM_apply_le (s : ℝ) (hs : 0 ≤ s) (u : H^{s}(E)) :
    ‖toLpCLM s hs u‖ ≤ ‖u‖ := by
  rw [toLpCLM_apply, norm_toLp_eq]
  exact norm_inclusion_apply_le hs u

/-- As a tempered distribution, `toLpCLM s hs u` agrees with `u.toDistr`. -/
theorem toDistr_toLpCLM (s : ℝ) (hs : 0 ≤ s) (u : H^{s}(E)) :
    ((toLpCLM s hs u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = u.toDistr := by
  have h := toDistr_toLpₗᵢ_zero_symm_apply (E := E) (F := ℂ) (p := 2) (toLpCLM s hs u)
  rw [toLpCLM_def, ContinuousLinearMap.comp_apply] at h
  change ((toLpₗᵢ E ℂ 0 2).symm ((toLpₗᵢ E ℂ 0 2) (inclusion hs u))).toDistr =
    ((toLpCLM s hs u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) at h
  rw [LinearIsometryEquiv.symm_apply_apply, toDistr_inclusion] at h
  exact h.symm

/-- The embedding `BesselPotentialSpace.toLpCLM` is injective. -/
theorem toLpCLM_injective (s : ℝ) (hs : 0 ≤ s) :
    Function.Injective (toLpCLM (E := E) s hs) := by
  intro u v huv
  apply BesselPotentialSpace.ext
  rw [← toDistr_toLpCLM s hs u, ← toDistr_toLpCLM s hs v, huv]

/-- On Schwartz functions, `BesselPotentialSpace.toLpCLM` agrees with the canonical `L²` map. -/
theorem toLpCLM_toBesselPotentialSpaceCLM (s : ℝ) (hs : 0 ≤ s) (φ : 𝓢(E, ℂ)) :
    toLpCLM s hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) = φ.toLp 2 volume := by
  rw [toLpCLM_apply, inclusion_toBesselPotentialSpaceCLM,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]

/-- The embedding `BesselPotentialSpace.toLpCLM` has dense range in `Lp ℂ 2 volume`. -/
theorem denseRange_toLpCLM (s : ℝ) (hs : 0 ≤ s) :
    DenseRange (toLpCLM (E := E) s hs) := by
  have hSch : DenseRange
      (fun φ : 𝓢(E, ℂ) ↦
        (toLpₗᵢ E ℂ 0 2) (SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) 0 2 φ)) :=
    (toLpₗᵢ E ℂ 0 2).surjective.denseRange.comp
      (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) 0 (by norm_num))
      (toLpₗᵢ E ℂ 0 2).continuous
  refine hSch.mono ?_
  rintro f ⟨φ, rfl⟩
  refine ⟨SchwartzMap.toBesselPotentialSpaceCLM s 2 φ, ?_⟩
  dsimp only
  rw [toLpCLM_toBesselPotentialSpaceCLM, toLpₗᵢ_apply,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]

end ToLpCLM

end BesselPotentialSpace

/-! ## General Hilbert-Space Unitary Involution Parity Decomposition -/

namespace SobolevParity

/-- Parity sign indexing even (`+1`) and odd (`-1`) eigenspaces of an involution. -/
inductive ParitySign : Type
  | even : ParitySign
  | odd : ParitySign
  deriving DecidableEq, Repr

namespace ParitySign

/-- Real eigenvalue attached to a parity sign: `1` for `.even`, `-1` for `.odd`. -/
def sign : ParitySign → ℝ
  | .even => 1
  | .odd => -1

@[simp]
theorem sign_even : ParitySign.even.sign = 1 := by
  rfl

@[simp]
theorem sign_odd : ParitySign.odd.sign = -1 := by
  rfl

@[simp]
theorem sign_sq (σ : ParitySign) : σ.sign ^ 2 = 1 := by
  cases σ <;> norm_num

@[simp]
theorem abs_sign (σ : ParitySign) : |σ.sign| = 1 := by
  cases σ <;> norm_num

theorem sign_ne_zero (σ : ParitySign) : σ.sign ≠ 0 := by
  cases σ <;> norm_num

end ParitySign

section AbstractHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The parity eigenspace `{x : H | S x = σ.sign • x}` of a unitary operator `S : H ≃ₗᵢ[ℂ] H`. -/
def paritySubspace (S : H ≃ₗᵢ[ℂ] H) (σ : ParitySign) : Submodule ℂ H where
  carrier := {x : H | S x = (σ.sign : ℂ) • x}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add, smul_add] at hx hy ⊢
    rw [hx, hy]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, map_smul] at hx ⊢
    rw [hx, smul_comm]

/-- Membership characterization for `paritySubspace`. -/
@[simp]
theorem mem_paritySubspace_iff (S : H ≃ₗᵢ[ℂ] H) (σ : ParitySign) (x : H) :
    x ∈ paritySubspace S σ ↔ S x = (σ.sign : ℂ) • x := by
  rfl

/-- Underlying carrier set of `paritySubspace`. -/
theorem coe_paritySubspace (S : H ≃ₗᵢ[ℂ] H) (σ : ParitySign) :
    (paritySubspace S σ : Set H) = {x : H | S x = (σ.sign : ℂ) • x} := by
  rfl

/-- Each parity eigenspace is a closed subspace of `H`. -/
theorem isClosed_paritySubspace (S : H ≃ₗᵢ[ℂ] H) (σ : ParitySign) :
    IsClosed (paritySubspace S σ : Set H) :=
  isClosed_eq S.continuous (continuous_const.smul continuous_id)

/-- Each parity eigenspace of a complete Hilbert space is complete. -/
instance instCompleteSpaceParitySubspace [CompleteSpace H] (S : H ≃ₗᵢ[ℂ] H) (σ : ParitySign) :
    CompleteSpace (paritySubspace S σ) :=
  (isClosed_paritySubspace S σ).completeSpace_coe

/-- A vector that is simultaneously even and odd must be zero. -/
theorem eq_zero_of_mem_paritySubspace_even_and_odd (S : H ≃ₗᵢ[ℂ] H) {x : H}
    (he : x ∈ paritySubspace S .even) (ho : x ∈ paritySubspace S .odd) : x = 0 := by
  simp only [mem_paritySubspace_iff, ParitySign.sign_even, ParitySign.sign_odd,
    Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul] at he ho
  have h : x = -x := he.symm.trans ho
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    calc
      x + x = x + (-x) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel x
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The canonical parity projection operator `½ (I + σ.sign • S)` on `H`. -/
def parityProj (S : H ≃ₗᵢ[ℂ] H) (σ : ParitySign) : H →L[ℂ] H :=
  (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ H + (σ.sign : ℂ) • (S : H →L[ℂ] H))

/-- Unfolding identity for `parityProj`. -/
theorem parityProj_def (S : H ≃ₗᵢ[ℂ] H) (σ : ParitySign) :
    parityProj S σ =
      (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ H + (σ.sign : ℂ) • (S : H →L[ℂ] H)) := by
  rfl

/-- Pointwise evaluation formula for `parityProj`. -/
@[simp]
theorem parityProj_apply (S : H ≃ₗᵢ[ℂ] H) (σ : ParitySign) (x : H) :
    parityProj S σ x = (2⁻¹ : ℂ) • (x + (σ.sign : ℂ) • S x) := by
  rw [parityProj_def]
  simp

/-- Pointwise contraction bound `‖parityProj S σ x‖ ≤ ‖x‖`. -/
theorem norm_parityProj_apply_le (S : H ≃ₗᵢ[ℂ] H) (σ : ParitySign) (x : H) :
    ‖parityProj S σ x‖ ≤ ‖x‖ := by
  rw [parityProj_apply, norm_smul]
  have hinv : ‖(2⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹ := by norm_num
  have hsign : ‖(σ.sign : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, ParitySign.abs_sign]
  rw [hinv]
  calc
    (2 : ℝ)⁻¹ * ‖x + (σ.sign : ℂ) • S x‖
        ≤ (2 : ℝ)⁻¹ * (‖x‖ + ‖(σ.sign : ℂ) • S x‖) := by
          gcongr
          exact norm_add_le _ _
    _ = (2 : ℝ)⁻¹ * (‖x‖ + ‖x‖) := by
          rw [norm_smul, hsign, one_mul, S.norm_map]
    _ = ‖x‖ := by ring

/-- Operator norm bound `‖parityProj S σ‖ ≤ 1`. -/
theorem norm_parityProj_le (S : H ≃ₗᵢ[ℂ] H) (σ : ParitySign) :
    ‖parityProj S σ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  exact norm_parityProj_apply_le S σ x

/-- The image of `parityProj S σ` lies in `paritySubspace S σ` when `S` is involutive. -/
theorem parityProj_apply_mem_paritySubspace (S : H ≃ₗᵢ[ℂ] H) (hS : ∀ x, S (S x) = x)
    (σ : ParitySign) (x : H) : parityProj S σ x ∈ paritySubspace S σ := by
  rw [mem_paritySubspace_iff, parityProj_apply, map_smul, map_add, map_smul, hS]
  have hsq : (σ.sign : ℂ) * (σ.sign : ℂ) = 1 := by
    exact_mod_cast (show σ.sign * σ.sign = 1 by rw [← sq, ParitySign.sign_sq])
  rw [smul_comm (σ.sign : ℂ) (2⁻¹ : ℂ), smul_add, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, mul_assoc, hsq, mul_one, add_comm]

/-- `parityProj S σ` fixes every vector in `paritySubspace S σ`. -/
theorem parityProj_eq_self_of_mem (S : H ≃ₗᵢ[ℂ] H) (σ : ParitySign) {x : H}
    (hx : x ∈ paritySubspace S σ) : parityProj S σ x = x := by
  rw [mem_paritySubspace_iff] at hx
  rw [parityProj_apply, hx, smul_smul]
  have hsq : (σ.sign : ℂ) * (σ.sign : ℂ) = 1 := by
    exact_mod_cast (show σ.sign * σ.sign = 1 by rw [← sq, ParitySign.sign_sq])
  rw [hsq, one_smul, ← two_smul ℂ x, smul_smul]
  norm_num

/-- `parityProj S σ` is idempotent when `S` is involutive. -/
theorem isIdempotentElem_parityProj (S : H ≃ₗᵢ[ℂ] H) (hS : ∀ x, S (S x) = x)
    (σ : ParitySign) : IsIdempotentElem (parityProj S σ) := by
  ext x
  change parityProj S σ (parityProj S σ x) = parityProj S σ x
  exact parityProj_eq_self_of_mem S σ (parityProj_apply_mem_paritySubspace S hS σ x)

/-- The range of `parityProj S σ` equals `paritySubspace S σ` when `S` is involutive. -/
theorem range_parityProj (S : H ≃ₗᵢ[ℂ] H) (hS : ∀ x, S (S x) = x) (σ : ParitySign) :
    LinearMap.range (parityProj S σ : H →ₗ[ℂ] H) = paritySubspace S σ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact parityProj_apply_mem_paritySubspace S hS σ y
  · intro hx
    exact ⟨x, parityProj_eq_self_of_mem S σ hx⟩

/-- The even and odd parity projectors sum to the identity operator. -/
theorem parityProj_even_add_odd (S : H ≃ₗᵢ[ℂ] H) :
    parityProj S .even + parityProj S .odd = ContinuousLinearMap.id ℂ H := by
  ext x
  simp only [add_apply, parityProj_apply, ParitySign.sign_even,
    ParitySign.sign_odd, Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul,
    ContinuousLinearMap.id_apply]
  rw [← smul_add]
  have h : x + S x + (x + -S x) = (2 : ℂ) • x := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num

/-- The composition `P_even * P_odd` vanishes for an involutive unitary operator. -/
theorem parityProj_even_mul_odd (S : H ≃ₗᵢ[ℂ] H) (hS : ∀ x, S (S x) = x) :
    parityProj S .even * parityProj S .odd = 0 := by
  ext x
  change parityProj S .even (parityProj S .odd x) = 0
  have ho := parityProj_apply_mem_paritySubspace S hS .odd x
  rw [mem_paritySubspace_iff, ParitySign.sign_odd, Complex.ofReal_neg, Complex.ofReal_one,
    neg_smul, one_smul] at ho
  rw [parityProj_apply, ParitySign.sign_even, Complex.ofReal_one, one_smul, ho,
    add_neg_cancel, smul_zero]

/-- The composition `P_odd * P_even` vanishes for an involutive unitary operator. -/
theorem parityProj_odd_mul_even (S : H ≃ₗᵢ[ℂ] H) (hS : ∀ x, S (S x) = x) :
    parityProj S .odd * parityProj S .even = 0 := by
  ext x
  change parityProj S .odd (parityProj S .even x) = 0
  have he := parityProj_apply_mem_paritySubspace S hS .even x
  rw [mem_paritySubspace_iff, ParitySign.sign_even, Complex.ofReal_one, one_smul] at he
  rw [parityProj_apply, ParitySign.sign_odd, Complex.ofReal_neg, Complex.ofReal_one,
    neg_smul, one_smul, he, add_neg_cancel, smul_zero]

/-- The even and odd parity subspaces are mutually orthogonal. -/
theorem isOrtho_paritySubspace_even_odd (S : H ≃ₗᵢ[ℂ] H) :
    (paritySubspace S .even).IsOrtho (paritySubspace S .odd) := by
  intro x hx y hy
  simp only [mem_paritySubspace_iff, ParitySign.sign_even, ParitySign.sign_odd,
    Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul] at hx hy
  have hinner : ⟪x, y⟫ = -⟪x, y⟫ := by
    calc
      ⟪x, y⟫ = ⟪S x, S y⟫ := (S.inner_map_map x y).symm
      _ = ⟪x, -y⟫ := by rw [hx, hy]
      _ = -⟪x, y⟫ := inner_neg_right x y
  have h2 : (2 : ℂ) * ⟪x, y⟫ = 0 := by linear_combination hinner
  exact inner_eq_zero_symm.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))

/-- `parityProj S σ` is self-adjoint on a complete Hilbert space when `S` is involutive. -/
theorem isSelfAdjoint_parityProj [CompleteSpace H] (S : H ≃ₗᵢ[ℂ] H) (hS : ∀ x, S (S x) = x)
    (σ : ParitySign) : IsSelfAdjoint (parityProj S σ) := by
  have hsymm : S.symm = S := by
    ext x
    exact (S.symm_apply_eq).mpr (hS x).symm
  rw [IsSelfAdjoint, parityProj_def, star_smul, star_add, star_smul]
  have hSstar : star (S : H →L[ℂ] H) = (S : H →L[ℂ] H) := by
    rw [LinearIsometryEquiv.star_eq_symm, hsymm]
  have h2star : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by simp
  have hσstar : star (σ.sign : ℂ) = (σ.sign : ℂ) := by simp
  have hidstar : star (ContinuousLinearMap.id ℂ H) = ContinuousLinearMap.id ℂ H := by
    change star (1 : H →L[ℂ] H) = 1
    exact star_one _
  rw [h2star, hσstar, hSstar, hidstar]

/-- On a complete Hilbert space, `parityProj S σ` equals the orthogonal projection
`Submodule.starProjection` onto `paritySubspace S σ`. -/
theorem parityProj_eq_starProjection [CompleteSpace H] (S : H ≃ₗᵢ[ℂ] H)
    (hS : ∀ x, S (S x) = x) (σ : ParitySign) :
    parityProj S σ = (paritySubspace S σ).starProjection := by
  have hP : IsStarProjection (parityProj S σ) :=
    ⟨isIdempotentElem_parityProj S hS σ, isSelfAdjoint_parityProj S hS σ⟩
  have hQ : IsStarProjection (paritySubspace S σ).starProjection :=
    isStarProjection_starProjection
  rw [ContinuousLinearMap.IsStarProjection.ext_iff hP hQ]
  rw [Submodule.range_starProjection]
  exact range_parityProj S hS σ

end AbstractHilbert

/-! ## Generic Orthogonal Pullback on `L²` and `H^{s}(E)` -/

section OrthogonalPullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pullback along a linear isometry equivalence `U : E ≃ₗᵢ[ℝ] E` acting unitarily on
`Lp ℂ 2 volume`. -/
def pullbackL2 (U : E ≃ₗᵢ[ℝ] E) :
    Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
    U.measurePreserving U.symm.measurePreserving (Filter.Eventually.of_forall U.apply_symm_apply)

/-- Unfolding identity for `pullbackL2`. -/
theorem pullbackL2_def (U : E ≃ₗᵢ[ℝ] E) :
    pullbackL2 U = MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
      U.measurePreserving U.symm.measurePreserving
      (Filter.Eventually.of_forall U.apply_symm_apply) := by
  rfl

/-- Almost-everywhere evaluation formula for `pullbackL2`. -/
theorem coeFn_pullbackL2_ae (U : E ≃ₗᵢ[ℝ] E) (f : Lp ℂ 2 (volume : Measure E)) :
    (pullbackL2 U f : E → ℂ) =ᵐ[volume] fun x ↦ f (U x) :=
  MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    U.measurePreserving U.symm.measurePreserving (Filter.Eventually.of_forall U.apply_symm_apply) f

/-- If `U` is involutive, then `pullbackL2 U` is an involution on `Lp ℂ 2 volume`. -/
theorem pullbackL2_involutive (U : E ≃ₗᵢ[ℝ] E) (hU : ∀ x, U (U x) = x)
    (f : Lp ℂ 2 (volume : Measure E)) : pullbackL2 U (pullbackL2 U f) = f := by
  apply MeasureTheory.Lp.ext
  have h1 := coeFn_pullbackL2_ae U (pullbackL2 U f)
  have h2 := U.measurePreserving.quasiMeasurePreserving.ae_eq_comp (coeFn_pullbackL2_ae U f)
  filter_upwards [h1, h2] with x hx1 hx2
  dsimp only [Function.comp_apply] at hx2
  change (pullbackL2 U (pullbackL2 U f) : E → ℂ) x = f x
  rw [hx1, hx2, hU]

/-- Compatibility of `pullbackL2` with Schwartz functions embedded into `Lp ℂ 2 volume`. -/
theorem pullbackL2_toLp_schwartz (U : E ≃ₗᵢ[ℝ] E) (φ : 𝓢(E, ℂ)) :
    pullbackL2 U (φ.toLp 2 volume) =
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.toContinuousLinearEquiv φ).toLp 2 volume := by
  apply MeasureTheory.Lp.ext
  have h1 := coeFn_pullbackL2_ae U (φ.toLp 2 volume)
  have h2 := U.measurePreserving.quasiMeasurePreserving.ae_eq_comp (φ.coeFn_toLp 2 volume)
  have h3 := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    U.toContinuousLinearEquiv φ).coeFn_toLp 2 volume
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, hx3]
  change φ (U x) = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.toContinuousLinearEquiv φ x
  rfl

private theorem fourier_compCLM_linearIsometry (U : E ≃ₗᵢ[ℝ] E) (φ : 𝓢(E, ℂ)) :
    𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.toContinuousLinearEquiv φ) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.toContinuousLinearEquiv (𝓕 φ) := by
  ext ξ
  rw [SchwartzMap.fourier_coe]
  change 𝓕 (fun x ↦ φ (U x)) ξ = 𝓕 φ (U ξ)
  exact Real.fourier_comp_linearIsometry U (φ : E → ℂ) ξ

private theorem fourierInv_compCLM_linearIsometry (U : E ≃ₗᵢ[ℝ] E) (φ : 𝓢(E, ℂ)) :
    𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.toContinuousLinearEquiv φ) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.toContinuousLinearEquiv (𝓕⁻ φ) := by
  ext x
  rw [SchwartzMap.fourierInv_apply_eq, SchwartzMap.fourierInv_apply_eq,
    fourier_compCLM_linearIsometry]
  change 𝓕 φ (U (-x)) = 𝓕 φ (-(U x))
  rw [map_neg]

private theorem fourierMultiplier_besselWeight_compCLM (U : E ≃ₗᵢ[ℝ] E) (s : ℝ) (φ : 𝓢(E, ℂ)) :
    SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.toContinuousLinearEquiv φ) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.toContinuousLinearEquiv
        (SchwartzMap.fourierMultiplierCLM ℂ
          (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) φ) := by
  rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierMultiplierCLM_apply,
    fourier_compCLM_linearIsometry]
  have hsmul :
      SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.toContinuousLinearEquiv (𝓕 φ)) =
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.toContinuousLinearEquiv
          (SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 φ)) := by
    ext ξ
    have hg : Function.HasTemperateGrowth (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.hasTemperateGrowth.comp
        (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (s / 2))
    rw [SchwartzMap.smulLeftCLM_apply_apply hg]
    change (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • (𝓕 φ) (U ξ) =
      SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 φ) (U ξ)
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, U.norm_map]
  rw [hsmul, fourierInv_compCLM_linearIsometry]

/-- Pullback along a linear isometry equivalence `U : E ≃ₗᵢ[ℝ] E` acting unitarily on
`H^{s}(E)`. -/
def pullbackBessel (U : E ≃ₗᵢ[ℝ] E) (s : ℝ) : H^{s}(E) ≃ₗᵢ[ℂ] H^{s}(E) :=
  (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).trans
    ((pullbackL2 U).trans (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).symm)

/-- Unfolding identity for `pullbackBessel`. -/
theorem pullbackBessel_def (U : E ≃ₗᵢ[ℝ] E) (s : ℝ) :
    pullbackBessel U s =
      (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).trans
        ((pullbackL2 U).trans (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).symm) := by
  rfl

/-- Compatibility of `pullbackBessel` with the Bessel potential `toLp` map. -/
@[simp]
theorem toLp_pullbackBessel (U : E ≃ₗᵢ[ℝ] E) (s : ℝ) (u : H^{s}(E)) :
    (pullbackBessel U s u).toLp = pullbackL2 U u.toLp := by
  have h : BesselPotentialSpace.toLpₗᵢ E ℂ s 2 (pullbackBessel U s u) =
      pullbackL2 U (BesselPotentialSpace.toLpₗᵢ E ℂ s 2 u) := by
    rw [pullbackBessel_def]
    simp
  simpa only [BesselPotentialSpace.toLpₗᵢ_apply] using h

/-- If `U` is involutive, then `pullbackBessel U s` is an involution on `H^{s}(E)`. -/
theorem pullbackBessel_involutive (U : E ≃ₗᵢ[ℝ] E) (hU : ∀ x, U (U x) = x) (s : ℝ)
    (u : H^{s}(E)) : pullbackBessel U s (pullbackBessel U s u) = u := by
  apply BesselPotentialSpace.injective_toLp
  rw [toLp_pullbackBessel, toLp_pullbackBessel, pullbackL2_involutive U hU]

/-- Action of `pullbackBessel U s` on Schwartz functions embedded into `H^{s}(E)`. -/
theorem pullbackBessel_toBesselPotentialSpaceCLM (U : E ≃ₗᵢ[ℝ] E) (s : ℝ) (φ : 𝓢(E, ℂ)) :
    pullbackBessel U s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.toContinuousLinearEquiv φ) := by
  apply BesselPotentialSpace.injective_toLp
  rw [toLp_pullbackBessel, SchwartzMap.toLp_toBesselPotentialSpaceCLM,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM, pullbackL2_toLp_schwartz,
    fourierMultiplier_besselWeight_compCLM]

/-- `pullbackBessel` intertwines the Bessel potential Sobolev inclusions
`H^{s}(E) →L[ℂ] H^{r}(E)`. -/
theorem inclusion_pullbackBessel (U : E ≃ₗᵢ[ℝ] E) {r s : ℝ} (h : r ≤ s) (u : H^{s}(E)) :
    BesselPotentialSpace.inclusion h (pullbackBessel U s u) =
      pullbackBessel U r (BesselPotentialSpace.inclusion h u) := by
  have hclm :
      (BesselPotentialSpace.inclusion h).comp
          (pullbackBessel U s : H^{s}(E) →L[ℂ] H^{s}(E)) =
        (pullbackBessel U r : H^{r}(E) →L[ℂ] H^{r}(E)).comp
          (BesselPotentialSpace.inclusion h) := by
    apply BesselPotentialSpace.continuousLinearMap_ext (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    intro φ
    change BesselPotentialSpace.inclusion h
        (pullbackBessel U s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)) =
      pullbackBessel U r
        (BesselPotentialSpace.inclusion h (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ))
    rw [pullbackBessel_toBesselPotentialSpaceCLM,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      pullbackBessel_toBesselPotentialSpaceCLM]
  exact congrArg (fun T : H^{s}(E) →L[ℂ] H^{r}(E) ↦ T u) hclm

/-- `pullbackBessel` intertwines the canonical embedding `BesselPotentialSpace.toLpCLM`. -/
theorem toLpCLM_pullbackBessel (U : E ≃ₗᵢ[ℝ] E) (s : ℝ) (hs : 0 ≤ s) (u : H^{s}(E)) :
    BesselPotentialSpace.toLpCLM s hs (pullbackBessel U s u) =
      pullbackL2 U (BesselPotentialSpace.toLpCLM s hs u) := by
  rw [BesselPotentialSpace.toLpCLM_apply, BesselPotentialSpace.toLpCLM_apply,
    inclusion_pullbackBessel, toLp_pullbackBessel]

/-- `BesselPotentialSpace.toLpCLM` intertwines the parity projectors on `H^{s}(E)` and `L²(E)`. -/
theorem toLpCLM_parityProj (U : E ≃ₗᵢ[ℝ] E) (s : ℝ) (hs : 0 ≤ s) (σ : ParitySign)
    (u : H^{s}(E)) :
    BesselPotentialSpace.toLpCLM s hs (parityProj (pullbackBessel U s) σ u) =
      parityProj (pullbackL2 U) σ (BesselPotentialSpace.toLpCLM s hs u) := by
  simp only [parityProj_apply, map_smul, map_add, toLpCLM_pullbackBessel]

/-- The canonical continuous linear embedding from the parity-restricted Sobolev space
`paritySubspace (pullbackBessel U s) σ` into `paritySubspace (pullbackL2 U) σ`. -/
def paritySubspaceToL2 (U : E ≃ₗᵢ[ℝ] E) (s : ℝ) (hs : 0 ≤ s) (σ : ParitySign) :
    paritySubspace (pullbackBessel U s) σ →L[ℂ] paritySubspace (pullbackL2 U) σ :=
  ((BesselPotentialSpace.toLpCLM s hs).comp
    (paritySubspace (pullbackBessel U s) σ).subtypeL).codRestrict
      (paritySubspace (pullbackL2 U) σ) fun u ↦ by
        rw [mem_paritySubspace_iff, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
          ← toLpCLM_pullbackBessel]
        have hu := (mem_paritySubspace_iff _ _ _).mp u.2
        rw [hu, map_smul]

/-- Underlying `Lp` evaluation formula for `paritySubspaceToL2`. -/
@[simp]
theorem paritySubspaceToL2_apply (U : E ≃ₗᵢ[ℝ] E) (s : ℝ) (hs : 0 ≤ s) (σ : ParitySign)
    (u : paritySubspace (pullbackBessel U s) σ) :
    (paritySubspaceToL2 U s hs σ u : Lp ℂ 2 (volume : Measure E)) =
      BesselPotentialSpace.toLpCLM s hs (u : H^{s}(E)) := by
  rfl

/-- `paritySubspaceToL2` is injective. -/
theorem paritySubspaceToL2_injective (U : E ≃ₗᵢ[ℝ] E) (s : ℝ) (hs : 0 ≤ s) (σ : ParitySign) :
    Function.Injective (paritySubspaceToL2 U s hs σ) := by
  intro u v huv
  apply Subtype.ext
  apply BesselPotentialSpace.toLpCLM_injective s hs
  exact congrArg Subtype.val huv

/-- `paritySubspaceToL2` has dense range whenever `U` is involutive. -/
theorem denseRange_paritySubspaceToL2 (U : E ≃ₗᵢ[ℝ] E) (hU : ∀ x, U (U x) = x)
    (s : ℝ) (hs : 0 ≤ s) (σ : ParitySign) :
    DenseRange (paritySubspaceToL2 U s hs σ) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp
    (BesselPotentialSpace.denseRange_toLpCLM (E := E) s hs)
    (f : Lp ℂ 2 (volume : Measure E)) ε hε
  refine ⟨⟨parityProj (pullbackBessel U s) σ u,
    parityProj_apply_mem_paritySubspace (pullbackBessel U s)
      (pullbackBessel_involutive U hU s) σ u⟩, ?_⟩
  rw [Subtype.dist_eq, paritySubspaceToL2_apply, toLpCLM_parityProj, dist_eq_norm]
  have hf : parityProj (pullbackL2 U) σ (f : Lp ℂ 2 (volume : Measure E)) = f :=
    parityProj_eq_self_of_mem (pullbackL2 U) σ f.2
  calc
    ‖(f : Lp ℂ 2 (volume : Measure E)) -
        parityProj (pullbackL2 U) σ (BesselPotentialSpace.toLpCLM s hs u)‖
        = ‖parityProj (pullbackL2 U) σ
            ((f : Lp ℂ 2 (volume : Measure E)) - BesselPotentialSpace.toLpCLM s hs u)‖ := by
          rw [map_sub, hf]
    _ ≤ ‖(f : Lp ℂ 2 (volume : Measure E)) - BesselPotentialSpace.toLpCLM s hs u‖ :=
          norm_parityProj_apply_le (pullbackL2 U) σ _
    _ = dist (f : Lp ℂ 2 (volume : Measure E)) (BesselPotentialSpace.toLpCLM s hs u) :=
          (dist_eq_norm _ _).symm
    _ < ε := hu

end OrthogonalPullback

/-! ## Concrete 1D Reflection on `ℝ` -/

section OneDimensional

/-- One-dimensional reflection `x ↦ -x` as a linear isometry equivalence on `ℝ`. -/
def reflect1D : ℝ ≃ₗᵢ[ℝ] ℝ :=
  LinearIsometryEquiv.neg ℝ

/-- Unfolding identity for `reflect1D`. -/
theorem reflect1D_def : reflect1D = LinearIsometryEquiv.neg ℝ := by
  rfl

/-- Pointwise evaluation of `reflect1D`. -/
@[simp]
theorem reflect1D_apply (x : ℝ) : reflect1D x = -x := by
  rfl

/-- `reflect1D` is an involution. -/
theorem reflect1D_involutive (x : ℝ) : reflect1D (reflect1D x) = x :=
  neg_neg x

/-- Unitary reflection `f(x) ↦ f(-x)` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
def reflect1DL2 : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  pullbackL2 reflect1D

/-- Unfolding identity for `reflect1DL2`. -/
theorem reflect1DL2_def : reflect1DL2 = pullbackL2 reflect1D := by
  rfl

/-- Almost-everywhere evaluation formula for `reflect1DL2`. -/
theorem coeFn_reflect1DL2_ae (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (reflect1DL2 f : ℝ → ℂ) =ᵐ[volume] fun x ↦ f (-x) :=
  coeFn_pullbackL2_ae reflect1D f

/-- `reflect1DL2` is an involution on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem reflect1DL2_involutive (f : Lp ℂ 2 (volume : Measure ℝ)) :
    reflect1DL2 (reflect1DL2 f) = f :=
  pullbackL2_involutive reflect1D reflect1D_involutive f

/-- Unitary reflection on the 1D Bessel potential space `H^{s}(ℝ)`. -/
def reflect1DBessel (s : ℝ) : H^{s}(ℝ) ≃ₗᵢ[ℂ] H^{s}(ℝ) :=
  pullbackBessel reflect1D s

/-- Unfolding identity for `reflect1DBessel`. -/
theorem reflect1DBessel_def (s : ℝ) : reflect1DBessel s = pullbackBessel reflect1D s := by
  rfl

/-- `reflect1DBessel s` is an involution on `H^{s}(ℝ)`. -/
theorem reflect1DBessel_involutive (s : ℝ) (u : H^{s}(ℝ)) :
    reflect1DBessel s (reflect1DBessel s u) = u :=
  pullbackBessel_involutive reflect1D reflect1D_involutive s u

/-- `reflect1DBessel` intertwines `BesselPotentialSpace.toLpCLM` with `reflect1DL2`. -/
theorem toLpCLM_reflect1DBessel (s : ℝ) (hs : 0 ≤ s) (u : H^{s}(ℝ)) :
    BesselPotentialSpace.toLpCLM s hs (reflect1DBessel s u) =
      reflect1DL2 (BesselPotentialSpace.toLpCLM s hs u) :=
  toLpCLM_pullbackBessel reflect1D s hs u

/-- Action of `reflect1DBessel` on Schwartz functions. -/
theorem reflect1DBessel_toBesselPotentialSpaceCLM (s : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    reflect1DBessel s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ reflect1D.toContinuousLinearEquiv φ) :=
  pullbackBessel_toBesselPotentialSpaceCLM reflect1D s φ

/-- Distributional action of `reflect1DBessel` on Schwartz functions. -/
theorem toDistr_reflect1DBessel_toBesselPotentialSpaceCLM (s : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    (reflect1DBessel s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)).toDistr =
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ reflect1D.toContinuousLinearEquiv φ :
        𝓢(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) := by
  rw [reflect1DBessel_toBesselPotentialSpaceCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]

/-- The parity-`σ` subspace of `Lp ℂ 2 (volume : Measure ℝ)`. -/
abbrev l2Parity1D (σ : ParitySign) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  paritySubspace reflect1DL2 σ

/-- The parity-`σ` subspace of `H^{s}(ℝ)`. -/
abbrev sobolevParity1D (s : ℝ) (σ : ParitySign) : Submodule ℂ H^{s}(ℝ) :=
  paritySubspace (reflect1DBessel s) σ

/-- Canonical continuous linear embedding `sobolevParity1D s σ →L[ℂ] l2Parity1D σ` for `0 ≤ s`. -/
def sobolevParity1DToL2 (s : ℝ) (hs : 0 ≤ s) (σ : ParitySign) :
    sobolevParity1D s σ →L[ℂ] l2Parity1D σ :=
  paritySubspaceToL2 reflect1D s hs σ

/-- Underlying `Lp` evaluation formula for `sobolevParity1DToL2`. -/
@[simp]
theorem sobolevParity1DToL2_apply (s : ℝ) (hs : 0 ≤ s) (σ : ParitySign)
    (u : sobolevParity1D s σ) :
    (sobolevParity1DToL2 s hs σ u : Lp ℂ 2 (volume : Measure ℝ)) =
      BesselPotentialSpace.toLpCLM s hs (u : H^{s}(ℝ)) := by
  rfl

/-- `sobolevParity1DToL2` is injective. -/
theorem sobolevParity1DToL2_injective (s : ℝ) (hs : 0 ≤ s) (σ : ParitySign) :
    Function.Injective (sobolevParity1DToL2 s hs σ) :=
  paritySubspaceToL2_injective reflect1D s hs σ

/-- `sobolevParity1DToL2` has dense range in `l2Parity1D σ`. -/
theorem denseRange_sobolevParity1DToL2 (s : ℝ) (hs : 0 ≤ s) (σ : ParitySign) :
    DenseRange (sobolevParity1DToL2 s hs σ) :=
  denseRange_paritySubspaceToL2 reflect1D reflect1D_involutive s hs σ

end OneDimensional

/-! ## Concrete 2D `x`-Reflection on `EuclideanSpace ℝ (Fin 2)` -/

section TwoDimensional

private def reflectX2DFun (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 0, v 1]

/-- Two-dimensional reflection `(x, y) ↦ (-x, y)` as a linear isometry equivalence on
`EuclideanSpace ℝ (Fin 2)`. -/
def reflectX2D : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := reflectX2DFun
  invFun := reflectX2DFun
  map_add' u v := by
    ext i
    fin_cases i
    · simp [reflectX2DFun]
      ring
    · simp [reflectX2DFun]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [reflectX2DFun]
  left_inv v := by
    ext i
    fin_cases i <;> simp [reflectX2DFun]
  right_inv v := by
    ext i
    fin_cases i <;> simp [reflectX2DFun]
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two, reflectX2DFun]

/-- First-coordinate action of `reflectX2D`. -/
@[simp]
theorem reflectX2D_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : reflectX2D v 0 = -v 0 := by
  rfl

/-- Second-coordinate action of `reflectX2D`. -/
@[simp]
theorem reflectX2D_apply_one (v : EuclideanSpace ℝ (Fin 2)) : reflectX2D v 1 = v 1 := by
  rfl

/-- `reflectX2D` is an involution. -/
theorem reflectX2D_involutive (v : EuclideanSpace ℝ (Fin 2)) :
    reflectX2D (reflectX2D v) = v := by
  ext i
  fin_cases i <;> simp

/-- `reflectX2D` preserves Lebesgue measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_reflectX2D : MeasurePreserving reflectX2D volume volume :=
  reflectX2D.measurePreserving

/-- Unitary `x`-reflection on `Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))`. -/
def reflectX2DL2 :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  pullbackL2 reflectX2D

/-- Unfolding identity for `reflectX2DL2`. -/
theorem reflectX2DL2_def : reflectX2DL2 = pullbackL2 reflectX2D := by
  rfl

/-- Almost-everywhere evaluation formula for `reflectX2DL2`. -/
theorem coeFn_reflectX2DL2_ae (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    (reflectX2DL2 f : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume] fun x ↦ f (reflectX2D x) :=
  coeFn_pullbackL2_ae reflectX2D f

/-- `reflectX2DL2` is an involution. -/
theorem reflectX2DL2_involutive (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    reflectX2DL2 (reflectX2DL2 f) = f :=
  pullbackL2_involutive reflectX2D reflectX2D_involutive f

/-- Unitary `x`-reflection on `H^{s}(EuclideanSpace ℝ (Fin 2))`. -/
def reflectX2DBessel (s : ℝ) :
    H^{s}(EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℂ] H^{s}(EuclideanSpace ℝ (Fin 2)) :=
  pullbackBessel reflectX2D s

/-- Unfolding identity for `reflectX2DBessel`. -/
theorem reflectX2DBessel_def (s : ℝ) : reflectX2DBessel s = pullbackBessel reflectX2D s := by
  rfl

/-- `reflectX2DBessel s` is an involution. -/
theorem reflectX2DBessel_involutive (s : ℝ) (u : H^{s}(EuclideanSpace ℝ (Fin 2))) :
    reflectX2DBessel s (reflectX2DBessel s u) = u :=
  pullbackBessel_involutive reflectX2D reflectX2D_involutive s u

/-- `reflectX2DBessel` intertwines Sobolev inclusions on `EuclideanSpace ℝ (Fin 2)`. -/
theorem inclusion_reflectX2DBessel {r s : ℝ} (h : r ≤ s) (u : H^{s}(EuclideanSpace ℝ (Fin 2))) :
    BesselPotentialSpace.inclusion h (reflectX2DBessel s u) =
      reflectX2DBessel r (BesselPotentialSpace.inclusion h u) :=
  inclusion_pullbackBessel reflectX2D h u

/-- `reflectX2DBessel` intertwines `BesselPotentialSpace.toLpCLM` with `reflectX2DL2`. -/
theorem toLpCLM_reflectX2DBessel (s : ℝ) (hs : 0 ≤ s) (u : H^{s}(EuclideanSpace ℝ (Fin 2))) :
    BesselPotentialSpace.toLpCLM s hs (reflectX2DBessel s u) =
      reflectX2DL2 (BesselPotentialSpace.toLpCLM s hs u) :=
  toLpCLM_pullbackBessel reflectX2D s hs u

/-- Action of `reflectX2DBessel` on Schwartz functions. -/
theorem reflectX2DBessel_toBesselPotentialSpaceCLM (s : ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    reflectX2DBessel s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ reflectX2D.toContinuousLinearEquiv φ) :=
  pullbackBessel_toBesselPotentialSpaceCLM reflectX2D s φ

/-- The `x`-parity-`σ` subspace of `Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))`. -/
abbrev l2ParityX2D (σ : ParitySign) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
  paritySubspace reflectX2DL2 σ

/-- The `x`-parity-`σ` subspace of `H^{s}(EuclideanSpace ℝ (Fin 2))`. -/
abbrev sobolevParityX2D (s : ℝ) (σ : ParitySign) :
    Submodule ℂ H^{s}(EuclideanSpace ℝ (Fin 2)) :=
  paritySubspace (reflectX2DBessel s) σ

/-- Canonical continuous linear embedding `sobolevParityX2D s σ →L[ℂ] l2ParityX2D σ` for `0 ≤ s`. -/
def sobolevParityX2DToL2 (s : ℝ) (hs : 0 ≤ s) (σ : ParitySign) :
    sobolevParityX2D s σ →L[ℂ] l2ParityX2D σ :=
  paritySubspaceToL2 reflectX2D s hs σ

/-- Underlying `Lp` evaluation formula for `sobolevParityX2DToL2`. -/
@[simp]
theorem sobolevParityX2DToL2_apply (s : ℝ) (hs : 0 ≤ s) (σ : ParitySign)
    (u : sobolevParityX2D s σ) :
    (sobolevParityX2DToL2 s hs σ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) =
      BesselPotentialSpace.toLpCLM s hs (u : H^{s}(EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- `sobolevParityX2DToL2` is injective. -/
theorem sobolevParityX2DToL2_injective (s : ℝ) (hs : 0 ≤ s) (σ : ParitySign) :
    Function.Injective (sobolevParityX2DToL2 s hs σ) :=
  paritySubspaceToL2_injective reflectX2D s hs σ

/-- `sobolevParityX2DToL2` has dense range in `l2ParityX2D σ`. -/
theorem denseRange_sobolevParityX2DToL2 (s : ℝ) (hs : 0 ≤ s) (σ : ParitySign) :
    DenseRange (sobolevParityX2DToL2 s hs σ) :=
  denseRange_paritySubspaceToL2 reflectX2D reflectX2D_involutive s hs σ

end TwoDimensional

/-! ## Non-Vacuity and Mutual-Exclusion Witnesses -/

section Witnesses

private theorem schwartz_toLp_neg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (φ : 𝓢(E, ℂ)) :
    (-φ).toLp 2 (volume : Measure E) = -(φ.toLp 2 (volume : Measure E)) := by
  apply MeasureTheory.Lp.ext
  filter_upwards [(-φ).coeFn_toLp 2 (volume : Measure E),
    MeasureTheory.Lp.coeFn_neg (φ.toLp 2 (volume : Measure E)),
    φ.coeFn_toLp 2 (volume : Measure E)] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.neg_apply, hx3]
  rfl

private theorem schwartz_toLp_ne_zero_of_apply_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (φ : 𝓢(E, ℂ)) {x₀ : E} (hx₀ : φ x₀ ≠ 0) :
    φ.toLp 2 (volume : Measure E) ≠ 0 := by
  intro hzero
  have hae : (φ : E → ℂ) =ᵐ[volume] (0 : E → ℂ) := by
    filter_upwards [φ.coeFn_toLp 2 (volume : Measure E),
      MeasureTheory.Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx1 hx2
    rw [← hx1, hzero, hx2]
  have heq : (φ : E → ℂ) = 0 := (φ.continuous.ae_eq_iff_eq volume continuous_const).mp hae
  exact hx₀ (congrFun heq x₀)

private theorem schwartz_toBessel_ne_zero_of_apply_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) (φ : 𝓢(E, ℂ)) {x₀ : E} (hx₀ : φ x₀ ≠ 0) :
    SchwartzMap.toBesselPotentialSpaceCLM s 2 φ ≠ 0 := by
  intro hzero
  have hd : ((φ : 𝓢(E, ℂ)) : 𝓢'(E, ℂ)) = 0 := by
    rw [← SchwartzMap.toDistr_toBesselPotentialSpaceCLM (s := s) (p := 2) φ, hzero,
      BesselPotentialSpace.toDistr_zero]
  have hzero0 : SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2 φ = 0 := by
    apply BesselPotentialSpace.ext
    rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM, BesselPotentialSpace.toDistr_zero, hd]
  have hlp : φ.toLp 2 (volume : Measure E) = 0 := by
    rw [← SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero (p := 2) φ, hzero0,
      BesselPotentialSpace.toLp_zero]
  exact schwartz_toLp_ne_zero_of_apply_ne_zero φ hx₀ hlp

private def stdGaussian
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : 𝓢(E, ℂ) :=
  SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)

private theorem compCLM_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : E ≃ₗᵢ[ℝ] E) :
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.toContinuousLinearEquiv (stdGaussian E) =
      stdGaussian E := by
  ext x
  change stdGaussian E (U x) = stdGaussian E x
  simp [stdGaussian, SchwartzMap.gaussian_apply, U.norm_map]

private def oddGaussian1D : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) (stdGaussian ℝ)

private theorem oddGaussian1D_apply (x : ℝ) :
    oddGaussian1D x = (x : ℂ) * Complex.exp (-(1 : ℂ) * ((‖x‖ : ℂ) ^ 2)) := by
  have hg : Function.HasTemperateGrowth (fun x : ℝ ↦ (x : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth
  rw [oddGaussian1D, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, stdGaussian,
    SchwartzMap.gaussian_apply]

private theorem compCLM_oddGaussian1D :
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ reflect1D.toContinuousLinearEquiv oddGaussian1D =
      -oddGaussian1D := by
  ext x
  change oddGaussian1D (-x) = -oddGaussian1D x
  simp [oddGaussian1D_apply]

private def coordZeroCLM2D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2))

private def oddGaussianX2D : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0 : ℂ))
    (stdGaussian (EuclideanSpace ℝ (Fin 2)))

private theorem oddGaussianX2D_apply (v : EuclideanSpace ℝ (Fin 2)) :
    oddGaussianX2D v = (v 0 : ℂ) * Complex.exp (-(1 : ℂ) * ((‖v‖ : ℂ) ^ 2)) := by
  have hg : Function.HasTemperateGrowth (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0 : ℂ)) :=
    coordZeroCLM2D.hasTemperateGrowth
  rw [oddGaussianX2D, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, stdGaussian,
    SchwartzMap.gaussian_apply]

private theorem compCLM_oddGaussianX2D :
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ reflectX2D.toContinuousLinearEquiv oddGaussianX2D =
      -oddGaussianX2D := by
  ext v
  change oddGaussianX2D (reflectX2D v) = -oddGaussianX2D v
  simp [oddGaussianX2D_apply, reflectX2D.norm_map]

/-- Positive and negative witness in 1D `L²`: there exists a nonzero even function that is not
odd. -/
theorem exists_nonzero_mem_l2Parity1D_even :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ), f ≠ 0 ∧ f ∈ l2Parity1D .even ∧ f ∉ l2Parity1D .odd := by
  let f := (stdGaussian ℝ).toLp 2 volume
  have hf0 : f ≠ 0 := schwartz_toLp_ne_zero_of_apply_ne_zero (stdGaussian ℝ) (x₀ := 0)
    (by simp [stdGaussian, SchwartzMap.gaussian_apply])
  have heven : f ∈ l2Parity1D .even := by
    rw [mem_paritySubspace_iff, ParitySign.sign_even, Complex.ofReal_one, one_smul,
      reflect1DL2_def, pullbackL2_toLp_schwartz, compCLM_stdGaussian]
  refine ⟨f, hf0, heven, fun hodd ↦ hf0
    (eq_zero_of_mem_paritySubspace_even_and_odd reflect1DL2 heven hodd)⟩

/-- Positive and negative witness in 1D `H^{s}(ℝ)`: for every `s : ℝ`, there exists a nonzero even
element that is not odd. -/
theorem exists_nonzero_mem_sobolevParity1D_even (s : ℝ) :
    ∃ u : H^{s}(ℝ), u ≠ 0 ∧ u ∈ sobolevParity1D s .even ∧ u ∉ sobolevParity1D s .odd := by
  let u := SchwartzMap.toBesselPotentialSpaceCLM s 2 (stdGaussian ℝ)
  have hu0 : u ≠ 0 := schwartz_toBessel_ne_zero_of_apply_ne_zero s (stdGaussian ℝ) (x₀ := 0)
    (by simp [stdGaussian, SchwartzMap.gaussian_apply])
  have heven : u ∈ sobolevParity1D s .even := by
    rw [mem_paritySubspace_iff, ParitySign.sign_even, Complex.ofReal_one, one_smul]
    exact (reflect1DBessel_toBesselPotentialSpaceCLM s (stdGaussian ℝ)).trans
      (by rw [compCLM_stdGaussian])
  refine ⟨u, hu0, heven, fun hodd ↦ hu0
    (eq_zero_of_mem_paritySubspace_even_and_odd (reflect1DBessel s) heven hodd)⟩

/-- Positive and negative witness in 1D `L²`: there exists a nonzero odd function that is not
even. -/
theorem exists_nonzero_mem_l2Parity1D_odd :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ), f ≠ 0 ∧ f ∈ l2Parity1D .odd ∧ f ∉ l2Parity1D .even := by
  let f := oddGaussian1D.toLp 2 volume
  have hf0 : f ≠ 0 := schwartz_toLp_ne_zero_of_apply_ne_zero oddGaussian1D (x₀ := 1)
    (by simp [oddGaussian1D_apply, Complex.exp_ne_zero])
  have hodd : f ∈ l2Parity1D .odd := by
    rw [mem_paritySubspace_iff, ParitySign.sign_odd, Complex.ofReal_neg, Complex.ofReal_one,
      neg_smul, one_smul, reflect1DL2_def, pullbackL2_toLp_schwartz, compCLM_oddGaussian1D,
      schwartz_toLp_neg]
  refine ⟨f, hf0, hodd, fun heven ↦ hf0
    (eq_zero_of_mem_paritySubspace_even_and_odd reflect1DL2 heven hodd)⟩

/-- Positive and negative witness in 1D `H^{s}(ℝ)`: for every `s : ℝ`, there exists a nonzero odd
element that is not even. -/
theorem exists_nonzero_mem_sobolevParity1D_odd (s : ℝ) :
    ∃ u : H^{s}(ℝ), u ≠ 0 ∧ u ∈ sobolevParity1D s .odd ∧ u ∉ sobolevParity1D s .even := by
  let u := SchwartzMap.toBesselPotentialSpaceCLM s 2 oddGaussian1D
  have hu0 : u ≠ 0 := schwartz_toBessel_ne_zero_of_apply_ne_zero s oddGaussian1D (x₀ := 1)
    (by simp [oddGaussian1D_apply, Complex.exp_ne_zero])
  have hodd : u ∈ sobolevParity1D s .odd := by
    rw [mem_paritySubspace_iff, ParitySign.sign_odd, Complex.ofReal_neg, Complex.ofReal_one,
      neg_smul, one_smul]
    exact (reflect1DBessel_toBesselPotentialSpaceCLM s oddGaussian1D).trans
      (by rw [compCLM_oddGaussian1D, map_neg])
  refine ⟨u, hu0, hodd, fun heven ↦ hu0
    (eq_zero_of_mem_paritySubspace_even_and_odd (reflect1DBessel s) heven hodd)⟩

/-- Positive and negative witness in 2D `L²`: there exists a nonzero `x`-even function that is not
`x`-odd. -/
theorem exists_nonzero_mem_l2ParityX2D_even :
    ∃ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      f ≠ 0 ∧ f ∈ l2ParityX2D .even ∧ f ∉ l2ParityX2D .odd := by
  let f := (stdGaussian (EuclideanSpace ℝ (Fin 2))).toLp 2 volume
  have hf0 : f ≠ 0 :=
    schwartz_toLp_ne_zero_of_apply_ne_zero (stdGaussian (EuclideanSpace ℝ (Fin 2))) (x₀ := 0)
      (by simp [stdGaussian, SchwartzMap.gaussian_apply])
  have heven : f ∈ l2ParityX2D .even := by
    rw [mem_paritySubspace_iff, ParitySign.sign_even, Complex.ofReal_one, one_smul,
      reflectX2DL2_def, pullbackL2_toLp_schwartz, compCLM_stdGaussian]
  refine ⟨f, hf0, heven, fun hodd ↦ hf0
    (eq_zero_of_mem_paritySubspace_even_and_odd reflectX2DL2 heven hodd)⟩

/-- Positive and negative witness in 2D `H^{s}(ℝ²)`: for every `s : ℝ`, there exists a nonzero
`x`-even element that is not `x`-odd. -/
theorem exists_nonzero_mem_sobolevParityX2D_even (s : ℝ) :
    ∃ u : H^{s}(EuclideanSpace ℝ (Fin 2)),
      u ≠ 0 ∧ u ∈ sobolevParityX2D s .even ∧ u ∉ sobolevParityX2D s .odd := by
  let u := SchwartzMap.toBesselPotentialSpaceCLM s 2 (stdGaussian (EuclideanSpace ℝ (Fin 2)))
  have hu0 : u ≠ 0 :=
    schwartz_toBessel_ne_zero_of_apply_ne_zero s (stdGaussian (EuclideanSpace ℝ (Fin 2))) (x₀ := 0)
      (by simp [stdGaussian, SchwartzMap.gaussian_apply])
  have heven : u ∈ sobolevParityX2D s .even := by
    rw [mem_paritySubspace_iff, ParitySign.sign_even, Complex.ofReal_one, one_smul]
    exact (reflectX2DBessel_toBesselPotentialSpaceCLM s _).trans (by rw [compCLM_stdGaussian])
  refine ⟨u, hu0, heven, fun hodd ↦ hu0
    (eq_zero_of_mem_paritySubspace_even_and_odd (reflectX2DBessel s) heven hodd)⟩

/-- Positive and negative witness in 2D `L²`: there exists a nonzero `x`-odd function that is not
`x`-even. -/
theorem exists_nonzero_mem_l2ParityX2D_odd :
    ∃ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      f ≠ 0 ∧ f ∈ l2ParityX2D .odd ∧ f ∉ l2ParityX2D .even := by
  let f := oddGaussianX2D.toLp 2 volume
  have hf0 : f ≠ 0 :=
    schwartz_toLp_ne_zero_of_apply_ne_zero oddGaussianX2D (x₀ := EuclideanSpace.single 0 1)
      (by simp [oddGaussianX2D_apply, Complex.exp_ne_zero])
  have hodd : f ∈ l2ParityX2D .odd := by
    rw [mem_paritySubspace_iff, ParitySign.sign_odd, Complex.ofReal_neg, Complex.ofReal_one,
      neg_smul, one_smul, reflectX2DL2_def, pullbackL2_toLp_schwartz, compCLM_oddGaussianX2D,
      schwartz_toLp_neg]
  refine ⟨f, hf0, hodd, fun heven ↦ hf0
    (eq_zero_of_mem_paritySubspace_even_and_odd reflectX2DL2 heven hodd)⟩

/-- Positive and negative witness in 2D `H^{s}(ℝ²)`: for every `s : ℝ`, there exists a nonzero
`x`-odd element that is not `x`-even. -/
theorem exists_nonzero_mem_sobolevParityX2D_odd (s : ℝ) :
    ∃ u : H^{s}(EuclideanSpace ℝ (Fin 2)),
      u ≠ 0 ∧ u ∈ sobolevParityX2D s .odd ∧ u ∉ sobolevParityX2D s .even := by
  let u := SchwartzMap.toBesselPotentialSpaceCLM s 2 oddGaussianX2D
  have hu0 : u ≠ 0 :=
    schwartz_toBessel_ne_zero_of_apply_ne_zero s oddGaussianX2D (x₀ := EuclideanSpace.single 0 1)
      (by simp [oddGaussianX2D_apply, Complex.exp_ne_zero])
  have hodd : u ∈ sobolevParityX2D s .odd := by
    rw [mem_paritySubspace_iff, ParitySign.sign_odd, Complex.ofReal_neg, Complex.ofReal_one,
      neg_smul, one_smul]
    exact (reflectX2DBessel_toBesselPotentialSpaceCLM s oddGaussianX2D).trans
      (by rw [compCLM_oddGaussianX2D, map_neg])
  refine ⟨u, hu0, hodd, fun heven ↦ hu0
    (eq_zero_of_mem_paritySubspace_even_and_odd (reflectX2DBessel s) heven hodd)⟩

end Witnesses

end SobolevParity

end
