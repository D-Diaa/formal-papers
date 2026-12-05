module

public import PaperLib.Analysis.Fourier.UnitaryAngularFourier
public import PaperLib.Analysis.Sobolev.WeightedL2Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# The 2D Maxwell--Lorentz System with a Rotating Extended Charge

This module develops the functional-analytic and geometric framework for the two-dimensional
Maxwell--Lorentz system describing an extended, radially symmetric, rotating charged particle
coupled to a planar transverse electromagnetic field. All results rely solely on standard Lean
axioms.

## Main definitions

* `MaxwellLorentz.Vec2`, `MaxwellLorentz.CVec2`, `MaxwellLorentz.ofRealVec`,
  `MaxwellLorentz.realPartVec`, `MaxwellLorentz.imagPartVec`: planar Euclidean spaces and
  complexification maps.
* `MaxwellLorentz.rotJMat`, `MaxwellLorentz.rotJ`, `MaxwellLorentz.rotJC`: planar `90°`
  symplectic rotation `J = !![0, 1; -1, 0]`.
* `MaxwellLorentz.leraySymbol`, `MaxwellLorentz.leraySymbolR`: Fourier-space Leray projection.
* `MaxwellLorentz.ChargeDensity`: smooth, compactly supported, radially symmetric, nontrivial
  charge density with vanishing moments of orders `0`, `1`, and `2`, with dipole moment field
  `ChargeDensity.momentField` and Fourier transform `ChargeDensity.fourier`.
* `MaxwellLorentz.SystemParams`, `MaxwellLorentz.HasWeakPartial`, `MaxwellLorentz.weakPartial`,
  `MaxwellLorentz.weakGrad`, `MaxwellLorentz.IsWeakDivFree`: parameters and weak calculus.
* `MaxwellLorentz.PhaseState`, `MaxwellLorentz.MemWeightedFieldSpace`, `MaxwellLorentz.fieldNorm`,
  `MaxwellLorentz.MemWeightedPhaseSpace`, `MaxwellLorentz.phaseNorm`: weighted spaces `ℱ_β, ℰ_β`.
* `MaxwellLorentz.particleVelocity`, `MaxwellLorentz.particleAngularVelocity`,
  `MaxwellLorentz.hamiltonian`, `MaxwellLorentz.symplecticJ`, `MaxwellLorentz.symplecticForm`,
  `MaxwellLorentz.IsSympOrth`, `MaxwellLorentz.phaseTranslate`: Hamiltonian, symplectic structure,
  and symmetry group action.

## Source correspondence

This module corresponds 1-to-1 with `MaxwellLorentzSystem.tex`:
* `mls:def-vec2` — `Vec2`, `CVec2`, `ofRealVec`, `realPartVec`, `imagPartVec`.
* `mls:def-rotj`, `mls:prop-rotj` — `rotJMat`, `rotJ`, `rotJC`, and their identities.
* `mls:def-leray`, `mls:prop-leray` — `leraySymbol`, `leraySymbolR`, and projection properties.
* `mls:def-charge`, `mls:thm-charge-fourier`, `mls:thm-charge-witness` — `ChargeDensity`,
  Fourier-analytic properties, and positive/negative carrier witnesses.
* `mls:def-weak`, `mls:prop-weak` — `SystemParams`, `HasWeakPartial`, `weakPartial`, `weakGrad`,
  `IsWeakDivFree`.
* `mls:def-phase`, `mls:def-hamiltonian`, `mls:prop-phase-props`, `mls:thm-phase-nonvacuity` —
  `PhaseState`, weighted spaces, Hamiltonian, symplectic form, translations, and non-vacuity.
-/

public section

open MeasureTheory Filter SchwartzMap
open scoped Topology ContDiff InnerProductSpace BigOperators LineDeriv

namespace MaxwellLorentz

/-! ### Planar vectors and the 90° symplectic rotation -/

section PlanarVectors

/-- Two-dimensional real Euclidean space `ℝ²`. -/
public abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Two-dimensional complex Euclidean space `ℂ²`. -/
public abbrev CVec2 := EuclideanSpace ℂ (Fin 2)

/-- Real-linear embedding of `Vec2` into `CVec2` sending `(v₀, v₁)` to `((v₀ : ℂ), (v₁ : ℂ))`. -/
noncomputable def ofRealVec : Vec2 →ₗ[ℝ] CVec2 where
  toFun v := WithLp.toLp 2 (fun i : Fin 2 ↦ (v i : ℂ))
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

/-- Coordinate evaluation of `ofRealVec`. -/
@[simp] theorem ofRealVec_apply (v : Vec2) (i : Fin 2) : ofRealVec v i = (v i : ℂ) := by rfl

/-- The norm of `ofRealVec v` equals the norm of `v`. -/
@[simp] theorem norm_ofRealVec (v : Vec2) : ‖ofRealVec v‖ = ‖v‖ := by
  have hsq : ‖ofRealVec v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp [Complex.norm_real]
  nlinarith [norm_nonneg (ofRealVec v), norm_nonneg v]

/-- Coordinatewise real part `CVec2 →ₗ[ℝ] Vec2`. -/
noncomputable def realPartVec : CVec2 →ₗ[ℝ] Vec2 where
  toFun z := WithLp.toLp 2 (fun i : Fin 2 ↦ (z i).re)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

/-- Coordinate evaluation of `realPartVec`. -/
@[simp] theorem realPartVec_apply (z : CVec2) (i : Fin 2) : realPartVec z i = (z i).re := by rfl

/-- Coordinatewise imaginary part `CVec2 →ₗ[ℝ] Vec2`. -/
noncomputable def imagPartVec : CVec2 →ₗ[ℝ] Vec2 where
  toFun z := WithLp.toLp 2 (fun i : Fin 2 ↦ (z i).im)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

/-- Coordinate evaluation of `imagPartVec`. -/
@[simp] theorem imagPartVec_apply (z : CVec2) (i : Fin 2) : imagPartVec z i = (z i).im := by rfl

/-- Taking the real part of `ofRealVec v` recovers `v`. -/
@[simp] theorem realPartVec_ofRealVec (v : Vec2) : realPartVec (ofRealVec v) = v := by ext i; simp

/-- Taking the imaginary part of `ofRealVec v` gives `0`. -/
@[simp] theorem imagPartVec_ofRealVec (v : Vec2) : imagPartVec (ofRealVec v) = 0 := by ext i; simp

/-- Matrix representation `!![0, 1; -1, 0]` of the planar `90°` symplectic rotation `J`. -/
def rotJMat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- Definitional unfolding of `rotJMat`. -/
theorem rotJMat_def : rotJMat = !![0, 1; -1, 0] := by rfl

/-- The determinant of `rotJMat` is `1`. -/
@[simp] theorem rotJMat_det : rotJMat.det = 1 := by
  rw [rotJMat_def, Matrix.det_fin_two_of]; norm_num

private theorem norm_eq_of_sq_eq {E : Type*} [SeminormedAddCommGroup E] {x y : E}
    (h : ‖x‖ ^ 2 = ‖y‖ ^ 2) : ‖x‖ = ‖y‖ := by
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- The planar `90°` symplectic rotation `J(v₀, v₁) = (v₁, -v₀)` as a real linear isometry
equivalence on `Vec2`. -/
noncomputable def rotJ : Vec2 ≃ₗᵢ[ℝ] Vec2 where
  toFun v := WithLp.toLp 2 ![v 1, -v 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  invFun v := WithLp.toLp 2 ![-v 1, v 0]
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp
  norm_map' v := norm_eq_of_sq_eq <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp; ring

/-- First coordinate of `rotJ v`. -/
@[simp] theorem rotJ_apply_zero (v : Vec2) : rotJ v 0 = v 1 := by rfl

/-- Second coordinate of `rotJ v`. -/
@[simp] theorem rotJ_apply_one (v : Vec2) : rotJ v 1 = -v 0 := by rfl

/-- Applying `rotJ` twice negates the vector. -/
@[simp] theorem rotJ_rotJ (v : Vec2) : rotJ (rotJ v) = -v := by ext i; fin_cases i <;> simp

/-- The inverse of `rotJ` is `-rotJ`. -/
@[simp] theorem rotJ_symm (v : Vec2) : rotJ.symm v = -rotJ v := by
  ext i; fin_cases i
  · rfl
  · change v 0 = -(-v 0); ring

/-- Every vector is orthogonal to its `90°` rotation. -/
@[simp] theorem inner_rotJ_self (v : Vec2) : inner ℝ (rotJ v) v = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]; ring

/-- `rotJ` is skew-adjoint with respect to the Euclidean inner product (left argument). -/
theorem inner_rotJ_left (u v : Vec2) : inner ℝ (rotJ u) v = -inner ℝ u (rotJ v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [RCLike.inner_apply]

/-- `rotJ` is skew-adjoint with respect to the Euclidean inner product (right argument). -/
theorem inner_rotJ_right (u v : Vec2) : inner ℝ u (rotJ v) = -inner ℝ (rotJ u) v := by
  rw [inner_rotJ_left, neg_neg]

/-- `rotJ` preserves the Euclidean norm. -/
theorem norm_rotJ (v : Vec2) : ‖rotJ v‖ = ‖v‖ := rotJ.norm_map v

/-- The complexified `90°` symplectic rotation `J(z₀, z₁) = (z₁, -z₀)` on `CVec2`. -/
noncomputable def rotJC : CVec2 ≃ₗᵢ[ℂ] CVec2 where
  toFun z := WithLp.toLp 2 ![z 1, -z 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  invFun z := WithLp.toLp 2 ![-z 1, z 0]
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp
  norm_map' z := norm_eq_of_sq_eq <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp; ring

/-- First coordinate of `rotJC z`. -/
@[simp] theorem rotJC_apply_zero (z : CVec2) : rotJC z 0 = z 1 := by rfl

/-- Second coordinate of `rotJC z`. -/
@[simp] theorem rotJC_apply_one (z : CVec2) : rotJC z 1 = -z 0 := by rfl

/-- Applying `rotJC` twice negates the complex vector. -/
@[simp] theorem rotJC_rotJC (z : CVec2) : rotJC (rotJC z) = -z := by ext i; fin_cases i <;> simp

/-- `rotJC` intertwines `ofRealVec` with `rotJ`. -/
@[simp] theorem rotJC_ofRealVec (v : Vec2) : rotJC (ofRealVec v) = ofRealVec (rotJ v) := by
  ext i; fin_cases i <;> simp

end PlanarVectors

/-! ### Fourier-space Leray projection -/

section LerayProjection

/-- Fourier-space Leray projection symbol on complex planar vectors:
`P(k) a = a - ((k · a) / ‖k‖²) k` for `k ≠ 0`, and `0` at `k = 0`. -/
noncomputable def leraySymbol (k : Vec2) (a : CVec2) : CVec2 :=
  if k = 0 then 0
  else a - (((∑ j : Fin 2, (k j : ℂ) * a j) / ((‖k‖ ^ 2 : ℝ) : ℂ)) • ofRealVec k)

/-- Definitional unfolding of `leraySymbol`. -/
theorem leraySymbol_def (k : Vec2) (a : CVec2) :
    leraySymbol k a =
      if k = 0 then 0
      else a - (((∑ j : Fin 2, (k j : ℂ) * a j) / ((‖k‖ ^ 2 : ℝ) : ℂ)) • ofRealVec k) := by
  rfl

/-- Real Fourier-space Leray projection symbol on `Vec2`:
`P_ℝ(k) a = a - (⟨a, k⟩ / ‖k‖²) k` for `k ≠ 0`, and `0` at `k = 0`. -/
noncomputable def leraySymbolR (k : Vec2) (a : Vec2) : Vec2 :=
  if k = 0 then 0 else a - ((inner ℝ a k / ‖k‖ ^ 2) • k)

/-- Definitional unfolding of `leraySymbolR`. -/
theorem leraySymbolR_def (k : Vec2) (a : Vec2) :
    leraySymbolR k a = if k = 0 then 0 else a - ((inner ℝ a k / ‖k‖ ^ 2) • k) := by rfl

/-- At zero frequency, `leraySymbol 0 a = 0`. -/
@[simp] theorem leraySymbol_zero (a : CVec2) : leraySymbol 0 a = 0 := by
  rw [leraySymbol_def]; simp

/-- At zero frequency, `leraySymbolR 0 a = 0`. -/
@[simp] theorem leraySymbolR_zero (a : Vec2) : leraySymbolR 0 a = 0 := by
  rw [leraySymbolR_def]; simp

private theorem norm_sq_vec2 (k : Vec2) : ‖k‖ ^ 2 = k 0 ^ 2 + k 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private theorem norm_sq_ne_zero_complex {k : Vec2} (hk : k ≠ 0) : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)

/-- In two dimensions, the Leray projection projects onto the span of `J k` for every `k ≠ 0`. -/
theorem leraySymbol_eq_rotJ {k : Vec2} (hk : k ≠ 0) (a : CVec2) :
    leraySymbol k a =
      ((∑ j : Fin 2, ((rotJ k j : ℂ) * a j)) / ((‖k‖ ^ 2 : ℝ) : ℂ)) • ofRealVec (rotJ k) := by
  rw [leraySymbol_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  have hne : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := norm_sq_ne_zero_complex hk
  have hsq : ((‖k‖ ^ 2 : ℝ) : ℂ) = (k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 := by
    rw [norm_sq_vec2]; push_cast; ring
  ext i
  fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      ofRealVec_apply, Fin.sum_univ_two, rotJ_apply_zero, rotJ_apply_one, Complex.ofReal_neg];
     rw [hsq] at hne ⊢; field_simp [hne]; ring)

/-- The Leray projection output is orthogonal to the frequency vector `k`. -/
theorem leraySymbol_orth (k : Vec2) (a : CVec2) :
    ∑ j : Fin 2, (k j : ℂ) * leraySymbol k a j = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [leraySymbol_eq_rotJ hk, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, ofRealVec_apply, rotJ_apply_zero, rotJ_apply_one,
      Complex.ofReal_neg]
    ring

/-- The Leray projection symbol is idempotent. -/
@[simp]
theorem leraySymbol_idem (k : Vec2) (a : CVec2) :
    leraySymbol k (leraySymbol k a) = leraySymbol k a := by
  by_cases hk : k = 0
  · subst hk; simp
  · conv_lhs => rw [leraySymbol_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    rw [leraySymbol_orth]; simp

/-- The Leray projection annihilates the longitudinal vector `ofRealVec k`. -/
@[simp]
theorem leraySymbol_self_eq_zero (k : Vec2) : leraySymbol k (ofRealVec k) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [leraySymbol_eq_rotJ hk, Fin.sum_univ_two]
    simp only [ofRealVec_apply, rotJ_apply_zero, rotJ_apply_one, Complex.ofReal_neg]
    have hnum : (k 1 : ℂ) * (k 0 : ℂ) + -(k 0 : ℂ) * (k 1 : ℂ) = 0 := by ring
    rw [hnum, zero_div, zero_smul]

/-- The Leray projection symbol is contractive: `‖P(k) a‖ ≤ ‖a‖`. -/
theorem norm_leraySymbol_le (k : Vec2) (a : CVec2) : ‖leraySymbol k a‖ ≤ ‖a‖ := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [leraySymbol_eq_rotJ hk, norm_smul, norm_div, norm_ofRealVec, norm_rotJ]
    have hinner : ∑ j : Fin 2, (rotJ k j : ℂ) * a j = inner ℂ (ofRealVec (rotJ k)) a := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]
    rw [hinner]
    have hcs : ‖inner ℂ (ofRealVec (rotJ k)) a‖ ≤ ‖k‖ * ‖a‖ := by
      simpa [norm_ofRealVec, norm_rotJ] using norm_inner_le_norm (ofRealVec (rotJ k)) a
    have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hden : ‖((‖k‖ ^ 2 : ℝ) : ℂ)‖ = ‖k‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [hden, div_mul_eq_mul_div, sq, mul_div_mul_right _ _ hkpos.ne']
    exact (div_le_iff₀ hkpos).mpr (by simpa [mul_comm] using hcs)

/-- The complex Leray symbol restricts on real vectors to the real Leray symbol. -/
theorem leraySymbol_ofRealVec (k a : Vec2) :
    leraySymbol k (ofRealVec a) = ofRealVec (leraySymbolR k a) := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [leraySymbol_def, leraySymbolR_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ofRealVec_apply, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    push_cast; ring

/-- In two dimensions, the real Leray projection projects onto the span of `J k` for `k ≠ 0`. -/
theorem leraySymbolR_eq_rotJ {k : Vec2} (hk : k ≠ 0) (a : Vec2) :
    leraySymbolR k a = (inner ℝ a (rotJ k) / ‖k‖ ^ 2) • rotJ k := by
  have h := leraySymbol_ofRealVec k a
  rw [leraySymbol_eq_rotJ hk] at h
  ext i
  have hi := congrArg (fun z : CVec2 ↦ (z i).re) h
  simp only [ofRealVec_apply, Complex.ofReal_re, PiLp.smul_apply, smul_eq_mul] at hi
  rw [← hi]
  have hsum : (∑ j : Fin 2, (rotJ k j : ℂ) * (a j : ℂ)) = ((inner ℝ a (rotJ k) : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]
  rw [hsum]; norm_cast

/-- The real Leray projection output is orthogonal to the frequency vector `k`. -/
theorem inner_leraySymbolR_self_freq (k a : Vec2) : inner ℝ (leraySymbolR k a) k = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [leraySymbolR_eq_rotJ hk, real_inner_smul_left, inner_rotJ_self, mul_zero]

end LerayProjection

/-! ### Admissible radially symmetric charge densities -/

section ChargeDensitySection

/-- An admissible planar charge density for the rotating extended particle: smooth, compactly
supported, radially symmetric, nontrivial, with vanishing moments of orders `0`, `1`, and `2`. -/
structure ChargeDensity where
  /-- Pointwise charge density `ρ : ℝ² → ℝ`. -/
  ρ : Vec2 → ℝ
  /-- Smoothness (`C^∞`). -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) ρ
  /-- Compact support. -/
  compactSupport : HasCompactSupport ρ
  /-- Radial symmetry (`ρ(x)` depends only on `‖x‖`). -/
  radial : ∀ x y : Vec2, ‖x‖ = ‖y‖ → ρ x = ρ y
  /-- Nontriviality (`ρ` is not identically zero). -/
  nontrivial : ∃ x : Vec2, ρ x ≠ 0
  /-- Vanishing total charge (`0`-th moment). -/
  zero_moment_0 : ∫ x : Vec2, ρ x = 0
  /-- Vanishing first moments (dipole). -/
  zero_moment_1 : ∀ j : Fin 2, ∫ x : Vec2, x j * ρ x = 0
  /-- Vanishing second moments (quadrupole). -/
  zero_moment_2 : ∀ j l : Fin 2, ∫ x : Vec2, x j * x l * ρ x = 0

namespace ChargeDensity

/-- Every radially symmetric charge density is even. -/
theorem even (d : ChargeDensity) (x : Vec2) : d.ρ (-x) = d.ρ x := d.radial (-x) x (norm_neg x)

/-- The dipole moment vector field `ϱ(x) = ρ(x) • x`. -/
noncomputable def momentField (d : ChargeDensity) (x : Vec2) : Vec2 := d.ρ x • x

/-- Definitional unfolding of `ChargeDensity.momentField`. -/
theorem momentField_def (d : ChargeDensity) (x : Vec2) : d.momentField x = d.ρ x • x := by rfl

/-- The dipole moment field `ϱ` is smooth (`C^∞`). -/
theorem momentField_smooth (d : ChargeDensity) : ContDiff ℝ (⊤ : ℕ∞) d.momentField :=
  d.smooth.smul contDiff_id

/-- The dipole moment field `ϱ` has compact support. -/
theorem momentField_compactSupport (d : ChargeDensity) : HasCompactSupport d.momentField :=
  d.compactSupport.smul_right

/-- Complexified charge density viewed as a Schwartz function `𝓢(Vec2, ℂ)`. -/
noncomputable def toSchwartz (d : ChargeDensity) : 𝓢(Vec2, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x : Vec2 ↦ (d.ρ x : ℂ))
    (d.compactSupport.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp d.smooth)

/-- Pointwise evaluation of `d.toSchwartz`. -/
@[simp] theorem toSchwartz_apply (d : ChargeDensity) (x : Vec2) :
    d.toSchwartz x = (d.ρ x : ℂ) := by rfl

/-- Complexified dipole moment field viewed as a Schwartz function `𝓢(Vec2, CVec2)`. -/
noncomputable def momentToSchwartz (d : ChargeDensity) : 𝓢(Vec2, CVec2) :=
  HasCompactSupport.toSchwartzMap (f := fun x : Vec2 ↦ ofRealVec (d.momentField x))
    (d.momentField_compactSupport.comp_left (map_zero ofRealVec))
    (ofRealVec.toContinuousLinearMap.contDiff.comp d.momentField_smooth)

/-- Pointwise evaluation of `d.momentToSchwartz`. -/
@[simp] theorem momentToSchwartz_apply (d : ChargeDensity) (x : Vec2) :
    d.momentToSchwartz x = ofRealVec (d.momentField x) := by rfl

/-- Unitary angular-frequency Fourier transform `ρ̂ ∈ 𝓢(Vec2, ℂ)` of the charge density. -/
noncomputable def fourier (d : ChargeDensity) : 𝓢(Vec2, ℂ) :=
  SchwartzMap.unitaryAngularFourierCLM d.toSchwartz

/-- Definitional unfolding of `ChargeDensity.fourier`. -/
theorem fourier_def (d : ChargeDensity) :
    d.fourier = SchwartzMap.unitaryAngularFourierCLM d.toSchwartz := by rfl

/-- Real-valued version `k ↦ (ρ̂(k)).re` of the Fourier transform of the charge density. -/
noncomputable def fourierReal (d : ChargeDensity) (k : Vec2) : ℝ := (d.fourier k).re

/-- Definitional unfolding of `ChargeDensity.fourierReal`. -/
theorem fourierReal_def (d : ChargeDensity) (k : Vec2) :
    d.fourierReal k = (d.fourier k).re := by rfl

/-- Because `ρ` is real and even, its Fourier transform `ρ̂` has vanishing imaginary part. -/
theorem fourier_im_eq_zero (d : ChargeDensity) (k : Vec2) : (d.fourier k).im = 0 := by
  rw [fourier_def, SchwartzMap.unitaryAngularFourierCLM_apply]
  exact MeasureTheory.unitaryAngularFourier_ofReal_im_eq_zero_of_even d.even k

/-- `d.fourier k` equals the complexification of `d.fourierReal k`. -/
theorem fourier_eq_ofReal (d : ChargeDensity) (k : Vec2) :
    d.fourier k = (d.fourierReal k : ℂ) := by
  apply Complex.ext <;> simp [fourierReal_def, fourier_im_eq_zero]

/-- The Fourier transform `ρ̂` is radially symmetric. -/
theorem fourier_radial (d : ChargeDensity) {k₁ k₂ : Vec2} (hk : ‖k₁‖ = ‖k₂‖) :
    d.fourier k₁ = d.fourier k₂ := by
  rw [fourier_def, SchwartzMap.unitaryAngularFourierCLM_apply,
    SchwartzMap.unitaryAngularFourierCLM_apply]
  exact MeasureTheory.unitaryAngularFourier_eq_of_norm_eq_of_radial
    (fun x y hxy ↦ by simp only [toSchwartz_apply, d.radial x y hxy]) hk

/-- The Fourier transform `ρ̂` is even. -/
theorem fourier_even (d : ChargeDensity) (k : Vec2) : d.fourier (-k) = d.fourier k :=
  d.fourier_radial (norm_neg k)

/-- Vanishing of the moments of orders `0` and `2` together with evenness implies
`ρ̂(k) = O(‖k‖⁴)` as `k → 0`. -/
theorem fourier_isBigO_pow_four (d : ChargeDensity) :
    (d.fourier : Vec2 → ℂ) =O[𝓝 0] (fun k : Vec2 ↦ ‖k‖ ^ 4) := by
  rw [fourier_def]
  refine SchwartzMap.unitaryAngularFourier_isBigO_pow_four_of_even_vanishing_moments
    d.toSchwartz (fun x ↦ by simp [d.even x]) ?_ fun v w ↦ ?_
  · change ∫ x : Vec2, (RCLike.ofReal (d.ρ x) : ℂ) = 0
    rw [integral_ofReal, d.zero_moment_0, RCLike.ofReal_zero]
  · have hInt : ∀ j l : Fin 2, Integrable (fun x : Vec2 ↦ x j * x l * d.ρ x) := fun j l ↦
      (((PiLp.continuous_apply 2 _ j).mul (PiLp.continuous_apply 2 _ l)).mul
        d.smooth.continuous).integrable_of_hasCompactSupport d.compactSupport.mul_left
    have hreal : ∫ x : Vec2, inner ℝ x v * inner ℝ x w * d.ρ x = 0 := by
      have hfun : (fun x : Vec2 ↦ inner ℝ x v * inner ℝ x w * d.ρ x) =
          fun x : Vec2 ↦
            ((v 0 * w 0) * (x 0 * x 0 * d.ρ x) + (v 0 * w 1) * (x 0 * x 1 * d.ρ x)) +
            ((v 1 * w 0) * (x 1 * x 0 * d.ρ x) + (v 1 * w 1) * (x 1 * x 1 * d.ρ x)) := by
        ext x; simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
        ring
      have h00 := (hInt 0 0).const_mul (v 0 * w 0)
      have h01 := (hInt 0 1).const_mul (v 0 * w 1)
      have h10 := (hInt 1 0).const_mul (v 1 * w 0)
      have h11 := (hInt 1 1).const_mul (v 1 * w 1)
      have h0 : Integrable (fun x : Vec2 ↦
          (v 0 * w 0) * (x 0 * x 0 * d.ρ x) + (v 0 * w 1) * (x 0 * x 1 * d.ρ x)) := h00.add h01
      have h1 : Integrable (fun x : Vec2 ↦
          (v 1 * w 0) * (x 1 * x 0 * d.ρ x) + (v 1 * w 1) * (x 1 * x 1 * d.ρ x)) := h10.add h11
      rw [hfun, integral_add h0 h1, integral_add h00 h01, integral_add h10 h11,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        d.zero_moment_2 0 0, d.zero_moment_2 0 1, d.zero_moment_2 1 0, d.zero_moment_2 1 1]
      ring
    have hcast :
        (fun x : Vec2 ↦ (inner ℝ x v : ℂ) * (inner ℝ x w : ℂ) * d.toSchwartz x) =
        fun x : Vec2 ↦ (RCLike.ofReal (inner ℝ x v * inner ℝ x w * d.ρ x) : ℂ) := by
      ext x; simp
    rw [hcast, integral_ofReal, hreal, RCLike.ofReal_zero]

/-- Coordinatewise Fourier-transform identity for the dipole moment field:
`(ϱ̂(k))_j = -i ∂_{e_j} ρ̂(k)`. -/
theorem fourier_momentField_coord (d : ChargeDensity) (j : Fin 2) (k : Vec2) :
    (SchwartzMap.unitaryAngularFourierCLM d.momentToSchwartz k) j =
      (-Complex.I) * (∂_{EuclideanSpace.single j (1 : ℝ)} d.fourier) k := by
  rw [fourier_def, SchwartzMap.lineDerivOp_unitaryAngularFourierCLM_apply,
    SchwartzMap.unitaryAngularFourierCLM_apply, SchwartzMap.unitaryAngularFourierCLM_apply]
  simp only [smul_eq_mul]
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  let evalJ : CVec2 →L[ℂ] ℂ := EuclideanSpace.proj j
  let ej : Vec2 := EuclideanSpace.single j (1 : ℝ)
  change evalJ (MeasureTheory.unitaryAngularFourier d.momentToSchwartz k) = _
  rw [MeasureTheory.unitaryAngularFourier_def, MeasureTheory.unitaryAngularFourier_def,
    evalJ.map_smul_of_tower]
  congr 1
  have hint :
      Integrable (fun x : Vec2 ↦
        Complex.exp (Complex.I * (inner ℝ k x : ℂ)) • (d.momentToSchwartz : Vec2 → CVec2) x)
        volume :=
    (SchwartzMap.integrable d.momentToSchwartz (μ := volume)).norm.mono'
      (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).smul
        d.momentToSchwartz.continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul])
  rw [← evalJ.integral_comp_comm hint]
  have htg : Function.HasTemperateGrowth (fun y : Vec2 ↦ (inner ℝ y ej : ℂ)) := by
    have hfun : (fun y : Vec2 ↦ (inner ℝ y ej : ℂ)) =
        ⇑(Complex.ofRealCLM.comp (innerSL ℝ ej)) := by ext y; simp [real_inner_comm]
    rw [hfun]; exact (Complex.ofRealCLM.comp (innerSL ℝ ej)).hasTemperateGrowth
  congr 1; ext x
  change Complex.exp (Complex.I * (inner ℝ k x : ℂ)) * (d.momentToSchwartz x j) =
    Complex.exp (Complex.I * (inner ℝ k x : ℂ)) *
      (SchwartzMap.smulLeftCLM ℂ (fun y : Vec2 ↦ (inner ℝ y ej : ℂ)) d.toSchwartz x)
  rw [SchwartzMap.smulLeftCLM_apply_apply htg]
  simp only [ej, momentToSchwartz_apply, momentField_def, ofRealVec_apply, PiLp.smul_apply,
    smul_eq_mul, toSchwartz_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  push_cast; ring

end ChargeDensity

/-! #### Explicit existence and non-existence witnesses for `ChargeDensity` -/

private noncomputable def bump1D (c : ℝ) : ContDiffBump c :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private noncomputable def radialBump (c : ℝ) : Vec2 → ℝ := fun x ↦ bump1D c (‖x‖ ^ 2)

private theorem radialBump_smooth (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radialBump c) := by
  have h : (fun x : Vec2 ↦ ‖x‖ ^ 2) = fun x : Vec2 ↦ inner ℝ x x := by
    ext x; exact (real_inner_self_eq_norm_sq x).symm
  exact (bump1D c).contDiff.comp (h ▸ contDiff_id.inner ℝ contDiff_id)

private theorem radialBump_compactSupport (c : ℝ) : HasCompactSupport (radialBump c) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Vec2) (Real.sqrt (max (c + 1 / 2) 0))) fun x hx ↦ ?_
  simp only [Function.mem_support, radialBump] at hx
  have hlt : ‖‖x‖ ^ 2 - c‖ < 1 / 2 := by
    by_contra hge; push Not at hge
    exact hx ((bump1D c).zero_of_le_dist (by simpa [bump1D, Real.dist_eq] using hge))
  rw [Metric.mem_closedBall, dist_zero_right]; rw [Real.norm_eq_abs, abs_lt] at hlt
  exact Real.le_sqrt_of_sq_le (le_max_of_le_left (by linarith))

private theorem radialBump_radial (c : ℝ) (x y : Vec2) (h : ‖x‖ = ‖y‖) :
    radialBump c x = radialBump c y := by simp only [radialBump, h]

private theorem radialBump_nonneg (c : ℝ) (x : Vec2) : 0 ≤ radialBump c x := (bump1D c).nonneg

private theorem radialBump_eq_one (c : ℝ) {x : Vec2} (hx : ‖x‖ ^ 2 = c) : radialBump c x = 1 := by
  simp only [radialBump, hx]
  exact (bump1D c).one_of_mem_closedBall (Metric.mem_closedBall_self (bump1D c).rIn_pos.le)

private theorem radialBump_eq_zero_of_abs (c : ℝ) {x : Vec2} (hx : 1 / 2 ≤ |‖x‖ ^ 2 - c|) :
    radialBump c x = 0 := by
  simp only [radialBump]
  exact (bump1D c).zero_of_le_dist (by simpa [bump1D, Real.dist_eq] using hx)

private theorem radialBump_support_bounds (c : ℝ) {x : Vec2} (hx : radialBump c x ≠ 0) :
    c - 1 / 2 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ c + 1 / 2 := by
  by_contra hnot
  have habs : 1 / 2 ≤ |‖x‖ ^ 2 - c| := by
    rw [le_abs]; by_cases h1 : c - 1 / 2 ≤ ‖x‖ ^ 2
    · left; have : ¬ ‖x‖ ^ 2 ≤ c + 1 / 2 := fun h2 ↦ hnot ⟨h1, h2⟩; linarith
    · right; linarith
  exact hx (radialBump_eq_zero_of_abs c habs)

private theorem integral_pos_of_continuous_compactSupport_nonneg_nonzero
    {f : Vec2 → ℝ} (hcont : Continuous f) (hsupp : HasCompactSupport f)
    (hnonneg : ∀ x, 0 ≤ f x) {x₀ : Vec2} (hx₀ : f x₀ ≠ 0) : 0 < ∫ x : Vec2, f x := by
  have hint : Integrable f := hcont.integrable_of_hasCompactSupport hsupp
  have hpos : 0 < f x₀ := lt_of_le_of_ne (hnonneg x₀) (Ne.symm hx₀)
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont) x₀
    (show f x₀ / 2 < f x₀ by linarith)
  have hvol_pos : 0 < (volume (Metric.ball x₀ δ)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hδ).ne' measure_ball_lt_top.ne
  have hset_le := setIntegral_le_integral hint (Filter.Eventually.of_forall hnonneg)
    (s := Metric.ball x₀ δ)
  have hconst_le := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
    hint.integrableOn measurableSet_ball fun x hx ↦ (hδball hx).le
  rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hconst_le
  linarith [mul_pos hvol_pos (show 0 < f x₀ / 2 by linarith)]

private theorem norm_sq_single_zero (r : ℝ) :
    ‖(EuclideanSpace.single 0 r : Vec2)‖ ^ 2 = r ^ 2 := by rw [norm_sq_vec2]; simp

private theorem radialBump_integral_pos {c : ℝ} (hc : 0 ≤ c) :
    0 < ∫ x : Vec2, radialBump c x := by
  let x₀ : Vec2 := EuclideanSpace.single 0 (Real.sqrt c)
  refine integral_pos_of_continuous_compactSupport_nonneg_nonzero (radialBump_smooth c).continuous
    (radialBump_compactSupport c) (radialBump_nonneg c) (x₀ := x₀) ?_
  rw [radialBump_eq_one c (by rw [norm_sq_single_zero, Real.sq_sqrt hc])]; norm_num

private noncomputable def negVec2 : Vec2 ≃ₗᵢ[ℝ] Vec2 where
  toFun x := -x; map_add' := neg_add; map_smul' _ _ := by simp
  invFun x := -x; left_inv := neg_neg; right_inv := neg_neg; norm_map' := norm_neg

private noncomputable def reflectCoord0 : Vec2 ≃ₗᵢ[ℝ] Vec2 where
  toFun x := WithLp.toLp 2 ![-x 0, x 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  invFun x := WithLp.toLp 2 ![-x 0, x 1]
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp
  norm_map' x := norm_eq_of_sq_eq <| by rw [norm_sq_vec2, norm_sq_vec2]; simp

private noncomputable def swapCoords : Vec2 ≃ₗᵢ[ℝ] Vec2 where
  toFun x := WithLp.toLp 2 ![x 1, x 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  invFun x := WithLp.toLp 2 ![x 1, x 0]
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp
  norm_map' x := norm_eq_of_sq_eq <| by rw [norm_sq_vec2, norm_sq_vec2]; simp [add_comm]

private theorem integral_comp_iso (U : Vec2 ≃ₗᵢ[ℝ] Vec2) (g : Vec2 → ℝ) :
    ∫ x : Vec2, g (U x) = ∫ x : Vec2, g x :=
  U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding g

private theorem integral_coord_mul_eq_zero_of_even {f : Vec2 → ℝ}
    (heven : ∀ x : Vec2, f (-x) = f x) (j : Fin 2) : ∫ x : Vec2, x j * f x = 0 := by
  have hcomp := integral_comp_iso negVec2 (fun x : Vec2 ↦ x j * f x)
  rw [show (fun x : Vec2 ↦ (negVec2 x) j * f (negVec2 x)) = fun x : Vec2 ↦ -(x j * f x) by
    ext x; change (-x) j * f (-x) = -(x j * f x); simp [heven x], integral_neg] at hcomp
  linarith

private theorem integral_cross_mul_eq_zero_of_radial {f : Vec2 → ℝ}
    (hrad : ∀ x y : Vec2, ‖x‖ = ‖y‖ → f x = f y) : ∫ x : Vec2, x 0 * x 1 * f x = 0 := by
  have hcomp := integral_comp_iso reflectCoord0 (fun x : Vec2 ↦ x 0 * x 1 * f x)
  rw [show (fun x : Vec2 ↦ (reflectCoord0 x) 0 * (reflectCoord0 x) 1 * f (reflectCoord0 x)) =
      fun x : Vec2 ↦ -(x 0 * x 1 * f x) by
    ext x; rw [hrad _ _ (reflectCoord0.norm_map x)]
    change (-x 0) * (x 1) * f x = -(x 0 * x 1 * f x); ring, integral_neg] at hcomp
  linarith

private theorem integral_sq_coord_eq_of_radial {f : Vec2 → ℝ}
    (hrad : ∀ x y : Vec2, ‖x‖ = ‖y‖ → f x = f y) :
    ∫ x : Vec2, x 0 * x 0 * f x = ∫ x : Vec2, x 1 * x 1 * f x := by
  have hcomp := integral_comp_iso swapCoords (fun x : Vec2 ↦ x 0 * x 0 * f x)
  have hsimp : (fun x : Vec2 ↦ (swapCoords x) 0 * (swapCoords x) 0 * f (swapCoords x)) =
      fun x : Vec2 ↦ x 1 * x 1 * f x := by
    ext x; rw [hrad _ _ (swapCoords.norm_map x)]; rfl
  rw [hsimp] at hcomp; exact hcomp.symm

private theorem integral_lincomb3 {c₁ c₂ c₃ : ℝ} {f₁ f₂ f₃ : Vec2 → ℝ}
    (h₁ : Integrable f₁) (h₂ : Integrable f₂) (h₃ : Integrable f₃) :
    (∫ x : Vec2, (c₁ * f₁ x + c₂ * f₂ x) + c₃ * f₃ x) =
      c₁ * (∫ x, f₁ x) + c₂ * (∫ x, f₂ x) + c₃ * (∫ x, f₃ x) := by
  have h1 : Integrable (fun x : Vec2 ↦ c₁ * f₁ x) := h₁.const_mul c₁
  have h2 : Integrable (fun x : Vec2 ↦ c₂ * f₂ x) := h₂.const_mul c₂
  have h12 : Integrable (fun x : Vec2 ↦ c₁ * f₁ x + c₂ * f₂ x) := h1.add h2
  rw [integral_add h12 (h₃.const_mul c₃), integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- Non-vacuity witness: there exists an admissible radially symmetric charge density with
vanishing moments of orders `0`, `1`, and `2`. -/
theorem exists_chargeDensity : Nonempty ChargeDensity := by
  set I₁ := ∫ x : Vec2, radialBump 2 x; set I₂ := ∫ x : Vec2, radialBump 4 x
  set I₃ := ∫ x : Vec2, radialBump 6 x; set M₁ := ∫ x : Vec2, ‖x‖ ^ 2 * radialBump 2 x
  set M₂ := ∫ x : Vec2, ‖x‖ ^ 2 * radialBump 4 x; set M₃ := ∫ x : Vec2, ‖x‖ ^ 2 * radialBump 6 x
  set c₁ := I₂ * M₃ - I₃ * M₂; set c₂ := I₃ * M₁ - I₁ * M₃; set c₃ := I₁ * M₂ - I₂ * M₁
  let ρ : Vec2 → ℝ := fun x ↦ (c₁ * radialBump 2 x + c₂ * radialBump 4 x) + c₃ * radialBump 6 x
  have hInt : ∀ c : ℝ, Integrable (radialBump c) := fun c ↦
    (radialBump_smooth c).continuous.integrable_of_hasCompactSupport (radialBump_compactSupport c)
  have hIntM : ∀ c : ℝ, Integrable (fun x : Vec2 ↦ ‖x‖ ^ 2 * radialBump c x) := fun c ↦
    ((continuous_norm.pow 2).mul (radialBump_smooth c).continuous).integrable_of_hasCompactSupport
      (radialBump_compactSupport c).mul_left
  have hI₁ : 0 < I₁ := radialBump_integral_pos (by norm_num)
  have hI₂ : 0 < I₂ := radialBump_integral_pos (by norm_num)
  have hM₁_le : M₁ ≤ (5 / 2 : ℝ) * I₁ := by
    rw [show (5 / 2 : ℝ) * I₁ = ∫ x : Vec2, (5 / 2 : ℝ) * radialBump 2 x from
      (integral_const_mul _ _).symm]
    refine integral_mono (hIntM 2) ((hInt 2).const_mul _) fun x ↦ ?_
    by_cases hx : radialBump 2 x = 0; · simp [hx]
    · nlinarith [radialBump_support_bounds 2 hx, radialBump_nonneg 2 x]
  have hM₂_ge : (7 / 2 : ℝ) * I₂ ≤ M₂ := by
    rw [show (7 / 2 : ℝ) * I₂ = ∫ x : Vec2, (7 / 2 : ℝ) * radialBump 4 x from
      (integral_const_mul _ _).symm]
    refine integral_mono ((hInt 4).const_mul _) (hIntM 4) fun x ↦ ?_
    by_cases hx : radialBump 4 x = 0; · simp [hx]
    · nlinarith [radialBump_support_bounds 4 hx, radialBump_nonneg 4 x]
  have hc₃_pos : 0 < c₃ := by
    linarith [mul_le_mul_of_nonneg_left hM₂_ge hI₁.le, mul_le_mul_of_nonneg_left hM₁_le hI₂.le,
      mul_pos hI₁ hI₂]
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) ρ :=
    ((contDiff_const.mul (radialBump_smooth 2)).add
      (contDiff_const.mul (radialBump_smooth 4))).add (contDiff_const.mul (radialBump_smooth 6))
  have hsupp : HasCompactSupport ρ :=
    (((radialBump_compactSupport 2).mul_left).add ((radialBump_compactSupport 4).mul_left)).add
      ((radialBump_compactSupport 6).mul_left)
  have hrad : ∀ x y : Vec2, ‖x‖ = ‖y‖ → ρ x = ρ y := fun x y hxy ↦ by
    dsimp only [ρ]; rw [radialBump_radial 2 x y hxy, radialBump_radial 4 x y hxy,
      radialBump_radial 6 x y hxy]
  have hnontriv : ∃ x : Vec2, ρ x ≠ 0 := by
    let x₃ : Vec2 := EuclideanSpace.single 0 (Real.sqrt 6)
    have hx₃ : ‖x₃‖ ^ 2 = 6 := by rw [norm_sq_single_zero, Real.sq_sqrt (by norm_num)]
    refine ⟨x₃, ?_⟩
    simp only [ρ, radialBump_eq_zero_of_abs 2 (x := x₃) (by rw [hx₃]; norm_num),
      radialBump_eq_zero_of_abs 4 (x := x₃) (by rw [hx₃]; norm_num),
      radialBump_eq_one 6 hx₃, mul_zero, add_zero, zero_add, mul_one]; exact hc₃_pos.ne'
  have hm0 : ∫ x : Vec2, ρ x = 0 := by
    dsimp only [ρ]; rw [integral_lincomb3 (hInt 2) (hInt 4) (hInt 6)]; ring
  have hm1 : ∀ j : Fin 2, ∫ x : Vec2, x j * ρ x = 0 := fun j ↦
    integral_coord_mul_eq_zero_of_even (fun x ↦ hrad (-x) x (norm_neg x)) j
  have hnormSq_zero : ∫ x : Vec2, ‖x‖ ^ 2 * ρ x = 0 := by
    rw [show (fun x : Vec2 ↦ ‖x‖ ^ 2 * ρ x) = fun x : Vec2 ↦
        (c₁ * (‖x‖ ^ 2 * radialBump 2 x) + c₂ * (‖x‖ ^ 2 * radialBump 4 x)) +
          c₃ * (‖x‖ ^ 2 * radialBump 6 x) by ext x; dsimp only [ρ]; ring,
      integral_lincomb3 (hIntM 2) (hIntM 4) (hIntM 6)]; ring
  have hm2 : ∀ j l : Fin 2, ∫ x : Vec2, x j * x l * ρ x = 0 := by
    have hIntSq : ∀ i : Fin 2, Integrable (fun x : Vec2 ↦ x i * x i * ρ x) := fun i ↦
      (((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ i)).mul
        hsmooth.continuous).integrable_of_hasCompactSupport hsupp.mul_left
    have hsum : (∫ x : Vec2, x 0 * x 0 * ρ x) + (∫ x : Vec2, x 1 * x 1 * ρ x) = 0 := by
      rw [← integral_add (hIntSq 0) (hIntSq 1),
        show (fun x : Vec2 ↦ x 0 * x 0 * ρ x + x 1 * x 1 * ρ x) = fun x : Vec2 ↦ ‖x‖ ^ 2 * ρ x by
          ext x; rw [norm_sq_vec2]; ring, hnormSq_zero]
    have heq := integral_sq_coord_eq_of_radial hrad
    have h01 := integral_cross_mul_eq_zero_of_radial hrad
    intro j l; fin_cases j <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one]
    · linarith
    · exact h01
    · rw [show (fun x : Vec2 ↦ x 1 * x 0 * ρ x) = fun x : Vec2 ↦ x 0 * x 1 * ρ x by ext x; ring]
      exact h01
    · linarith
  exact ⟨⟨ρ, hsmooth, hsupp, hrad, hnontriv, hm0, hm1, hm2⟩⟩

/-- Negative carrier witness: a nonnegative, nontrivial, compactly supported continuous function
has nonzero integral and therefore cannot be the charge density of any `ChargeDensity`. -/
theorem not_chargeDensity_of_nonneg_nontrivial {f : Vec2 → ℝ}
    (hcont : Continuous f) (hsupp : HasCompactSupport f)
    (hnonneg : ∀ x, 0 ≤ f x) (hne : ∃ x, f x ≠ 0) :
    (∫ x : Vec2, f x) ≠ 0 ∧ ∀ d : ChargeDensity, d.ρ ≠ f := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hpos := integral_pos_of_continuous_compactSupport_nonneg_nonzero hcont hsupp hnonneg hx₀
  exact ⟨hpos.ne', fun d hd ↦ hpos.ne' (hd ▸ d.zero_moment_0)⟩

end ChargeDensitySection

/-! ### System parameters, weak derivatives, and divergence-free fields -/

section WeakCalculus

/-- Physical parameters of the 2D Maxwell--Lorentz system: particle mass `m > 0`, moment of
inertia `I > 0`, and admissible charge density `ρ`. -/
structure SystemParams where
  /-- Particle mass `m > 0`. -/
  mass : ℝ
  /-- Positivity of the particle mass. -/
  mass_pos : 0 < mass
  /-- Particle moment of inertia `I > 0`. -/
  inertia : ℝ
  /-- Positivity of the moment of inertia. -/
  inertia_pos : 0 < inertia
  /-- Admissible charge density of the extended rotating particle. -/
  charge : ChargeDensity

/-- Non-vacuity witness for `SystemParams`. -/
theorem exists_systemParams : Nonempty SystemParams := by
  obtain ⟨d⟩ := exists_chargeDensity
  exact ⟨⟨1, zero_lt_one, 1, zero_lt_one, d⟩⟩

private theorem locallyIntegrable_coord {f : Vec2 → Vec2}
    (hf : LocallyIntegrable f volume) (i : Fin 2) :
    LocallyIntegrable (fun x : Vec2 ↦ f x i) volume := fun x ↦ by
  obtain ⟨s, hs, hint⟩ := hf x
  exact ⟨s, hs, (EuclideanSpace.proj i : Vec2 →L[ℝ] ℝ).integrable_comp hint⟩

private theorem locallyIntegrable_comp_sub_right {f : Vec2 → Vec2}
    (hf : LocallyIntegrable f volume) (a : Vec2) :
    LocallyIntegrable (fun x : Vec2 ↦ f (x - a)) volume := fun x ↦ by
  obtain ⟨s, hs, hint⟩ := hf (x - a)
  refine ⟨(fun y : Vec2 ↦ y - a) ⁻¹' s,
    (continuous_id.sub continuous_const).continuousAt hs, ?_⟩
  exact ((measurePreserving_sub_right (volume : Measure Vec2) a).integrableOn_comp_preimage
    (Homeomorph.subRight a).measurableEmbedding).mpr hint

private theorem hasCompactSupport_fderiv_apply {φ : Vec2 → ℝ} (hφs : HasCompactSupport φ)
    (v : Vec2) : HasCompactSupport (fun x : Vec2 ↦ fderiv ℝ φ x v) :=
  (hφs.fderiv ℝ).comp_left (g := fun L : Vec2 →L[ℝ] ℝ ↦ L v) rfl

private theorem integrable_coord_mul_test {f : Vec2 → Vec2} (hf : LocallyIntegrable f volume)
    {ψ : Vec2 → ℝ} (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) (i : Fin 2) :
    Integrable (fun x : Vec2 ↦ f x i * ψ x) := by
  simpa [mul_comm, smul_eq_mul] using
    (locallyIntegrable_coord hf i).integrable_smul_left_of_hasCompactSupport hψc hψs

/-- `g` is the weak `j`-th partial derivative of `f : Vec2 → Vec2` with respect to Lebesgue
measure `volume`. -/
def HasWeakPartial (j : Fin 2) (f g : Vec2 → Vec2) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
    ∀ (φ : Vec2 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ i : Fin 2,
      ∫ x : Vec2, g x i * φ x =
        -∫ x : Vec2, f x i * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))

/-- Definitional characterization of `HasWeakPartial`. -/
theorem hasWeakPartial_iff (j : Fin 2) (f g : Vec2 → Vec2) :
    HasWeakPartial j f g ↔
      LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
        ∀ (φ : Vec2 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ i : Fin 2,
          ∫ x : Vec2, g x i * φ x =
            -∫ x : Vec2, f x i * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) := by rfl

/-- Weak partial derivatives are unique almost everywhere. -/
theorem HasWeakPartial.ae_eq {j : Fin 2} {f g₁ g₂ : Vec2 → Vec2}
    (h₁ : HasWeakPartial j f g₁) (h₂ : HasWeakPartial j f g₂) : g₁ =ᵐ[volume] g₂ := by
  have hcoord : ∀ i : Fin 2, ∀ᵐ x : Vec2 ∂volume, g₁ x i = g₂ x i := fun i ↦ by
    have hloc : LocallyIntegrable (fun x : Vec2 ↦ g₁ x i - g₂ x i) volume :=
      (locallyIntegrable_coord h₁.2.1 i).sub (locallyIntegrable_coord h₂.2.1 i)
    have hzero : ∀ᵐ x : Vec2 ∂volume, g₁ x i - g₂ x i = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hφs ↦ ?_
      have hfun : (fun x : Vec2 ↦ φ x • (g₁ x i - g₂ x i)) =
          fun x : Vec2 ↦ g₁ x i * φ x - g₂ x i * φ x := by ext x; simp [smul_eq_mul]; ring
      rw [hfun, integral_sub (integrable_coord_mul_test h₁.2.1 hφ.continuous hφs i)
        (integrable_coord_mul_test h₂.2.1 hφ.continuous hφs i),
        h₁.2.2 φ hφ hφs i, h₂.2.2 φ hφ hφs i, sub_self]
    filter_upwards [hzero] with x hx; exact sub_eq_zero.mp hx
  filter_upwards [hcoord 0, hcoord 1] with x hx0 hx1
  ext i; fin_cases i <;> assumption

/-- The zero vector field has zero weak partial derivative. -/
theorem hasWeakPartial_zero (j : Fin 2) : HasWeakPartial j 0 0 :=
  ⟨locallyIntegrable_const 0, locallyIntegrable_const 0, fun _ _ _ _ ↦ by simp⟩

/-- Weak partial derivatives are additive. -/
theorem HasWeakPartial.add {j : Fin 2} {f₁ f₂ g₁ g₂ : Vec2 → Vec2}
    (h₁ : HasWeakPartial j f₁ g₁) (h₂ : HasWeakPartial j f₂ g₂) :
    HasWeakPartial j (f₁ + f₂) (g₁ + g₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ hφs i ↦ ?_⟩
  have hφ'c : Continuous (fun x : Vec2 ↦ fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ's := hasCompactSupport_fderiv_apply hφs (EuclideanSpace.single j (1 : ℝ))
  have hlhs : (fun x : Vec2 ↦ (g₁ + g₂) x i * φ x) =
      fun x : Vec2 ↦ g₁ x i * φ x + g₂ x i * φ x := by ext x; simp [add_mul]
  have hrhs : (fun x : Vec2 ↦ (f₁ + f₂) x i * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) =
      fun x : Vec2 ↦ f₁ x i * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) +
        f₂ x i * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) := by ext x; simp [add_mul]
  rw [hlhs, hrhs,
    integral_add (integrable_coord_mul_test h₁.2.1 hφ.continuous hφs i)
      (integrable_coord_mul_test h₂.2.1 hφ.continuous hφs i),
    integral_add (integrable_coord_mul_test h₁.1 hφ'c hφ's i)
      (integrable_coord_mul_test h₂.1 hφ'c hφ's i),
    h₁.2.2 φ hφ hφs i, h₂.2.2 φ hφ hφs i]
  ring

/-- Weak partial derivatives commute with real scalar multiplication. -/
theorem HasWeakPartial.smul {j : Fin 2} (c : ℝ) {f g : Vec2 → Vec2}
    (h : HasWeakPartial j f g) : HasWeakPartial j (c • f) (c • g) := by
  refine ⟨h.1.smul c, h.2.1.smul c, fun φ hφ hφs i ↦ ?_⟩
  have hlhs : (fun x : Vec2 ↦ (c • g) x i * φ x) = fun x : Vec2 ↦ c * (g x i * φ x) := by
    ext x; simp [mul_assoc]
  have hrhs : (fun x : Vec2 ↦ (c • f) x i * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) =
      fun x : Vec2 ↦ c * (f x i * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) := by
    ext x; simp [mul_assoc]
  rw [hlhs, hrhs, integral_const_mul, integral_const_mul, h.2.2 φ hφ hφs i]; ring

private theorem fderiv_comp_add_const {φ : Vec2 → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (a y : Vec2) :
    fderiv ℝ (fun x ↦ φ (x + a)) y = fderiv ℝ φ (y + a) :=
  (((hφ.differentiable (by simp) (y + a)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).add_const a)).fderiv).trans (ContinuousLinearMap.comp_id _)

/-- Weak partial derivatives commute with spatial translations `x ↦ x - a`. -/
theorem HasWeakPartial.comp_sub_right {j : Fin 2} {f g : Vec2 → Vec2}
    (h : HasWeakPartial j f g) (a : Vec2) :
    HasWeakPartial j (fun x ↦ f (x - a)) (fun x ↦ g (x - a)) := by
  refine ⟨locallyIntegrable_comp_sub_right h.1 a, locallyIntegrable_comp_sub_right h.2.1 a,
    fun φ hφ hφs i ↦ ?_⟩
  let ψ : Vec2 → ℝ := fun x ↦ φ (x + a)
  have hlhs : ∫ x : Vec2, g (x - a) i * φ x = ∫ y : Vec2, g y i * ψ y := by
    simpa [ψ, sub_add_cancel] using
      integral_sub_right_eq_self (μ := volume) (fun y : Vec2 ↦ g y i * ψ y) a
  have hrhs :
      ∫ x : Vec2, f (x - a) i * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) =
        ∫ y : Vec2, f y i * fderiv ℝ ψ y (EuclideanSpace.single j (1 : ℝ)) := by
    simpa [ψ, fderiv_comp_add_const hφ a, sub_add_cancel] using
      integral_sub_right_eq_self (μ := volume)
        (fun y : Vec2 ↦ f y i * fderiv ℝ ψ y (EuclideanSpace.single j (1 : ℝ))) a
  rw [hlhs, hrhs, h.2.2 ψ (hφ.comp (contDiff_id.add contDiff_const))
    (hφs.comp_homeomorph (Homeomorph.addRight a)) i]

/-- Chosen representative of the weak `j`-th partial derivative of `f`, defaulting to `0` when
no weak `j`-th partial derivative exists. -/
noncomputable def weakPartial (j : Fin 2) (f : Vec2 → Vec2) : Vec2 → Vec2 := by
  classical
  exact if h : ∃ g, HasWeakPartial j f g then h.choose else 0

/-- Definitional unfolding of `weakPartial`. -/
theorem weakPartial_def (j : Fin 2) (f : Vec2 → Vec2) :
    weakPartial j f =
      @dite _ (∃ g, HasWeakPartial j f g) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- If `g` is a weak `j`-th partial derivative of `f`, then `weakPartial j f =ᵐ[volume] g`. -/
theorem weakPartial_ae_eq_of_hasWeakPartial {j : Fin 2} {f g : Vec2 → Vec2}
    (h : HasWeakPartial j f g) : weakPartial j f =ᵐ[volume] g := by
  classical
  rw [weakPartial_def]; split_ifs with hex
  · exact hex.choose_spec.ae_eq h
  · exact absurd ⟨g, h⟩ hex

/-- Weak gradient `x ↦ (∂₀ f(x), ∂₁ f(x)) ∈ WithLp 2 (Vec2 × Vec2)`. -/
noncomputable def weakGrad (f : Vec2 → Vec2) (x : Vec2) : WithLp 2 (Vec2 × Vec2) :=
  WithLp.toLp 2 (weakPartial 0 f x, weakPartial 1 f x)

/-- Definitional unfolding of `weakGrad`. -/
theorem weakGrad_def (f : Vec2 → Vec2) (x : Vec2) :
    weakGrad f x = WithLp.toLp 2 (weakPartial 0 f x, weakPartial 1 f x) := by rfl

private theorem weakPartial_comp_sub_right_ae (j : Fin 2) (f : Vec2 → Vec2) (a : Vec2) :
    weakPartial j (fun x ↦ f (x - a)) =ᵐ[volume] fun x ↦ weakPartial j f (x - a) := by
  classical
  by_cases h : ∃ g, HasWeakPartial j f g
  · obtain ⟨g, hg⟩ := h
    exact (weakPartial_ae_eq_of_hasWeakPartial (hg.comp_sub_right a)).trans
      ((measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
        (weakPartial_ae_eq_of_hasWeakPartial hg)).symm
  · have h' : ¬ ∃ g, HasWeakPartial j (fun x ↦ f (x - a)) g := by
      rintro ⟨g, hg⟩
      have hback := hg.comp_sub_right (-a)
      rw [show (fun x : Vec2 ↦ f (x - -a - a)) = f by ext x; simp] at hback
      exact h ⟨_, hback⟩
    have h1 : weakPartial j f = 0 := by
      rw [weakPartial_def]; exact dite_eq_right_iff.mpr fun hx ↦ absurd hx h
    have h2 : weakPartial j (fun x ↦ f (x - a)) = 0 := by
      rw [weakPartial_def]; exact dite_eq_right_iff.mpr fun hx ↦ absurd hx h'
    rw [h1, h2]; exact Filter.EventuallyEq.rfl

private theorem weakGrad_comp_sub_right_ae (f : Vec2 → Vec2) (a : Vec2) :
    weakGrad (fun x ↦ f (x - a)) =ᵐ[volume] fun x ↦ weakGrad f (x - a) := by
  filter_upwards [weakPartial_comp_sub_right_ae 0 f a, weakPartial_comp_sub_right_ae 1 f a]
    with x hx0 hx1
  simp only [weakGrad_def, hx0, hx1]

/-- A vector field `f : Vec2 → Vec2` is weakly divergence-free if it is locally integrable and
satisfies `∫ ⟨f(x), ∇φ(x)⟩ dx = 0` for all `φ ∈ C_c^∞(ℝ²)`. -/
def IsWeakDivFree (f : Vec2 → Vec2) : Prop :=
  LocallyIntegrable f volume ∧
    ∀ (φ : Vec2 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x : Vec2, ∑ j : Fin 2, f x j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) = 0

/-- Definitional characterization of `IsWeakDivFree`. -/
theorem isWeakDivFree_iff (f : Vec2 → Vec2) :
    IsWeakDivFree f ↔
      LocallyIntegrable f volume ∧
        ∀ (φ : Vec2 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          ∫ x : Vec2,
            ∑ j : Fin 2, f x j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) = 0 := by rfl

/-- The zero vector field is weakly divergence-free. -/
theorem isWeakDivFree_zero : IsWeakDivFree 0 :=
  ⟨locallyIntegrable_const 0, fun _ _ _ ↦ by simp⟩

/-- The sum of two weakly divergence-free fields is weakly divergence-free. -/
theorem IsWeakDivFree.add {f₁ f₂ : Vec2 → Vec2}
    (h₁ : IsWeakDivFree f₁) (h₂ : IsWeakDivFree f₂) : IsWeakDivFree (f₁ + f₂) := by
  refine ⟨h₁.1.add h₂.1, fun φ hφ hφs ↦ ?_⟩
  have hInt : ∀ (f : Vec2 → Vec2), LocallyIntegrable f volume →
      Integrable (fun x : Vec2 ↦
        ∑ j : Fin 2, f x j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) := fun f hf ↦ by
    have hcoord : ∀ j : Fin 2,
        Integrable (fun x : Vec2 ↦ f x j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) :=
      fun j ↦ integrable_coord_mul_test hf
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hasCompactSupport_fderiv_apply hφs _) j
    simp_rw [Fin.sum_univ_two]; exact (hcoord 0).add (hcoord 1)
  have hfun :
      (fun x : Vec2 ↦
        ∑ j : Fin 2, (f₁ + f₂) x j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) =
      fun x : Vec2 ↦
        (∑ j : Fin 2, f₁ x j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) +
        (∑ j : Fin 2, f₂ x j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) := by
    ext x; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [add_mul]
  rw [hfun, integral_add (hInt f₁ h₁.1) (hInt f₂ h₂.1), h₁.2 φ hφ hφs, h₂.2 φ hφ hφs, add_zero]

/-- Scalar multiples of weakly divergence-free fields are weakly divergence-free. -/
theorem IsWeakDivFree.smul (c : ℝ) {f : Vec2 → Vec2} (h : IsWeakDivFree f) :
    IsWeakDivFree (c • f) := by
  refine ⟨h.1.smul c, fun φ hφ hφs ↦ ?_⟩
  have hfun :
      (fun x : Vec2 ↦
        ∑ j : Fin 2, (c • f) x j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) =
      fun x : Vec2 ↦
        c * ∑ j : Fin 2, f x j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) := by
    ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]
  rw [hfun, integral_const_mul, h.2 φ hφ hφs, mul_zero]

/-- Spatial translations preserve the weakly divergence-free condition. -/
theorem IsWeakDivFree.comp_sub_right {f : Vec2 → Vec2} (h : IsWeakDivFree f) (a : Vec2) :
    IsWeakDivFree (fun x ↦ f (x - a)) := by
  refine ⟨locallyIntegrable_comp_sub_right h.1 a, fun φ hφ hφs ↦ ?_⟩
  let ψ : Vec2 → ℝ := fun x ↦ φ (x + a)
  have heq :
      ∫ x : Vec2, ∑ j : Fin 2, f (x - a) j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) =
        ∫ y : Vec2, ∑ j : Fin 2, f y j * fderiv ℝ ψ y (EuclideanSpace.single j (1 : ℝ)) := by
    simpa [ψ, fderiv_comp_add_const hφ a, sub_add_cancel] using
      integral_sub_right_eq_self (μ := volume)
        (fun y : Vec2 ↦ ∑ j : Fin 2, f y j * fderiv ℝ ψ y (EuclideanSpace.single j (1 : ℝ))) a
  rw [heq, h.2 ψ (hφ.comp (contDiff_id.add contDiff_const))
    (hφs.comp_homeomorph (Homeomorph.addRight a))]

end WeakCalculus

/-! ### Weighted phase space, Hamiltonian, and symplectic structure -/

section PhaseSpace

/-- State `(A, Π, q, p, φ, M)` of the 2D Maxwell--Lorentz system: magnetic vector potential `A`,
conjugate field momentum `Pi` (denoting `Π`), particle position `q`, canonical momentum `p`,
rotation angle `φ`, and canonical angular momentum `M`. -/
@[ext]
structure PhaseState where
  /-- Magnetic vector potential `A : ℝ² → ℝ²`. -/
  A : Vec2 → Vec2
  /-- Conjugate field momentum `Π : ℝ² → ℝ²`. -/
  Pi : Vec2 → Vec2
  /-- Particle center-of-mass position `q ∈ ℝ²`. -/
  q : Vec2
  /-- Canonical linear momentum `p ∈ ℝ²`. -/
  p : Vec2
  /-- Particle orientation angle `φ ∈ ℝ`. -/
  φ : ℝ
  /-- Canonical angular momentum `M ∈ ℝ`. -/
  M : ℝ

namespace PhaseState

instance : Zero PhaseState where zero := ⟨0, 0, 0, 0, 0, 0⟩

instance : Add PhaseState where
  add Y₁ Y₂ := ⟨Y₁.A + Y₂.A, Y₁.Pi + Y₂.Pi, Y₁.q + Y₂.q, Y₁.p + Y₂.p, Y₁.φ + Y₂.φ, Y₁.M + Y₂.M⟩

instance : Neg PhaseState where neg Y := ⟨-Y.A, -Y.Pi, -Y.q, -Y.p, -Y.φ, -Y.M⟩

instance : Sub PhaseState where
  sub Y₁ Y₂ := ⟨Y₁.A - Y₂.A, Y₁.Pi - Y₂.Pi, Y₁.q - Y₂.q, Y₁.p - Y₂.p, Y₁.φ - Y₂.φ, Y₁.M - Y₂.M⟩

instance : SMul ℝ PhaseState where
  smul c Y := ⟨c • Y.A, c • Y.Pi, c • Y.q, c • Y.p, c • Y.φ, c • Y.M⟩

@[simp] theorem zero_A : (0 : PhaseState).A = 0 := by rfl

@[simp] theorem zero_Pi : (0 : PhaseState).Pi = 0 := by rfl

@[simp] theorem zero_q : (0 : PhaseState).q = 0 := by rfl

@[simp] theorem zero_p : (0 : PhaseState).p = 0 := by rfl

@[simp] theorem zero_φ : (0 : PhaseState).φ = 0 := by rfl

@[simp] theorem zero_M : (0 : PhaseState).M = 0 := by rfl

@[simp] theorem add_A (Y₁ Y₂ : PhaseState) : (Y₁ + Y₂).A = Y₁.A + Y₂.A := by rfl

@[simp] theorem add_Pi (Y₁ Y₂ : PhaseState) : (Y₁ + Y₂).Pi = Y₁.Pi + Y₂.Pi := by rfl

@[simp] theorem add_q (Y₁ Y₂ : PhaseState) : (Y₁ + Y₂).q = Y₁.q + Y₂.q := by rfl

@[simp] theorem add_p (Y₁ Y₂ : PhaseState) : (Y₁ + Y₂).p = Y₁.p + Y₂.p := by rfl

@[simp] theorem add_φ (Y₁ Y₂ : PhaseState) : (Y₁ + Y₂).φ = Y₁.φ + Y₂.φ := by rfl

@[simp] theorem add_M (Y₁ Y₂ : PhaseState) : (Y₁ + Y₂).M = Y₁.M + Y₂.M := by rfl

@[simp] theorem neg_A (Y : PhaseState) : (-Y).A = -Y.A := by rfl

@[simp] theorem neg_Pi (Y : PhaseState) : (-Y).Pi = -Y.Pi := by rfl

@[simp] theorem neg_q (Y : PhaseState) : (-Y).q = -Y.q := by rfl

@[simp] theorem neg_p (Y : PhaseState) : (-Y).p = -Y.p := by rfl

@[simp] theorem neg_φ (Y : PhaseState) : (-Y).φ = -Y.φ := by rfl

@[simp] theorem neg_M (Y : PhaseState) : (-Y).M = -Y.M := by rfl

@[simp] theorem sub_A (Y₁ Y₂ : PhaseState) : (Y₁ - Y₂).A = Y₁.A - Y₂.A := by rfl

@[simp] theorem sub_Pi (Y₁ Y₂ : PhaseState) : (Y₁ - Y₂).Pi = Y₁.Pi - Y₂.Pi := by rfl

@[simp] theorem sub_q (Y₁ Y₂ : PhaseState) : (Y₁ - Y₂).q = Y₁.q - Y₂.q := by rfl

@[simp] theorem sub_p (Y₁ Y₂ : PhaseState) : (Y₁ - Y₂).p = Y₁.p - Y₂.p := by rfl

@[simp] theorem sub_φ (Y₁ Y₂ : PhaseState) : (Y₁ - Y₂).φ = Y₁.φ - Y₂.φ := by rfl

@[simp] theorem sub_M (Y₁ Y₂ : PhaseState) : (Y₁ - Y₂).M = Y₁.M - Y₂.M := by rfl

@[simp] theorem smul_A (c : ℝ) (Y : PhaseState) : (c • Y).A = c • Y.A := by rfl

@[simp] theorem smul_Pi (c : ℝ) (Y : PhaseState) : (c • Y).Pi = c • Y.Pi := by rfl

@[simp] theorem smul_q (c : ℝ) (Y : PhaseState) : (c • Y).q = c • Y.q := by rfl

@[simp] theorem smul_p (c : ℝ) (Y : PhaseState) : (c • Y).p = c • Y.p := by rfl

@[simp] theorem smul_φ (c : ℝ) (Y : PhaseState) : (c • Y).φ = c * Y.φ := by rfl

@[simp] theorem smul_M (c : ℝ) (Y : PhaseState) : (c • Y).M = c * Y.M := by rfl

instance : AddCommGroup PhaseState where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

instance : Module ℝ PhaseState where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul, mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add, mul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul, add_mul]
  zero_smul _ := by ext <;> simp

end PhaseState

/-- Membership of a field pair `(A, Pi)` in the weighted divergence-free field space `ℱ_β`. -/
def MemWeightedFieldSpace (β : ℝ) (A Pi : Vec2 → Vec2) : Prop :=
  IsWeakDivFree A ∧ IsWeakDivFree Pi ∧
    (∃ g₀, HasWeakPartial 0 A g₀) ∧ (∃ g₁, HasWeakPartial 1 A g₁) ∧
    MemPolyWeightedL2 β (weakGrad A) ∧ MemPolyWeightedL2 β Pi

/-- Definitional characterization of `MemWeightedFieldSpace`. -/
theorem memWeightedFieldSpace_iff (β : ℝ) (A Pi : Vec2 → Vec2) :
    MemWeightedFieldSpace β A Pi ↔
      IsWeakDivFree A ∧ IsWeakDivFree Pi ∧
        (∃ g₀, HasWeakPartial 0 A g₀) ∧ (∃ g₁, HasWeakPartial 1 A g₁) ∧
        MemPolyWeightedL2 β (weakGrad A) ∧ MemPolyWeightedL2 β Pi := by rfl

/-- Weighted field norm `‖(A, Pi)‖_{ℱ_β} = ‖∇A‖_{L²_β} + ‖Pi‖_{L²_β}`. -/
noncomputable def fieldNorm (β : ℝ) (A Pi : Vec2 → Vec2) : ℝ :=
  polyWeightedL2Norm β (weakGrad A) + polyWeightedL2Norm β Pi

/-- Definitional unfolding of `fieldNorm`. -/
theorem fieldNorm_def (β : ℝ) (A Pi : Vec2 → Vec2) :
    fieldNorm β A Pi = polyWeightedL2Norm β (weakGrad A) + polyWeightedL2Norm β Pi := by rfl

/-- Membership of a phase state `Y` in the weighted phase space `ℰ_β`. -/
def MemWeightedPhaseSpace (β : ℝ) (Y : PhaseState) : Prop := MemWeightedFieldSpace β Y.A Y.Pi

/-- Definitional characterization of `MemWeightedPhaseSpace`. -/
theorem memWeightedPhaseSpace_iff (β : ℝ) (Y : PhaseState) :
    MemWeightedPhaseSpace β Y ↔ MemWeightedFieldSpace β Y.A Y.Pi := by rfl

/-- Weighted phase-space norm `‖Y‖_{ℰ_β} = ‖(A, Pi)‖_{ℱ_β} + ‖q‖ + ‖p‖ + |φ| + |M|`. -/
noncomputable def phaseNorm (β : ℝ) (Y : PhaseState) : ℝ :=
  fieldNorm β Y.A Y.Pi + ‖Y.q‖ + ‖Y.p‖ + |Y.φ| + |Y.M|

/-- Definitional unfolding of `phaseNorm`. -/
theorem phaseNorm_def (β : ℝ) (Y : PhaseState) :
    phaseNorm β Y = fieldNorm β Y.A Y.Pi + ‖Y.q‖ + ‖Y.p‖ + |Y.φ| + |Y.M| := by rfl

/-- Particle center-of-mass velocity `v = m⁻¹ (p - ∫ ρ(x - q) A(x) dx)`. -/
noncomputable def particleVelocity (P : SystemParams) (Y : PhaseState) : Vec2 :=
  P.mass⁻¹ • (Y.p - ∫ x : Vec2, P.charge.ρ (x - Y.q) • Y.A x)

/-- Definitional unfolding of `particleVelocity`. -/
theorem particleVelocity_def (P : SystemParams) (Y : PhaseState) :
    particleVelocity P Y = P.mass⁻¹ • (Y.p - ∫ x : Vec2, P.charge.ρ (x - Y.q) • Y.A x) := by rfl

/-- Particle angular velocity `ω = I⁻¹ (M + ∫ ⟨A(x), J ϱ(x - q)⟩ dx)`. -/
noncomputable def particleAngularVelocity (P : SystemParams) (Y : PhaseState) : ℝ :=
  P.inertia⁻¹ * (Y.M + ∫ x : Vec2, inner ℝ (Y.A x) (rotJ (P.charge.momentField (x - Y.q))))

/-- Definitional unfolding of `particleAngularVelocity`. -/
theorem particleAngularVelocity_def (P : SystemParams) (Y : PhaseState) :
    particleAngularVelocity P Y =
      P.inertia⁻¹ *
        (Y.M + ∫ x : Vec2, inner ℝ (Y.A x) (rotJ (P.charge.momentField (x - Y.q)))) := by rfl

/-- Total Hamiltonian energy of the 2D Maxwell--Lorentz system:
`H(Y) = ½ ∫ (‖Pi(x)‖² + ‖∇A(x)‖²) dx + ½ m ‖v‖² + ½ I ω²`. -/
noncomputable def hamiltonian (P : SystemParams) (Y : PhaseState) : ℝ :=
  (1 / 2 : ℝ) * (∫ x : Vec2, ‖Y.Pi x‖ ^ 2 + ‖weakGrad Y.A x‖ ^ 2) +
    (1 / 2 : ℝ) * P.mass * ‖particleVelocity P Y‖ ^ 2 +
    (1 / 2 : ℝ) * P.inertia * (particleAngularVelocity P Y) ^ 2

/-- Definitional unfolding of `hamiltonian`. -/
theorem hamiltonian_def (P : SystemParams) (Y : PhaseState) :
    hamiltonian P Y =
      (1 / 2 : ℝ) * (∫ x : Vec2, ‖Y.Pi x‖ ^ 2 + ‖weakGrad Y.A x‖ ^ 2) +
        (1 / 2 : ℝ) * P.mass * ‖particleVelocity P Y‖ ^ 2 +
        (1 / 2 : ℝ) * P.inertia * (particleAngularVelocity P Y) ^ 2 := by rfl

/-- Canonical symplectic operator `J(A, Pi, q, p, φ, M) = (Pi, -A, p, -q, M, -φ)`. -/
def symplecticJ (Y : PhaseState) : PhaseState := ⟨Y.Pi, -Y.A, Y.p, -Y.q, Y.M, -Y.φ⟩

/-- Definitional unfolding of `symplecticJ`. -/
theorem symplecticJ_def (Y : PhaseState) :
    symplecticJ Y = ⟨Y.Pi, -Y.A, Y.p, -Y.q, Y.M, -Y.φ⟩ := by rfl

@[simp] theorem symplecticJ_A (Y : PhaseState) : (symplecticJ Y).A = Y.Pi := by rfl

@[simp] theorem symplecticJ_Pi (Y : PhaseState) : (symplecticJ Y).Pi = -Y.A := by rfl

@[simp] theorem symplecticJ_q (Y : PhaseState) : (symplecticJ Y).q = Y.p := by rfl

@[simp] theorem symplecticJ_p (Y : PhaseState) : (symplecticJ Y).p = -Y.q := by rfl

@[simp] theorem symplecticJ_φ (Y : PhaseState) : (symplecticJ Y).φ = Y.M := by rfl

@[simp] theorem symplecticJ_M (Y : PhaseState) : (symplecticJ Y).M = -Y.φ := by rfl

/-- Canonical symplectic form `Ω(Y₁, Y₂)` on `PhaseState`. -/
noncomputable def symplecticForm (Y₁ Y₂ : PhaseState) : ℝ :=
  (∫ x : Vec2, inner ℝ (Y₁.A x) (Y₂.Pi x)) - (∫ x : Vec2, inner ℝ (Y₁.Pi x) (Y₂.A x)) +
    inner ℝ Y₁.q Y₂.p - inner ℝ Y₁.p Y₂.q + Y₁.φ * Y₂.M - Y₁.M * Y₂.φ

/-- Definitional unfolding of `symplecticForm`. -/
theorem symplecticForm_def (Y₁ Y₂ : PhaseState) :
    symplecticForm Y₁ Y₂ =
      (∫ x : Vec2, inner ℝ (Y₁.A x) (Y₂.Pi x)) - (∫ x : Vec2, inner ℝ (Y₁.Pi x) (Y₂.A x)) +
        inner ℝ Y₁.q Y₂.p - inner ℝ Y₁.p Y₂.q + Y₁.φ * Y₂.M - Y₁.M * Y₂.φ := by rfl

/-- Symplectic orthogonality predicate `Ω(Y₁, Y₂) = 0`. -/
def IsSympOrth (Y₁ Y₂ : PhaseState) : Prop := symplecticForm Y₁ Y₂ = 0

/-- Definitional characterization of `IsSympOrth`. -/
theorem isSympOrth_iff (Y₁ Y₂ : PhaseState) :
    IsSympOrth Y₁ Y₂ ↔ symplecticForm Y₁ Y₂ = 0 := by rfl

/-- Symmetry group action of spatial translation `a ∈ ℝ²` and angle shift `θ ∈ ℝ` on `PhaseState`.
-/
def phaseTranslate (a : Vec2) (θ : ℝ) (Y : PhaseState) : PhaseState :=
  ⟨fun x ↦ Y.A (x - a), fun x ↦ Y.Pi (x - a), Y.q + a, Y.p, Y.φ + θ, Y.M⟩

/-- Definitional unfolding of `phaseTranslate`. -/
theorem phaseTranslate_def (a : Vec2) (θ : ℝ) (Y : PhaseState) :
    phaseTranslate a θ Y =
      ⟨fun x ↦ Y.A (x - a), fun x ↦ Y.Pi (x - a), Y.q + a, Y.p, Y.φ + θ, Y.M⟩ := by rfl

@[simp] theorem phaseTranslate_A (a : Vec2) (θ : ℝ) (Y : PhaseState) :
    (phaseTranslate a θ Y).A = fun x ↦ Y.A (x - a) := by rfl

@[simp] theorem phaseTranslate_Pi (a : Vec2) (θ : ℝ) (Y : PhaseState) :
    (phaseTranslate a θ Y).Pi = fun x ↦ Y.Pi (x - a) := by rfl

@[simp] theorem phaseTranslate_q (a : Vec2) (θ : ℝ) (Y : PhaseState) :
    (phaseTranslate a θ Y).q = Y.q + a := by rfl

@[simp] theorem phaseTranslate_p (a : Vec2) (θ : ℝ) (Y : PhaseState) :
    (phaseTranslate a θ Y).p = Y.p := by rfl

@[simp] theorem phaseTranslate_φ (a : Vec2) (θ : ℝ) (Y : PhaseState) :
    (phaseTranslate a θ Y).φ = Y.φ + θ := by rfl

@[simp] theorem phaseTranslate_M (a : Vec2) (θ : ℝ) (Y : PhaseState) :
    (phaseTranslate a θ Y).M = Y.M := by rfl

/-- The weighted field norm is nonnegative. -/
theorem fieldNorm_nonneg (β : ℝ) (A Pi : Vec2 → Vec2) : 0 ≤ fieldNorm β A Pi :=
  add_nonneg (polyWeightedL2Norm_nonneg β _) (polyWeightedL2Norm_nonneg β _)

/-- The weighted field norm vanishes at `(0, 0)`. -/
@[simp] theorem fieldNorm_zero (β : ℝ) : fieldNorm β 0 0 = 0 := by
  rw [fieldNorm_def, polyWeightedL2Norm_zero, add_zero, polyWeightedL2Norm_def]
  have hgrad : weakGrad (0 : Vec2 → Vec2) =ᵐ[volume] 0 := by
    filter_upwards [weakPartial_ae_eq_of_hasWeakPartial (hasWeakPartial_zero 0),
      weakPartial_ae_eq_of_hasWeakPartial (hasWeakPartial_zero 1)] with x hx0 hx1
    change WithLp.toLp 2 (weakPartial 0 0 x, weakPartial 1 0 x) = 0; rw [hx0, hx1]; rfl
  rw [eLpNorm_congr_ae ((agmonWeightMeasure_absolutelyContinuous_volume β).ae_eq hgrad),
    eLpNorm_zero, ENNReal.toReal_zero]

/-- The weighted phase-space norm is nonnegative. -/
theorem phaseNorm_nonneg (β : ℝ) (Y : PhaseState) : 0 ≤ phaseNorm β Y := by
  rw [phaseNorm_def]
  linarith [fieldNorm_nonneg β Y.A Y.Pi, norm_nonneg Y.q, norm_nonneg Y.p,
    abs_nonneg Y.φ, abs_nonneg Y.M]

/-- The weighted phase-space norm vanishes at `0`. -/
@[simp] theorem phaseNorm_zero (β : ℝ) : phaseNorm β 0 = 0 := by simp [phaseNorm_def]

/-- The weighted phase-space norm is monotone in the weight exponent `β`. -/
theorem phaseNorm_mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {Y : PhaseState}
    (hY : MemWeightedPhaseSpace β₂ Y) : phaseNorm β₁ Y ≤ phaseNorm β₂ Y := by
  rw [phaseNorm_def, phaseNorm_def, fieldNorm_def, fieldNorm_def]
  linarith [polyWeightedL2Norm_mono hβ hY.2.2.2.2.1, polyWeightedL2Norm_mono hβ hY.2.2.2.2.2]

/-- The Hamiltonian energy is nonnegative for every state `Y`. -/
theorem hamiltonian_nonneg (P : SystemParams) (Y : PhaseState) : 0 ≤ hamiltonian P Y := by
  rw [hamiltonian_def]
  have hfield : 0 ≤ ∫ x : Vec2, ‖Y.Pi x‖ ^ 2 + ‖weakGrad Y.A x‖ ^ 2 :=
    integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hkin : 0 ≤ (1 / 2 : ℝ) * P.mass * ‖particleVelocity P Y‖ ^ 2 := by positivity [P.mass_pos]
  have hrot : 0 ≤ (1 / 2 : ℝ) * P.inertia * (particleAngularVelocity P Y) ^ 2 := by
    positivity [P.inertia_pos]
  linarith

/-- The Hamiltonian energy is invariant under spatial translations and angle shifts. -/
theorem hamiltonian_phaseTranslate (P : SystemParams) (a : Vec2) (θ : ℝ) (Y : PhaseState) :
    hamiltonian P (phaseTranslate a θ Y) = hamiltonian P Y := by
  have hvel : particleVelocity P (phaseTranslate a θ Y) = particleVelocity P Y := by
    rw [particleVelocity_def, particleVelocity_def]
    simp only [phaseTranslate_p, phaseTranslate_q, phaseTranslate_A]; congr 2
    rw [show (fun x : Vec2 ↦ P.charge.ρ (x - (Y.q + a)) • Y.A (x - a)) =
        fun x : Vec2 ↦ P.charge.ρ ((x - a) - Y.q) • Y.A (x - a) by
      ext x; rw [sub_add_eq_sub_sub_swap]]
    exact integral_sub_right_eq_self (μ := volume) (fun y : Vec2 ↦ P.charge.ρ (y - Y.q) • Y.A y) a
  have hang :
      particleAngularVelocity P (phaseTranslate a θ Y) = particleAngularVelocity P Y := by
    rw [particleAngularVelocity_def, particleAngularVelocity_def]
    simp only [phaseTranslate_M, phaseTranslate_q, phaseTranslate_A]; congr 2
    have hfun :
        (fun x : Vec2 ↦ inner ℝ (Y.A (x - a)) (rotJ (P.charge.momentField (x - (Y.q + a))))) =
        fun x : Vec2 ↦ inner ℝ (Y.A (x - a)) (rotJ (P.charge.momentField ((x - a) - Y.q))) := by
      ext x; rw [sub_add_eq_sub_sub_swap]
    rw [hfun]
    exact integral_sub_right_eq_self (μ := volume)
      (fun y : Vec2 ↦ inner ℝ (Y.A y) (rotJ (P.charge.momentField (y - Y.q)))) a
  have hfield :
      (∫ x : Vec2,
        ‖(phaseTranslate a θ Y).Pi x‖ ^ 2 + ‖weakGrad (phaseTranslate a θ Y).A x‖ ^ 2) =
        ∫ x : Vec2, ‖Y.Pi x‖ ^ 2 + ‖weakGrad Y.A x‖ ^ 2 := by
    have hae : (fun x : Vec2 ↦ ‖(phaseTranslate a θ Y).Pi x‖ ^ 2 +
        ‖weakGrad (phaseTranslate a θ Y).A x‖ ^ 2) =ᵐ[volume]
        fun x : Vec2 ↦ ‖Y.Pi (x - a)‖ ^ 2 + ‖weakGrad Y.A (x - a)‖ ^ 2 := by
      filter_upwards [weakGrad_comp_sub_right_ae Y.A a] with x hx
      simp only [phaseTranslate_Pi, phaseTranslate_A, hx]
    rw [integral_congr_ae hae]
    exact integral_sub_right_eq_self (μ := volume)
      (fun y : Vec2 ↦ ‖Y.Pi y‖ ^ 2 + ‖weakGrad Y.A y‖ ^ 2) a
  rw [hamiltonian_def, hamiltonian_def, hvel, hang, hfield]

/-- Applying `symplecticJ` twice negates the phase state. -/
@[simp] theorem symplecticJ_symplecticJ (Y : PhaseState) : symplecticJ (symplecticJ Y) = -Y := by
  ext <;> simp

/-- The canonical symplectic form is skew-symmetric. -/
theorem symplecticForm_skew (Y₁ Y₂ : PhaseState) :
    symplecticForm Y₁ Y₂ = -symplecticForm Y₂ Y₁ := by
  rw [symplecticForm_def, symplecticForm_def]
  have h1 : (∫ x : Vec2, inner ℝ (Y₁.A x) (Y₂.Pi x)) = ∫ x : Vec2, inner ℝ (Y₂.Pi x) (Y₁.A x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  have h2 : (∫ x : Vec2, inner ℝ (Y₁.Pi x) (Y₂.A x)) = ∫ x : Vec2, inner ℝ (Y₂.A x) (Y₁.Pi x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  rw [h1, h2, real_inner_comm Y₂.p Y₁.q, real_inner_comm Y₂.q Y₁.p]; ring

/-- The symplectic form vanishes on the diagonal. -/
@[simp] theorem symplecticForm_self (Y : PhaseState) : symplecticForm Y Y = 0 := by
  linarith [symplecticForm_skew Y Y]

/-- Affine transformation law of `symplecticForm` under `phaseTranslate a θ`. -/
theorem symplecticForm_phaseTranslate (a : Vec2) (θ : ℝ) (Y₁ Y₂ : PhaseState) :
    symplecticForm (phaseTranslate a θ Y₁) (phaseTranslate a θ Y₂) =
      symplecticForm Y₁ Y₂ + inner ℝ a Y₂.p - inner ℝ Y₁.p a + θ * Y₂.M - Y₁.M * θ := by
  rw [symplecticForm_def, symplecticForm_def]
  simp only [phaseTranslate_A, phaseTranslate_Pi, phaseTranslate_q, phaseTranslate_p,
    phaseTranslate_φ, phaseTranslate_M]
  rw [integral_sub_right_eq_self (μ := volume) (fun y : Vec2 ↦ inner ℝ (Y₁.A y) (Y₂.Pi y)) a,
    integral_sub_right_eq_self (μ := volume) (fun y : Vec2 ↦ inner ℝ (Y₁.Pi y) (Y₂.A y)) a,
    inner_add_left, inner_add_right]
  ring

/-- The differential of `phaseTranslate a θ` preserves the canonical symplectic form. -/
theorem symplecticForm_phaseTranslate_sub (a : Vec2) (θ : ℝ) (Y₁ Y₂ Z₁ Z₂ : PhaseState) :
    symplecticForm (phaseTranslate a θ Y₁ - phaseTranslate a θ Y₂)
      (phaseTranslate a θ Z₁ - phaseTranslate a θ Z₂) =
      symplecticForm (Y₁ - Y₂) (Z₁ - Z₂) := by
  rw [symplecticForm_def, symplecticForm_def]
  simp only [PhaseState.sub_A, PhaseState.sub_Pi, PhaseState.sub_q, PhaseState.sub_p,
    PhaseState.sub_φ, PhaseState.sub_M, phaseTranslate_A, phaseTranslate_Pi, phaseTranslate_q,
    phaseTranslate_p, phaseTranslate_φ, phaseTranslate_M, add_sub_add_right_eq_sub, Pi.sub_apply]
  rw [integral_sub_right_eq_self (μ := volume)
      (fun y : Vec2 ↦ inner ℝ (Y₁.A y - Y₂.A y) (Z₁.Pi y - Z₂.Pi y)) a,
    integral_sub_right_eq_self (μ := volume)
      (fun y : Vec2 ↦ inner ℝ (Y₁.Pi y - Y₂.Pi y) (Z₁.A y - Z₂.A y)) a]

/-- Translating by `(0, 0)` is the identity. -/
@[simp] theorem phaseTranslate_zero (Y : PhaseState) : phaseTranslate 0 0 Y = Y := by
  ext <;> simp

/-- `phaseTranslate` is an additive group action of `Vec2 × ℝ` on `PhaseState`. -/
theorem phaseTranslate_add (a₁ a₂ : Vec2) (θ₁ θ₂ : ℝ) (Y : PhaseState) :
    phaseTranslate a₁ θ₁ (phaseTranslate a₂ θ₂ Y) =
      phaseTranslate (a₁ + a₂) (θ₁ + θ₂) Y := by
  ext <;> simp [sub_sub, add_assoc]
  · abel
  · ring

/-! #### Non-vacuity witness for `MemWeightedPhaseSpace` with nonzero field `A` -/

private theorem schwartz_integral_ibp (s : 𝓢(Vec2, ℝ)) {φ : Vec2 → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφs : HasCompactSupport φ) (v : Vec2) :
    ∫ x : Vec2, (∂_{v} s) x * φ x = -∫ x : Vec2, s x * fderiv ℝ φ x v := by
  let sφ : 𝓢(Vec2, ℝ) := hφs.toSchwartzMap hφ
  have h := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume) s sφ v
  have hl : (∫ x : Vec2, s x * (∂_{v} sφ) x) = ∫ x : Vec2, s x * fderiv ℝ φ x v := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; rfl
  rw [hl] at h; change ∫ x : Vec2, (∂_{v} s) x * sφ x = _ at *; linarith

/-- Non-vacuity witness: there exists a phase state `Y` with nonzero magnetic potential `Y.A ≠ 0`
that belongs to `MemWeightedPhaseSpace β Y` for every weight exponent `β : ℝ`. -/
theorem exists_nonzero_phaseState_memWeightedPhaseSpace :
    ∃ Y : PhaseState, Y.A ≠ 0 ∧ ∀ β : ℝ, MemWeightedPhaseSpace β Y := by
  let e₀ : Vec2 := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : Vec2 := EuclideanSpace.single 1 (1 : ℝ)
  let sψ : 𝓢(Vec2, ℝ) := (radialBump_compactSupport 2).toSchwartzMap (radialBump_smooth 2)
  let s₀ : 𝓢(Vec2, ℝ) := ∂_{e₁} sψ
  let s₁ : 𝓢(Vec2, ℝ) := -(∂_{e₀} sψ)
  let A : Vec2 → Vec2 := fun x ↦ WithLp.toLp 2 ![s₀ x, s₁ x]
  let g : Fin 2 → Vec2 → Vec2 := fun j x ↦
    WithLp.toLp 2 ![(∂_{EuclideanSpace.single j (1 : ℝ)} s₀) x,
      (∂_{EuclideanSpace.single j (1 : ℝ)} s₁) x]
  have hA_cont : Continuous A := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i; exacts [s₀.continuous, s₁.continuous])
  have hA_ne : A ≠ 0 := by
    intro hzero
    have hsψ_coe : (sψ : Vec2 → ℝ) = radialBump 2 := rfl
    have hfderiv0 : ∀ x : Vec2, fderiv ℝ (radialBump 2) x = 0 := fun x ↦ by
      have hx : A x = 0 := congrFun hzero x
      have hx0 : fderiv ℝ (radialBump 2) x e₁ = 0 := by
        have h : (∂_{e₁} sψ) x = 0 := congrArg (fun v : Vec2 ↦ v 0) hx
        rwa [SchwartzMap.lineDerivOp_apply_eq_fderiv, hsψ_coe] at h
      have hx1 : fderiv ℝ (radialBump 2) x e₀ = 0 := by
        have h : -((∂_{e₀} sψ) x) = 0 := congrArg (fun v : Vec2 ↦ v 1) hx
        rwa [neg_eq_zero, SchwartzMap.lineDerivOp_apply_eq_fderiv, hsψ_coe] at h
      ext v
      have hv : v = v 0 • e₀ + v 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
      conv_lhs => rw [hv]
      simp [map_add, map_smul, hx0, hx1]
    have hconst := is_const_of_fderiv_eq_zero ((radialBump_smooth 2).differentiable (by simp))
      hfderiv0
    let x₂ : Vec2 := EuclideanSpace.single 0 (Real.sqrt 2)
    have hx₂ : ‖x₂‖ ^ 2 = 2 := by rw [norm_sq_single_zero, Real.sq_sqrt (by norm_num)]
    linarith [hconst x₂ 0, radialBump_eq_one 2 hx₂,
      radialBump_eq_zero_of_abs 2 (x := 0) (by norm_num)]
  have hA_div : IsWeakDivFree A := by
    refine ⟨hA_cont.locallyIntegrable, fun φ hφ hφs ↦ ?_⟩
    have h0 := schwartz_integral_ibp s₀ hφ hφs e₀
    have h1 := schwartz_integral_ibp s₁ hφ hφs e₁
    have hint : ∀ (s : 𝓢(Vec2, ℝ)) (v : Vec2), Integrable (fun x : Vec2 ↦ s x * fderiv ℝ φ x v) :=
      fun s v ↦ (s.continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const))
        |>.integrable_of_hasCompactSupport (hasCompactSupport_fderiv_apply hφs v).mul_left
    have hsum :
        (∫ x : Vec2, ∑ j : Fin 2, A x j * fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) =
          (∫ x : Vec2, s₀ x * fderiv ℝ φ x e₀) + ∫ x : Vec2, s₁ x * fderiv ℝ φ x e₁ := by
      simp_rw [Fin.sum_univ_two]; exact integral_add (hint s₀ e₀) (hint s₁ e₁)
    have hcomm : (∫ x : Vec2, (∂_{e₀} s₀) x * φ x) + (∫ x : Vec2, (∂_{e₁} s₁) x * φ x) = 0 := by
      have hneg : ∀ x : Vec2, (∂_{e₁} s₁) x = -((∂_{e₀} s₀) x) := fun x ↦ by
        let t : 𝓢(Vec2, ℝ) := ∂_{e₀} sψ
        change (∂_{e₁} (-t)) x = -((∂_{e₀} (∂_{e₁} sψ)) x)
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,
          show ((-t : 𝓢(Vec2, ℝ)) : Vec2 → ℝ) = -(t : Vec2 → ℝ) from rfl,
          fderiv_neg, neg_apply, ← SchwartzMap.lineDerivOp_apply_eq_fderiv]
        change -((∂_{e₁} (∂_{e₀} sψ)) x) = -((∂_{e₀} (∂_{e₁} sψ)) x)
        rw [SchwartzMap.lineDerivOp_comm sψ e₁ e₀]
      have hfun : (fun x : Vec2 ↦ (∂_{e₁} s₁) x * φ x) =
          fun x : Vec2 ↦ -((∂_{e₀} s₀) x * φ x) := by ext x; rw [hneg x]; ring
      rw [hfun, integral_neg, add_neg_cancel]
    linarith
  have hwp : ∀ j : Fin 2, HasWeakPartial j A (g j) := fun j ↦ by
    have hgj_cont : Continuous (g j) := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      exacts [(∂_{EuclideanSpace.single j (1 : ℝ)} s₀).continuous,
        (∂_{EuclideanSpace.single j (1 : ℝ)} s₁).continuous])
    refine ⟨hA_cont.locallyIntegrable, hgj_cont.locallyIntegrable, fun φ hφ hφs i ↦ ?_⟩
    fin_cases i
    exacts [schwartz_integral_ibp s₀ hφ hφs (EuclideanSpace.single j (1 : ℝ)),
      schwartz_integral_ibp s₁ hφ hφs (EuclideanSpace.single j (1 : ℝ))]
  refine ⟨⟨A, 0, 0, 0, 0, 0⟩, hA_ne, fun β ↦
    ⟨hA_div, isWeakDivFree_zero, ⟨g 0, hwp 0⟩, ⟨g 1, hwp 1⟩, ?_,
      HasCompactSupport.zero.memPolyWeightedL2 continuous_const β⟩⟩
  let G : Vec2 → WithLp 2 (Vec2 × Vec2) := fun x ↦ WithLp.toLp 2 (g 0 x, g 1 x)
  have hterm : ∀ (s : 𝓢(Vec2, ℝ)) (v : WithLp 2 (Vec2 × Vec2)),
      MemPolyWeightedL2 β (fun x : Vec2 ↦ s x • v) := fun s v ↦ by
    rw [memPolyWeightedL2_iff]
    exact (((memPolyWeightedL2_iff β (s : Vec2 → ℝ)).mp (s.memPolyWeightedL2 β)).norm.const_mul
      ‖v‖).mono' (s.continuous.smul continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by rw [norm_smul, mul_comm])
  have hG_eq : G =
      ((fun x : Vec2 ↦ (∂_{e₀} s₀) x • WithLp.toLp 2 (e₀, (0 : Vec2))) +
       (fun x : Vec2 ↦ (∂_{e₀} s₁) x • WithLp.toLp 2 (e₁, (0 : Vec2)))) +
      ((fun x : Vec2 ↦ (∂_{e₁} s₀) x • WithLp.toLp 2 ((0 : Vec2), e₀)) +
       (fun x : Vec2 ↦ (∂_{e₁} s₁) x • WithLp.toLp 2 ((0 : Vec2), e₁))) := by
    ext x : 1; apply WithLp.ofLp_injective 2
    apply Prod.ext <;> (ext i; fin_cases i <;> simp [G, g, e₀, e₁])
  refine (hG_eq ▸ ((hterm _ _).add (hterm _ _)).add ((hterm _ _).add (hterm _ _))).congr_ae ?_
  filter_upwards [(weakPartial_ae_eq_of_hasWeakPartial (hwp 0)).symm,
    (weakPartial_ae_eq_of_hasWeakPartial (hwp 1)).symm] with x hx0 hx1
  simp only [G, weakGrad_def, hx0, hx1]

end PhaseSpace

end MaxwellLorentz
