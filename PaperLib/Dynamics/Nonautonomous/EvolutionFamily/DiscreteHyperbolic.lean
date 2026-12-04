module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Autonomous Discrete Exponential Dichotomies and Hyperbolic Operators

This module develops autonomous discrete exponential dichotomies on $\mathbb{Z}$ for invertible
continuous linear operators $V : E \simeq_L[\mathbb{R}] E$ on finite-dimensional real normed
spaces, establishing the Papaschinopoulos–Schinas (1984) equivalence between having no complex
eigenvalues on the unit circle and admitting a discrete exponential dichotomy in an arbitrary norm.

## Main declarations

- `PaperLib.Dynamics.clmZPow`: integer powers of a continuous linear automorphism via
  `ContinuousLinearEquiv.toUnit`, with `PaperLib.Dynamics.clmZPow_def`,
  `PaperLib.Dynamics.clmZPow_zero`, `PaperLib.Dynamics.clmZPow_one`,
  `PaperLib.Dynamics.clmZPow_neg_one`, `PaperLib.Dynamics.clmZPow_add`,
  `PaperLib.Dynamics.clmZPow_comp`, `PaperLib.Dynamics.clmZPow_natCast`,
  `PaperLib.Dynamics.clmZPow_neg`, and `PaperLib.Dynamics.clmZPow_complexify`.
- `PaperLib.Dynamics.HasDiscreteExpDichotomyWith`, `PaperLib.Dynamics.HasDiscreteExpDichotomy`:
  autonomous discrete exponential dichotomy on $\mathbb{Z}$ with explicit projection and constants
  $(P, K, \alpha)$ and its existential form, together with the reduction to nonnegative powers
  (`PaperLib.Dynamics.hasDiscreteExpDichotomyWith_iff_pow`).
- `PaperLib.Dynamics.HasNoUnitCircleEigenvalues`: spectral hyperbolicity predicate asserting that no
  complex root of the characteristic polynomial lies on the unit circle, with equivalences to
  eigenvalues of `V.complexify`
  (`PaperLib.Dynamics.hasNoUnitCircleEigenvalues_iff_hasEigenvalue_complexify`), base change
  `V.toLinearMap.baseChange ℂ`
  (`PaperLib.Dynamics.hasNoUnitCircleEigenvalues_iff_hasEigenvalue_baseChange`), and basis matrix
  representations (`PaperLib.Dynamics.hasNoUnitCircleEigenvalues_iff_toMatrix`).
- `PaperLib.Dynamics.HasNoUnitCircleEigenvalues.hasDiscreteExpDichotomy`,
  `PaperLib.Dynamics.HasDiscreteExpDichotomy.hasNoUnitCircleEigenvalues`: the
  Papaschinopoulos–Schinas theorem characterizing discrete exponential dichotomies by the absence of
  unit-circle eigenvalues.
- `PaperLib.Dynamics.hasDiscreteExpDichotomyWith_id_of_eigenvalues_lt_one`,
  `PaperLib.Dynamics.hasDiscreteExpDichotomyWith_zero_of_one_lt_eigenvalues`: pure contracting and
  pure expanding specializations.
- Concrete positive and negative witnesses on $\mathbb{R}$ and $\mathbb{R} \times \mathbb{R}$
  (`PaperLib.Dynamics.prodDiagCLE`,
  `PaperLib.Dynamics.hasDiscreteExpDichotomyWith_prodDiagCLE_half_two`,
  `PaperLib.Dynamics.not_hasDiscreteExpDichotomy_refl_real`,
  `PaperLib.Dynamics.not_hasDiscreteExpDichotomy_prodDiagCLE_one_two`).

## References

- G. Papaschinopoulos and J. Schinas, *Criteria for an exponential dichotomy of difference
  equations*, Czechoslovak Math. J. 35 (1985), 295–299 (and *On the exponential dichotomy of
  autonomous difference equations*, 1984).
-/

public section

namespace PaperLib.Dynamics

open Polynomial

/-! ### 1. Integer powers of a continuous linear automorphism -/

section ClmZPow

variable {𝕜 E : Type*} [Semiring 𝕜] [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜 E]

/-- The `n`-th integer power of a continuous linear automorphism `V : E ≃L[𝕜] E` as a continuous
linear endomorphism `E →L[𝕜] E`, defined via `ContinuousLinearEquiv.toUnit`. -/
def clmZPow (V : E ≃L[𝕜] E) (n : ℤ) : E →L[𝕜] E :=
  ((ContinuousLinearEquiv.toUnit V ^ n : (E →L[𝕜] E)ˣ) : E →L[𝕜] E)

/-- Definitional characterization of `clmZPow`. -/
theorem clmZPow_def (V : E ≃L[𝕜] E) (n : ℤ) :
    clmZPow V n = ((ContinuousLinearEquiv.toUnit V ^ n : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) := by
  rfl

@[simp]
theorem clmZPow_zero (V : E ≃L[𝕜] E) : clmZPow V 0 = ContinuousLinearMap.id 𝕜 E := by
  simp only [clmZPow_def, zpow_zero, Units.val_one]
  rfl

@[simp]
theorem clmZPow_one (V : E ≃L[𝕜] E) : clmZPow V 1 = (V : E →L[𝕜] E) := by
  simp only [clmZPow_def, zpow_one]
  rfl

@[simp]
theorem clmZPow_neg_one (V : E ≃L[𝕜] E) : clmZPow V (-1) = (V.symm : E →L[𝕜] E) := by
  simp only [clmZPow_def, zpow_neg_one]
  rfl

/-- Addition law for `clmZPow`: `V ^ (m + n) = (V ^ m) ∘L (V ^ n)`. -/
theorem clmZPow_add (V : E ≃L[𝕜] E) (m n : ℤ) :
    clmZPow V (m + n) = (clmZPow V m).comp (clmZPow V n) := by
  simp only [clmZPow_def, zpow_add, Units.val_mul, ContinuousLinearMap.mul_def]

@[simp]
theorem clmZPow_comp (V : E ≃L[𝕜] E) (m n : ℤ) :
    (clmZPow V m).comp (clmZPow V n) = clmZPow V (m + n) :=
  (clmZPow_add V m n).symm

@[simp]
theorem clmZPow_natCast (V : E ≃L[𝕜] E) (k : ℕ) :
    clmZPow V (k : ℤ) = (V : E →L[𝕜] E) ^ k := by
  simp only [clmZPow_def, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

/-- Negation law for `clmZPow`: `clmZPow V (-n) = clmZPow V.symm n`. -/
theorem clmZPow_neg (V : E ≃L[𝕜] E) (n : ℤ) : clmZPow V (-n) = clmZPow V.symm n := by
  have hinv : (ContinuousLinearEquiv.toUnit V)⁻¹ = ContinuousLinearEquiv.toUnit V.symm :=
    Units.ext rfl
  simp only [clmZPow_def, zpow_neg, ← inv_zpow, hinv]

/-- Negative natural powers of `V` equal natural powers of `V.symm`. -/
theorem clmZPow_neg_natCast (V : E ≃L[𝕜] E) (k : ℕ) :
    clmZPow V (-(k : ℤ)) = (V.symm : E →L[𝕜] E) ^ k := by
  rw [clmZPow_neg, clmZPow_natCast]

/-- Any operator commuting with `V` commutes with `clmZPow V n` for all `n : ℤ`. -/
theorem clmZPow_commute {V : E ≃L[𝕜] E} {P : E →L[𝕜] E}
    (hPV : P.comp (V : E →L[𝕜] E) = (V : E →L[𝕜] E).comp P) (n : ℤ) :
    P.comp (clmZPow V n) = (clmZPow V n).comp P := by
  have hPV_comm : Commute P (V : E →L[𝕜] E) := hPV
  have hPV_symm : Commute P (V.symm : E →L[𝕜] E) := by
    calc P * (V.symm : E →L[𝕜] E)
        = P.comp (V.symm : E →L[𝕜] E) := rfl
      _ = ((V.symm : E →L[𝕜] E).comp (V : E →L[𝕜] E)).comp (P.comp (V.symm : E →L[𝕜] E)) := by
            rw [ContinuousLinearEquiv.coe_symm_comp_coe, ContinuousLinearMap.id_comp]
      _ = (V.symm : E →L[𝕜] E).comp (((V : E →L[𝕜] E).comp P).comp (V.symm : E →L[𝕜] E)) := rfl
      _ = (V.symm : E →L[𝕜] E).comp ((P.comp (V : E →L[𝕜] E)).comp (V.symm : E →L[𝕜] E)) := by
            rw [hPV]
      _ = (V.symm : E →L[𝕜] E).comp (P.comp ((V : E →L[𝕜] E).comp (V.symm : E →L[𝕜] E))) := rfl
      _ = (V.symm : E →L[𝕜] E) * P := by
            rw [ContinuousLinearEquiv.coe_comp_coe_symm, ContinuousLinearMap.comp_id]; rfl
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, clmZPow_natCast]
    exact (hPV_comm.pow_right k).eq
  | negSucc k =>
    rw [Int.negSucc_eq, ← Nat.cast_add_one, clmZPow_neg_natCast]
    exact (hPV_symm.pow_right (k + 1)).eq

end ClmZPow

section ClmZPowComplexify

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Complexification commutes with `clmZPow`. -/
@[simp]
theorem clmZPow_complexify (V : E ≃L[ℝ] E) (n : ℤ) :
    (clmZPow V n).complexify = clmZPow V.complexify n := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, clmZPow_natCast, clmZPow_natCast,
      ContinuousLinearMap.complexify_pow, ContinuousLinearEquiv.toContinuousLinearMap_complexify]
  | negSucc k =>
    rw [Int.negSucc_eq, ← Nat.cast_add_one, clmZPow_neg_natCast, clmZPow_neg_natCast,
      ContinuousLinearMap.complexify_pow, ContinuousLinearEquiv.complexify_symm,
      ContinuousLinearEquiv.toContinuousLinearMap_complexify]

end ClmZPowComplexify

/-! ### 2. Autonomous discrete exponential dichotomies on `ℤ` -/

section DiscreteDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An invertible operator `V : E ≃L[ℝ] E` admits an autonomous discrete exponential dichotomy on
`ℤ` with projection `P` and constants `K ≥ 1`, `α > 0` if `P` is idempotent, commutes with `V`,
and satisfies `‖V^n P V^(-k)‖ ≤ K exp(-α(n - k))` for `k ≤ n` and
`‖V^n (I - P) V^(-k)‖ ≤ K exp(-α(k - n))` for `n ≤ k`. -/
def HasDiscreteExpDichotomyWith (V : E ≃L[ℝ] E) (P : E →L[ℝ] E) (K α : ℝ) : Prop :=
  1 ≤ K ∧ 0 < α ∧ IsIdempotentElem P ∧ P.comp (V : E →L[ℝ] E) = (V : E →L[ℝ] E).comp P ∧
  (∀ n k : ℤ, k ≤ n →
    ‖(clmZPow V n).comp (P.comp (clmZPow V (-k)))‖ ≤ K * Real.exp (-α * (n - k))) ∧
  (∀ n k : ℤ, n ≤ k →
    ‖(clmZPow V n).comp ((ContinuousLinearMap.id ℝ E - P).comp (clmZPow V (-k)))‖ ≤
      K * Real.exp (-α * (k - n)))

/-- Definitional characterization of `HasDiscreteExpDichotomyWith`. -/
theorem hasDiscreteExpDichotomyWith_def (V : E ≃L[ℝ] E) (P : E →L[ℝ] E) (K α : ℝ) :
    HasDiscreteExpDichotomyWith V P K α ↔
      1 ≤ K ∧ 0 < α ∧ IsIdempotentElem P ∧ P.comp (V : E →L[ℝ] E) = (V : E →L[ℝ] E).comp P ∧
      (∀ n k : ℤ, k ≤ n →
        ‖(clmZPow V n).comp (P.comp (clmZPow V (-k)))‖ ≤ K * Real.exp (-α * (n - k))) ∧
      (∀ n k : ℤ, n ≤ k →
        ‖(clmZPow V n).comp ((ContinuousLinearMap.id ℝ E - P).comp (clmZPow V (-k)))‖ ≤
          K * Real.exp (-α * (k - n))) :=
  Iff.rfl

@[grind =]
theorem hasDiscreteExpDichotomyWith_iff {V : E ≃L[ℝ] E} {P : E →L[ℝ] E} {K α : ℝ} :
    HasDiscreteExpDichotomyWith V P K α ↔
      1 ≤ K ∧ 0 < α ∧ IsIdempotentElem P ∧ P.comp (V : E →L[ℝ] E) = (V : E →L[ℝ] E).comp P ∧
      (∀ n k : ℤ, k ≤ n →
        ‖(clmZPow V n).comp (P.comp (clmZPow V (-k)))‖ ≤ K * Real.exp (-α * (n - k))) ∧
      (∀ n k : ℤ, n ≤ k →
        ‖(clmZPow V n).comp ((ContinuousLinearMap.id ℝ E - P).comp (clmZPow V (-k)))‖ ≤
          K * Real.exp (-α * (k - n))) :=
  Iff.rfl

/-- Existence of an autonomous discrete exponential dichotomy on `ℤ` for `V : E ≃L[ℝ] E`. -/
def HasDiscreteExpDichotomy (V : E ≃L[ℝ] E) : Prop :=
  ∃ P K α, HasDiscreteExpDichotomyWith V P K α

/-- Definitional characterization of `HasDiscreteExpDichotomy`. -/
theorem hasDiscreteExpDichotomy_def (V : E ≃L[ℝ] E) :
    HasDiscreteExpDichotomy V ↔ ∃ P K α, HasDiscreteExpDichotomyWith V P K α :=
  Iff.rfl

@[grind =]
theorem hasDiscreteExpDichotomy_iff {V : E ≃L[ℝ] E} :
    HasDiscreteExpDichotomy V ↔ ∃ P K α, HasDiscreteExpDichotomyWith V P K α :=
  Iff.rfl

namespace HasDiscreteExpDichotomyWith

variable {V : E ≃L[ℝ] E} {P : E →L[ℝ] E} {K α : ℝ}

/-- Lower bound `1 ≤ K` on the dichotomy constant. -/
theorem one_le_K (hd : HasDiscreteExpDichotomyWith V P K α) : 1 ≤ K :=
  hd.1

/-- Positivity `0 < α` of the dichotomy exponent. -/
theorem pos_alpha (hd : HasDiscreteExpDichotomyWith V P K α) : 0 < α :=
  hd.2.1

/-- Idempotence of the dichotomy projection `P`. -/
theorem isIdempotentElem (hd : HasDiscreteExpDichotomyWith V P K α) : IsIdempotentElem P :=
  hd.2.2.1

/-- Commutation of the dichotomy projection `P` with `V`. -/
theorem comm_V (hd : HasDiscreteExpDichotomyWith V P K α) :
    P.comp (V : E →L[ℝ] E) = (V : E →L[ℝ] E).comp P :=
  hd.2.2.2.1

/-- Commutation of the dichotomy projection `P` with all integer powers `clmZPow V m`. -/
theorem comm_clmZPow (hd : HasDiscreteExpDichotomyWith V P K α) (m : ℤ) :
    P.comp (clmZPow V m) = (clmZPow V m).comp P :=
  clmZPow_commute hd.comm_V m

/-- Forward stable contraction bound on nonnegative powers `V ^ m ∘L P`. -/
theorem norm_pow_comp_proj_le (hd : HasDiscreteExpDichotomyWith V P K α) (m : ℕ) :
    ‖((V : E →L[ℝ] E) ^ m).comp P‖ ≤ K * Real.exp (-α * m) := by
  have h := hd.2.2.2.2.1 (m : ℤ) 0 (Int.natCast_nonneg m)
  simpa using h

/-- Backward unstable contraction bound on nonnegative powers `(V⁻¹) ^ m ∘L (I - P)`. -/
theorem norm_symm_pow_comp_id_sub_proj_le (hd : HasDiscreteExpDichotomyWith V P K α) (m : ℕ) :
    ‖((V.symm : E →L[ℝ] E) ^ m).comp (ContinuousLinearMap.id ℝ E - P)‖ ≤
      K * Real.exp (-α * m) := by
  have h := hd.2.2.2.2.2 (-(m : ℤ)) 0 (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg m))
  rw [neg_zero, clmZPow_zero, ContinuousLinearMap.comp_id, clmZPow_neg_natCast] at h
  simpa using h

end HasDiscreteExpDichotomyWith

/-- Reduction of `HasDiscreteExpDichotomyWith V P K α` to nonnegative-power bounds on
`V ^ m ∘L P` and `(V⁻¹) ^ m ∘L (id - P)`. -/
theorem hasDiscreteExpDichotomyWith_iff_pow {V : E ≃L[ℝ] E} {P : E →L[ℝ] E} {K α : ℝ} :
    HasDiscreteExpDichotomyWith V P K α ↔
      1 ≤ K ∧ 0 < α ∧ IsIdempotentElem P ∧ P.comp (V : E →L[ℝ] E) = (V : E →L[ℝ] E).comp P ∧
      (∀ m : ℕ, ‖((V : E →L[ℝ] E) ^ m).comp P‖ ≤ K * Real.exp (-α * m)) ∧
      (∀ m : ℕ, ‖((V.symm : E →L[ℝ] E) ^ m).comp (ContinuousLinearMap.id ℝ E - P)‖ ≤
        K * Real.exp (-α * m)) := by
  refine ⟨fun hd ↦ ⟨hd.one_le_K, hd.pos_alpha, hd.isIdempotentElem, hd.comm_V,
    hd.norm_pow_comp_proj_le, hd.norm_symm_pow_comp_id_sub_proj_le⟩, ?_⟩
  rintro ⟨hK, hα, hidem, hcomm, hfwd, hbwd⟩
  refine ⟨hK, hα, hidem, hcomm, ?_, ?_⟩
  · intro n k hkn
    have hcomm_k : P.comp (clmZPow V (-k)) = (clmZPow V (-k)).comp P := clmZPow_commute hcomm (-k)
    have hdiff : ((n - k).toNat : ℤ) = n - k := Int.toNat_of_nonneg (sub_nonneg.mpr hkn)
    have hdiffR : ((n - k).toNat : ℝ) = (n : ℝ) - (k : ℝ) := by exact_mod_cast hdiff
    rw [hcomm_k, ← ContinuousLinearMap.comp_assoc, clmZPow_comp, ← sub_eq_add_neg, ← hdiff,
      clmZPow_natCast, ← hdiffR]
    exact hfwd (n - k).toNat
  · intro n k hnk
    have hcomm_sub : (ContinuousLinearMap.id ℝ E - P).comp (V : E →L[ℝ] E) =
        (V : E →L[ℝ] E).comp (ContinuousLinearMap.id ℝ E - P) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, hcomm]
    have hcomm_k : (ContinuousLinearMap.id ℝ E - P).comp (clmZPow V (-k)) =
        (clmZPow V (-k)).comp (ContinuousLinearMap.id ℝ E - P) :=
      clmZPow_commute hcomm_sub (-k)
    have hdiff : ((k - n).toNat : ℤ) = k - n := Int.toNat_of_nonneg (sub_nonneg.mpr hnk)
    have hdiffR : ((k - n).toNat : ℝ) = (k : ℝ) - (n : ℝ) := by exact_mod_cast hdiff
    have hneg : n + -k = -((k - n).toNat : ℤ) := by omega
    rw [hcomm_k, ← ContinuousLinearMap.comp_assoc, clmZPow_comp, hneg, clmZPow_neg_natCast,
      ← hdiffR]
    exact hbwd (k - n).toNat

end DiscreteDichotomy

/-! ### 3. Complex eigenvalue characterization -/

section SpectrumCharacterization

private lemma hasEigenvalue_complexify_iff_hasEigenvalue_baseChange {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E →L[ℝ] E) (μ : ℂ) :
    Module.End.HasEigenvalue V.complexify.toLinearMap μ ↔
      Module.End.HasEigenvalue (V.toLinearMap.baseChange ℂ) μ := by
  let e := TauCeti.tensorEquivComplexification E
  have he : ∀ u, e ((V.toLinearMap.baseChange ℂ) u) = V.complexify.toLinearMap (e u) := fun u ↦
    TauCeti.tensorEquivComplexification_baseChange V u
  constructor
  · intro h
    obtain ⟨z, hz_mem, hz_ne⟩ := h.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := e.symm z) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      apply e.injective
      rw [he (e.symm z), e.apply_symm_apply, map_smul, e.apply_symm_apply]
      exact Module.End.mem_eigenspace_iff.mp hz_mem
    · intro h0
      exact hz_ne (e.symm.injective (by simpa using h0))
  · intro h
    obtain ⟨u, hu_mem, hu_ne⟩ := h.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := e u) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, ← he u, ← map_smul]
      exact congrArg e (Module.End.mem_eigenspace_iff.mp hu_mem)
    · intro h0
      exact hu_ne (e.injective (by simpa using h0))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An endomorphism `V : E →L[ℝ] E` on a finite-dimensional real normed space has no unit-circle
eigenvalues if every complex root `μ` of its characteristic polynomial satisfies `‖μ‖ ≠ 1`. -/
def HasNoUnitCircleEigenvalues (V : E →L[ℝ] E) : Prop :=
  ∀ μ ∈ (V.toLinearMap.charpoly.map Complex.ofRealHom).roots, ‖μ‖ ≠ 1

/-- Definitional characterization of `HasNoUnitCircleEigenvalues`. -/
theorem hasNoUnitCircleEigenvalues_def (V : E →L[ℝ] E) :
    HasNoUnitCircleEigenvalues V ↔
      ∀ μ ∈ (V.toLinearMap.charpoly.map Complex.ofRealHom).roots, ‖μ‖ ≠ 1 :=
  Iff.rfl

@[grind =]
theorem hasNoUnitCircleEigenvalues_iff {V : E →L[ℝ] E} :
    HasNoUnitCircleEigenvalues V ↔
      ∀ μ ∈ (V.toLinearMap.charpoly.map Complex.ofRealHom).roots, ‖μ‖ ≠ 1 :=
  Iff.rfl

private lemma ofRealHom_eq_algebraMap : Complex.ofRealHom = algebraMap ℝ ℂ := by
  ext x
  simp [Complex.coe_algebraMap]

private lemma charpoly_baseChange_complex (V : E →L[ℝ] E) :
    (V.toLinearMap.baseChange ℂ).charpoly = V.toLinearMap.charpoly.map Complex.ofRealHom := by
  rw [LinearMap.charpoly_baseChange, ofRealHom_eq_algebraMap]

/-- Absence of unit-circle eigenvalues is equivalent to `V.toLinearMap.baseChange ℂ` having no
complex eigenvalue of modulus `1`. -/
theorem hasNoUnitCircleEigenvalues_iff_hasEigenvalue_baseChange (V : E →L[ℝ] E) :
    HasNoUnitCircleEigenvalues V ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue (V.toLinearMap.baseChange ℂ) μ → ‖μ‖ ≠ 1 := by
  have hne : (V.toLinearMap.baseChange ℂ).charpoly ≠ 0 :=
    (V.toLinearMap.baseChange ℂ).charpoly_monic.ne_zero
  simp only [hasNoUnitCircleEigenvalues_iff, ← charpoly_baseChange_complex,
    Polynomial.mem_roots hne, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]

/-- Absence of unit-circle eigenvalues is equivalent to `V.complexify` having no complex
eigenvalue of modulus `1`. -/
theorem hasNoUnitCircleEigenvalues_iff_hasEigenvalue_complexify (V : E →L[ℝ] E) :
    HasNoUnitCircleEigenvalues V ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue V.complexify.toLinearMap μ → ‖μ‖ ≠ 1 := by
  rw [hasNoUnitCircleEigenvalues_iff_hasEigenvalue_baseChange]
  simp_rw [hasEigenvalue_complexify_iff_hasEigenvalue_baseChange]

/-- Matrix characterization via a basis `b : Module.Basis (Fin n) ℝ E`. -/
theorem hasNoUnitCircleEigenvalues_iff_toMatrix {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (V : E →L[ℝ] E) :
    HasNoUnitCircleEigenvalues V ↔
      ∀ μ ∈ ((LinearMap.toMatrix b b V.toLinearMap).map Complex.ofRealHom).charpoly.roots,
        ‖μ‖ ≠ 1 := by
  rw [hasNoUnitCircleEigenvalues_iff, Matrix.charpoly_map, LinearMap.charpoly_toMatrix]

/-- Eigenvalue characterization via the complexified basis matrix
`LinearMap.toMatrix b b V.toLinearMap`. -/
theorem hasNoUnitCircleEigenvalues_iff_toMatrix_hasEigenvalue {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (V : E →L[ℝ] E) :
    HasNoUnitCircleEigenvalues V ↔
      ∀ μ : ℂ,
        Module.End.HasEigenvalue
          ((LinearMap.toMatrix b b V.toLinearMap).map Complex.ofRealHom).toLin' μ → ‖μ‖ ≠ 1 := by
  rw [hasNoUnitCircleEigenvalues_iff_toMatrix b V]
  have hne : ((LinearMap.toMatrix b b V.toLinearMap).map Complex.ofRealHom).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  simp_rw [Polynomial.mem_roots hne, ← Matrix.charpoly_toLin',
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly]

/-- Matrix characterization for the continuous linear operator induced by a matrix
`A : Matrix (Fin n) (Fin n) ℝ` in a basis `b : Module.Basis (Fin n) ℝ E`. -/
theorem hasNoUnitCircleEigenvalues_toLin {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    HasNoUnitCircleEigenvalues (A.toLin b b).toContinuousLinearMap ↔
      ∀ μ ∈ (A.map Complex.ofRealHom).charpoly.roots, ‖μ‖ ≠ 1 := by
  rw [hasNoUnitCircleEigenvalues_iff, LinearMap.coe_toContinuousLinearMap,
    Matrix.charpoly_toLin, Matrix.charpoly_map]

end SpectrumCharacterization

/-! ### 4. Papaschinopoulos–Schinas (1984) hyperbolic splitting theorem -/

section RealHyperbolicSplitting

private lemma map_ofReal_ne_zero {q : ℝ[X]} (hq : q ≠ 0) : q.map Complex.ofRealHom ≠ 0 :=
  fun h ↦ hq (Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    (h.trans (Polynomial.map_zero _).symm))

/-- Every irreducible real polynomial has all its complex roots on a single circle `‖z‖ = c`. -/
private lemma norm_eq_of_mem_roots_map_of_irreducible {q : ℝ[X]} (hq : Irreducible q)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ (q.map Complex.ofRealHom).roots)
    (hz₂ : z₂ ∈ (q.map Complex.ofRealHom).roots) : ‖z₁‖ = ‖z₂‖ := by
  have hqm_ne : q.map Complex.ofRealHom ≠ 0 := map_ofReal_ne_zero hq.ne_zero
  have hev₁ : Polynomial.aeval z₁ q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← ofRealHom_eq_algebraMap]
    exact (Polynomial.mem_roots hqm_ne).mp hz₁
  have hev₂ : Polynomial.aeval z₂ q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← ofRealHom_eq_algebraMap]
    exact (Polynomial.mem_roots hqm_ne).mp hz₂
  have hdvd : ∀ {r : ℝ[X]}, ¬ IsUnit r → r ∣ q → Polynomial.aeval z₂ r = 0 := by
    intro r hr hdiv
    obtain ⟨s, rfl⟩ := hdiv
    have hs : IsUnit s := (hq.isUnit_or_isUnit rfl).resolve_left hr
    rw [map_mul] at hev₂
    exact (mul_eq_zero.mp hev₂).resolve_right (hs.map (Polynomial.aeval z₂)).ne_zero
  by_cases him : z₁.im = 0
  · have hz₁r : z₁ = (z₁.re : ℂ) := Complex.ext rfl (by simp [him])
    have hXdvd : X - C z₁.re ∣ q := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, ← Complex.ofReal_eq_zero,
        ← Complex.coe_algebraMap, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
        Complex.coe_algebraMap, ← hz₁r, hev₁]
    have hz₂_eq := hdvd (Polynomial.not_isUnit_X_sub_C z₁.re) hXdvd
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap, ← hz₁r,
      sub_eq_zero] at hz₂_eq
    rw [hz₂_eq]
  · let Q : ℝ[X] := X ^ 2 - C (2 * z₁.re) * X + C (‖z₁‖ ^ 2)
    have hQ : ∀ w : ℂ, Polynomial.aeval w Q = (w - z₁) * (w - starRingEnd ℂ z₁) := fun w ↦ by
      simp only [Q, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        Complex.coe_algebraMap, Complex.ofReal_ofNat]
      have h2 : ((2 * z₁.re : ℝ) : ℂ) = 2 * z₁.re := by push_cast; rfl
      linear_combination w * Complex.add_conj z₁ - Complex.mul_conj' z₁ + w * h2
    have hunit : ¬ IsUnit Q := fun hu ↦
      (hu.map (Polynomial.aeval z₁)).ne_zero (by rw [hQ, sub_self, zero_mul])
    have hz₂Q := hdvd hunit (Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero q hev₁ him)
    rcases mul_eq_zero.mp ((hQ z₂).symm.trans hz₂Q) with h | h
    · rw [sub_eq_zero.mp h]
    · rw [sub_eq_zero.mp h, Complex.norm_conj]

/-- Factorization of a nonzero real polynomial with no unit-circle complex roots into coprime
factors `ps * pu = p` with roots strictly inside and strictly outside the unit circle. -/
private lemma exists_isCoprime_mul_eq_of_norm_ne_one {p : ℝ[X]} (hp0 : p ≠ 0)
    (hno : ∀ μ ∈ (p.map Complex.ofRealHom).roots, ‖μ‖ ≠ 1) :
    ∃ ps pu : ℝ[X], IsCoprime ps pu ∧ ps * pu = p ∧ ps ≠ 0 ∧ pu ≠ 0 ∧
      (∀ μ ∈ (ps.map Complex.ofRealHom).roots, ‖μ‖ < 1) ∧
      (∀ μ ∈ (pu.map Complex.ofRealHom).roots, 1 < ‖μ‖) := by
  classical
  let F : Multiset ℝ[X] := UniqueFactorizationMonoid.normalizedFactors p
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hp0
  let S : ℝ[X] → Prop := fun q ↦ ∃ z ∈ (q.map Complex.ofRealHom).roots, ‖z‖ < 1
  let ps : ℝ[X] := (F.filter S).prod * (u : ℝ[X])
  let pu : ℝ[X] := (F.filter (¬S ·)).prod
  have hmul : ps * pu = p := by
    dsimp only [ps, pu]
    rw [mul_right_comm, Multiset.prod_filter_mul_prod_filter_not, hu]
  have hps_ne : ps ≠ 0 := fun h0 ↦ hp0 (by rw [← hmul, h0, zero_mul])
  have hpu_ne : pu ≠ 0 := fun h0 ↦ hp0 (by rw [← hmul, h0, mul_zero])
  have hps_roots : ∀ μ ∈ (ps.map Complex.ofRealHom).roots, ‖μ‖ < 1 := by
    intro μ hμ
    have hev : (ps.map Complex.ofRealHom).eval μ = 0 :=
      (Polynomial.mem_roots (map_ofReal_ne_zero hps_ne)).mp hμ
    have hu_unit : IsUnit ((u : ℝ[X]).map Complex.ofRealHom) :=
      u.isUnit.map (Polynomial.mapRingHom Complex.ofRealHom)
    have hu_ne : ((u : ℝ[X]).map Complex.ofRealHom).eval μ ≠ 0 :=
      (hu_unit.map (Polynomial.evalRingHom μ)).ne_zero
    have hprod_ev : ((F.filter S).prod.map Complex.ofRealHom).eval μ = 0 := by
      dsimp only [ps] at hev
      rw [Polynomial.map_mul, Polynomial.eval_mul] at hev
      exact (mul_eq_zero.mp hev).resolve_right hu_ne
    rw [← Polynomial.coe_mapRingHom, map_multiset_prod, Polynomial.eval_multiset_prod] at hprod_ev
    obtain ⟨qm, hqm_mem, hqm_ev⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod_ev)
    obtain ⟨q, hq_fs, rfl⟩ := Multiset.mem_map.mp hqm_mem
    have hq_fac : q ∈ F := (Multiset.mem_filter.mp hq_fs).1
    have hq_irr : Irreducible q :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_fac
    obtain ⟨z₀, hz₀_mem, hz₀_lt⟩ := (Multiset.mem_filter.mp hq_fs).2
    have hz_mem : μ ∈ (q.map Complex.ofRealHom).roots :=
      (Polynomial.mem_roots (map_ofReal_ne_zero hq_irr.ne_zero)).mpr hqm_ev
    rw [norm_eq_of_mem_roots_map_of_irreducible hq_irr hz_mem hz₀_mem]
    exact hz₀_lt
  have hpu_roots : ∀ μ ∈ (pu.map Complex.ofRealHom).roots, 1 < ‖μ‖ := by
    intro μ hμ
    have hev : (pu.map Complex.ofRealHom).eval μ = 0 :=
      (Polynomial.mem_roots (map_ofReal_ne_zero hpu_ne)).mp hμ
    have hprod_ev := hev
    dsimp only [pu] at hprod_ev
    rw [← Polynomial.coe_mapRingHom, map_multiset_prod, Polynomial.eval_multiset_prod] at hprod_ev
    obtain ⟨qm, hqm_mem, hqm_ev⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod_ev)
    obtain ⟨q, hq_fu, rfl⟩ := Multiset.mem_map.mp hqm_mem
    have hq_fac : q ∈ F := (Multiset.mem_filter.mp hq_fu).1
    have hq_irr : Irreducible q :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_fac
    have hz_mem : μ ∈ (q.map Complex.ofRealHom).roots :=
      (Polynomial.mem_roots (map_ofReal_ne_zero hq_irr.ne_zero)).mpr hqm_ev
    have hz_nlt : ¬ ‖μ‖ < 1 := fun hlt ↦ (Multiset.mem_filter.mp hq_fu).2 ⟨μ, hz_mem, hlt⟩
    have hμ_p : μ ∈ (p.map Complex.ofRealHom).roots := by
      refine (Polynomial.mem_roots (map_ofReal_ne_zero hp0)).mpr ?_
      rw [← hmul, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, hev, mul_zero]
    exact lt_of_le_of_ne (not_lt.mp hz_nlt) (hno μ hμ_p).symm
  have hcop : IsCoprime ps pu := by
    refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ ps pu).mpr fun z ↦ ?_
    by_cases hz : Polynomial.aeval z ps = 0
    · right
      intro hzu
      have hzs : z ∈ (ps.map Complex.ofRealHom).roots :=
        (Polynomial.mem_roots (map_ofReal_ne_zero hps_ne)).mpr
          (by
            rw [Polynomial.IsRoot, ofRealHom_eq_algebraMap, Polynomial.eval_map_algebraMap]
            exact hz)
      have hzu' : z ∈ (pu.map Complex.ofRealHom).roots :=
        (Polynomial.mem_roots (map_ofReal_ne_zero hpu_ne)).mpr
          (by
            rw [Polynomial.IsRoot, ofRealHom_eq_algebraMap, Polynomial.eval_map_algebraMap]
            exact hzu)
      linarith [hps_roots z hzs, hpu_roots z hzu']
    · exact Or.inl hz
  exact ⟨ps, pu, hcop, hmul, hps_ne, hpu_ne, hps_roots, hpu_roots⟩

/-- Telescoping expansion
`(T ^ m) v = μ ^ m • v + ∑ j < m, μ ^ (m - 1 - j) • (T ^ j) (T v - μ • v)`. -/
private lemma pow_apply_eq_smul_add_sum_sub {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (T : W →L[ℂ] W) (μ : ℂ) (v : W) (m : ℕ) :
    (T ^ m) v = μ ^ m • v +
      ∑ j ∈ Finset.range m, μ ^ (m - 1 - j) • (T ^ j) (T v - μ • v) := by
  let w : W := T v - μ • v
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [pow_succ', mul_apply_eq_comp, ihm, map_add, map_smul, map_sum]
    have hTv : T v = μ • v + w := by dsimp only [w]; abel
    have hfirst : μ ^ m • T v = μ ^ (m + 1) • v + μ ^ m • w := by
      rw [hTv, smul_add, smul_smul, ← pow_succ]
    conv_lhs => enter [1]; rw [hfirst]
    have hsum_shift :
        (∑ j ∈ Finset.range m, T (μ ^ (m - 1 - j) • (T ^ j) w)) =
          ∑ j ∈ Finset.range m, μ ^ (m - (j + 1)) • (T ^ (j + 1)) w := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, pow_succ', mul_apply_eq_comp, show m - 1 - j = m - (j + 1) by omega]
    change μ ^ (m + 1) • v + μ ^ m • w + ∑ j ∈ Finset.range m, T (μ ^ (m - 1 - j) • (T ^ j) w) =
      μ ^ (m + 1) • v + ∑ j ∈ Finset.range (m + 1), μ ^ (m + 1 - 1 - j) • (T ^ j) w
    rw [hsum_shift, Finset.sum_range_succ']
    have h0 : m - 0 = m := Nat.sub_zero m
    simp only [pow_zero, one_apply_eq_self, Nat.add_sub_cancel, h0]
    abel

/-- Telescoping exponential contraction on `ker ∏ (T - μ_j I)` when all `‖μ_j‖ < lam`. -/
private lemma exists_contraction_const_of_aeval_list_prod {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] (T : W →L[ℂ] W) {lam : ℝ} (hlam : 0 < lam) :
    ∀ l : List ℂ, (∀ μ ∈ l, ‖μ‖ < lam) →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ v : W,
        (Polynomial.aeval T.toLinearMap (l.map fun μ ↦ X - C μ).prod) v = 0 →
        ∀ k : ℕ, ‖(T ^ k) v‖ ≤ K * lam ^ k * ‖v‖ := by
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨1, le_rfl, fun v hv k ↦ ?_⟩
    simp only [List.map_nil, List.prod_nil, map_one, one_apply_eq_self] at hv
    rw [hv, map_zero, norm_zero, mul_zero]
  | cons μ l' ih =>
    intro hl
    have hμ_lt : ‖μ‖ < lam := hl μ (List.mem_cons_self ..)
    obtain ⟨K', hK'_ge, hK'⟩ := ih fun α hα ↦ hl α (List.mem_cons_of_mem μ hα)
    let K : ℝ := 1 + K' * (‖T‖ + ‖μ‖) / (lam - ‖μ‖)
    have hK_ge : 1 ≤ K := by
      have h1 : 0 < lam - ‖μ‖ := by linarith
      have h2 : 0 ≤ K' * (‖T‖ + ‖μ‖) / (lam - ‖μ‖) := by positivity
      linarith
    refine ⟨K, hK_ge, fun v hv k ↦ ?_⟩
    let w : W := T v - μ • v
    have hw_ker : (Polynomial.aeval T.toLinearMap (l'.map fun α ↦ X - C α).prod) w = 0 := by
      simp only [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp] at hv
      have hcomm : Polynomial.aeval T.toLinearMap (l'.map fun α ↦ X - C α).prod *
          Polynomial.aeval T.toLinearMap (X - C μ) =
          Polynomial.aeval T.toLinearMap (X - C μ) *
          Polynomial.aeval T.toLinearMap (l'.map fun α ↦ X - C α).prod := by
        rw [← map_mul, ← map_mul, mul_comm]
      have hv' : (Polynomial.aeval T.toLinearMap (l'.map fun α ↦ X - C α).prod)
          ((Polynomial.aeval T.toLinearMap (X - C μ)) v) = 0 := by
        have h1 := LinearMap.congr_fun hcomm v
        simp only [mul_apply_eq_comp] at h1
        rw [h1]
        exact hv
      have hw_eq : (Polynomial.aeval T.toLinearMap (X - C μ)) v = w := by
        simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
          LinearMap.smul_apply, one_apply_eq_self, ContinuousLinearMap.coe_coe, w]
      rwa [hw_eq] at hv'
    have hw_norm : ‖w‖ ≤ (‖T‖ + ‖μ‖) * ‖v‖ := by
      dsimp only [w]
      calc ‖T v - μ • v‖ ≤ ‖T v‖ + ‖μ • v‖ := norm_sub_le _ _
        _ ≤ ‖T‖ * ‖v‖ + ‖μ‖ * ‖v‖ :=
            add_le_add (T.le_opNorm v) (by rw [norm_smul])
        _ = (‖T‖ + ‖μ‖) * ‖v‖ := by ring
    rw [pow_apply_eq_smul_add_sum_sub T μ v k]
    have hterm1 : ‖μ ^ k • v‖ ≤ lam ^ k * ‖v‖ := by
      rw [norm_smul, norm_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg μ) hμ_lt.le k) (norm_nonneg v)
    have hterm2 : ‖∑ j ∈ Finset.range k, μ ^ (k - 1 - j) • (T ^ j) w‖ ≤
        (K' * (‖T‖ + ‖μ‖) / (lam - ‖μ‖)) * lam ^ k * ‖v‖ := by
      have hsum_le : ‖∑ j ∈ Finset.range k, μ ^ (k - 1 - j) • (T ^ j) w‖ ≤
          ∑ j ∈ Finset.range k, ‖μ‖ ^ (k - 1 - j) * (K' * lam ^ j * ‖w‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_smul, norm_pow]
        exact mul_le_mul_of_nonneg_left (hK' w hw_ker j) (pow_nonneg (norm_nonneg μ) _)
      rcases k with _ | k'
      · simp only [Finset.range_zero, Finset.sum_empty, norm_zero, pow_zero, mul_one]
        have h1 : 0 < lam - ‖μ‖ := by linarith
        positivity
      · let ρ : ℝ := ‖μ‖ / lam
        have hρ_nn : 0 ≤ ρ := by positivity
        have hρ_lt : ρ < 1 := (div_lt_one hlam).mpr hμ_lt
        have hgeom : ∑ j ∈ Finset.range (k' + 1), ‖μ‖ ^ (k' - j) * lam ^ j ≤
            lam ^ (k' + 1) / (lam - ‖μ‖) := by
          have hfact : ∀ j ∈ Finset.range (k' + 1),
              ‖μ‖ ^ (k' - j) * lam ^ j = lam ^ k' * ρ ^ (k' - j) := fun j hj ↦ by
            have hj_le : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            dsimp only [ρ]
            rw [div_pow, ← mul_div_assoc]
            have h1 : ‖μ‖ ^ (k' - j) * lam ^ j * lam ^ (k' - j) =
                lam ^ k' * ‖μ‖ ^ (k' - j) := by
              rw [mul_assoc, ← pow_add, show j + (k' - j) = k' by omega, mul_comm]
            rw [← h1, mul_div_cancel_right₀ _ (pow_ne_zero (k' - j) hlam.ne')]
          have hrev : ∑ j ∈ Finset.range (k' + 1), ρ ^ (k' - j) =
              ∑ i ∈ Finset.range (k' + 1), ρ ^ i := by
            simpa only [Nat.add_sub_cancel] using
              Finset.sum_range_reflect (fun i ↦ ρ ^ i) (k' + 1)
          have hgeom_le : ∑ i ∈ Finset.range (k' + 1), ρ ^ i ≤ (1 - ρ)⁻¹ := by
            rw [geom_sum_eq hρ_lt.ne]
            have h1 : 0 < 1 - ρ := by linarith
            have h2 : (ρ ^ (k' + 1) - 1) / (ρ - 1) = (1 - ρ ^ (k' + 1)) / (1 - ρ) := by
              rw [← neg_div_neg_eq, neg_sub, neg_sub]
            rw [h2, inv_eq_one_div]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ_nn (k' + 1)]) h1.le
          calc ∑ j ∈ Finset.range (k' + 1), ‖μ‖ ^ (k' - j) * lam ^ j
              = ∑ j ∈ Finset.range (k' + 1), lam ^ k' * ρ ^ (k' - j) :=
                Finset.sum_congr rfl hfact
            _ = lam ^ k' * ∑ j ∈ Finset.range (k' + 1), ρ ^ (k' - j) :=
                (Finset.mul_sum _ _ _).symm
            _ = lam ^ k' * ∑ i ∈ Finset.range (k' + 1), ρ ^ i := by rw [hrev]
            _ ≤ lam ^ k' * (1 - ρ)⁻¹ :=
                mul_le_mul_of_nonneg_left hgeom_le (pow_nonneg hlam.le k')
            _ = lam ^ (k' + 1) / (lam - ‖μ‖) := by
                have h1 : 1 - ρ = (lam - ‖μ‖) / lam := by
                  dsimp only [ρ]; rw [sub_div, div_self hlam.ne']
                rw [h1, inv_div, mul_div_assoc', pow_succ]
        have hsum_eq : ∑ j ∈ Finset.range (k' + 1),
            ‖μ‖ ^ (k' + 1 - 1 - j) * (K' * lam ^ j * ‖w‖) =
            (K' * ‖w‖) * ∑ j ∈ Finset.range (k' + 1), ‖μ‖ ^ (k' - j) * lam ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Nat.add_sub_cancel]
          ring
        calc ‖∑ j ∈ Finset.range (k' + 1), μ ^ (k' + 1 - 1 - j) • (T ^ j) w‖
            ≤ (K' * ‖w‖) * ∑ j ∈ Finset.range (k' + 1), ‖μ‖ ^ (k' - j) * lam ^ j :=
              hsum_le.trans_eq hsum_eq
          _ ≤ (K' * ‖w‖) * (lam ^ (k' + 1) / (lam - ‖μ‖)) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ ≤ (K' * ((‖T‖ + ‖μ‖) * ‖v‖)) * (lam ^ (k' + 1) / (lam - ‖μ‖)) := by
              have h1 : 0 < lam - ‖μ‖ := by linarith
              gcongr
          _ = (K' * (‖T‖ + ‖μ‖) / (lam - ‖μ‖)) * lam ^ (k' + 1) * ‖v‖ := by ring
    calc ‖μ ^ k • v + ∑ j ∈ Finset.range k, μ ^ (k - 1 - j) • (T ^ j) w‖
        ≤ ‖μ ^ k • v‖ +
            ‖∑ j ∈ Finset.range k, μ ^ (k - 1 - j) • (T ^ j) w‖ := norm_add_le _ _
      _ ≤ lam ^ k * ‖v‖ +
            (K' * (‖T‖ + ‖μ‖) / (lam - ‖μ‖)) * lam ^ k * ‖v‖ :=
          add_le_add hterm1 hterm2
      _ = K * lam ^ k * ‖v‖ := by dsimp only [K]; ring

/-- Transfer `∏ (T - μ_j I) z = 0` to `∏ (T⁻¹ - μ_j⁻¹ I) z = 0` when all `μ_j ≠ 0`. -/
private lemma aeval_list_prod_inv_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (T : W ≃L[ℂ] W) :
    ∀ (l : List ℂ), (∀ μ ∈ l, μ ≠ 0) → ∀ z : W,
      (Polynomial.aeval T.toLinearEquiv.toLinearMap (l.map fun μ ↦ X - C μ).prod) z = 0 →
      (Polynomial.aeval T.symm.toLinearEquiv.toLinearMap
        ((l.map Inv.inv).map fun μ ↦ X - C μ).prod) z = 0 := by
  intro l
  induction l with
  | nil => intro _ z hz; simpa using hz
  | cons μ l' ih =>
    intro hl z hz
    have hμ_ne : μ ≠ 0 := hl μ (List.mem_cons_self ..)
    let p' : ℂ[X] := (l'.map fun α ↦ X - C α).prod
    let p'inv : ℂ[X] := ((l'.map Inv.inv).map fun α ↦ X - C α).prod
    have hcomm1 : Polynomial.aeval T.toLinearEquiv.toLinearMap p' *
        Polynomial.aeval T.toLinearEquiv.toLinearMap (X - C μ) =
        Polynomial.aeval T.toLinearEquiv.toLinearMap (X - C μ) *
        Polynomial.aeval T.toLinearEquiv.toLinearMap p' := by
      rw [← map_mul, ← map_mul, mul_comm]
    have hlin1 : (Polynomial.aeval T.toLinearEquiv.toLinearMap (X - C μ)) z = T z - μ • z := by
      simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
        LinearMap.smul_apply, one_apply_eq_self]
      rfl
    have hstep1 : (Polynomial.aeval T.toLinearEquiv.toLinearMap p') (T z - μ • z) = 0 := by
      have h1 := LinearMap.congr_fun hcomm1 z
      simp only [mul_apply_eq_comp] at h1
      rw [← hlin1, h1]
      simpa only [p', List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp] using hz
    have hfact : T (T.symm z - μ⁻¹ • z) = (-μ⁻¹) • (T z - μ • z) := by
      rw [map_sub, map_smul, T.apply_symm_apply, smul_sub, neg_smul, neg_smul, smul_smul,
        inv_mul_cancel₀ hμ_ne, one_smul]
      abel
    have hT_comm : T.toLinearEquiv.toLinearMap.comp
        (Polynomial.aeval T.toLinearEquiv.toLinearMap p') =
        (Polynomial.aeval T.toLinearEquiv.toLinearMap p').comp
          T.toLinearEquiv.toLinearMap := by
      have h : Polynomial.aeval T.toLinearEquiv.toLinearMap (X * p') =
          Polynomial.aeval T.toLinearEquiv.toLinearMap (p' * X) := by rw [mul_comm]
      exact (by simpa only [map_mul, aeval_X] using h :
        T.toLinearEquiv.toLinearMap * Polynomial.aeval T.toLinearEquiv.toLinearMap p' =
          Polynomial.aeval T.toLinearEquiv.toLinearMap p' * T.toLinearEquiv.toLinearMap)
    have hker_inv : (Polynomial.aeval T.toLinearEquiv.toLinearMap p')
        (T.symm z - μ⁻¹ • z) = 0 := by
      apply T.injective
      rw [map_zero]
      have h1 := LinearMap.congr_fun hT_comm (T.symm z - μ⁻¹ • z)
      simp only [LinearMap.comp_apply] at h1
      change T ((Polynomial.aeval T.toLinearEquiv.toLinearMap p') (T.symm z - μ⁻¹ • z)) =
        (Polynomial.aeval T.toLinearEquiv.toLinearMap p') (T (T.symm z - μ⁻¹ • z)) at h1
      rw [h1, hfact, map_smul, hstep1, smul_zero]
    have hih := ih (fun α hα ↦ hl α (List.mem_cons_of_mem μ hα)) (T.symm z - μ⁻¹ • z) hker_inv
    have hcomm2 : Polynomial.aeval T.symm.toLinearEquiv.toLinearMap p'inv *
        Polynomial.aeval T.symm.toLinearEquiv.toLinearMap (X - C μ⁻¹) =
        Polynomial.aeval T.symm.toLinearEquiv.toLinearMap (X - C μ⁻¹) *
        Polynomial.aeval T.symm.toLinearEquiv.toLinearMap p'inv := by
      rw [← map_mul, ← map_mul, mul_comm]
    have hlin2 : (Polynomial.aeval T.symm.toLinearEquiv.toLinearMap (X - C μ⁻¹)) z =
        T.symm z - μ⁻¹ • z := by
      simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
        LinearMap.smul_apply, one_apply_eq_self]
      rfl
    have h2 := LinearMap.congr_fun hcomm2 z
    simp only [mul_apply_eq_comp] at h2
    simp only [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp]
    change (Polynomial.aeval T.symm.toLinearEquiv.toLinearMap (X - C μ⁻¹))
      ((Polynomial.aeval T.symm.toLinearEquiv.toLinearMap p'inv) z) = 0
    rw [← h2, hlin2]
    exact hih

private lemma aeval_complexify_ofRealLI {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (q : ℝ[X]) (v : E) :
    (Polynomial.aeval T.complexify.toLinearMap (q.map Complex.ofRealHom))
      (TauCeti.Complexification.ofRealLI E v) =
      TauCeti.Complexification.ofRealLI E ((Polynomial.aeval T.toLinearMap q) v) := by
  have hsmul : ∀ (c : ℝ) (x : E),
      (c : ℂ) • TauCeti.Complexification.ofRealLI E x =
        TauCeti.Complexification.ofRealLI E (c • x) := fun c x ↦ by
    ext <;> simp
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, ih₁, ih₂]
  | monomial k c =>
    have hpow : (T.complexify.toLinearMap ^ k) (TauCeti.Complexification.ofRealLI E v) =
        TauCeti.Complexification.ofRealLI E ((T.toLinearMap ^ k) v) := by
      rw [← ContinuousLinearMap.toLinearMap_pow, ← ContinuousLinearMap.toLinearMap_pow,
        ← ContinuousLinearMap.complexify_pow]
      simpa only [TauCeti.Complexification.ofRealLI_apply, ContinuousLinearMap.coe_coe] using
        ContinuousLinearMap.complexify_ofReal (T ^ k) v
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Complex.ofRealHom_eq_coe,
      Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self]
    rw [hpow, hsmul]

private lemma aeval_list_prod_eq_zero_of_aeval_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : E →L[ℝ] E) {q : ℝ[X]} (hq : q ≠ 0) {v : E}
    (hv : (Polynomial.aeval T.toLinearMap q) v = 0) :
    (Polynomial.aeval T.complexify.toLinearMap
      (((q.map Complex.ofRealHom).roots.toList).map fun μ ↦ X - C μ).prod)
      (TauCeti.Complexification.ofRealLI E v) = 0 := by
  have hqm_ne : q.map Complex.ofRealHom ≠ 0 := map_ofReal_ne_zero hq
  have hsplit := (IsAlgClosed.splits (q.map Complex.ofRealHom)).eq_prod_roots
  have hlc_ne : (q.map Complex.ofRealHom).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hqm_ne
  have hprod_eq : q.map Complex.ofRealHom =
      C (q.map Complex.ofRealHom).leadingCoeff *
        (((q.map Complex.ofRealHom).roots.toList).map fun μ ↦ X - C μ).prod := by
    conv_lhs => rw [hsplit]
    congr 1
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  have hv_ker : (Polynomial.aeval T.complexify.toLinearMap (q.map Complex.ofRealHom))
      (TauCeti.Complexification.ofRealLI E v) = 0 := by
    rw [aeval_complexify_ofRealLI, hv, map_zero]
  rw [hprod_eq, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
    LinearMap.smul_apply, one_apply_eq_self] at hv_ker
  exact (smul_eq_zero.mp hv_ker).resolve_left hlc_ne

private lemma exists_rate_lt_one_of_forall_lt (l : List ℝ) (hl : ∀ x ∈ l, x < 1) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∀ x ∈ l, x < lam := by
  have hfold_ge : ∀ m : List ℝ, 1 / 2 ≤ m.foldr max (1 / 2) := fun m ↦ by
    induction m with
    | nil => exact le_rfl
    | cons a s ih => exact ih.trans (le_max_right a _)
  have hfold_lt : ∀ m : List ℝ, (∀ x ∈ m, x < 1) → m.foldr max (1 / 2) < 1 := fun m ↦ by
    induction m with
    | nil => intro _; norm_num
    | cons a s ih =>
      intro hm
      exact max_lt (hm a (List.mem_cons_self ..))
        (ih fun x hx ↦ hm x (List.mem_cons_of_mem a hx))
  have hle_fold : ∀ m : List ℝ, ∀ x ∈ m, x ≤ m.foldr max (1 / 2) := fun m ↦ by
    induction m with
    | nil => intro x hx; cases hx
    | cons a s ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_max_left _ _
      · exact (ih x hx').trans (le_max_right _ _)
  let rmax : ℝ := l.foldr max (1 / 2)
  have hrmax_ge : 1 / 2 ≤ rmax := hfold_ge l
  have hrmax_lt : rmax < 1 := hfold_lt l hl
  refine ⟨(rmax + 1) / 2, by linarith, by linarith, fun x hx ↦ ?_⟩
  linarith [hle_fold l x hx]

private lemma exists_pow_contraction_of_aeval_roots_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : E →L[ℝ] E) {q : ℝ[X]} (hq : q ≠ 0)
    (hroots : ∀ μ ∈ (q.map Complex.ofRealHom).roots, ‖μ‖ < 1) :
    ∃ K α : ℝ, 1 ≤ K ∧ 0 < α ∧
      ∀ v : E, (Polynomial.aeval T.toLinearMap q) v = 0 →
        ∀ m : ℕ, ‖(T ^ m) v‖ ≤ K * Real.exp (-α * m) * ‖v‖ := by
  let ls : List ℂ := (q.map Complex.ofRealHom).roots.toList
  obtain ⟨lam, hlam_pos, hlam_lt, hls_lt⟩ :=
    exists_rate_lt_one_of_forall_lt (ls.map norm) fun x hx ↦ by
      obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hx
      exact hroots μ (Multiset.mem_toList.mp hμ)
  have hls_lt' : ∀ μ ∈ ls, ‖μ‖ < lam := fun μ hμ ↦ hls_lt ‖μ‖ (List.mem_map_of_mem hμ)
  obtain ⟨K, hK_ge, hK⟩ :=
    exists_contraction_const_of_aeval_list_prod T.complexify hlam_pos ls hls_lt'
  let α : ℝ := -Real.log lam
  have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hlam_pos hlam_lt)
  have hlam_eq : lam = Real.exp (-α) := by
    dsimp only [α]
    rw [neg_neg, Real.exp_log hlam_pos]
  refine ⟨K, α, hK_ge, hα_pos, fun v hv m ↦ ?_⟩
  have hlist := aeval_list_prod_eq_zero_of_aeval_eq_zero T hq hv
  have hbound := hK (TauCeti.Complexification.ofRealLI E v) hlist m
  have hpow_eq : (T.complexify ^ m) (TauCeti.Complexification.ofRealLI E v) =
      TauCeti.Complexification.ofRealLI E ((T ^ m) v) := by
    rw [← ContinuousLinearMap.complexify_pow]
    simpa only [TauCeti.Complexification.ofRealLI_apply] using
      ContinuousLinearMap.complexify_ofReal (T ^ m) v
  rw [hpow_eq, TauCeti.Complexification.ofRealLI_apply,
    TauCeti.Complexification.ofRealLI_apply, TauCeti.Complexification.norm_ofReal,
    TauCeti.Complexification.norm_ofReal] at hbound
  have hexp_eq : lam ^ m = Real.exp (-α * m) := by
    conv_lhs => rw [hlam_eq]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rwa [hexp_eq] at hbound

private lemma exists_symm_pow_contraction_of_aeval_roots_gt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (V : E ≃L[ℝ] E) {q : ℝ[X]} (hq : q ≠ 0)
    (hroots : ∀ μ ∈ (q.map Complex.ofRealHom).roots, 1 < ‖μ‖) :
    ∃ K α : ℝ, 1 ≤ K ∧ 0 < α ∧
      ∀ v : E, (Polynomial.aeval (V : E →L[ℝ] E).toLinearMap q) v = 0 →
        ∀ m : ℕ, ‖((V.symm : E →L[ℝ] E) ^ m) v‖ ≤ K * Real.exp (-α * m) * ‖v‖ := by
  let lu : List ℂ := (q.map Complex.ofRealHom).roots.toList
  let lu_inv : List ℂ := lu.map Inv.inv
  obtain ⟨lam, hlam_pos, hlam_lt, hlu_lt⟩ :=
    exists_rate_lt_one_of_forall_lt (lu_inv.map norm) fun x hx ↦ by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hw
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ (hroots μ (Multiset.mem_toList.mp hμ))
  have hlu_lt' : ∀ μ ∈ lu_inv, ‖μ‖ < lam := fun μ hμ ↦ hlu_lt ‖μ‖ (List.mem_map_of_mem hμ)
  obtain ⟨K, hK_ge, hK⟩ := exists_contraction_const_of_aeval_list_prod
    (V.symm : E →L[ℝ] E).complexify hlam_pos lu_inv hlu_lt'
  let α : ℝ := -Real.log lam
  have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hlam_pos hlam_lt)
  have hlam_eq : lam = Real.exp (-α) := by
    dsimp only [α]
    rw [neg_neg, Real.exp_log hlam_pos]
  have hlu_ne : ∀ μ ∈ lu, μ ≠ 0 := fun μ hμ ↦
    norm_pos_iff.mp (zero_lt_one.trans (hroots μ (Multiset.mem_toList.mp hμ)))
  refine ⟨K, α, hK_ge, hα_pos, fun v hv m ↦ ?_⟩
  have hlist := aeval_list_prod_eq_zero_of_aeval_eq_zero (V : E →L[ℝ] E) hq hv
  have hlist' : (Polynomial.aeval V.complexify.toLinearEquiv.toLinearMap
      (lu.map fun μ ↦ X - Polynomial.C μ).prod)
      (TauCeti.Complexification.ofRealLI E v) = 0 := by
    rw [← ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      ContinuousLinearEquiv.toContinuousLinearMap_complexify]
    exact hlist
  have hinv_ker := aeval_list_prod_inv_eq_zero V.complexify lu hlu_ne
    (TauCeti.Complexification.ofRealLI E v) hlist'
  have hinv_ker' : (Polynomial.aeval (V.symm : E →L[ℝ] E).complexify.toLinearMap
      (lu_inv.map fun μ ↦ X - Polynomial.C μ).prod)
      (TauCeti.Complexification.ofRealLI E v) = 0 := by
    rw [← ContinuousLinearEquiv.toContinuousLinearMap_complexify,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      ← ContinuousLinearEquiv.complexify_symm]
    exact hinv_ker
  have hbound := hK (TauCeti.Complexification.ofRealLI E v) hinv_ker' m
  have hpow_eq : ((V.symm : E →L[ℝ] E).complexify ^ m)
      (TauCeti.Complexification.ofRealLI E v) =
      TauCeti.Complexification.ofRealLI E (((V.symm : E →L[ℝ] E) ^ m) v) := by
    rw [← ContinuousLinearMap.complexify_pow]
    simpa only [TauCeti.Complexification.ofRealLI_apply] using
      ContinuousLinearMap.complexify_ofReal ((V.symm : E →L[ℝ] E) ^ m) v
  rw [hpow_eq, TauCeti.Complexification.ofRealLI_apply,
    TauCeti.Complexification.ofRealLI_apply, TauCeti.Complexification.norm_ofReal,
    TauCeti.Complexification.norm_ofReal] at hbound
  have hexp_eq : lam ^ m = Real.exp (-α * m) := by
    conv_lhs => rw [hlam_eq]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rwa [hexp_eq] at hbound

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Purely contracting specialization: if every complex root of `V.toLinearMap.charpoly` satisfies
`‖μ‖ < 1`, then `V` has a discrete exponential dichotomy with `P = ContinuousLinearMap.id ℝ E`. -/
theorem hasDiscreteExpDichotomyWith_id_of_eigenvalues_lt_one {V : E ≃L[ℝ] E}
    (hlt : ∀ μ ∈ ((V : E →L[ℝ] E).toLinearMap.charpoly.map Complex.ofRealHom).roots, ‖μ‖ < 1) :
    ∃ K α : ℝ, HasDiscreteExpDichotomyWith V (ContinuousLinearMap.id ℝ E) K α := by
  let L : E →ₗ[ℝ] E := (V : E →L[ℝ] E).toLinearMap
  have hp_ne : L.charpoly ≠ 0 := L.charpoly_monic.ne_zero
  obtain ⟨K, α, hK, hα, hbound⟩ :=
    exists_pow_contraction_of_aeval_roots_lt_one (V : E →L[ℝ] E) hp_ne hlt
  refine ⟨K, α, ?_⟩
  rw [hasDiscreteExpDichotomyWith_iff_pow]
  refine ⟨hK, hα, IsIdempotentElem.one, by simp, fun m ↦ ?_, fun m ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv : (Polynomial.aeval L L.charpoly) v = 0 := by
      rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
    simpa using hbound v hv m
  · simp only [sub_self, ContinuousLinearMap.comp_zero, norm_zero]
    positivity

/-- Purely expanding specialization: if every complex root of `V.toLinearMap.charpoly` satisfies
`1 < ‖μ‖`, then `V` has a discrete exponential dichotomy with `P = 0`. -/
theorem hasDiscreteExpDichotomyWith_zero_of_one_lt_eigenvalues {V : E ≃L[ℝ] E}
    (hgt : ∀ μ ∈ ((V : E →L[ℝ] E).toLinearMap.charpoly.map Complex.ofRealHom).roots, 1 < ‖μ‖) :
    ∃ K α : ℝ, HasDiscreteExpDichotomyWith V 0 K α := by
  let L : E →ₗ[ℝ] E := (V : E →L[ℝ] E).toLinearMap
  have hp_ne : L.charpoly ≠ 0 := L.charpoly_monic.ne_zero
  obtain ⟨K, α, hK, hα, hbound⟩ :=
    exists_symm_pow_contraction_of_aeval_roots_gt_one V hp_ne hgt
  refine ⟨K, α, ?_⟩
  rw [hasDiscreteExpDichotomyWith_iff_pow]
  refine ⟨hK, hα, IsIdempotentElem.zero, by simp, fun m ↦ ?_, fun m ↦ ?_⟩
  · simp only [ContinuousLinearMap.comp_zero, norm_zero]
    positivity
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv : (Polynomial.aeval L L.charpoly) v = 0 := by
      rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
    simpa using hbound v hv m

private theorem hasDiscreteExpDichotomy_of_no_unit_circle {V : E ≃L[ℝ] E}
    (hno : HasNoUnitCircleEigenvalues (V : E →L[ℝ] E)) :
    HasDiscreteExpDichotomy V := by
  let L : E →ₗ[ℝ] E := (V : E →L[ℝ] E).toLinearMap
  let p : ℝ[X] := L.charpoly
  have hp_ne : p ≠ 0 := L.charpoly_monic.ne_zero
  obtain ⟨ps, pu, ⟨a, b, hab⟩, hmul, hps_ne, hpu_ne, hps_roots, hpu_roots⟩ :=
    exists_isCoprime_mul_eq_of_norm_ne_one hp_ne hno
  let P : E →L[ℝ] E := (Polynomial.aeval L (b * pu)).toContinuousLinearMap
  have hP_toLM : P.toLinearMap = Polynomial.aeval L (b * pu) :=
    LinearMap.coe_toContinuousLinearMap _
  have hvanish : ∀ c : ℝ[X], Polynomial.aeval L (c * (ps * pu)) = 0 := fun c ↦ by
    rw [hmul, map_mul, LinearMap.aeval_self_charpoly, mul_zero]
  have hP_idem : IsIdempotentElem P := by
    rw [IsIdempotentElem]
    apply ContinuousLinearMap.coe_injective
    rw [ContinuousLinearMap.toLinearMap_mul, hP_toLM]
    have h1 : Polynomial.aeval L (a * ps) + Polynomial.aeval L (b * pu) = 1 := by
      rw [← map_add, hab, map_one]
    have h0 : Polynomial.aeval L (b * pu) * Polynomial.aeval L (a * ps) = 0 := by
      rw [← map_mul, show b * pu * (a * ps) = (a * b) * (ps * pu) by ring, hvanish]
    calc Polynomial.aeval L (b * pu) * Polynomial.aeval L (b * pu)
        = Polynomial.aeval L (b * pu) * (1 - Polynomial.aeval L (a * ps)) := by
            rw [eq_sub_of_add_eq' h1]
      _ = Polynomial.aeval L (b * pu) -
            Polynomial.aeval L (b * pu) * Polynomial.aeval L (a * ps) := mul_one_sub _ _
      _ = Polynomial.aeval L (b * pu) := by rw [h0, sub_zero]
  have hP_comm : P.comp (V : E →L[ℝ] E) = (V : E →L[ℝ] E).comp P := by
    apply ContinuousLinearMap.coe_injective
    rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp, hP_toLM]
    change Polynomial.aeval L (b * pu) * L = L * Polynomial.aeval L (b * pu)
    have h := congrArg (Polynomial.aeval L) (mul_comm (b * pu) X)
    simpa only [map_mul, aeval_X] using h
  have hrange_sub : LinearMap.range P.toLinearMap ≤ LinearMap.ker (Polynomial.aeval L ps) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, hP_toLM, ← mul_apply_eq_comp, ← map_mul,
      show ps * (b * pu) = b * (ps * pu) by ring, hvanish, LinearMap.zero_apply]
  have hker_sub : LinearMap.ker P.toLinearMap ≤ LinearMap.ker (Polynomial.aeval L pu) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hP_toLM] at hx
    have hbez : (Polynomial.aeval L (a * ps) + Polynomial.aeval L (b * pu)) x = x := by
      rw [← map_add, hab, map_one]
      rfl
    have h1 : (Polynomial.aeval L pu) x =
        (Polynomial.aeval L pu) ((Polynomial.aeval L (a * ps)) x +
          (Polynomial.aeval L (b * pu)) x) := by
      rw [← LinearMap.add_apply, hbez]
    rw [map_add, ← mul_apply_eq_comp, ← map_mul,
      show pu * (a * ps) = a * (ps * pu) by ring, hvanish, LinearMap.zero_apply, zero_add,
      show (Polynomial.aeval L (b * pu)) x = 0 from hx, map_zero] at h1
    exact h1
  obtain ⟨C₁, α₁, hC₁, hα₁, hfwd⟩ :=
    exists_pow_contraction_of_aeval_roots_lt_one (V : E →L[ℝ] E) hps_ne hps_roots
  obtain ⟨C₂, α₂, hC₂, hα₂, hbwd⟩ :=
    exists_symm_pow_contraction_of_aeval_roots_gt_one V hpu_ne hpu_roots
  let α : ℝ := min α₁ α₂
  let K : ℝ := max 1 (max (C₁ * ‖P‖) (C₂ * ‖ContinuousLinearMap.id ℝ E - P‖))
  have hα_pos : 0 < α := lt_min hα₁ hα₂
  have hK_ge : 1 ≤ K := le_max_left _ _
  refine ⟨P, K, α, ?_⟩
  rw [hasDiscreteExpDichotomyWith_iff_pow]
  refine ⟨hK_ge, hα_pos, hP_idem, hP_comm, fun m ↦ ?_, fun m ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hPv_ker : (Polynomial.aeval L ps) (P v) = 0 :=
      LinearMap.mem_ker.mp (hrange_sub ⟨v, rfl⟩)
    have h1 := hfwd (P v) hPv_ker m
    have hexp : Real.exp (-α₁ * m) ≤ Real.exp (-α * m) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
        (Nat.cast_nonneg m))
    have hK1 : C₁ * ‖P‖ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    calc ‖(((V : E →L[ℝ] E) ^ m).comp P) v‖
        = ‖((V : E →L[ℝ] E) ^ m) (P v)‖ := rfl
      _ ≤ C₁ * Real.exp (-α₁ * m) * ‖P v‖ := h1
      _ ≤ C₁ * Real.exp (-α₁ * m) * (‖P‖ * ‖v‖) := by
          gcongr; exact P.le_opNorm v
      _ = (C₁ * ‖P‖) * Real.exp (-α₁ * m) * ‖v‖ := by ring
      _ ≤ K * Real.exp (-α * m) * ‖v‖ := by gcongr
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv_ker : (ContinuousLinearMap.id ℝ E - P) v ∈ LinearMap.ker P.toLinearMap := by
      rw [LinearMap.mem_ker]
      change P (v - P v) = 0
      have hPP : P (P v) = P v := DFunLike.congr_fun hP_idem v
      rw [map_sub, hPP, sub_self]
    have hvu_ker : (Polynomial.aeval L pu) ((ContinuousLinearMap.id ℝ E - P) v) = 0 :=
      LinearMap.mem_ker.mp (hker_sub hv_ker)
    have h2 := hbwd ((ContinuousLinearMap.id ℝ E - P) v) hvu_ker m
    have hexp : Real.exp (-α₂ * m) ≤ Real.exp (-α * m) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
        (Nat.cast_nonneg m))
    have hK2 : C₂ * ‖ContinuousLinearMap.id ℝ E - P‖ ≤ K :=
      (le_max_right _ _).trans (le_max_right _ _)
    calc ‖(((V.symm : E →L[ℝ] E) ^ m).comp (ContinuousLinearMap.id ℝ E - P)) v‖
        = ‖((V.symm : E →L[ℝ] E) ^ m) ((ContinuousLinearMap.id ℝ E - P) v)‖ := rfl
      _ ≤ C₂ * Real.exp (-α₂ * m) * ‖(ContinuousLinearMap.id ℝ E - P) v‖ := h2
      _ ≤ C₂ * Real.exp (-α₂ * m) * (‖ContinuousLinearMap.id ℝ E - P‖ * ‖v‖) := by
          gcongr; exact (ContinuousLinearMap.id ℝ E - P).le_opNorm v
      _ = (C₂ * ‖ContinuousLinearMap.id ℝ E - P‖) * Real.exp (-α₂ * m) * ‖v‖ := by ring
      _ ≤ K * Real.exp (-α * m) * ‖v‖ := by gcongr

end MainTheorem

section Converse

private lemma complexify_pow_apply_of_eigenvector {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : E →L[ℝ] E) {μ : ℂ} {z : TauCeti.Complexification E}
    (hz : T.complexify z = μ • z) (m : ℕ) :
    (T.complexify ^ m) z = μ ^ m • z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul, hz,
      smul_smul, ← pow_succ]

private lemma norm_eq_zero_of_le_const_exp {α C x : ℝ} (hα : 0 < α)
    (hx : 0 ≤ x) (hbound : ∀ m : ℕ, x ≤ C * Real.exp (-α * m)) : x = 0 := by
  apply le_antisymm _ hx
  have htend : Filter.Tendsto (fun m : ℕ ↦ C * Real.exp (-α * m)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ -α * (m : ℝ)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_natCast_atTop_atTop
    simpa only [mul_zero, Function.comp_def] using (Real.tendsto_exp_atBot.comp h1).const_mul C
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hbound)

/-- On any real normed space, an operator with a discrete exponential dichotomy cannot have a
complexified eigenvalue on the unit circle. -/
theorem HasDiscreteExpDichotomy.not_hasEigenvalue_complexify_of_norm_eq_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E ≃L[ℝ] E}
    (hd : HasDiscreteExpDichotomy V) {μ : ℂ} (hμ : ‖μ‖ = 1) :
    ¬ Module.End.HasEigenvalue V.complexify.toLinearMap μ := by
  intro heig
  obtain ⟨P, K, α, hdw⟩ := hd
  rw [hasDiscreteExpDichotomyWith_iff_pow] at hdw
  rcases hdw with ⟨_, hα, _, hcomm, hfwd, hbwd⟩
  obtain ⟨z, hz_mem, hz_ne⟩ := heig.exists_hasEigenvector
  have hz : (V : E →L[ℝ] E).complexify z = μ • z := by
    rw [← ContinuousLinearEquiv.toContinuousLinearMap_complexify]
    exact Module.End.mem_eigenspace_iff.mp hz_mem
  have hμ_ne : μ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hz_symm : (V.symm : E →L[ℝ] E).complexify z = μ⁻¹ • z := by
    have h1 : (V.symm : E →L[ℝ] E).complexify ((V : E →L[ℝ] E).complexify z) = z := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.complexify_comp,
        ContinuousLinearEquiv.coe_symm_comp_coe, ContinuousLinearMap.complexify_id,
        ContinuousLinearMap.id_apply]
    have h2 := congrArg (V.symm : E →L[ℝ] E).complexify hz
    rw [h1, map_smul] at h2
    have h3 := congrArg (μ⁻¹ • ·) h2.symm
    rwa [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul] at h3
  have hP_comm : ∀ m : ℕ,
      P.complexify (((V : E →L[ℝ] E).complexify ^ m) z) =
        (((V : E →L[ℝ] E).complexify ^ m).comp P.complexify) z := fun m ↦ by
    rw [← ContinuousLinearMap.complexify_pow, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.complexify_comp, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.complexify_comp]
    have hcomm_m : P.comp ((V : E →L[ℝ] E) ^ m) = ((V : E →L[ℝ] E) ^ m).comp P := by
      have hc : Commute P (V : E →L[ℝ] E) := hcomm
      exact (hc.pow_right m).eq
    rw [hcomm_m]
  have hQ_comm : ∀ m : ℕ,
      (ContinuousLinearMap.id ℝ E - P).complexify (((V.symm : E →L[ℝ] E).complexify ^ m) z) =
        (((V.symm : E →L[ℝ] E).complexify ^ m).comp
          (ContinuousLinearMap.id ℝ E - P).complexify) z := fun m ↦ by
    rw [← ContinuousLinearMap.complexify_pow, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.complexify_comp, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.complexify_comp]
    have hcomm_sub : Commute (ContinuousLinearMap.id ℝ E - P) (V.symm : E →L[ℝ] E) := by
      have h1 : P.comp (V.symm : E →L[ℝ] E) = (V.symm : E →L[ℝ] E).comp P := by
        simpa using clmZPow_commute hcomm (-1)
      change (ContinuousLinearMap.id ℝ E - P).comp (V.symm : E →L[ℝ] E) =
        (V.symm : E →L[ℝ] E).comp (ContinuousLinearMap.id ℝ E - P)
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, h1]
    have hcomm_m : (ContinuousLinearMap.id ℝ E - P).comp ((V.symm : E →L[ℝ] E) ^ m) =
        ((V.symm : E →L[ℝ] E) ^ m).comp (ContinuousLinearMap.id ℝ E - P) :=
      (hcomm_sub.pow_right m).eq
    rw [hcomm_m]
  have hPz_zero : P.complexify z = 0 := by
    rw [← norm_eq_zero]
    refine norm_eq_zero_of_le_const_exp (C := K * ‖z‖) hα (norm_nonneg _) fun m ↦ ?_
    have h1 : ‖μ ^ m • P.complexify z‖ = ‖P.complexify z‖ := by
      rw [norm_smul, norm_pow, hμ, one_pow, one_mul]
    have h2 : μ ^ m • P.complexify z =
        (((V : E →L[ℝ] E).complexify ^ m).comp P.complexify) z := by
      rw [← hP_comm m, complexify_pow_apply_of_eigenvector _ hz m, map_smul]
    have hnorm_op : ‖((V : E →L[ℝ] E).complexify ^ m).comp P.complexify‖ ≤
        K * Real.exp (-α * m) := by
      rw [← ContinuousLinearMap.complexify_pow, ← ContinuousLinearMap.complexify_comp,
        ContinuousLinearMap.norm_complexify]
      exact hfwd m
    calc ‖P.complexify z‖
        = ‖(((V : E →L[ℝ] E).complexify ^ m).comp P.complexify) z‖ := by rw [← h2, h1]
      _ ≤ ‖((V : E →L[ℝ] E).complexify ^ m).comp P.complexify‖ * ‖z‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * Real.exp (-α * m)) * ‖z‖ :=
          mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg z)
      _ = (K * ‖z‖) * Real.exp (-α * m) := by ring
  have hQz_zero : (ContinuousLinearMap.id ℝ E - P).complexify z = 0 := by
    rw [← norm_eq_zero]
    refine norm_eq_zero_of_le_const_exp (C := K * ‖z‖) hα (norm_nonneg _) fun m ↦ ?_
    have h1 : ‖μ⁻¹ ^ m • (ContinuousLinearMap.id ℝ E - P).complexify z‖ =
        ‖(ContinuousLinearMap.id ℝ E - P).complexify z‖ := by
      rw [norm_smul, norm_pow, norm_inv, hμ, inv_one, one_pow, one_mul]
    have h2 : μ⁻¹ ^ m • (ContinuousLinearMap.id ℝ E - P).complexify z =
        (((V.symm : E →L[ℝ] E).complexify ^ m).comp
          (ContinuousLinearMap.id ℝ E - P).complexify) z := by
      rw [← hQ_comm m, complexify_pow_apply_of_eigenvector _ hz_symm m, map_smul]
    have hnorm_op : ‖((V.symm : E →L[ℝ] E).complexify ^ m).comp
        (ContinuousLinearMap.id ℝ E - P).complexify‖ ≤ K * Real.exp (-α * m) := by
      rw [← ContinuousLinearMap.complexify_pow, ← ContinuousLinearMap.complexify_comp,
        ContinuousLinearMap.norm_complexify]
      exact hbwd m
    calc ‖(ContinuousLinearMap.id ℝ E - P).complexify z‖
        = ‖(((V.symm : E →L[ℝ] E).complexify ^ m).comp
            (ContinuousLinearMap.id ℝ E - P).complexify) z‖ := by rw [← h2, h1]
      _ ≤ ‖((V.symm : E →L[ℝ] E).complexify ^ m).comp
            (ContinuousLinearMap.id ℝ E - P).complexify‖ * ‖z‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * Real.exp (-α * m)) * ‖z‖ :=
          mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg z)
      _ = (K * ‖z‖) * Real.exp (-α * m) := by ring
  have hsum : (ContinuousLinearMap.id ℝ E - P).complexify z + P.complexify z = z := by
    have hid : (ContinuousLinearMap.id ℝ E - P) + P = ContinuousLinearMap.id ℝ E :=
      sub_add_cancel _ _
    rw [← ContinuousLinearMap.complexifyₗᵢ_apply, ← ContinuousLinearMap.complexifyₗᵢ_apply,
      ← add_apply, ← map_add, hid, ContinuousLinearMap.complexifyₗᵢ_apply,
      ContinuousLinearMap.complexify_id, ContinuousLinearMap.id_apply]
  rw [hQz_zero, hPz_zero, add_zero] at hsum
  exact hz_ne hsum.symm

/-- Converse of Papaschinopoulos–Schinas: any invertible operator on a finite-dimensional real
normed space admitting a discrete exponential dichotomy has no unit-circle complex eigenvalues. -/
theorem HasDiscreteExpDichotomy.hasNoUnitCircleEigenvalues {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : E ≃L[ℝ] E}
    (hd : HasDiscreteExpDichotomy V) : HasNoUnitCircleEigenvalues (V : E →L[ℝ] E) := by
  rw [hasNoUnitCircleEigenvalues_iff_hasEigenvalue_complexify]
  intro μ heig hnorm
  rw [← ContinuousLinearEquiv.toContinuousLinearMap_complexify] at heig
  exact hd.not_hasEigenvalue_complexify_of_norm_eq_one hnorm heig

end Converse

/-- **Papaschinopoulos–Schinas (1984)**: an invertible operator `V : E ≃L[ℝ] E` on a
finite-dimensional real normed space admits an autonomous discrete exponential dichotomy on `ℤ` if
and only if it has no complex eigenvalues on the unit circle. -/
theorem HasNoUnitCircleEigenvalues.hasDiscreteExpDichotomy {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (V : E ≃L[ℝ] E) :
    HasNoUnitCircleEigenvalues (V : E →L[ℝ] E) ↔ HasDiscreteExpDichotomy V :=
  ⟨hasDiscreteExpDichotomy_of_no_unit_circle, HasDiscreteExpDichotomy.hasNoUnitCircleEigenvalues⟩

end RealHyperbolicSplitting

/-! ### 5. Non-vacuity positive and negative witnesses -/

section Witnesses

/-- Diagonal continuous linear automorphism `(x, y) ↦ (a * x, b * y)` on `ℝ × ℝ` for
`a, b ≠ 0`. -/
noncomputable def prodDiagCLE (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (a * p.1, b * p.2)
  invFun p := (a⁻¹ * p.1, b⁻¹ * p.2)
  map_add' p q := by ext <;> simp [mul_add]
  map_smul' r p := by
    ext <;> dsimp <;> ring
  left_inv p := by ext <;> simp [ha, hb]
  right_inv p := by ext <;> simp [ha, hb]
  continuous_toFun :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  continuous_invFun :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)

@[simp]
theorem prodDiagCLE_apply (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (p : ℝ × ℝ) :
    prodDiagCLE a b ha hb p = (a * p.1, b * p.2) := by
  rfl

@[simp]
theorem prodDiagCLE_symm_apply (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (p : ℝ × ℝ) :
    (prodDiagCLE a b ha hb).symm p = (a⁻¹ * p.1, b⁻¹ * p.2) := by
  rfl

/-- Evaluation of integer powers `clmZPow (prodDiagCLE a b ha hb) n` on `ℝ × ℝ`. -/
@[simp]
theorem clmZPow_prodDiagCLE_apply (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℤ) (p : ℝ × ℝ) :
    clmZPow (prodDiagCLE a b ha hb) n p = (a ^ n * p.1, b ^ n * p.2) := by
  have hnat : ∀ (c d : ℝ) (hc : c ≠ 0) (hd : d ≠ 0) (k : ℕ) (q : ℝ × ℝ),
      ((prodDiagCLE c d hc hd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ^ k) q = (c ^ k * q.1, d ^ k * q.2) := by
    intro c d hc hd k q
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih]
      simp only [ContinuousLinearEquiv.coe_coe, prodDiagCLE_apply]
      ext <;> simp [pow_succ', mul_assoc]
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, clmZPow_natCast, hnat, zpow_natCast, zpow_natCast]
  | negSucc k =>
    rw [Int.negSucc_eq, ← Nat.cast_add_one, clmZPow_neg_natCast]
    have hsymm : (prodDiagCLE a b ha hb).symm =
        prodDiagCLE a⁻¹ b⁻¹ (inv_ne_zero ha) (inv_ne_zero hb) := by
      ext p <;> simp
    rw [hsymm, hnat, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_pow, inv_pow]

/-- Positive witness: `diag(1/2, 2)` on `ℝ × ℝ` admits an explicit discrete exponential dichotomy
with `P (x, y) = (x, 0)`, `K = 1`, and `α = Real.log 2`. -/
theorem hasDiscreteExpDichotomyWith_prodDiagCLE_half_two :
    HasDiscreteExpDichotomyWith
      (prodDiagCLE (1 / 2) 2 (by norm_num) (by norm_num))
      ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
      1 (Real.log 2) := by
  let V := prodDiagCLE (1 / 2 : ℝ) 2 (by norm_num) (by norm_num)
  let P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf_exp : ∀ d : ℕ, (1 / 2 : ℝ) ^ d = Real.exp (-Real.log 2 * d) := fun d ↦ by
    have h1 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [h1, ← Real.exp_nat_mul]
    congr 1
    ring
  refine ⟨le_rfl, hlog2, ?_, ?_, ?_, ?_⟩
  · ext <;> simp
  · ext <;> simp
  · intro n k hkn
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
    have hdiff : ((n - k).toNat : ℤ) = n - k := Int.toNat_of_nonneg (sub_nonneg.mpr hkn)
    have hdiffR : ((n - k).toNat : ℝ) = (n : ℝ) - (k : ℝ) := by exact_mod_cast hdiff
    have happly : (clmZPow V n).comp (P.comp (clmZPow V (-k))) p =
        ((1 / 2 : ℝ) ^ (n - k).toNat * p.1, 0) := by
      simp only [ContinuousLinearMap.comp_apply, clmZPow_prodDiagCLE_apply, P,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply, V]
      ext
      · simp only
        rw [← mul_assoc, ← zpow_add₀ (by norm_num : (1 / 2 : ℝ) ≠ 0),
          show n + -k = ((n - k).toNat : ℤ) by omega, zpow_natCast]
      · simp
    rw [happly, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero, abs_mul,
      abs_of_nonneg (pow_nonneg (by norm_num) _), max_eq_left (by positivity), hhalf_exp,
      hdiffR, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← Real.norm_eq_abs]
    exact norm_fst_le p
  · intro n k hnk
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
    have hdiff : ((k - n).toNat : ℤ) = k - n := Int.toNat_of_nonneg (sub_nonneg.mpr hnk)
    have hdiffR : ((k - n).toNat : ℝ) = (k : ℝ) - (n : ℝ) := by exact_mod_cast hdiff
    have happly : (clmZPow V n).comp
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P).comp (clmZPow V (-k))) p =
        (0, (1 / 2 : ℝ) ^ (k - n).toNat * p.2) := by
      simp only [ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.id_apply, clmZPow_prodDiagCLE_apply, P,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply, V, Prod.mk_sub_mk,
        sub_self, sub_zero]
      ext
      · simp
      · simp only
        have hnk_eq : n + -k = -((k - n).toNat : ℤ) := by omega
        rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hnk_eq, zpow_neg, zpow_natCast,
          ← inv_pow, one_div]
    rw [happly, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero, abs_mul,
      abs_of_nonneg (pow_nonneg (by norm_num) _), max_eq_right (by positivity), hhalf_exp,
      hdiffR, one_mul]
    exact mul_le_mul_of_nonneg_left (norm_snd_le p) (Real.exp_pos _).le

/-- Positive witness: `diag(1/2, 2)` on `ℝ × ℝ` admits a discrete exponential dichotomy and has no
unit-circle eigenvalues. -/
theorem hasDiscreteExpDichotomy_prodDiagCLE_half_two :
    HasDiscreteExpDichotomy (prodDiagCLE (1 / 2) 2 (by norm_num) (by norm_num)) :=
  ⟨_, _, _, hasDiscreteExpDichotomyWith_prodDiagCLE_half_two⟩

/-- Positive spectral witness: `diag(1/2, 2)` on `ℝ × ℝ` has no unit-circle complex eigenvalues. -/
theorem hasNoUnitCircleEigenvalues_prodDiagCLE_half_two :
    HasNoUnitCircleEigenvalues
      ((prodDiagCLE (1 / 2) 2 (by norm_num) (by norm_num) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
        (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
  hasDiscreteExpDichotomy_prodDiagCLE_half_two.hasNoUnitCircleEigenvalues

/-- Negative witness: the identity automorphism `ContinuousLinearEquiv.refl ℝ ℝ` has complex
eigenvalue `1` of modulus `1`, hence fails `HasNoUnitCircleEigenvalues` and
`HasDiscreteExpDichotomy`. -/
theorem not_hasDiscreteExpDichotomy_refl_real :
    ¬ HasNoUnitCircleEigenvalues
        ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) ∧
      ¬ HasDiscreteExpDichotomy (ContinuousLinearEquiv.refl ℝ ℝ) := by
  have heig : Module.End.HasEigenvalue
      (((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ).complexify.toLinearMap)
      (1 : ℂ) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := TauCeti.Complexification.ofReal (1 : ℝ)) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      change ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ).complexify
        (TauCeti.Complexification.ofReal (1 : ℝ)) =
        (1 : ℂ) • TauCeti.Complexification.ofReal (1 : ℝ)
      ext <;> simp
    · intro h0
      have hre := congrArg TauCeti.Complexification.re h0
      simp at hre
  have hno : ¬ HasNoUnitCircleEigenvalues
      ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) := by
    rw [hasNoUnitCircleEigenvalues_iff_hasEigenvalue_complexify]
    intro h
    exact h 1 heig (by simp)
  exact ⟨hno, fun hd ↦ hno hd.hasNoUnitCircleEigenvalues⟩

/-- Negative witness: `diag(1, 2)` on `ℝ × ℝ` has complex eigenvalue `1` of modulus `1`, hence
fails `HasNoUnitCircleEigenvalues` and `HasDiscreteExpDichotomy`. -/
theorem not_hasDiscreteExpDichotomy_prodDiagCLE_one_two :
    ¬ HasNoUnitCircleEigenvalues
        ((prodDiagCLE 1 2 one_ne_zero (by norm_num) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
          (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∧
      ¬ HasDiscreteExpDichotomy (prodDiagCLE 1 2 one_ne_zero (by norm_num)) := by
  let V := prodDiagCLE 1 2 one_ne_zero (by norm_num)
  have heig : Module.End.HasEigenvalue
      ((V : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify.toLinearMap) (1 : ℂ) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := TauCeti.Complexification.ofReal ((1, 0) : ℝ × ℝ)) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      change (V : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).complexify
        (TauCeti.Complexification.ofReal ((1, 0) : ℝ × ℝ)) =
        (1 : ℂ) • TauCeti.Complexification.ofReal ((1, 0) : ℝ × ℝ)
      ext <;> simp [V]
    · intro h0
      have hre := congrArg (fun z : TauCeti.Complexification (ℝ × ℝ) ↦ z.re.1) h0
      simp at hre
  have hno : ¬ HasNoUnitCircleEigenvalues
      ((V : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    rw [hasNoUnitCircleEigenvalues_iff_hasEigenvalue_complexify]
    intro h
    exact h 1 heig (by simp)
  exact ⟨hno, fun hd ↦ hno hd.hasNoUnitCircleEigenvalues⟩

end Witnesses

end PaperLib.Dynamics
