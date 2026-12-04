module

public import PaperLib.Optimization.Robust.KLDuality.Basic

import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Implicit-Function Regularity, Derivative Continuity, and Boundary Blowup for KL Duality

Smoothness, Fréchet differentiability, joint derivative continuity across constant-loss
degeneracies, and boundary derivative blowup for the finite-alphabet KL worst-case expectation
`PaperLib.Optimization.KLDuality.klBallSup` and optimal dual multiplier
`PaperLib.Optimization.KLDuality.klDualOptAlpha`:

1. **Simplex radial normalization, zero-sum tangent space, and optimal dual multiplier**:
   `PaperLib.Optimization.KLDuality.zeroSumSubspace`,
   `PaperLib.Optimization.KLDuality.simplexNormalize`, and
   `PaperLib.Optimization.KLDuality.klDualOptAlpha` with stationarity, uniqueness, exact dual
   value equivalence, and affine/positive-scaling invariances.
2. **Implicit-function smoothness**: via `TauCeti.Analysis.Calculus.ImplicitFunctionTheorem` and
   `Mathlib.Analysis.Calculus.Implicit`, both `(p, ℓ) ↦ klDualOptAlpha p ℓ r` and
   `(p, ℓ) ↦ klBallSup (simplexNormalize p) ℓ r` are `C^∞`, `HasStrictFDerivAt`, and have
   continuous Fréchet derivatives around every positive `(p₀, ℓ₀)` with `0 < r` and `ℓ₀`
   nonconstant, yielding also strict differentiability of unmodified `klBallSup` on the zero-sum
   tangent chart `zeroSumSubspace ι × (ι → ℝ)`.
3. **Envelope differential and joint continuity across constant losses**: explicit formula
   `PaperLib.Optimization.KLDuality.klBallSupFDeriv`, coincidence with `fderiv` of the radial
   extension and `HasFDerivWithinAt` on `{p | IsProbDist p}` for all `ℓ` (constant or nonconstant),
   and joint continuity of `(x, p) ↦ fderiv` on `X × {p | IsProbDist p ∧ ∀ i, 0 < p i}` for any
   continuous family `ℓ : X → ι → ℝ` via reduction to the compact normalized loss set
   `PaperLib.Optimization.KLDuality.normalizedLosses`.
4. **Boundary derivative blowup witness**: on `Fin 2`, as `p = (1 - ε, ε) → (1, 0)`, the
   directional derivative of `p ↦ klBallSup p (fun i ↦ if i = 1 then 1 else 0) r` diverges to
   `+∞`.

## Main declarations

- `PaperLib.Optimization.KLDuality.zeroSumSubspace`,
  `PaperLib.Optimization.KLDuality.simplexNormalize`,
  `PaperLib.Optimization.KLDuality.klDualOptAlpha`,
  `PaperLib.Optimization.KLDuality.klDualOptAlpha_spec`,
  `PaperLib.Optimization.KLDuality.klDualOptAlpha_eq`,
  `PaperLib.Optimization.KLDuality.klBallSup_eq_klDualObj_optAlpha`.
- `PaperLib.Optimization.KLDuality.exists_isOpen_contDiffOn_klDualOptAlpha`,
  `PaperLib.Optimization.KLDuality.hasStrictFDerivAt_klDualOptAlpha`,
  `PaperLib.Optimization.KLDuality.exists_isOpen_contDiffOn_klBallSup`,
  `PaperLib.Optimization.KLDuality.hasStrictFDerivAt_klBallSup_simplexNormalize`,
  `PaperLib.Optimization.KLDuality.hasStrictFDerivAt_klBallSup_tangent`.
- `PaperLib.Optimization.KLDuality.klBallSupFDeriv`,
  `PaperLib.Optimization.KLDuality.normalizedLosses`,
  `PaperLib.Optimization.KLDuality.hasFDerivAt_klBallSup_simplexNormalize`,
  `PaperLib.Optimization.KLDuality.fderiv_klBallSup_simplexNormalize_eq`,
  `PaperLib.Optimization.KLDuality.hasFDerivWithinAt_klBallSup_simplex`,
  `PaperLib.Optimization.KLDuality.continuousOn_fderiv_klBallSup_simplexNormalize`,
  `PaperLib.Optimization.KLDuality.continuousOn_fderiv_klBallSup_tangent`.
- `PaperLib.Optimization.KLDuality.hasDerivAt_klBallSup_binaryPrior`,
  `PaperLib.Optimization.KLDuality.tendsto_klBallSup_binaryPrior_deriv_atTop`.
-/

public section

open Filter Finset ProbabilityTheory Set
open scoped ContDiff Topology

namespace PaperLib.Optimization.KLDuality

/-! ### 1. Zero-Sum Tangent Space, Radial Normalization, and Optimal Dual Multiplier -/

section NormalizationAndOptAlpha

/-- Zero-sum tangent subspace `{u : ι → ℝ | ∑ i, u i = 0}` of the probability simplex. -/
@[expose] def zeroSumSubspace (ι : Type*) [Fintype ι] : Submodule ℝ (ι → ℝ) where
  carrier := {u : ι → ℝ | ∑ i, u i = 0}
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *; linarith
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *; simp [ha]

/-- Unfolding formula for `PaperLib.Optimization.KLDuality.zeroSumSubspace`. -/
lemma zeroSumSubspace_def (ι : Type*) [Fintype ι] :
    (zeroSumSubspace ι : Set (ι → ℝ)) = {u : ι → ℝ | ∑ i, u i = 0} := rfl

variable {ι : Type*} [Fintype ι]

/-- Membership characterization for `PaperLib.Optimization.KLDuality.zeroSumSubspace`. -/
@[simp, grind =]
lemma mem_zeroSumSubspace_iff {u : ι → ℝ} : u ∈ zeroSumSubspace ι ↔ ∑ i, u i = 0 := Iff.rfl

private lemma isClosed_zeroSumSubspace : IsClosed (zeroSumSubspace ι : Set (ι → ℝ)) :=
  isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const

instance : CompleteSpace (zeroSumSubspace ι) :=
  isClosed_zeroSumSubspace.completeSpace_coe

/-- Radial simplex normalization `(∑ i, p i)⁻¹ • p` on `ι → ℝ`. -/
@[expose] noncomputable def simplexNormalize (p : ι → ℝ) : ι → ℝ := (∑ i, p i)⁻¹ • p

/-- Unfolding formula for `PaperLib.Optimization.KLDuality.simplexNormalize`. -/
lemma simplexNormalize_def (p : ι → ℝ) : simplexNormalize p = (∑ i, p i)⁻¹ • p := rfl

/-- Coordinatewise evaluation of `PaperLib.Optimization.KLDuality.simplexNormalize`. -/
@[simp, grind =]
lemma simplexNormalize_apply (p : ι → ℝ) (i : ι) :
    simplexNormalize p i = (∑ j, p j)⁻¹ * p i := rfl

/-- On probability distributions, `simplexNormalize` is the identity. -/
@[grind =]
lemma simplexNormalize_of_isProbDist {p : ι → ℝ} (hp : IsProbDist p) :
    simplexNormalize p = p := by
  rw [simplexNormalize_def, hp.sum_eq_one, inv_one, one_smul]

lemma isProbDist_simplexNormalize {p : ι → ℝ} (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : 0 < ∑ i, p i) : IsProbDist (simplexNormalize p) := by
  refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hp_sum.le) (hp_nn i), ?_⟩
  simp only [simplexNormalize_apply, ← Finset.mul_sum, inv_mul_cancel₀ hp_sum.ne']

lemma simplexNormalize_pos [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    ∀ i, 0 < simplexNormalize p i := fun i ↦
  mul_pos (inv_pos.mpr (Finset.sum_pos (fun j _ ↦ hp j) Finset.univ_nonempty)) (hp i)

private lemma contDiffOn_sum_inv [Nonempty ι] :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ι → ℝ ↦ (∑ i, p i)⁻¹) {p : ι → ℝ | ∀ i, 0 < p i} := by
  have hsum : ContDiff ℝ (⊤ : ℕ∞) (fun p : ι → ℝ ↦ ∑ i, p i) :=
    ContDiff.sum fun i _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff
  refine hsum.contDiffOn.inv fun p hp ↦
    (Finset.sum_pos (fun i _ ↦ hp i) Finset.univ_nonempty).ne'

private lemma contDiffOn_simplexNormalize [Nonempty ι] :
    ContDiffOn ℝ (⊤ : ℕ∞) (simplexNormalize : (ι → ℝ) → ι → ℝ) {p : ι → ℝ | ∀ i, 0 < p i} :=
  contDiffOn_sum_inv.smul contDiffOn_id

private noncomputable def sumProjCLM : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i

private lemma sumProjCLM_apply (u : ι → ℝ) : (sumProjCLM : (ι → ℝ) →L[ℝ] ℝ) u = ∑ i, u i := by
  simp [sumProjCLM]

private lemma hasStrictFDerivAt_simplexNormalize {p : ι → ℝ} (hp : IsProbDist p) :
    HasStrictFDerivAt simplexNormalize
      (ContinuousLinearMap.id ℝ (ι → ℝ) - (sumProjCLM : (ι → ℝ) →L[ℝ] ℝ).smulRight p) p := by
  have hS : HasStrictFDerivAt (fun q : ι → ℝ ↦ ∑ i, q i) sumProjCLM p := by
    convert (sumProjCLM : (ι → ℝ) →L[ℝ] ℝ).hasStrictFDerivAt using 1
    ext q; simp [sumProjCLM_apply]
  have hinv : HasStrictFDerivAt (fun q : ι → ℝ ↦ (∑ i, q i)⁻¹)
      (-((∑ i, p i) ^ 2)⁻¹ • (sumProjCLM : (ι → ℝ) →L[ℝ] ℝ)) p :=
    (hasStrictDerivAt_inv (by rw [hp.sum_eq_one]; exact one_ne_zero)).comp_hasStrictFDerivAt p hS
  have hsmul := hinv.smul (hasStrictFDerivAt_id p)
  refine hsmul.congr_fderiv ?_
  ext u i
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.id_apply,
    sub_apply, hp.sum_eq_one, one_pow, inv_one, one_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, sumProjCLM_apply, id_eq]
  ring

/-- Canonical optimal dual multiplier $\alpha^\star(p, \ell, r)$ defined as the unique root
$\alpha > \max_i \ell_i$ of $\mathrm{klDualDeriv}(\pi(p), \ell, r, \alpha) = 0$ when
`∀ i, 0 < p i`, `0 < r`, and $\ell$ is nonconstant, and $\max_i \ell_i$ (or `0` when `ι` is
empty) otherwise. -/
@[expose] noncomputable def klDualOptAlpha (p ℓ : ι → ℝ) (r : ℝ) : ℝ :=
  let _ := Classical.propDecidable (Nonempty ι ∧ (∀ i, 0 < p i) ∧ 0 < r ∧ ∃ i j, ℓ i ≠ ℓ j)
  let _ := Classical.propDecidable (Nonempty ι)
  if h : Nonempty ι ∧ (∀ i, 0 < p i) ∧ 0 < r ∧ ∃ i j, ℓ i ≠ ℓ j then
    have : Nonempty ι := h.1
    Classical.choose (existsUnique_klDualOptAlpha
      (isProbDist_simplexNormalize (fun i ↦ (h.2.1 i).le)
        (Finset.sum_pos (fun i _ ↦ h.2.1 i) Finset.univ_nonempty))
      (simplexNormalize_pos h.2.1) h.2.2.1 h.2.2.2)
  else if hne : Nonempty ι then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne) ℓ
  else 0

/-- Unfolding formula for `PaperLib.Optimization.KLDuality.klDualOptAlpha`. -/
lemma klDualOptAlpha_def (p ℓ : ι → ℝ) (r : ℝ) :
    klDualOptAlpha p ℓ r =
      let _ := Classical.propDecidable (Nonempty ι ∧ (∀ i, 0 < p i) ∧ 0 < r ∧ ∃ i j, ℓ i ≠ ℓ j)
      let _ := Classical.propDecidable (Nonempty ι)
      if h : Nonempty ι ∧ (∀ i, 0 < p i) ∧ 0 < r ∧ ∃ i j, ℓ i ≠ ℓ j then
        have : Nonempty ι := h.1
        Classical.choose (existsUnique_klDualOptAlpha
          (isProbDist_simplexNormalize (fun i ↦ (h.2.1 i).le)
            (Finset.sum_pos (fun i _ ↦ h.2.1 i) Finset.univ_nonempty))
          (simplexNormalize_pos h.2.1) h.2.2.1 h.2.2.2)
      else if hne : Nonempty ι then
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne) ℓ
      else 0 := rfl

/-- Specification of `klDualOptAlpha` for any positive weight vector `∀ i, 0 < p i`, `0 < r`,
and nonconstant `ℓ`. -/
theorem klDualOptAlpha_spec {p ℓ : ι → ℝ} (hp_pos : ∀ i, 0 < p i) {r : ℝ} (hr : 0 < r)
    (hℓ : ∃ i j, ℓ i ≠ ℓ j) :
    (∀ i, ℓ i < klDualOptAlpha p ℓ r) ∧
      klDualDeriv (simplexNormalize p) ℓ r (klDualOptAlpha p ℓ r) = 0 := by
  have hne : Nonempty ι := ⟨hℓ.choose⟩
  have hcond : Nonempty ι ∧ (∀ i, 0 < p i) ∧ 0 < r ∧ ∃ i j, ℓ i ≠ ℓ j :=
    ⟨hne, hp_pos, hr, hℓ⟩
  rw [klDualOptAlpha_def, dite_eq_left hcond]
  exact (Classical.choose_spec (existsUnique_klDualOptAlpha
    (isProbDist_simplexNormalize (fun i ↦ (hp_pos i).le)
      (Finset.sum_pos (fun i _ ↦ hp_pos i) Finset.univ_nonempty))
    (simplexNormalize_pos hp_pos) hr hℓ)).1

/-- Specification of `klDualOptAlpha` when `p` is already a probability distribution. -/
theorem klDualOptAlpha_spec_of_isProbDist {p ℓ : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {r : ℝ} (hr : 0 < r) (hℓ : ∃ i j, ℓ i ≠ ℓ j) :
    (∀ i, ℓ i < klDualOptAlpha p ℓ r) ∧ klDualDeriv p ℓ r (klDualOptAlpha p ℓ r) = 0 := by
  simpa [simplexNormalize_of_isProbDist hp] using klDualOptAlpha_spec hp_pos hr hℓ

/-- Uniqueness characterization of `klDualOptAlpha` for positive weights via `simplexNormalize`.
-/
theorem klDualOptAlpha_eq {p ℓ : ι → ℝ} (hp_pos : ∀ i, 0 < p i) {r : ℝ} (hr : 0 < r)
    (hℓ : ∃ i j, ℓ i ≠ ℓ j) {α : ℝ} (hα : ∀ i, ℓ i < α)
    (hderiv : klDualDeriv (simplexNormalize p) ℓ r α = 0) :
    α = klDualOptAlpha p ℓ r := by
  have hne : Nonempty ι := ⟨hℓ.choose⟩
  have hcond : Nonempty ι ∧ (∀ i, 0 < p i) ∧ 0 < r ∧ ∃ i j, ℓ i ≠ ℓ j :=
    ⟨hne, hp_pos, hr, hℓ⟩
  rw [klDualOptAlpha_def, dite_eq_left hcond]
  exact (Classical.choose_spec (existsUnique_klDualOptAlpha
    (isProbDist_simplexNormalize (fun i ↦ (hp_pos i).le)
      (Finset.sum_pos (fun i _ ↦ hp_pos i) Finset.univ_nonempty))
    (simplexNormalize_pos hp_pos) hr hℓ)).2 α ⟨hα, hderiv⟩

/-- Uniqueness characterization of `klDualOptAlpha` on probability distributions. -/
theorem klDualOptAlpha_eq_of_isProbDist {p ℓ : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {r : ℝ} (hr : 0 < r) (hℓ : ∃ i j, ℓ i ≠ ℓ j) {α : ℝ}
    (hα : ∀ i, ℓ i < α) (hderiv : klDualDeriv p ℓ r α = 0) :
    α = klDualOptAlpha p ℓ r :=
  klDualOptAlpha_eq hp_pos hr hℓ hα (by simpa [simplexNormalize_of_isProbDist hp] using hderiv)

/-- Exact strong duality identity `klBallSup p ℓ r = klDualObj p ℓ r (klDualOptAlpha p ℓ r)`. -/
theorem klBallSup_eq_klDualObj_optAlpha {p ℓ : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {r : ℝ} (hr : 0 < r) (hℓ : ∃ i j, ℓ i ≠ ℓ j) :
    klBallSup p ℓ r = klDualObj p ℓ r (klDualOptAlpha p ℓ r) := by
  obtain ⟨hα, hd⟩ := klDualOptAlpha_spec_of_isProbDist hp hp_pos hr hℓ
  exact (klBallSup_eq_klDualObj hp hp_pos hr hα hd).1

private lemma klDualOptAlpha_simplexNormalize {p ℓ : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    {r : ℝ} (hr : 0 < r) (hℓ : ∃ i j, ℓ i ≠ ℓ j) :
    klDualOptAlpha (simplexNormalize p) ℓ r = klDualOptAlpha p ℓ r := by
  have hne : Nonempty ι := ⟨hℓ.choose⟩
  have hprob := isProbDist_simplexNormalize (fun i ↦ (hp_pos i).le)
    (Finset.sum_pos (fun i _ ↦ hp_pos i) Finset.univ_nonempty)
  obtain ⟨hα, hd⟩ := klDualOptAlpha_spec_of_isProbDist hprob (simplexNormalize_pos hp_pos) hr hℓ
  exact klDualOptAlpha_eq hp_pos hr hℓ hα hd

/-- Translation invariance of `klDualOptAlpha` under adding a constant to the loss. -/
theorem klDualOptAlpha_add_const {p ℓ : ι → ℝ} (hp_pos : ∀ i, 0 < p i) {r : ℝ} (hr : 0 < r)
    (hℓ : ∃ i j, ℓ i ≠ ℓ j) (c : ℝ) :
    klDualOptAlpha p (fun i ↦ ℓ i + c) r = klDualOptAlpha p ℓ r + c := by
  obtain ⟨hα, hd⟩ := klDualOptAlpha_spec hp_pos hr hℓ
  have hℓc : ∃ i j, ℓ i + c ≠ ℓ j + c := let ⟨i, j, hij⟩ := hℓ; ⟨i, j, fun h ↦ hij (by linarith)⟩
  refine (klDualOptAlpha_eq hp_pos hr hℓc (fun i ↦ by linarith [hα i]) ?_).symm
  simpa [klDualDeriv_def] using hd

/-- Positive scaling homogeneity of `klDualOptAlpha` for `0 < b`. -/
theorem klDualOptAlpha_smul_pos {p ℓ : ι → ℝ} (hp_pos : ∀ i, 0 < p i) {r : ℝ} (hr : 0 < r)
    (hℓ : ∃ i j, ℓ i ≠ ℓ j) {b : ℝ} (hb : 0 < b) :
    klDualOptAlpha p (b • ℓ) r = b * klDualOptAlpha p ℓ r := by
  have hne : Nonempty ι := ⟨hℓ.choose⟩
  have hnorm_sum : ∑ i, simplexNormalize p i = 1 :=
    (isProbDist_simplexNormalize (fun i ↦ (hp_pos i).le)
      (Finset.sum_pos (fun i _ ↦ hp_pos i) Finset.univ_nonempty)).sum_eq_one
  obtain ⟨hα, hd⟩ := klDualOptAlpha_spec hp_pos hr hℓ
  have hℓb : ∃ i j, (b • ℓ) i ≠ (b • ℓ) j :=
    let ⟨i, j, hij⟩ := hℓ; ⟨i, j, fun h ↦ hij (mul_left_cancel₀ hb.ne' (by simpa using h))⟩
  refine (klDualOptAlpha_eq hp_pos hr hℓb (fun i ↦ ?_) ?_).symm
  · exact mul_lt_mul_of_pos_left (hα i) hb
  · rw [klDualDeriv_def] at hd ⊢
    have hlog_sum : ∑ i, simplexNormalize p i * Real.log (b * klDualOptAlpha p ℓ r - (b • ℓ) i) =
        Real.log b + ∑ i, simplexNormalize p i * Real.log (klDualOptAlpha p ℓ r - ℓ i) := by
      have ht : ∀ i, simplexNormalize p i * Real.log (b * klDualOptAlpha p ℓ r - (b • ℓ) i) =
          simplexNormalize p i * Real.log b +
            simplexNormalize p i * Real.log (klDualOptAlpha p ℓ r - ℓ i) := fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
        rw [Real.log_mul hb.ne' (sub_pos.mpr (hα i)).ne']; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul, hnorm_sum, one_mul]
    have hinv_sum : ∑ i, simplexNormalize p i / (b * klDualOptAlpha p ℓ r - (b • ℓ) i) =
        b⁻¹ * ∑ i, simplexNormalize p i / (klDualOptAlpha p ℓ r - ℓ i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, div_eq_mul_inv, mul_inv]
      ring
    rw [hlog_sum, hinv_sum, Real.exp_add, Real.exp_log hb]
    have hbne := hb.ne'
    calc 1 - Real.exp (-r) * (b * Real.exp (∑ i, simplexNormalize p i *
            Real.log (klDualOptAlpha p ℓ r - ℓ i))) *
            (b⁻¹ * ∑ i, simplexNormalize p i / (klDualOptAlpha p ℓ r - ℓ i))
        = 1 - Real.exp (-r) * Real.exp (∑ i, simplexNormalize p i *
            Real.log (klDualOptAlpha p ℓ r - ℓ i)) *
            ∑ i, simplexNormalize p i / (klDualOptAlpha p ℓ r - ℓ i) := by field_simp
      _ = 0 := hd

end NormalizationAndOptAlpha

/-! ### 2. Implicit-Function Smoothness of the Dual Multiplier and Value Function -/

section ImplicitSmoothness

private def dualOpenDomain (ι : Type*) : Set (((ι → ℝ) × (ι → ℝ)) × ℝ) :=
  {z | (∀ i, 0 < z.1.1 i) ∧ ∀ i, z.1.2 i < z.2}

private lemma isOpen_dualOpenDomain {ι : Type*} [Finite ι] : IsOpen (dualOpenDomain ι) := by
  have heq : dualOpenDomain ι =
      (⋂ i : ι, {z : ((ι → ℝ) × (ι → ℝ)) × ℝ | 0 < z.1.1 i}) ∩
      (⋂ i : ι, {z : ((ι → ℝ) × (ι → ℝ)) × ℝ | z.1.2 i < z.2}) := by
    ext z; simp [dualOpenDomain]
  rw [heq]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
    (by exact (continuous_apply i).comp (continuous_fst.comp continuous_fst))).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt
      (by exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)) continuous_snd)

variable {ι : Type*} [Fintype ι]

private lemma contDiffOn_klDualDeriv_norm [Nonempty ι] (r : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ((ι → ℝ) × (ι → ℝ)) × ℝ ↦ klDualDeriv (simplexNormalize z.1.1) z.1.2 r z.2)
      (dualOpenDomain ι) := by
  have hp_norm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ((ι → ℝ) × (ι → ℝ)) × ℝ ↦ simplexNormalize z.1.1) (dualOpenDomain ι) :=
    contDiffOn_simplexNormalize.comp (contDiff_fst.comp contDiff_fst).contDiffOn
      fun _ hz ↦ hz.1
  have hdiff : ∀ i : ι, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ((ι → ℝ) × (ι → ℝ)) × ℝ ↦ z.2 - z.1.2 i) (dualOpenDomain ι) := fun i ↦
    (contDiff_snd.sub ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp
      (contDiff_snd.comp contDiff_fst))).contDiffOn
  have hdiff_ne : ∀ i : ι, ∀ z ∈ dualOpenDomain ι, z.2 - z.1.2 i ≠ 0 := fun i z hz ↦
    (sub_pos.mpr (hz.2 i)).ne'
  have hsum_log : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ((ι → ℝ) × (ι → ℝ)) × ℝ ↦
        ∑ i, simplexNormalize z.1.1 i * Real.log (z.2 - z.1.2 i)) (dualOpenDomain ι) :=
    ContDiffOn.sum fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp_contDiffOn
        hp_norm).mul ((hdiff i).log (hdiff_ne i))
  have hsum_inv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ((ι → ℝ) × (ι → ℝ)) × ℝ ↦
        ∑ i, simplexNormalize z.1.1 i / (z.2 - z.1.2 i)) (dualOpenDomain ι) :=
    ContDiffOn.sum fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp_contDiffOn
        hp_norm).div (hdiff i) (hdiff_ne i)
  refine contDiffOn_const.sub ((contDiffOn_const.mul hsum_log.exp).mul hsum_inv)

private lemma contDiffOn_klDualObj_norm [Nonempty ι] (r : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ((ι → ℝ) × (ι → ℝ)) × ℝ ↦ klDualObj (simplexNormalize z.1.1) z.1.2 r z.2)
      (dualOpenDomain ι) := by
  have hp_norm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ((ι → ℝ) × (ι → ℝ)) × ℝ ↦ simplexNormalize z.1.1) (dualOpenDomain ι) :=
    contDiffOn_simplexNormalize.comp (contDiff_fst.comp contDiff_fst).contDiffOn
      fun _ hz ↦ hz.1
  have hsum_log : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ((ι → ℝ) × (ι → ℝ)) × ℝ ↦
        ∑ i, simplexNormalize z.1.1 i * Real.log (z.2 - z.1.2 i)) (dualOpenDomain ι) :=
    ContDiffOn.sum fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp_contDiffOn
        hp_norm).mul
        (((contDiff_snd.sub
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp
            (contDiff_snd.comp contDiff_fst))).contDiffOn).log fun z hz ↦
          (sub_pos.mpr (hz.2 i)).ne')
  exact contDiff_snd.contDiffOn.sub (contDiffOn_const.mul hsum_log.exp)

/-- **Implicit-function $C^\infty$ smoothness of `klDualOptAlpha`**: around any `(p₀, ℓ₀)` with
`∀ i, 0 < p₀ i`, `0 < r`, and `ℓ₀` nonconstant, there is an open neighborhood `W` on which
`(p, ℓ) ↦ klDualOptAlpha p ℓ r` is `C^∞`. -/
theorem exists_isOpen_contDiffOn_klDualOptAlpha {p₀ ℓ₀ : ι → ℝ} (hp₀ : ∀ i, 0 < p₀ i)
    {r : ℝ} (hr : 0 < r) (hℓ₀ : ∃ i j, ℓ₀ i ≠ ℓ₀ j) :
    ∃ W : Set ((ι → ℝ) × (ι → ℝ)), IsOpen W ∧ (p₀, ℓ₀) ∈ W ∧
      (∀ pℓ ∈ W, (∀ i, 0 < pℓ.1 i) ∧ (∀ i, pℓ.2 i < klDualOptAlpha pℓ.1 pℓ.2 r) ∧
        ∃ i j, pℓ.2 i ≠ pℓ.2 j) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klDualOptAlpha pℓ.1 pℓ.2 r) W := by
  have hne : Nonempty ι := ⟨hℓ₀.choose⟩
  let G : ((ι → ℝ) × (ι → ℝ)) × ℝ → ℝ :=
    fun z ↦ klDualDeriv (simplexNormalize z.1.1) z.1.2 r z.2
  let α₀ := klDualOptAlpha p₀ ℓ₀ r
  obtain ⟨hα₀_lt, hα₀_deriv⟩ := klDualOptAlpha_spec hp₀ hr hℓ₀
  have hu₀ : ((p₀, ℓ₀), α₀) ∈ dualOpenDomain ι := ⟨hp₀, hα₀_lt⟩
  have hG_smooth : ContDiffOn ℝ (⊤ : ℕ∞) G (dualOpenDomain ι) :=
    contDiffOn_klDualDeriv_norm r
  have hG_diff : DifferentiableAt ℝ G ((p₀, ℓ₀), α₀) :=
    (hG_smooth.contDiffAt (isOpen_dualOpenDomain.mem_nhds hu₀)).differentiableAt (by simp)
  have hD₂ : (fderiv ℝ G ((p₀, ℓ₀), α₀) ∘L
      ContinuousLinearMap.inr ℝ ((ι → ℝ) × (ι → ℝ)) ℝ).IsInvertible := by
    let c := klDualDeriv2 (simplexNormalize p₀) ℓ₀ r α₀
    have hc_pos : 0 < c :=
      klDualDeriv2_pos (isProbDist_simplexNormalize (fun i ↦ (hp₀ i).le)
        (Finset.sum_pos (fun i _ ↦ hp₀ i) Finset.univ_nonempty))
        (simplexNormalize_pos hp₀) hℓ₀ r hα₀_lt
    have hline : HasDerivAt (fun a ↦ G ((p₀, ℓ₀), a)) c α₀ :=
      hasDerivAt_klDualDeriv (simplexNormalize p₀) ℓ₀ r hα₀_lt
    have hcomp : HasDerivAt (fun a ↦ G ((p₀, ℓ₀), a))
        ((fderiv ℝ G ((p₀, ℓ₀), α₀) ∘L
          ContinuousLinearMap.inr ℝ ((ι → ℝ) × (ι → ℝ)) ℝ) 1) α₀ := by
      have h1 : HasDerivAt (fun a : ℝ ↦ ((p₀, ℓ₀), a)) (0, (1 : ℝ)) α₀ :=
        (hasDerivAt_const α₀ (p₀, ℓ₀)).prodMk (hasDerivAt_id α₀)
      exact hG_diff.hasFDerivAt.comp_hasDerivAt α₀ h1
    have hT1 : (fderiv ℝ G ((p₀, ℓ₀), α₀) ∘L
        ContinuousLinearMap.inr ℝ ((ι → ℝ) × (ι → ℝ)) ℝ) 1 = c :=
      hcomp.unique hline
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
      (c • ContinuousLinearMap.id ℝ ℝ) (c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun x ↦ by
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_assoc]
        rw [inv_mul_cancel₀ hc_pos.ne', one_mul])
      (fun x ↦ by
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_assoc]
        rw [mul_inv_cancel₀ hc_pos.ne', one_mul])
    refine ⟨e, ?_⟩
    ext1
    calc (e : ℝ →L[ℝ] ℝ) 1 = c := by simp [e]
      _ = (fderiv ℝ G ((p₀, ℓ₀), α₀) ∘L
            ContinuousLinearMap.inr ℝ ((ι → ℝ) × (ι → ℝ)) ℝ) 1 := hT1.symm
  obtain ⟨U, hU_open, huU, hψ_smooth⟩ :=
    hG_smooth.exists_isOpen_contDiffOn_implicitFunction isOpen_dualOpenDomain hu₀ (by simp) hD₂
  let hGu := hG_smooth.contDiffAt (isOpen_dualOpenDomain.mem_nhds hu₀)
  let ψ := hGu.implicitFunction (by simp) hD₂
  have hψ_at : ψ (p₀, ℓ₀) = α₀ := hGu.implicitFunction_apply_self (by simp) hD₂
  have hψ_eq_ev : ∀ᶠ x in 𝓝 (p₀, ℓ₀), G (x, ψ x) = 0 := by
    filter_upwards [hGu.eventually_apply_implicitFunction (by simp) hD₂] with x hx
    exact hx.trans hα₀_deriv
  have hψ_cont : ContinuousAt ψ (p₀, ℓ₀) :=
    (hψ_smooth.contDiffAt (hU_open.mem_nhds huU)).continuousAt
  obtain ⟨i₀, j₀, hij₀⟩ := hℓ₀
  have hcond_ev : ∀ᶠ x : (ι → ℝ) × (ι → ℝ) in 𝓝 (p₀, ℓ₀),
      x ∈ U ∧ (∀ i, 0 < x.1 i) ∧ x.2 i₀ ≠ x.2 j₀ ∧ (∀ i, x.2 i < ψ x) ∧ G (x, ψ x) = 0 := by
    have hp_ev : ∀ᶠ x : (ι → ℝ) × (ι → ℝ) in 𝓝 (p₀, ℓ₀), ∀ i, 0 < x.1 i :=
      eventually_all.mpr fun i ↦ continuousAt_const.eventually_lt
        (Continuous.continuousAt ((continuous_apply i).comp continuous_fst)) (hp₀ i)
    have hne_ev : ∀ᶠ x : (ι → ℝ) × (ι → ℝ) in 𝓝 (p₀, ℓ₀), x.2 i₀ ≠ x.2 j₀ :=
      (isOpen_compl_iff.mpr (isClosed_eq ((continuous_apply i₀).comp continuous_snd)
        ((continuous_apply j₀).comp continuous_snd))).mem_nhds hij₀
    have hlt_ev : ∀ᶠ x : (ι → ℝ) × (ι → ℝ) in 𝓝 (p₀, ℓ₀), ∀ i, x.2 i < ψ x :=
      eventually_all.mpr fun i ↦
        (Continuous.continuousAt ((continuous_apply i).comp continuous_snd)).eventually_lt hψ_cont
          (hψ_at ▸ hα₀_lt i)
    filter_upwards [hU_open.mem_nhds (show (p₀, ℓ₀) ∈ U from huU),
      hp_ev, hne_ev, hlt_ev, hψ_eq_ev] with x hxU hxp hxne hxlt hxeq
    exact ⟨hxU, hxp, hxne, hxlt, hxeq⟩
  obtain ⟨W, hW_sub, hW_open, huW⟩ := mem_nhds_iff.mp hcond_ev
  have hagree : Set.EqOn (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klDualOptAlpha pℓ.1 pℓ.2 r) ψ W := by
    intro x hx
    obtain ⟨_, hx_pos, hx_ne, hx_lt, hx_eq⟩ := hW_sub hx
    exact (klDualOptAlpha_eq hx_pos hr ⟨i₀, j₀, hx_ne⟩ hx_lt hx_eq).symm
  refine ⟨W, hW_open, huW, fun x hx ↦ ?_, (hψ_smooth.mono fun x hx ↦ (hW_sub hx).1).congr hagree⟩
  obtain ⟨_, hx_pos, hx_ne, hx_lt, hx_eq⟩ := hW_sub hx
  have hxeq := (klDualOptAlpha_eq hx_pos hr ⟨i₀, j₀, hx_ne⟩ hx_lt hx_eq).symm
  exact ⟨hx_pos, fun i ↦ hxeq ▸ hx_lt i, ⟨i₀, j₀, hx_ne⟩⟩

/-- Strict Fréchet differentiability of `(p, ℓ) ↦ klDualOptAlpha p ℓ r` around any positive
`(p₀, ℓ₀)` with `0 < r` and `ℓ₀` nonconstant. -/
theorem hasStrictFDerivAt_klDualOptAlpha {p₀ ℓ₀ : ι → ℝ} (hp₀ : ∀ i, 0 < p₀ i)
    {r : ℝ} (hr : 0 < r) (hℓ₀ : ∃ i j, ℓ₀ i ≠ ℓ₀ j) :
    HasStrictFDerivAt (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klDualOptAlpha pℓ.1 pℓ.2 r)
      (fderiv ℝ (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klDualOptAlpha pℓ.1 pℓ.2 r) (p₀, ℓ₀))
      (p₀, ℓ₀) := by
  obtain ⟨W, hW_open, huW, -, hsmooth⟩ := exists_isOpen_contDiffOn_klDualOptAlpha hp₀ hr hℓ₀
  exact (hsmooth.contDiffAt (hW_open.mem_nhds huW)).hasStrictFDerivAt_fderiv (by simp)

/-- **Implicit-function $C^\infty$ smoothness of `klBallSup ∘ simplexNormalize`**: around any
positive `(p₀, ℓ₀)` with `0 < r` and `ℓ₀` nonconstant, `(p, ℓ) ↦ klBallSup (simplexNormalize p)
ℓ r` is `C^∞` on an open neighborhood `W`. -/
theorem exists_isOpen_contDiffOn_klBallSup {p₀ ℓ₀ : ι → ℝ} (hp₀ : ∀ i, 0 < p₀ i)
    {r : ℝ} (hr : 0 < r) (hℓ₀ : ∃ i j, ℓ₀ i ≠ ℓ₀ j) :
    ∃ W : Set ((ι → ℝ) × (ι → ℝ)), IsOpen W ∧ (p₀, ℓ₀) ∈ W ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klBallSup (simplexNormalize pℓ.1) pℓ.2 r) W := by
  obtain ⟨W, hW_open, huW, hW_prop, hα_smooth⟩ :=
    exists_isOpen_contDiffOn_klDualOptAlpha hp₀ hr hℓ₀
  have hne : Nonempty ι := ⟨hℓ₀.choose⟩
  have heq : Set.EqOn (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klBallSup (simplexNormalize pℓ.1) pℓ.2 r)
      (fun pℓ ↦ klDualObj (simplexNormalize pℓ.1) pℓ.2 r (klDualOptAlpha pℓ.1 pℓ.2 r)) W := by
    intro pℓ hpℓ
    obtain ⟨hp_pos, -, hℓ_ne⟩ := hW_prop pℓ hpℓ
    have hprob := isProbDist_simplexNormalize (fun i ↦ (hp_pos i).le)
      (Finset.sum_pos (fun i _ ↦ hp_pos i) Finset.univ_nonempty)
    simpa [simplexNormalize_of_isProbDist hprob,
      klDualOptAlpha_simplexNormalize hp_pos hr hℓ_ne] using
      klBallSup_eq_klDualObj_optAlpha hprob (simplexNormalize_pos hp_pos) hr hℓ_ne
  refine ⟨W, hW_open, huW, ((contDiffOn_klDualObj_norm r).comp (contDiffOn_id.prodMk hα_smooth)
    fun pℓ hpℓ ↦ ⟨(hW_prop pℓ hpℓ).1, (hW_prop pℓ hpℓ).2.1⟩).congr heq⟩

/-- Strict Fréchet differentiability of `(p, ℓ) ↦ klBallSup (simplexNormalize p) ℓ r` around
any positive `(p₀, ℓ₀)` with `0 < r` and `ℓ₀` nonconstant. -/
theorem hasStrictFDerivAt_klBallSup_simplexNormalize {p₀ ℓ₀ : ι → ℝ} (hp₀ : ∀ i, 0 < p₀ i)
    {r : ℝ} (hr : 0 < r) (hℓ₀ : ∃ i j, ℓ₀ i ≠ ℓ₀ j) :
    HasStrictFDerivAt (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klBallSup (simplexNormalize pℓ.1) pℓ.2 r)
      (fderiv ℝ (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klBallSup (simplexNormalize pℓ.1) pℓ.2 r)
        (p₀, ℓ₀))
      (p₀, ℓ₀) := by
  obtain ⟨W, hW_open, huW, hsmooth⟩ := exists_isOpen_contDiffOn_klBallSup hp₀ hr hℓ₀
  exact (hsmooth.contDiffAt (hW_open.mem_nhds huW)).hasStrictFDerivAt_fderiv (by simp)

/-- Strict Fréchet differentiability of `(u, ℓ) ↦ klDualOptAlpha (p₀ + u) ℓ r` on
`zeroSumSubspace ι × (ι → ℝ)` at `(0, ℓ₀)`. -/
theorem hasStrictFDerivAt_klDualOptAlpha_tangent {p₀ ℓ₀ : ι → ℝ} (hp₀_pos : ∀ i, 0 < p₀ i)
    {r : ℝ} (hr : 0 < r) (hℓ₀ : ∃ i j, ℓ₀ i ≠ ℓ₀ j) :
    HasStrictFDerivAt
      (fun uℓ : zeroSumSubspace ι × (ι → ℝ) ↦ klDualOptAlpha (p₀ + uℓ.1.1) uℓ.2 r)
      ((fderiv ℝ (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klDualOptAlpha pℓ.1 pℓ.2 r) (p₀, ℓ₀)).comp
        ((zeroSumSubspace ι).subtypeL.prodMap (ContinuousLinearMap.id ℝ (ι → ℝ))))
      (0, ℓ₀) := by
  let L₁ : zeroSumSubspace ι × (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    (zeroSumSubspace ι).subtypeL.comp (ContinuousLinearMap.fst ℝ (zeroSumSubspace ι) (ι → ℝ))
  have h1' : HasStrictFDerivAt (fun uℓ : zeroSumSubspace ι × (ι → ℝ) ↦ p₀ + L₁ uℓ)
      L₁ ((0 : zeroSumSubspace ι), ℓ₀) :=
    L₁.hasStrictFDerivAt.const_add p₀
  have hι : HasStrictFDerivAt (fun uℓ : zeroSumSubspace ι × (ι → ℝ) ↦ (p₀ + uℓ.1.1, uℓ.2))
      ((zeroSumSubspace ι).subtypeL.prodMap (ContinuousLinearMap.id ℝ (ι → ℝ)))
      ((0 : zeroSumSubspace ι), ℓ₀) := by
    refine (h1'.prodMk
      (hasStrictFDerivAt_snd (E := zeroSumSubspace ι) (F := ι → ℝ))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨u, l⟩ ↦ Prod.ext (by simp [L₁]) (by simp)
  let g : zeroSumSubspace ι × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun uℓ ↦ (p₀ + uℓ.1.1, uℓ.2)
  have hg0 : g ((0 : zeroSumSubspace ι), ℓ₀) = (p₀, ℓ₀) := by simp [g]
  have hder0 : HasStrictFDerivAt (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klDualOptAlpha pℓ.1 pℓ.2 r)
      (fderiv ℝ (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klDualOptAlpha pℓ.1 pℓ.2 r) (p₀, ℓ₀))
      (g ((0 : zeroSumSubspace ι), ℓ₀)) := by
    rw [hg0]
    exact hasStrictFDerivAt_klDualOptAlpha hp₀_pos hr hℓ₀
  exact hder0.comp ((0 : zeroSumSubspace ι), ℓ₀) hι

/-- Strict Fréchet differentiability of the unmodified `(u, ℓ) ↦ klBallSup (p₀ + u) ℓ r` on
`zeroSumSubspace ι × (ι → ℝ)` at `(0, ℓ₀)` when `IsProbDist p₀`, `∀ i, 0 < p₀ i`, `0 < r`,
and `ℓ₀` is nonconstant. -/
theorem hasStrictFDerivAt_klBallSup_tangent {p₀ ℓ₀ : ι → ℝ} (hp₀ : IsProbDist p₀)
    (hp₀_pos : ∀ i, 0 < p₀ i) {r : ℝ} (hr : 0 < r) (hℓ₀ : ∃ i j, ℓ₀ i ≠ ℓ₀ j) :
    HasStrictFDerivAt
      (fun uℓ : zeroSumSubspace ι × (ι → ℝ) ↦ klBallSup (p₀ + uℓ.1.1) uℓ.2 r)
      ((fderiv ℝ (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klBallSup (simplexNormalize pℓ.1) pℓ.2 r)
        (p₀, ℓ₀)).comp
        ((zeroSumSubspace ι).subtypeL.prodMap (ContinuousLinearMap.id ℝ (ι → ℝ))))
      (0, ℓ₀) := by
  let L₁ : zeroSumSubspace ι × (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    (zeroSumSubspace ι).subtypeL.comp (ContinuousLinearMap.fst ℝ (zeroSumSubspace ι) (ι → ℝ))
  have h1' : HasStrictFDerivAt (fun uℓ : zeroSumSubspace ι × (ι → ℝ) ↦ p₀ + L₁ uℓ)
      L₁ ((0 : zeroSumSubspace ι), ℓ₀) :=
    L₁.hasStrictFDerivAt.const_add p₀
  have hι_deriv : HasStrictFDerivAt (fun uℓ : zeroSumSubspace ι × (ι → ℝ) ↦ (p₀ + uℓ.1.1, uℓ.2))
      ((zeroSumSubspace ι).subtypeL.prodMap (ContinuousLinearMap.id ℝ (ι → ℝ)))
      ((0 : zeroSumSubspace ι), ℓ₀) := by
    refine (h1'.prodMk
      (hasStrictFDerivAt_snd (E := zeroSumSubspace ι) (F := ι → ℝ))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨u, l⟩ ↦ Prod.ext (by simp [L₁]) (by simp)
  let g : zeroSumSubspace ι × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun uℓ ↦ (p₀ + uℓ.1.1, uℓ.2)
  have hg0 : g ((0 : zeroSumSubspace ι), ℓ₀) = (p₀, ℓ₀) := by simp [g]
  have hder0 : HasStrictFDerivAt
      (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klBallSup (simplexNormalize pℓ.1) pℓ.2 r)
      (fderiv ℝ (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klBallSup (simplexNormalize pℓ.1) pℓ.2 r)
        (p₀, ℓ₀))
      (g ((0 : zeroSumSubspace ι), ℓ₀)) := by
    rw [hg0]
    exact hasStrictFDerivAt_klBallSup_simplexNormalize hp₀_pos hr hℓ₀
  have hcomp : HasStrictFDerivAt
      (fun uℓ : zeroSumSubspace ι × (ι → ℝ) ↦ klBallSup (simplexNormalize (p₀ + uℓ.1.1)) uℓ.2 r)
      ((fderiv ℝ (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klBallSup (simplexNormalize pℓ.1) pℓ.2 r)
        (p₀, ℓ₀)).comp
        ((zeroSumSubspace ι).subtypeL.prodMap (ContinuousLinearMap.id ℝ (ι → ℝ))))
      ((0 : zeroSumSubspace ι), ℓ₀) :=
    hder0.comp ((0 : zeroSumSubspace ι), ℓ₀) hι_deriv
  refine hcomp.congr_of_eventuallyEq ?_
  have hpos_ev : ∀ᶠ u : zeroSumSubspace ι in 𝓝 0, ∀ i, 0 ≤ p₀ i + u.1 i :=
    eventually_all.mpr fun i ↦
      (continuousAt_const.eventually_lt
        (Continuous.continuousAt (continuous_const.add
          ((continuous_apply i).comp continuous_subtype_val)))
        (by simpa using hp₀_pos i)).mono fun _ h ↦ h.le
  filter_upwards [continuous_fst.continuousAt.eventually hpos_ev] with uℓ hnn
  have hprob : IsProbDist (p₀ + uℓ.1.1) := ⟨hnn, by
    simp [Finset.sum_add_distrib, hp₀.sum_eq_one, mem_zeroSumSubspace_iff.mp uℓ.1.2]⟩
  rw [simplexNormalize_of_isProbDist hprob]

end ImplicitSmoothness

/-! ### 3. Envelope Differential Formula and Joint Continuity Across Constant Losses -/

section EnvelopeAndJointContinuity

variable {ι : Type*} [Fintype ι]

/-- Explicit envelope Fréchet derivative of `p' ↦ klBallSup (simplexNormalize p') ℓ r` at an
interior probability distribution `p ∈ Δ_ι^∘`:
`u ↦ -Z * ∑ i, (log (α⋆ - ℓ i) - ∑ j, p j * log (α⋆ - ℓ j)) * u i` when `ℓ` is nonconstant
and `0 < r`, and `0` otherwise. -/
@[expose] noncomputable def klBallSupFDeriv (p ℓ : ι → ℝ) (r : ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  let _ := Classical.propDecidable (Nonempty ι ∧ IsProbDist p ∧ (∀ i, 0 < p i) ∧ 0 < r ∧
    ∃ i j, ℓ i ≠ ℓ j)
  if _h : Nonempty ι ∧ IsProbDist p ∧ (∀ i, 0 < p i) ∧ 0 < r ∧ ∃ i j, ℓ i ≠ ℓ j then
    let α := klDualOptAlpha p ℓ r
    let Z := Real.exp (-r) * Real.exp (∑ i, p i * Real.log (α - ℓ i))
    (-Z) • ∑ i : ι, (Real.log (α - ℓ i) - ∑ j, p j * Real.log (α - ℓ j)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
  else 0

/-- Unfolding formula for `PaperLib.Optimization.KLDuality.klBallSupFDeriv`. -/
lemma klBallSupFDeriv_def (p ℓ : ι → ℝ) (r : ℝ) :
    klBallSupFDeriv p ℓ r =
      let _ := Classical.propDecidable (Nonempty ι ∧ IsProbDist p ∧ (∀ i, 0 < p i) ∧ 0 < r ∧
        ∃ i j, ℓ i ≠ ℓ j)
      if _h : Nonempty ι ∧ IsProbDist p ∧ (∀ i, 0 < p i) ∧ 0 < r ∧ ∃ i j, ℓ i ≠ ℓ j then
        let α := klDualOptAlpha p ℓ r
        let Z := Real.exp (-r) * Real.exp (∑ i, p i * Real.log (α - ℓ i))
        (-Z) • ∑ i : ι, (Real.log (α - ℓ i) - ∑ j, p j * Real.log (α - ℓ j)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
      else 0 := rfl

lemma klBallSupFDeriv_of_const (p : ι → ℝ) (c r : ℝ) :
    klBallSupFDeriv p (fun _ ↦ c) r = 0 := by
  rw [klBallSupFDeriv_def]
  exact dite_eq_right fun ⟨_, _, _, _, i, j, hij⟩ ↦ absurd rfl hij

lemma klBallSupFDeriv_apply_of_nonconst {p ℓ : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {r : ℝ} (hr : 0 < r) (hℓ : ∃ i j, ℓ i ≠ ℓ j) (u : ι → ℝ) :
    klBallSupFDeriv p ℓ r u =
      -(Real.exp (-r) * Real.exp (∑ i, p i * Real.log (klDualOptAlpha p ℓ r - ℓ i))) *
        ∑ i, (Real.log (klDualOptAlpha p ℓ r - ℓ i) -
          ∑ j, p j * Real.log (klDualOptAlpha p ℓ r - ℓ j)) * u i := by
  have hne : Nonempty ι := ⟨hℓ.choose⟩
  rw [klBallSupFDeriv_def, dite_eq_left ⟨hne, hp, hp_pos, hr, hℓ⟩]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, neg_mul]

/-- Explicit Fréchet differentiability of `p' ↦ klBallSup (simplexNormalize p') ℓ r` at every
interior probability distribution `p` (`IsProbDist p`, `∀ i, 0 < p i`), for every `0 < r` and
every loss vector `ℓ` (both nonconstant and constant). -/
theorem hasFDerivAt_klBallSup_simplexNormalize {p ℓ : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {r : ℝ} (hr : 0 < r) :
    HasFDerivAt (fun p' : ι → ℝ ↦ klBallSup (simplexNormalize p') ℓ r)
      (klBallSupFDeriv p ℓ r) p := by
  by_cases hℓ : ∃ i j, ℓ i ≠ ℓ j
  · have hne : Nonempty ι := ⟨hℓ.choose⟩
    obtain ⟨W, hW_open, huW, hW_prop, hα_smooth⟩ :=
      exists_isOpen_contDiffOn_klDualOptAlpha hp_pos hr hℓ
    let αFun : (ι → ℝ) → ℝ := fun p' ↦ klDualOptAlpha p' ℓ r
    have hα_deriv : HasFDerivAt αFun (fderiv ℝ αFun p) p := by
      have hsub := (hα_smooth.contDiffAt (hW_open.mem_nhds huW)).hasStrictFDerivAt_fderiv (by simp)
      have harg : HasFDerivAt (fun p' : ι → ℝ ↦ (p', ℓ))
          ((ContinuousLinearMap.id ℝ (ι → ℝ)).prod 0) p :=
        (hasFDerivAt_id p).prodMk (hasFDerivAt_const ℓ p)
      exact (hsub.hasFDerivAt.comp p harg).differentiableAt.hasFDerivAt
    let Dα := fderiv ℝ αFun p
    let α₀ := klDualOptAlpha p ℓ r
    obtain ⟨hα₀_lt, hα₀_deriv⟩ := klDualOptAlpha_spec_of_isProbDist hp hp_pos hr hℓ
    let Dπ := ContinuousLinearMap.id ℝ (ι → ℝ) - (sumProjCLM : (ι → ℝ) →L[ℝ] ℝ).smulRight p
    have hπ : HasFDerivAt simplexNormalize Dπ p :=
      (hasStrictFDerivAt_simplexNormalize hp).hasFDerivAt
    have hlog_deriv : ∀ i, HasFDerivAt (fun p' ↦ Real.log (αFun p' - ℓ i))
        ((α₀ - ℓ i)⁻¹ • Dα) p := fun i ↦
      (hα_deriv.sub_const (ℓ i)).log (sub_pos.mpr (hα₀_lt i)).ne'
    have hterm_deriv : ∀ i ∈ (Finset.univ : Finset ι),
        HasFDerivAt (fun p' ↦ simplexNormalize p' i * Real.log (αFun p' - ℓ i))
          (Real.log (α₀ - ℓ i) • ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : ι ↦ ℝ) i).comp Dπ) +
            p i • ((α₀ - ℓ i)⁻¹ • Dα)) p := fun i _ ↦ by
      have hpi : HasFDerivAt (fun p' ↦ simplexNormalize p' i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp Dπ) p :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp p hπ
      have hmul := hpi.mul (hlog_deriv i)
      convert hmul using 1
      simp only [simplexNormalize_of_isProbDist hp, αFun, α₀]
      rw [add_comm]
    have hsum_deriv := HasFDerivAt.fun_sum hterm_deriv
    have hexp_deriv := (hsum_deriv.exp).const_mul (Real.exp (-r))
    have hobj_deriv := hα_deriv.sub hexp_deriv
    have hev : (fun p' : ι → ℝ ↦ klBallSup (simplexNormalize p') ℓ r) =ᶠ[𝓝 p]
        fun p' ↦ klDualObj (simplexNormalize p') ℓ r (αFun p') := by
      have hp_nhds : ∀ᶠ p' in 𝓝 p, (p', ℓ) ∈ W :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually (hW_open.mem_nhds huW)
      filter_upwards [hp_nhds] with p' hp'
      obtain ⟨hp'_pos_raw, -, hℓ'_raw⟩ := hW_prop (p', ℓ) hp'
      have hp'_pos : ∀ i, 0 < p' i := hp'_pos_raw
      have hℓ' : ∃ i j, ℓ i ≠ ℓ j := hℓ'_raw
      have hprob' := isProbDist_simplexNormalize (fun i ↦ (hp'_pos i).le)
        (Finset.sum_pos (fun i _ ↦ hp'_pos i) Finset.univ_nonempty)
      have hkl := klBallSup_eq_klDualObj_optAlpha hprob' (simplexNormalize_pos hp'_pos) hr hℓ'
      rw [klDualOptAlpha_simplexNormalize hp'_pos hr hℓ'] at hkl
      exact hkl
    refine (hobj_deriv.congr_of_eventuallyEq hev).congr_fderiv ?_
    ext u
    let Z := Real.exp (-r) * Real.exp (∑ i, p i * Real.log (α₀ - ℓ i))
    have hDα_cancel : (1 - Z * ∑ i, p i / (α₀ - ℓ i)) * Dα u = 0 := by
      rw [← klDualDeriv_def p ℓ r α₀, hα₀_deriv, zero_mul]
    have hsum_exp : ∑ i, (Real.log (α₀ - ℓ i) * (u i - (∑ j, u j) * p i) +
        p i * ((α₀ - ℓ i)⁻¹ * Dα u)) =
        (∑ i, (Real.log (α₀ - ℓ i) - ∑ j, p j * Real.log (α₀ - ℓ j)) * u i) +
          (∑ i, p i / (α₀ - ℓ i)) * Dα u := by
      have hpart1 : ∑ i, Real.log (α₀ - ℓ i) * (u i - (∑ j, u j) * p i) =
          ∑ i, (Real.log (α₀ - ℓ i) - ∑ j, p j * Real.log (α₀ - ℓ j)) * u i := by
        simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
        congr 1
        calc ∑ i, Real.log (α₀ - ℓ i) * ((∑ j, u j) * p i)
            = (∑ j, u j) * ∑ i, p i * Real.log (α₀ - ℓ i) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (∑ i, p i * Real.log (α₀ - ℓ i)) * ∑ j, u j := mul_comm _ _
          _ = ∑ j, (∑ i, p i * Real.log (α₀ - ℓ i)) * u j := Finset.mul_sum _ _ _
      have hpart2 : ∑ i, p i * ((α₀ - ℓ i)⁻¹ * Dα u) = (∑ i, p i / (α₀ - ℓ i)) * Dα u := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by simp [div_eq_mul_inv]; ring
      rw [Finset.sum_add_distrib, hpart1, hpart2]
    have hgoal_alg : Dα u - Z * ∑ i, (Real.log (α₀ - ℓ i) * (u i - (∑ j, u j) * p i) +
        p i * ((α₀ - ℓ i)⁻¹ * Dα u)) =
      -Z * ∑ i, (Real.log (α₀ - ℓ i) - ∑ j, p j * Real.log (α₀ - ℓ j)) * u i := by
      rw [hsum_exp]; linear_combination hDα_cancel
    rw [klBallSupFDeriv_apply_of_nonconst hp hp_pos hr hℓ]
    simp only [sub_apply, smul_apply, sum_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      simplexNormalize_of_isProbDist hp, smul_eq_mul, sumProjCLM_apply, Pi.sub_apply,
      Pi.smul_apply, Dπ]
    rw [← mul_assoc (Real.exp (-r))]
    exact hgoal_alg
  · push Not at hℓ
    have hconst : ∃ c, ℓ = fun _ ↦ c := by
      rcases hp.nonempty with ⟨i₀⟩
      exact ⟨ℓ i₀, funext fun i ↦ hℓ i i₀⟩
    obtain ⟨c, rfl⟩ := hconst
    rw [klBallSupFDeriv_of_const]
    have hev : (fun p' : ι → ℝ ↦ klBallSup (simplexNormalize p') (fun _ ↦ c) r) =ᶠ[𝓝 p]
        fun _ ↦ c := by
      have hp_nhds : ∀ᶠ p' : ι → ℝ in 𝓝 p, ∀ i, 0 < p' i :=
        eventually_all.mpr fun i ↦ continuousAt_const.eventually_lt
          (Continuous.continuousAt (continuous_apply i)) (hp_pos i)
      filter_upwards [hp_nhds] with p' hp'_pos
      have : Nonempty ι := hp.nonempty
      have hprob' := isProbDist_simplexNormalize (fun i ↦ (hp'_pos i).le)
        (Finset.sum_pos (fun i _ ↦ hp'_pos i) Finset.univ_nonempty)
      exact klBallSup_const hprob' c hr.le
    exact (hasFDerivAt_const c p).congr_of_eventuallyEq hev

/-- Exact formula for `fderiv ℝ (fun p' ↦ klBallSup (simplexNormalize p') ℓ r) p` on the open
simplex `{p | IsProbDist p ∧ ∀ i, 0 < p i}`. -/
theorem fderiv_klBallSup_simplexNormalize_eq {p ℓ : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (fun p' : ι → ℝ ↦ klBallSup (simplexNormalize p') ℓ r) p = klBallSupFDeriv p ℓ r :=
  (hasFDerivAt_klBallSup_simplexNormalize hp hp_pos hr).fderiv

/-- Fréchet differentiability of the unmodified `p' ↦ klBallSup p' ℓ r` within
`{p' | IsProbDist p'}` at every interior probability distribution `p`. -/
theorem hasFDerivWithinAt_klBallSup_simplex {p ℓ : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {r : ℝ} (hr : 0 < r) :
    HasFDerivWithinAt (fun p' : ι → ℝ ↦ klBallSup p' ℓ r)
      (klBallSupFDeriv p ℓ r) {p' : ι → ℝ | IsProbDist p'} p := by
  refine ((hasFDerivAt_klBallSup_simplexNormalize hp hp_pos hr).hasFDerivWithinAt).congr ?_ ?_
  · intro p' hp'; simp [simplexNormalize_of_isProbDist hp']
  · simp [simplexNormalize_of_isProbDist hp]

/-- Translation invariance of `klBallSupFDeriv` under adding a constant to `ℓ`. -/
theorem klBallSupFDeriv_add_const {p ℓ : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i)
    {r : ℝ} (hr : 0 < r) (c : ℝ) :
    klBallSupFDeriv p (fun i ↦ ℓ i + c) r = klBallSupFDeriv p ℓ r := by
  by_cases hℓ : ∃ i j, ℓ i ≠ ℓ j
  · have hℓc : ∃ i j, ℓ i + c ≠ ℓ j + c :=
      let ⟨i, j, hij⟩ := hℓ; ⟨i, j, fun h ↦ hij (by linarith)⟩
    ext u
    rw [klBallSupFDeriv_apply_of_nonconst hp hp_pos hr hℓc,
      klBallSupFDeriv_apply_of_nonconst hp hp_pos hr hℓ,
      klDualOptAlpha_add_const hp_pos hr hℓ c]
    simp only [add_sub_add_right_eq_sub]
  · push Not at hℓ
    rcases hp.nonempty with ⟨i₀⟩
    have h1 : (fun i ↦ ℓ i + c) = fun _ ↦ ℓ i₀ + c := funext fun i ↦ by rw [hℓ i i₀]
    have h2 : ℓ = fun _ ↦ ℓ i₀ := funext fun i ↦ hℓ i i₀
    rw [h1, klBallSupFDeriv_of_const, h2, klBallSupFDeriv_of_const]

/-- Positive scaling homogeneity of `klBallSupFDeriv` for `0 ≤ b`. -/
theorem klBallSupFDeriv_smul_pos {p ℓ : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i)
    {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    klBallSupFDeriv p (b • ℓ) r = b • klBallSupFDeriv p ℓ r := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [zero_smul, zero_smul]; exact klBallSupFDeriv_of_const p 0 r
  · by_cases hℓ : ∃ i j, ℓ i ≠ ℓ j
    · have hℓb : ∃ i j, (b • ℓ) i ≠ (b • ℓ) j :=
        let ⟨i, j, hij⟩ := hℓ; ⟨i, j, fun h ↦ hij (mul_left_cancel₀ hb_pos.ne' (by simpa using h))⟩
      ext u
      rw [smul_apply, smul_eq_mul,
        klBallSupFDeriv_apply_of_nonconst hp hp_pos hr hℓb,
        klBallSupFDeriv_apply_of_nonconst hp hp_pos hr hℓ,
        klDualOptAlpha_smul_pos hp_pos hr hℓ hb_pos]
      have hα_lt := (klDualOptAlpha_spec hp_pos hr hℓ).1
      have hlog_sub : ∀ i, Real.log (b * klDualOptAlpha p ℓ r - (b • ℓ) i) =
          Real.log b + Real.log (klDualOptAlpha p ℓ r - ℓ i) := fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
        exact Real.log_mul hb_pos.ne' (sub_pos.mpr (hα_lt i)).ne'
      simp_rw [hlog_sub, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one,
        one_mul, Real.exp_add, Real.exp_log hb_pos]
      have hcancel : ∀ i, (Real.log b + Real.log (klDualOptAlpha p ℓ r - ℓ i) -
          (Real.log b + ∑ j, p j * Real.log (klDualOptAlpha p ℓ r - ℓ j))) =
          Real.log (klDualOptAlpha p ℓ r - ℓ i) -
            ∑ j, p j * Real.log (klDualOptAlpha p ℓ r - ℓ j) := fun i ↦ by ring
      simp_rw [hcancel]; ring
    · push Not at hℓ
      rcases hp.nonempty with ⟨i₀⟩
      have h1 : b • ℓ = fun _ ↦ b * ℓ i₀ := funext fun i ↦ by simp [hℓ i i₀]
      have h2 : ℓ = fun _ ↦ ℓ i₀ := funext fun i ↦ hℓ i i₀
      rw [h1, klBallSupFDeriv_of_const, h2, klBallSupFDeriv_of_const, smul_zero]

end EnvelopeAndJointContinuity

/-- Compact normalized loss sphere `{v : ι → ℝ | (∀ i, v i ∈ [0, 1]) ∧ min v = 0 ∧ max v = 1}`.
-/
@[expose] def normalizedLosses (ι : Type*) [Fintype ι] [Nonempty ι] : Set (ι → ℝ) :=
  {v : ι → ℝ | (∀ i, v i ∈ Set.Icc 0 1) ∧
    Finset.univ.inf' Finset.univ_nonempty v = 0 ∧
    Finset.univ.sup' Finset.univ_nonempty v = 1}

/-- Unfolding formula for `PaperLib.Optimization.KLDuality.normalizedLosses`. -/
lemma normalizedLosses_def (ι : Type*) [Fintype ι] [Nonempty ι] :
    normalizedLosses ι =
      {v : ι → ℝ | (∀ i, v i ∈ Set.Icc 0 1) ∧
        Finset.univ.inf' Finset.univ_nonempty v = 0 ∧
        Finset.univ.sup' Finset.univ_nonempty v = 1} := rfl

section EnvelopeAndJointContinuity

private lemma continuous_finset_inf' {ι X : Type*} [TopologicalSpace X]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    ∀ {s : Finset ι} (hs : s.Nonempty), Continuous fun x ↦ s.inf' hs (fun i ↦ f i x) := by
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a
  | cons a s' ha hs' ih =>
      refine ((hf a).min ih).congr fun x ↦ ?_
      exact (Finset.inf'_cons (H := hs') (f := fun i ↦ f i x)).symm

private lemma continuous_finset_sup' {ι X : Type*} [TopologicalSpace X]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    ∀ {s : Finset ι} (hs : s.Nonempty), Continuous fun x ↦ s.sup' hs (fun i ↦ f i x) := by
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a
  | cons a s' ha hs' ih =>
      refine ((hf a).max ih).congr fun x ↦ ?_
      exact (Finset.sup'_cons (H := hs') (f := fun i ↦ f i x)).symm

variable {ι : Type*} [Fintype ι]

/-- Compactness of `PaperLib.Optimization.KLDuality.normalizedLosses`. -/
theorem isCompact_normalizedLosses [Nonempty ι] : IsCompact (normalizedLosses ι) := by
  have hbox : IsCompact {v : ι → ℝ | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} := by
    rw [show {v : ι → ℝ | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} = Set.pi Set.univ fun _ : ι ↦ Set.Icc 0 1
      by ext v; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont_inf : Continuous (fun v : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty v) :=
    continuous_finset_inf' (fun i ↦ continuous_apply i) Finset.univ_nonempty
  have hcont_sup : Continuous (fun v : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty v) :=
    continuous_finset_sup' (fun i ↦ continuous_apply i) Finset.univ_nonempty
  have hclosed : IsClosed {v : ι → ℝ |
      Finset.univ.inf' Finset.univ_nonempty v = 0 ∧
      Finset.univ.sup' Finset.univ_nonempty v = 1} :=
    (isClosed_eq hcont_inf continuous_const).inter (isClosed_eq hcont_sup continuous_const)
  exact hbox.inter_right hclosed

private lemma continuousOn_klBallSupFDeriv_nonconst {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun pℓ : (ι → ℝ) × (ι → ℝ) ↦ klBallSupFDeriv pℓ.1 pℓ.2 r)
      {pℓ : (ι → ℝ) × (ι → ℝ) |
        IsProbDist pℓ.1 ∧ (∀ i, 0 < pℓ.1 i) ∧ ∃ i j, pℓ.2 i ≠ pℓ.2 j} := by
  rintro ⟨p₀, ℓ₀⟩ ⟨hp₀, hp₀_pos, hℓ₀⟩
  obtain ⟨W, hW_open, huW, hsmooth⟩ := exists_isOpen_contDiffOn_klBallSup hp₀_pos hr hℓ₀
  have hcont_fderiv := (hsmooth.continuousOn_fderiv_of_isOpen hW_open (by simp)).continuousAt
    (hW_open.mem_nhds huW)
  let proj₁ : (ι → ℝ) →L[ℝ] ((ι → ℝ) × (ι → ℝ)) :=
    ContinuousLinearMap.inl ℝ (ι → ℝ) (ι → ℝ)
  have hcont_part : ContinuousAt
      (fun pℓ ↦ (fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦
        klBallSup (simplexNormalize z.1) z.2 r) pℓ).comp proj₁) (p₀, ℓ₀) :=
    ((ContinuousLinearMap.compL ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ)) ℝ).flip
      proj₁).continuous.continuousAt.comp hcont_fderiv
  have hev : ∀ᶠ pℓ in 𝓝[{pℓ : (ι → ℝ) × (ι → ℝ) |
      IsProbDist pℓ.1 ∧ (∀ i, 0 < pℓ.1 i) ∧ ∃ i j, pℓ.2 i ≠ pℓ.2 j}] (p₀, ℓ₀),
      klBallSupFDeriv pℓ.1 pℓ.2 r =
        (fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦
          klBallSup (simplexNormalize z.1) z.2 r) pℓ).comp proj₁ := by
    filter_upwards [nhdsWithin_le_nhds (hW_open.mem_nhds huW), self_mem_nhdsWithin] with
      pℓ hpℓW ⟨hp, hp_pos, hℓ⟩
    have hdiff_z := (hsmooth.contDiffAt (hW_open.mem_nhds hpℓW)).differentiableAt (by simp)
    have hpart : HasFDerivAt (fun p' ↦ klBallSup (simplexNormalize p') pℓ.2 r)
        ((fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦
          klBallSup (simplexNormalize z.1) z.2 r) pℓ).comp proj₁) pℓ.1 := by
      have harg : HasFDerivAt (fun p' : ι → ℝ ↦ (p', pℓ.2)) proj₁ pℓ.1 := by
        refine ((hasFDerivAt_id pℓ.1).prodMk (hasFDerivAt_const pℓ.2 pℓ.1)).congr_fderiv ?_
        ext u <;> simp [proj₁]
      exact hdiff_z.hasFDerivAt.comp pℓ.1 harg
    exact (hpart.unique (hasFDerivAt_klBallSup_simplexNormalize hp hp_pos hr)).symm
  exact (hcont_part.continuousWithinAt).congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin ⟨hp₀, hp₀_pos, hℓ₀⟩)

/-- **Joint continuity of the value derivative across constant-loss degeneracies**: for any
topological space $X$, continuous loss $\ell : X \to \mathbb{R}^\iota$, and $r > 0$,
$(x, p) \mapsto D_{p'}\bigl(p' \mapsto \mathrm{klBallSup}(\pi(p'), \ell(x), r)\bigr)(p)$ is
jointly continuous on $X \times \{p \in \Delta_\iota : \forall i, 0 < p_i\}$, including at points
$x_0$ where $\ell(x_0)$ becomes constant. -/
theorem continuousOn_fderiv_klBallSup_simplexNormalize {X : Type*} [TopologicalSpace X]
    {ℓ : X → ι → ℝ} (hℓ : Continuous ℓ) {r : ℝ} (hr : 0 < r) :
    ContinuousOn
      (fun xp : X × (ι → ℝ) ↦
        fderiv ℝ (fun p' : ι → ℝ ↦ klBallSup (simplexNormalize p') (ℓ xp.1) r) xp.2)
      (Set.univ ×ˢ {p : ι → ℝ | IsProbDist p ∧ ∀ i, 0 < p i}) := by
  have hcongr : ContinuousOn (fun xp : X × (ι → ℝ) ↦ klBallSupFDeriv xp.2 (ℓ xp.1) r)
      (Set.univ ×ˢ {p : ι → ℝ | IsProbDist p ∧ ∀ i, 0 < p i}) := by
    rintro ⟨x₀, p₀⟩ ⟨-, hp₀, hp₀_pos⟩
    by_cases hnonconst : ∃ i j, ℓ x₀ i ≠ ℓ x₀ j
    · obtain ⟨i₀, j₀, hij₀⟩ := hnonconst
      have hcont_map : ContinuousAt (fun xp : X × (ι → ℝ) ↦ (xp.2, ℓ xp.1)) (x₀, p₀) :=
        continuous_snd.continuousAt.prodMk (hℓ.continuousAt.comp continuous_fst.continuousAt)
      have hev_nc : ∀ᶠ xp : X × (ι → ℝ) in
          𝓝[Set.univ ×ˢ {p : ι → ℝ | IsProbDist p ∧ ∀ i, 0 < p i}] (x₀, p₀),
          (xp.2, ℓ xp.1) ∈ {pℓ : (ι → ℝ) × (ι → ℝ) |
            IsProbDist pℓ.1 ∧ (∀ i, 0 < pℓ.1 i) ∧ ∃ i j, pℓ.2 i ≠ pℓ.2 j} := by
        have hne_x : ∀ᶠ x in 𝓝 x₀, ℓ x i₀ ≠ ℓ x j₀ :=
          (((Continuous.continuousAt ((continuous_apply i₀).comp hℓ)).sub
            (Continuous.continuousAt ((continuous_apply j₀).comp hℓ))).eventually_ne
            (sub_ne_zero.mpr hij₀)).mono fun _ h ↦ sub_ne_zero.mp h
        filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually hne_x),
          self_mem_nhdsWithin] with xp hne hmem
        exact ⟨hmem.2.1, hmem.2.2, i₀, j₀, hne⟩
      exact (continuousOn_klBallSupFDeriv_nonconst hr (p₀, ℓ x₀)
        ⟨hp₀, hp₀_pos, i₀, j₀, hij₀⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hcont_map.continuousWithinAt, hev_nc⟩)
    · have : Nonempty ι := hp₀.nonempty
      push Not at hnonconst
      have hconst_val : klBallSupFDeriv p₀ (ℓ x₀) r = 0 := by
        rw [show ℓ x₀ = fun _ ↦ ℓ x₀ (Classical.arbitrary ι) from
          funext fun i ↦ hnonconst i _, klBallSupFDeriv_of_const]
      rw [ContinuousWithinAt, hconst_val, Metric.tendsto_nhds]
      intro ε hε
      by_cases hnt : Nontrivial ι
      · let Kp : Set (ι → ℝ) := {p : ι → ℝ | IsProbDist p ∧ ∀ i, p₀ i / 2 ≤ p i}
        have hKp_comp : IsCompact Kp := by
          have hprob_comp : IsCompact {p : ι → ℝ | IsProbDist p} := by
            rw [show {p : ι → ℝ | IsProbDist p} =
                Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) from by
              ext p; exact isProbDist_iff_mem_stdSimplex]
            exact isCompact_range
              (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous
          have hclosed : IsClosed {p : ι → ℝ | ∀ i, p₀ i / 2 ≤ p i} := by
            rw [Set.ofPred_forall]
            exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
          exact hprob_comp.of_isClosed_subset (hprob_comp.isClosed.inter hclosed) fun _ h ↦ h.1
        have hKp_sub : ∀ p ∈ Kp, IsProbDist p ∧ ∀ i, 0 < p i := fun p ⟨hp, hle⟩ ↦
          ⟨hp, fun i ↦ lt_of_lt_of_le (half_pos (hp₀_pos i)) (hle i)⟩
        have hcont_norm : ContinuousOn
            (fun pv : (ι → ℝ) × (ι → ℝ) ↦ ‖klBallSupFDeriv pv.1 pv.2 r‖)
            (Kp ×ˢ normalizedLosses ι) := by
          refine continuous_norm.comp_continuousOn
            ((continuousOn_klBallSupFDeriv_nonconst hr).mono ?_)
          rintro ⟨p, v⟩ ⟨hpK, hv⟩
          obtain ⟨hp, hp_pos⟩ := hKp_sub p hpK
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
          obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
          refine ⟨hp, hp_pos, i₀, j₀, ?_⟩
          dsimp only
          rw [← hi₀, ← hj₀, hv.2.1, hv.2.2]
          exact zero_ne_one
        have hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Kp, ∀ v ∈ normalizedLosses ι,
            ‖klBallSupFDeriv p v r‖ ≤ C := by
          have hcomp_img := (hKp_comp.prod isCompact_normalizedLosses).image_of_continuousOn
            hcont_norm
          rcases Set.eq_empty_or_nonempty ((fun pv : (ι → ℝ) × (ι → ℝ) ↦
              ‖klBallSupFDeriv pv.1 pv.2 r‖) '' (Kp ×ˢ normalizedLosses ι)) with hemp | _
          · refine ⟨1, zero_le_one, fun p hpK v hv ↦ ?_⟩
            have hmem : ‖klBallSupFDeriv p v r‖ ∈
                (fun pv : (ι → ℝ) × (ι → ℝ) ↦ ‖klBallSupFDeriv pv.1 pv.2 r‖) ''
                  (Kp ×ˢ normalizedLosses ι) := ⟨(p, v), ⟨hpK, hv⟩, rfl⟩
            rw [hemp] at hmem
            exact False.elim hmem
          · obtain ⟨C, hC_le⟩ := hcomp_img.bddAbove
            exact ⟨max C 0, le_max_right C 0, fun p hpK v hv ↦
              (hC_le ⟨(p, v), ⟨hpK, hv⟩, rfl⟩).trans (le_max_left C 0)⟩
        obtain ⟨C, hC0, hC_bound⟩ := hbdd
        let b : X → ℝ := fun x ↦
          Finset.univ.sup' Finset.univ_nonempty (ℓ x) -
          Finset.univ.inf' Finset.univ_nonempty (ℓ x)
        have hb_cont : Continuous b :=
          (continuous_finset_sup' (fun i ↦ (continuous_apply i).comp hℓ) Finset.univ_nonempty).sub
            (continuous_finset_inf' (fun i ↦ (continuous_apply i).comp hℓ) Finset.univ_nonempty)
        have hb_zero : b x₀ = 0 := by
          have h1 : Finset.univ.sup' Finset.univ_nonempty (ℓ x₀) = ℓ x₀ (Classical.arbitrary ι) :=
            le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hnonconst i _).le)
              (Finset.le_sup' (ℓ x₀) (Finset.mem_univ _))
          have h2 : Finset.univ.inf' Finset.univ_nonempty (ℓ x₀) = ℓ x₀ (Classical.arbitrary ι) :=
            le_antisymm (Finset.inf'_le (ℓ x₀) (Finset.mem_univ _))
              (Finset.le_inf' _ _ fun i _ ↦ (hnonconst i _).ge)
          simp [b, h1, h2]
        have hb_ev : ∀ᶠ x in 𝓝 x₀, b x < ε / (C + 1) :=
          hb_cont.continuousAt.eventually_lt continuousAt_const
            (by rw [hb_zero]; positivity : b x₀ < ε / (C + 1))
        have hp_ev : ∀ᶠ p in 𝓝 p₀, ∀ i, p₀ i / 2 ≤ p i :=
          eventually_all.mpr fun i ↦
            (continuousAt_const.eventually_lt (Continuous.continuousAt (continuous_apply i))
              (by linarith [hp₀_pos i] : p₀ i / 2 < p₀ i)).mono fun _ h ↦ h.le
        filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually hb_ev),
          nhdsWithin_le_nhds (continuous_snd.continuousAt.eventually hp_ev),
          self_mem_nhdsWithin] with xp hbx hpK hmem
        have hp : IsProbDist xp.2 := hmem.2.1
        have hp_pos : ∀ i, 0 < xp.2 i := hmem.2.2
        rw [dist_zero_right]
        by_cases hx_nc : ∃ i j, ℓ xp.1 i ≠ ℓ xp.1 j
        · let m := Finset.univ.inf' Finset.univ_nonempty (ℓ xp.1)
          have hbm_pos : 0 < b xp.1 := by
            obtain ⟨i₁, i₂, hij⟩ := hx_nc
            rcases lt_or_gt_of_ne hij with hlt | hlt
            · exact sub_pos.mpr ((Finset.inf'_le (ℓ xp.1) (Finset.mem_univ i₁)).trans_lt
                (hlt.trans_le (Finset.le_sup' (ℓ xp.1) (Finset.mem_univ i₂))))
            · exact sub_pos.mpr ((Finset.inf'_le (ℓ xp.1) (Finset.mem_univ i₂)).trans_lt
                (hlt.trans_le (Finset.le_sup' (ℓ xp.1) (Finset.mem_univ i₁))))
          let v : ι → ℝ := fun i ↦ (ℓ xp.1 i - m) / b xp.1
          have hv_mem : v ∈ normalizedLosses ι := by
            refine ⟨fun i ↦ ⟨div_nonneg (sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i)))
              hbm_pos.le, (div_le_one hbm_pos).mpr (by
                have hle := Finset.le_sup' (ℓ xp.1) (Finset.mem_univ i)
                dsimp [b, m]; linarith)⟩, ?_, ?_⟩
            · obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (ℓ xp.1)
              refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦
                div_nonneg (sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))) hbm_pos.le)
              calc Finset.univ.inf' Finset.univ_nonempty v ≤ v i_min :=
                    Finset.inf'_le v (Finset.mem_univ i_min)
                _ = 0 := by simp [v, m, ← hi_min]
            · obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (ℓ xp.1)
              refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (div_le_one hbm_pos).mpr (by
                have hle := Finset.le_sup' (ℓ xp.1) (Finset.mem_univ i)
                dsimp [b, m]; linarith)) ?_
              calc 1 = v i_max := by dsimp [v, b, m]; rw [← hi_max, div_self hbm_pos.ne']
                _ ≤ Finset.univ.sup' Finset.univ_nonempty v :=
                    Finset.le_sup' v (Finset.mem_univ i_max)
          have hℓ_eq : ℓ xp.1 = fun i ↦ (b xp.1 • v) i + m := by
            ext i; simp only [Pi.smul_apply, smul_eq_mul, v]
            rw [mul_div_cancel₀ _ hbm_pos.ne']; ring
          have hf_eq : klBallSupFDeriv xp.2 (ℓ xp.1) r = b xp.1 • klBallSupFDeriv xp.2 v r := by
            rw [hℓ_eq, klBallSupFDeriv_add_const hp hp_pos hr,
              klBallSupFDeriv_smul_pos hp hp_pos hr hbm_pos.le]
          rw [hf_eq, norm_smul, Real.norm_of_nonneg hbm_pos.le]
          have hCv := hC_bound xp.2 ⟨hp, hpK⟩ v hv_mem
          calc b xp.1 * ‖klBallSupFDeriv xp.2 v r‖
              ≤ b xp.1 * C := mul_le_mul_of_nonneg_left hCv hbm_pos.le
            _ ≤ b xp.1 * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hbm_pos.le
            _ < (ε / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_right hbx (by positivity)
            _ = ε := by field_simp
        · push Not at hx_nc
          rw [show ℓ xp.1 = fun _ ↦ ℓ xp.1 (Classical.arbitrary ι) from
            funext fun i ↦ hx_nc i _, klBallSupFDeriv_of_const, norm_zero]
          exact hε
      · rw [not_nontrivial_iff_subsingleton] at hnt
        filter_upwards [self_mem_nhdsWithin] with xp _
        rw [show ℓ xp.1 = fun _ ↦ ℓ xp.1 (Classical.arbitrary ι) from
          funext fun i ↦ congrArg (ℓ xp.1) (Subsingleton.elim i _),
          klBallSupFDeriv_of_const, dist_self]
        exact hε
  refine hcongr.congr fun xp hxp ↦ ?_
  exact fderiv_klBallSup_simplexNormalize_eq hxp.2.1 hxp.2.2 hr

/-- Joint continuity of the intrinsic simplex tangent derivative
`(x, p) ↦ fderiv ℝ (fun u : zeroSumSubspace ι ↦ klBallSup (p + u) (ℓ x) r) 0` on
`X × {p | IsProbDist p ∧ ∀ i, 0 < p i}`. -/
theorem continuousOn_fderiv_klBallSup_tangent {X : Type*} [TopologicalSpace X]
    {ℓ : X → ι → ℝ} (hℓ : Continuous ℓ) {r : ℝ} (hr : 0 < r) :
    ContinuousOn
      (fun xp : X × (ι → ℝ) ↦
        fderiv ℝ (fun u : zeroSumSubspace ι ↦ klBallSup (xp.2 + u.1) (ℓ xp.1) r) 0)
      (Set.univ ×ˢ {p : ι → ℝ | IsProbDist p ∧ ∀ i, 0 < p i}) := by
  let compCLM : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] (zeroSumSubspace ι →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (zeroSumSubspace ι) (ι → ℝ) ℝ).flip (zeroSumSubspace ι).subtypeL
  have hcont := compCLM.continuous.comp_continuousOn
    (continuousOn_fderiv_klBallSup_simplexNormalize hℓ hr)
  refine hcont.congr fun xp hxp ↦ ?_
  have hwithin : HasFDerivAt (fun u : zeroSumSubspace ι ↦ klBallSup (xp.2 + u.1) (ℓ xp.1) r)
      ((fderiv ℝ (fun p' ↦ klBallSup (simplexNormalize p') (ℓ xp.1) r) xp.2).comp
        (zeroSumSubspace ι).subtypeL) 0 := by
    let g : zeroSumSubspace ι → (ι → ℝ) := fun u ↦ xp.2 + u.1
    have hg0 : g 0 = xp.2 := by simp [g]
    have hder0' : HasFDerivAt (fun p' ↦ klBallSup (simplexNormalize p') (ℓ xp.1) r)
        (klBallSupFDeriv xp.2 (ℓ xp.1) r) (g 0) := by
      rw [hg0]
      exact hasFDerivAt_klBallSup_simplexNormalize hxp.2.1 hxp.2.2 hr
    have hder : HasFDerivAt (fun u ↦ klBallSup (simplexNormalize (xp.2 + u.1)) (ℓ xp.1) r)
        ((klBallSupFDeriv xp.2 (ℓ xp.1) r).comp (zeroSumSubspace ι).subtypeL) 0 :=
      hder0'.comp 0 ((zeroSumSubspace ι).subtypeL.hasFDerivAt.const_add xp.2)
    rw [← fderiv_klBallSup_simplexNormalize_eq hxp.2.1 hxp.2.2 hr] at hder
    have hev : (fun u : zeroSumSubspace ι ↦ klBallSup (xp.2 + u.1) (ℓ xp.1) r) =ᶠ[𝓝 0]
        fun u ↦ klBallSup (simplexNormalize (xp.2 + u.1)) (ℓ xp.1) r := by
      have hp_ev : ∀ᶠ u : zeroSumSubspace ι in 𝓝 0, ∀ i, 0 ≤ xp.2 i + u.1 i :=
        eventually_all.mpr fun i ↦
          (continuousAt_const.eventually_lt
            (Continuous.continuousAt (continuous_const.add
              ((continuous_apply i).comp continuous_subtype_val)))
            (by simpa using hxp.2.2 i)).mono fun _ h ↦ h.le
      filter_upwards [hp_ev] with u hnn
      have hprob : IsProbDist (xp.2 + u.1) := ⟨hnn, by
        simp [Finset.sum_add_distrib, hxp.2.1.sum_eq_one, mem_zeroSumSubspace_iff.mp u.2]⟩
      rw [simplexNormalize_of_isProbDist hprob]
    exact (hder.congr_of_eventuallyEq hev).congr_fderiv (by simp)
  exact hwithin.fderiv

end EnvelopeAndJointContinuity

/-! ### 4. Boundary Derivative Blowup Witness on `Fin 2` -/

section BoundaryBlowup

/-- On `Fin 2` with loss `ℓ₂ = (0, 1)`, the path `t ↦ klBallSup (binaryPrior (1 - t)) ℓ₂ r` is
differentiable at every `ε ∈ (0, 1)` with derivative
`Z(ε) * log (α⋆(ε) / (α⋆(ε) - 1))`. -/
theorem hasDerivAt_klBallSup_binaryPrior {r ε : ℝ} (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ℓ₂ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    let p := binaryPrior (1 - ε)
    let α := klDualOptAlpha p ℓ₂ r
    HasDerivAt (fun t ↦ klBallSup (binaryPrior (1 - t)) ℓ₂ r)
      ((Real.exp (-r) * Real.exp ((1 - ε) * Real.log α + ε * Real.log (α - 1))) *
        Real.log (α / (α - 1))) ε := by
  intro ℓ₂ p α
  have hp : IsProbDist p := isProbDist_binaryPrior (by linarith) (by linarith)
  have hp_pos : ∀ i : Fin 2, 0 < p i := fun i ↦ by
    fin_cases i <;> simp [p] <;> linarith
  have hℓ₂ : ∃ i j : Fin 2, ℓ₂ i ≠ ℓ₂ j := ⟨0, 1, by simp [ℓ₂]⟩
  have hα_gt := (klDualOptAlpha_spec hp_pos hr hℓ₂).1
  have hα1 : 1 < α := by simpa [ℓ₂] using hα_gt 1
  have hwithin := hasFDerivWithinAt_klBallSup_simplex (ℓ := ℓ₂) hp hp_pos hr
  let v : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else -1
  have hline : HasDerivWithinAt (fun t ↦ binaryPrior (1 - t)) v (Set.Ioo 0 1) ε := by
    have hfun : (fun t ↦ binaryPrior (1 - t)) = fun t ↦ binaryPrior 1 + t • v := by
      ext t i; fin_cases i
      · simp [v]; ring
      · simp [v]
    rw [hfun]
    have hd := (((hasDerivAt_id ε).smul_const v).const_add (binaryPrior 1)).hasDerivWithinAt
      (s := Set.Ioo 0 1)
    simpa using hd
  have hmaps : Set.MapsTo (fun t ↦ binaryPrior (1 - t)) (Set.Ioo 0 1)
      {q : Fin 2 → ℝ | IsProbDist q} := fun t ht ↦
    isProbDist_binaryPrior (by linarith [ht.2]) (by linarith [ht.1])
  have hcomp := (hwithin.comp_hasDerivWithinAt ε hline hmaps).hasDerivAt
    (isOpen_Ioo.mem_nhds ⟨hε0, hε1⟩)
  refine hcomp.congr_deriv ?_
  rw [klBallSupFDeriv_apply_of_nonconst hp hp_pos hr hℓ₂]
  have hv_sum : ∑ i : Fin 2, v i = 0 := by rw [Fin.sum_univ_two]; simp [v]
  have hsum1 : ∑ i : Fin 2, p i * Real.log (α - ℓ₂ i) =
      (1 - ε) * Real.log α + ε * Real.log (α - 1) := by
    rw [Fin.sum_univ_two]; simp [p, ℓ₂]
  have hsum2 : ∑ i : Fin 2, (Real.log (α - ℓ₂ i) - ∑ j, p j * Real.log (α - ℓ₂ j)) * v i =
      Real.log (α - 1) - Real.log α := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hv_sum, mul_zero, sub_zero]
    rw [Fin.sum_univ_two]; simp [ℓ₂, v]; ring
  rw [hsum2, hsum1, ← Real.log_div (by linarith) (by linarith)]
  have hneg : -(Real.log ((α - 1) / α)) = Real.log (α / (α - 1)) := by
    rw [← Real.log_inv, inv_div]
  rw [← hneg]; ring

/-- **Boundary derivative blowup on `Fin 2`**: as `p = (1 - ε, ε) → (1, 0)` along `ε → 0⁺`,
both the directional derivative of `p ↦ klBallSup p (fun i ↦ if i = 1 then 1 else 0) r` and
the operator norm `‖fderiv ℝ (fun p' ↦ klBallSup (simplexNormalize p') ℓ₂ r) (binaryPrior (1 - ε))‖`
diverge to `+∞`. -/
theorem tendsto_klBallSup_binaryPrior_deriv_atTop {r : ℝ} (hr : 0 < r) :
    let ℓ₂ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    Tendsto (fun ε : ℝ ↦ deriv (fun t ↦ klBallSup (binaryPrior (1 - t)) ℓ₂ r) ε)
      (𝓝[>] 0) atTop ∧
    Tendsto (fun ε : ℝ ↦ ‖fderiv ℝ (fun p' ↦ klBallSup (simplexNormalize p') ℓ₂ r)
      (binaryPrior (1 - ε))‖) (𝓝[>] 0) atTop := by
  intro ℓ₂
  have hℓ₂ : ∃ i j : Fin 2, ℓ₂ i ≠ ℓ₂ j := ⟨0, 1, by simp [ℓ₂]⟩
  let α_of : ℝ → ℝ := fun ε ↦ klDualOptAlpha (binaryPrior (1 - ε)) ℓ₂ r
  have hα_lim : Tendsto α_of (𝓝[>] 0) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let d := min δ 1
    have hd_pos : 0 < d := lt_min hδ zero_lt_one
    let f_at_1d : ℝ → ℝ := fun ε ↦ klDualDeriv (binaryPrior (1 - ε)) ℓ₂ r (1 + d)
    have hf_lim : Tendsto f_at_1d (𝓝 0) (𝓝 (1 - Real.exp (-r))) := by
      have hsum_log : Tendsto (fun ε : ℝ ↦
          ∑ i : Fin 2, binaryPrior (1 - ε) i * Real.log ((1 + d) - ℓ₂ i))
          (𝓝 0) (𝓝 (Real.log (1 + d))) := by
        have hterm : Tendsto (fun ε : ℝ ↦
            (1 - ε) * Real.log (1 + d) + ε * Real.log d) (𝓝 0) (𝓝 (Real.log (1 + d))) := by
          have h1 : Tendsto (fun ε : ℝ ↦ (1 - ε) * Real.log (1 + d)) (𝓝 0)
              (𝓝 (Real.log (1 + d))) := by
            simpa using
              ((tendsto_const_nhds (x := (1 : ℝ))).sub (@tendsto_id ℝ (𝓝 0))).mul_const
                (Real.log (1 + d))
          have h2 : Tendsto (fun ε : ℝ ↦ ε * Real.log d) (𝓝 0) (𝓝 0) := by
            simpa using (@tendsto_id ℝ (𝓝 0)).mul_const (Real.log d)
          simpa using h1.add h2
        refine hterm.congr fun ε ↦ ?_
        rw [Fin.sum_univ_two]; simp [ℓ₂]
      have hsum_inv : Tendsto (fun ε : ℝ ↦
          ∑ i : Fin 2, binaryPrior (1 - ε) i / ((1 + d) - ℓ₂ i))
          (𝓝 0) (𝓝 ((1 + d)⁻¹)) := by
        have hterm : Tendsto (fun ε : ℝ ↦ (1 - ε) / (1 + d) + ε / d) (𝓝 0)
            (𝓝 ((1 + d)⁻¹)) := by
          have h1 : Tendsto (fun ε : ℝ ↦ (1 - ε) / (1 + d)) (𝓝 0) (𝓝 ((1 + d)⁻¹)) := by
            simpa [one_div] using
              ((tendsto_const_nhds (x := (1 : ℝ))).sub (@tendsto_id ℝ (𝓝 0))).div_const (1 + d)
          have h2 : Tendsto (fun ε : ℝ ↦ ε / d) (𝓝 0) (𝓝 0) := by
            simpa using (@tendsto_id ℝ (𝓝 0)).div_const d
          simpa using h1.add h2
        refine hterm.congr fun ε ↦ ?_
        rw [Fin.sum_univ_two]; simp [ℓ₂]
      have hexp_log := (Real.continuous_exp.tendsto (Real.log (1 + d))).comp hsum_log
      have hprod := (tendsto_const_nhds (x := Real.exp (-r))).mul (hexp_log.mul hsum_inv)
      have hlim_eq : Real.exp (-r) * (Real.exp (Real.log (1 + d)) * (1 + d)⁻¹) = Real.exp (-r) := by
        rw [Real.exp_log (by linarith), mul_inv_cancel₀ (by linarith), mul_one]
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hprod
      rw [hlim_eq] at hsub
      exact hsub.congr fun ε ↦ by simp [f_at_1d, klDualDeriv_def, mul_assoc]
    have hpos_lim : 0 < 1 - Real.exp (-r) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
    have hf_ev := (tendsto_order.mp hf_lim).1 0 hpos_lim
    have hIoo_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo 0 1 :=
      Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [nhdsWithin_le_nhds hf_ev, hIoo_ev] with ε hfε ⟨hε0, hε1⟩
    have hp : IsProbDist (binaryPrior (1 - ε)) := isProbDist_binaryPrior (by linarith) (by linarith)
    have hp_pos : ∀ i : Fin 2, 0 < binaryPrior (1 - ε) i := fun i ↦ by
      fin_cases i <;> simp <;> linarith
    obtain ⟨hα_gt, hα_d⟩ := klDualOptAlpha_spec_of_isProbDist hp hp_pos hr hℓ₂
    have hmono := strictMonoOn_klDualDeriv hp hp_pos hℓ₂ r
    have hα1 : 1 < α_of ε := by simpa [ℓ₂, α_of] using hα_gt 1
    have hα_lt : α_of ε < 1 + d := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hf0 : f_at_1d ε = 0 := by simpa [f_at_1d, α_of, ← heq] using hα_d
        linarith [hfε]
      · have h1d_gt : ∀ i : Fin 2, ℓ₂ i < 1 + d := fun i ↦ by fin_cases i <;> simp [ℓ₂] <;> linarith
        have := hmono h1d_gt hα_gt hlt
        change f_at_1d ε < klDualDeriv (binaryPrior (1 - ε)) ℓ₂ r (α_of ε) at this
        linarith
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hα1)]
    exact (sub_lt_iff_lt_add'.mpr hα_lt).trans_le (min_le_left δ 1)
  have hα_lb : ∀ᶠ ε : ℝ in 𝓝[>] 0, 1 + ε ^ 2 < α_of ε := by
    have h2mul : Tendsto (fun ε : ℝ ↦ 2 * (ε * Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
      have hml : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
        have ht := (Real.continuous_mul_log.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using ht
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hml
    have hexp_lim : Tendsto (fun ε : ℝ ↦ Real.exp (-r + 2 * (ε * Real.log ε) - Real.log ε))
        (𝓝[>] 0) atTop := by
      refine Real.tendsto_exp_atTop.comp ?_
      have hsub := ((tendsto_const_nhds (x := -r)).add h2mul).add_atTop
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
      simpa [sub_eq_add_neg] using hsub
    have hev_gt : ∀ᶠ ε : ℝ in 𝓝[>] 0, 1 < Real.exp (-r + 2 * (ε * Real.log ε) - Real.log ε) :=
      (tendsto_atTop.mp hexp_lim 2).mono fun _ h ↦ lt_of_lt_of_le one_lt_two h
    have hIoo_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hev_gt, hIoo_ev] with ε hgt ⟨hε0, hε1⟩
    have hp : IsProbDist (binaryPrior (1 - ε)) := isProbDist_binaryPrior (by linarith) (by linarith)
    have hp_pos : ∀ i : Fin 2, 0 < binaryPrior (1 - ε) i := fun i ↦ by
      fin_cases i <;> simp <;> linarith
    obtain ⟨hα_gt, hα_d⟩ := klDualOptAlpha_spec_of_isProbDist hp hp_pos hr hℓ₂
    have hmono := strictMonoOn_klDualDeriv hp hp_pos hℓ₂ r
    have hderiv_neg : klDualDeriv (binaryPrior (1 - ε)) ℓ₂ r (1 + ε ^ 2) < 0 := by
      have hlog_ge : (1 - ε) * Real.log (1 + ε ^ 2) + ε * Real.log (ε ^ 2) ≥
          2 * (ε * Real.log ε) := by
        have h1 : 0 ≤ (1 - ε) * Real.log (1 + ε ^ 2) :=
          mul_nonneg (by linarith) (Real.log_nonneg (by nlinarith [sq_nonneg ε]))
        have h2 : ε * Real.log (ε ^ 2) = 2 * (ε * Real.log ε) := by
          rw [Real.log_pow]; push_cast; ring
        linarith
      have hinv_ge : (1 - ε) / (1 + ε ^ 2) + ε / ε ^ 2 ≥ ε⁻¹ := by
        have h1 : 0 ≤ (1 - ε) / (1 + ε ^ 2) := div_nonneg (by linarith) (by positivity)
        have h2 : ε / ε ^ 2 = ε⁻¹ := by field_simp
        linarith
      have hεinv : ε⁻¹ = Real.exp (-Real.log ε) := by rw [Real.exp_neg, Real.exp_log hε0]
      have hcomb : Real.exp (-r) * Real.exp (2 * (ε * Real.log ε)) * ε⁻¹ =
          Real.exp (-r + 2 * (ε * Real.log ε) - Real.log ε) := by
        rw [hεinv, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have hprod : Real.exp (-r) * Real.exp ((1 - ε) * Real.log (1 + ε ^ 2) +
            ε * Real.log (ε ^ 2)) * ((1 - ε) / (1 + ε ^ 2) + ε / ε ^ 2) ≥
          Real.exp (-r) * Real.exp (2 * (ε * Real.log ε)) * ε⁻¹ := by
        gcongr
      rw [klDualDeriv_def]
      have hsum_l : ∑ i : Fin 2, binaryPrior (1 - ε) i * Real.log (1 + ε ^ 2 - ℓ₂ i) =
          (1 - ε) * Real.log (1 + ε ^ 2) + ε * Real.log (ε ^ 2) := by
        rw [Fin.sum_univ_two]; simp [ℓ₂]
      have hsum_i : ∑ i : Fin 2, binaryPrior (1 - ε) i / (1 + ε ^ 2 - ℓ₂ i) =
          (1 - ε) / (1 + ε ^ 2) + ε / ε ^ 2 := by
        rw [Fin.sum_univ_two]; simp [ℓ₂]
      rw [hsum_l, hsum_i]
      linarith [hcomb ▸ hprod]
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact (hderiv_neg.ne (heq ▸ hα_d)).elim
    · have h1e_gt : ∀ i : Fin 2, ℓ₂ i < 1 + ε ^ 2 := fun i ↦ by
        fin_cases i
        · change (0 : ℝ) < 1 + ε ^ 2; positivity
        · change (1 : ℝ) < 1 + ε ^ 2; exact lt_add_of_pos_right 1 (pow_pos hε0 2)
      have := hmono hα_gt h1e_gt hlt
      linarith
  let Z_of : ℝ → ℝ := fun ε ↦ Real.exp (-r) *
    Real.exp ((1 - ε) * Real.log (α_of ε) + ε * Real.log (α_of ε - 1))
  have hZ_lb : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.exp (-r) / 2 ≤ Z_of ε := by
    have h2mul0 : Tendsto (fun ε : ℝ ↦ 2 * (ε * Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
      have hml : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
        have ht := (Real.continuous_mul_log.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using ht
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hml
    have h2mul : Tendsto (fun ε : ℝ ↦ Real.exp (2 * (ε * Real.log ε))) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h2mul0
    have hev_half : ∀ᶠ ε : ℝ in 𝓝[>] 0, (1 / 2 : ℝ) ≤ Real.exp (2 * (ε * Real.log ε)) :=
      ((tendsto_order.mp h2mul).1 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le
    filter_upwards [hα_lb, hev_half, Ioo_mem_nhdsGT zero_lt_one] with ε hlb hhalf ⟨hε0, hε1⟩
    have hα1 : 1 < α_of ε := lt_trans (lt_add_of_pos_right 1 (pow_pos hε0 2)) hlb
    have h1 : 0 ≤ (1 - ε) * Real.log (α_of ε) :=
      mul_nonneg (by linarith) (Real.log_nonneg hα1.le)
    have h2 : 2 * (ε * Real.log ε) ≤ ε * Real.log (α_of ε - 1) := by
      have hlog := Real.log_le_log (sq_pos_of_pos hε0) (by linarith : ε ^ 2 ≤ α_of ε - 1)
      rw [Real.log_pow] at hlog; push_cast at hlog
      nlinarith
    have h3 : Real.exp (2 * (ε * Real.log ε)) ≤
        Real.exp ((1 - ε) * Real.log (α_of ε) + ε * Real.log (α_of ε - 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-r) / 2 = Real.exp (-r) * (1 / 2) := by ring
      _ ≤ Real.exp (-r) * Real.exp (2 * (ε * Real.log ε)) :=
          mul_le_mul_of_nonneg_left hhalf (Real.exp_pos _).le
      _ ≤ Z_of ε := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  have hlog_atTop : Tendsto (fun ε : ℝ ↦ Real.log (α_of ε / (α_of ε - 1))) (𝓝[>] 0) atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    have hsub_lim : Tendsto (fun ε ↦ α_of ε - 1) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using hα_lim.sub_const 1, ?_⟩
      filter_upwards [hα_lb, Ioo_mem_nhdsGT zero_lt_one] with ε hlb ⟨hε0, _⟩
      exact sub_pos.mpr (lt_trans (lt_add_of_pos_right 1 (pow_pos hε0 2)) hlb)
    have hdiv := hα_lim.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hsub_lim)
    simpa [div_eq_mul_inv] using hdiv
  have hprod_atTop : Tendsto (fun ε ↦ Z_of ε * Real.log (α_of ε / (α_of ε - 1)))
      (𝓝[>] 0) atTop := by
    rw [tendsto_atTop] at hlog_atTop ⊢
    intro B
    have hlog_pos : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ Real.log (α_of ε / (α_of ε - 1)) :=
      hlog_atTop 0
    have hlog_B := hlog_atTop (max B 0 / (Real.exp (-r) / 2))
    filter_upwards [hZ_lb, hlog_pos, hlog_B] with ε hZ hl0 hlB
    have hr2_pos : 0 < Real.exp (-r) / 2 := half_pos (Real.exp_pos (-r))
    calc B ≤ max B 0 := le_max_left B 0
      _ = (Real.exp (-r) / 2) * (max B 0 / (Real.exp (-r) / 2)) := by field_simp
      _ ≤ Z_of ε * Real.log (α_of ε / (α_of ε - 1)) := mul_le_mul hZ hlB (by positivity)
          (hr2_pos.le.trans hZ)
  have hderiv_tendsto : Tendsto (fun ε : ℝ ↦
      deriv (fun t ↦ klBallSup (binaryPrior (1 - t)) ℓ₂ r) ε) (𝓝[>] 0) atTop := by
    refine hprod_atTop.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    exact (hasDerivAt_klBallSup_binaryPrior hr hε0 hε1).deriv.symm
  refine ⟨hderiv_tendsto, ?_⟩
  let v : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else -1
  have hv_norm : ‖v‖ = 1 := by
    have hle : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> simp [v]
    have hge : 1 ≤ ‖v‖ := by simpa [v] using norm_le_pi_norm v 1
    exact le_antisymm hle hge
  have hle_norm : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      deriv (fun t ↦ klBallSup (binaryPrior (1 - t)) ℓ₂ r) ε ≤
        ‖fderiv ℝ (fun p' ↦ klBallSup (simplexNormalize p') ℓ₂ r) (binaryPrior (1 - ε))‖ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    have hp : IsProbDist (binaryPrior (1 - ε)) := isProbDist_binaryPrior (by linarith) (by linarith)
    have hp_pos : ∀ i : Fin 2, 0 < binaryPrior (1 - ε) i := fun i ↦ by
      fin_cases i <;> simp <;> linarith
    have hline_at : HasDerivAt (fun t ↦ binaryPrior (1 - t)) v ε := by
      convert (((hasDerivAt_id ε).smul_const v).const_add (binaryPrior 1)) using 1
      · ext t i; fin_cases i
        · simp [v]; ring
        · simp [v]
      · simp
    have hnorm_eq : (fun t ↦ klBallSup (binaryPrior (1 - t)) ℓ₂ r) =ᶠ[𝓝 ε]
        fun t ↦ klBallSup (simplexNormalize (binaryPrior (1 - t))) ℓ₂ r := by
      filter_upwards [Ioo_mem_nhds hε0 hε1] with t ⟨ht0, ht1⟩
      rw [simplexNormalize_of_isProbDist (isProbDist_binaryPrior (by linarith) (by linarith))]
    have hcomp := (hasFDerivAt_klBallSup_simplexNormalize (ℓ := ℓ₂) hp hp_pos hr).comp_hasDerivAt
      ε hline_at
    have heq_d : deriv (fun t ↦ klBallSup (binaryPrior (1 - t)) ℓ₂ r) ε =
        (fderiv ℝ (fun p' ↦ klBallSup (simplexNormalize p') ℓ₂ r) (binaryPrior (1 - ε))) v := by
      rw [fderiv_klBallSup_simplexNormalize_eq hp hp_pos hr, hnorm_eq.deriv_eq]
      simpa [Function.comp_def] using hcomp.deriv
    rw [heq_d]
    calc (fderiv ℝ (fun p' ↦ klBallSup (simplexNormalize p') ℓ₂ r) (binaryPrior (1 - ε))) v
        ≤ ‖(fderiv ℝ (fun p' ↦ klBallSup (simplexNormalize p') ℓ₂ r) (binaryPrior (1 - ε))) v‖ :=
          le_abs_self _
      _ ≤ ‖fderiv ℝ (fun p' ↦ klBallSup (simplexNormalize p') ℓ₂ r) (binaryPrior (1 - ε))‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fun p' ↦ klBallSup (simplexNormalize p') ℓ₂ r) (binaryPrior (1 - ε))‖ := by
          rw [hv_norm, mul_one]
  exact tendsto_atTop_mono' _ hle_norm hderiv_tendsto

end BoundaryBlowup

end PaperLib.Optimization.KLDuality
