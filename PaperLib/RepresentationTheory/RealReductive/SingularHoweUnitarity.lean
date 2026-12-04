module

public import PaperLib.RepresentationTheory.RealReductive.LiThetaIntegral
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Singular Unitary Representations and Howe Quotient Lifting for Unitary Dual Pairs

Algebraic, sesquilinear, and combinatorial foundations for the unitarity, radical quotient
construction, minimal `K`-type degree shifts, Siegel-Weil evaluation points, and singular
Gelfand-Kirillov rank invariants of stable-range Howe theta lifts for reductive unitary dual pairs
`(U(p, q), U(r, r))` (`2 ≤ p + q ≤ r`), following J.-S. Li (1989), *Singular unitary
representations of classical groups*, Invent. Math. **97**, 237-255, Theorem 2.1 and Theorem 6.2,
and J.-S. Li (1990), *Theta lifting for unitary representations with nonzero cohomology*, Duke
Math. J. **61**, 913-937, Section 3:

1. **Positive Semidefinite Hermitian Sesquilinear Forms and Unitary Howe Quotients**:
   Hermitian sesquilinear forms `B : W → W → ℂ` (`IsThetaHerm`, `IsThetaPSD`, `IsThetaNonzero`)
   on an arbitrary complex vector space `W`, the complex Cauchy-Schwarz inequality
   `‖B u v‖ ^ 2 ≤ (B u u).re * (B v v).re` and seminorm subadditivity, equality of the isotropic
   radical `radicalSubSet B = {w | B w w = 0}` with the left and right annihilators, construction
   of the `ℂ`-submodule `radicalSub B hH hP`, the induced Hermitian form `unitaryQuotForm` on
   `W ⧸ radicalSub B hH hP`, strict positive definiteness (`IsUnitaryQuot`), and the nonvanishing
   criterion `Nontrivial ↔ ∃ w, B w w ≠ 0`.
2. **Group-Invariant Radicals, Quotient Unitarity, and Non-Scalar Unitary Actions**:
   Form-preserving linear actions `ρ : G' → (W →ₗ[ℂ] W)` (`IsHowePres`, `IsHoweRep`),
   `G'`-invariance of `radicalSub`, the induced unitary quotient action `howeLiftQuot` and
   isometric quotient intertwiner `howeLiftMap`, weighted Hermitian forms `thetaFormWeight` on
   `Fin n → ℂ`, and genuine non-scalar unitary diagonal phase and coordinate-permutation operators
   (`dualHoweDiag`, `dualHowePerm`, `IsDualNonscal`).
3. **Minimal `K`-Type Degree Shifts and Howe Duality Inequivalence in the Stable Range**:
   Stable-range `U(r) × U(r)` bidegree shifts `howeLiftLeft q r a = a + (r - q)` and
   `howeLiftRight p r b = b + (r - p)` (`kTypeShift`, `howeLiftDeg`), central difference
   preservation, injectivity of `(a, b) ↦ (a + (r - q), b + (r - p))`, compact-center
   eigencharacters `dualHoweChar`, `B`-orthogonality of distinct `K'`-isotypic eigenvectors, and
   the non-scalar unitary family `dualHoweRep` satisfying `IsDualEquiv ↔ ab₁ = ab₂`.
4. **Siegel-Weil Evaluation Points, Singular Rank Invariants, and Li Theta Quotient Descent**:
   Normalized Siegel-Weil evaluation points `siegelWeilPt r m = (m - r) / 2` over `ℚ`, `ℝ`, and
   `ℂ`, Li's complementary parameter `siegelWeilComp r m = r - (r - m) / 2 = (r + m) / 2`,
   half-determinant shift `siegelWeilRho r = r / 2`, parity-guarded integer shifts
   `siegelWeilHalf` under `Even (r - m)`, singular Gelfand-Kirillov dimension
   `singularRankDim r m = m * (2 * r - m)`, corank-square gap `r ^ 2 - m * (2 * r - m) =
   (r - m) ^ 2`, strict monotonicity across `1 ≤ m ≤ r`, equivalence with `liRankStable`,
   Cartan-shell convergence (`singularRank_cartanShell_integral`), and the theorem-level descent
   (`liPairing_isThetaHerm`, `liPairing_howeQuot_nontrivial`) from Jian-Shu Li's integrated
   matrix-coefficient pairing `liPairing` to nontrivial unitary Howe quotients.
5. **Concrete Ground Realizations and Hypothesis-Sharpness Counterexamples**:
   Closed rank-1 and rank-2 degenerate Hermitian forms (`thetaFormRank1`, `thetaFormRank2`),
   explicit `2 × 2` and `3 × 3` non-scalar unitary operators (`dualHoweOp2`, `dualHoweOp3`,
   `dualHoweSwap3`), closed singular triples `(p, q, r) ∈ {(1, 1, 3), (2, 1, 4), (2, 2, 6)}`,
   cross-module `(2, 2, 5)` Cartan-Howe synthesis (`singularRank_225_theta_eval`), failure of
   Cauchy-Schwarz and subspace closure for indefinite signature `(1, 1)`, odd-parity
   integer-division failure, and non-monotonicity above `m = r`.

All declarations in this module are proved unconditionally under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace RepresentationTheory.RealReductive.SingularHoweUnitarity

open MeasureTheory RepresentationTheory.RealReductive.LiThetaIntegral

/-! ### 1. Positive Semidefinite Hermitian Sesquilinear Forms and Unitary Howe Quotients -/

/-- A pairing `B : W → W → ℂ` on a complex module `W` is Hermitian sesquilinear if it is additive
and `ℂ`-linear in its first argument and conjugate-symmetric under `starRingEnd ℂ`. -/
def IsThetaHerm {W : Type*} [AddCommGroup W] [Module ℂ W] (B : W → W → ℂ) : Prop :=
  (∀ u₁ u₂ v : W, B (u₁ + u₂) v = B u₁ v + B u₂ v) ∧
    (∀ (c : ℂ) (u v : W), B (c • u) v = c * B u v) ∧
    ∀ u v : W, B v u = starRingEnd ℂ (B u v)
/-- A pairing `B : W → W → ℂ` is positive semidefinite when every diagonal value `B w w` has
nonnegative real part and zero imaginary part. -/
def IsThetaPSD {W : Type*} (B : W → W → ℂ) : Prop := ∀ w : W, 0 ≤ (B w w).re ∧ (B w w).im = 0
/-- A pairing `B : W → W → ℂ` is nonvanishing on the diagonal when some element has strictly
positive diagonal real part. -/
def IsThetaNonzero {W : Type*} (B : W → W → ℂ) : Prop := ∃ w : W, 0 < (B w w).re
/-- Left and right evaluation at `0` vanish for every Hermitian sesquilinear form. -/
theorem thetaForm_zero_eval {W : Type*} [AddCommGroup W] [Module ℂ W]
    {B : W → W → ℂ} (hH : IsThetaHerm B) (u v : W) :
    B 0 v = 0 ∧ B u 0 = 0 := by
  have hz : ∀ x : W, B 0 x = 0 := by
    intro x
    have hsm := hH.2.1 0 0 x
    rwa [zero_smul, zero_mul] at hsm
  refine ⟨hz v, ?_⟩
  rw [hH.2.2 0 u, hz u, map_zero]
/-- A Hermitian sesquilinear form is additive and conjugate-homogeneous in its second argument. -/
theorem thetaForm_right_sesq {W : Type*} [AddCommGroup W] [Module ℂ W]
    {B : W → W → ℂ} (hH : IsThetaHerm B) (c : ℂ) (u v₁ v₂ : W) :
    B u (v₁ + v₂) = B u v₁ + B u v₂ ∧ B u (c • v₁) = starRingEnd ℂ c * B u v₁ := by
  refine ⟨?_, ?_⟩
  · rw [hH.2.2 (v₁ + v₂) u, hH.1 v₁ v₂ u, map_add, ← hH.2.2 v₁ u, ← hH.2.2 v₂ u]
  · rw [hH.2.2 (c • v₁) u, hH.2.1 c v₁ u, map_mul, ← hH.2.2 v₁ u]
/-- Left and right subtraction rules for a Hermitian sesquilinear form. -/
theorem thetaForm_sub_rules {W : Type*} [AddCommGroup W] [Module ℂ W]
    {B : W → W → ℂ} (hH : IsThetaHerm B) (u₁ u₂ v₁ v₂ : W) :
    B (u₁ - u₂) v₁ = B u₁ v₁ - B u₂ v₁ ∧ B u₁ (v₁ - v₂) = B u₁ v₁ - B u₁ v₂ := by
  have hnegL : B (-u₂) v₁ = -B u₂ v₁ := by
    have hsm := hH.2.1 (-1 : ℂ) u₂ v₁
    rwa [neg_one_smul, neg_one_mul] at hsm
  have hnegR : B u₁ (-v₂) = -B u₁ v₂ := by
    have hsm := (thetaForm_right_sesq hH (-1 : ℂ) u₁ v₂ 0).2
    rwa [neg_one_smul, map_neg, map_one, neg_one_mul] at hsm
  refine ⟨?_, ?_⟩
  · rw [sub_eq_add_neg, hH.1 u₁ (-u₂) v₁, hnegL, ← sub_eq_add_neg]
  · rw [sub_eq_add_neg, (thetaForm_right_sesq hH 1 u₁ v₁ (-v₂)).1, hnegR, ← sub_eq_add_neg]
/-- Every diagonal value `B w w` of a Hermitian sesquilinear form has zero imaginary part and
equals `((B w w).re : ℂ)`. -/
theorem thetaForm_diag_real {W : Type*} [AddCommGroup W] [Module ℂ W]
    {B : W → W → ℂ} (hH : IsThetaHerm B) (w : W) :
    (B w w).im = 0 ∧ B w w = ((B w w).re : ℂ) := by
  have him : (B w w).im = 0 := by
    have hsym := congrArg Complex.im (hH.2.2 w w)
    simp only [Complex.conj_im] at hsym
    linarith
  refine ⟨him, Complex.ext rfl ?_⟩
  simpa using him
/-- Under positive semidefiniteness, `B w w = 0 ↔ (B w w).re = 0` and
`0 < (B w w).re ↔ B w w ≠ 0`. -/
theorem thetaForm_psd_diag_iff {W : Type*} {B : W → W → ℂ} (hP : IsThetaPSD B) (w : W) :
    (B w w = 0 ↔ (B w w).re = 0) ∧ (0 < (B w w).re ↔ B w w ≠ 0) := by
  have hz : B w w = 0 ↔ (B w w).re = 0 :=
    ⟨fun h0 ↦ by rw [h0, Complex.zero_re],
      fun hre ↦ Complex.ext (by simpa using hre) (by simpa using (hP w).2)⟩
  refine ⟨hz, ?_⟩
  rw [Ne, hz]
  exact ⟨fun hp h0 ↦ by linarith, fun hne ↦ lt_of_le_of_ne (hP w).1 (Ne.symm hne)⟩
/-- Under positive semidefiniteness, `IsThetaNonzero B` holds iff `∃ w : W, B w w ≠ 0`. -/
theorem thetaForm_nonzero_iff_ne {W : Type*} {B : W → W → ℂ} (hP : IsThetaPSD B) :
    IsThetaNonzero B ↔ ∃ w : W, B w w ≠ 0 :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨w, ((thetaForm_psd_diag_iff hP w).2).1 hw⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, ((thetaForm_psd_diag_iff hP w).2).2 hw⟩⟩
/-- Sesquilinear diagonal expansion of `B (u + c • v) (u + c • v)`. -/
theorem thetaForm_expand_lin {W : Type*} [AddCommGroup W] [Module ℂ W]
    {B : W → W → ℂ} (hH : IsThetaHerm B) (c : ℂ) (u v : W) :
    B (u + c • v) (u + c • v) =
      B u u + c * B v u + starRingEnd ℂ c * B u v + (c * starRingEnd ℂ c) * B v v := by
  rw [hH.1 u (c • v) (u + c • v)]
  rw [(thetaForm_right_sesq hH c u u (c • v)).1, (thetaForm_right_sesq hH c (c • v) u (c • v)).1]
  rw [(thetaForm_right_sesq hH c u v 0).2, hH.2.1 c v u]
  rw [hH.2.1 c v (c • v), (thetaForm_right_sesq hH c v v 0).2]
  ring

private lemma quad_nonneg_psd {W : Type*} [AddCommGroup W] [Module ℂ W]
    {B : W → W → ℂ} (hH : IsThetaHerm B) (hP : IsThetaPSD B) (u v : W) (t : ℝ) :
    0 ≤ (B u u).re - 2 * t * Complex.normSq (B u v) +
      t ^ 2 * Complex.normSq (B u v) * (B v v).re := by
  have hnonneg := (hP (u + (-(t : ℂ) * B u v) • v)).1
  have hexp := thetaForm_expand_lin hH (-(t : ℂ) * B u v) u v
  rw [hH.2.2 u v] at hexp
  have hre := congrArg Complex.re hexp
  simp only [Complex.add_re] at hre
  have hr1 : (-(t : ℂ) * B u v * starRingEnd ℂ (B u v)).re = -t * Complex.normSq (B u v) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  have hr2 : (starRingEnd ℂ (-(t : ℂ) * B u v) * B u v).re = -t * Complex.normSq (B u v) := by
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im, Complex.normSq_apply]
    ring
  have hr3 : (-(t : ℂ) * B u v * starRingEnd ℂ (-(t : ℂ) * B u v) * B v v).re =
      t ^ 2 * Complex.normSq (B u v) * (B v v).re := by
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im, Complex.normSq_apply, (hP v).2]
    ring
  linarith
/-- Complex Cauchy-Schwarz inequality for positive semidefinite Hermitian sesquilinear forms:
`‖B u v‖ ^ 2 ≤ (B u u).re * (B v v).re`. -/
theorem thetaForm_cauchy_schwarz {W : Type*} [AddCommGroup W] [Module ℂ W]
    {B : W → W → ℂ} (hH : IsThetaHerm B) (hP : IsThetaPSD B) (u v : W) :
    ‖B u v‖ ^ 2 ≤ (B u u).re * (B v v).re := by
  rw [Complex.sq_norm]
  by_cases hns : Complex.normSq (B u v) = 0
  · rw [hns]
    exact mul_nonneg (hP u).1 (hP v).1
  · have hns_pos : 0 < Complex.normSq (B u v) :=
      lt_of_le_of_ne (Complex.normSq_nonneg (B u v)) (Ne.symm hns)
    by_cases hvv : (B v v).re = 0
    · exfalso
      have hq := quad_nonneg_psd hH hP u v (((B u u).re + 1) / (2 * Complex.normSq (B u v)))
      rw [hvv, mul_zero, add_zero] at hq
      have hne2 : (2 * Complex.normSq (B u v) : ℝ) ≠ 0 := by positivity
      have hcalc :
          2 * (((B u u).re + 1) / (2 * Complex.normSq (B u v))) * Complex.normSq (B u v) =
            (B u u).re + 1 := by field_simp [hne2]
      linarith
    · have hv_pos : 0 < (B v v).re := lt_of_le_of_ne (hP v).1 (Ne.symm hvv)
      have hq := quad_nonneg_psd hH hP u v (1 / (B v v).re)
      have hsimp :
          (B u u).re - 2 * (1 / (B v v).re) * Complex.normSq (B u v) +
              (1 / (B v v).re) ^ 2 * Complex.normSq (B u v) * (B v v).re =
            (B u u).re - Complex.normSq (B u v) / (B v v).re := by
        field_simp [hvv]
        ring
      rw [hsimp] at hq
      exact (div_le_iff₀ hv_pos).1 (by linarith)
/-- Square-root Cauchy-Schwarz bound and seminorm triangle inequality for a positive semidefinite
Hermitian sesquilinear form. -/
theorem thetaForm_sqrt_bounds {W : Type*} [AddCommGroup W] [Module ℂ W]
    {B : W → W → ℂ} (hH : IsThetaHerm B) (hP : IsThetaPSD B) (u v : W) :
    ‖B u v‖ ≤ Real.sqrt (B u u).re * Real.sqrt (B v v).re ∧
      Real.sqrt (B (u + v) (u + v)).re ≤ Real.sqrt (B u u).re + Real.sqrt (B v v).re := by
  have hnorm : ‖B u v‖ ≤ Real.sqrt (B u u).re * Real.sqrt (B v v).re := by
    have hsq := Real.sqrt_le_sqrt (thetaForm_cauchy_schwarz hH hP u v)
    rwa [Real.sqrt_sq (norm_nonneg (B u v)), Real.sqrt_mul (hP u).1] at hsq
  refine ⟨hnorm, ?_⟩
  have hexp := thetaForm_expand_lin hH 1 u v
  simp only [one_smul, one_mul, map_one, hH.2.2 u v] at hexp
  have hre := congrArg Complex.re hexp
  simp only [Complex.add_re, Complex.conj_re] at hre
  have hle_norm : (B u v).re ≤ ‖B u v‖ := Complex.re_le_norm (B u v)
  have hu_sq : Real.sqrt (B u u).re ^ 2 = (B u u).re := Real.sq_sqrt (hP u).1
  have hv_sq : Real.sqrt (B v v).re ^ 2 = (B v v).re := Real.sq_sqrt (hP v).1
  have hsum_sq :
      (B (u + v) (u + v)).re ≤ (Real.sqrt (B u u).re + Real.sqrt (B v v).re) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (B u u).re, Real.sqrt_nonneg (B v v).re]
  have hsq := Real.sqrt_le_sqrt hsum_sq
  rwa [Real.sqrt_sq (by positivity)] at hsq
/-- The diagonal null set `{w : W | B w w = 0}` of a pairing `B`. -/
def radicalSubSet {W : Type*} (B : W → W → ℂ) : Set W := {w : W | B w w = 0}
/-- Membership in `radicalSubSet B` holds precisely when `B w w = 0`. -/
@[scoped simp] theorem radicalSubSet_mem_iff {W : Type*} (B : W → W → ℂ) (w : W) :
    w ∈ radicalSubSet B ↔ B w w = 0 := Iff.rfl
/-- For a positive semidefinite Hermitian form, `radicalSubSet B` coincides with both the left
annihilator `{w | ∀ u, B w u = 0}` and the right annihilator `{w | ∀ u, B u w = 0}`. -/
theorem radicalSubSet_eq_ann {W : Type*} [AddCommGroup W] [Module ℂ W]
    {B : W → W → ℂ} (hH : IsThetaHerm B) (hP : IsThetaPSD B) :
    radicalSubSet B = {w : W | ∀ u : W, B w u = 0} ∧
      radicalSubSet B = {w : W | ∀ u : W, B u w = 0} := by
  have hL : radicalSubSet B = {w : W | ∀ u : W, B w u = 0} := by
    ext w
    change B w w = 0 ↔ ∀ u : W, B w u = 0
    refine ⟨fun hww u ↦ ?_, fun hall ↦ hall w⟩
    have hcs := thetaForm_cauchy_schwarz hH hP w u
    rw [hww, Complex.zero_re, zero_mul] at hcs
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hcs (sq_nonneg ‖B w u‖)))
  refine ⟨hL, ?_⟩
  rw [hL]
  ext w
  change (∀ u : W, B w u = 0) ↔ ∀ u : W, B u w = 0
  exact ⟨fun hl u ↦ by rw [hH.2.2 w u, hl u, map_zero],
    fun hr u ↦ by rw [hH.2.2 u w, hr u, map_zero]⟩
/-- The `ℂ`-submodule `radicalSub B hH hP` of radical vectors `{w : W | B w w = 0}` for a
positive semidefinite Hermitian sesquilinear form `B`. -/
def radicalSub {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (hH : IsThetaHerm B) (hP : IsThetaPSD B) : Submodule ℂ W :=
  have hadd : ∀ {u v : W},
      u ∈ radicalSubSet B → v ∈ radicalSubSet B → u + v ∈ radicalSubSet B := by
    intro u v hu hv
    rw [(radicalSubSet_eq_ann hH hP).1] at hu hv ⊢
    exact fun x ↦ by rw [hH.1 u v x, hu x, hv x, add_zero]
  have hsmul : ∀ (c : ℂ) {u : W}, u ∈ radicalSubSet B → c • u ∈ radicalSubSet B := by
    intro c u hu
    rw [(radicalSubSet_eq_ann hH hP).1] at hu ⊢
    exact fun x ↦ by rw [hH.2.1 c u x, hu x, mul_zero]
  ⟨⟨⟨radicalSubSet B, hadd⟩, (thetaForm_zero_eval hH 0 0).1⟩, hsmul⟩
/-- A vector `w` lies in `radicalSub B hH hP` if and only if `B w w = 0`. -/
@[scoped simp] theorem radicalSub_mem_iff {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (hH : IsThetaHerm B) (hP : IsThetaPSD B) (w : W) :
    w ∈ radicalSub B hH hP ↔ B w w = 0 :=
  Iff.rfl
/-- Characterization of `radicalSub B hH hP` as the left sesquilinear annihilator of `W`. -/
theorem radicalSub_forall_iff {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (hH : IsThetaHerm B) (hP : IsThetaPSD B) (w : W) :
    w ∈ radicalSub B hH hP ↔ ∀ u : W, B w u = 0 := by
  change w ∈ radicalSubSet B ↔ ∀ u : W, B w u = 0
  rw [(radicalSubSet_eq_ann hH hP).1]
  rfl
/-- Congruence of `B` modulo `radicalSub B hH hP` in both arguments simultaneously. -/
theorem radicalSub_congr_form {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (hH : IsThetaHerm B) (hP : IsThetaPSD B) {u₁ u₂ v₁ v₂ : W}
    (hu : u₁ - u₂ ∈ radicalSub B hH hP) (hv : v₁ - v₂ ∈ radicalSub B hH hP) :
    B u₁ v₁ = B u₂ v₂ := by
  have hu_ann := (radicalSub_forall_iff B hH hP (u₁ - u₂)).1 hu v₁
  have hv_ann : B u₂ (v₁ - v₂) = 0 := by
    have hmem : v₁ - v₂ ∈ radicalSubSet B := hv
    rw [(radicalSubSet_eq_ann hH hP).2] at hmem
    exact hmem u₂
  have hdiff : B u₁ v₁ - B u₂ v₂ = B (u₁ - u₂) v₁ + B u₂ (v₁ - v₂) := by
    rw [(thetaForm_sub_rules hH u₁ u₂ v₁ v₂).1, (thetaForm_sub_rules hH u₂ u₂ v₁ v₂).2]
    ring
  rw [hu_ann, hv_ann, add_zero] at hdiff
  exact sub_eq_zero.1 hdiff
/-- Induced Hermitian pairing on the Howe radical quotient `W ⧸ radicalSub B hH hP`. -/
def unitaryQuotForm {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (hH : IsThetaHerm B) (hP : IsThetaPSD B) :
    (W ⧸ radicalSub B hH hP) → (W ⧸ radicalSub B hH hP) → ℂ :=
  Quotient.lift₂ (fun u v : W ↦ B u v) (fun _ _ _ _ hu hv ↦
    radicalSub_congr_form B hH hP
      ((Submodule.quotientRel_def (radicalSub B hH hP)).1 hu)
      ((Submodule.quotientRel_def (radicalSub B hH hP)).1 hv))
/-- Evaluating `unitaryQuotForm` on quotient classes recovers `B` on representatives. -/
@[scoped simp] theorem unitaryQuotForm_mk {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (hH : IsThetaHerm B) (hP : IsThetaPSD B) (u v : W) :
    unitaryQuotForm B hH hP (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = B u v :=
  rfl
/-- Strict positive definiteness of a Hermitian sesquilinear form on a complex quotient `Q`:
Hermitian sesquilinearity, positive semidefiniteness, and `F q q = 0 ↔ q = 0`. -/
def IsUnitaryQuot {Q : Type*} [AddCommGroup Q] [Module ℂ Q] (F : Q → Q → ℂ) : Prop :=
  IsThetaHerm F ∧ IsThetaPSD F ∧ ∀ q : Q, F q q = 0 ↔ q = 0
/-- The induced quotient form `unitaryQuotForm B hH hP` is strictly positive definite. -/
theorem unitaryQuotForm_definite {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (hH : IsThetaHerm B) (hP : IsThetaPSD B) :
    IsUnitaryQuot (unitaryQuotForm B hH hP) := by
  refine ⟨⟨fun q₁ q₂ q₃ ↦ Quotient.inductionOn₃ q₁ q₂ q₃ (fun u₁ u₂ v ↦ hH.1 u₁ u₂ v),
    fun c q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ (fun u v ↦ hH.2.1 c u v),
    fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ (fun u v ↦ hH.2.2 u v)⟩,
    fun q ↦ Quotient.inductionOn q (fun w ↦ hP w), fun q ↦ ?_⟩
  refine Quotient.inductionOn q (fun w ↦ ?_)
  change B w w = 0 ↔ (Submodule.Quotient.mk w : W ⧸ radicalSub B hH hP) = 0
  rw [Submodule.Quotient.mk_eq_zero, radicalSub_mem_iff]
/-- Every nonzero class in `W ⧸ radicalSub B hH hP` has strictly positive real self-pairing. -/
theorem unitaryQuotForm_pos_iff {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (hH : IsThetaHerm B) (hP : IsThetaPSD B)
    (q : W ⧸ radicalSub B hH hP) :
    0 < (unitaryQuotForm B hH hP q q).re ↔ q ≠ 0 := by
  have hDef := unitaryQuotForm_definite B hH hP
  rw [(thetaForm_psd_diag_iff hDef.2.1 q).2, Ne, hDef.2.2 q]
/-- Nonvanishing characterizations of the Howe quotient `W ⧸ radicalSub B hH hP`: nontrivial iff
`∃ w : W, B w w ≠ 0`, and equivalently iff `IsThetaNonzero B`. -/
theorem unitaryQuot_nontrivial {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (hH : IsThetaHerm B) (hP : IsThetaPSD B) :
    (Nontrivial (W ⧸ radicalSub B hH hP) ↔ ∃ w : W, B w w ≠ 0) ∧
      (Nontrivial (W ⧸ radicalSub B hH hP) ↔ IsThetaNonzero B) := by
  have h1 : Nontrivial (W ⧸ radicalSub B hH hP) ↔ ∃ w : W, B w w ≠ 0 := by
    rw [nontrivial_iff_exists_ne (0 : W ⧸ radicalSub B hH hP)]
    refine ⟨fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun w hw ↦ ⟨w, fun hz ↦ hw ?_⟩) hq,
      fun ⟨w, hw⟩ ↦ ⟨Submodule.Quotient.mk w,
        fun hmk ↦ hw ((Submodule.Quotient.mk_eq_zero (radicalSub B hH hP)).1 hmk)⟩⟩
    exact (Submodule.Quotient.mk_eq_zero (radicalSub B hH hP)).2 hz
  exact ⟨h1, h1.trans (thetaForm_nonzero_iff_ne hP).symm⟩

/-! ### 2. Group-Invariant Radicals, Quotient Unitarity, and Non-Scalar Unitary Actions -/

/-- A family of `ℂ`-linear operators `ρ : G' → (W →ₗ[ℂ] W)` preserves the pairing `B`. -/
def IsHowePres {G' W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (ρ : G' → (W →ₗ[ℂ] W)) : Prop :=
  ∀ (g : G') (u v : W), B (ρ g u) (ρ g v) = B u v
/-- A map `ρ : G' → (W →ₗ[ℂ] W)` from a group `G'` satisfies the identity and composition laws of
a `ℂ`-linear group representation. -/
def IsHoweRep {G' W : Type*} [Group G'] [AddCommGroup W] [Module ℂ W]
    (ρ : G' → (W →ₗ[ℂ] W)) : Prop :=
  (∀ w : W, ρ 1 w = w) ∧ ∀ (g₁ g₂ : G') (w : W), ρ (g₁ * g₂) w = ρ g₁ (ρ g₂ w)
/-- Submodule `comap` invariance of `radicalSub B hH hP` under any form-preserving family `ρ`. -/
theorem radicalSub_howe_comap {G' W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (hH : IsThetaHerm B) (hP : IsThetaPSD B)
    {ρ : G' → (W →ₗ[ℂ] W)} (hPres : IsHowePres B ρ) (g : G') :
    radicalSub B hH hP ≤ Submodule.comap (ρ g) (radicalSub B hH hP) := by
  intro w hw
  change B (ρ g w) (ρ g w) = 0
  rw [hPres g w w]
  exact hw
/-- For any group action preserving `B`, `ρ g w` lies in `radicalSub` iff `w` does. -/
theorem radicalSub_howe_iff {G' W : Type*} [Group G'] [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (hH : IsThetaHerm B) (hP : IsThetaPSD B)
    {ρ : G' → (W →ₗ[ℂ] W)} (hRep : IsHoweRep ρ) (hPres : IsHowePres B ρ)
    (g : G') (w : W) :
    ρ g w ∈ radicalSub B hH hP ↔ w ∈ radicalSub B hH hP := by
  refine ⟨fun hgw ↦ ?_, fun hw ↦ radicalSub_howe_comap B hH hP hPres g hw⟩
  have hinv : ρ g⁻¹ (ρ g w) ∈ radicalSub B hH hP :=
    radicalSub_howe_comap B hH hP hPres g⁻¹ hgw
  have hmul := hRep.2 g⁻¹ g w
  rw [inv_mul_cancel, hRep.1 w] at hmul
  rwa [← hmul] at hinv
/-- Induced `ℂ`-linear operator action on the unitary Howe quotient `W ⧸ radicalSub B hH hP`. -/
def howeLiftQuot {G' W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (hH : IsThetaHerm B) (hP : IsThetaPSD B)
    (ρ : G' → (W →ₗ[ℂ] W)) (hPres : IsHowePres B ρ) (g : G') :
    (W ⧸ radicalSub B hH hP) →ₗ[ℂ] (W ⧸ radicalSub B hH hP) :=
  Submodule.mapQ (radicalSub B hH hP) (radicalSub B hH hP) (ρ g)
    (radicalSub_howe_comap B hH hP hPres g)
/-- Action of `howeLiftQuot` on a quotient coset `Submodule.Quotient.mk w`. -/
@[scoped simp] theorem howeLiftQuot_mk {G' W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (hH : IsThetaHerm B) (hP : IsThetaPSD B)
    (ρ : G' → (W →ₗ[ℂ] W)) (hPres : IsHowePres B ρ) (g : G') (w : W) :
    howeLiftQuot B hH hP ρ hPres g (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (ρ g w) :=
  rfl
/-- Unitarity of the Howe quotient lift: `howeLiftQuot` preserves `unitaryQuotForm B hH hP`. -/
theorem howeLiftQuot_preserves {G' W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (hH : IsThetaHerm B) (hP : IsThetaPSD B)
    (ρ : G' → (W →ₗ[ℂ] W)) (hPres : IsHowePres B ρ) :
    IsHowePres (unitaryQuotForm B hH hP) (howeLiftQuot B hH hP ρ hPres) :=
  fun g q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ (fun u v ↦ hPres g u v)
/-- Group representation laws and bijectivity of `howeLiftQuot` on `W ⧸ radicalSub B hH hP`. -/
theorem howeLiftQuot_groupRep {G' W : Type*} [Group G'] [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (hH : IsThetaHerm B) (hP : IsThetaPSD B)
    {ρ : G' → (W →ₗ[ℂ] W)} (hRep : IsHoweRep ρ) (hPres : IsHowePres B ρ) :
    IsHoweRep (howeLiftQuot B hH hP ρ hPres) ∧
      ∀ g : G', Function.Bijective (howeLiftQuot B hH hP ρ hPres g) := by
  have hQ : IsHoweRep (howeLiftQuot B hH hP ρ hPres) := by
    refine ⟨fun q ↦ Quotient.inductionOn q (fun w ↦ ?_),
      fun g₁ g₂ q ↦ Quotient.inductionOn q (fun w ↦ ?_)⟩
    · change Submodule.Quotient.mk (ρ 1 w) = Submodule.Quotient.mk w
      rw [hRep.1 w]
    · change Submodule.Quotient.mk (ρ (g₁ * g₂) w) = Submodule.Quotient.mk (ρ g₁ (ρ g₂ w))
      rw [hRep.2 g₁ g₂ w]
  refine ⟨hQ, fun g ↦ Function.bijective_iff_has_inverse.2
    ⟨howeLiftQuot B hH hP ρ hPres g⁻¹, ?_, ?_⟩⟩
  · intro q
    rw [← hQ.2 g⁻¹ g q, inv_mul_cancel, hQ.1 q]
  · intro q
    rw [← hQ.2 g g⁻¹ q, mul_inv_cancel, hQ.1 q]
/-- Induced `ℂ`-linear map between unitary Howe quotients induced by a form-intertwining linear
operator `T : W₁ →ₗ[ℂ] W₂`. -/
def howeLiftMap {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂]
    (B₁ : W₁ → W₁ → ℂ) (hH₁ : IsThetaHerm B₁) (hP₁ : IsThetaPSD B₁)
    (B₂ : W₂ → W₂ → ℂ) (hH₂ : IsThetaHerm B₂) (hP₂ : IsThetaPSD B₂)
    (T : W₁ →ₗ[ℂ] W₂) (hT : ∀ u v : W₁, B₂ (T u) (T v) = B₁ u v) :
    (W₁ ⧸ radicalSub B₁ hH₁ hP₁) →ₗ[ℂ] (W₂ ⧸ radicalSub B₂ hH₂ hP₂) :=
  Submodule.mapQ (radicalSub B₁ hH₁ hP₁) (radicalSub B₂ hH₂ hP₂) T (fun w hw ↦ by
    change B₂ (T w) (T w) = 0
    rwa [hT w w])
/-- Any form-preserving linear map `T : W₁ →ₗ[ℂ] W₂` descends to an injective isometric embedding
between the unitary Howe quotients, intertwining `howeLiftQuot` whenever `T` is `G'`-equivariant. -/
theorem howeLiftMap_inj_isom {G' W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂]
    (B₁ : W₁ → W₁ → ℂ) (hH₁ : IsThetaHerm B₁) (hP₁ : IsThetaPSD B₁)
    (B₂ : W₂ → W₂ → ℂ) (hH₂ : IsThetaHerm B₂) (hP₂ : IsThetaPSD B₂)
    {ρ₁ : G' → (W₁ →ₗ[ℂ] W₁)} (hPres₁ : IsHowePres B₁ ρ₁)
    {ρ₂ : G' → (W₂ →ₗ[ℂ] W₂)} (hPres₂ : IsHowePres B₂ ρ₂)
    (T : W₁ →ₗ[ℂ] W₂) (hT : ∀ u v : W₁, B₂ (T u) (T v) = B₁ u v)
    (hInter : ∀ (g : G') (w : W₁), T (ρ₁ g w) = ρ₂ g (T w)) :
    Function.Injective (howeLiftMap B₁ hH₁ hP₁ B₂ hH₂ hP₂ T hT) ∧
      (∀ q₁ q₂ : W₁ ⧸ radicalSub B₁ hH₁ hP₁,
        unitaryQuotForm B₂ hH₂ hP₂
          (howeLiftMap B₁ hH₁ hP₁ B₂ hH₂ hP₂ T hT q₁)
          (howeLiftMap B₁ hH₁ hP₁ B₂ hH₂ hP₂ T hT q₂) =
          unitaryQuotForm B₁ hH₁ hP₁ q₁ q₂) ∧
      ∀ (g : G') (q : W₁ ⧸ radicalSub B₁ hH₁ hP₁),
        howeLiftMap B₁ hH₁ hP₁ B₂ hH₂ hP₂ T hT (howeLiftQuot B₁ hH₁ hP₁ ρ₁ hPres₁ g q) =
          howeLiftQuot B₂ hH₂ hP₂ ρ₂ hPres₂ g (howeLiftMap B₁ hH₁ hP₁ B₂ hH₂ hP₂ T hT q) := by
  have hisom : ∀ q₁ q₂ : W₁ ⧸ radicalSub B₁ hH₁ hP₁,
      unitaryQuotForm B₂ hH₂ hP₂
        (howeLiftMap B₁ hH₁ hP₁ B₂ hH₂ hP₂ T hT q₁)
        (howeLiftMap B₁ hH₁ hP₁ B₂ hH₂ hP₂ T hT q₂) =
        unitaryQuotForm B₁ hH₁ hP₁ q₁ q₂ :=
    fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ (fun u v ↦ hT u v)
  refine ⟨?_, hisom, fun g q ↦ Quotient.inductionOn q (fun w ↦ ?_)⟩
  · intro q₁ q₂ hEq
    have hsub : howeLiftMap B₁ hH₁ hP₁ B₂ hH₂ hP₂ T hT (q₁ - q₂) = 0 := by
      rw [map_sub, hEq, sub_self]
    have hform0 : unitaryQuotForm B₁ hH₁ hP₁ (q₁ - q₂) (q₁ - q₂) = 0 := by
      rw [← hisom (q₁ - q₂) (q₁ - q₂), hsub]
      exact ((unitaryQuotForm_definite B₂ hH₂ hP₂).2.2 0).2 rfl
    exact sub_eq_zero.1 (((unitaryQuotForm_definite B₁ hH₁ hP₁).2.2 (q₁ - q₂)).1 hform0)
  · change Submodule.Quotient.mk (T (ρ₁ g w)) = Submodule.Quotient.mk (ρ₂ g (T w))
    rw [hInter g w]
/-- An endomorphism `T : W →ₗ[ℂ] W` is genuinely non-scalar when for every scalar `c : ℂ` there
exists a vector `w : W` with `T w ≠ c • w`. -/
def IsDualNonscal {W : Type*} [AddCommGroup W] [Module ℂ W] (T : W →ₗ[ℂ] W) : Prop :=
  ∀ c : ℂ, ∃ w : W, T w ≠ c • w
/-- Diagonal real-weighted Hermitian sesquilinear form on `Fin n → ℂ`:
`thetaFormWeight wt u v = ∑ i, wt i * u i * conj (v i)`. -/
def thetaFormWeight {n : ℕ} (wt : Fin n → ℝ) (u v : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, (wt i : ℂ) * u i * starRingEnd ℂ (v i)
/-- Every real-weighted pairing `thetaFormWeight wt` on `Fin n → ℂ` is Hermitian sesquilinear. -/
theorem thetaFormWeight_herm {n : ℕ} (wt : Fin n → ℝ) :
    IsThetaHerm (thetaFormWeight wt) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u₁ u₂ v
    simp only [thetaFormWeight, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  · intro c u v
    simp only [thetaFormWeight, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  · intro u v
    simp only [thetaFormWeight, map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

private lemma weighted_diag_eq {n : ℕ} (wt : Fin n → ℝ) (v : Fin n → ℂ) :
    thetaFormWeight wt v v = ((∑ i : Fin n, wt i * Complex.normSq (v i) : ℝ) : ℂ) := by
  rw [thetaFormWeight, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul]

private lemma weighted_single_sum {n : ℕ} (wt : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, wt j * Complex.normSq ((Pi.single i (1 : ℂ) : Fin n → ℂ) j)) = wt i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))
/-- `thetaFormWeight wt` is positive semidefinite iff `∀ i, 0 ≤ wt i`, and when nonnegative it is
nonvanishing iff `∃ i, 0 < wt i`. -/
theorem thetaFormWeight_psd_iff {n : ℕ} (wt : Fin n → ℝ) :
    (IsThetaPSD (thetaFormWeight wt) ↔ ∀ i : Fin n, 0 ≤ wt i) ∧
      ((∀ i : Fin n, 0 ≤ wt i) →
        (IsThetaNonzero (thetaFormWeight wt) ↔ ∃ i : Fin n, 0 < wt i)) := by
  refine ⟨⟨?_, ?_⟩, fun hwt ↦ ⟨?_, ?_⟩⟩
  · intro hP i
    have hdiag := (hP (Pi.single i 1)).1
    rwa [weighted_diag_eq, Complex.ofReal_re, weighted_single_sum] at hdiag
  · intro hwt v
    rw [weighted_diag_eq, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hwt i) (Complex.normSq_nonneg (v i))), rfl⟩
  · rintro ⟨v, hv⟩
    rw [weighted_diag_eq, Complex.ofReal_re] at hv
    by_contra! hall
    have hsum0 : (∑ i : Fin n, wt i * Complex.normSq (v i)) = 0 :=
      Finset.sum_eq_zero (fun i _ ↦ by rw [le_antisymm (hall i) (hwt i), zero_mul])
    linarith
  · rintro ⟨i, hi⟩
    refine ⟨Pi.single i 1, ?_⟩
    rwa [weighted_diag_eq, Complex.ofReal_re, weighted_single_sum]
/-- Radical vectors of `thetaFormWeight wt` are precisely the vectors vanishing on every
coordinate with strictly positive weight. -/
theorem radicalSub_weight_iff {n : ℕ} {wt : Fin n → ℝ}
    (hP : IsThetaPSD (thetaFormWeight wt)) (v : Fin n → ℂ) :
    v ∈ radicalSub (thetaFormWeight wt) (thetaFormWeight_herm wt) hP ↔
      ∀ i : Fin n, 0 < wt i → v i = 0 := by
  have hwt := (thetaFormWeight_psd_iff wt).1.1 hP
  rw [radicalSub_mem_iff, weighted_diag_eq, Complex.ofReal_eq_zero]
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (hwt i) (Complex.normSq_nonneg (v i)))]
  constructor
  · intro hall i hpos
    rcases mul_eq_zero.1 (hall i (Finset.mem_univ i)) with hw0 | hns0
    · linarith
    · exact Complex.normSq_eq_zero.1 hns0
  · intro hvan i _
    by_cases hpos : 0 < wt i
    · rw [hvan i hpos, map_zero, mul_zero]
    · rw [le_antisymm (not_lt.1 hpos) (hwt i), zero_mul]
/-- Diagonal unitary phase operator on `Fin n → ℂ` acting coordinatewise by `exp (θ i * I)`. -/
def dualHoweDiag {n : ℕ} (θ : Fin n → ℝ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v i := Complex.exp ((θ i : ℂ) * Complex.I) * v i
  map_add' u v := by
    ext i
    simp [mul_add]
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Coordinate evaluation of `dualHoweDiag θ`. -/
@[scoped simp] theorem dualHoweDiag_apply {n : ℕ} (θ : Fin n → ℝ) (v : Fin n → ℂ) (i : Fin n) :
    dualHoweDiag θ v i = Complex.exp ((θ i : ℂ) * Complex.I) * v i :=
  rfl

private lemma exp_mul_conj_one (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) * starRingEnd ℂ (Complex.exp ((x : ℂ) * Complex.I)) = 1 := by
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero]
/-- `dualHoweDiag` preserves `thetaFormWeight wt`, satisfies additive group-action laws, and acts
on standard basis vectors `Pi.single i 1` with eigenvalue `exp (θ i * I)`. -/
theorem dualHoweDiag_unitary {n : ℕ} (wt θ₁ θ₂ : Fin n → ℝ) (i : Fin n) :
    IsHowePres (thetaFormWeight wt) dualHoweDiag ∧
      dualHoweDiag (θ₁ + θ₂) = (dualHoweDiag θ₁).comp (dualHoweDiag θ₂) ∧
      dualHoweDiag θ₁ (Pi.single i 1) =
        Complex.exp ((θ₁ i : ℂ) * Complex.I) • (Pi.single i 1 : Fin n → ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ u v
    simp only [thetaFormWeight, dualHoweDiag_apply, map_mul]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    calc
      (wt j : ℂ) * (Complex.exp ((θ j : ℂ) * Complex.I) * u j) *
          (starRingEnd ℂ (Complex.exp ((θ j : ℂ) * Complex.I)) * starRingEnd ℂ (v j)) =
        (Complex.exp ((θ j : ℂ) * Complex.I) *
            starRingEnd ℂ (Complex.exp ((θ j : ℂ) * Complex.I))) *
          ((wt j : ℂ) * u j * starRingEnd ℂ (v j)) := by ring
      _ = (wt j : ℂ) * u j * starRingEnd ℂ (v j) := by
        rw [exp_mul_conj_one (θ j), one_mul]
  · ext v j
    simp only [dualHoweDiag_apply, Pi.add_apply, Complex.ofReal_add, add_mul,
      Complex.exp_add, LinearMap.comp_apply]
    ring
  · ext j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [Pi.single_eq_of_ne hji]
/-- Whenever two coordinates carry distinct unit-circle phases, `dualHoweDiag θ` is genuinely
non-scalar on `Fin n → ℂ`. -/
theorem dualHoweDiag_nonscal {n : ℕ} {θ : Fin n → ℝ} {i j : Fin n}
    (hph : Complex.exp ((θ i : ℂ) * Complex.I) ≠ Complex.exp ((θ j : ℂ) * Complex.I)) :
    IsDualNonscal (dualHoweDiag θ) := by
  intro c
  by_cases hci : c = Complex.exp ((θ i : ℂ) * Complex.I)
  · refine ⟨Pi.single j 1, fun hEq ↦ ?_⟩
    have hj := congrFun hEq j
    simp only [dualHoweDiag_apply, Pi.smul_apply, Pi.single_eq_same, mul_one, smul_eq_mul] at hj
    exact hph (hci.symm.trans hj.symm)
  · refine ⟨Pi.single i 1, fun hEq ↦ ?_⟩
    have hi := congrFun hEq i
    simp only [dualHoweDiag_apply, Pi.smul_apply, Pi.single_eq_same, mul_one, smul_eq_mul] at hi
    exact hci hi.symm
/-- Whenever two positively weighted coordinates carry distinct phases, the induced Howe quotient
operator of `dualHoweDiag θ` is also genuinely non-scalar. -/
theorem dualHoweDiag_quot_nonscal {n : ℕ} {wt : Fin n → ℝ}
    (hP : IsThetaPSD (thetaFormWeight wt)) {θ : Fin n → ℝ} {i j : Fin n}
    (hwi : 0 < wt i) (hwj : 0 < wt j)
    (hph : Complex.exp ((θ i : ℂ) * Complex.I) ≠ Complex.exp ((θ j : ℂ) * Complex.I)) :
    IsDualNonscal
      (howeLiftQuot (thetaFormWeight wt) (thetaFormWeight_herm wt) hP
        dualHoweDiag (dualHoweDiag_unitary wt 0 0 i).1 θ) := by
  intro c
  by_cases hci : c = Complex.exp ((θ i : ℂ) * Complex.I)
  · refine ⟨Submodule.Quotient.mk (Pi.single j 1), fun hEq ↦ ?_⟩
    rw [howeLiftQuot_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hEq
    have hrad := (radicalSub_weight_iff hP _).1 hEq j hwj
    simp only [Pi.sub_apply, dualHoweDiag_apply, Pi.smul_apply, Pi.single_eq_same,
      mul_one, smul_eq_mul, sub_eq_zero] at hrad
    exact hph (hci.symm.trans hrad.symm)
  · refine ⟨Submodule.Quotient.mk (Pi.single i 1), fun hEq ↦ ?_⟩
    rw [howeLiftQuot_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hEq
    have hrad := (radicalSub_weight_iff hP _).1 hEq i hwi
    simp only [Pi.sub_apply, dualHoweDiag_apply, Pi.smul_apply, Pi.single_eq_same,
      mul_one, smul_eq_mul, sub_eq_zero] at hrad
    exact hci hrad.symm
/-- Unitary coordinate-permutation operator on `Fin n → ℂ` given by `(dualHowePerm σ v) i =
v (σ.symm i)`. -/
def dualHowePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v i := v (σ.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Coordinate evaluation of `dualHowePerm σ`. -/
@[scoped simp] theorem dualHowePerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (v : Fin n → ℂ) (i : Fin n) :
    dualHowePerm σ v i = v (σ.symm i) :=
  rfl
/-- `dualHowePerm` defines a group representation of `Equiv.Perm (Fin n)`, transports weights
isometrically via `wt ∘ σ.symm`, and is genuinely non-scalar whenever `σ i ≠ i`. -/
theorem dualHowePerm_unitary {n : ℕ} (wt : Fin n → ℝ) {σ : Equiv.Perm (Fin n)}
    {i : Fin n} (hi : σ i ≠ i) :
    IsHoweRep (dualHowePerm (n := n)) ∧
      (∀ u v : Fin n → ℂ,
        thetaFormWeight (fun j ↦ wt (σ.symm j)) (dualHowePerm σ u) (dualHowePerm σ v) =
          thetaFormWeight wt u v) ∧
      IsDualNonscal (dualHowePerm σ) := by
  refine ⟨⟨fun _ ↦ rfl, fun σ₁ σ₂ v ↦ ?_⟩, ?_, ?_⟩
  · ext j
    simp [Equiv.Perm.mul_def]
  · intro u v
    simp only [thetaFormWeight, dualHowePerm_apply]
    exact Equiv.sum_comp σ.symm (fun j : Fin n ↦ (wt j : ℂ) * u j * starRingEnd ℂ (v j))
  · intro c
    refine ⟨Pi.single i 1, fun hEq ↦ ?_⟩
    have h_at_sigma := congrFun hEq (σ i)
    simp only [dualHowePerm_apply, Equiv.symm_apply_apply, Pi.single_eq_same, Pi.smul_apply,
      Pi.single_eq_of_ne hi, smul_zero] at h_at_sigma
    exact one_ne_zero h_at_sigma

/-! ### 3. Minimal `K`-Type Degree Shifts and Howe Duality Inequivalence -/

/-- Left `U(r)` minimal `K`-type degree shift `a + (r - q)` (for `q ≤ r`). -/
def howeLiftLeft (q r a : ℕ) : ℕ := a + (r - q)
/-- Right `U(r)` minimal `K`-type degree shift `b + (r - p)` (for `p ≤ r`). -/
def howeLiftRight (p r b : ℕ) : ℕ := b + (r - p)
/-- Shifted `U(r) × U(r)` minimal `K`-type bidegree `(a + (r - q), b + (r - p))`. -/
def kTypeShift (p q r : ℕ) (ab : ℕ × ℕ) : ℕ × ℕ := (howeLiftLeft q r ab.1, howeLiftRight p r ab.2)
/-- Total shifted `U(r) × U(r)` harmonic degree `(a + (r - q)) + (b + (r - p))`. -/
def howeLiftDeg (p q r : ℕ) (ab : ℕ × ℕ) : ℕ := howeLiftLeft q r ab.1 + howeLiftRight p r ab.2
/-- First component of `kTypeShift`. -/
@[scoped simp] theorem kTypeShift_fst (p q r : ℕ) (ab : ℕ × ℕ) :
    (kTypeShift p q r ab).1 = howeLiftLeft q r ab.1 := rfl
/-- Second component of `kTypeShift`. -/
@[scoped simp] theorem kTypeShift_snd (p q r : ℕ) (ab : ℕ × ℕ) :
    (kTypeShift p q r ab).2 = howeLiftRight p r ab.2 := rfl
/-- Stable-range total degree `a + b + (2 * r - (p + q))` and central difference shift by `p - q`
when `p + q ≤ r`. -/
theorem kTypeShift_stable_eq {p q r : ℕ} (hpq : p + q ≤ r) (ab : ℕ × ℕ) :
    howeLiftDeg p q r ab = ab.1 + ab.2 + (2 * r - (p + q)) ∧
      (howeLiftLeft q r ab.1 : ℤ) - (howeLiftRight p r ab.2 : ℤ) =
        ((ab.1 : ℤ) - (ab.2 : ℤ)) + ((p : ℤ) - (q : ℤ)) := by
  dsimp [howeLiftDeg, howeLiftLeft, howeLiftRight]
  exact ⟨by omega, by omega⟩
/-- Injectivity of `ab ↦ kTypeShift p q r ab` whenever `p ≤ r` and `q ≤ r`. -/
theorem kTypeShift_injective {p q r : ℕ} (hp : p ≤ r) (hq : q ≤ r) (ab₁ ab₂ : ℕ × ℕ) :
    Function.Injective (kTypeShift p q r) ∧
      (kTypeShift p q r ab₁ = kTypeShift p q r ab₂ ↔ ab₁ = ab₂) := by
  have hinj : Function.Injective (kTypeShift p q r) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
    have h1 : a₁ + (r - q) + q = a₂ + (r - q) + q := congrArg (· + q) (congrArg Prod.fst hEq)
    have h2 : b₁ + (r - p) + p = b₂ + (r - p) + p := congrArg (· + p) (congrArg Prod.snd hEq)
    rw [Nat.add_assoc, Nat.sub_add_cancel hq, Nat.add_assoc, Nat.sub_add_cancel hq] at h1
    rw [Nat.add_assoc, Nat.sub_add_cancel hp, Nat.add_assoc, Nat.sub_add_cancel hp] at h2
    exact Prod.ext (Nat.add_right_cancel h1) (Nat.add_right_cancel h2)
  exact ⟨hinj, hinj.eq_iff⟩
/-- Unitary character `exp ((k₁ * θ₁ + k₂ * θ₂) * I)` of the compact center `ℝ × ℝ` of
`U(r) × U(r)`. -/
def dualHoweChar (kw : ℕ × ℕ) (θ : ℝ × ℝ) : ℂ :=
  Complex.exp ((((kw.1 : ℝ) * θ.1 + (kw.2 : ℝ) * θ.2 : ℝ) : ℂ) * Complex.I)
/-- Homomorphism and unit-norm properties of `dualHoweChar`. -/
theorem dualHoweChar_props (kw : ℕ × ℕ) (θ₁ θ₂ : ℝ × ℝ) :
    dualHoweChar kw (0, 0) = 1 ∧
      dualHoweChar kw (θ₁ + θ₂) = dualHoweChar kw θ₁ * dualHoweChar kw θ₂ ∧
      ‖dualHoweChar kw θ₁‖ = 1 := by
  refine ⟨by simp [dualHoweChar], ?_,
    Complex.norm_exp_ofReal_mul_I ((kw.1 : ℝ) * θ₁.1 + (kw.2 : ℝ) * θ₁.2)⟩
  simp only [dualHoweChar, Prod.fst_add, Prod.snd_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma pi_div_diff_step {k l : ℕ} (hne : k ≠ l) :
    (k : ℝ) * (Real.pi / ((k : ℝ) - (l : ℝ))) =
      (l : ℝ) * (Real.pi / ((k : ℝ) - (l : ℝ))) + Real.pi := by
  have hd : (k : ℝ) - (l : ℝ) ≠ 0 :=
    fun hsub ↦ hne (Nat.cast_injective (sub_eq_zero.1 hsub))
  field_simp [hd]
  ring

private lemma exp_add_pi_false (x : ℝ)
    (hEq : Complex.exp (((x + Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I)) : False := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one] at hEq
  have htwo : (2 : ℂ) * Complex.exp ((x : ℂ) * Complex.I) = 0 := by linear_combination -hEq
  rcases mul_eq_zero.1 htwo with h20 | hexp0
  · norm_num at h20
  · exact Complex.exp_ne_zero _ hexp0
/-- Two bidegrees `kw₁, kw₂ : ℕ × ℕ` define the same character on `ℝ × ℝ` iff `kw₁ = kw₂`. -/
theorem dualHoweChar_eq_iff (kw₁ kw₂ : ℕ × ℕ) :
    (∀ θ : ℝ × ℝ, dualHoweChar kw₁ θ = dualHoweChar kw₂ θ) ↔ kw₁ = kw₂ := by
  constructor
  · intro hall
    rcases kw₁ with ⟨k₁, k₂⟩
    rcases kw₂ with ⟨l₁, l₂⟩
    have hfst : k₁ = l₁ := by
      by_contra hne
      have hθ := hall (Real.pi / ((k₁ : ℝ) - (l₁ : ℝ)), 0)
      dsimp [dualHoweChar] at hθ
      simp only [mul_zero, add_zero] at hθ
      rw [pi_div_diff_step hne] at hθ
      exact exp_add_pi_false _ hθ
    have hsnd : k₂ = l₂ := by
      by_contra hne
      have hθ := hall (0, Real.pi / ((k₂ : ℝ) - (l₂ : ℝ)))
      dsimp [dualHoweChar] at hθ
      simp only [mul_zero, zero_add] at hθ
      rw [pi_div_diff_step hne] at hθ
      exact exp_add_pi_false _ hθ
    rw [hfst, hsnd]
  · rintro rfl _
    rfl
/-- Nonzero eigenvector of bidegree `kw : ℕ × ℕ` for a compact-center action `τ`. -/
def IsDualEigen {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : ℝ × ℝ → (V →ₗ[ℂ] V)) (kw : ℕ × ℕ) (v : V) : Prop :=
  v ≠ 0 ∧ ∀ θ : ℝ × ℝ, τ θ v = dualHoweChar kw θ • v
/-- Linear `K'`-center equivalence between two complex representation spaces. -/
def IsDualEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (τ₁ : ℝ × ℝ → (V₁ →ₗ[ℂ] V₁)) (τ₂ : ℝ × ℝ → (V₂ →ₗ[ℂ] V₂)) : Prop :=
  ∃ Φ : V₁ ≃ₗ[ℂ] V₂, ∀ (θ : ℝ × ℝ) (v : V₁), Φ (τ₁ θ v) = τ₂ θ (Φ v)
/-- Non-radical `kw`-eigenvectors descend to nonzero `kw`-eigenvectors on the Howe quotient, and
eigenvectors for distinct bidegrees `kw₁ ≠ kw₂` are `B`-orthogonal. -/
theorem dualHowe_eigen_orthog {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : W → W → ℂ) (hH : IsThetaHerm B) (hP : IsThetaPSD B)
    (ρ : ℝ × ℝ → (W →ₗ[ℂ] W)) (hPres : IsHowePres B ρ)
    {kw₁ kw₂ : ℕ × ℕ} (hne : kw₁ ≠ kw₂) {w₁ w₂ : W}
    (hw₁_rad : w₁ ∉ radicalSub B hH hP)
    (h₁ : ∀ θ : ℝ × ℝ, ρ θ w₁ = dualHoweChar kw₁ θ • w₁)
    (h₂ : ∀ θ : ℝ × ℝ, ρ θ w₂ = dualHoweChar kw₂ θ • w₂) :
    IsDualEigen (howeLiftQuot B hH hP ρ hPres) kw₁ (Submodule.Quotient.mk w₁) ∧
      B w₁ w₂ = 0 := by
  refine ⟨⟨fun hmk0 ↦ hw₁_rad ((Submodule.Quotient.mk_eq_zero (radicalSub B hH hP)).1 hmk0),
    fun θ ↦ by rw [howeLiftQuot_mk, h₁ θ, Submodule.Quotient.mk_smul]⟩, ?_⟩
  have hnot_all : ¬ ∀ θ : ℝ × ℝ, dualHoweChar kw₁ θ = dualHoweChar kw₂ θ :=
    fun hall ↦ hne ((dualHoweChar_eq_iff kw₁ kw₂).1 hall)
  push Not at hnot_all
  rcases hnot_all with ⟨θ, hθ⟩
  have hinv := hPres θ w₁ w₂
  rw [h₁ θ, h₂ θ, hH.2.1, (thetaForm_right_sesq hH _ _ _ 0).2] at hinv
  have hunit : dualHoweChar kw₂ θ * starRingEnd ℂ (dualHoweChar kw₂ θ) = 1 :=
    exp_mul_conj_one ((kw₂.1 : ℝ) * θ.1 + (kw₂.2 : ℝ) * θ.2)
  have hprod_ne : dualHoweChar kw₁ θ * starRingEnd ℂ (dualHoweChar kw₂ θ) ≠ 1 := by
    intro h1
    apply hθ
    calc
      dualHoweChar kw₁ θ =
          (dualHoweChar kw₁ θ * starRingEnd ℂ (dualHoweChar kw₂ θ)) * dualHoweChar kw₂ θ := by
        rw [mul_assoc, mul_comm (starRingEnd ℂ _) _, hunit, mul_one]
      _ = dualHoweChar kw₂ θ := by rw [h1, one_mul]
  have hzero : (dualHoweChar kw₁ θ * starRingEnd ℂ (dualHoweChar kw₂ θ) - 1) * B w₁ w₂ = 0 := by
    linear_combination hinv
  rcases mul_eq_zero.1 hzero with hsub0 | hB0
  · exact False.elim (hprod_ne (sub_eq_zero.1 hsub0))
  · exact hB0
/-- Every `K'`-equivariant linear equivalence transports `kw`-eigenvectors to `kw`-eigenvectors. -/
theorem dualHowe_equiv_eigen {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    {τ₁ : ℝ × ℝ → (V₁ →ₗ[ℂ] V₁)} {τ₂ : ℝ × ℝ → (V₂ →ₗ[ℂ] V₂)}
    (Φ : V₁ ≃ₗ[ℂ] V₂) (hInter : ∀ (θ : ℝ × ℝ) (v : V₁), Φ (τ₁ θ v) = τ₂ θ (Φ v))
    {kw : ℕ × ℕ} {v : V₁} (hv : IsDualEigen τ₁ kw v) :
    IsDualEigen τ₂ kw (Φ v) :=
  ⟨fun h0 ↦ hv.1 (Φ.injective (h0.trans (map_zero Φ).symm)),
    fun θ ↦ by rw [← hInter θ v, hv.2 θ, map_smul]⟩
/-- Concrete 2-dimensional unitary Howe model representation associated to `(p, q, r)` and minimal
`U(p, q)` bidegree `ab = (a, b)`: coordinate `0` carries shifted minimal `K`-type
`kTypeShift p q r ab`, and coordinate `1` carries harmonic step
`(howeLiftLeft q r ab.1 + 1, howeLiftRight p r ab.2 + 1)`. -/
def dualHoweRep (p q r : ℕ) (ab : ℕ × ℕ) (θ : ℝ × ℝ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  dualHoweDiag
    ![(howeLiftLeft q r ab.1 : ℝ) * θ.1 + (howeLiftRight p r ab.2 : ℝ) * θ.2,
      ((howeLiftLeft q r ab.1 + 1 : ℕ) : ℝ) * θ.1 +
        ((howeLiftRight p r ab.2 + 1 : ℕ) : ℝ) * θ.2]
/-- `dualHoweRep p q r ab` (`p ≤ r`, `q ≤ r`) preserves `thetaFormWeight ![1, 2]`, satisfies
additive group laws, and acts non-scalarly at `θ = (π, 0)`. -/
theorem dualHoweRep_unitary {p q r : ℕ} (hp : p ≤ r) (hq : q ≤ r) (ab : ℕ × ℕ) :
    IsHowePres (thetaFormWeight ![1, 2]) (dualHoweRep p q r ab) ∧
      (∀ θ₁ θ₂ : ℝ × ℝ,
        dualHoweRep p q r ab (θ₁ + θ₂) =
          (dualHoweRep p q r ab θ₁).comp (dualHoweRep p q r ab θ₂)) ∧
      IsDualNonscal (dualHoweRep p q r ab (Real.pi, 0)) := by
  refine ⟨fun _ u v ↦ (dualHoweDiag_unitary ![1, 2] 0 0 0).1 _ u v, ?_, ?_⟩
  · intro θ₁ θ₂
    ext v i
    fin_cases i
    · simp only [dualHoweRep, dualHoweDiag_apply, Prod.fst_add, Prod.snd_add, LinearMap.comp_apply,
        howeLiftLeft, howeLiftRight, Nat.cast_add, Nat.cast_sub hq, Nat.cast_sub hp]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp only [dualHoweRep, dualHoweDiag_apply, Prod.fst_add, Prod.snd_add, LinearMap.comp_apply]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
  · refine dualHoweDiag_nonscal (i := 0) (j := 1) ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    intro hEq
    have hstep : (((howeLiftLeft q r ab.1 + 1 : ℕ) : ℝ) * Real.pi) =
        (howeLiftLeft q r ab.1 : ℝ) * Real.pi + Real.pi := by
      push_cast
      ring
    rw [hstep] at hEq
    exact exp_add_pi_false _ hEq.symm
/-- Exact `K'`-bidegree spectrum of `dualHoweRep p q r ab` on `Fin 2 → ℂ` (`p ≤ r`, `q ≤ r`). -/
theorem dualHoweRep_eigen_iff {p q r : ℕ} (hp : p ≤ r) (hq : q ≤ r) (ab kw : ℕ × ℕ) :
    (∃ v : Fin 2 → ℂ, IsDualEigen (dualHoweRep p q r ab) kw v) ↔
      kw = kTypeShift p q r ab ∨
        kw = (howeLiftLeft q r ab.1 + 1, howeLiftRight p r ab.2 + 1) := by
  constructor
  · rintro ⟨v, hv_ne, hv_eig⟩
    by_cases hv0 : v 0 ≠ 0
    · left
      symm
      rw [← dualHoweChar_eq_iff]
      intro θ
      have h0 := congrFun (hv_eig θ) 0
      simp only [dualHoweRep, dualHoweDiag_apply, Pi.smul_apply, smul_eq_mul] at h0
      exact mul_right_cancel₀ hv0 h0
    · push Not at hv0
      have hv1 : v 1 ≠ 0 := by
        intro hv1_0
        apply hv_ne
        ext i
        fin_cases i
        · exact hv0
        · exact hv1_0
      right
      symm
      rw [← dualHoweChar_eq_iff]
      intro θ
      have h1 := congrFun (hv_eig θ) 1
      simp only [dualHoweRep, dualHoweDiag_apply, Pi.smul_apply, smul_eq_mul] at h1
      exact mul_right_cancel₀ hv1 h1
  · rintro (rfl | rfl)
    · refine ⟨Pi.single 0 1, fun h0 ↦ by simpa using congrFun h0 0, fun θ ↦ ?_⟩
      ext i
      fin_cases i
      · simp [dualHoweRep, dualHoweChar, howeLiftLeft, howeLiftRight,
          Nat.cast_sub hq, Nat.cast_sub hp]
      · simp [dualHoweRep]
    · refine ⟨Pi.single 1 1, fun h0 ↦ by simpa using congrFun h0 1, fun θ ↦ ?_⟩
      ext i
      fin_cases i
      · simp [dualHoweRep]
      · simp [dualHoweRep, dualHoweChar]
/-- Howe duality injectivity on `dualHoweRep` (`p ≤ r`, `q ≤ r`): two shifted `U(r) × U(r)` model
lifts are `K'`-center equivalent if and only if their underlying `U(p, q)` parameters coincide. -/
theorem dualHoweRep_equiv_iff {p q r : ℕ} (hp : p ≤ r) (hq : q ≤ r) (ab₁ ab₂ : ℕ × ℕ) :
    IsDualEquiv (dualHoweRep p q r ab₁) (dualHoweRep p q r ab₂) ↔ ab₁ = ab₂ := by
  constructor
  · rintro ⟨Φ, hInter⟩
    obtain ⟨v₁, hv₁⟩ := (dualHoweRep_eigen_iff hp hq ab₁ (kTypeShift p q r ab₁)).2 (Or.inl rfl)
    have hmem₁ := (dualHoweRep_eigen_iff hp hq ab₂ (kTypeShift p q r ab₁)).1
      ⟨Φ v₁, dualHowe_equiv_eigen Φ hInter hv₁⟩
    obtain ⟨v₂, hv₂⟩ := (dualHoweRep_eigen_iff hp hq ab₂ (kTypeShift p q r ab₂)).2 (Or.inl rfl)
    have hSym : ∀ (θ : ℝ × ℝ) (w : Fin 2 → ℂ),
        Φ.symm (dualHoweRep p q r ab₂ θ w) = dualHoweRep p q r ab₁ θ (Φ.symm w) :=
      fun θ w ↦ Φ.injective (by rw [Φ.apply_symm_apply, hInter θ (Φ.symm w), Φ.apply_symm_apply])
    have hmem₂ := (dualHoweRep_eigen_iff hp hq ab₁ (kTypeShift p q r ab₂)).1
      ⟨Φ.symm v₂, dualHowe_equiv_eigen Φ.symm hSym hv₂⟩
    rcases hmem₁ with hEq | hStep₁
    · exact (kTypeShift_injective hp hq ab₁ ab₂).1 hEq
    · rcases hmem₂ with hEq' | hStep₂
      · exact ((kTypeShift_injective hp hq ab₂ ab₁).1 hEq').symm
      · exfalso
        have hf₁ := congrArg Prod.fst hStep₁
        have hf₂ := congrArg Prod.fst hStep₂
        simp only [kTypeShift_fst] at hf₁ hf₂
        omega
  · rintro rfl
    exact ⟨LinearEquiv.refl ℂ (Fin 2 → ℂ), fun _ _ ↦ rfl⟩
/-- Stable-range Howe lift inequivalence: for `2 ≤ p + q ≤ r`, distinct `U(p, q)` minimal `K`-type
parameters `ab₁ ≠ ab₂` yield inequivalent unitary `U(r) × U(r)` model representations. -/
theorem dualHoweRep_inequiv {p q r : ℕ} (hm : 2 ≤ p + q) (hpq : p + q ≤ r)
    {ab₁ ab₂ : ℕ × ℕ} (hne : ab₁ ≠ ab₂) :
    ¬ IsDualEquiv (dualHoweRep p q r ab₁) (dualHoweRep p q r ab₂) ∧
      howeLiftDeg p q r ab₁ = ab₁.1 + ab₁.2 + (2 * r - (p + q)) ∧ 2 ≤ p + q :=
  ⟨by rwa [dualHoweRep_equiv_iff (by omega) (by omega)], (kTypeShift_stable_eq hpq ab₁).1, hm⟩

/-! ### 4. Siegel-Weil Evaluation Points, Singular Rank Invariants, and Li Theta Quotient Descent -/

/-- Normalized real Siegel-Weil evaluation point `s₀(r, m) = (m - r) / 2`. -/
def siegelWeilPt (r m : ℕ) : ℝ := ((m : ℝ) - (r : ℝ)) / 2
/-- Rational Siegel-Weil evaluation point `s₀,ℚ(r, m) = (m - r) / 2`. -/
def siegelWeilRat (r m : ℕ) : ℚ := ((m : ℚ) - (r : ℚ)) / 2
/-- Complex Siegel-Weil evaluation point `s₀,ℂ(r, m) = (m - r) / 2`. -/
def siegelWeilCpx (r m : ℕ) : ℂ := ((m : ℂ) - (r : ℂ)) / 2
/-- Li's complementary stable-range exponent parameter `r - (r - m) / 2` in `ℝ`. -/
def siegelWeilComp (r m : ℕ) : ℝ := (r : ℝ) - ((r : ℝ) - (m : ℝ)) / 2
/-- Siegel parabolic half-determinant modulus shift `r / 2` of `U(r, r)`. -/
def siegelWeilRho (r : ℕ) : ℝ := (r : ℝ) / 2
/-- Natural-number half-corank shift `(r - m) / 2` when `m ≤ r` and `r - m` is even. -/
def siegelWeilHalf (r m : ℕ) : ℕ := (r - m) / 2
/-- At the equal-rank boundary `m = r`, the Siegel-Weil evaluation point vanishes. -/
@[scoped simp] theorem siegelWeilPt_self (r : ℕ) : siegelWeilPt r r = 0 := by simp [siegelWeilPt]
/-- Exact algebraic identities relating `siegelWeilComp`, `siegelWeilPt`, and `siegelWeilRho`:
`r - (r - m) / 2 = (r + m) / 2`, `(r + m) / 2 - r / 2 = m / 2`, `(m - r) / 2 + r / 2 = m / 2`,
and `siegelWeilComp r m - siegelWeilPt r m = r`. -/
theorem siegelWeil_identities (r m : ℕ) :
    siegelWeilComp r m = ((r : ℝ) + (m : ℝ)) / 2 ∧
      siegelWeilComp r m - siegelWeilRho r = (m : ℝ) / 2 ∧
      siegelWeilPt r m + siegelWeilRho r = (m : ℝ) / 2 ∧
      siegelWeilComp r m - siegelWeilPt r m = (r : ℝ) := by
  dsimp [siegelWeilComp, siegelWeilPt, siegelWeilRho]
  exact ⟨by ring, by ring, by ring, by ring⟩
/-- Compatibility of `siegelWeilRat`, `siegelWeilPt`, and `siegelWeilCpx` under `ℚ → ℝ → ℂ`,
together with sign characterizations `s₀ ≤ 0 ↔ m ≤ r` and `s₀ < 0 ↔ m < r`. -/
theorem siegelWeilPt_order_casts (r m : ℕ) :
    (siegelWeilRat r m : ℝ) = siegelWeilPt r m ∧
      (siegelWeilPt r m : ℂ) = siegelWeilCpx r m ∧
      (siegelWeilPt r m ≤ 0 ↔ m ≤ r) ∧
      (siegelWeilPt r m < 0 ↔ m < r) := by
  have hq : (siegelWeilRat r m : ℝ) = siegelWeilPt r m := by
    dsimp [siegelWeilRat, siegelWeilPt]
    push_cast
    rfl
  have hc : (siegelWeilPt r m : ℂ) = siegelWeilCpx r m := by
    dsimp [siegelWeilPt, siegelWeilCpx]
    push_cast
    rfl
  refine ⟨hq, hc, ?_, ?_⟩
  · dsimp [siegelWeilPt]
    constructor
    · intro hle
      have hmle : (m : ℝ) ≤ (r : ℝ) := by linarith
      exact Nat.cast_le.1 hmle
    · intro hmr
      have hmle : (m : ℝ) ≤ (r : ℝ) := Nat.cast_le.2 hmr
      linarith
  · dsimp [siegelWeilPt]
    constructor
    · intro hlt
      have hmlt : (m : ℝ) < (r : ℝ) := by linarith
      exact Nat.cast_lt.1 hmlt
    · intro hmr
      have hmlt : (m : ℝ) < (r : ℝ) := Nat.cast_lt.2 hmr
      linarith
/-- Under `m ≤ r` and the parity guard `Even (r - m)`, `siegelWeilPt` and `siegelWeilComp`
coincide with exact natural-number expressions in `siegelWeilHalf r m = (r - m) / 2`. -/
theorem siegelWeilPt_even_half {r m : ℕ} (hmr : m ≤ r) (hEven : Even (r - m)) :
    siegelWeilPt r m = -((siegelWeilHalf r m : ℕ) : ℝ) ∧
      siegelWeilComp r m = ((r - siegelWeilHalf r m : ℕ) : ℝ) := by
  rcases hEven with ⟨k, hk⟩
  have hshift : siegelWeilHalf r m = k := by
    dsimp [siegelWeilHalf]
    omega
  have hr_eq : (r : ℝ) = (m : ℝ) + 2 * (k : ℝ) := by
    exact_mod_cast (by omega : r = m + 2 * k)
  refine ⟨?_, ?_⟩
  · dsimp [siegelWeilPt]
    rw [hshift, hr_eq]
    ring
  · dsimp [siegelWeilComp]
    rw [hshift, Nat.cast_sub (by omega : k ≤ r), hr_eq]
    ring
/-- Sharpness of the `Even (r - m)` parity guard: whenever `m ≤ r` and `¬ Even (r - m)`,
`siegelWeilPt r m` differs strictly from `-((r - m) / 2 : ℕ)`. -/
theorem siegelWeilPt_odd_ne {r m : ℕ} (hmr : m ≤ r) (hNotEven : ¬ Even (r - m)) :
    siegelWeilPt r m ≠ -((siegelWeilHalf r m : ℕ) : ℝ) := by
  rcases Nat.not_even_iff_odd.1 hNotEven with ⟨k, hk⟩
  have hshift : siegelWeilHalf r m = k := by
    dsimp [siegelWeilHalf]
    omega
  have hr_eq : (r : ℝ) = (m : ℝ) + 2 * (k : ℝ) + 1 := by
    exact_mod_cast (by omega : r = m + 2 * k + 1)
  dsimp [siegelWeilPt]
  rw [hshift, hr_eq]
  intro hEq
  linarith
/-- Stable-range predicate `2 ≤ p + q ∧ p + q ≤ r` for J.-S. Li's unitary theta lifting. -/
def IsSingularRange (p q r : ℕ) : Prop := 2 ≤ p + q ∧ p + q ≤ r
/-- Singular Gelfand-Kirillov dimension `m * (2 * r - m)` of the `U(r, r)` theta lift (`m ≤ r`). -/
def singularRankDim (r m : ℕ) : ℕ := m * (2 * r - m)
/-- Maximal holomorphic/unipotent Gelfand-Kirillov dimension `r ^ 2` of `U(r, r)`. -/
def singularRankMax (r : ℕ) : ℕ := r ^ 2
/-- Determinantal rank deficit `r - m` below full Siegel rank `r`. -/
def singularRankGap (r m : ℕ) : ℕ := r - m
/-- At `m = 0`, `singularRankDim r 0` vanishes. -/
@[scoped simp] theorem singularRankDim_zero (r : ℕ) : singularRankDim r 0 = 0 := by
  simp [singularRankDim]
/-- At full rank `m = r`, `singularRankDim r r` equals `singularRankMax r = r ^ 2`. -/
@[scoped simp] theorem singularRankDim_self (r : ℕ) :
    singularRankDim r r = singularRankMax r := by
  dsimp [singularRankDim, singularRankMax]
  have hsub : 2 * r - r = r := by omega
  rw [hsub, sq]
/-- Un-truncated natural-number decomposition `m * (2 * r - m) + (r - m) ^ 2 = r ^ 2` and gap
identity `r ^ 2 - m * (2 * r - m) = (r - m) ^ 2` for `m ≤ r`. -/
theorem singularRank_gap_sq {r m : ℕ} (hmr : m ≤ r) :
    singularRankDim r m + singularRankGap r m ^ 2 = singularRankMax r ∧
      singularRankMax r - singularRankDim r m = (r - m) ^ 2 ∧
      singularRankDim r m ≤ singularRankMax r := by
  have hadd : singularRankDim r m + singularRankGap r m ^ 2 = singularRankMax r := by
    dsimp [singularRankDim, singularRankGap, singularRankMax]
    zify [hmr, (by omega : m ≤ 2 * r)]
    ring
  refine ⟨hadd, ?_, by omega⟩
  dsimp [singularRankGap] at hadd
  omega
/-- Full-rank coincidence `singularRankDim r m = r ^ 2 ↔ m = r` and strict singularity
`singularRankDim r m < r ^ 2 ↔ m < r` whenever `m ≤ r`. -/
theorem singularRankDim_max_iff {r m : ℕ} (hmr : m ≤ r) :
    (singularRankDim r m = singularRankMax r ↔ m = r) ∧
      (singularRankDim r m < singularRankMax r ↔ m < r) := by
  have hgap := singularRank_gap_sq hmr
  have heq : singularRankDim r m = singularRankMax r ↔ m = r := by
    constructor
    · intro hEq
      have hadd := hgap.1
      rw [hEq] at hadd
      have hcor0 : r - m = 0 := sq_eq_zero_iff.1 (by omega : singularRankGap r m ^ 2 = 0)
      omega
    · rintro rfl
      exact singularRankDim_self m
  refine ⟨heq, ?_⟩
  constructor
  · intro hlt
    have hne : m ≠ r := fun hEq ↦ lt_irrefl _ (by rwa [hEq, singularRankDim_self] at hlt)
    omega
  · intro hlt
    exact lt_of_le_of_ne hgap.2.2 (fun hEq ↦ absurd (heq.1 hEq) (by omega))
/-- Strict monotonicity of `singularRankDim r m` across `0 ≤ m₁ < m₂ ≤ r`. -/
theorem singularRankDim_mono {r m₁ m₂ : ℕ} (hlt : m₁ < m₂) (hm₂ : m₂ ≤ r) :
    singularRankDim r m₁ < singularRankDim r m₂ := by
  have hm₁ : m₁ ≤ r := le_of_lt (lt_of_lt_of_le hlt hm₂)
  have hadd₁ := (singularRank_gap_sq hm₁).1
  have hadd₂ := (singularRank_gap_sq hm₂).1
  have hcor_lt : singularRankGap r m₂ < singularRankGap r m₁ := by
    dsimp [singularRankGap]
    omega
  have hsq_lt : singularRankGap r m₂ ^ 2 < singularRankGap r m₁ ^ 2 := by nlinarith
  omega
/-- Positivity and minimal singular orbit bound `2 * r - 1 ≤ singularRankDim r m` for
`1 ≤ m ≤ r`. -/
theorem singularRankDim_pos {r m : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    2 * r - 1 ≤ singularRankDim r m ∧ 0 < singularRankDim r m := by
  have hbase : singularRankDim r 1 = 2 * r - 1 := by simp [singularRankDim]
  have hmono : singularRankDim r 1 ≤ singularRankDim r m := by
    rcases eq_or_lt_of_le hm1 with hEq | hlt
    · rw [← hEq]
    · exact le_of_lt (singularRankDim_mono hlt hmr)
  rw [hbase] at hmono
  exact ⟨hmono, by omega⟩
/-- Stable-range bounds `4 * r - 4 ≤ singularRankDim r (p + q) ≤ r ^ 2` and strict singularity
criterion `singularRankDim r (p + q) < r ^ 2 ↔ p + q < r`. -/
theorem singularRank_bounds {p q r : ℕ} (hSt : IsSingularRange p q r) :
    4 * r - 4 ≤ singularRankDim r (p + q) ∧
      singularRankDim r (p + q) ≤ singularRankMax r ∧
      (singularRankDim r (p + q) < singularRankMax r ↔ p + q < r) := by
  rcases hSt with ⟨hm2, hpq⟩
  have hbase2 : singularRankDim r 2 = 4 * r - 4 := by
    dsimp [singularRankDim]
    omega
  have hlow : singularRankDim r 2 ≤ singularRankDim r (p + q) := by
    rcases eq_or_lt_of_le hm2 with hEq | hlt
    · rw [← hEq]
    · exact le_of_lt (singularRankDim_mono hlt hpq)
  rw [hbase2] at hlow
  exact ⟨hlow, (singularRank_gap_sq hpq).2.2, (singularRankDim_max_iff hpq).2⟩
/-- Sharpness of the `m ≤ r` guard on `singularRankDim`: at `m = r + 1` (`1 ≤ r`), the quadratic
formula drops strictly below its value at `m = r`. -/
theorem singularRank_drop_above {r : ℕ} (hr : 1 ≤ r) :
    singularRankDim r (r + 1) = singularRankMax r - 1 ∧
      singularRankDim r (r + 1) < singularRankDim r r := by
  have heval : singularRankDim r (r + 1) = r ^ 2 - 1 := by
    dsimp [singularRankDim]
    have hsub : 2 * r - (r + 1) = r - 1 := by omega
    rw [hsub]
    zify [hr, (by nlinarith : 1 ≤ r ^ 2)]
    ring
  rw [singularRankDim_self]
  dsimp [singularRankMax]
  refine ⟨heval, ?_⟩
  rw [heval]
  have hpos : 1 ≤ r ^ 2 := by nlinarith
  omega
/-- Exact equivalence between `IsSingularRange p q r` and Jian-Shu Li's analytic stable-range
predicate `liRankStable p q r`. -/
theorem isSingularRange_iff_liRankStable (p q r : ℕ) :
    IsSingularRange p q r ↔ liRankStable p q r :=
  (liRankStable_iff p q r).symm
/-- Stable-range analytic-geometric synthesis: whenever `IsSingularRange p q r` holds, Jian-Shu Li's
Cartan shell integrand `cartanShellTerm p q r` is Lebesgue integrable on `(0, ∞)` with closed value
`1 / (stableExcess p q r + 1)`, while `4 * r - 4 ≤ singularRankDim r (p + q)` and
`siegelWeilPt r (p + q) ≤ 0`. -/
theorem singularRank_cartanShell_integral {p q r : ℕ} (hSt : IsSingularRange p q r) :
    IntegrableOn (cartanShellTerm p q r) (Set.Ioi (0 : ℝ)) ∧
      ∫ t : ℝ in Set.Ioi (0 : ℝ), cartanShellTerm p q r t =
        1 / ((stableExcess p q r : ℝ) + 1) ∧
      4 * r - 4 ≤ singularRankDim r (p + q) ∧
      siegelWeilPt r (p + q) ≤ 0 := by
  have hLi : liRankStable p q r := (isSingularRange_iff_liRankStable p q r).mp hSt
  exact ⟨(cartanShellTerm_conv_iff hSt.1 r).mpr hSt.2, cartanShellTerm_integral hLi,
    (singularRank_bounds hSt).1, (siegelWeilPt_order_casts r (p + q)).2.2.1.mpr hSt.2⟩
/-- Jian-Shu Li's integrated matrix-coefficient pairing `liPairing μ ω π v₀` on an
inversion-invariant measure space `(G, μ)` is Hermitian sesquilinear (`IsThetaHerm`) whenever `ω`
and `π` are unitary with `μ`-integrable oscillator coefficients and measurable diagonal matrix
coefficient. -/
theorem liPairing_isThetaHerm {G K H : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure G) [μ.IsInvInvariant]
    {ω : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)}
    (hω : matrixCoeffUnit ω) (hπ : matrixCoeffUnit π) (v₀ : H)
    (hosc : ∀ φ₁ φ₂ : K, Integrable (matrixCoeffOsc ω φ₁ φ₂) μ)
    (hmeas : AEStronglyMeasurable (matrixCoeffRep π v₀ v₀) μ) :
    IsThetaHerm (liPairing μ ω π v₀) := by
  refine ⟨fun u₁ u₂ v ↦ liPairing_add_left hπ (hosc u₁ v) (hosc u₂ v) hmeas,
    fun c u v ↦ liPairing_smul_left μ ω π v₀ c u v, fun u v ↦ ?_⟩
  rw [liPairing_conj_symm μ hω hπ v₀ u v, Complex.star_def]
/-- Jian-Shu Li's Theorem 6.2 Howe quotient nonvanishing descent: when `liPairing μ ω π v₀` is
positive semidefinite and localized around an identity neighborhood `U ⊆ G` at nonzero vectors
`φ ∈ K`, `v₀ ∈ H`, `liPairing μ ω π v₀` satisfies `IsThetaNonzero` and its unitary Howe radical
quotient `K ⧸ radicalSub (liPairing μ ω π v₀) _ hP` is nontrivial. -/
theorem liPairing_howeQuot_nontrivial {G K H : Type*} [Group G] [MeasurableSpace G]
    [MeasurableInv G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure G) [μ.IsInvInvariant]
    {ω : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)}
    (hω : matrixCoeffUnit ω) (hπ : matrixCoeffUnit π) {v₀ : H} {φ : K} {U : Set G}
    (hosc : ∀ φ₁ φ₂ : K, Integrable (matrixCoeffOsc ω φ₁ φ₂) μ)
    (hmeas : AEStronglyMeasurable (matrixCoeffRep π v₀ v₀) μ)
    (hP : IsThetaPSD (liPairing μ ω π v₀))
    (hU_meas : MeasurableSet U) (hU_pos : 0 < μ U) (hU_fin : μ U ≠ ⊤)
    (hφ : 0 < ‖φ‖) (hv₀ : 0 < ‖v₀‖)
    (hcore : ∀ g ∈ U,
      (1 / 2 : ℝ) * ‖φ‖ ^ 2 * ‖v₀‖ ^ 2 ≤ (sesqThetaKer ω π v₀ v₀ φ φ g).re)
    (htail : ∫ g : G in Uᶜ, ‖sesqThetaKer ω π v₀ v₀ φ φ g‖ ∂μ <
      μ.real U * ((1 / 2 : ℝ) * ‖φ‖ ^ 2 * ‖v₀‖ ^ 2)) :
    IsThetaNonzero (liPairing μ ω π v₀) ∧
      Nontrivial (K ⧸ radicalSub (liPairing μ ω π v₀)
        (liPairing_isThetaHerm μ hω hπ v₀ hosc hmeas) hP) := by
  have hpos := (liPairing_pos_of_localized hU_meas hU_pos hU_fin hφ hv₀
    (sesqThetaKer_integrable hπ (hosc φ φ) hmeas) hcore htail).1
  have hNZ : IsThetaNonzero (liPairing μ ω π v₀) := ⟨φ, hpos⟩
  exact ⟨hNZ, (unitaryQuot_nontrivial (liPairing μ ω π v₀)
    (liPairing_isThetaHerm μ hω hπ v₀ hosc hmeas) hP).2.2 hNZ⟩

/-! ### 5. Concrete Ground Realizations and Hypothesis-Sharpness Counterexamples -/

/-- Closed degenerate rank-1 positive semidefinite Hermitian form on `Fin 2 → ℂ` (`![3, 0]`). -/
def thetaFormRank1 : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ := thetaFormWeight ![3, 0]
/-- Closed degenerate rank-2 positive semidefinite Hermitian form on `Fin 3 → ℂ` (`![2, 3, 0]`). -/
def thetaFormRank2 : (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ := thetaFormWeight ![2, 3, 0]
/-- Closed indefinite signature-`(1, 1)` Hermitian form on `Fin 2 → ℂ` with weights `![1, -4]`. -/
def thetaFormIndef : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ := thetaFormWeight ![1, -4]
/-- Closed non-scalar `2 × 2` unitary reflection `diag(1, -1)` on `Fin 2 → ℂ`. -/
def dualHoweOp2 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := dualHoweDiag ![0, Real.pi]
/-- Closed non-scalar `3 × 3` unitary operator `diag(1, I, -1)` on `Fin 3 → ℂ`. -/
def dualHoweOp3 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := dualHoweDiag ![0, Real.pi / 2, Real.pi]
/-- Closed non-scalar `3 × 3` unitary coordinate transposition swapping indices `0` and `1`. -/
def dualHoweSwap3 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := dualHowePerm (Equiv.swap 0 1)
/-- Closed singular Gelfand-Kirillov dimension `singularRankDim 3 2 = 8` for `(1, 1, 3)`. -/
def singularRank113 : ℕ := singularRankDim 3 2
/-- Closed Siegel-Weil evaluation point `siegelWeilPt 3 2 = -1 / 2` for `(1, 1, 3)`. -/
def siegelWeil113 : ℝ := siegelWeilPt 3 2
/-- Closed minimal `K`-type shift `kTypeShift 1 1 3 (1, 0) = (3, 2)`. -/
def kTypeShift113 : ℕ × ℕ := kTypeShift 1 1 3 (1, 0)
/-- Closed singular Gelfand-Kirillov dimension `singularRankDim 4 3 = 15` for `(2, 1, 4)`. -/
def singularRank214 : ℕ := singularRankDim 4 3
/-- Closed Siegel-Weil evaluation point `siegelWeilPt 4 3 = -1 / 2` for `(2, 1, 4)`. -/
def siegelWeil214 : ℝ := siegelWeilPt 4 3
/-- Closed minimal `K`-type shift `kTypeShift 2 1 4 (2, 1) = (5, 3)`. -/
def kTypeShift214 : ℕ × ℕ := kTypeShift 2 1 4 (2, 1)
/-- Closed singular Gelfand-Kirillov dimension `singularRankDim 6 4 = 32` for `(2, 2, 6)`. -/
def singularRank226 : ℕ := singularRankDim 6 4
/-- Closed Siegel-Weil evaluation point `siegelWeilPt 6 4 = -1` for `(2, 2, 6)`. -/
def siegelWeil226 : ℝ := siegelWeilPt 6 4
/-- Closed minimal `K`-type shift `kTypeShift 2 2 6 (1, 2) = (5, 6)`. -/
def kTypeShift226 : ℕ × ℕ := kTypeShift 2 2 6 (1, 2)
/-- Hermitian sesquilinearity of `thetaFormRank1`. -/
theorem thetaFormRank1_herm : IsThetaHerm thetaFormRank1 := thetaFormWeight_herm ![3, 0]
/-- Positive semidefiniteness of `thetaFormRank1`. -/
theorem thetaFormRank1_psd : IsThetaPSD thetaFormRank1 := by
  rw [thetaFormRank1, (thetaFormWeight_psd_iff _).1]
  intro i
  fin_cases i
  · norm_num
  · norm_num
/-- Hermitian sesquilinearity of `thetaFormRank2`. -/
theorem thetaFormRank2_herm : IsThetaHerm thetaFormRank2 := thetaFormWeight_herm ![2, 3, 0]
/-- Positive semidefiniteness of `thetaFormRank2`. -/
theorem thetaFormRank2_psd : IsThetaPSD thetaFormRank2 := by
  rw [thetaFormRank2, (thetaFormWeight_psd_iff _).1]
  intro i
  fin_cases i
  · norm_num
  · norm_num
  · norm_num
/-- Ground verification for `thetaFormRank1`: nonvanishing, nontrivial Howe quotient, `e₁` in the
radical, and `e₀` outside the radical. -/
theorem thetaFormRank1_quot :
    IsThetaNonzero thetaFormRank1 ∧
      Nontrivial ((Fin 2 → ℂ) ⧸
        radicalSub thetaFormRank1 thetaFormRank1_herm thetaFormRank1_psd) ∧
      (Pi.single 1 1 : Fin 2 → ℂ) ∈
        radicalSub thetaFormRank1 thetaFormRank1_herm thetaFormRank1_psd ∧
      (Pi.single 0 1 : Fin 2 → ℂ) ∉
        radicalSub thetaFormRank1 thetaFormRank1_herm thetaFormRank1_psd := by
  have hNZ : IsThetaNonzero thetaFormRank1 := by
    rw [thetaFormRank1,
      (thetaFormWeight_psd_iff _).2 ((thetaFormWeight_psd_iff _).1.1 thetaFormRank1_psd)]
    exact ⟨0, by norm_num⟩
  refine ⟨hNZ,
    (unitaryQuot_nontrivial thetaFormRank1 thetaFormRank1_herm thetaFormRank1_psd).2.2 hNZ, ?_, ?_⟩
  · rw [radicalSub_mem_iff, thetaFormRank1, thetaFormWeight, Fin.sum_univ_two]
    simp
  · rw [radicalSub_mem_iff, thetaFormRank1, thetaFormWeight, Fin.sum_univ_two]
    simp
/-- Ground verification for `thetaFormRank2`: `e₂` lies in the 1-dimensional radical, and the
quotient self-pairing of `![1, 2, 5]` evaluates to `14` (independent of coordinate `2`). -/
theorem thetaFormRank2_quot :
    (Pi.single 2 1 : Fin 3 → ℂ) ∈
        radicalSub thetaFormRank2 thetaFormRank2_herm thetaFormRank2_psd ∧
      (unitaryQuotForm thetaFormRank2 thetaFormRank2_herm thetaFormRank2_psd
          (Submodule.Quotient.mk ![1, 2, 5]) (Submodule.Quotient.mk ![1, 2, 5])).re = 14 := by
  refine ⟨?_, ?_⟩
  · rw [radicalSub_mem_iff, thetaFormRank2, thetaFormWeight, Fin.sum_univ_three]
    simp
  · rw [unitaryQuotForm_mk, thetaFormRank2, thetaFormWeight, Fin.sum_univ_three]
    norm_num
/-- Sharpness of `IsThetaPSD` on `thetaFormIndef`: Cauchy-Schwarz fails strictly on `u = ![2, 1]`
and `v = ![2, -1]`, and the isotropic cone `radicalSubSet` is not additively closed. -/
theorem thetaFormIndef_fail :
    ¬ IsThetaPSD thetaFormIndef ∧
      (thetaFormIndef ![2, 1] ![2, 1]).re * (thetaFormIndef ![2, -1] ![2, -1]).re <
        ‖thetaFormIndef ![2, 1] ![2, -1]‖ ^ 2 ∧
      (![2, 1] : Fin 2 → ℂ) ∈ radicalSubSet thetaFormIndef ∧
      ((![2, 1] : Fin 2 → ℂ) + ![2, -1]) ∉ radicalSubSet thetaFormIndef := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [thetaFormIndef, (thetaFormWeight_psd_iff _).1]
    intro hall
    have h1 := hall 1
    norm_num at h1
  · have h21 : thetaFormIndef ![2, 1] ![2, 1] = 0 := by
      rw [thetaFormIndef, thetaFormWeight, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat]
      norm_num
    have h2m1 : thetaFormIndef ![2, 1] ![2, -1] = 8 := by
      rw [thetaFormIndef, thetaFormWeight, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat, map_neg, map_one]
      norm_num
    rw [h21, h2m1]
    norm_num
  · rw [radicalSubSet_mem_iff, thetaFormIndef, thetaFormWeight, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat]
    norm_num
  · rw [radicalSubSet_mem_iff, thetaFormIndef, thetaFormWeight, Fin.sum_univ_two]
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
/-- Ground verification for `dualHoweOp2`: genuinely non-scalar unitary reflection fixing `e₀`,
negating `e₁`, and preserving `thetaFormWeight ![1, 2]`. -/
theorem dualHoweOp2_unitary :
    IsDualNonscal dualHoweOp2 ∧
      dualHoweOp2 (Pi.single 0 1) = Pi.single 0 1 ∧
      dualHoweOp2 (Pi.single 1 1) = -(Pi.single 1 1 : Fin 2 → ℂ) ∧
      ∀ u v : Fin 2 → ℂ,
        thetaFormWeight ![1, 2] (dualHoweOp2 u) (dualHoweOp2 v) =
          thetaFormWeight ![1, 2] u v := by
  refine ⟨?_, ?_, ?_, fun u v ↦ (dualHoweDiag_unitary ![1, 2] 0 0 0).1 ![0, Real.pi] u v⟩
  · refine dualHoweDiag_nonscal (i := 0) (j := 1) ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, Complex.exp_pi_mul_I]
    norm_num
  · ext i
    fin_cases i
    · simp [dualHoweOp2]
    · simp [dualHoweOp2]
  · ext i
    fin_cases i
    · simp [dualHoweOp2]
    · simp [dualHoweOp2, Complex.exp_pi_mul_I]
/-- Ground verification for `dualHoweOp3`: genuinely non-scalar `3 × 3` unitary operator with
eigenvalue `I` on `e₁`, descending to a non-scalar operator on the rank-2 Howe quotient. -/
theorem dualHoweOp3_unitary :
    IsDualNonscal dualHoweOp3 ∧
      dualHoweOp3 (Pi.single 1 1) = Complex.I • (Pi.single 1 1 : Fin 3 → ℂ) ∧
      IsDualNonscal
        (howeLiftQuot thetaFormRank2 thetaFormRank2_herm thetaFormRank2_psd dualHoweDiag
          (dualHoweDiag_unitary ![2, 3, 0] 0 0 0).1 ![0, Real.pi / 2, Real.pi]) := by
  have hph01 : Complex.exp (((![0, Real.pi / 2, Real.pi] : Fin 3 → ℝ) 0 : ℂ) * Complex.I) ≠
      Complex.exp (((![0, Real.pi / 2, Real.pi] : Fin 3 → ℝ) 1 : ℂ) * Complex.I) := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    intro hEq
    have him := congrArg Complex.im hEq
    simp at him
  refine ⟨dualHoweDiag_nonscal (i := 0) (j := 1) hph01, ?_, ?_⟩
  · rw [dualHoweOp3, (dualHoweDiag_unitary ![2, 3, 0] ![0, Real.pi / 2, Real.pi] 0 1).2.2]
    simp [Complex.exp_pi_div_two_mul_I]
  · exact dualHoweDiag_quot_nonscal thetaFormRank2_psd (i := 0) (j := 1)
      (by norm_num) (by norm_num) hph01
/-- Ground verification for `dualHoweSwap3`: genuinely non-scalar unitary coordinate swap mapping
`![2, 5, 7]` to `![5, 2, 7]` and transporting `thetaFormWeight ![2, 3, 5]` to `![3, 2, 5]`. -/
theorem dualHoweSwap3_nonscal :
    IsDualNonscal dualHoweSwap3 ∧
      dualHoweSwap3 ![2, 5, 7] = ![5, 2, 7] ∧
      ∀ u v : Fin 3 → ℂ,
        thetaFormWeight ![3, 2, 5] (dualHoweSwap3 u) (dualHoweSwap3 v) =
          thetaFormWeight ![2, 3, 5] u v := by
  have hU := dualHowePerm_unitary ![2, 3, 5] (σ := Equiv.swap 0 1) (i := 0) (by simp)
  have h20 : (2 : Fin 3) ≠ 0 := Fin.ne_of_val_ne (by norm_num)
  have h21 : (2 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by norm_num)
  refine ⟨hU.2.2, ?_, fun u v ↦ ?_⟩
  · ext j
    fin_cases j
    · simp [dualHoweSwap3]
    · simp [dualHoweSwap3]
    · change (![2, 5, 7] : Fin 3 → ℂ) ((Equiv.swap 0 1).symm 2) = 7
      rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne h20 h21]
      rfl
  · have hwt : (fun j : Fin 3 ↦ (![2, 3, 5] : Fin 3 → ℝ) ((Equiv.swap 0 1).symm j)) =
        ![3, 2, 5] := by
      ext j
      fin_cases j
      · simp
      · simp
      · change (![2, 3, 5] : Fin 3 → ℝ) ((Equiv.swap 0 1).symm 2) = 5
        rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne h20 h21]
        rfl
    rw [← hwt]
    exact hU.2.1 u v
/-- Ground verification for `(p, q, r) = (1, 1, 3)` (`m = 2`): `GKDim = 8 < 9`, `s₀ = -1 / 2`, and
`kTypeShift 1 1 3 (1, 0) = (3, 2)`. -/
theorem singularRank_113_eval :
    IsSingularRange 1 1 3 ∧ singularRank113 = 8 ∧ siegelWeil113 = -1 / 2 ∧
      kTypeShift113 = (3, 2) := by
  refine ⟨⟨by omega, by omega⟩, rfl, ?_, rfl⟩
  dsimp [siegelWeil113, siegelWeilPt]
  norm_num
/-- Ground verification for `(p, q, r) = (2, 1, 4)` (`m = 3`): `GKDim = 15 < 16`, `s₀ = -1 / 2`,
and `kTypeShift 2 1 4 (2, 1) = (5, 3)`. -/
theorem singularRank_214_eval :
    IsSingularRange 2 1 4 ∧ singularRank214 = 15 ∧ siegelWeil214 = -1 / 2 ∧
      kTypeShift214 = (5, 3) := by
  refine ⟨⟨by omega, by omega⟩, rfl, ?_, rfl⟩
  dsimp [siegelWeil214, siegelWeilPt]
  norm_num
/-- Ground verification for `(p, q, r) = (2, 2, 6)` (`m = 4`): `GKDim = 32 < 36` (gap `4`),
`s₀ = -1`, and `kTypeShift 2 2 6 (1, 2) = (5, 6)`. -/
theorem singularRank_226_eval :
    IsSingularRange 2 2 6 ∧ singularRank226 = 32 ∧ siegelWeil226 = -1 ∧
      kTypeShift226 = (5, 6) := by
  refine ⟨⟨by omega, by omega⟩, rfl, ?_, rfl⟩
  dsimp [siegelWeil226, siegelWeilPt]
  norm_num
/-- Ground verification at `(p, q, r) = (2, 2, 6)`: integer shift `siegelWeilHalf 6 4 = 1`,
non-scalarity of `dualHoweRep 2 2 6 (1, 0) (π, 0)`, and inequivalence for `(1, 0) ≠ (0, 1)`. -/
theorem dualHowe_226_inequiv :
    siegelWeilHalf 6 4 = 1 ∧ IsDualNonscal (dualHoweRep 2 2 6 (1, 0) (Real.pi, 0)) ∧
      ¬ IsDualEquiv (dualHoweRep 2 2 6 (1, 0)) (dualHoweRep 2 2 6 (0, 1)) := by
  refine ⟨rfl, (dualHoweRep_unitary (by omega) (by omega) (1, 0)).2.2, ?_⟩
  rw [dualHoweRep_equiv_iff (by omega) (by omega)]
  intro hEq
  have hf := congrArg Prod.fst hEq
  omega
/-- Standalone ground stable-range membership for `(p, q, r) = (2, 2, 5)`. -/
theorem singularRange_225 : IsSingularRange 2 2 5 :=
  (isSingularRange_iff_liRankStable 2 2 5).mpr stableExcess225_eq.2.2
/-- Standalone ground `K'`-center eigencharacter verification on `Fin 2 → ℂ` at `(2, 2, 6)`. -/
theorem dualHoweRep_226_eigen :
    IsDualEigen (dualHoweRep 2 2 6 (1, 2)) (5, 6) (Pi.single 0 1) := by
  refine ⟨fun h0 ↦ by simpa using congrFun h0 0, fun θ ↦ ?_⟩
  ext i
  fin_cases i
  · simp [dualHoweRep, dualHoweChar, howeLiftLeft, howeLiftRight]
  · simp [dualHoweRep]
/-- Closed cross-module ground synthesis at `(p, q, r) = (2, 2, 5)` (`m = 4`): stable singular
membership, Cartan shell integral `cartanShell225 = 1 / 2`, strict positivity of the non-scalar
two-channel pairing `liPairingVal2`, singular dimension `24 < 25`, and `s₀(5, 4) = -1 / 2`. -/
theorem singularRank_225_theta_eval :
    IsSingularRange 2 2 5 ∧ cartanShell225 = 1 / 2 ∧ 0 < liPairingVal2.re ∧
      singularRankDim 5 4 = 24 ∧ siegelWeilPt 5 4 = -1 / 2 := by
  refine ⟨singularRange_225, cartanShell225_eq.1, liPairingVal2_eq.2.2, rfl, ?_⟩
  dsimp [siegelWeilPt]
  norm_num

end RepresentationTheory.RealReductive.SingularHoweUnitarity
