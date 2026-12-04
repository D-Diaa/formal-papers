module

public import PaperLib.Analysis.Fredholm.EssentialSpectralRadius
public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
public import PaperLib.Dynamics.SymbolicDynamics.CompactSubstitution.Operator

import PaperLib.Analysis.Fredholm.OuterSpectralSplitting
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Peripheral Spectral Simplicity for Compact Substitutions

Establishes the peripheral spectral theory for primitive quasi-compact continuous substitutions
`Dynamics.CompactSubstitution` on a nonempty compact topological alphabet `A`, proving Pringsheim
existence and uniqueness of the strictly positive natural length function `ℓ`, simplicity of the
peripheral spectrum `{gelfandRadius ϱ.substOp}`, simplicity of the spectral pole at
`gelfandRadius ϱ.substOp`, strict spectral gap `ϱ.subleadingRadius < gelfandRadius ϱ.substOp`,
and equality of the deflated spectral radius with `ϱ.subleadingRadius`, under standard Lean axioms.

## Main declarations

* `Dynamics.CompactSubstitution.IsQuasiCompactSubst`,
  `Dynamics.CompactSubstitution.subleadingRadius`,
  `Dynamics.CompactSubstitution.actualSum`,
  `Dynamics.CompactSubstitution.expectedSum`: quasi-compactness predicate, subleading spectral
  radius, and actual/expected ergodic sums.
* `Dynamics.CompactSubstitution.exists_unique_naturalLengthFunction`,
  `Dynamics.CompactSubstitution.one_lt_gelfandRadius_of_nontrivial`,
  `Dynamics.CompactSubstitution.peripheral_spectrum_eq_singleton`,
  `Dynamics.CompactSubstitution.isSimpleSpectralPole_substOpComplex`,
  `Dynamics.CompactSubstitution.subleadingRadius_lt_gelfandRadius`,
  `Dynamics.CompactSubstitution.gelfandRadius_deflated_substOpComplex`:
  Pringsheim natural length existence and uniqueness, peripheral simplicity, simple pole at `r`,
  strict spectral gap, and spectral deflation.
-/

public section

open Filter Topology
open scoped ENNReal

namespace Dynamics

namespace CompactSubstitution

private lemma completeSpace_continuousMap_complex (A : Type*) [TopologicalSpace A]
    [CompactSpace A] : CompleteSpace C(A, ℂ) :=
  (ContinuousMap.isometryEquivBoundedOfCompact A ℂ).completeSpace

private lemma completeSpace_continuousMap_real (A : Type*) [TopologicalSpace A]
    [CompactSpace A] : CompleteSpace C(A, ℝ) :=
  (ContinuousMap.isometryEquivBoundedOfCompact A ℝ).completeSpace

/-- Every spectral value `μ ∈ spectrum ℂ a` in a complete complex normed algebra satisfies
`‖μ‖ ≤ gelfandRadius a`. -/
lemma norm_le_gelfandRadius_of_mem_spectrum {R : Type*} [NormedRing R]
    [NormedAlgebra ℂ R] [CompleteSpace R] {a : R} {μ : ℂ} (hμ : μ ∈ spectrum ℂ a) :
    ‖μ‖ ≤ gelfandRadius a := by
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (gelfandRadius a) := by
    rw [← spectrum.spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital]
    exact le_biSup (fun k : ℂ ↦ (‖k‖₊ : ℝ≥0∞)) hμ
  rw [← ENNReal.ofReal_coe_nnreal] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg a)).mp hle

private lemma norm_list_sum_le {E : Type*} [SeminormedAddCommGroup E] (l : List E) :
    ‖l.sum‖ ≤ (l.map norm).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le x xs.sum).trans (add_le_add_right ih _)

private lemma list_sum_map_sub {B : Type*} (l : List B) (f g : B → ℝ) :
    (l.map fun c ↦ f c - g c).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

section QuasiCompactAndSubleading

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]

/-- A continuous substitution `ϱ` on a compact alphabet is quasi-compact if its rescaled
complexified substitution operator `(gelfandRadius ϱ.substOp : ℂ)⁻¹ • ϱ.substOpComplex` is
quasi-compact. -/
def IsQuasiCompactSubst (ϱ : CompactSubstitution A) : Prop :=
  ((gelfandRadius ϱ.substOp : ℂ)⁻¹ • ϱ.substOpComplex).IsQuasiCompactOperator

/-- Definitional unfolding of `CompactSubstitution.IsQuasiCompactSubst`. -/
theorem isQuasiCompactSubst_def (ϱ : CompactSubstitution A) :
    ϱ.IsQuasiCompactSubst =
      ((gelfandRadius ϱ.substOp : ℂ)⁻¹ • ϱ.substOpComplex).IsQuasiCompactOperator := by
  rfl

/-- Characterization of `CompactSubstitution.IsQuasiCompactSubst` via the essential spectral
radius of `ϱ.substOpComplex`. -/
@[simp]
theorem isQuasiCompactSubst_iff (ϱ : CompactSubstitution A) :
    ϱ.IsQuasiCompactSubst ↔
      (gelfandRadius ϱ.substOp)⁻¹ * ϱ.substOpComplex.essentialSpectralRadiusReal < 1 := by
  rw [isQuasiCompactSubst_def, ContinuousLinearMap.isQuasiCompactOperator_iff,
    ContinuousLinearMap.essentialSpectralRadiusReal_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (gelfandRadius_nonneg _)]

/-- On a nonempty compact alphabet, `ϱ` is quasi-compact if and only if
`ϱ.substOpComplex.essentialSpectralRadiusReal < gelfandRadius ϱ.substOp`. -/
theorem isQuasiCompactSubst_iff_essentialSpectralRadiusReal_lt [Nonempty A]
    (ϱ : CompactSubstitution A) :
    ϱ.IsQuasiCompactSubst ↔
      ϱ.substOpComplex.essentialSpectralRadiusReal < gelfandRadius ϱ.substOp := by
  have hr : 0 < gelfandRadius ϱ.substOp :=
    lt_of_lt_of_le zero_lt_one ϱ.one_le_gelfandRadius_substOp
  rw [isQuasiCompactSubst_iff, inv_mul_lt_iff₀ hr, mul_one]

/-- The subleading spectral radius `r₂(ϱ)` of `ϱ`, defined as the supremum of `0` and the
moduli `‖z‖` over `z ∈ spectrum ℂ ϱ.substOpComplex \ {(gelfandRadius ϱ.substOp : ℂ)}`. -/
noncomputable def subleadingRadius (ϱ : CompactSubstitution A) : ℝ :=
  sSup (insert (0 : ℝ)
    ((fun z : ℂ ↦ ‖z‖) '' (spectrum ℂ ϱ.substOpComplex \ {(gelfandRadius ϱ.substOp : ℂ)})))

/-- Definitional unfolding of `CompactSubstitution.subleadingRadius`. -/
theorem subleadingRadius_def (ϱ : CompactSubstitution A) :
    ϱ.subleadingRadius = sSup (insert (0 : ℝ)
      ((fun z : ℂ ↦ ‖z‖) ''
        (spectrum ℂ ϱ.substOpComplex \ {(gelfandRadius ϱ.substOp : ℂ)}))) := by
  rfl

private lemma bddAbove_subleadingRadius_set (ϱ : CompactSubstitution A) :
    BddAbove (insert (0 : ℝ)
      ((fun z : ℂ ↦ ‖z‖) '' (spectrum ℂ ϱ.substOpComplex \ {(gelfandRadius ϱ.substOp : ℂ)}))) := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex A
  refine ⟨gelfandRadius ϱ.substOp, ?_⟩
  rintro x (rfl | ⟨z, ⟨hz, _⟩, rfl⟩)
  · exact gelfandRadius_nonneg ϱ.substOp
  · exact (norm_le_gelfandRadius_of_mem_spectrum hz).trans ϱ.gelfandRadius_substOpComplex.le

/-- The subleading spectral radius is nonnegative. -/
theorem subleadingRadius_nonneg (ϱ : CompactSubstitution A) : 0 ≤ ϱ.subleadingRadius :=
  le_csSup (bddAbove_subleadingRadius_set ϱ) (Set.mem_insert 0 _)

/-- The subleading spectral radius is at most `gelfandRadius ϱ.substOp`. -/
theorem subleadingRadius_le_gelfandRadius (ϱ : CompactSubstitution A) :
    ϱ.subleadingRadius ≤ gelfandRadius ϱ.substOp := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex A
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro x (rfl | ⟨z, ⟨hz, _⟩, rfl⟩)
  · exact gelfandRadius_nonneg ϱ.substOp
  · exact (norm_le_gelfandRadius_of_mem_spectrum hz).trans ϱ.gelfandRadius_substOpComplex.le

/-- Every spectral value `z ≠ gelfandRadius ϱ.substOp` of `ϱ.substOpComplex` has norm at most
`ϱ.subleadingRadius`. -/
theorem norm_le_subleadingRadius_of_mem_spectrum_ne {ϱ : CompactSubstitution A} {z : ℂ}
    (hz : z ∈ spectrum ℂ ϱ.substOpComplex) (hne : z ≠ (gelfandRadius ϱ.substOp : ℂ)) :
    ‖z‖ ≤ ϱ.subleadingRadius :=
  le_csSup (bddAbove_subleadingRadius_set ϱ) (Set.mem_insert_of_mem 0 ⟨z, ⟨hz, hne⟩, rfl⟩)

/-- The actual ergodic sum `Act_ϱ(f, b, n) = ((ϱ.substOp ^ n) f) b`. -/
noncomputable def actualSum (ϱ : CompactSubstitution A) (f : C(A, ℝ)) (b : A) (n : ℕ) : ℝ :=
  ((ϱ.substOp ^ n) f) b

/-- Definitional unfolding of `CompactSubstitution.actualSum`. -/
theorem actualSum_def (ϱ : CompactSubstitution A) :
    ϱ.actualSum = fun (f : C(A, ℝ)) (b : A) (n : ℕ) ↦ ((ϱ.substOp ^ n) f) b := by
  rfl

/-- Evaluation formula for `CompactSubstitution.actualSum`. -/
@[simp]
theorem actualSum_apply (ϱ : CompactSubstitution A) (f : C(A, ℝ)) (b : A) (n : ℕ) :
    ϱ.actualSum f b n = ((ϱ.substOp ^ n) f) b := by
  rfl

/-- Expression of `ϱ.actualSum f b n` as the sum of `f` along `ϱ.wordIter n b`. -/
theorem actualSum_eq_sum_wordIter (ϱ : CompactSubstitution A) (f : C(A, ℝ)) (b : A) (n : ℕ) :
    ϱ.actualSum f b n = ((ϱ.wordIter n b).map f).sum :=
  ϱ.substOp_pow_apply n f b

/-- The expected leading asymptotic sum `Exp_ϱ(ℓ, ν, f, b, n) = r ^ n * ℓ b * ν f`, where
`r = gelfandRadius ϱ.substOp`. -/
noncomputable def expectedSum (ϱ : CompactSubstitution A) (ℓ : C(A, ℝ))
    (ν : StrongDual ℝ C(A, ℝ)) (f : C(A, ℝ)) (b : A) (n : ℕ) : ℝ :=
  (gelfandRadius ϱ.substOp) ^ n * ℓ b * ν f

/-- Definitional unfolding of `CompactSubstitution.expectedSum`. -/
theorem expectedSum_def (ϱ : CompactSubstitution A) :
    ϱ.expectedSum = fun (ℓ : C(A, ℝ)) (ν : StrongDual ℝ C(A, ℝ))
      (f : C(A, ℝ)) (b : A) (n : ℕ) ↦ (gelfandRadius ϱ.substOp) ^ n * ℓ b * ν f := by
  rfl

/-- Evaluation formula for `CompactSubstitution.expectedSum`. -/
@[simp]
theorem expectedSum_apply (ϱ : CompactSubstitution A) (ℓ : C(A, ℝ))
    (ν : StrongDual ℝ C(A, ℝ)) (f : C(A, ℝ)) (b : A) (n : ℕ) :
    ϱ.expectedSum ℓ ν f b n = (gelfandRadius ϱ.substOp) ^ n * ℓ b * ν f := by
  rfl

end QuasiCompactAndSubleading

section SpectralGapTheory

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]

/-! ### Neumann series and pointwise domination for resolvents -/

/-- Outside `gelfandRadius T`, `z` lies in the resolvent set and `resolvent T z` equals the
convergent Neumann series `∑' n, (z ^ (n + 1))⁻¹ • T ^ n`. -/
lemma resolvent_eq_tsum_of_gelfandRadius_lt {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (T : E →L[𝕜] E) {z : 𝕜} (hz : gelfandRadius T < ‖z‖) :
    z ∈ resolventSet 𝕜 T ∧
      Summable (fun n : ℕ ↦ (z ^ (n + 1))⁻¹ • (T ^ n)) ∧
      resolvent T z = ∑' n : ℕ, (z ^ (n + 1))⁻¹ • (T ^ n) := by
  have hz_pos : 0 < ‖z‖ := (gelfandRadius_nonneg T).trans_lt hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  let a : E →L[𝕜] E := z⁻¹ • T
  have ha : gelfandRadius a < 1 := by
    rw [gelfandRadius_smul, norm_inv]; exact (inv_mul_lt_one₀ hz_pos).mpr hz
  let ρ := (gelfandRadius a + 1) / 2
  have hρ_gt : gelfandRadius a < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a hρ_gt
  have hsum : Summable (fun n : ℕ ↦ a ^ n) :=
    (((summable_geometric_of_lt_one ((gelfandRadius_nonneg a).trans hρ_gt.le) hρ_lt).mul_left
      C).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa only [mul_comm C] using hC n)).of_norm
  have hl : (1 - a) * (∑' n : ℕ, a ^ n) = 1 := by
    rw [sub_mul, one_mul, ← hsum.tsum_mul_left a,
      show (fun n : ℕ ↦ a * a ^ n) = fun n ↦ a ^ (n + 1) by ext n; rw [← pow_succ'],
      hsum.tsum_eq_zero_add, pow_zero, add_sub_cancel_right]
  have hr : (∑' n : ℕ, a ^ n) * (1 - a) = 1 := by
    rw [mul_sub, mul_one, ← hsum.tsum_mul_right a,
      show (fun n : ℕ ↦ a ^ n * a) = fun n ↦ a ^ (n + 1) by ext n; rw [← pow_succ],
      hsum.tsum_eq_zero_add, pow_zero, add_sub_cancel_right]
  let R : E →L[𝕜] E := z⁻¹ • ∑' n : ℕ, a ^ n
  have hsub : algebraMap 𝕜 (E →L[𝕜] E) z - T = z • (1 - a) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
  have hR1 : (algebraMap 𝕜 (E →L[𝕜] E) z - T) * R = 1 := by
    rw [hsub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hz_ne, one_smul, hl]
  have hR2 : R * (algebraMap 𝕜 (E →L[𝕜] E) z - T) = 1 := by
    rw [hsub, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hz_ne, one_smul, hr]
  have hterm : (fun n : ℕ ↦ (z ^ (n + 1))⁻¹ • (T ^ n)) = fun n : ℕ ↦ z⁻¹ • (a ^ n) := by
    ext n; dsimp only [a]; rw [smul_pow, smul_smul, inv_pow, ← mul_inv, ← pow_succ']
  let lsm : (E →L[𝕜] E) →L[𝕜] (E →L[𝕜] E) := ContinuousLinearMap.mul 𝕜 (E →L[𝕜] E) (z⁻¹ • 1)
  have hlsm_apply : ∀ X : E →L[𝕜] E, lsm X = z⁻¹ • X := fun X ↦ by simp [lsm, one_mul]
  have hR_eq : resolvent T z = R := by
    let u : (E →L[𝕜] E)ˣ := ⟨algebraMap 𝕜 _ z - T, R, hR1, hR2⟩
    change Ring.inverse (u : E →L[𝕜] E) = R; rw [Ring.inverse_unit]; rfl
  refine ⟨spectrum.mem_resolventSet_of_left_right_inverse hR1 hR2,
    by rw [hterm]; simpa [hlsm_apply] using lsm.summable hsum,
    by rw [hR_eq]; simpa [R, hlsm_apply, ← hterm] using lsm.map_tsum hsum⟩

private lemma resolvent_eval_eq_tsum {𝕜 : Type*} [RCLike 𝕜] [CompleteSpace C(A, 𝕜)]
    (T : C(A, 𝕜) →L[𝕜] C(A, 𝕜)) {z : 𝕜} (hz : gelfandRadius T < ‖z‖) (f : C(A, 𝕜)) (b : A) :
    Summable (fun n : ℕ ↦ (z ^ (n + 1))⁻¹ * ((T ^ n) f b)) ∧
      ((resolvent T z) f) b = ∑' n : ℕ, (z ^ (n + 1))⁻¹ * ((T ^ n) f b) := by
  obtain ⟨_, hsum, heq⟩ := resolvent_eq_tsum_of_gelfandRadius_lt T hz
  let ev : (C(A, 𝕜) →L[𝕜] C(A, 𝕜)) →L[𝕜] 𝕜 :=
    (ContinuousMap.evalCLM 𝕜 b).comp (ContinuousLinearMap.apply 𝕜 C(A, 𝕜) f)
  exact ⟨by simpa [ev] using ev.summable hsum, by simpa [ev, heq] using ev.map_tsum hsum⟩

/-- For real `t > gelfandRadius ϱ.substOp`, `resolvent ϱ.substOpComplex t` intertwines
`ofRealContinuousMap`. -/
lemma resolvent_substOpComplex_ofReal (ϱ : CompactSubstitution A) {t : ℝ}
    (ht : gelfandRadius ϱ.substOp < t) (f : C(A, ℝ)) :
    resolvent ϱ.substOpComplex (t : ℂ) (ofRealContinuousMap A f) =
      ofRealContinuousMap A (resolvent ϱ.substOp t f) := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex A
  have : CompleteSpace C(A, ℝ) := completeSpace_continuousMap_real A
  have ht_pos : 0 < t := (gelfandRadius_nonneg ϱ.substOp).trans_lt ht
  have htc : gelfandRadius ϱ.substOpComplex < ‖(t : ℂ)‖ := by
    rw [ϱ.gelfandRadius_substOpComplex, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; exact ht
  have htr : gelfandRadius ϱ.substOp < ‖t‖ := by rwa [Real.norm_of_nonneg ht_pos.le]
  ext b
  have hC := resolvent_eval_eq_tsum ϱ.substOpComplex htc (ofRealContinuousMap A f) b
  have hR := resolvent_eval_eq_tsum ϱ.substOp htr f b
  have hmap := Complex.ofRealCLM.map_tsum hR.1
  simp only [Complex.ofRealCLM_apply] at hmap
  rw [hC.2, ofRealContinuousMap_apply, hR.2, hmap]
  refine tsum_congr fun n ↦ ?_
  rw [ϱ.substOpComplex_pow_ofRealContinuousMap n f, ofRealContinuousMap_apply]; push_cast; rfl

/-- For `t > gelfandRadius ϱ.substOp`, `resolvent ϱ.substOp t` preserves pointwise nonnegativity. -/
lemma resolvent_substOp_nonneg (ϱ : CompactSubstitution A) {t : ℝ}
    (ht : gelfandRadius ϱ.substOp < t) {f : C(A, ℝ)} (hf : ∀ c : A, 0 ≤ f c) (b : A) :
    0 ≤ resolvent ϱ.substOp t f b := by
  have : CompleteSpace C(A, ℝ) := completeSpace_continuousMap_real A
  have ht_pos : 0 < t := (gelfandRadius_nonneg ϱ.substOp).trans_lt ht
  rw [(resolvent_eval_eq_tsum ϱ.substOp (by rwa [Real.norm_of_nonneg ht_pos.le]) f b).2]
  exact tsum_nonneg fun n ↦
    mul_nonneg (inv_nonneg.mpr (pow_nonneg ht_pos.le _)) (ϱ.substOp_pow_nonneg n hf b)

private lemma norm_resolvent_substOpComplex_apply_le (ϱ : CompactSubstitution A) {z : ℂ}
    (hz : gelfandRadius ϱ.substOp < ‖z‖) (f : C(A, ℂ)) (b : A) :
    ‖resolvent ϱ.substOpComplex z f b‖ ≤ ‖f‖ * resolvent ϱ.substOp ‖z‖ 1 b := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex A
  have : CompleteSpace C(A, ℝ) := completeSpace_continuousMap_real A
  have hzc : gelfandRadius ϱ.substOpComplex < ‖z‖ := by rwa [ϱ.gelfandRadius_substOpComplex]
  have hzr : gelfandRadius ϱ.substOp < ‖‖z‖‖ := by simpa using hz
  obtain ⟨_, hC⟩ := resolvent_eval_eq_tsum ϱ.substOpComplex hzc f b
  obtain ⟨hsumR, hR⟩ := resolvent_eval_eq_tsum ϱ.substOp hzr 1 b
  let absf : C(A, ℝ) := ⟨fun c ↦ ‖f c‖, f.continuous.norm⟩
  have hle_absf : ∀ c : A, absf c ≤ (‖f‖ • (1 : C(A, ℝ))) c := fun c ↦ by
    simpa [absf] using f.norm_coe_le_norm c
  have hterm_norm : ∀ n : ℕ, ‖(z ^ (n + 1))⁻¹ * ((ϱ.substOpComplex ^ n) f b)‖ ≤
      ‖f‖ * ((‖z‖ ^ (n + 1))⁻¹ * ((ϱ.substOp ^ n) 1 b)) := fun n ↦ by
    rw [norm_mul, norm_inv, norm_pow]
    have h1 := (ϱ.norm_substOpComplex_pow_apply_le n f b).trans (ϱ.substOp_pow_mono n hle_absf b)
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul] at h1
    calc (‖z‖ ^ (n + 1))⁻¹ * ‖((ϱ.substOpComplex ^ n) f) b‖
        ≤ (‖z‖ ^ (n + 1))⁻¹ * (‖f‖ * ((ϱ.substOp ^ n) 1 b)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ‖f‖ * ((‖z‖ ^ (n + 1))⁻¹ * ((ϱ.substOp ^ n) 1 b)) := by ring
  have hsum_norm : Summable (fun n : ℕ ↦ ‖(z ^ (n + 1))⁻¹ * ((ϱ.substOpComplex ^ n) f b)‖) :=
    (hsumR.mul_left ‖f‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm
  rw [hC, hR, ← hsumR.tsum_mul_left ‖f‖]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_norm
    (hsumR.mul_left ‖f‖))

/-! ### Pringsheim existence of a strictly positive natural length function -/

private lemma exists_poleOrder_leadingCoeff (ϱ : CompactSubstitution A) {z : ℂ}
    (hz_spec : z ∈ spectrum ℂ ϱ.substOpComplex)
    (hz_gt : ϱ.substOpComplex.essentialSpectralRadiusReal < ‖z‖) :
    ∃ (m : ℕ) (B : C(A, ℂ) →L[ℂ] C(A, ℂ)), 1 ≤ m ∧ B ≠ 0 ∧
      Tendsto (fun w : ℂ ↦ (w - z) ^ m • resolvent ϱ.substOpComplex w) (𝓝[≠] z) (𝓝 B) := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex A
  let M : C(A, ℂ) →L[ℂ] C(A, ℂ) := ϱ.substOpComplex
  let idOp : C(A, ℂ) →L[ℂ] C(A, ℂ) := 1
  obtain ⟨m₀, _, A_coeff, _, W, hWo, hzW, hWU, hWS, H, _, hDiffH, hEqH⟩ :=
    ContinuousLinearMap.hasFiniteRankPoleAt_sub_smul_of_essentialSpectralRadius_lt hz_spec hz_gt
  have hw_bij_fn : ∀ w ∈ W \ {z}, Function.Bijective (M - w • idOp) := fun w ⟨hwW, hwne⟩ ↦ by
    by_contra hnb; exact hwne (Set.mem_singleton_iff.mp (hWS ▸ ⟨hwW, ⟨hWU hwW, hnb⟩⟩))
  have hw_res_mem : ∀ w ∈ W \ {z}, w ∈ resolventSet ℂ M := fun w hw ↦ by
    rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one,
      show w • idOp - M = -(M - w • idOp) by abel]
    exact (ContinuousLinearMap.isUnit_iff_bijective.mpr (hw_bij_fn w hw)).neg
  have hcontH : ContinuousAt H z := hDiffH.continuousOn.continuousAt (hWo.mem_nhds hzW)
  have hne_coeff : ∃ k ∈ Finset.range m₀, A_coeff k ≠ 0 := by
    by_contra hzero; push Not at hzero
    obtain ⟨r, hr, hballW⟩ := Metric.isOpen_iff.mp hWo z hzW
    have hinv_lr : ∀ w ∈ Metric.ball z r \ {z},
        (M - w • idOp) * H w = idOp ∧ H w * (M - w • idOp) = idOp := fun w hw ↦ by
      have hwW : w ∈ W \ {z} := ⟨hballW hw.1, hw.2⟩
      have hp0 : PaperLib.ContinuousLinearMap.laurentPrincipalPart m₀ A_coeff z w = 0 := by
        rw [PaperLib.ContinuousLinearMap.laurentPrincipalPart_apply]
        exact Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk, smul_zero]
      have hL0 :
          PaperLib.ContinuousLinearMap.fredholmResolvent (fun s : ℂ ↦ M - s • idOp) w = H w := by
        have heq := hEqH w hwW; rwa [hp0, sub_zero] at heq
      obtain ⟨u, hu⟩ := ContinuousLinearMap.isUnit_iff_bijective.mpr (hw_bij_fn w hwW)
      rw [← hL0, PaperLib.ContinuousLinearMap.fredholmResolvent_eq_inverse,
        ← ContinuousLinearMap.ringInverse_eq_inverse, ← hu, Ring.inverse_unit]
      exact ⟨u.mul_inv, u.inv_mul⟩
    have hnhds : Metric.ball z r \ {z} ∈ 𝓝[≠] z :=
      sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds z hr) {z}
    have hlimSub : Tendsto (fun w : ℂ ↦ M - w • idOp) (𝓝[≠] z) (𝓝 (M - z • idOp)) :=
      (tendsto_const_nhds.sub (continuousAt_id.tendsto.smul_const idOp)).mono_left
        nhdsWithin_le_nhds
    have h1L := tendsto_nhds_unique (hlimSub.mul (hcontH.mono_left nhdsWithin_le_nhds))
      (tendsto_const_nhds.congr' (eventually_of_mem hnhds fun w hw ↦ (hinv_lr w hw).1.symm))
    have h1R := tendsto_nhds_unique ((hcontH.mono_left nhdsWithin_le_nhds).mul hlimSub)
      (tendsto_const_nhds.congr' (eventually_of_mem hnhds fun w hw ↦ (hinv_lr w hw).2.symm))
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz_spec
    exact hz_spec ⟨⟨z • idOp - M, -H z,
      by rw [mul_neg, ← neg_mul, neg_sub]; exact h1L,
      by rw [neg_mul, ← mul_neg, neg_sub]; exact h1R⟩, rfl⟩
  classical
  let K : Finset ℕ := (Finset.range m₀).filter (fun k ↦ A_coeff k ≠ 0)
  have hKne : K.Nonempty := by
    obtain ⟨k, hk1, hk2⟩ := hne_coeff; exact ⟨k, Finset.mem_filter.mpr ⟨hk1, hk2⟩⟩
  let p := K.max' hKne
  have hp_mem := Finset.mem_filter.mp (K.max'_mem hKne)
  have hp_lt : p < m₀ := Finset.mem_range.mp hp_mem.1
  have hgt_zero : ∀ k ∈ Finset.range m₀, p < k → A_coeff k = 0 := fun k hk hpk ↦ by
    by_contra hne; exact not_le_of_gt hpk (K.le_max' k (Finset.mem_filter.mpr ⟨hk, hne⟩))
  refine ⟨p + 1, -A_coeff p, Nat.succ_pos p, neg_ne_zero.mpr hp_mem.2, ?_⟩
  have hsum_lim :
      Tendsto (fun w : ℂ ↦ ∑ k ∈ Finset.range p, (w - z) ^ (p - k) • A_coeff k)
        (𝓝[≠] z) (𝓝 0) := by
    have hsum0 : Tendsto (fun w : ℂ ↦ ∑ k ∈ Finset.range p, (w - z) ^ (p - k) • A_coeff k)
        (𝓝 z) (𝓝 0) := by
      have hts := tendsto_finsetSum (Finset.range p) fun k hk ↦ by
        have hc : ContinuousAt (fun w : ℂ ↦ (w - z) ^ (p - k)) z :=
          ((continuous_id.sub continuous_const).pow (p - k)).continuousAt
        have ht : Tendsto (fun w : ℂ ↦ (w - z) ^ (p - k)) (𝓝 z) (𝓝 0) := by
          simpa [ContinuousAt, sub_self,
            zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk))] using hc.tendsto
        simpa using ht.smul_const (A_coeff k)
      simpa only [Finset.sum_const_zero] using hts
    exact hsum0.mono_left nhdsWithin_le_nhds
  have hH_lim : Tendsto (fun w : ℂ ↦ (w - z) ^ (p + 1) • H w) (𝓝[≠] z) (𝓝 0) := by
    have ht : ContinuousAt (fun w : ℂ ↦ (w - z) ^ (p + 1)) z :=
      ((continuous_id.sub continuous_const).pow (p + 1)).continuousAt
    rw [ContinuousAt, sub_self, zero_pow (Nat.succ_ne_zero p)] at ht
    simpa using (ht.mono_left nhdsWithin_le_nhds).smul (hcontH.mono_left nhdsWithin_le_nhds)
  have hlim_rem : Tendsto (fun w : ℂ ↦
      -A_coeff p - (∑ k ∈ Finset.range p, (w - z) ^ (p - k) • A_coeff k) -
        (w - z) ^ (p + 1) • H w) (𝓝[≠] z) (𝓝 (-A_coeff p)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := -A_coeff p)).sub hsum_lim).sub hH_lim
  refine hlim_rem.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hWo.mem_nhds hzW), self_mem_nhdsWithin] with w hwW hwne
  have hwne' : w - z ≠ 0 := sub_ne_zero.mpr hwne
  have hres_neg : resolvent M w =
      -PaperLib.ContinuousLinearMap.fredholmResolvent (fun s : ℂ ↦ M - s • idOp) w := by
    obtain ⟨u, hu⟩ := hw_res_mem w ⟨hwW, hwne⟩
    have hneg : M - w • idOp = ((-u : (C(A, ℂ) →L[ℂ] C(A, ℂ))ˣ) : C(A, ℂ) →L[ℂ] C(A, ℂ)) := by
      change M - w • idOp = -(u : C(A, ℂ) →L[ℂ] C(A, ℂ))
      rw [hu, Algebra.algebraMap_eq_smul_one]; abel
    rw [resolvent, ← hu, Ring.inverse_unit,
      PaperLib.ContinuousLinearMap.fredholmResolvent_eq_inverse,
      ← ContinuousLinearMap.ringInverse_eq_inverse, hneg, Ring.inverse_unit]; simp
  have hsplit : PaperLib.ContinuousLinearMap.laurentPrincipalPart m₀ A_coeff z w =
      ∑ k ∈ Finset.range (p + 1), ((w - z) ^ (k + 1))⁻¹ • A_coeff k := by
    rw [PaperLib.ContinuousLinearMap.laurentPrincipalPart_apply]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hp_lt)) fun k hk hkn ↦ ?_).symm
    simp only [Finset.mem_range, not_lt] at hk hkn
    rw [hgt_zero k (Finset.mem_range.mpr hk) hkn, smul_zero]
  rw [hres_neg, eq_add_of_sub_eq (hEqH w ⟨hwW, hwne⟩), hsplit, neg_add, smul_add, smul_neg,
    smul_neg, Finset.smul_sum, Finset.sum_range_succ, neg_add]
  have hp_term : (w - z) ^ (p + 1) • (((w - z) ^ (p + 1))⁻¹ • A_coeff p) = A_coeff p := by
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hwne'), one_smul]
  have hrem_sum : (∑ k ∈ Finset.range p, (w - z) ^ (p + 1) • (((w - z) ^ (k + 1))⁻¹ • A_coeff k)) =
      ∑ k ∈ Finset.range p, (w - z) ^ (p - k) • A_coeff k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < p := Finset.mem_range.mp hk
    rw [smul_smul]; congr 1
    apply mul_right_cancel₀ (pow_ne_zero (k + 1) hwne')
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero (k + 1) hwne'), mul_one, ← pow_add,
      show p - k + (k + 1) = p + 1 by omega]
  rw [hp_term, hrem_sum]; abel

private lemma sub_smul_resolvent_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} {w : ℂ} (hw : w ∈ resolventSet ℂ T) (x : E) :
    (w • (1 : E →L[ℂ] E) - T) (resolvent T w x) = x := by
  obtain ⟨u, hu⟩ := hw
  have hres : resolvent T w = (u⁻¹ : (E →L[ℂ] E)ˣ) := by rw [resolvent, ← hu, Ring.inverse_unit]
  rw [← Algebra.algebraMap_eq_smul_one, ← hu, hres, ← mul_apply_eq_comp, Units.mul_inv,
    one_apply_eq_self]

private lemma tendsto_one_add_mul_nhdsWithin {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun ε : ℝ ↦ (1 + (ε : ℂ)) * z) (𝓝[>] 0) (𝓝[≠] z) := by
  rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
  · have hc : Continuous (fun ε : ℝ ↦ (1 + (ε : ℂ)) * z) :=
      (continuous_const.add Complex.continuous_ofReal).mul continuous_const
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) heq
    rw [Set.mem_singleton_iff] at heq
    rcases mul_eq_zero.mp (by linear_combination heq : (ε : ℂ) * z = 0) with hε0 | hz0
    · exact hε.ne' (Complex.ofReal_eq_zero.mp hε0)
    · exact hz hz0

private lemma tendsto_one_add_real_nhdsWithin {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ (((1 + ε) * r : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] (r : ℂ)) := by
  rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun ε : ℝ ↦ (((1 + ε) * r : ℝ) : ℂ)) 0 :=
      (Complex.continuous_ofReal.comp (f := fun ε : ℝ ↦ (1 + ε) * r)
        ((continuous_const.add continuous_id).mul continuous_const)).continuousAt (x := (0 : ℝ))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) heq
    have h1 : (1 + ε) * r = r := Complex.ofReal_injective (Set.mem_singleton_iff.mp heq)
    nlinarith

private lemma norm_smul_resolvent_le_real [Nonempty A] (ϱ : CompactSubstitution A)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = gelfandRadius ϱ.substOp) (m : ℕ) (f₀ : C(A, ℂ)) {ε : ℝ}
    (hε : 0 < ε) :
    let r := gelfandRadius ϱ.substOp
    ‖((1 + (ε : ℂ)) * z₀ - z₀) ^ m • resolvent ϱ.substOpComplex ((1 + (ε : ℂ)) * z₀) f₀‖ ≤
      ‖f₀‖ * ‖(ε * r) ^ m • resolvent ϱ.substOp ((1 + ε) * r) 1‖ := by
  let r := gelfandRadius ϱ.substOp
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ϱ.one_le_gelfandRadius_substOp
  have hnorm_w : ‖(1 + (ε : ℂ)) * z₀‖ = (1 + ε) * r := by
    rw [norm_mul, show 1 + (ε : ℂ) = ((1 + ε : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), hz₀]
  have hpow_norm : ‖((1 + (ε : ℂ)) * z₀ - z₀) ^ m‖ = (ε * r) ^ m := by
    rw [show (1 + (ε : ℂ)) * z₀ - z₀ = (ε : ℂ) * z₀ by ring, norm_pow, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hε.le, hz₀]
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun b ↦ ?_
  rw [ContinuousMap.smul_apply, smul_eq_mul, norm_mul, hpow_norm]
  have hpt := norm_resolvent_substOpComplex_apply_le ϱ (by rw [hnorm_w]; nlinarith) f₀ b
  rw [hnorm_w] at hpt
  have hR_le : ((ε * r) ^ m • resolvent ϱ.substOp ((1 + ε) * r) 1) b ≤
      ‖(ε * r) ^ m • resolvent ϱ.substOp ((1 + ε) * r) 1‖ := ContinuousMap.apply_le_norm _ b
  rw [ContinuousMap.smul_apply, smul_eq_mul] at hR_le
  calc (ε * r) ^ m * ‖resolvent ϱ.substOpComplex ((1 + (ε : ℂ)) * z₀) f₀ b‖
      ≤ (ε * r) ^ m * (‖f₀‖ * resolvent ϱ.substOp ((1 + ε) * r) 1 b) :=
        mul_le_mul_of_nonneg_left hpt (by positivity)
    _ = ‖f₀‖ * ((ε * r) ^ m * resolvent ϱ.substOp ((1 + ε) * r) 1 b) := by ring
    _ ≤ ‖f₀‖ * ‖(ε * r) ^ m • resolvent ϱ.substOp ((1 + ε) * r) 1‖ :=
        mul_le_mul_of_nonneg_left hR_le (norm_nonneg _)

private lemma smul_resolvent_ofReal_one [Nonempty A] (ϱ : CompactSubstitution A) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    let r := gelfandRadius ϱ.substOp
    ((((1 + ε) * r : ℝ) : ℂ) - (r : ℂ)) ^ m •
        resolvent ϱ.substOpComplex (((1 + ε) * r : ℝ) : ℂ) (1 : C(A, ℂ)) =
      ofRealContinuousMap A ((ε * r) ^ m • resolvent ϱ.substOp ((1 + ε) * r) 1) := by
  let r := gelfandRadius ϱ.substOp
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ϱ.one_le_gelfandRadius_substOp
  have hres_eq := resolvent_substOpComplex_ofReal ϱ (by nlinarith : r < (1 + ε) * r) 1
  have h1c : (1 : C(A, ℂ)) = ofRealContinuousMap A 1 := by ext; simp
  rw [h1c]
  change ((((1 + ε) * r : ℝ) : ℂ) - (r : ℂ)) ^ m •
      resolvent ϱ.substOpComplex (((1 + ε) * r : ℝ) : ℂ) (ofRealContinuousMap A 1) = _
  rw [hres_eq, show (((1 + ε) * r : ℝ) : ℂ) - (r : ℂ) = ((ε * r : ℝ) : ℂ) by push_cast; ring]
  ext b
  simp only [ContinuousMap.smul_apply, ofRealContinuousMap_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_pow]
  rfl

private lemma exists_maxPole_peripheral [Nonempty A] {ϱ : CompactSubstitution A}
    (hqc : ϱ.IsQuasiCompactSubst) :
    let r : ℝ := gelfandRadius ϱ.substOp
    ∃ (z₀ : ℂ) (m : ℕ) (B₀ : C(A, ℂ) →L[ℂ] C(A, ℂ)),
      z₀ ∈ spectrum ℂ ϱ.substOpComplex ∧ ‖z₀‖ = r ∧ 1 ≤ m ∧ B₀ ≠ 0 ∧
      Tendsto (fun w : ℂ ↦ (w - z₀) ^ m • resolvent ϱ.substOpComplex w) (𝓝[≠] z₀) (𝓝 B₀) ∧
      ∀ z ∈ spectrum ℂ ϱ.substOpComplex, ‖z‖ = r →
        ∃ (m_z : ℕ) (B_z : C(A, ℂ) →L[ℂ] C(A, ℂ)), 1 ≤ m_z ∧ m_z ≤ m ∧ B_z ≠ 0 ∧
          Tendsto (fun w : ℂ ↦ (w - z) ^ m_z • resolvent ϱ.substOpComplex w) (𝓝[≠] z) (𝓝 B_z) := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex A
  let M_ℂ := ϱ.substOpComplex; let r : ℝ := gelfandRadius ϱ.substOp
  have hqc_lt : M_ℂ.essentialSpectralRadiusReal < r :=
    ϱ.isQuasiCompactSubst_iff_essentialSpectralRadiusReal_lt.mp hqc
  let S₀ : Set ℂ := spectrum ℂ M_ℂ ∩ {z : ℂ | ‖z‖ = r}
  have hS₀_fin : S₀.Finite :=
    (ContinuousLinearMap.finite_spectrum_inter_ge_essentialSpectralRadius M_ℂ hqc_lt).subset
      fun z ⟨hz1, hz2⟩ ↦ ⟨hz1, hz2.ge⟩
  have hS₀_ne : S₀.Nonempty := by
    have hb₀ := Classical.arbitrary A
    have : Nontrivial C(A, ℂ) := ⟨⟨1, 0, fun h ↦ by simpa using DFunLike.congr_fun h hb₀⟩⟩
    have : Nontrivial (C(A, ℂ) →L[ℂ] C(A, ℂ)) :=
      ⟨⟨1, 0, fun h ↦ by simpa using DFunLike.congr_fun h 1⟩⟩
    obtain ⟨z, hz_spec, hz_norm⟩ := spectrum.exists_nnNorm_eq_spectralRadius M_ℂ
    rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_coe_nnreal] at hz_norm
    refine ⟨z, hz_spec, ?_⟩
    change ‖z‖ = gelfandRadius ϱ.substOp; rw [← ϱ.gelfandRadius_substOpComplex]
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg z) (gelfandRadius_nonneg M_ℂ)).mp hz_norm
  classical
  have hex : ∀ z ∈ S₀, ∃ (m : ℕ) (B : C(A, ℂ) →L[ℂ] C(A, ℂ)), 1 ≤ m ∧ B ≠ 0 ∧
      Tendsto (fun w : ℂ ↦ (w - z) ^ m • resolvent M_ℂ w) (𝓝[≠] z) (𝓝 B) := fun z hz ↦
    exists_poleOrder_leadingCoeff ϱ hz.1 (by rw [hz.2]; exact hqc_lt)
  let ord : ℂ → ℕ := fun z ↦ if hz : z ∈ S₀ then (hex z hz).choose else 0
  let lead : ℂ → (C(A, ℂ) →L[ℂ] C(A, ℂ)) := fun z ↦
    if hz : z ∈ S₀ then (hex z hz).choose_spec.choose else 0
  have hord_spec : ∀ z ∈ S₀, 1 ≤ ord z ∧ lead z ≠ 0 ∧
      Tendsto (fun w : ℂ ↦ (w - z) ^ ord z • resolvent M_ℂ w) (𝓝[≠] z) (𝓝 (lead z)) :=
    fun z hz ↦ by simpa only [ord, lead, dite_eq_left hz] using (hex z hz).choose_spec.choose_spec
  obtain ⟨z₀, hz₀_fin, hz₀_max⟩ :=
    hS₀_fin.toFinset.exists_max_image ord (hS₀_fin.toFinset_nonempty.mpr hS₀_ne)
  have hz₀_mem : z₀ ∈ S₀ := hS₀_fin.mem_toFinset.mp hz₀_fin
  obtain ⟨hm_ge, hB₀_ne, hB₀_lim⟩ := hord_spec z₀ hz₀_mem
  refine ⟨z₀, ord z₀, lead z₀, hz₀_mem.1, hz₀_mem.2, hm_ge, hB₀_ne, hB₀_lim, fun z hz_s hz_n ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hord_spec z ⟨hz_s, hz_n⟩
  exact ⟨ord z, lead z, h1, hz₀_max z (hS₀_fin.mem_toFinset.mpr ⟨hz_s, hz_n⟩), h2, h3⟩

private lemma pringsheim_mem_spectrum [Nonempty A] {ϱ : CompactSubstitution A}
    {z₀ : ℂ} {m : ℕ} {B₀ : C(A, ℂ) →L[ℂ] C(A, ℂ)}
    (hz₀_norm : ‖z₀‖ = gelfandRadius ϱ.substOp) (hm_ge : 1 ≤ m) (hB₀_ne : B₀ ≠ 0)
    (hB₀_lim : Tendsto (fun w : ℂ ↦ (w - z₀) ^ m • resolvent ϱ.substOpComplex w)
      (𝓝[≠] z₀) (𝓝 B₀)) :
    (gelfandRadius ϱ.substOp : ℂ) ∈ spectrum ℂ ϱ.substOpComplex := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex A
  let M_ℂ := ϱ.substOpComplex; let r : ℝ := gelfandRadius ϱ.substOp
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ϱ.one_le_gelfandRadius_substOp
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (hz₀_norm ▸ hr_pos)
  obtain ⟨f₀, hf₀_ne⟩ : ∃ f₀ : C(A, ℂ), B₀ f₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hB₀_ne (ContinuousLinearMap.ext hall)
  have hB₀f₀_pos : 0 < ‖B₀ f₀‖ := norm_pos_iff.mpr hf₀_ne
  have hlim_z₀ : Tendsto (fun ε : ℝ ↦ ‖((1 + (ε : ℂ)) * z₀ - z₀) ^ m •
      resolvent M_ℂ ((1 + (ε : ℂ)) * z₀) f₀‖) (𝓝[>] 0) (𝓝 ‖B₀ f₀‖) :=
    (((ContinuousLinearMap.apply ℂ C(A, ℂ) f₀).continuous.tendsto _).comp
      (hB₀_lim.comp (tendsto_one_add_mul_nhdsWithin hz₀_ne))).norm
  by_contra hnot
  have hres_r : (r : ℂ) ∈ (M_ℂ.toLinearMap.toPMap ⊤).resolventSet := by
    by_contra hmem
    have hmem' : (r : ℂ) ∈ (M_ℂ.toLinearMap.toPMap ⊤).spectrum :=
      (LinearPMap.mem_spectrum_iff _ _).mpr hmem
    rw [ContinuousLinearMap.spectrum_toPMap_top M_ℂ] at hmem'
    exact hnot hmem'
  have hcont_res := (TauCeti.LinearPMap.analyticAt_resolvent hres_r).continuousAt
  have hlim_zero : Tendsto (fun ε : ℝ ↦ ‖((((1 + ε) * r : ℝ) : ℂ) - (r : ℂ)) ^ m •
      resolvent M_ℂ (((1 + ε) * r : ℝ) : ℂ) 1‖) (𝓝[>] 0) (𝓝 0) := by
    have hsub0 : Tendsto (fun w : ℂ ↦ (w - (r : ℂ)) ^ m) (𝓝[≠] (r : ℂ)) (𝓝 0) := by
      have ht : ContinuousAt (fun w : ℂ ↦ (w - (r : ℂ)) ^ m) (r : ℂ) :=
        ((continuous_id.sub continuous_const).pow m).continuousAt
      rw [ContinuousAt, sub_self, zero_pow (by omega)] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have hres_app : Tendsto (fun w : ℂ ↦ ((M_ℂ.toLinearMap.toPMap ⊤).resolvent w) 1)
        (𝓝[≠] (r : ℂ)) (𝓝 (((M_ℂ.toLinearMap.toPMap ⊤).resolvent (r : ℂ)) 1)) :=
      (((ContinuousLinearMap.apply ℂ C(A, ℂ) 1).continuous.tendsto _).comp
        (hcont_res : Tendsto (M_ℂ.toLinearMap.toPMap ⊤).resolvent (𝓝 (r : ℂ))
          (𝓝 ((M_ℂ.toLinearMap.toPMap ⊤).resolvent (r : ℂ))))).mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun w : ℂ ↦ (w - (r : ℂ)) ^ m •
        ((M_ℂ.toLinearMap.toPMap ⊤).resolvent w) 1) (𝓝[≠] (r : ℂ)) (𝓝 0) := by
      simpa using hsub0.smul hres_app
    have hcomp : Tendsto (fun ε : ℝ ↦ ‖((((1 + ε) * r : ℝ) : ℂ) - (r : ℂ)) ^ m •
        ((M_ℂ.toLinearMap.toPMap ⊤).resolvent (((1 + ε) * r : ℝ) : ℂ)) 1‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero] using
        (hprod.comp (tendsto_one_add_real_nhdsWithin hr_pos)).norm
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hw_gt : r < ‖(((1 + ε) * r : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; nlinarith
    have hw_res := (resolvent_eq_tsum_of_gelfandRadius_lt M_ℂ
      (by rwa [ϱ.gelfandRadius_substOpComplex])).1
    rw [ContinuousLinearMap.resolvent_toPMap_top M_ℂ hw_res]
  have hle := le_of_tendsto_of_tendsto hlim_z₀ (hlim_zero.const_mul ‖f₀‖)
    (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      dsimp only; rw [smul_resolvent_ofReal_one ϱ m hε, norm_ofRealContinuousMap]
      exact norm_smul_resolvent_le_real ϱ hz₀_norm m f₀ hε)
  linarith

private lemma exists_naturalLengthFunction_of_pringsheim [Nonempty A]
    {ϱ : CompactSubstitution A} (hqc : ϱ.IsQuasiCompactSubst) :
    ∃ ℓ₀ : C(A, ℝ), ϱ.IsNaturalLengthFunction ℓ₀ (gelfandRadius ϱ.substOp) := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex A
  let M_ℂ := ϱ.substOpComplex; let M_ℝ := ϱ.substOp; let r : ℝ := gelfandRadius M_ℝ
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ϱ.one_le_gelfandRadius_substOp
  obtain ⟨z₀, m, B₀, _, hz₀_norm, hm_ge, hB₀_ne, hB₀_lim, hmax_all⟩ :=
    exists_maxPole_peripheral hqc
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (hz₀_norm ▸ hr_pos)
  obtain ⟨f₀, hf₀_ne⟩ : ∃ f₀ : C(A, ℂ), B₀ f₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hB₀_ne (ContinuousLinearMap.ext hall)
  have hB₀f₀_pos : 0 < ‖B₀ f₀‖ := norm_pos_iff.mpr hf₀_ne
  have hlim_z₀ : Tendsto (fun ε : ℝ ↦ ‖((1 + (ε : ℂ)) * z₀ - z₀) ^ m •
      resolvent M_ℂ ((1 + (ε : ℂ)) * z₀) f₀‖) (𝓝[>] 0) (𝓝 ‖B₀ f₀‖) :=
    (((ContinuousLinearMap.apply ℂ C(A, ℂ) f₀).continuous.tendsto _).comp
      (hB₀_lim.comp (tendsto_one_add_mul_nhdsWithin hz₀_ne))).norm
  have hr_spec : (r : ℂ) ∈ spectrum ℂ M_ℂ :=
    pringsheim_mem_spectrum hz₀_norm hm_ge hB₀_ne hB₀_lim
  obtain ⟨m_r, B_r, hm_r_ge, hm_r_le, _, hB_r_lim⟩ :=
    hmax_all (r : ℂ) hr_spec (by simp [Complex.norm_real, abs_of_pos hr_pos, r, M_ℝ])
  let k : ℕ := m - m_r
  let w₀ : C(A, ℂ) := if k = 0 then B_r 1 else 0
  have hlim_w₀ : Tendsto (fun w : ℂ ↦ (w - (r : ℂ)) ^ m • resolvent M_ℂ w 1)
      (𝓝[≠] (r : ℂ)) (𝓝 w₀) := by
    have hpow : Tendsto (fun w : ℂ ↦ (w - (r : ℂ)) ^ k) (𝓝[≠] (r : ℂ))
        (𝓝 (if k = 0 then (1 : ℂ) else 0)) := by
      cases hk : k with
      | zero => simp
      | succ k' =>
        have ht : ContinuousAt (fun w : ℂ ↦ (w - (r : ℂ)) ^ (k' + 1)) (r : ℂ) :=
          ((continuous_id.sub continuous_const).pow (k' + 1)).continuousAt
        rw [ContinuousAt, sub_self, zero_pow (Nat.succ_ne_zero k')] at ht
        simpa using ht.mono_left nhdsWithin_le_nhds
    have hprod := hpow.smul (((ContinuousLinearMap.apply ℂ C(A, ℂ) 1).continuous.tendsto _).comp
      hB_r_lim)
    simp only [ContinuousLinearMap.apply_apply, Function.comp_apply] at hprod
    rw [show (if k = 0 then (1 : ℂ) else 0) • B_r 1 = w₀ by
      by_cases hk : k = 0 <;> simp [w₀, hk]] at hprod
    refine hprod.congr' (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only; simp only [M_ℂ, smul_apply, smul_smul, ← pow_add, show k + m_r = m by omega]
  have hlim_eps_w₀ : Tendsto (fun ε : ℝ ↦ ofRealContinuousMap A
      ((ε * r) ^ m • resolvent M_ℝ ((1 + ε) * r) 1)) (𝓝[>] 0) (𝓝 w₀) :=
    (hlim_w₀.comp (tendsto_one_add_real_nhdsWithin hr_pos)).congr'
      (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ smul_resolvent_ofReal_one ϱ m hε)
  have hw₀_ne : w₀ ≠ 0 := by
    have hnorm_lim : Tendsto (fun ε : ℝ ↦ ‖(ε * r) ^ m • resolvent M_ℝ ((1 + ε) * r) 1‖)
        (𝓝[>] 0) (𝓝 ‖w₀‖) := by simpa only [norm_ofRealContinuousMap] using hlim_eps_w₀.norm
    have hle := le_of_tendsto_of_tendsto hlim_z₀ (hnorm_lim.const_mul ‖f₀‖)
      (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
        norm_smul_resolvent_le_real ϱ hz₀_norm m f₀ hε)
    intro h0; rw [h0, norm_zero, mul_zero] at hle; linarith
  let ℓ₀ : C(A, ℝ) := reContinuousMap A w₀
  have him0 : imContinuousMap A w₀ = 0 :=
    tendsto_nhds_unique (((imContinuousMap A).continuous.tendsto w₀ |>.comp hlim_eps_w₀).congr
      fun _ ↦ imContinuousMap_ofRealContinuousMap _) tendsto_const_nhds
  have hw₀_ofReal : ofRealContinuousMap A ℓ₀ = w₀ := by
    have h := ofReal_re_add_I_smul_ofReal_im w₀; rwa [him0, map_zero, smul_zero, add_zero] at h
  have hℓ₀_ne : ℓ₀ ≠ 0 := fun h0 ↦ hw₀_ne (by rw [← hw₀_ofReal, h0, map_zero])
  have hℓ₀_nonneg : ∀ b : A, 0 ≤ ℓ₀ b := fun b ↦ by
    have hpt : Tendsto
        (fun ε : ℝ ↦ ((ε * r) ^ m • resolvent M_ℝ ((1 + ε) * r) 1) b) (𝓝[>] 0) (𝓝 (ℓ₀ b)) := by
      have hre := ((ContinuousMap.evalCLM ℝ b).continuous.tendsto _).comp
        (((reContinuousMap A).continuous.tendsto _).comp hlim_eps_w₀)
      simpa only [Function.comp_def, reContinuousMap_ofRealContinuousMap,
        ContinuousMap.evalCLM_apply] using hre
    refine ge_of_tendsto hpt ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_nonneg (pow_nonneg (mul_nonneg hε.le hr_pos.le) m)
      (resolvent_substOp_nonneg ϱ (by nlinarith) (fun _ ↦ zero_le_one) b)
  have hℓ₀_pos_ex : ∃ b : A, 0 < ℓ₀ b := by
    by_contra hall; push Not at hall
    exact hℓ₀_ne (ContinuousMap.ext fun b ↦ le_antisymm (hall b) (hℓ₀_nonneg b))
  have hM_eig : M_ℝ ℓ₀ = r • ℓ₀ := by
    have hM_ℂ_eig : ((r : ℂ) • (1 : C(A, ℂ) →L[ℂ] C(A, ℂ)) - M_ℂ) w₀ = 0 := by
      have hL := (((r : ℂ) • (1 : C(A, ℂ) →L[ℂ] C(A, ℂ)) - M_ℂ).continuous.tendsto w₀).comp
        hlim_eps_w₀
      have h1 : Tendsto (fun ε : ℝ ↦ ((ε * r : ℝ) : ℂ) ^ m • (1 : C(A, ℂ))) (𝓝[>] 0) (𝓝 0) := by
        have ht : ContinuousAt (fun ε : ℝ ↦ ((ε * r : ℝ) : ℂ) ^ m) 0 :=
          ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).pow m).continuousAt
        rw [ContinuousAt, zero_mul, Complex.ofReal_zero, zero_pow (by omega)] at ht
        simpa using (ht.mono_left nhdsWithin_le_nhds).smul_const (1 : C(A, ℂ))
      have h2 : Tendsto (fun ε : ℝ ↦ ((ε * r : ℝ) : ℂ) •
          ofRealContinuousMap A ((ε * r) ^ m • resolvent M_ℝ ((1 + ε) * r) 1)) (𝓝[>] 0) (𝓝 0) := by
        have ht : ContinuousAt (fun ε : ℝ ↦ ((ε * r : ℝ) : ℂ)) 0 :=
          (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).continuousAt
        rw [ContinuousAt, zero_mul, Complex.ofReal_zero] at ht
        simpa using (ht.mono_left nhdsWithin_le_nhds).smul hlim_eps_w₀
      refine tendsto_nhds_unique hL ((by simpa using h1.sub h2 :
        Tendsto (fun ε : ℝ ↦ ((ε * r : ℝ) : ℂ) ^ m • (1 : C(A, ℂ)) - ((ε * r : ℝ) : ℂ) •
          ofRealContinuousMap A ((ε * r) ^ m • resolvent M_ℝ ((1 + ε) * r) 1))
          (𝓝[>] 0) (𝓝 0)).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hw_gt : r < ‖(((1 + ε) * r : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; nlinarith
      have hres_id := sub_smul_resolvent_apply (resolvent_eq_tsum_of_gelfandRadius_lt M_ℂ
        (by rwa [ϱ.gelfandRadius_substOpComplex])).1 (1 : C(A, ℂ))
      have h1eq : ((((1 + ε) * r : ℝ) : ℂ) - (r : ℂ)) = ((ε * r : ℝ) : ℂ) := by push_cast; ring
      have h2eq : (r : ℂ) • (1 : C(A, ℂ) →L[ℂ] C(A, ℂ)) - M_ℂ =
          ((((1 + ε) * r : ℝ) : ℂ) • 1 - M_ℂ) - ((ε * r : ℝ) : ℂ) • 1 := by
        ext f b; simp; ring
      dsimp only [Function.comp_apply]
      rw [h2eq, sub_apply, smul_apply, one_apply_eq_self]; congr 1
      rw [← smul_resolvent_ofReal_one ϱ m hε, h1eq, map_smul, hres_id]
    have hMℂ : M_ℂ (ofRealContinuousMap A ℓ₀) = (r : ℂ) • ofRealContinuousMap A ℓ₀ := by
      rw [hw₀_ofReal]; exact (sub_eq_zero.mp hM_ℂ_eig).symm
    have hre := congrArg (reContinuousMap A) hMℂ
    rw [ϱ.substOpComplex_ofRealContinuousMap, reContinuousMap_ofRealContinuousMap,
      show (r : ℂ) • ofRealContinuousMap A ℓ₀ =
        ofRealContinuousMap A (r • ℓ₀) by ext; simp [ofRealContinuousMap_apply],
      reContinuousMap_ofRealContinuousMap] at hre
    exact hre
  exact ⟨ℓ₀, (ϱ.isNaturalLengthFunction_iff ℓ₀ r).mpr ⟨hℓ₀_nonneg, hℓ₀_pos_ex, hr_pos.ne', hM_eig⟩⟩

/-! ### Peripheral simplicity, simple spectral pole, and deflation -/

private lemma list_forall_eq_zero_of_sum_eq_zero_of_nonneg {l : List ℝ}
    (hnn : ∀ x ∈ l, 0 ≤ x) (hsum : l.sum = 0) : ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => intro _ hx; simp at hx
  | cons a t ih =>
    simp only [List.sum_cons] at hsum
    have ha : 0 ≤ a := hnn a List.mem_cons_self
    have ht : 0 ≤ t.sum := List.sum_nonneg fun y hy ↦ hnn y (List.mem_cons_of_mem a hy)
    intro x hx; rcases List.mem_cons.mp hx with rfl | hxt
    · linarith
    · exact ih (fun y hy ↦ hnn y (List.mem_cons_of_mem a hy)) (by linarith) x hxt

private lemma eq_gelfandRadius_and_smul_of_eigenvector [Nonempty A]
    {ϱ : CompactSubstitution A} (hprim : ϱ.IsPrimitive)
    {ℓ₀ : C(A, ℝ)} (hℓ₀ : ϱ.IsNaturalLengthFunction ℓ₀ (gelfandRadius ϱ.substOp))
    {z : ℂ} (hz : ‖z‖ = gelfandRadius ϱ.substOp)
    {g : C(A, ℂ)} (hg0 : g ≠ 0) (hMg : ϱ.substOpComplex g = z • g) :
    z = (gelfandRadius ϱ.substOp : ℂ) ∧ ∃ c : ℂ, g = c • ofRealContinuousMap A ℓ₀ := by
  let M_ℂ := ϱ.substOpComplex; let r : ℝ := gelfandRadius ϱ.substOp
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ϱ.one_le_gelfandRadius_substOp
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hℓ₀_pos : ∀ b : A, 0 < ℓ₀ b := hℓ₀.pos_of_isPrimitive hprim
  have hM_pow : ∀ n : ℕ, (M_ℂ ^ n) g = z ^ n • g := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hMg, smul_smul, pow_succ]
  obtain ⟨bmax, _, hbmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (g.continuous.norm.div ℓ₀.continuous fun b ↦ (hℓ₀_pos b).ne').continuousOn
  let α : ℝ := ‖g bmax‖ / ℓ₀ bmax
  have hα_pos : 0 < α := by
    obtain ⟨b₁, hb₁⟩ : ∃ b₁ : A, g b₁ ≠ 0 := by
      by_contra h0; push Not at h0; exact hg0 (ContinuousMap.ext h0)
    exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hb₁) (hℓ₀_pos b₁)) (hbmax (Set.mem_univ b₁))
  have hle_α : ∀ b : A, ‖g b‖ ≤ α * ℓ₀ b := fun b ↦
    (div_le_iff₀ (hℓ₀_pos b)).mp (hbmax (Set.mem_univ b))
  have hgbmax_eq : ‖g bmax‖ = α * ℓ₀ bmax := (div_mul_cancel₀ _ (hℓ₀_pos bmax).ne').symm
  have hsum_α : ∀ (n : ℕ) (b : A),
      ((ϱ.wordIter n b).map (fun c ↦ α * ℓ₀ c)).sum = α * r ^ n * ℓ₀ b := fun n b ↦ by
    change ((ϱ.wordIter n b).map (α • ℓ₀)).sum = _
    rw [← ϱ.substOp_pow_apply, map_smul, hℓ₀.substOp_pow n, ContinuousMap.smul_apply,
      ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  let S : Set A := {b : A | ‖g b‖ = α * ℓ₀ b}
  have hiter_mem_S : ∀ (n : ℕ) (d : A), d ∈ ϱ.wordIter n bmax → d ∈ S := fun n d hd ↦ by
    have hnorm_eq : ‖((M_ℂ ^ n) g) bmax‖ = α * r ^ n * ℓ₀ bmax := by
      rw [hM_pow n, ContinuousMap.smul_apply, smul_eq_mul, norm_mul, norm_pow, hz, hgbmax_eq]; ring
    have hnorm_le_sum : α * r ^ n * ℓ₀ bmax ≤ ((ϱ.wordIter n bmax).map (fun c ↦ ‖g c‖)).sum := by
      rw [← hnorm_eq, ϱ.substOpComplex_pow_apply]
      simpa [Function.comp_def] using norm_list_sum_le ((ϱ.wordIter n bmax).map fun c ↦ g c)
    have hsum_diff : ((ϱ.wordIter n bmax).map (fun c ↦ α * ℓ₀ c - ‖g c‖)).sum = 0 := by
      have hge := List.sum_le_sum (l := ϱ.wordIter n bmax) fun c _ ↦ hle_α c
      rw [hsum_α n bmax] at hge; rw [list_sum_map_sub, hsum_α n bmax]; linarith
    have h0 := list_forall_eq_zero_of_sum_eq_zero_of_nonneg (fun y hy ↦ by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy; exact sub_nonneg.mpr (hle_α c))
      hsum_diff (α * ℓ₀ d - ‖g d‖) (List.mem_map.mpr ⟨d, hd, rfl⟩)
    exact (sub_eq_zero.mp h0).symm
  have hS_dense : Dense S := dense_iff_inter_open.mpr fun U hU hUne ↦ by
    obtain ⟨n, hn⟩ := ϱ.isPrimitive_iff.mp hprim U hU hUne
    obtain ⟨d, hd_mem, hdU⟩ := hn bmax; exact ⟨d, hdU, hiter_mem_S n d hd_mem⟩
  have hS_univ : S = Set.univ :=
    (isClosed_eq g.continuous.norm (continuous_const.mul ℓ₀.continuous)).closure_eq.symm.trans
      hS_dense.closure_eq
  have hnorm_all : ∀ b : A, ‖g b‖ = α * ℓ₀ b := fun b ↦ show b ∈ S from hS_univ ▸ Set.mem_univ b
  let u : A → ℂ := fun b ↦ g b / ((α * ℓ₀ b : ℝ) : ℂ)
  have hu_cont : Continuous u := g.continuous.div (Complex.continuous_ofReal.comp
    (continuous_const.mul ℓ₀.continuous)) fun b ↦
    Complex.ofReal_ne_zero.mpr (mul_pos hα_pos (hℓ₀_pos b)).ne'
  have hu_norm : ∀ b : A, ‖u b‖ = 1 := fun b ↦ by
    have hpos : 0 < α * ℓ₀ b := mul_pos hα_pos (hℓ₀_pos b)
    simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, hnorm_all b,
      div_self hpos.ne']
  have hg_of_u : ∀ b : A, g b = ((α * ℓ₀ b : ℝ) : ℂ) * u b := fun b ↦
    (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (mul_pos hα_pos (hℓ₀_pos b)).ne')).symm
  have hu_iter : ∀ (n : ℕ) (b d : A), d ∈ ϱ.wordIter n b →
      u d = (z / (r : ℂ)) ^ n * u b := fun n b d hd ↦ by
    let ζ : ℂ := (z / (r : ℂ)) ^ n * u b
    have hζ_norm : ‖ζ‖ = 1 := by
      simp [ζ, r, hz, Complex.norm_real, abs_of_pos hr_pos, hu_norm b, div_self hr_pos.ne']
    have hζ_conj : starRingEnd ℂ ζ * ζ = 1 := by rw [Complex.conj_mul']; simp [hζ_norm]
    have hre1 : (starRingEnd ℂ ζ * ((M_ℂ ^ n) g b)).re = α * r ^ n * ℓ₀ b := by
      have hz_pow : z ^ n = (r : ℂ) ^ n * (z / (r : ℂ)) ^ n := by
        rw [← mul_pow, mul_div_cancel₀ _ hr_ne]
      rw [hM_pow n, ContinuousMap.smul_apply, smul_eq_mul, hz_pow, hg_of_u b,
        show starRingEnd ℂ ζ * ((r : ℂ) ^ n * (z / (r : ℂ)) ^ n * (((α * ℓ₀ b : ℝ) : ℂ) * u b)) =
          ((α * r ^ n * ℓ₀ b : ℝ) : ℂ) * (starRingEnd ℂ ζ * ζ) by simp only [ζ]; push_cast; ring,
        hζ_conj, mul_one, Complex.ofReal_re]
    have hre2 : (starRingEnd ℂ ζ * ((M_ℂ ^ n) g b)).re =
        ((ϱ.wordIter n b).map (fun c ↦ α * ℓ₀ c * (starRingEnd ℂ ζ * u c).re)).sum := by
      rw [ϱ.substOpComplex_pow_apply]
      induction (ϱ.wordIter n b) with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, Complex.add_re, ih]; congr 1
        rw [hg_of_u x, show starRingEnd ℂ ζ * (((α * ℓ₀ x : ℝ) : ℂ) * u x) =
          ((α * ℓ₀ x : ℝ) : ℂ) * (starRingEnd ℂ ζ * u x) by ring, Complex.re_ofReal_mul]
    have hsum_zero : ((ϱ.wordIter n b).map
        (fun c ↦ α * ℓ₀ c * (1 - (starRingEnd ℂ ζ * u c).re))).sum = 0 := by
      rw [show (fun c ↦ α * ℓ₀ c * (1 - (starRingEnd ℂ ζ * u c).re)) =
        fun c ↦ α * ℓ₀ c - α * ℓ₀ c * (starRingEnd ℂ ζ * u c).re by ext c; ring,
        list_sum_map_sub, hsum_α n b, ← hre2, hre1, sub_self]
    have hd_zero := list_forall_eq_zero_of_sum_eq_zero_of_nonneg (fun y hy ↦ by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
      exact mul_nonneg (mul_nonneg hα_pos.le (hℓ₀_pos c).le)
        (sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq <| by simp [hζ_norm, hu_norm c])))
      hsum_zero (α * ℓ₀ d * (1 - (starRingEnd ℂ ζ * u d).re)) (List.mem_map.mpr ⟨d, hd, rfl⟩)
    have hre_eq : (starRingEnd ℂ ζ * u d).re = 1 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hd_zero).resolve_left (mul_pos hα_pos (hℓ₀_pos d)).ne')).symm
    have him_eq : (starRingEnd ℂ ζ * u d).im = 0 := by
      have h1 : Complex.normSq (starRingEnd ℂ ζ * u d) = ‖starRingEnd ℂ ζ * u d‖ ^ 2 :=
        Complex.normSq_eq_norm_sq _
      rw [show ‖starRingEnd ℂ ζ * u d‖ = 1 by simp [hζ_norm, hu_norm d], one_pow,
        Complex.normSq_apply, ← sq, ← sq, hre_eq, one_pow] at h1
      nlinarith [sq_nonneg (starRingEnd ℂ ζ * u d).im]
    have hprod1 : starRingEnd ℂ ζ * u d = 1 :=
      Complex.ext (by simpa using hre_eq) (by simpa using him_eq)
    calc u d = ζ * (starRingEnd ℂ ζ * u d) := by
          rw [← mul_assoc, mul_comm ζ (starRingEnd ℂ ζ), hζ_conj, one_mul]
      _ = ζ := by rw [hprod1, mul_one]
  let b₀ := Classical.arbitrary A
  have hu_const : ∀ b : A, u b = u b₀ := fun b ↦ eq_of_forall_dist_le fun ε hε ↦ by
    obtain ⟨n, hn⟩ := ϱ.isPrimitive_iff.mp hprim {c : A | ‖u c - u b₀‖ < ε / 2}
      (isOpen_lt (hu_cont.sub continuous_const).norm continuous_const)
      ⟨b₀, by simpa using half_pos hε⟩
    obtain ⟨cb, hcb_mem, hcb_U⟩ := hn b; obtain ⟨cb₀, hcb₀_mem, hcb₀_U⟩ := hn b₀
    have hunit : ‖(z / (r : ℂ)) ^ n‖ = 1 := by
      simp [r, hz, Complex.norm_real, abs_of_pos hr_pos, div_self hr_pos.ne']
    have hcb_lt : ‖u cb - u b₀‖ < ε / 2 := hcb_U
    have hcb₀_lt : ‖u cb₀ - u b₀‖ < ε / 2 := hcb₀_U
    rw [dist_eq_norm, ← mul_one ‖u b - u b₀‖, ← hunit, mul_comm _ ‖_‖, ← norm_mul]
    rw [show (z / (r : ℂ)) ^ n * (u b - u b₀) =
      ((z / (r : ℂ)) ^ n * u b - u b₀) - ((z / (r : ℂ)) ^ n * u b₀ - u b₀) by ring,
      ← hu_iter n b cb hcb_mem, ← hu_iter n b₀ cb₀ hcb₀_mem]
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (ϱ.word_ne_nil b₀)
  have huz : u b₀ = (z / (r : ℂ)) * u b₀ := by
    have h := hu_iter 1 b₀ d (by simpa [wordIter_one] using hd); rwa [pow_one, hu_const d] at h
  have hzr : z / (r : ℂ) = 1 := sub_eq_zero.mp
    ((mul_eq_zero.mp (by linear_combination -huz : (z / (r : ℂ) - 1) * u b₀ = 0)).resolve_right
      (norm_pos_iff.mp (by rw [hu_norm b₀]; exact zero_lt_one)))
  refine ⟨(div_eq_one_iff_eq hr_ne).mp hzr, (α : ℂ) * u b₀, ?_⟩
  ext b; rw [hg_of_u b, hu_const b, ContinuousMap.smul_apply, ofRealContinuousMap_apply,
    smul_eq_mul]; push_cast; ring

private lemma norm_pow_substOpComplex_le_of_naturalLength [Nonempty A]
    {ϱ : CompactSubstitution A} (hprim : ϱ.IsPrimitive) {ℓ : C(A, ℝ)}
    (hℓ : ϱ.IsNaturalLengthFunction ℓ (gelfandRadius ϱ.substOp)) :
    ∃ C > 0, ∀ n : ℕ, ‖ϱ.substOpComplex ^ n‖ ≤ C * (gelfandRadius ϱ.substOp) ^ n := by
  have hpos : ∀ b : A, 0 < ℓ b := hℓ.pos_of_isPrimitive hprim
  obtain ⟨bmin, _, hbmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty ℓ.continuous.continuousOn
  let m : ℝ := ℓ bmin
  have hm_pos : 0 < m := hpos bmin
  have hℓ_norm_pos : 0 < ‖ℓ‖ :=
    lt_of_lt_of_le hm_pos ((le_abs_self m).trans (ContinuousMap.norm_coe_le_norm ℓ bmin))
  refine ⟨‖ℓ‖ / m, div_pos hℓ_norm_pos hm_pos, fun n ↦ ?_⟩
  rw [ϱ.norm_substOpComplex_pow n]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
    (ContinuousMap.norm_le _ (by positivity)).2 fun b ↦ ?_
  let g : C(A, ℝ) := ⟨fun c ↦ |f c|, f.continuous.norm⟩
  have hbound : ∀ c : A, g c ≤ ((‖f‖ / m) • ℓ) c := fun c ↦ by
    have hmc : 1 ≤ ℓ c / m := (one_le_div hm_pos).mpr (hbmin (Set.mem_univ c))
    calc g c = |f c| := rfl
      _ ≤ ‖f‖ * (ℓ c / m) := (ContinuousMap.norm_coe_le_norm f c).trans
          (le_mul_of_one_le_right (norm_nonneg f) hmc)
      _ = ((‖f‖ / m) • ℓ) c := by simp [ContinuousMap.smul_apply, smul_eq_mul]; ring
  have h1 : |((ϱ.substOp ^ n) f) b| ≤ ((ϱ.substOp ^ n) g) b := by
    rw [ϱ.substOp_pow_apply, ϱ.substOp_pow_apply]
    simpa only [Real.norm_eq_abs, Function.comp_def, g, ContinuousMap.coe_mk, List.map_map] using
      norm_list_sum_le ((ϱ.wordIter n b).map fun c ↦ f c)
  have h2 := ϱ.substOp_pow_mono n hbound b
  rw [map_smul, hℓ.substOp_pow n, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
    smul_eq_mul, smul_eq_mul] at h2
  calc ‖((ϱ.substOp ^ n) f) b‖ = |((ϱ.substOp ^ n) f) b| := Real.norm_eq_abs _
    _ ≤ (‖f‖ / m) * ((gelfandRadius ϱ.substOp) ^ n * ℓ b) := h1.trans h2
    _ ≤ (‖f‖ / m) * ((gelfandRadius ϱ.substOp) ^ n * ‖ℓ‖) := by
        gcongr; exact (le_abs_self (ℓ b)).trans (ContinuousMap.norm_coe_le_norm ℓ b)
    _ = (‖ℓ‖ / m) * (gelfandRadius ϱ.substOp) ^ n * ‖f‖ := by ring

private lemma mem_spectrum_of_naturalLength {ϱ : CompactSubstitution A}
    {ℓ : C(A, ℝ)} (hℓ : ϱ.IsNaturalLengthFunction ℓ (gelfandRadius ϱ.substOp)) :
    (gelfandRadius ϱ.substOp : ℂ) ∈ spectrum ℂ ϱ.substOpComplex := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex A
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hu
  rcases (ϱ.isNaturalLengthFunction_iff ℓ _).mp hℓ with ⟨_, ⟨b₀, hb₀⟩, _, heig⟩
  have hne : ofRealContinuousMap A ℓ ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun f : C(A, ℂ) ↦ (f b₀).re) h0
    simp only [ofRealContinuousMap_apply, Complex.ofReal_re, ContinuousMap.zero_apply,
      Complex.zero_re] at hev; linarith
  have heigℂ : ϱ.substOpComplex (ofRealContinuousMap A ℓ) =
      (gelfandRadius ϱ.substOp : ℂ) • ofRealContinuousMap A ℓ := by
    rw [ϱ.substOpComplex_ofRealContinuousMap, heig]; ext b; simp [ofRealContinuousMap_apply]
  exact hne ((ContinuousLinearMap.isUnit_iff_bijective.mp hu).injective (by simp [heigℂ]))

/-- At `r = gelfandRadius ϱ.substOp`, `r` is a simple spectral pole of `ϱ.substOpComplex` and the
range of its point Riesz projection is spanned by `ofRealContinuousMap A ℓ`. -/
lemma simplePole_and_range_span [Nonempty A] {ϱ : CompactSubstitution A}
    (hprim : ϱ.IsPrimitive) (hqc : ϱ.IsQuasiCompactSubst) {ℓ : C(A, ℝ)}
    (hℓ : ϱ.IsNaturalLengthFunction ℓ (gelfandRadius ϱ.substOp)) :
    let r : ℝ := gelfandRadius ϱ.substOp
    let P := (ϱ.substOpComplex.toLinearMap.toPMap ⊤).pointRieszProjection (r : ℂ)
    (ϱ.substOpComplex.toLinearMap.toPMap ⊤).IsSimpleSpectralPole (r : ℂ) ∧
      LinearMap.range P.toLinearMap = Submodule.span ℂ {ofRealContinuousMap A ℓ} := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex A
  let M_ℂ := ϱ.substOpComplex; let r : ℝ := gelfandRadius ϱ.substOp
  let P := (M_ℂ.toLinearMap.toPMap ⊤).pointRieszProjection (r : ℂ)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ϱ.one_le_gelfandRadius_substOp
  have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hr_spec : (r : ℂ) ∈ spectrum ℂ M_ℂ := mem_spectrum_of_naturalLength hℓ
  have hqc_lt : M_ℂ.essentialSpectralRadiusReal < ‖(r : ℂ)‖ := by
    rw [hr_norm]; exact ϱ.isQuasiCompactSubst_iff_essentialSpectralRadiusReal_lt.mp hqc
  have hiso :=
    ContinuousLinearMap.isIsolatedSpectralPoint_of_essentialSpectralRadius_lt hr_spec hqc_lt
  have hmax :=
    ContinuousLinearMap.maxGenEigenspace_eq_range_pointRieszProjection_of_essentialSpectralRadius_lt
      hr_spec hqc_lt
  rcases (ϱ.isNaturalLengthFunction_iff ℓ r).mp hℓ with ⟨_, ⟨b₀, hb₀⟩, _, hℓ_eig⟩
  have hle_eig : LinearMap.range P.toLinearMap ≤ Module.End.eigenspace M_ℂ.toLinearMap (r : ℂ) := by
    intro y hy; rw [← hmax] at hy; rw [Module.End.mem_eigenspace_iff]; by_contra hne
    let D : C(A, ℂ) →ₗ[ℂ] C(A, ℂ) := M_ℂ.toLinearMap - (r : ℂ) • 1
    have hsub_ne : D y ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by simpa [D] using h0))
    obtain ⟨k₀, _, hk₀⟩ := Module.End.mem_genEigenspace.mp hy
    have hex_k : ∃ k : ℕ, (D ^ k) y = 0 := ⟨k₀, by simpa [D, LinearMap.mem_ker] using hk₀⟩
    classical
    let k : ℕ := Nat.find hex_k
    have hk_eq : (D ^ k) y = 0 := Nat.find_spec hex_k
    have hk_ge : 2 ≤ k := by
      by_contra hlt; rcases show k = 0 ∨ k = 1 by omega with hk0 | hk1
      · rw [hk0, pow_zero] at hk_eq; exact hsub_ne (by simp [show y = 0 from hk_eq])
      · rw [hk1, pow_one] at hk_eq; exact hsub_ne hk_eq
    let p : ℕ := k - 2; let h : C(A, ℂ) := (D ^ p) y; let v : C(A, ℂ) := D h
    have hv_ne : v ≠ 0 := by
      rw [show v = (D ^ (p + 1)) y by rw [pow_succ', mul_apply_eq_comp]]
      exact Nat.find_min hex_k (by omega)
    have hv_eig : M_ℂ v = (r : ℂ) • v := sub_eq_zero.mp <| by
      change D v = 0
      rw [show D v = (D ^ (p + 1 + 1)) y by
        simp only [v, h, pow_succ', mul_apply_eq_comp], show p + 1 + 1 = k by omega]
      exact hk_eq
    obtain ⟨_, c, hc⟩ := eq_gelfandRadius_and_smul_of_eigenvector hprim hℓ hr_norm hv_ne hv_eig
    have hc_ne : c ≠ 0 := fun hc0 ↦ hv_ne (by simp [hc, hc0])
    let h' : C(A, ℂ) := c⁻¹ • h
    have hh'_eq : M_ℂ h' = (r : ℂ) • h' + ofRealContinuousMap A ℓ := by
      have h1 : D h' = ofRealContinuousMap A ℓ := by
        dsimp only [h']; rw [map_smul, show D h = v from rfl, hc, smul_smul,
          inv_mul_cancel₀ hc_ne, one_smul]
      exact (eq_add_of_sub_eq (by simpa [D] using h1)).trans (add_comm _ _)
    have hMℓ : M_ℂ (ofRealContinuousMap A ℓ) = (r : ℂ) • ofRealContinuousMap A ℓ := by
      rw [ϱ.substOpComplex_ofRealContinuousMap, hℓ_eig]; ext b; simp [ofRealContinuousMap_apply]
    have hiter : ∀ n : ℕ, (M_ℂ ^ (n + 1)) h' =
        (r : ℂ) ^ (n + 1) • h' + ((n + 1 : ℂ) * (r : ℂ) ^ n) • ofRealContinuousMap A ℓ := by
      intro n; induction n with
      | zero => simp [hh'_eq]
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul M_ℂ ((r : ℂ) ^ (n + 1)) h',
          hh'_eq, map_smul, hMℓ]
        ext b; simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
        push_cast; ring
    obtain ⟨C, _, hC⟩ := norm_pow_substOpComplex_le_of_naturalLength hprim hℓ
    have hℓ_pos : 0 < ‖ℓ‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hb₀
    have hgrowth : ∀ n : ℕ, (n + 1 : ℝ) ≤ (C + 1) * r * ‖h'‖ / ‖ℓ‖ := fun n ↦ by
      have hsub : ((n + 1 : ℂ) * (r : ℂ) ^ n) • ofRealContinuousMap A ℓ =
          (M_ℂ ^ (n + 1)) h' - (r : ℂ) ^ (n + 1) • h' := eq_sub_of_add_eq' (hiter n).symm
      have hnorm_lhs : ‖((n + 1 : ℂ) * (r : ℂ) ^ n) • ofRealContinuousMap A ℓ‖ =
          ((n : ℝ) + 1) * r ^ n * ‖ℓ‖ := by
        rw [norm_smul, norm_mul, show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow, hr_norm,
          norm_ofRealContinuousMap]
      have hnorm_rhs : ‖(M_ℂ ^ (n + 1)) h' - (r : ℂ) ^ (n + 1) • h'‖ ≤
          (C + 1) * r * ‖h'‖ * r ^ n := by
        calc ‖(M_ℂ ^ (n + 1)) h' - (r : ℂ) ^ (n + 1) • h'‖
            ≤ ‖(M_ℂ ^ (n + 1)) h'‖ + ‖(r : ℂ) ^ (n + 1) • h'‖ := norm_sub_le _ _
          _ ≤ ‖M_ℂ ^ (n + 1)‖ * ‖h'‖ + r ^ (n + 1) * ‖h'‖ :=
              add_le_add (ContinuousLinearMap.le_opNorm _ _) (by rw [norm_smul, norm_pow, hr_norm])
          _ ≤ (C * r ^ (n + 1)) * ‖h'‖ + r ^ (n + 1) * ‖h'‖ :=
              add_le_add (mul_le_mul_of_nonneg_right (hC (n + 1)) (norm_nonneg _)) le_rfl
          _ = (C + 1) * r * ‖h'‖ * r ^ n := by rw [pow_succ']; ring
      have hle_rn : ((n : ℝ) + 1) * ‖ℓ‖ * r ^ n ≤ ((C + 1) * r * ‖h'‖) * r ^ n := by
        have h1 := hnorm_lhs.symm.trans_le (hsub ▸ hnorm_rhs); linarith
      exact (le_div_iff₀ hℓ_pos).mpr (le_of_mul_le_mul_right hle_rn (pow_pos hr_pos n))
    obtain ⟨N, hN⟩ := exists_nat_gt ((C + 1) * r * ‖h'‖ / ‖ℓ‖)
    exact not_lt_of_ge (hgrowth N) (by linarith)
  have hge_eig : Module.End.eigenspace M_ℂ.toLinearMap (r : ℂ) ≤ LinearMap.range P.toLinearMap :=
    fun y hy ↦ LinearPMap.eigenspace_subset_range_pointRieszProjection hiso
      (x := ⟨y, Submodule.mem_top⟩) (Module.End.mem_eigenspace_iff.mp hy)
  have hrange_eq : LinearMap.range P.toLinearMap = Module.End.eigenspace M_ℂ.toLinearMap (r : ℂ) :=
    le_antisymm hle_eig hge_eig
  have hsp : (M_ℂ.toLinearMap.toPMap ⊤).IsSimpleSpectralPole (r : ℂ) := by
    rw [LinearPMap.isSimpleSpectralPole_iff_range_eq_eigenspace hiso, hrange_eq]; ext x
    simp only [Module.End.mem_eigenspace_iff, Submodule.mem_map, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype, sub_eq_zero]
    exact ⟨fun h ↦ ⟨⟨x, Submodule.mem_top⟩, h.symm, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy.symm⟩
  have hspan_eq : LinearMap.range P.toLinearMap = Submodule.span ℂ {ofRealContinuousMap A ℓ} := by
    rw [hrange_eq]; ext y; constructor
    · intro hy; rw [Module.End.mem_eigenspace_iff] at hy
      by_cases hy0 : y = 0
      · subst hy0; exact Submodule.zero_mem _
      · obtain ⟨_, c, hc⟩ := eq_gelfandRadius_and_smul_of_eigenvector hprim hℓ hr_norm hy0 hy
        rw [hc]; exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
    · intro hy; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [Module.End.mem_eigenspace_iff]
      change M_ℂ (c • ofRealContinuousMap A ℓ) = (r : ℂ) • (c • ofRealContinuousMap A ℓ)
      rw [map_smul, ϱ.substOpComplex_ofRealContinuousMap, hℓ_eig, smul_comm]
      congr 1; ext b; simp [ofRealContinuousMap_apply]
  exact ⟨hsp, hspan_eq⟩

/-- **Existence and uniqueness of the natural length function**: for every primitive
quasi-compact substitution `ϱ` on a nonempty compact alphabet `A`, there exists a strictly
positive natural length function `ℓ` with eigenvalue `gelfandRadius ϱ.substOp`, and any other
natural length function `(ℓ', lam')` has `lam' = gelfandRadius ϱ.substOp` and `ℓ' = c • ℓ` for
some `c > 0`. -/
theorem exists_unique_naturalLengthFunction [Nonempty A] {ϱ : CompactSubstitution A}
    (hprim : ϱ.IsPrimitive) (hqc : ϱ.IsQuasiCompactSubst) :
    ∃ ℓ : C(A, ℝ), ϱ.IsNaturalLengthFunction ℓ (gelfandRadius ϱ.substOp) ∧
      (∀ b : A, 0 < ℓ b) ∧
      ∀ (ℓ' : C(A, ℝ)) (lam' : ℝ), ϱ.IsNaturalLengthFunction ℓ' lam' →
        lam' = gelfandRadius ϱ.substOp ∧ ∃ c : ℝ, 0 < c ∧ ℓ' = c • ℓ := by
  obtain ⟨ℓ, hℓ⟩ := exists_naturalLengthFunction_of_pringsheim hqc
  have hpos : ∀ b : A, 0 < ℓ b := hℓ.pos_of_isPrimitive hprim
  refine ⟨ℓ, hℓ, hpos, fun ℓ' lam' hℓ' ↦ ?_⟩
  have hlam' : lam' = gelfandRadius ϱ.substOp := hℓ'.eq_gelfandRadius_of_isPrimitive hprim
  subst hlam'; refine ⟨rfl, ?_⟩
  have hr_pos : 0 < gelfandRadius ϱ.substOp :=
    lt_of_lt_of_le zero_lt_one ϱ.one_le_gelfandRadius_substOp
  have hr_norm : ‖(gelfandRadius ϱ.substOp : ℂ)‖ = gelfandRadius ϱ.substOp := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  rcases (ϱ.isNaturalLengthFunction_iff ℓ' _).mp hℓ' with ⟨_, ⟨b₀, hb₀⟩, _, hℓ'_eig_eq⟩
  have hℓ'_ne : ofRealContinuousMap A ℓ' ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun f : C(A, ℂ) ↦ (f b₀).re) h0
    simp only [ofRealContinuousMap_apply, Complex.ofReal_re, ContinuousMap.zero_apply,
      Complex.zero_re] at hev; linarith
  have hℓ'_eig : ϱ.substOpComplex (ofRealContinuousMap A ℓ') =
      (gelfandRadius ϱ.substOp : ℂ) • ofRealContinuousMap A ℓ' := by
    rw [ϱ.substOpComplex_ofRealContinuousMap, hℓ'_eig_eq]; ext b; simp [ofRealContinuousMap_apply]
  obtain ⟨_, c, hc⟩ := eq_gelfandRadius_and_smul_of_eigenvector hprim hℓ hr_norm hℓ'_ne hℓ'_eig
  have hre : ℓ' = c.re • ℓ := by
    have h := congrArg (reContinuousMap A) hc
    rw [reContinuousMap_ofRealContinuousMap] at h
    rw [h]; ext b; simp [reContinuousMap_apply, ofRealContinuousMap_apply]
  have hc_pos : 0 < c.re := by
    have heval := DFunLike.congr_fun hre b₀
    simp only [ContinuousMap.smul_apply, smul_eq_mul] at heval
    exact pos_of_mul_pos_left (heval ▸ hb₀ : 0 < c.re * ℓ b₀) (hpos b₀).le
  exact ⟨c.re, hc_pos, hre⟩

/-- On a nontrivial compact Hausdorff alphabet, any primitive substitution has spectral radius
strictly greater than `1`. -/
theorem one_lt_gelfandRadius_of_nontrivial [T2Space A] [Nontrivial A]
    {ϱ : CompactSubstitution A} (hprim : ϱ.IsPrimitive) :
    1 < gelfandRadius ϱ.substOp :=
  hprim.one_lt_gelfandRadius_substOp

/-- The peripheral spectrum `{z ∈ spectrum ℂ ϱ.substOpComplex | ‖z‖ = gelfandRadius ϱ.substOp}`
of a primitive quasi-compact substitution equals `{gelfandRadius ϱ.substOp}`. -/
theorem peripheral_spectrum_eq_singleton [Nonempty A] {ϱ : CompactSubstitution A}
    (hprim : ϱ.IsPrimitive) (hqc : ϱ.IsQuasiCompactSubst) :
    spectrum ℂ ϱ.substOpComplex ∩ {z : ℂ | ‖z‖ = gelfandRadius ϱ.substOp} =
      {(gelfandRadius ϱ.substOp : ℂ)} := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex A
  obtain ⟨ℓ, hℓ, _, _⟩ := exists_unique_naturalLengthFunction hprim hqc
  have hr_pos : 0 < gelfandRadius ϱ.substOp :=
    lt_of_lt_of_le zero_lt_one ϱ.one_le_gelfandRadius_substOp
  have hqc_lt : ϱ.substOpComplex.essentialSpectralRadiusReal < gelfandRadius ϱ.substOp :=
    ϱ.isQuasiCompactSubst_iff_essentialSpectralRadiusReal_lt.mp hqc
  ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
  · rintro ⟨hz_spec, hz_norm⟩
    obtain ⟨g, hg0, hMg⟩ := ContinuousLinearMap.exists_eigenvector_of_essentialSpectralRadius_lt
      hz_spec (hz_norm.symm ▸ hqc_lt)
    exact (eq_gelfandRadius_and_smul_of_eigenvector hprim hℓ hz_norm hg0 hMg).1
  · rintro rfl
    exact ⟨mem_spectrum_of_naturalLength hℓ,
      by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]⟩

/-- The spectral radius `gelfandRadius ϱ.substOp` is a simple spectral pole of
`ϱ.substOpComplex`. -/
theorem isSimpleSpectralPole_substOpComplex [Nonempty A] {ϱ : CompactSubstitution A}
    (hprim : ϱ.IsPrimitive) (hqc : ϱ.IsQuasiCompactSubst) :
    (ϱ.substOpComplex.toLinearMap.toPMap ⊤).IsSimpleSpectralPole
      (gelfandRadius ϱ.substOp : ℂ) := by
  obtain ⟨ℓ, hℓ, _, _⟩ := exists_unique_naturalLengthFunction hprim hqc
  exact (simplePole_and_range_span hprim hqc hℓ).1

/-- For every primitive quasi-compact substitution on a nonempty compact alphabet, the subleading
spectral radius satisfies `ϱ.subleadingRadius < gelfandRadius ϱ.substOp`. -/
theorem subleadingRadius_lt_gelfandRadius [Nonempty A] {ϱ : CompactSubstitution A}
    (hprim : ϱ.IsPrimitive) (hqc : ϱ.IsQuasiCompactSubst) :
    ϱ.subleadingRadius < gelfandRadius ϱ.substOp := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex A
  let r : ℝ := gelfandRadius ϱ.substOp
  have hqc_lt : ϱ.substOpComplex.essentialSpectralRadiusReal < r :=
    ϱ.isQuasiCompactSubst_iff_essentialSpectralRadiusReal_lt.mp hqc
  let ρ : ℝ := (ϱ.substOpComplex.essentialSpectralRadiusReal + r) / 2
  have hρ_gt : ϱ.substOpComplex.essentialSpectralRadiusReal < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < r := by dsimp [ρ]; linarith
  have hρ_nn : 0 ≤ ρ := (ContinuousLinearMap.essentialSpectralRadiusReal_nonneg _).trans hρ_gt.le
  let S : Set ℂ := (spectrum ℂ ϱ.substOpComplex ∩ {z : ℂ | ρ ≤ ‖z‖}) \ {(r : ℂ)}
  have hS_fin : S.Finite :=
    (ContinuousLinearMap.finite_spectrum_inter_ge_essentialSpectralRadius ϱ.substOpComplex
      hρ_gt).subset Set.sdiff_subset
  have hS_lt : ∀ z ∈ S, ‖z‖ < r := fun z ⟨⟨hz_spec, _⟩, hz_ne⟩ ↦ by
    refine lt_of_le_of_ne ((norm_le_gelfandRadius_of_mem_spectrum hz_spec).trans
      ϱ.gelfandRadius_substOpComplex.le) fun heq ↦ hz_ne ?_
    have hmem : z ∈ spectrum ℂ ϱ.substOpComplex ∩ {w : ℂ | ‖w‖ = r} := ⟨hz_spec, heq⟩
    rwa [peripheral_spectrum_eq_singleton hprim hqc] at hmem
  classical
  let Sfin : Finset ℂ := hS_fin.toFinset
  let r' : ℝ := if hne : Sfin.Nonempty then max ρ (Sfin.sup' hne fun z ↦ ‖z‖) else ρ
  have hr'_lt : r' < r := by
    by_cases hne : Sfin.Nonempty
    · dsimp only [r']; rw [dite_eq_left hne, max_lt_iff]
      exact ⟨hρ_lt, (Finset.sup'_lt_iff hne).mpr fun z hz ↦ hS_lt z (hS_fin.mem_toFinset.mp hz)⟩
    · dsimp only [r']; rw [dite_eq_right hne]; exact hρ_lt
  have hle_ρ : ρ ≤ r' := by
    by_cases hne : Sfin.Nonempty
    · dsimp only [r']; rw [dite_eq_left hne]; exact le_max_left _ _
    · dsimp only [r']; rw [dite_eq_right hne]
  have hsub_le : ϱ.subleadingRadius ≤ r' := by
    refine csSup_le (Set.insert_nonempty 0 _) ?_
    rintro x (rfl | ⟨z, ⟨hz_spec, hz_ne⟩, rfl⟩)
    · exact hρ_nn.trans hle_ρ
    · by_cases hρz : ρ ≤ ‖z‖
      · have hzS : z ∈ Sfin := hS_fin.mem_toFinset.mpr ⟨⟨hz_spec, hρz⟩, hz_ne⟩
        dsimp only [r']; rw [dite_eq_left ⟨z, hzS⟩]
        exact le_max_of_le_right (Finset.le_sup' (fun w : ℂ ↦ ‖w‖) hzS)
      · exact (le_of_not_ge hρz).trans hle_ρ
  exact hsub_le.trans_lt hr'_lt

/-- Spectral-cycle and idempotent-commutation properties of the point Riesz projection at
`r = gelfandRadius ϱ.substOp`. -/
lemma peripheral_rieszProjection_props [Nonempty A] {ϱ : CompactSubstitution A}
    (hprim : ϱ.IsPrimitive) (hqc : ϱ.IsQuasiCompactSubst) :
    let M_ℂ := ϱ.substOpComplex
    let r : ℝ := gelfandRadius ϱ.substOp
    let P := (M_ℂ.toLinearMap.toPMap ⊤).pointRieszProjection (r : ℂ)
    (r : ℂ) ∈ spectrum ℂ M_ℂ ∧
      (M_ℂ.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint (r : ℂ) ∧
      ∃ C : TauCeti.Contour.Cycle,
        (M_ℂ.toLinearMap.toPMap ⊤).IsSpectralCycle {(r : ℂ)} C ∧
        P = (M_ℂ.toLinearMap.toPMap ⊤).rieszProjection C ∧ P * P = P ∧ Commute M_ℂ P ∧
        ∀ k : ℕ, (M_ℂ * (1 - P)) ^ (k + 1) = M_ℂ ^ (k + 1) * (1 - P) := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex A
  let M_ℂ := ϱ.substOpComplex; let r : ℝ := gelfandRadius ϱ.substOp
  let P := (M_ℂ.toLinearMap.toPMap ⊤).pointRieszProjection (r : ℂ)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ϱ.one_le_gelfandRadius_substOp
  have hqc_lt : M_ℂ.essentialSpectralRadiusReal < ‖(r : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact ϱ.isQuasiCompactSubst_iff_essentialSpectralRadiusReal_lt.mp hqc
  have hr_spec : (r : ℂ) ∈ spectrum ℂ M_ℂ :=
    ((peripheral_spectrum_eq_singleton hprim hqc).symm ▸ Set.mem_singleton (r : ℂ)).1
  have hiso := ContinuousLinearMap.isIsolatedSpectralPoint_of_essentialSpectralRadius_lt
    hr_spec hqc_lt
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  have hP_eq := LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC
  have hP_idem : P * P = P := LinearPMap.pointRieszProjection_mul_self hiso
  have hP_comm : Commute M_ℂ P := ContinuousLinearMap.ext fun x ↦ by
    dsimp only [P]; rw [mul_apply_eq_comp, mul_apply_eq_comp, hP_eq]
    exact (LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet ⟨x, Submodule.mem_top⟩).symm
  have hT_pow : ∀ k : ℕ, (M_ℂ * (1 - P)) ^ (k + 1) = M_ℂ ^ (k + 1) * (1 - P) := fun k ↦ by
    have h1P : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hP_idem, sub_self, sub_zero]
    have hcomm : Commute M_ℂ (1 - P) := (Commute.one_right M_ℂ).sub_right hP_comm
    induction k with
    | zero => simp
    | succ k ih =>
      calc (M_ℂ * (1 - P)) ^ (k + 2)
          = (M_ℂ * (1 - P)) ^ (k + 1) * (M_ℂ * (1 - P)) := pow_succ _ _
        _ = (M_ℂ ^ (k + 1) * (1 - P)) * (M_ℂ * (1 - P)) := by rw [ih]
        _ = M_ℂ ^ (k + 1) * ((1 - P) * M_ℂ) * (1 - P) := by simp only [mul_assoc]
        _ = M_ℂ ^ (k + 1) * (M_ℂ * (1 - P)) * (1 - P) := by rw [hcomm.eq]
        _ = (M_ℂ ^ (k + 1) * M_ℂ) * ((1 - P) * (1 - P)) := by simp only [mul_assoc]
        _ = M_ℂ ^ (k + 2) * (1 - P) := by rw [← pow_succ, h1P]
  exact ⟨hr_spec, hiso, C, hC, hP_eq, hP_idem, hP_comm, hT_pow⟩

private lemma spectrum_mul_one_sub_idem_sdiff_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {M P : E →L[ℂ] E} (hP : P * P = P)
    (hMP : Commute M P)
    (hinv : ∀ x ∈ LinearMap.ker P.toLinearMap, M x ∈ LinearMap.ker P.toLinearMap) :
    let N := LinearMap.ker P.toLinearMap
    let TN : N →L[ℂ] N := (M.comp N.subtypeL).codRestrict N fun x ↦ hinv x x.2
    spectrum ℂ (M * (1 - P)) \ {0} = spectrum ℂ TN \ {0} := by
  let N := LinearMap.ker P.toLinearMap
  let TN : N →L[ℂ] N := (M.comp N.subtypeL).codRestrict N fun x ↦ hinv x x.2
  let T := M * (1 - P)
  have hTP : T * P = 0 := by dsimp [T]; rw [mul_assoc, sub_mul, one_mul, hP, sub_self, mul_zero]
  have hPT : P * T = 0 := by
    dsimp [T]; rw [← mul_assoc, ← hMP.eq, mul_assoc, mul_sub, mul_one, hP, sub_self, mul_zero]
  ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine and_congr_left fun hz0 ↦ ?_
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  constructor
  · intro ⟨U, hU⟩
    have hU' : (U : E →L[ℂ] E) = z • 1 - T := hU
    have hP_comm_U : Commute P (U : E →L[ℂ] E) := by
      rw [Commute, SemiconjBy, hU', mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
        one_mul, hPT, hTP]
    have hP_comm_Uinv : Commute P (U.inv : E →L[ℂ] E) := by
      have h := congrArg (fun Z ↦ U.inv * Z * U.inv) hP_comm_U.eq
      simp only [mul_assoc] at h
      rw [← mul_assoc U.inv U.val, U.inv_val, one_mul, U.val_inv, mul_one] at h; exact h.symm
    let R_N : N →L[ℂ] N := (U.inv.comp N.subtypeL).codRestrict N fun y ↦ by
      change P (U.inv (y : E)) = 0
      rw [← mul_apply_eq_comp, hP_comm_Uinv.eq, mul_apply_eq_comp, show P (y : E) = 0 from y.2,
        map_zero]
    have hTy : ∀ y : N, T (y : E) = M (y : E) := fun y ↦ by
      change M ((y : E) - P (y : E)) = M (y : E); rw [show P (y : E) = 0 from y.2, sub_zero]
    refine ⟨⟨z • 1 - TN, R_N, ?_, ?_⟩, rfl⟩
    · ext y; change z • (R_N y : E) - (TN (R_N y) : E) = (y : E)
      rw [show (TN (R_N y) : E) = T (R_N y : E) from (hTy (R_N y)).symm]
      have hsub : z • (R_N y : E) - T (R_N y : E) = (U : E →L[ℂ] E) (R_N y : E) := by
        rw [hU']; rfl
      rw [hsub]
      change (U : E →L[ℂ] E) (U.inv (y : E)) = (y : E)
      rw [← mul_apply_eq_comp, U.val_inv, one_apply_eq_self]
    · ext y; change U.inv ((z • 1 - TN) y : E) = (y : E)
      have h1 : ((z • 1 - TN) y : E) = (z • (1 : E →L[ℂ] E) - T) (y : E) := by
        change z • (y : E) - M (y : E) = z • (y : E) - T (y : E); rw [hTy y]
      rw [h1, ← hU', ← mul_apply_eq_comp, U.inv_val, one_apply_eq_self]
  · intro ⟨U, hU⟩
    have hU' : (U : N →L[ℂ] N) = z • 1 - TN := hU
    let Q_N : E →L[ℂ] N := (1 - P).codRestrict N fun x ↦ by
      change P (x - P x) = 0; rw [map_sub, ← mul_apply_eq_comp, hP, sub_self]
    let R : E →L[ℂ] E := z⁻¹ • P + N.subtypeL ∘L (U.inv : N →L[ℂ] N) ∘L Q_N
    refine ⟨⟨z • 1 - T, R, ?_, ?_⟩, rfl⟩
    · ext x
      have h1 : (z • (1 : E →L[ℂ] E) - T) (P x) = z • P x := by
        simp only [sub_apply, smul_apply, one_apply_eq_self]
        rw [show T (P x) = 0 by rw [← mul_apply_eq_comp, hTP, zero_apply], sub_zero]
      have h2 : (z • (1 : E →L[ℂ] E) - T) (U.inv (Q_N x) : E) = (Q_N x : E) := by
        have hTU : T (U.inv (Q_N x) : E) = (TN (U.inv (Q_N x)) : E) := by
          change M ((U.inv (Q_N x) : E) - P (U.inv (Q_N x) : E)) = M (U.inv (Q_N x) : E)
          rw [show P (U.inv (Q_N x) : E) = 0 from (U.inv (Q_N x)).2, sub_zero]
        change z • (U.inv (Q_N x) : E) - T (U.inv (Q_N x) : E) = (Q_N x : E)
        rw [hTU]
        have hval : (z • 1 - TN) (U.inv (Q_N x)) = Q_N x := by
          rw [← hU', ← mul_apply_eq_comp, U.val_inv, one_apply_eq_self]
        exact congrArg Subtype.val hval
      change (z • (1 : E →L[ℂ] E) - T) (z⁻¹ • P x + (U.inv (Q_N x) : E)) = x
      rw [map_add, map_smul, h1, h2, smul_smul, inv_mul_cancel₀ hz0, one_smul]
      change P x + (x - P x) = x; abel
    · ext x
      have hPTx : P (T x) = 0 := by rw [← mul_apply_eq_comp, hPT, zero_apply]
      have hPQ : P ((z • (1 : E →L[ℂ] E) - T) x) = z • P x := by
        simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, hPTx, sub_zero]
      have hQN_eq : Q_N ((z • (1 : E →L[ℂ] E) - T) x) = (z • 1 - TN) (Q_N x) := by
        apply Subtype.ext
        change (z • x - T x) - P (z • x - T x) = z • (x - P x) - (TN (Q_N x) : E)
        rw [map_sub, map_smul, hPTx, sub_zero, show (TN (Q_N x) : E) = T x from rfl, smul_sub]
        abel
      change z⁻¹ • P ((z • (1 : E →L[ℂ] E) - T) x) +
          (U.inv (Q_N ((z • (1 : E →L[ℂ] E) - T) x)) : E) = x
      rw [hPQ, smul_smul, inv_mul_cancel₀ hz0, one_smul, hQN_eq, ← hU', ← mul_apply_eq_comp,
        U.inv_val, one_apply_eq_self]
      change P x + (x - P x) = x; abel

/-- The deflated operator `ϱ.substOpComplex * (1 - P_r)` has Gelfand spectral radius equal to
`ϱ.subleadingRadius`. -/
theorem gelfandRadius_deflated_substOpComplex [Nonempty A] {ϱ : CompactSubstitution A}
    (hprim : ϱ.IsPrimitive) (hqc : ϱ.IsQuasiCompactSubst) :
    gelfandRadius (ϱ.substOpComplex *
      (1 - (ϱ.substOpComplex.toLinearMap.toPMap ⊤).pointRieszProjection
        (gelfandRadius ϱ.substOp : ℂ))) = ϱ.subleadingRadius := by
  have : CompleteSpace C(A, ℂ) := completeSpace_continuousMap_complex A
  let M_ℂ := ϱ.substOpComplex; let r : ℝ := gelfandRadius ϱ.substOp
  let P := (M_ℂ.toLinearMap.toPMap ⊤).pointRieszProjection (r : ℂ); let T := M_ℂ * (1 - P)
  obtain ⟨_, _, C, hC, hP_eq, hP_idem, hP_comm, _⟩ := peripheral_rieszProjection_props hprim hqc
  let P₀ := (M_ℂ.toLinearMap.toPMap ⊤).rieszProjection C
  let N₀ := LinearMap.ker P₀.toLinearMap
  have : CompleteSpace N₀ := P₀.isClosed_ker.completeSpace_coe
  have hP₀_idem : P₀ * P₀ = P₀ := by dsimp only [P₀, M_ℂ]; rw [← hP_eq]; exact hP_idem
  have hP₀_comm : Commute M_ℂ P₀ := by dsimp only [P₀, M_ℂ]; rw [← hP_eq]; exact hP_comm
  have hN₀_inv : ∀ x ∈ N₀, M_ℂ x ∈ N₀ := fun x hx ↦ by
    change P₀ (M_ℂ x) = 0
    rw [← mul_apply_eq_comp, ← hP₀_comm.eq, mul_apply_eq_comp, show P₀ x = 0 from hx, map_zero]
  let TN₀ : N₀ →L[ℂ] N₀ := (M_ℂ.comp N₀.subtypeL).codRestrict N₀ fun x ↦ hN₀_inv x x.2
  have hpmap : TN₀.toLinearMap.toPMap ⊤ = LinearPMap.spectralPartOnKer hC.isIn_resolventSet := by
    apply LinearPMap.ext
    · ext x; rw [LinearMap.toPMap_domain, LinearPMap.mem_spectralPartOnKer_domain]; simp
    · intro x _ hg; exact Subtype.ext
        (LinearPMap.coe_spectralPartOnKer_apply hC.isIn_resolventSet ⟨x, hg⟩).symm
  have hTN₀_spec : spectrum ℂ TN₀ = spectrum ℂ M_ℂ \ {(r : ℂ)} := by
    rw [← ContinuousLinearMap.spectrum_toPMap_top TN₀, hpmap,
      LinearPMap.spectrum_spectralPartOnKer hC, ContinuousLinearMap.spectrum_toPMap_top]
  have hspec_T_sdiff : spectrum ℂ T \ {0} = (spectrum ℂ M_ℂ \ {(r : ℂ)}) \ {0} := by
    have h := spectrum_mul_one_sub_idem_sdiff_zero hP₀_idem hP₀_comm hN₀_inv
    dsimp only at h
    rw [show M_ℂ * (1 - P₀) = T by dsimp only [T, P₀, M_ℂ]; rw [← hP_eq], hTN₀_spec] at h
    exact h
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.ofReal_le_ofReal_iff ϱ.subleadingRadius_nonneg,
      ← spectrum.spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
    by_cases hz0 : z = 0
    · subst hz0; simpa using ϱ.subleadingRadius_nonneg
    · have hz' : z ∈ (spectrum ℂ M_ℂ \ {(r : ℂ)}) \ {0} := hspec_T_sdiff ▸ ⟨hz, hz0⟩
      exact ϱ.norm_le_subleadingRadius_of_mem_spectrum_ne hz'.1.1 hz'.1.2
  · refine csSup_le (Set.insert_nonempty 0 _) ?_
    rintro x (rfl | ⟨z, ⟨hz_spec, hz_ne⟩, rfl⟩)
    · exact gelfandRadius_nonneg T
    · by_cases hz0 : z = 0
      · subst hz0; simpa using gelfandRadius_nonneg T
      · exact norm_le_gelfandRadius_of_mem_spectrum
          (hspec_T_sdiff ▸ ⟨⟨hz_spec, hz_ne⟩, hz0⟩ : z ∈ spectrum ℂ T \ {0}).1

end SpectralGapTheory

end CompactSubstitution

end Dynamics
