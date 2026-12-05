/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ConvectiveCurl
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiGluing

/-!
# Div–Curl Spaces, Bogovskiĭ Inf–Sup Stability, Gaffney Bounds, and Curl Energy Identities

Abstract and concrete Hilbert-space infrastructure for div–curl boundary value problems and
regularized Hodge–Oseen systems: div–curl subspaces and Euclidean graph norms, Bogovskiĭ
right-inverses and Babuška–Brezzi inf–sup stability (with unconditional (under standard Lean axioms)
instantiation on
connected bounded Lipschitz domains), Friedrichs/Gaffney div–curl inequalities and graph-norm
equivalence, and curl–curl trace compatibility and `ε`-uniform Hodge–Oseen curl energy bounds.

## Main declarations

* Subspaces & graph norms: `pressureZeroMeanSubmodule`, `zeroNormalTraceSubmodule`,
  `h1ZeroNormalSubmodule`, `h0DivInterHCurlSubmodule`, `hdivNormSq`, `hdivNorm`, `hcurlNormSq`,
  `hcurlNorm`, `h1GraphNormSq`, `h1GraphNorm`, `hdivCurlNormSq`, `hdivCurlNorm`.
* Bogovskiĭ & inf–sup: `HasBogovskiiDivRightInverse`, `bogovskiiWitness`, `pressureDivBilin`,
  `HasBogovskiiDivRightInverse.satisfiesInfSupWith_pressureDivBilin`,
  `HasBogovskiiDivRightInverse.norm_pressure_le`, `hasBogovskiiDivRightInverse_sobolevH10Vec`,
  `satisfiesInfSupWith_sobolevH10Vec_div`.
* Friedrichs & Gaffney: `HasFriedrichsDivCurlL2Bound`, `HasGaffneyH1Bound`,
  `HasConvexGaffneyH1Bound`, `h1GraphNorm_equiv_hdivCurlNorm`.
* Curl–curl energy: `normalTrace_curlCurl_eq_zero_of_tangentialTrace_curl_eq_zero`,
  `curlCurl_mem_zeroNormalTraceSubmodule`, `inner_curl_curl_curlCurl_eq_norm_sq`,
  `neg_inner_convective_curlCurl_eq_inner_matrixRowCross`, `hodgeOseen_curl_energy_identity`,
  `hodgeOseen_curl_norm_bound`.
-/

@[expose] public section
noncomputable section
namespace TauCeti.PDE

open PaperLib.Analysis.PDE

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Section 1: Div–Curl Subspaces and Graph Norms -/

section Subspaces
section ZeroMean
variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Closed zero-mean subspace `ker meanOp` of a normed space `Q`. -/
def pressureZeroMeanSubmodule (meanOp : Q →L[ℝ] ℝ) : Submodule ℝ Q := meanOp.ker

theorem pressureZeroMeanSubmodule_def (meanOp : Q →L[ℝ] ℝ) :
    pressureZeroMeanSubmodule meanOp = meanOp.ker := by rfl

@[simp, grind =] theorem mem_pressureZeroMeanSubmodule_iff {meanOp : Q →L[ℝ] ℝ} {q : Q} :
    q ∈ pressureZeroMeanSubmodule meanOp ↔ meanOp q = 0 := by rfl

/-- The zero-mean subspace `pressureZeroMeanSubmodule meanOp` is closed in `Q`. -/
theorem isClosed_pressureZeroMeanSubmodule (meanOp : Q →L[ℝ] ℝ) :
    IsClosed (pressureZeroMeanSubmodule meanOp : Set Q) := meanOp.isClosed_ker

/-- On a Banach space `Q`, `pressureZeroMeanSubmodule meanOp` is complete. -/
theorem completeSpace_pressureZeroMeanSubmodule [CompleteSpace Q] (meanOp : Q →L[ℝ] ℝ) :
    CompleteSpace (pressureZeroMeanSubmodule meanOp) :=
  (isClosed_pressureZeroMeanSubmodule meanOp).completeSpace_coe

end ZeroMean

section Traces
variable {V B : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup B] [Module ℝ B]

/-- Subspace of vector fields with vanishing normal boundary trace `ker normalTrace`. -/
def zeroNormalTraceSubmodule (normalTrace : V →ₗ[ℝ] B) : Submodule ℝ V := LinearMap.ker normalTrace

theorem zeroNormalTraceSubmodule_def (normalTrace : V →ₗ[ℝ] B) :
    zeroNormalTraceSubmodule normalTrace = LinearMap.ker normalTrace := by rfl

@[simp, grind =] theorem mem_zeroNormalTraceSubmodule_iff {normalTrace : V →ₗ[ℝ] B} {v : V} :
    v ∈ zeroNormalTraceSubmodule normalTrace ↔ normalTrace v = 0 := by rfl

/-- Subspace `H¹ ∩ H₀(div)` of `H¹` fields with vanishing normal trace. -/
def h1ZeroNormalSubmodule (h1Sub : Submodule ℝ V) (normalTrace : V →ₗ[ℝ] B) : Submodule ℝ V :=
  h1Sub ⊓ zeroNormalTraceSubmodule normalTrace

theorem h1ZeroNormalSubmodule_def (h1Sub : Submodule ℝ V) (normalTrace : V →ₗ[ℝ] B) :
    h1ZeroNormalSubmodule h1Sub normalTrace = h1Sub ⊓ zeroNormalTraceSubmodule normalTrace := by rfl

@[simp, grind =]
theorem mem_h1ZeroNormalSubmodule_iff {h1Sub : Submodule ℝ V} {normalTrace : V →ₗ[ℝ] B} {v : V} :
    v ∈ h1ZeroNormalSubmodule h1Sub normalTrace ↔ v ∈ h1Sub ∧ normalTrace v = 0 := by rfl

/-- Subspace `H₀(div) ∩ H(curl)` of fields in `hdivSub ∩ hcurlSub` with vanishing normal trace. -/
def h0DivInterHCurlSubmodule (hdivSub hcurlSub : Submodule ℝ V) (normalTrace : V →ₗ[ℝ] B) :
    Submodule ℝ V := (hdivSub ⊓ zeroNormalTraceSubmodule normalTrace) ⊓ hcurlSub

theorem h0DivInterHCurlSubmodule_def (hdivSub hcurlSub : Submodule ℝ V) (normalTrace : V →ₗ[ℝ] B) :
    h0DivInterHCurlSubmodule hdivSub hcurlSub normalTrace =
      (hdivSub ⊓ zeroNormalTraceSubmodule normalTrace) ⊓ hcurlSub := by rfl

@[simp, grind =] theorem mem_h0DivInterHCurlSubmodule_iff {hdivSub hcurlSub : Submodule ℝ V}
    {normalTrace : V →ₗ[ℝ] B} {v : V} :
    v ∈ h0DivInterHCurlSubmodule hdivSub hcurlSub normalTrace ↔
      (v ∈ hdivSub ∧ normalTrace v = 0) ∧ v ∈ hcurlSub := by rfl

end Traces
end Subspaces

section GraphNorms

private theorem sqrt_triple_add_le (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2 + (c₁ + c₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2 + c₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2 + c₂ ^ 2) := by
  have hcs : a₁ * a₂ + b₁ * b₂ + c₁ * c₂ ≤
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2 + c₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2 + c₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by
      nlinarith [sq_nonneg (a₁ * b₂ - b₁ * a₂), sq_nonneg (b₁ * c₂ - c₁ * b₂),
        sq_nonneg (c₁ * a₂ - a₁ * c₂)])
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; nlinarith

private theorem sqrt_triple_smul {a b d : ℝ} (c : ℝ) :
    Real.sqrt ((|c| * a) ^ 2 + (|c| * b) ^ 2 + (|c| * d) ^ 2) =
      |c| * Real.sqrt (a ^ 2 + b ^ 2 + d ^ 2) := by
  rw [show (|c| * a) ^ 2 + (|c| * b) ^ 2 + (|c| * d) ^ 2 = |c| ^ 2 * (a ^ 2 + b ^ 2 + d ^ 2) by
      ring, Real.sqrt_mul (sq_nonneg |c|), Real.sqrt_sq (abs_nonneg c)]

variable {V Q W G : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup Q]
  [SeminormedAddCommGroup W] [SeminormedAddCommGroup G]

/-- Squared `H(div)` graph norm `‖v‖² + ‖divOp v‖²`. -/
def hdivNormSq (divOp : V → Q) (v : V) : ℝ := ‖v‖ ^ 2 + ‖divOp v‖ ^ 2

/-- `H(div)` graph norm `√(‖v‖² + ‖divOp v‖²)`. -/
def hdivNorm (divOp : V → Q) (v : V) : ℝ := Real.sqrt (hdivNormSq divOp v)

theorem hdivNormSq_def (divOp : V → Q) (v : V) :
    hdivNormSq divOp v = ‖v‖ ^ 2 + ‖divOp v‖ ^ 2 := by rfl

theorem hdivNorm_def (divOp : V → Q) (v : V) :
    hdivNorm divOp v = Real.sqrt (hdivNormSq divOp v) := by rfl

theorem hdivNormSq_nonneg (divOp : V → Q) (v : V) : 0 ≤ hdivNormSq divOp v := by
  rw [hdivNormSq_def]; positivity

theorem hdivNorm_nonneg (divOp : V → Q) (v : V) : 0 ≤ hdivNorm divOp v := Real.sqrt_nonneg _

@[simp] theorem hdivNorm_sq (divOp : V → Q) (v : V) : hdivNorm divOp v ^ 2 = hdivNormSq divOp v :=
  Real.sq_sqrt (hdivNormSq_nonneg divOp v)

theorem hdivNorm_zero {divOp : V → Q} (h0 : divOp 0 = 0) : hdivNorm divOp 0 = 0 := by
  simp [hdivNorm_def, hdivNormSq_def, h0]

theorem norm_le_hdivNorm (divOp : V → Q) (v : V) : ‖v‖ ≤ hdivNorm divOp v :=
  le_of_sq_le_sq (by rw [hdivNorm_sq, hdivNormSq_def]; linarith [sq_nonneg ‖divOp v‖])
    (hdivNorm_nonneg divOp v)

theorem norm_div_le_hdivNorm (divOp : V → Q) (v : V) : ‖divOp v‖ ≤ hdivNorm divOp v :=
  le_of_sq_le_sq (by rw [hdivNorm_sq, hdivNormSq_def]; linarith [sq_nonneg ‖v‖])
    (hdivNorm_nonneg divOp v)

theorem hdivNorm_add_le {divOp : V → Q} {u v : V} (hadd : divOp (u + v) = divOp u + divOp v) :
    hdivNorm divOp (u + v) ≤ hdivNorm divOp u + hdivNorm divOp v := by
  have h1 : hdivNormSq divOp (u + v) ≤ (‖u‖ + ‖v‖) ^ 2 + (‖divOp u‖ + ‖divOp v‖) ^ 2 := by
    rw [hdivNormSq_def, hadd]; gcongr
    exacts [norm_add_le u v, norm_add_le (divOp u) (divOp v)]
  exact (Real.sqrt_le_sqrt h1).trans
    (by simpa [hdivNorm_def, hdivNormSq_def] using
      sqrt_triple_add_le ‖u‖ ‖divOp u‖ 0 ‖v‖ ‖divOp v‖ 0)

/-- Squared `H(curl)` graph norm `‖v‖² + ‖curlOp v‖²`. -/
def hcurlNormSq (curlOp : V → W) (v : V) : ℝ := ‖v‖ ^ 2 + ‖curlOp v‖ ^ 2

/-- `H(curl)` graph norm `√(‖v‖² + ‖curlOp v‖²)`. -/
def hcurlNorm (curlOp : V → W) (v : V) : ℝ := Real.sqrt (hcurlNormSq curlOp v)

theorem hcurlNormSq_def (curlOp : V → W) (v : V) :
    hcurlNormSq curlOp v = ‖v‖ ^ 2 + ‖curlOp v‖ ^ 2 := by rfl

theorem hcurlNorm_def (curlOp : V → W) (v : V) :
    hcurlNorm curlOp v = Real.sqrt (hcurlNormSq curlOp v) := by rfl

theorem hcurlNormSq_nonneg (curlOp : V → W) (v : V) : 0 ≤ hcurlNormSq curlOp v :=
  hdivNormSq_nonneg curlOp v

theorem hcurlNorm_nonneg (curlOp : V → W) (v : V) : 0 ≤ hcurlNorm curlOp v := Real.sqrt_nonneg _

@[simp] theorem hcurlNorm_sq (curlOp : V → W) (v : V) :
    hcurlNorm curlOp v ^ 2 = hcurlNormSq curlOp v := Real.sq_sqrt (hcurlNormSq_nonneg curlOp v)

theorem hcurlNorm_zero {curlOp : V → W} (h0 : curlOp 0 = 0) : hcurlNorm curlOp 0 = 0 :=
  hdivNorm_zero h0

theorem norm_le_hcurlNorm (curlOp : V → W) (v : V) : ‖v‖ ≤ hcurlNorm curlOp v :=
  norm_le_hdivNorm curlOp v

theorem norm_curl_le_hcurlNorm (curlOp : V → W) (v : V) : ‖curlOp v‖ ≤ hcurlNorm curlOp v :=
  norm_div_le_hdivNorm curlOp v

theorem hcurlNorm_add_le {curlOp : V → W} {u v : V} (hadd : curlOp (u + v) = curlOp u + curlOp v) :
    hcurlNorm curlOp (u + v) ≤ hcurlNorm curlOp u + hcurlNorm curlOp v := hdivNorm_add_le hadd

/-- Squared `H¹` graph norm `‖v‖² + ‖gradOp v‖²`. -/
def h1GraphNormSq (gradOp : V → G) (v : V) : ℝ := ‖v‖ ^ 2 + ‖gradOp v‖ ^ 2

/-- `H¹` graph norm `√(‖v‖² + ‖gradOp v‖²)`. -/
def h1GraphNorm (gradOp : V → G) (v : V) : ℝ := Real.sqrt (h1GraphNormSq gradOp v)

theorem h1GraphNormSq_def (gradOp : V → G) (v : V) :
    h1GraphNormSq gradOp v = ‖v‖ ^ 2 + ‖gradOp v‖ ^ 2 := by rfl

theorem h1GraphNorm_def (gradOp : V → G) (v : V) :
    h1GraphNorm gradOp v = Real.sqrt (h1GraphNormSq gradOp v) := by rfl

theorem h1GraphNormSq_nonneg (gradOp : V → G) (v : V) : 0 ≤ h1GraphNormSq gradOp v :=
  hdivNormSq_nonneg gradOp v

theorem h1GraphNorm_nonneg (gradOp : V → G) (v : V) : 0 ≤ h1GraphNorm gradOp v :=
  Real.sqrt_nonneg _

@[simp] theorem h1GraphNorm_sq (gradOp : V → G) (v : V) :
    h1GraphNorm gradOp v ^ 2 = h1GraphNormSq gradOp v :=
  Real.sq_sqrt (h1GraphNormSq_nonneg gradOp v)

theorem h1GraphNorm_zero {gradOp : V → G} (h0 : gradOp 0 = 0) : h1GraphNorm gradOp 0 = 0 :=
  hdivNorm_zero h0

theorem norm_le_h1GraphNorm (gradOp : V → G) (v : V) : ‖v‖ ≤ h1GraphNorm gradOp v :=
  norm_le_hdivNorm gradOp v

theorem norm_grad_le_h1GraphNorm (gradOp : V → G) (v : V) : ‖gradOp v‖ ≤ h1GraphNorm gradOp v :=
  norm_div_le_hdivNorm gradOp v

theorem h1GraphNorm_add_le {gradOp : V → G} {u v : V}
    (hadd : gradOp (u + v) = gradOp u + gradOp v) :
    h1GraphNorm gradOp (u + v) ≤ h1GraphNorm gradOp u + h1GraphNorm gradOp v := hdivNorm_add_le hadd

/-- Squared `H(div) ∩ H(curl)` graph norm `‖v‖² + ‖divOp v‖² + ‖curlOp v‖²`. -/
def hdivCurlNormSq (divOp : V → Q) (curlOp : V → W) (v : V) : ℝ :=
  ‖v‖ ^ 2 + ‖divOp v‖ ^ 2 + ‖curlOp v‖ ^ 2

/-- `H(div) ∩ H(curl)` graph norm `√(‖v‖² + ‖divOp v‖² + ‖curlOp v‖²)`. -/
def hdivCurlNorm (divOp : V → Q) (curlOp : V → W) (v : V) : ℝ :=
  Real.sqrt (hdivCurlNormSq divOp curlOp v)

theorem hdivCurlNormSq_def (divOp : V → Q) (curlOp : V → W) (v : V) :
    hdivCurlNormSq divOp curlOp v = ‖v‖ ^ 2 + ‖divOp v‖ ^ 2 + ‖curlOp v‖ ^ 2 := by rfl

theorem hdivCurlNorm_def (divOp : V → Q) (curlOp : V → W) (v : V) :
    hdivCurlNorm divOp curlOp v = Real.sqrt (hdivCurlNormSq divOp curlOp v) := by rfl

theorem hdivCurlNormSq_nonneg (divOp : V → Q) (curlOp : V → W) (v : V) :
    0 ≤ hdivCurlNormSq divOp curlOp v := by rw [hdivCurlNormSq_def]; positivity

theorem hdivCurlNorm_nonneg (divOp : V → Q) (curlOp : V → W) (v : V) :
    0 ≤ hdivCurlNorm divOp curlOp v := Real.sqrt_nonneg _

@[simp] theorem hdivCurlNorm_sq (divOp : V → Q) (curlOp : V → W) (v : V) :
    hdivCurlNorm divOp curlOp v ^ 2 = hdivCurlNormSq divOp curlOp v :=
  Real.sq_sqrt (hdivCurlNormSq_nonneg divOp curlOp v)

theorem hdivCurlNorm_zero {divOp : V → Q} {curlOp : V → W} (hd : divOp 0 = 0) (hc : curlOp 0 = 0) :
    hdivCurlNorm divOp curlOp 0 = 0 := by simp [hdivCurlNorm_def, hdivCurlNormSq_def, hd, hc]

theorem norm_le_hdivCurlNorm (divOp : V → Q) (curlOp : V → W) (v : V) :
    ‖v‖ ≤ hdivCurlNorm divOp curlOp v :=
  le_of_sq_le_sq (by rw [hdivCurlNorm_sq, hdivCurlNormSq_def]; nlinarith)
    (hdivCurlNorm_nonneg divOp curlOp v)

theorem norm_div_le_hdivCurlNorm (divOp : V → Q) (curlOp : V → W) (v : V) :
    ‖divOp v‖ ≤ hdivCurlNorm divOp curlOp v :=
  le_of_sq_le_sq (by rw [hdivCurlNorm_sq, hdivCurlNormSq_def]; nlinarith)
    (hdivCurlNorm_nonneg divOp curlOp v)

theorem norm_curl_le_hdivCurlNorm (divOp : V → Q) (curlOp : V → W) (v : V) :
    ‖curlOp v‖ ≤ hdivCurlNorm divOp curlOp v :=
  le_of_sq_le_sq (by rw [hdivCurlNorm_sq, hdivCurlNormSq_def]; nlinarith)
    (hdivCurlNorm_nonneg divOp curlOp v)

theorem hdivCurlNorm_add_le {divOp : V → Q} {curlOp : V → W} {u v : V}
    (hd : divOp (u + v) = divOp u + divOp v) (hc : curlOp (u + v) = curlOp u + curlOp v) :
    hdivCurlNorm divOp curlOp (u + v) ≤
      hdivCurlNorm divOp curlOp u + hdivCurlNorm divOp curlOp v := by
  have h1 : hdivCurlNormSq divOp curlOp (u + v) ≤
      (‖u‖ + ‖v‖) ^ 2 + (‖divOp u‖ + ‖divOp v‖) ^ 2 + (‖curlOp u‖ + ‖curlOp v‖) ^ 2 := by
    rw [hdivCurlNormSq_def, hd, hc]; gcongr
    exacts [norm_add_le u v, norm_add_le (divOp u) (divOp v), norm_add_le (curlOp u) (curlOp v)]
  exact (Real.sqrt_le_sqrt h1).trans (sqrt_triple_add_le _ _ _ _ _ _)

section Homogeneity
variable [NormedSpace ℝ V] [NormedSpace ℝ Q] [NormedSpace ℝ W] [NormedSpace ℝ G]

theorem hdivNorm_smul {divOp : V → Q} (c : ℝ) {v : V} (hsmul : divOp (c • v) = c • divOp v) :
    hdivNorm divOp (c • v) = |c| * hdivNorm divOp v := by
  simpa [hdivNorm_def, hdivNormSq_def, hsmul, norm_smul, Real.norm_eq_abs] using
    sqrt_triple_smul (a := ‖v‖) (b := ‖divOp v‖) (d := 0) c

theorem hcurlNorm_smul {curlOp : V → W} (c : ℝ) {v : V} (hsmul : curlOp (c • v) = c • curlOp v) :
    hcurlNorm curlOp (c • v) = |c| * hcurlNorm curlOp v := hdivNorm_smul c hsmul

theorem h1GraphNorm_smul {gradOp : V → G} (c : ℝ) {v : V} (hsmul : gradOp (c • v) = c • gradOp v) :
    h1GraphNorm gradOp (c • v) = |c| * h1GraphNorm gradOp v := hdivNorm_smul c hsmul

theorem hdivCurlNorm_smul {divOp : V → Q} {curlOp : V → W} (c : ℝ) {v : V}
    (hd : divOp (c • v) = c • divOp v) (hc : curlOp (c • v) = c • curlOp v) :
    hdivCurlNorm divOp curlOp (c • v) = |c| * hdivCurlNorm divOp curlOp v := by
  rw [hdivCurlNorm_def, hdivCurlNormSq_def, hd, hc, norm_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, sqrt_triple_smul, ← hdivCurlNormSq_def, ← hdivCurlNorm_def]

end Homogeneity
end GraphNorms

/-! ### Section 2: Bogovskiĭ Divergence Right-Inverse & Babuška–Brezzi Inf–Sup -/

section BogovskiiInfSup

section AbstractBogovskii
variable {V G Q : Type*} [Norm G] [SeminormedAddCommGroup Q] [Module ℝ Q]

/-- **Bogovskiĭ divergence right-inverse property**: there exists `C > 0` such that every
`q ∈ L2Zero` admits a lifting `v : V` with `divOp v = q` and `‖gradOp v‖ ≤ C * ‖q‖`. -/
def HasBogovskiiDivRightInverse (L2Zero : Submodule ℝ Q)
    (divOp : V → Q) (gradOp : V → G) (C : ℝ) : Prop :=
  0 < C ∧ ∀ q : Q, q ∈ L2Zero → ∃ v : V, divOp v = q ∧ ‖gradOp v‖ ≤ C * ‖q‖

theorem hasBogovskiiDivRightInverse_def (L2Zero : Submodule ℝ Q)
    (divOp : V → Q) (gradOp : V → G) (C : ℝ) :
    HasBogovskiiDivRightInverse L2Zero divOp gradOp C =
      (0 < C ∧ ∀ q : Q, q ∈ L2Zero → ∃ v : V, divOp v = q ∧ ‖gradOp v‖ ≤ C * ‖q‖) := by rfl

section
variable {L2Zero : Submodule ℝ Q} {divOp : V → Q} {gradOp : V → G} {C : ℝ}

@[simp, grind =] theorem hasBogovskiiDivRightInverse_iff :
    HasBogovskiiDivRightInverse L2Zero divOp gradOp C ↔
      0 < C ∧ ∀ q : Q, q ∈ L2Zero → ∃ v : V, divOp v = q ∧ ‖gradOp v‖ ≤ C * ‖q‖ := by rfl

theorem HasBogovskiiDivRightInverse.pos
    (hB : HasBogovskiiDivRightInverse L2Zero divOp gradOp C) : 0 < C := hB.1

/-- Choice of a Bogovskiĭ velocity lifting `v : V` for `q ∈ L2Zero`. -/
def bogovskiiWitness (hB : HasBogovskiiDivRightInverse L2Zero divOp gradOp C) {q : Q}
    (hq : q ∈ L2Zero) : V := Classical.choose (hB.2 q hq)

theorem divOp_bogovskiiWitness (hB : HasBogovskiiDivRightInverse L2Zero divOp gradOp C) {q : Q}
    (hq : q ∈ L2Zero) : divOp (bogovskiiWitness hB hq) = q := (Classical.choose_spec (hB.2 q hq)).1

theorem norm_gradOp_bogovskiiWitness_le (hB : HasBogovskiiDivRightInverse L2Zero divOp gradOp C)
    {q : Q} (hq : q ∈ L2Zero) : ‖gradOp (bogovskiiWitness hB hq)‖ ≤ C * ‖q‖ :=
  (Classical.choose_spec (hB.2 q hq)).2
end

/-- Non-tautology witness: `HasBogovskiiDivRightInverse` fails for nonpositive constants. -/
theorem not_hasBogovskiiDivRightInverse_of_nonpos (L2Zero : Submodule ℝ Q)
    (divOp : V → Q) (gradOp : V → G) {C : ℝ} (hC : C ≤ 0) :
    ¬ HasBogovskiiDivRightInverse L2Zero divOp gradOp C := fun h ↦ not_lt_of_ge hC h.1

/-- Non-tautology witness: the zero divergence map fails `HasBogovskiiDivRightInverse` on any
nontrivial pressure subspace `L2Zero`. -/
theorem not_hasBogovskiiDivRightInverse_zero_divOp {L2Zero : Submodule ℝ Q}
    (hL : ∃ q : Q, q ∈ L2Zero ∧ q ≠ 0) (gradOp : V → G) (C : ℝ) :
    ¬ HasBogovskiiDivRightInverse L2Zero (0 : V → Q) gradOp C := by
  intro hB; obtain ⟨q, hq, hqne⟩ := hL; obtain ⟨v, hv, -⟩ := hB.2 q hq; exact hqne hv.symm

end AbstractBogovskii

section InnerProductBogovskii
variable {V G Q : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [Norm G] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Continuous pressure–divergence bilinear form `(q, v) ↦ ⟪(q : Q), divOp v⟫_ℝ` on
`L2Zero × V`. -/
def pressureDivBilin (L2Zero : Submodule ℝ Q) (divOp : V →L[ℝ] Q) : L2Zero →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun q ↦
        { toFun := fun v ↦ ⟪(q : Q), divOp v⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_right]
          map_smul' := fun c v ↦ by simp [inner_smul_right] }
      map_add' := fun q₁ q₂ ↦ LinearMap.ext fun v ↦ by simp [Submodule.coe_add, inner_add_left]
      map_smul' := fun c q ↦ LinearMap.ext fun v ↦ by simp [inner_smul_left] }
    ‖divOp‖ fun q v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc |⟪(q : Q), divOp v⟫_ℝ| ≤ ‖(q : Q)‖ * ‖divOp v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖q‖ * (‖divOp‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (divOp.le_opNorm v) (norm_nonneg q)
        _ = ‖divOp‖ * ‖q‖ * ‖v‖ := by ring

@[simp, grind =]
theorem pressureDivBilin_apply (L2Zero : Submodule ℝ Q) (divOp : V →L[ℝ] Q) (q : L2Zero) (v : V) :
    pressureDivBilin L2Zero divOp q v = ⟪(q : Q), divOp v⟫_ℝ := by rfl

/-- **Bogovskiĭ right-inverse implies Babuška–Brezzi inf–sup**: combining `‖gradOp v‖ ≤ C * ‖q‖`
with a Poincaré bound `‖v‖ ≤ C_P * ‖gradOp v‖` yields
`(pressureDivBilin L2Zero divOp).SatisfiesInfSupWith (C_P * C)⁻¹`. -/
theorem HasBogovskiiDivRightInverse.satisfiesInfSupWith_pressureDivBilin
    {L2Zero : Submodule ℝ Q} {divOp : V →L[ℝ] Q} {gradOp : V → G} {C C_P : ℝ}
    (hB : HasBogovskiiDivRightInverse L2Zero divOp gradOp C)
    (hCP : 0 < C_P) (hPoinc : ∀ v : V, ‖v‖ ≤ C_P * ‖gradOp v‖) :
    (pressureDivBilin L2Zero divOp).SatisfiesInfSupWith (C_P * C)⁻¹ := by
  have hpos : 0 < C_P * C := mul_pos hCP hB.1
  refine ContinuousLinearMap.satisfiesInfSupWith_iff.mpr ⟨inv_pos.mpr hpos, fun q ↦ ?_⟩
  rcases eq_or_ne (q : Q) 0 with hq0 | hqne
  · rw [show ‖q‖ = 0 by rw [← Submodule.norm_coe, hq0, norm_zero], mul_zero]; exact norm_nonneg _
  · let v : V := bogovskiiWitness hB q.2
    have hv_norm : ‖v‖ ≤ C_P * C * ‖q‖ := by
      calc ‖v‖ ≤ C_P * ‖gradOp v‖ := hPoinc v
        _ ≤ C_P * (C * ‖(q : Q)‖) :=
            mul_le_mul_of_nonneg_left (norm_gradOp_bogovskiiWitness_le hB q.2) hCP.le
        _ = C_P * C * ‖q‖ := by rw [Submodule.norm_coe]; ring
    have hpair : ‖q‖ ^ 2 ≤ ‖pressureDivBilin L2Zero divOp q‖ * (C_P * C * ‖q‖) := by
      calc ‖q‖ ^ 2 = ⟪(q : Q), (q : Q)⟫_ℝ := by rw [real_inner_self_eq_norm_sq, Submodule.norm_coe]
        _ = pressureDivBilin L2Zero divOp q v := by
            rw [pressureDivBilin_apply, divOp_bogovskiiWitness hB q.2]
        _ ≤ ‖pressureDivBilin L2Zero divOp q v‖ :=
            (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
        _ ≤ ‖pressureDivBilin L2Zero divOp q‖ * ‖v‖ := (pressureDivBilin L2Zero divOp q).le_opNorm v
        _ ≤ ‖pressureDivBilin L2Zero divOp q‖ * (C_P * C * ‖q‖) :=
            mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
    have hqpos : 0 < ‖q‖ := by rw [← Submodule.norm_coe]; exact norm_pos_iff.mpr hqne
    have hmul : ‖q‖ ≤ ‖pressureDivBilin L2Zero divOp q‖ * (C_P * C) :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hpair) hqpos
    rwa [inv_mul_le_iff₀ hpos, mul_comm]

omit [SeminormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Pressure stability from a Bogovskiĭ right-inverse: if `⟪q, divOp v⟫ ≤ M * ‖gradOp v‖` for all
`v : V`, then `‖q‖ ≤ C * M`. -/
theorem HasBogovskiiDivRightInverse.norm_pressure_le
    {L2Zero : Submodule ℝ Q} {divOp : V → Q} {gradOp : V → G} {C M : ℝ}
    (hB : HasBogovskiiDivRightInverse L2Zero divOp gradOp C)
    {q : Q} (hq : q ∈ L2Zero) (hM : 0 ≤ M) (hbound : ∀ v : V, ⟪q, divOp v⟫_ℝ ≤ M * ‖gradOp v‖) :
    ‖q‖ ≤ C * M := by
  rcases eq_or_ne q 0 with rfl | hqne
  · rw [norm_zero]; exact mul_nonneg hB.1.le hM
  · let v : V := bogovskiiWitness hB hq
    have hsq : ‖q‖ ^ 2 ≤ (C * M) * ‖q‖ := by
      calc ‖q‖ ^ 2 = ⟪q, divOp v⟫_ℝ := by
            rw [divOp_bogovskiiWitness hB hq, real_inner_self_eq_norm_sq]
        _ ≤ M * ‖gradOp v‖ := hbound v
        _ ≤ M * (C * ‖q‖) := mul_le_mul_of_nonneg_left (norm_gradOp_bogovskiiWitness_le hB hq) hM
        _ = (C * M) * ‖q‖ := by ring
    exact le_of_mul_le_mul_right (by simpa [sq] using hsq) (norm_pos_iff.mpr hqne)

end InnerProductBogovskii

section ConcreteSobolevBogovskii

private lemma hasBogovskiiDivRightInverse_of_clm {V G Q : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [Norm G]
    [SeminormedAddCommGroup Q] [NormedSpace ℝ Q]
    {L2Zero : Submodule ℝ Q} {divOp : V → Q} {gradOp : V → G}
    (B : L2Zero →L[ℝ] V) (hdiv : ∀ g : L2Zero, divOp (B g) = (g : Q))
    (hgrad : ∀ u : V, ‖gradOp u‖ ≤ ‖u‖) :
    HasBogovskiiDivRightInverse L2Zero divOp gradOp (‖B‖ + 1) := by
  refine ⟨by positivity, fun q hq ↦ ?_⟩
  let g : L2Zero := ⟨q, hq⟩
  refine ⟨B g, hdiv g, ?_⟩
  calc ‖gradOp (B g)‖ ≤ ‖B g‖ := hgrad (B g)
    _ ≤ ‖B‖ * ‖g‖ := B.le_opNorm g
    _ = ‖B‖ * ‖q‖ := by rw [← Submodule.norm_coe]
    _ ≤ (‖B‖ + 1) * ‖q‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg q)

private lemma norm_sobolevGradL_incl_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevH10Vec Ω) : ‖(sobolevGradL.comp sobolevH10VecInclL) u‖ ≤ ‖u‖ := by
  let v : SobolevH1Vec Ω := sobolevH10VecInclL u
  rw [ContinuousLinearMap.comp_apply]
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  have hsq := (congrArg (· ^ 2) (norm_sobolevH10VecInclL u).symm).trans (norm_sobolevH1Vec_sq_eq v)
  linarith [sq_nonneg ‖sobolevH1VecValueL v‖]

/-- **Concrete Bogovskiĭ right-inverse on `H¹₀(Ω; ℝ^d) × L²₀(Ω)`**: for every connected bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), `sobolevDivH10L` satisfies `HasBogovskiiDivRightInverse`
with respect to `sobolevGradL ∘ sobolevH10VecInclL`. -/
theorem hasBogovskiiDivRightInverse_sobolevH10Vec {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, HasBogovskiiDivRightInverse (l2ZeroMeanSubmodule Ω)
      (sobolevDivH10L (Ω := Ω)) (sobolevGradL.comp sobolevH10VecInclL) C := by
  obtain ⟨B, hBdiv, -⟩ := exists_bogovskii_boundedLipschitz hd hΩ hconn
  exact ⟨‖B‖ + 1, hasBogovskiiDivRightInverse_of_clm B hBdiv norm_sobolevGradL_incl_le⟩

/-- **Concrete Babuška–Brezzi inf–sup condition on `H¹₀(Ω; ℝ^d) × L²₀(Ω)`**: for every connected
bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), `pressureDivBilin` on `L²₀(Ω) × H¹₀(Ω; ℝ^d)`
satisfies `SatisfiesInfSupWith β` for some `β > 0`. -/
theorem satisfiesInfSupWith_sobolevH10Vec_div {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ β : ℝ, (pressureDivBilin (l2ZeroMeanSubmodule Ω) sobolevDivH10L).SatisfiesInfSupWith β := by
  obtain ⟨C, hB⟩ := hasBogovskiiDivRightInverse_sobolevH10Vec hd hΩ hconn
  obtain ⟨c, hc, hpoinc⟩ := poincare_sobolevH10Vec (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  refine ⟨((Real.sqrt c)⁻¹ * C)⁻¹,
    hB.satisfiesInfSupWith_pressureDivBilin (inv_pos.mpr hsqrt) fun u ↦ ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ hsqrt]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt hc.le, mul_comm]; exact hpoinc u

end ConcreteSobolevBogovskii
end BogovskiiInfSup

/-! ### Section 3: Friedrichs & Gaffney Div–Curl Inequalities -/

section FriedrichsGaffney
variable {V Q W G : Type*} [SeminormedAddCommGroup V] [Module ℝ V]
  [SeminormedAddCommGroup Q] [SeminormedAddCommGroup W] [SeminormedAddCommGroup G]

/-- **Friedrichs div–curl `L²` bound**: `0 < C` and `‖v‖ ≤ C * (‖divOp v‖ + ‖curlOp v‖)` on `S`. -/
def HasFriedrichsDivCurlL2Bound (S : Submodule ℝ V) (divOp : V → Q) (curlOp : V → W) (C : ℝ) :
    Prop := 0 < C ∧ ∀ v : V, v ∈ S → ‖v‖ ≤ C * (‖divOp v‖ + ‖curlOp v‖)

/-- **Gaffney `H¹` div–curl bound** (e.g. on `C^{1,1}` domains): `0 < K` and
`‖gradOp v‖ ≤ K * (‖divOp v‖ + ‖curlOp v‖)` on `S`. -/
def HasGaffneyH1Bound (S : Submodule ℝ V) (gradOp : V → G) (divOp : V → Q) (curlOp : V → W)
    (K : ℝ) : Prop := 0 < K ∧ ∀ v : V, v ∈ S → ‖gradOp v‖ ≤ K * (‖divOp v‖ + ‖curlOp v‖)

/-- **Convex Gaffney `H¹` div–curl inequality** (on convex polyhedra or smooth convex domains):
`‖gradOp v‖² ≤ ‖divOp v‖² + ‖curlOp v‖²` on `S`. -/
def HasConvexGaffneyH1Bound (S : Submodule ℝ V) (gradOp : V → G) (divOp : V → Q)
    (curlOp : V → W) : Prop := ∀ v : V, v ∈ S → ‖gradOp v‖ ^ 2 ≤ ‖divOp v‖ ^ 2 + ‖curlOp v‖ ^ 2

theorem hasFriedrichsDivCurlL2Bound_def (S : Submodule ℝ V) (divOp : V → Q) (curlOp : V → W)
    (C : ℝ) : HasFriedrichsDivCurlL2Bound S divOp curlOp C =
      (0 < C ∧ ∀ v : V, v ∈ S → ‖v‖ ≤ C * (‖divOp v‖ + ‖curlOp v‖)) := by rfl

theorem hasGaffneyH1Bound_def (S : Submodule ℝ V) (gradOp : V → G) (divOp : V → Q)
    (curlOp : V → W) (K : ℝ) : HasGaffneyH1Bound S gradOp divOp curlOp K =
      (0 < K ∧ ∀ v : V, v ∈ S → ‖gradOp v‖ ≤ K * (‖divOp v‖ + ‖curlOp v‖)) := by rfl

theorem hasConvexGaffneyH1Bound_def (S : Submodule ℝ V) (gradOp : V → G) (divOp : V → Q)
    (curlOp : V → W) : HasConvexGaffneyH1Bound S gradOp divOp curlOp =
      (∀ v : V, v ∈ S → ‖gradOp v‖ ^ 2 ≤ ‖divOp v‖ ^ 2 + ‖curlOp v‖ ^ 2) := by rfl

section
variable {S : Submodule ℝ V} {gradOp : V → G} {divOp : V → Q} {curlOp : V → W} {C K M : ℝ}

@[simp, grind =] theorem hasFriedrichsDivCurlL2Bound_iff :
    HasFriedrichsDivCurlL2Bound S divOp curlOp C ↔
      0 < C ∧ ∀ v : V, v ∈ S → ‖v‖ ≤ C * (‖divOp v‖ + ‖curlOp v‖) := by rfl

@[simp, grind =] theorem hasGaffneyH1Bound_iff :
    HasGaffneyH1Bound S gradOp divOp curlOp K ↔
      0 < K ∧ ∀ v : V, v ∈ S → ‖gradOp v‖ ≤ K * (‖divOp v‖ + ‖curlOp v‖) := by rfl

@[simp, grind =] theorem hasConvexGaffneyH1Bound_iff :
    HasConvexGaffneyH1Bound S gradOp divOp curlOp ↔
      ∀ v : V, v ∈ S → ‖gradOp v‖ ^ 2 ≤ ‖divOp v‖ ^ 2 + ‖curlOp v‖ ^ 2 := by rfl

theorem HasFriedrichsDivCurlL2Bound.pos (hF : HasFriedrichsDivCurlL2Bound S divOp curlOp C) :
    0 < C := hF.1

theorem HasGaffneyH1Bound.pos (hG : HasGaffneyH1Bound S gradOp divOp curlOp K) : 0 < K := hG.1

theorem HasFriedrichsDivCurlL2Bound.norm_le_mul_norm_curl_of_div_eq_zero
    (hF : HasFriedrichsDivCurlL2Bound S divOp curlOp C) {v : V} (hv : v ∈ S)
    (hdiv : divOp v = 0) : ‖v‖ ≤ C * ‖curlOp v‖ := by simpa [hdiv] using hF.2 v hv

theorem HasGaffneyH1Bound.norm_grad_le_mul_norm_curl_of_div_eq_zero
    (hG : HasGaffneyH1Bound S gradOp divOp curlOp K) {v : V} (hv : v ∈ S)
    (hdiv : divOp v = 0) : ‖gradOp v‖ ≤ K * ‖curlOp v‖ := by simpa [hdiv] using hG.2 v hv

/-- The convex Gaffney inequality implies `HasGaffneyH1Bound` with constant `K = 1`. -/
theorem HasConvexGaffneyH1Bound.hasGaffneyH1Bound_one
    (hC : HasConvexGaffneyH1Bound S gradOp divOp curlOp) :
    HasGaffneyH1Bound S gradOp divOp curlOp 1 := by
  refine ⟨zero_lt_one, fun v hv ↦ ?_⟩
  rw [one_mul]; refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  nlinarith [hC v hv, mul_nonneg (norm_nonneg (divOp v)) (norm_nonneg (curlOp v))]

/-- On a convex domain, divergence-free fields satisfy `‖gradOp v‖ ≤ ‖curlOp v‖`. -/
theorem HasConvexGaffneyH1Bound.norm_grad_le_norm_curl_of_div_eq_zero
    (hC : HasConvexGaffneyH1Bound S gradOp divOp curlOp) {v : V} (hv : v ∈ S)
    (hdiv : divOp v = 0) : ‖gradOp v‖ ≤ ‖curlOp v‖ := by
  simpa [one_mul] using hC.hasGaffneyH1Bound_one.norm_grad_le_mul_norm_curl_of_div_eq_zero hv hdiv

/-- Upper comparison: `HasGaffneyH1Bound` bounds `h1GraphNorm` by `hdivCurlNorm`. -/
theorem h1GraphNorm_le_of_hasGaffneyH1Bound (hG : HasGaffneyH1Bound S gradOp divOp curlOp K)
    {v : V} (hv : v ∈ S) :
    h1GraphNorm gradOp v ≤ Real.sqrt (max 1 (2 * K ^ 2)) * hdivCurlNorm divOp curlOp v := by
  rw [h1GraphNorm_def, hdivCurlNorm_def, ← Real.sqrt_mul (le_trans zero_le_one (le_max_left _ _))]
  refine Real.sqrt_le_sqrt ?_; rw [h1GraphNormSq_def, hdivCurlNormSq_def]
  have hg : ‖gradOp v‖ ^ 2 ≤ K ^ 2 * (‖divOp v‖ + ‖curlOp v‖) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hG.2 v hv) 2
  have h2 : (‖divOp v‖ + ‖curlOp v‖) ^ 2 ≤ 2 * (‖divOp v‖ ^ 2 + ‖curlOp v‖ ^ 2) := by
    nlinarith [sq_nonneg (‖divOp v‖ - ‖curlOp v‖)]
  have hg2 : ‖gradOp v‖ ^ 2 ≤ (2 * K ^ 2) * (‖divOp v‖ ^ 2 + ‖curlOp v‖ ^ 2) := by
    nlinarith [sq_nonneg K]
  nlinarith [le_max_left 1 (2 * K ^ 2), le_max_right 1 (2 * K ^ 2),
    sq_nonneg ‖v‖, sq_nonneg ‖divOp v‖, sq_nonneg ‖curlOp v‖]

/-- Sharp convex upper comparison: `h1GraphNorm gradOp v ≤ hdivCurlNorm divOp curlOp v`. -/
theorem h1GraphNorm_le_of_hasConvexGaffneyH1Bound
    (hC : HasConvexGaffneyH1Bound S gradOp divOp curlOp) {v : V} (hv : v ∈ S) :
    h1GraphNorm gradOp v ≤ hdivCurlNorm divOp curlOp v :=
  Real.sqrt_le_sqrt (by rw [h1GraphNormSq_def, hdivCurlNormSq_def]; linarith [hC v hv])

/-- Lower comparison: if `‖divOp v‖² + ‖curlOp v‖² ≤ M * ‖gradOp v‖²`, then
`hdivCurlNorm divOp curlOp v ≤ √(max 1 M) * h1GraphNorm gradOp v`. -/
theorem hdivCurlNorm_le_of_div_curl_le_grad
    (hbound : ∀ v : V, v ∈ S → ‖divOp v‖ ^ 2 + ‖curlOp v‖ ^ 2 ≤ M * ‖gradOp v‖ ^ 2)
    {v : V} (hv : v ∈ S) :
    hdivCurlNorm divOp curlOp v ≤ Real.sqrt (max 1 M) * h1GraphNorm gradOp v := by
  rw [hdivCurlNorm_def, h1GraphNorm_def, ← Real.sqrt_mul (le_trans zero_le_one (le_max_left _ _))]
  refine Real.sqrt_le_sqrt ?_; rw [hdivCurlNormSq_def, h1GraphNormSq_def]
  nlinarith [hbound v hv, le_max_left 1 M, le_max_right 1 M, sq_nonneg ‖v‖, sq_nonneg ‖gradOp v‖]

/-- **Two-sided graph norm equivalence**: under `HasGaffneyH1Bound` and a gradient upper bound
`‖divOp v‖² + ‖curlOp v‖² ≤ M * ‖gradOp v‖²`, `h1GraphNorm` and `hdivCurlNorm` are equivalent. -/
theorem h1GraphNorm_equiv_hdivCurlNorm (hG : HasGaffneyH1Bound S gradOp divOp curlOp K)
    (hbound : ∀ v : V, v ∈ S → ‖divOp v‖ ^ 2 + ‖curlOp v‖ ^ 2 ≤ M * ‖gradOp v‖ ^ 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ v : V, v ∈ S →
      c₁ * hdivCurlNorm divOp curlOp v ≤ h1GraphNorm gradOp v ∧
      h1GraphNorm gradOp v ≤ c₂ * hdivCurlNorm divOp curlOp v := by
  have hM : 0 < Real.sqrt (max 1 M) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hK : 0 < Real.sqrt (max 1 (2 * K ^ 2)) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨(Real.sqrt (max 1 M))⁻¹, Real.sqrt (max 1 (2 * K ^ 2)), inv_pos.mpr hM, hK,
    fun v hv ↦ ⟨(inv_mul_le_iff₀ hM).mpr (hdivCurlNorm_le_of_div_curl_le_grad hbound hv),
      h1GraphNorm_le_of_hasGaffneyH1Bound hG hv⟩⟩
end
end FriedrichsGaffney

/-! ### Section 4: Curl–Curl Trace Compatibility & Hodge–Oseen Curl Energy Bounds -/

section HodgeOseenCurlEnergy

section TraceCompat
variable {V Bn Bt : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup Bn] [Module ℝ Bn] [AddCommGroup Bt] [Module ℝ Bt]

/-- **Curl–curl normal trace compatibility**: if `normalTrace (curlOp w) = surfDiv (γ_t w)` and
`γ_t (curlOp u) = 0`, then `normalTrace (curlOp (curlOp u)) = 0`. -/
theorem normalTrace_curlCurl_eq_zero_of_tangentialTrace_curl_eq_zero
    (curlOp : V →ₗ[ℝ] V) (normalTrace : V →ₗ[ℝ] Bn) (tangentialTrace : V →ₗ[ℝ] Bt)
    (surfDiv : Bt →ₗ[ℝ] Bn)
    (hcompat : ∀ w : V, normalTrace (curlOp w) = surfDiv (tangentialTrace w))
    {u : V} (htang : tangentialTrace (curlOp u) = 0) :
    normalTrace (curlOp (curlOp u)) = 0 := by rw [hcompat (curlOp u), htang, map_zero]

/-- Under Stokes boundary compatibility and vanishing tangential trace of `curlOp u`, the field
`curlOp (curlOp u)` belongs to `zeroNormalTraceSubmodule normalTrace`. -/
theorem curlCurl_mem_zeroNormalTraceSubmodule
    (curlOp : V →ₗ[ℝ] V) (normalTrace : V →ₗ[ℝ] Bn) (tangentialTrace : V →ₗ[ℝ] Bt)
    (surfDiv : Bt →ₗ[ℝ] Bn)
    (hcompat : ∀ w : V, normalTrace (curlOp w) = surfDiv (tangentialTrace w))
    {u : V} (htang : tangentialTrace (curlOp u) = 0) :
    curlOp (curlOp u) ∈ zeroNormalTraceSubmodule normalTrace :=
  normalTrace_curlCurl_eq_zero_of_tangentialTrace_curl_eq_zero curlOp normalTrace tangentialTrace
    surfDiv hcompat htang
end TraceCompat

/-- **Green's identity for curl–curl**: if `⟪w, curlOp z⟫ = ⟪curlOp w, z⟫ + bdryPair (γ_t w) z`
and `γ_t (curlOp u) = 0`, then `⟪curlOp u, curlOp (curlOp (curlOp u))⟫ = ‖curlOp (curlOp u)‖²`. -/
theorem inner_curl_curl_curlCurl_eq_norm_sq
    {H Bt : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [AddCommGroup Bt] [Module ℝ Bt]
    (curlOp : H →ₗ[ℝ] H) (tangentialTrace : H →ₗ[ℝ] Bt) (bdryPair : Bt →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (hgreen : ∀ w z : H, ⟪w, curlOp z⟫_ℝ = ⟪curlOp w, z⟫_ℝ + bdryPair (tangentialTrace w) z)
    {u : H} (htang : tangentialTrace (curlOp u) = 0) :
    ⟪curlOp u, curlOp (curlOp (curlOp u))⟫_ℝ = ‖curlOp (curlOp u)‖ ^ 2 := by
  rw [hgreen (curlOp u) (curlOp (curlOp u)), htang, map_zero, LinearMap.zero_apply, add_zero,
    real_inner_self_eq_norm_sq]

/-- **Convective–curl–curl identity**: for skew-symmetric `convOp`, curl integration by parts,
and `curlOp (convOp u) = convOp (curlOp u) + rowCrossTerm`, we have
`-⟪u, convOp (curlOp (curlOp u))⟫ = ⟪rowCrossTerm, curlOp u⟫`. -/
theorem neg_inner_convective_curlCurl_eq_inner_matrixRowCross
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (curlOp convOp : H →ₗ[ℝ] H) {u rowCrossTerm : H}
    (hskew : ∀ v w : H, ⟪convOp v, w⟫_ℝ = -⟪v, convOp w⟫_ℝ)
    (hcurl_adj : ⟪convOp u, curlOp (curlOp u)⟫_ℝ = ⟪curlOp (convOp u), curlOp u⟫_ℝ)
    (hcomm : curlOp (convOp u) = convOp (curlOp u) + rowCrossTerm) :
    -⟪u, convOp (curlOp (curlOp u))⟫_ℝ = ⟪rowCrossTerm, curlOp u⟫_ℝ := by
  have hself : ⟪convOp (curlOp u), curlOp u⟫_ℝ = 0 := by
    have h1 := hskew (curlOp u) (curlOp u)
    rw [real_inner_comm (convOp (curlOp u)) (curlOp u)] at h1; linarith
  rw [← hskew u (curlOp (curlOp u)), hcurl_adj, hcomm, inner_add_left, hself, zero_add]

/-- Pointwise Frobenius bound for the convective curl commutator `(∇β)ᵀ × ∇u` under
`Matrix.Norms.Frobenius`. -/
theorem norm_matrixRowCross_gradMatrix_le
    (β u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖matrixRowCross (gradMatrix β x)ᵀ (gradMatrix u x)‖ ≤
      ‖gradMatrix β x‖ * ‖gradMatrix u x‖ := by
  simpa only [Matrix.frobenius_norm_transpose] using
    norm_matrixRowCross_le (gradMatrix β x)ᵀ (gradMatrix u x)

/-- **Hodge–Oseen curl energy identity**: substituting the convective–curl–curl identity into the
tested curl–curl variational equation yields
`ε ‖curl² u‖² + ‖sqrtSigmaCurl‖² = ⟪curlF - gradSigmaCrossU, curl u⟫ - ⟪rowCrossTerm, curl u⟫`. -/
theorem hodgeOseen_curl_energy_identity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (curlOp convOp : H →ₗ[ℝ] H) {ε : ℝ} {u rowCrossTerm sqrtSigmaCurl gradSigmaCrossU curlF : H}
    (hskew : ∀ v w : H, ⟪convOp v, w⟫_ℝ = -⟪v, convOp w⟫_ℝ)
    (hcurl_adj : ⟪convOp u, curlOp (curlOp u)⟫_ℝ = ⟪curlOp (convOp u), curlOp u⟫_ℝ)
    (hcomm : curlOp (convOp u) = convOp (curlOp u) + rowCrossTerm)
    (heq : ε * ‖curlOp (curlOp u)‖ ^ 2 - ⟪u, convOp (curlOp (curlOp u))⟫_ℝ +
        ‖sqrtSigmaCurl‖ ^ 2 + ⟪gradSigmaCrossU, curlOp u⟫_ℝ = ⟪curlF, curlOp u⟫_ℝ) :
    ε * ‖curlOp (curlOp u)‖ ^ 2 + ‖sqrtSigmaCurl‖ ^ 2 =
      ⟪curlF - gradSigmaCrossU, curlOp u⟫_ℝ - ⟪rowCrossTerm, curlOp u⟫_ℝ := by
  have hconv := neg_inner_convective_curlCurl_eq_inner_matrixRowCross curlOp convOp
    hskew hcurl_adj hcomm
  rw [inner_sub_left]; linarith

/-- **`ε`-uniform Hodge–Oseen curl norm bound**: combining the curl energy identity, reaction
coercivity, commutator control, `HasGaffneyH1Bound`, `divOp u = 0`, and `K * L_β < σ₀` gives
`‖curlOp u‖ ≤ (σ₀ - K * L_β)⁻¹ * ‖curlF - gradSigmaCrossU‖`, independent of `ε ≥ 0`. -/
theorem hodgeOseen_curl_norm_bound
    {H Q G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SeminormedAddCommGroup Q] [SeminormedAddCommGroup G]
    {S : Submodule ℝ H} {gradOp : H → G} {divOp : H → Q} {curlOp : H → H}
    {ε σ₀ K L_β : ℝ} {u rowCrossTerm sqrtSigmaCurl gradSigmaCrossU curlF : H}
    (hε : 0 ≤ ε)
    (henergy : ε * ‖curlOp (curlOp u)‖ ^ 2 + ‖sqrtSigmaCurl‖ ^ 2 =
      ⟪curlF - gradSigmaCrossU, curlOp u⟫_ℝ - ⟪rowCrossTerm, curlOp u⟫_ℝ)
    (hσ : σ₀ * ‖curlOp u‖ ^ 2 ≤ ‖sqrtSigmaCurl‖ ^ 2)
    (hLβ : 0 ≤ L_β) (hrow : ‖rowCrossTerm‖ ≤ L_β * ‖gradOp u‖)
    (hGaffney : HasGaffneyH1Bound S gradOp divOp curlOp K)
    (huS : u ∈ S) (hdiv : divOp u = 0) (hgap : K * L_β < σ₀) :
    ‖curlOp u‖ ≤ (σ₀ - K * L_β)⁻¹ * ‖curlF - gradSigmaCrossU‖ := by
  have hdiff : 0 < σ₀ - K * L_β := sub_pos.mpr hgap
  rcases eq_or_ne (curlOp u) 0 with hcu | hcu
  · rw [hcu, norm_zero]; exact mul_nonneg (inv_nonneg.mpr hdiff.le) (norm_nonneg _)
  · have hrow_curl : ‖rowCrossTerm‖ ≤ (K * L_β) * ‖curlOp u‖ := by
      calc ‖rowCrossTerm‖ ≤ L_β * ‖gradOp u‖ := hrow
        _ ≤ L_β * (K * ‖curlOp u‖) := mul_le_mul_of_nonneg_left
            (hGaffney.norm_grad_le_mul_norm_curl_of_div_eq_zero huS hdiv) hLβ
        _ = (K * L_β) * ‖curlOp u‖ := by ring
    have hcs1 := real_inner_le_norm (curlF - gradSigmaCrossU) (curlOp u)
    have hcs2 : -⟪rowCrossTerm, curlOp u⟫_ℝ ≤ (K * L_β) * ‖curlOp u‖ ^ 2 := by
      calc -⟪rowCrossTerm, curlOp u⟫_ℝ ≤ ‖rowCrossTerm‖ * ‖curlOp u‖ :=
            (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        _ ≤ ((K * L_β) * ‖curlOp u‖) * ‖curlOp u‖ :=
            mul_le_mul_of_nonneg_right hrow_curl (norm_nonneg _)
        _ = (K * L_β) * ‖curlOp u‖ ^ 2 := by ring
    have hsq : (σ₀ - K * L_β) * ‖curlOp u‖ ^ 2 ≤ ‖curlF - gradSigmaCrossU‖ * ‖curlOp u‖ := by
      nlinarith [mul_nonneg hε (sq_nonneg ‖curlOp (curlOp u)‖)]
    exact (le_inv_mul_iff₀ hdiff).mpr
      (le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hsq) (norm_pos_iff.mpr hcu))

end HodgeOseenCurlEnergy

/-! ### Section 5: Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section Witnesses

/-- Orthogonal projection of `EuclideanSpace ℝ (Fin 3)` onto its last two coordinates `(x₁, x₂)`. -/
def euclidean3TailProjL : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![v 1, v 2]
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' c v := by ext i; fin_cases i <;> rfl

/-- Positive witness for `HasConvexGaffneyH1Bound` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem hasConvexGaffneyH1Bound_euclidean3_witness :
    HasConvexGaffneyH1Bound (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      id (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) euclidean3TailProjL := by
  intro v _
  rw [id_eq, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [euclidean3TailProjL]; linarith

/-- Positive Friedrichs witness on `EuclideanSpace ℝ (Fin 3)` with `C = 1`. -/
theorem hasFriedrichsDivCurlL2Bound_euclidean3_witness :
    HasFriedrichsDivCurlL2Bound (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) euclidean3TailProjL 1 :=
  hasConvexGaffneyH1Bound_euclidean3_witness.hasGaffneyH1Bound_one

/-- Negative witness on `EuclideanSpace ℝ (Fin 3)`: zero operators refute Friedrichs/Gaffney. -/
theorem not_hasFriedrichsDivCurlL2Bound_zero_euclidean3 (C : ℝ) :
    ¬ HasFriedrichsDivCurlL2Bound (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (0 : EuclideanSpace ℝ (Fin 3) → ℝ)
      (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) C := by
  intro hF
  have hv := hF.2 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) trivial
  simp only [Pi.zero_apply, norm_zero, add_zero, mul_zero] at hv
  have h1 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  linarith

theorem not_hasGaffneyH1Bound_zero_euclidean3 (K : ℝ) :
    ¬ HasGaffneyH1Bound (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      id (0 : EuclideanSpace ℝ (Fin 3) → ℝ)
      (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) K :=
  not_hasFriedrichsDivCurlL2Bound_zero_euclidean3 K

theorem not_hasConvexGaffneyH1Bound_zero_euclidean3 :
    ¬ HasConvexGaffneyH1Bound (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      id (0 : EuclideanSpace ℝ (Fin 3) → ℝ)
      (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
  fun hC ↦ not_hasGaffneyH1Bound_zero_euclidean3 1 hC.hasGaffneyH1Bound_one

end Witnesses
end TauCeti.PDE
