module

public import PaperLib.NumericalAnalysis.FiniteElement.Piola
public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Nédélec First-Kind Finite Elements, Curved Element Maps, and Scale Resolution

This module formalizes three-dimensional polynomial differential operators (`polyGrad`,
`polyCurl`) and the Koszul cross-product operator (`polyCrossX`) on `MvPolynomial (Fin 3) ℝ`,
the local Nédélec finite element spaces of the first kind
$\boldsymbol{\mathcal{N}}^{\mathrm{I}}_p(\widehat{K}) = [\mathcal{P}_p]^3 + \mathbf{x} \times
[\mathcal{P}_p]^3$, the polynomial de Rham complex identities and degree bounds linking
$\mathcal{P}_{p+1}$, $\boldsymbol{\mathcal{N}}^{\mathrm{I}}_p$, $\mathrm{BDM}_p$, and
$\mathrm{RT}_p$, normalizable curved element-map decompositions $F_K = R_K \circ A_K$ with
analytic derivative bounds, and the wavenumber scale-resolution condition.

## Main declarations

* `FiniteElement.polyGrad`, `FiniteElement.polyCurl`, `FiniteElement.polyCrossX`,
  `FiniteElement.polyCurl_polyGrad`, `FiniteElement.polyDiv_polyCurl`,
  `FiniteElement.polyCurl_polyCrossX_apply`,
  `FiniteElement.polyCurl_polyCrossX_of_isHomogeneous`,
  `FiniteElement.polyGrad_mem_localBDMSpace`, `FiniteElement.polyCurl_mem_localBDMSpace_pred`,
  `FiniteElement.polyCrossX_mem_localBDMSpace_succ`.
* `FiniteElement.localNedelecFirstKind`,
  `FiniteElement.localBDMSpace_le_localNedelecFirstKind`,
  `FiniteElement.localNedelecFirstKind_le_localBDMSpace_succ`,
  `FiniteElement.localNedelecFirstKind_mono`,
  `FiniteElement.polyGrad_mem_localNedelecFirstKind`,
  `FiniteElement.polyCurl_mem_localBDMSpace_of_mem_localNedelecFirstKind`,
  `FiniteElement.polyCurl_mem_localRTSpace_of_mem_localNedelecFirstKind`,
  `FiniteElement.localBDMSpace_lt_localNedelecFirstKind`,
  `FiniteElement.localNedelecFirstKind_lt_localBDMSpace_succ`.
* `FiniteElement.NormalizableElementMap`, `FiniteElement.NormalizableElementMap.toMap`,
  `FiniteElement.IsNormalizableElementMap`,
  `FiniteElement.isNormalizableElementMap_of_analyticPart_id`,
  `FiniteElement.isNormalizableElementMap_refTetrahedron_id`,
  `FiniteElement.not_isNormalizableElementMap_of_elementSize_nonpos`.
* `FiniteElement.SatisfiesScaleResolution`, `FiniteElement.SatisfiesScaleResolution.mono_h`,
  `FiniteElement.SatisfiesScaleResolution.mono_p`,
  `FiniteElement.SatisfiesScaleResolution.mono_c₁`,
  `FiniteElement.SatisfiesScaleResolution.mono_c₂`,
  `FiniteElement.satisfiesScaleResolution_one_half_one`,
  `FiniteElement.satisfiesScaleResolution_two_half_one`,
  `FiniteElement.not_satisfiesScaleResolution_zero`.
-/

public section

namespace FiniteElement

/-! ### 1. Three-Dimensional Polynomial Differential and Cross-Product Operators -/

section PolyOperators3D

/-- Polynomial gradient `f ↦ (∂_0 f, ∂_1 f, ∂_2 f)` on scalar multivariate polynomials in three
variables `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def polyGrad :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] (Fin 3 → MvPolynomial (Fin 3) ℝ) where
  toFun f i := MvPolynomial.pderiv i f
  map_add' f g := funext fun i ↦ by simp [map_add]
  map_smul' c f := funext fun i ↦ by simp

/-- Unfolding identity for `polyGrad`. -/
theorem polyGrad_def (f : MvPolynomial (Fin 3) ℝ) :
    polyGrad f = fun i ↦ MvPolynomial.pderiv i f := by rfl

/-- Component evaluation of `polyGrad`. -/
@[simp, grind =] theorem polyGrad_apply (f : MvPolynomial (Fin 3) ℝ) (i : Fin 3) :
    polyGrad f i = MvPolynomial.pderiv i f := by rfl

/-- Polynomial curl `v ↦ (∂_1 v_2 - ∂_2 v_1, ∂_2 v_0 - ∂_0 v_2, ∂_0 v_1 - ∂_1 v_0)` on
three-dimensional polynomial vector fields. -/
noncomputable def polyCurl :
    (Fin 3 → MvPolynomial (Fin 3) ℝ) →ₗ[ℝ] (Fin 3 → MvPolynomial (Fin 3) ℝ) where
  toFun v := ![MvPolynomial.pderiv 1 (v 2) - MvPolynomial.pderiv 2 (v 1),
    MvPolynomial.pderiv 2 (v 0) - MvPolynomial.pderiv 0 (v 2),
    MvPolynomial.pderiv 0 (v 1) - MvPolynomial.pderiv 1 (v 0)]
  map_add' u v := funext fun i ↦ by
    fin_cases i <;> simp [map_add] <;> ring
  map_smul' c v := funext fun i ↦ by
    fin_cases i <;> simp [smul_sub]

/-- Unfolding identity for `polyCurl`. -/
theorem polyCurl_def (v : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyCurl v = ![MvPolynomial.pderiv 1 (v 2) - MvPolynomial.pderiv 2 (v 1),
      MvPolynomial.pderiv 2 (v 0) - MvPolynomial.pderiv 0 (v 2),
      MvPolynomial.pderiv 0 (v 1) - MvPolynomial.pderiv 1 (v 0)] := by rfl

/-- Zeroth component of `polyCurl`. -/
@[simp, grind =] theorem polyCurl_apply_zero (v : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyCurl v 0 = MvPolynomial.pderiv 1 (v 2) - MvPolynomial.pderiv 2 (v 1) := by rfl

/-- First component of `polyCurl`. -/
@[simp, grind =] theorem polyCurl_apply_one (v : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyCurl v 1 = MvPolynomial.pderiv 2 (v 0) - MvPolynomial.pderiv 0 (v 2) := by rfl

/-- Second component of `polyCurl`. -/
@[simp, grind =] theorem polyCurl_apply_two (v : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyCurl v 2 = MvPolynomial.pderiv 0 (v 1) - MvPolynomial.pderiv 1 (v 0) := by rfl

/-- Position cross-product operator `q ↦ x × q` on three-dimensional polynomial vector fields. -/
noncomputable def polyCrossX :
    (Fin 3 → MvPolynomial (Fin 3) ℝ) →ₗ[ℝ] (Fin 3 → MvPolynomial (Fin 3) ℝ) where
  toFun q := ![MvPolynomial.X 1 * q 2 - MvPolynomial.X 2 * q 1,
    MvPolynomial.X 2 * q 0 - MvPolynomial.X 0 * q 2,
    MvPolynomial.X 0 * q 1 - MvPolynomial.X 1 * q 0]
  map_add' p q := funext fun i ↦ by
    fin_cases i <;> simp [mul_add] <;> ring
  map_smul' c q := funext fun i ↦ by
    fin_cases i <;> simp [smul_sub]

/-- Unfolding identity for `polyCrossX`. -/
theorem polyCrossX_def (q : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyCrossX q = ![MvPolynomial.X 1 * q 2 - MvPolynomial.X 2 * q 1,
      MvPolynomial.X 2 * q 0 - MvPolynomial.X 0 * q 2,
      MvPolynomial.X 0 * q 1 - MvPolynomial.X 1 * q 0] := by rfl

/-- Zeroth component of `polyCrossX`. -/
@[simp, grind =] theorem polyCrossX_apply_zero (q : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyCrossX q 0 = MvPolynomial.X 1 * q 2 - MvPolynomial.X 2 * q 1 := by rfl

/-- First component of `polyCrossX`. -/
@[simp, grind =] theorem polyCrossX_apply_one (q : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyCrossX q 1 = MvPolynomial.X 2 * q 0 - MvPolynomial.X 0 * q 2 := by rfl

/-- Second component of `polyCrossX`. -/
@[simp, grind =] theorem polyCrossX_apply_two (q : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyCrossX q 2 = MvPolynomial.X 0 * q 1 - MvPolynomial.X 1 * q 0 := by rfl

/-- Exactness identity `curl (grad f) = 0` for scalar three-variable polynomials. -/
@[simp] theorem polyCurl_polyGrad (f : MvPolynomial (Fin 3) ℝ) :
    polyCurl (polyGrad f) = 0 := by
  funext i
  fin_cases i
  · change polyCurl (polyGrad f) 0 = 0
    simp [polyCurl_apply_zero, polyGrad_apply, MvPolynomial.pderiv_comm]
  · change polyCurl (polyGrad f) 1 = 0
    simp [polyCurl_apply_one, polyGrad_apply, MvPolynomial.pderiv_comm]
  · change polyCurl (polyGrad f) 2 = 0
    simp [polyCurl_apply_two, polyGrad_apply, MvPolynomial.pderiv_comm]

/-- Exactness identity `div (curl v) = 0` for three-dimensional polynomial vector fields. -/
theorem polyDiv_polyCurl (v : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyDiv (polyCurl v) = 0 := by
  rw [polyDiv_apply, Fin.sum_univ_three]
  simp only [polyCurl_apply_zero, polyCurl_apply_one, polyCurl_apply_two, map_sub]
  rw [MvPolynomial.pderiv_comm (0 : Fin 3) 1 (v 2),
    MvPolynomial.pderiv_comm (0 : Fin 3) 2 (v 1),
    MvPolynomial.pderiv_comm (1 : Fin 3) 2 (v 0)]
  ring

/-- Orthogonality of `x × q` to the position vector `x`: `∑ i, X_i * (x × q)_i = 0`. -/
@[simp] theorem dot_X_polyCrossX (q : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    ∑ i : Fin 3, MvPolynomial.X i * polyCrossX q i = 0 := by
  rw [Fin.sum_univ_three]
  simp only [polyCrossX_apply_zero, polyCrossX_apply_one, polyCrossX_apply_two]
  ring

/-- Explicit vector-calculus identity for `curl (x × q)`:
`(curl (x × q))_i = (div q) X_i - 2 q_i - ∑ j, X_j ∂_j q_i`. -/
theorem polyCurl_polyCrossX_apply (q : Fin 3 → MvPolynomial (Fin 3) ℝ) (i : Fin 3) :
    polyCurl (polyCrossX q) i =
      polyDiv q * MvPolynomial.X i - (2 : ℝ) • q i -
        ∑ j : Fin 3, MvPolynomial.X j * MvPolynomial.pderiv j (q i) := by
  have hX : ∀ a b : Fin 3, MvPolynomial.pderiv a (MvPolynomial.X b : MvPolynomial (Fin 3) ℝ) =
      if a = b then 1 else 0 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, MvPolynomial.pderiv_X_of_ne (Ne.symm hab)]
  rw [polyDiv_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i
  · change polyCurl (polyCrossX q) 0 = _
    simp only [polyCurl_apply_zero, polyCrossX_apply_two, polyCrossX_apply_one,
      map_sub, MvPolynomial.pderiv_mul, hX]
    norm_num
    rw [two_smul]
    ring
  · change polyCurl (polyCrossX q) 1 = _
    simp only [polyCurl_apply_one, polyCrossX_apply_zero, polyCrossX_apply_two,
      map_sub, MvPolynomial.pderiv_mul, hX]
    norm_num
    rw [two_smul]
    ring
  · change polyCurl (polyCrossX q) 2 = _
    simp only [polyCurl_apply_two, polyCrossX_apply_one, polyCrossX_apply_zero,
      map_sub, MvPolynomial.pderiv_mul, hX]
    norm_num
    rw [two_smul]
    ring

/-- Homogeneous Euler curl identity: if each component of `q` is homogeneous of degree `k`, then
`curl (x × q) = (div q) · x - (k + 2) • q`. -/
theorem polyCurl_polyCrossX_of_isHomogeneous {k : ℕ} {q : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hq : ∀ i : Fin 3, (q i).IsHomogeneous k) :
    polyCurl (polyCrossX q) = polyMulX (polyDiv q) - ((k + 2 : ℕ) : ℝ) • q := by
  funext i
  rw [polyCurl_polyCrossX_apply, Pi.sub_apply, polyMulX_apply, Pi.smul_apply,
    (hq i).sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℝ k (q i)]
  push_cast
  rw [add_smul, sub_sub, add_comm ((2 : ℝ) • q i)]

private lemma totalDegree_pderiv_le_pred {d k : ℕ} {f : MvPolynomial (Fin d) ℝ}
    (hf : f.totalDegree ≤ k) (j : Fin d) :
    (MvPolynomial.pderiv j f).totalDegree ≤ k - 1 := by
  have hv : (fun _ : Fin d ↦ f) ∈ localBDMSpace d k :=
    mem_localBDMSpace_iff.mpr fun _ ↦ hf
  have hmem := pderiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace hv j j
  exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hmem

private lemma pderiv_eq_zero_of_totalDegree_le_zero {d : ℕ} {f : MvPolynomial (Fin d) ℝ}
    (hf : f.totalDegree ≤ 0) (j : Fin d) : MvPolynomial.pderiv j f = 0 := by
  ext s
  rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hnotmem : s + Finsupp.single j 1 ∉ f.support := fun hmem ↦ by
    have hle : (s + Finsupp.single j 1).degree ≤ 0 :=
      (Finset.le_sup (f := fun m : Fin d →₀ ℕ ↦ m.sum fun _ e ↦ e) hmem).trans hf
    rw [map_add, Finsupp.degree_single] at hle
    omega
  rw [MvPolynomial.notMem_support_iff.mp hnotmem, zero_mul]

private lemma totalDegree_X_mul_pderiv_le {d k : ℕ} {f : MvPolynomial (Fin d) ℝ}
    (hf : f.totalDegree ≤ k) (i j : Fin d) :
    (MvPolynomial.X i * MvPolynomial.pderiv j f).totalDegree ≤ k := by
  cases k with
  | zero =>
    rw [pderiv_eq_zero_of_totalDegree_le_zero hf j, mul_zero, MvPolynomial.totalDegree_zero]
  | succ k =>
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]
    have hp := totalDegree_pderiv_le_pred hf j
    omega

/-- The gradient of any scalar polynomial of total degree at most `p + 1` lies in
`localBDMSpace 3 p`. -/
theorem polyGrad_mem_localBDMSpace {p : ℕ} {f : MvPolynomial (Fin 3) ℝ}
    (hf : f.totalDegree ≤ p + 1) : polyGrad f ∈ localBDMSpace 3 p := by
  refine mem_localBDMSpace_iff.mpr fun i ↦ ?_
  simpa [polyGrad_apply] using totalDegree_pderiv_le_pred hf i

/-- The curl of any vector field in `localBDMSpace 3 p` lies in `localBDMSpace 3 (p - 1)`. -/
theorem polyCurl_mem_localBDMSpace_pred {p : ℕ} {v : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hv : v ∈ localBDMSpace 3 p) : polyCurl v ∈ localBDMSpace 3 (p - 1) := by
  have hcomp : ∀ i j : Fin 3, (MvPolynomial.pderiv j (v i)).totalDegree ≤ p - 1 := fun i j ↦
    totalDegree_pderiv_le_pred (mem_localBDMSpace_iff.mp hv i) j
  refine mem_localBDMSpace_iff.mpr fun i ↦ ?_
  fin_cases i
  · change (polyCurl v 0).totalDegree ≤ p - 1
    rw [polyCurl_apply_zero]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hcomp 2 1) (hcomp 1 2))
  · change (polyCurl v 1).totalDegree ≤ p - 1
    rw [polyCurl_apply_one]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hcomp 0 2) (hcomp 2 0))
  · change (polyCurl v 2).totalDegree ≤ p - 1
    rw [polyCurl_apply_two]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hcomp 1 0) (hcomp 0 1))

/-- The cross-product `x × q` of any vector field `q ∈ localBDMSpace 3 p` lies in
`localBDMSpace 3 (p + 1)`. -/
theorem polyCrossX_mem_localBDMSpace_succ {p : ℕ} {q : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hq : q ∈ localBDMSpace 3 p) : polyCrossX q ∈ localBDMSpace 3 (p + 1) := by
  have hmul : ∀ a b : Fin 3, (MvPolynomial.X a * q b).totalDegree ≤ p + 1 := fun a b ↦
    (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [MvPolynomial.totalDegree_X]
      have hb := mem_localBDMSpace_iff.mp hq b
      omega
  refine mem_localBDMSpace_iff.mpr fun i ↦ ?_
  fin_cases i
  · change (polyCrossX q 0).totalDegree ≤ p + 1
    rw [polyCrossX_apply_zero]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hmul 1 2) (hmul 2 1))
  · change (polyCrossX q 1).totalDegree ≤ p + 1
    rw [polyCrossX_apply_one]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hmul 2 0) (hmul 0 2))
  · change (polyCrossX q 2).totalDegree ≤ p + 1
    rw [polyCrossX_apply_two]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hmul 0 1) (hmul 1 0))

end PolyOperators3D

/-! ### 2. Local Nédélec First-Kind Polynomial Space and Polynomial de Rham Complex -/

section LocalNedelecFirstKind

/-- Local Nédélec first-kind (edge element) polynomial space of order `p` on `ℝ³`:
`\boldsymbol{\mathcal{N}}^{\mathrm{I}}_p = [\mathcal{P}_p]^3 + \mathbf{x} \times [\mathcal{P}_p]^3`.
-/
noncomputable def localNedelecFirstKind (p : ℕ) :
    Submodule ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ) :=
  localBDMSpace 3 p ⊔ (localBDMSpace 3 p).map polyCrossX

/-- Unfolding identity for `localNedelecFirstKind`. -/
theorem localNedelecFirstKind_def (p : ℕ) :
    localNedelecFirstKind p = localBDMSpace 3 p ⊔ (localBDMSpace 3 p).map polyCrossX := by rfl

/-- Membership characterization for `localNedelecFirstKind`:
`v ∈ \boldsymbol{\mathcal{N}}^{\mathrm{I}}_p ↔ ∃ r ∈ [\mathcal{P}_p]^3, ∃ q ∈ [\mathcal{P}_p]^3,
v = r + x × q`. -/
@[grind =] theorem mem_localNedelecFirstKind_iff {p : ℕ}
    {v : Fin 3 → MvPolynomial (Fin 3) ℝ} :
    v ∈ localNedelecFirstKind p ↔
      ∃ r ∈ localBDMSpace 3 p, ∃ q ∈ localBDMSpace 3 p, v = r + polyCrossX q := by
  rw [localNedelecFirstKind_def, Submodule.mem_sup]
  constructor
  · rintro ⟨r, hr, w, hw, rfl⟩
    rcases Submodule.mem_map.mp hw with ⟨q, hq, rfl⟩
    exact ⟨r, hr, q, hq, rfl⟩
  · rintro ⟨r, hr, q, hq, rfl⟩
    exact ⟨r, hr, polyCrossX q, Submodule.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩

/-- Inclusion `[\mathcal{P}_p]^3 ≤ \boldsymbol{\mathcal{N}}^{\mathrm{I}}_p`. -/
theorem localBDMSpace_le_localNedelecFirstKind (p : ℕ) :
    localBDMSpace 3 p ≤ localNedelecFirstKind p := by
  rw [localNedelecFirstKind_def]
  exact le_sup_left

/-- Inclusion `\boldsymbol{\mathcal{N}}^{\mathrm{I}}_p ≤ [\mathcal{P}_{p+1}]^3`. -/
theorem localNedelecFirstKind_le_localBDMSpace_succ (p : ℕ) :
    localNedelecFirstKind p ≤ localBDMSpace 3 (p + 1) := by
  intro v hv
  rcases mem_localNedelecFirstKind_iff.mp hv with ⟨r, hr, q, hq, rfl⟩
  exact Submodule.add_mem _ (localBDMSpace_mono (Nat.le_succ p) hr)
    (polyCrossX_mem_localBDMSpace_succ hq)

/-- Monotonicity of `localNedelecFirstKind` in the polynomial degree `p`. -/
theorem localNedelecFirstKind_mono {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) :
    localNedelecFirstKind p₁ ≤ localNedelecFirstKind p₂ := by
  rw [localNedelecFirstKind_def, localNedelecFirstKind_def]
  exact sup_le_sup (localBDMSpace_mono hp) (Submodule.map_mono (localBDMSpace_mono hp))

/-- Polynomial de Rham step `∇(\mathcal{P}_{p+1}) ⊆ \boldsymbol{\mathcal{N}}^{\mathrm{I}}_p`. -/
theorem polyGrad_mem_localNedelecFirstKind {p : ℕ} {f : MvPolynomial (Fin 3) ℝ}
    (hf : f.totalDegree ≤ p + 1) : polyGrad f ∈ localNedelecFirstKind p :=
  localBDMSpace_le_localNedelecFirstKind p (polyGrad_mem_localBDMSpace hf)

/-- The curl of `x × q` for `q ∈ localBDMSpace 3 p` belongs to `localBDMSpace 3 p`. -/
theorem polyCurl_polyCrossX_mem_localBDMSpace {p : ℕ} {q : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hq : q ∈ localBDMSpace 3 p) : polyCurl (polyCrossX q) ∈ localBDMSpace 3 p := by
  refine mem_localBDMSpace_iff.mpr fun i ↦ ?_
  rw [polyCurl_polyCrossX_apply]
  have h1 : (polyDiv q * MvPolynomial.X i).totalDegree ≤ p := by
    rw [polyDiv_apply, Finset.sum_mul]
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    rw [mul_comm]
    exact totalDegree_X_mul_pderiv_le (mem_localBDMSpace_iff.mp hq j) i j
  have h2 : ((2 : ℝ) • q i).totalDegree ≤ p :=
    (MvPolynomial.totalDegree_smul_le (2 : ℝ) (q i)).trans (mem_localBDMSpace_iff.mp hq i)
  have h3 : (∑ j : Fin 3, MvPolynomial.X j * MvPolynomial.pderiv j (q i)).totalDegree ≤ p :=
    MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      totalDegree_X_mul_pderiv_le (mem_localBDMSpace_iff.mp hq i) j j
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (max_le ((MvPolynomial.totalDegree_sub _ _).trans (max_le h1 h2)) h3)

/-- Polynomial de Rham step `curl (\boldsymbol{\mathcal{N}}^{\mathrm{I}}_p) ⊆ \mathrm{BDM}_p`. -/
theorem polyCurl_mem_localBDMSpace_of_mem_localNedelecFirstKind {p : ℕ}
    {v : Fin 3 → MvPolynomial (Fin 3) ℝ} (hv : v ∈ localNedelecFirstKind p) :
    polyCurl v ∈ localBDMSpace 3 p := by
  rcases mem_localNedelecFirstKind_iff.mp hv with ⟨r, hr, q, hq, rfl⟩
  rw [map_add]
  exact Submodule.add_mem _
    (localBDMSpace_mono (Nat.sub_le p 1) (polyCurl_mem_localBDMSpace_pred hr))
    (polyCurl_polyCrossX_mem_localBDMSpace hq)

/-- Polynomial de Rham step `curl (\boldsymbol{\mathcal{N}}^{\mathrm{I}}_p) ⊆ \mathrm{RT}_p`. -/
theorem polyCurl_mem_localRTSpace_of_mem_localNedelecFirstKind {p : ℕ}
    {v : Fin 3 → MvPolynomial (Fin 3) ℝ} (hv : v ∈ localNedelecFirstKind p) :
    polyCurl v ∈ localRTSpace 3 p :=
  localBDMSpace_le_localRTSpace 3 p
    (polyCurl_mem_localBDMSpace_of_mem_localNedelecFirstKind hv)

/-- Koszul orthogonality degree bound: for every `v ∈ localNedelecFirstKind p`, the scalar
contraction `∑ i, X_i * v_i` has total degree at most `p + 1`. -/
theorem totalDegree_dot_X_le_of_mem_localNedelecFirstKind {p : ℕ}
    {v : Fin 3 → MvPolynomial (Fin 3) ℝ} (hv : v ∈ localNedelecFirstKind p) :
    (∑ i : Fin 3, MvPolynomial.X i * v i).totalDegree ≤ p + 1 := by
  rcases mem_localNedelecFirstKind_iff.mp hv with ⟨r, hr, q, _, rfl⟩
  have hsplit : (∑ i : Fin 3, MvPolynomial.X i * (r + polyCrossX q) i) =
      ∑ i : Fin 3, MvPolynomial.X i * r i := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, dot_X_polyCrossX, add_zero]
  rw [hsplit]
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X]
  have hri := mem_localBDMSpace_iff.mp hr i
  omega

/-- Strict inclusion `localBDMSpace 3 p < localNedelecFirstKind p` for every degree `p : ℕ`,
witnessed by `x × (0, X_0^p, 0)`. -/
theorem localBDMSpace_lt_localNedelecFirstKind (p : ℕ) :
    localBDMSpace 3 p < localNedelecFirstKind p := by
  refine lt_of_le_of_ne (localBDMSpace_le_localNedelecFirstKind p) fun heq ↦ ?_
  let q : Fin 3 → MvPolynomial (Fin 3) ℝ := ![0, MvPolynomial.X 0 ^ p, 0]
  have hq : q ∈ localBDMSpace 3 p := by
    refine mem_localBDMSpace_iff.mpr fun i ↦ ?_
    fin_cases i
    · change (0 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ p; simp
    · change (MvPolynomial.X 0 ^ p : MvPolynomial (Fin 3) ℝ).totalDegree ≤ p
      rw [MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.totalDegree_monomial _ (one_ne_zero (α := ℝ)),
        Finsupp.sum_single_index rfl]
    · change (0 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ p; simp
  have hmem : polyCrossX q ∈ localNedelecFirstKind p :=
    mem_localNedelecFirstKind_iff.mpr ⟨0, Submodule.zero_mem _, q, hq, (zero_add _).symm⟩
  have hdeg_le : (polyCrossX q 2).totalDegree ≤ p :=
    mem_localBDMSpace_iff.mp (heq ▸ hmem) 2
  have hdeg_eq : (polyCrossX q 2).totalDegree = p + 1 := by
    have hval : polyCrossX q 2 = MvPolynomial.X 0 ^ (p + 1) := by
      simp [polyCrossX_apply_two, q, pow_succ']
    rw [hval, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.totalDegree_monomial _ (one_ne_zero (α := ℝ)),
      Finsupp.sum_single_index rfl]
  omega

/-- Strict inclusion `localNedelecFirstKind p < localBDMSpace 3 (p + 1)` for every degree `p : ℕ`,
witnessed by `(X_0^{p+1}, 0, 0)`. -/
theorem localNedelecFirstKind_lt_localBDMSpace_succ (p : ℕ) :
    localNedelecFirstKind p < localBDMSpace 3 (p + 1) := by
  refine lt_of_le_of_ne (localNedelecFirstKind_le_localBDMSpace_succ p) fun heq ↦ ?_
  let v : Fin 3 → MvPolynomial (Fin 3) ℝ := ![MvPolynomial.X 0 ^ (p + 1), 0, 0]
  have hv : v ∈ localBDMSpace 3 (p + 1) := by
    refine mem_localBDMSpace_iff.mpr fun i ↦ ?_
    fin_cases i
    · change (MvPolynomial.X 0 ^ (p + 1) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ p + 1
      rw [MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.totalDegree_monomial _ (one_ne_zero (α := ℝ)),
        Finsupp.sum_single_index rfl]
    · change (0 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ p + 1; simp
    · change (0 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ p + 1; simp
  have hdeg_le : (∑ i : Fin 3, MvPolynomial.X i * v i).totalDegree ≤ p + 1 :=
    totalDegree_dot_X_le_of_mem_localNedelecFirstKind (heq.symm ▸ hv)
  have hdeg_eq : (∑ i : Fin 3, MvPolynomial.X i * v i).totalDegree = p + 2 := by
    have hval : (∑ i : Fin 3, MvPolynomial.X i * v i) = MvPolynomial.X 0 ^ (p + 2) := by
      rw [Fin.sum_univ_three]
      simp [v, pow_succ']
    rw [hval, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.totalDegree_monomial _ (one_ne_zero (α := ℝ)),
      Finsupp.sum_single_index rfl]
  omega

end LocalNedelecFirstKind

/-! ### 3. Normalizable Curved Element-Map Decomposition -/

section NormalizableElementMap

/-- A curved finite-element map `F_K = R_K ∘ A_K` decomposed into an affine bijection
`A_K : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)` and a smooth/analytic curved perturbation
`R_K : (Fin d → ℝ) → (Fin d → ℝ)`, bundled with its element diameter `h_K` and
shape-regularity/analyticity constants `(C_affine, C_metric, γ)`. -/
structure NormalizableElementMap (d : ℕ) where
  /-- Affine bijection `A_K` mapping the reference element onto the intermediate simplex. -/
  affinePart : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)
  /-- Smooth curved perturbation `R_K` applied after `A_K`. -/
  analyticPart : (Fin d → ℝ) → (Fin d → ℝ)
  /-- Element diameter `h_K`. -/
  elementSize : ℝ
  /-- Affine shape-regularity constant `C_affine`. -/
  affineConst : ℝ
  /-- Analytic perturbation amplitude constant `C_metric`. -/
  metricConst : ℝ
  /-- Analyticity growth constant `γ`. -/
  analyticGamma : ℝ

/-- Composite curved element map `F_K = R_K ∘ A_K`. -/
def NormalizableElementMap.toMap {d : ℕ} (M : NormalizableElementMap d) :
    (Fin d → ℝ) → (Fin d → ℝ) :=
  M.analyticPart ∘ M.affinePart

/-- Unfolding identity for `NormalizableElementMap.toMap`. -/
theorem NormalizableElementMap.toMap_def {d : ℕ} (M : NormalizableElementMap d) :
    M.toMap = M.analyticPart ∘ M.affinePart := by rfl

/-- Pointwise evaluation of `NormalizableElementMap.toMap`. -/
@[simp, grind =] theorem NormalizableElementMap.toMap_apply {d : ℕ}
    (M : NormalizableElementMap d) (x : Fin d → ℝ) :
    M.toMap x = M.analyticPart (M.affinePart x) := by rfl

/-- Predicate expressing that `M : NormalizableElementMap d` is a normalizable curved element
map on the reference cell `Khat`: positive diameter and constants, affine derivative bounds
`‖D A_K v‖ ≤ C_affine h_K ‖v‖` and `‖(D A_K)⁻¹ v‖ ≤ C_affine h_K⁻¹ ‖v‖`, `C^∞` regularity
of `R_K`, inverse-Jacobian bound `‖(D R_K(x))⁻¹‖ ≤ C_metric`, and Cauchy-type derivative bounds
`‖D^n R_K(x)‖ ≤ C_metric γ^n n!` on `A_K '' Khat`. -/
def IsNormalizableElementMap {d : ℕ} (Khat : Set (Fin d → ℝ))
    (M : NormalizableElementMap d) : Prop :=
  0 < M.elementSize ∧
  0 < M.affineConst ∧
  0 < M.metricConst ∧
  0 < M.analyticGamma ∧
  (∀ v : Fin d → ℝ, ‖M.affinePart.linear v‖ ≤ M.affineConst * M.elementSize * ‖v‖) ∧
  (∀ v : Fin d → ℝ, ‖M.affinePart.linear.symm v‖ ≤ M.affineConst * M.elementSize⁻¹ * ‖v‖) ∧
  ContDiff ℝ (⊤ : ℕ∞) M.analyticPart ∧
  (∀ x ∈ M.affinePart '' Khat,
    ∃ L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ),
      (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) = fderiv ℝ M.analyticPart x ∧
      ‖(L.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))‖ ≤ M.metricConst) ∧
  ∀ n : ℕ, ∀ x ∈ M.affinePart '' Khat,
    ‖iteratedFDeriv ℝ n M.analyticPart x‖ ≤
      M.metricConst * M.analyticGamma ^ n * (n.factorial : ℝ)

/-- Unfolding identity for `IsNormalizableElementMap`. -/
theorem isNormalizableElementMap_def {d : ℕ} (Khat : Set (Fin d → ℝ))
    (M : NormalizableElementMap d) :
    IsNormalizableElementMap Khat M =
      (0 < M.elementSize ∧
        0 < M.affineConst ∧
        0 < M.metricConst ∧
        0 < M.analyticGamma ∧
        (∀ v : Fin d → ℝ, ‖M.affinePart.linear v‖ ≤ M.affineConst * M.elementSize * ‖v‖) ∧
        (∀ v : Fin d → ℝ, ‖M.affinePart.linear.symm v‖ ≤ M.affineConst * M.elementSize⁻¹ * ‖v‖) ∧
        ContDiff ℝ (⊤ : ℕ∞) M.analyticPart ∧
        (∀ x ∈ M.affinePart '' Khat,
          ∃ L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ),
            (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) = fderiv ℝ M.analyticPart x ∧
            ‖(L.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))‖ ≤ M.metricConst) ∧
        ∀ n : ℕ, ∀ x ∈ M.affinePart '' Khat,
          ‖iteratedFDeriv ℝ n M.analyticPart x‖ ≤
            M.metricConst * M.analyticGamma ^ n * (n.factorial : ℝ)) := by rfl

/-- Characterization of `IsNormalizableElementMap`. -/
@[simp, grind =] theorem isNormalizableElementMap_iff {d : ℕ} {Khat : Set (Fin d → ℝ)}
    {M : NormalizableElementMap d} :
    IsNormalizableElementMap Khat M ↔
      0 < M.elementSize ∧
      0 < M.affineConst ∧
      0 < M.metricConst ∧
      0 < M.analyticGamma ∧
      (∀ v : Fin d → ℝ, ‖M.affinePart.linear v‖ ≤ M.affineConst * M.elementSize * ‖v‖) ∧
      (∀ v : Fin d → ℝ, ‖M.affinePart.linear.symm v‖ ≤ M.affineConst * M.elementSize⁻¹ * ‖v‖) ∧
      ContDiff ℝ (⊤ : ℕ∞) M.analyticPart ∧
      (∀ x ∈ M.affinePart '' Khat,
        ∃ L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ),
          (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) = fderiv ℝ M.analyticPart x ∧
          ‖(L.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))‖ ≤ M.metricConst) ∧
      ∀ n : ℕ, ∀ x ∈ M.affinePart '' Khat,
        ‖iteratedFDeriv ℝ n M.analyticPart x‖ ≤
          M.metricConst * M.analyticGamma ^ n * (n.factorial : ℝ) := by rfl

/-- Any purely affine element map (`R_K = id`) with positive constants satisfying the affine
bounds, `‖x‖ ≤ C_metric` on `A_K '' Khat`, `1 ≤ C_metric`, and `1 ≤ C_metric * γ` is
normalizable. -/
theorem isNormalizableElementMap_of_analyticPart_id {d : ℕ} {Khat : Set (Fin d → ℝ)}
    {M : NormalizableElementMap d} (hid : M.analyticPart = id)
    (hh : 0 < M.elementSize) (hca : 0 < M.affineConst)
    (hcm : 0 < M.metricConst) (hg : 0 < M.analyticGamma)
    (hfwd : ∀ v : Fin d → ℝ, ‖M.affinePart.linear v‖ ≤ M.affineConst * M.elementSize * ‖v‖)
    (hbwd : ∀ v : Fin d → ℝ,
      ‖M.affinePart.linear.symm v‖ ≤ M.affineConst * M.elementSize⁻¹ * ‖v‖)
    (hdom : ∀ x ∈ M.affinePart '' Khat, ‖x‖ ≤ M.metricConst)
    (hinv : 1 ≤ M.metricConst)
    (hprod : 1 ≤ M.metricConst * M.analyticGamma) :
    IsNormalizableElementMap Khat M := by
  rw [isNormalizableElementMap_iff]
  refine ⟨hh, hca, hcm, hg, hfwd, hbwd, ?_, ?_, ?_⟩
  · rw [hid]; exact contDiff_id
  · intro x _
    rw [hid]
    refine ⟨ContinuousLinearEquiv.refl ℝ (Fin d → ℝ), ?_, ?_⟩
    · simp [fderiv_id]
    · simpa using (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Fin d → ℝ)).trans hinv
  · intro n x hx
    rw [hid]
    match n with
    | 0 =>
      simpa [norm_iteratedFDeriv_zero] using hdom x hx
    | 1 =>
      rw [norm_iteratedFDeriv_one, fderiv_id]
      have hle : ‖ContinuousLinearMap.id ℝ (Fin d → ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      simpa using hle.trans hprod
    | n + 2 =>
      have hzero : iteratedFDeriv ℝ (n + 2) (id : (Fin d → ℝ) → (Fin d → ℝ)) x = 0 :=
        ContinuousLinearMap.iteratedFDeriv_add_two (ContinuousLinearMap.id ℝ (Fin d → ℝ)) n x
      rw [hzero, norm_zero]
      positivity

/-- Positive witness: the identity affine map on `refTetrahedron` (`R_K = id`, `A_K = id`,
`h_K = C_affine = C_metric = γ = 1`) is a normalizable element map. -/
theorem isNormalizableElementMap_refTetrahedron_id :
    IsNormalizableElementMap refTetrahedron
      { affinePart := AffineEquiv.refl ℝ (Fin 3 → ℝ)
        analyticPart := id
        elementSize := 1
        affineConst := 1
        metricConst := 1
        analyticGamma := 1 } := by
  refine isNormalizableElementMap_of_analyticPart_id rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun v ↦ by simp) (fun v ↦ by simp) ?_ le_rfl (by norm_num)
  rintro x ⟨y, hy, rfl⟩
  rw [AffineEquiv.refl_apply, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [mem_refTetrahedron_iff] at hy
  rcases hy with ⟨h0, h1, h2, hsum⟩
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |y 0| ≤ 1; rw [abs_of_nonneg h0]; linarith
  · change |y 1| ≤ 1; rw [abs_of_nonneg h1]; linarith
  · change |y 2| ≤ 1; rw [abs_of_nonneg h2]; linarith

/-- Negative witness: no element map with nonpositive diameter `h_K ≤ 0` is normalizable. -/
theorem not_isNormalizableElementMap_of_elementSize_nonpos {d : ℕ} {Khat : Set (Fin d → ℝ)}
    {M : NormalizableElementMap d} (h : M.elementSize ≤ 0) :
    ¬ IsNormalizableElementMap Khat M := fun hM ↦ not_lt_of_ge h hM.1

/-- Negative witness: the degenerate zero perturbation `R_K = 0` on `refTetrahedron` is not
normalizable because its derivative `D R_K = 0` is not invertible. -/
theorem not_isNormalizableElementMap_analyticPart_zero :
    ¬ IsNormalizableElementMap refTetrahedron
      { affinePart := AffineEquiv.refl ℝ (Fin 3 → ℝ)
        analyticPart := 0
        elementSize := 1
        affineConst := 1
        metricConst := 1
        analyticGamma := 1 } := by
  intro hM
  have h0_mem : (0 : Fin 3 → ℝ) ∈ refTetrahedron := by
    rw [mem_refTetrahedron_iff]
    norm_num
  obtain ⟨L, hL, _⟩ := hM.2.2.2.2.2.2.2.1 0 ⟨0, h0_mem, rfl⟩
  have hL0 : (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) = 0 := by
    simpa [Pi.zero_def] using hL
  have heq : (1 : Fin 3 → ℝ) = 0 := by
    calc (1 : Fin 3 → ℝ)
      _ = L.symm (L (1 : Fin 3 → ℝ)) := (L.symm_apply_apply 1).symm
      _ = L.symm ((0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (1 : Fin 3 → ℝ)) := by
          exact congrArg L.symm (congrArg (fun f : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) ↦ f 1) hL0)
      _ = L.symm 0 := rfl
      _ = 0 := L.symm.map_zero
  exact one_ne_zero heq

end NormalizableElementMap

/-! ### 4. Wavenumber Scale-Resolution Condition -/

section ScaleResolution

/-- Wavenumber scale-resolution condition relating wavenumber `k`, mesh size `h`, polynomial
degree `p`, and positive resolution constants `c₁, c₂`:
`h > 0`, `p > 0`, `c₁ > 0`, `c₂ > 0`, `|k| h / p ≤ c₁`, and `c₂ log |k| ≤ p`. -/
def SatisfiesScaleResolution (k h : ℝ) (p : ℕ) (c₁ c₂ : ℝ) : Prop :=
  0 < h ∧ 0 < p ∧ 0 < c₁ ∧ 0 < c₂ ∧
    |k| * h / (p : ℝ) ≤ c₁ ∧ c₂ * Real.log |k| ≤ (p : ℝ)

/-- Unfolding identity for `SatisfiesScaleResolution`. -/
theorem satisfiesScaleResolution_def (k h : ℝ) (p : ℕ) (c₁ c₂ : ℝ) :
    SatisfiesScaleResolution k h p c₁ c₂ =
      (0 < h ∧ 0 < p ∧ 0 < c₁ ∧ 0 < c₂ ∧
        |k| * h / (p : ℝ) ≤ c₁ ∧ c₂ * Real.log |k| ≤ (p : ℝ)) := by rfl

/-- Characterization of `SatisfiesScaleResolution`. -/
@[simp, grind =] theorem satisfiesScaleResolution_iff {k h : ℝ} {p : ℕ} {c₁ c₂ : ℝ} :
    SatisfiesScaleResolution k h p c₁ c₂ ↔
      0 < h ∧ 0 < p ∧ 0 < c₁ ∧ 0 < c₂ ∧
        |k| * h / (p : ℝ) ≤ c₁ ∧ c₂ * Real.log |k| ≤ (p : ℝ) := by rfl

/-- Mesh refinement preserves scale resolution: decreasing `h` to `0 < h' ≤ h` preserves
`SatisfiesScaleResolution`. -/
theorem SatisfiesScaleResolution.mono_h {k h h' : ℝ} {p : ℕ} {c₁ c₂ : ℝ}
    (hs : SatisfiesScaleResolution k h p c₁ c₂) (hh' : 0 < h') (hle : h' ≤ h) :
    SatisfiesScaleResolution k h' p c₁ c₂ := by
  rcases hs with ⟨_, hp, hc₁, hc₂, hkhp, hlog⟩
  refine ⟨hh', hp, hc₁, hc₂, ?_, hlog⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hmul : |k| * h' ≤ |k| * h := mul_le_mul_of_nonneg_left hle (abs_nonneg k)
  exact (div_le_div_of_nonneg_right hmul hp_pos.le).trans hkhp

/-- Degree enrichment preserves scale resolution: increasing `p` to `p ≤ p'` preserves
`SatisfiesScaleResolution`. -/
theorem SatisfiesScaleResolution.mono_p {k h : ℝ} {p p' : ℕ} {c₁ c₂ : ℝ}
    (hs : SatisfiesScaleResolution k h p c₁ c₂) (hp_le : p ≤ p') :
    SatisfiesScaleResolution k h p' c₁ c₂ := by
  rcases hs with ⟨hh, hp, hc₁, hc₂, hkhp, hlog⟩
  have hp' : 0 < p' := lt_of_lt_of_le hp hp_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp_cast : (p : ℝ) ≤ (p' : ℝ) := Nat.cast_le.mpr hp_le
  refine ⟨hh, hp', hc₁, hc₂, ?_, hlog.trans hp_cast⟩
  exact (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg k) hh.le) hp_pos hp_cast).trans hkhp

/-- Relaxing the algebraic resolution threshold `c₁` to `c₁ ≤ c₁'` preserves
`SatisfiesScaleResolution`. -/
theorem SatisfiesScaleResolution.mono_c₁ {k h : ℝ} {p : ℕ} {c₁ c₁' c₂ : ℝ}
    (hs : SatisfiesScaleResolution k h p c₁ c₂) (hc₁_le : c₁ ≤ c₁') :
    SatisfiesScaleResolution k h p c₁' c₂ := by
  rcases hs with ⟨hh, hp, hc₁, hc₂, hkhp, hlog⟩
  exact ⟨hh, hp, lt_of_lt_of_le hc₁ hc₁_le, hc₂, hkhp.trans hc₁_le, hlog⟩

/-- Relaxing the logarithmic degree constant `c₂` to `0 < c₂' ≤ c₂` preserves
`SatisfiesScaleResolution` for all real wavenumbers `k`. -/
theorem SatisfiesScaleResolution.mono_c₂ {k h : ℝ} {p : ℕ} {c₁ c₂ c₂' : ℝ}
    (hs : SatisfiesScaleResolution k h p c₁ c₂) (hc₂' : 0 < c₂') (hc₂_le : c₂' ≤ c₂) :
    SatisfiesScaleResolution k h p c₁ c₂' := by
  rcases hs with ⟨hh, hp, hc₁, _, hkhp, hlog⟩
  refine ⟨hh, hp, hc₁, hc₂', hkhp, ?_⟩
  rcases le_or_gt 0 (Real.log |k|) with hnonneg | hneg
  · exact (mul_le_mul_of_nonneg_right hc₂_le hnonneg).trans hlog
  · exact (mul_nonpos_of_nonneg_of_nonpos hc₂'.le hneg.le).trans (Nat.cast_nonneg p)

/-- Positive witness at unit wavenumber: `(k, h, p, c₁, c₂) = (1, 1/2, 1, 1, 1)` satisfies the
scale-resolution condition. -/
theorem satisfiesScaleResolution_one_half_one :
    SatisfiesScaleResolution 1 (1 / 2) 1 1 1 := by
  rw [satisfiesScaleResolution_iff]
  norm_num

/-- Positive witness at wavenumber `k = 2`: `(k, h, p, c₁, c₂) = (2, 1/2, 1, 1, 1)` satisfies the
scale-resolution condition. -/
theorem satisfiesScaleResolution_two_half_one :
    SatisfiesScaleResolution 2 (1 / 2) 1 1 1 := by
  rw [satisfiesScaleResolution_iff]
  refine ⟨by norm_num, by decide, by norm_num, by norm_num, by norm_num, ?_⟩
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  norm_num
  exact hlog

/-- Negative witness: polynomial degree `p = 0` never satisfies `SatisfiesScaleResolution`. -/
theorem not_satisfiesScaleResolution_zero (k h c₁ c₂ : ℝ) :
    ¬ SatisfiesScaleResolution k h 0 c₁ c₂ := fun hs ↦ Nat.lt_irrefl 0 hs.2.1

end ScaleResolution

end FiniteElement
