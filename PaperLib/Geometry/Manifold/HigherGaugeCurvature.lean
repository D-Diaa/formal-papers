module

public import PaperLib.Algebra.DifferentialGraded.LInfinityAlgebra
public import PaperLib.Algebra.Lie.Normed
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher Gauge Curvatures, Chern–Simons Three-Forms, and Twisted Bianchi Identities

On a smooth manifold `M`, this module develops the differential-form calculus of non-abelian
connections, string `2`-group `3`-form curvatures, `H`-twisted even curvature towers, and quadratic
`4`-form/`7`-form curvatures:

1. **Lie-bracket and bilinear-form wedge pairings**: `HigherGauge.lieBracketCLM`,
   `HigherGauge.bilinFormCLM`, `HigherGauge.lieWedge`, `HigherGauge.bilinWedge`, symmetry of
   `lieWedge` on `1`-forms (`HigherGauge.lieWedge_comm_one_one`), and the triple `1`-form Jacobi
   identity `HigherGauge.lieWedge_jacobi_one`.
2. **Non-abelian `1`-form connections and First Bianchi Identity**:
   `HigherGauge.yangMillsCurvature`, `HigherGauge.IsFlatConnection`, `HigherGauge.covExtDeriv`, and
   `HigherGauge.covExtDeriv_yangMillsCurvature` (`D_A F = 0`).
3. **Chern–Simons `3`-forms and String `2`-Group Second Bianchi Identity**:
   `HigherGauge.chernSimonsThreeForm`, `HigherGauge.chernSimonsThreeForm_eq_mextDeriv`,
   `HigherGauge.stringCurvatureThreeForm`, abelian specialization, and
   `HigherGauge.mextDerivₗ_stringCurvatureThreeForm` (`dH = (1/2)⟨F ∧ F⟩` for every
   `DifferentialGraded.IsInvariantSymmBilinear`).
4. **Twisted `3`-form exterior towers and quadratic `7`-form Bianchi identities**:
   `HigherGauge.wedge_self_threeForm_eq_zero`, `HigherGauge.twistedEvenCurvature`,
   `HigherGauge.mextDerivₗ_twistedEvenCurvature`, `HigherGauge.quadraticSevenCurvature`, and
   `HigherGauge.mextDerivₗ_quadraticSevenCurvature` (`d G₄ = 0` and `d G₇ = G₄ ∧ G₄`).

## Main declarations

* `HigherGauge.lieBracketCLM`, `HigherGauge.bilinFormCLM`, `HigherGauge.lieWedge`,
  `HigherGauge.bilinWedge`, `HigherGauge.lieWedge_comm_one_one`, `HigherGauge.lieWedge_jacobi_one`.
* `HigherGauge.yangMillsCurvature`, `HigherGauge.IsFlatConnection`, `HigherGauge.covExtDeriv`,
  `HigherGauge.covExtDeriv_two_eq`, `HigherGauge.covExtDeriv_yangMillsCurvature`.
* `HigherGauge.chernSimonsThreeForm`, `HigherGauge.chernSimonsThreeForm_eq_mextDeriv`,
  `HigherGauge.stringCurvatureThreeForm`, `HigherGauge.stringCurvatureThreeForm_of_abelian`,
  `HigherGauge.mextDerivₗ_chernSimonsThreeForm`, `HigherGauge.mextDerivₗ_stringCurvatureThreeForm`.
* `HigherGauge.wedge_self_threeForm_eq_zero`, `HigherGauge.twistedEvenCurvature`,
  `HigherGauge.mextDerivₗ_twistedEvenCurvature`, `HigherGauge.quadraticSevenCurvature`,
  `HigherGauge.mextDerivₗ_quadraticSevenCurvature`.
-/

public section

noncomputable section

open Manifold TauCeti
open PaperLib (NormedLieRing NormedLieAlgebra)
open scoped Manifold Topology

namespace HigherGauge

/-! ### 1. Lie-Bracket and Invariant-Form Wedge Pairings on Smooth Forms -/

section LieAndBilinWedge

/-- Continuous bilinear Lie bracket `x ↦ y ↦ ⁅x, y⁆` on a finite-dimensional real normed Lie
algebra `L`. -/
def lieBracketCLM (L : Type*) [NormedLieRing L] [NormedLieAlgebra ℝ L] [FiniteDimensional ℝ L] :
    L →L[ℝ] L →L[ℝ] L :=
  LinearMap.toContinuousLinearMap
    { toFun x := LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ L x : L →ₗ[ℝ] L)
      map_add' x y := by ext z; simp
      map_smul' c x := by ext z; simp }

@[simp, grind =]
theorem lieBracketCLM_apply (L : Type*) [NormedLieRing L] [NormedLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (x y : L) :
    lieBracketCLM L x y = ⁅x, y⁆ := by
  simp [lieBracketCLM]

/-- Continuous bilinear bundler `L →L[ℝ] L →L[ℝ] ℝ` of an `ℝ`-bilinear form on a finite-dimensional
real normed space `L`. -/
def bilinFormCLM {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    (B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) : L →L[ℝ] L →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun x := LinearMap.toContinuousLinearMap (B x)
      map_add' x y := by ext z; simp
      map_smul' c x := by ext z; simp }

@[simp, grind =]
theorem bilinFormCLM_apply {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] (B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (x y : L) :
    bilinFormCLM B x y = B x y := by
  simp [bilinFormCLM]

section WithLie

variable {E H M L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedLieRing L] [NormedLieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- Graded Lie-wedge bracket `[φ ∧ ψ]` of `L`-valued smooth differential forms on `M`. -/
def lieWedge {p q : ℕ} (φ : SmoothForm I M L p) (ψ : SmoothForm I M L q) :
    SmoothForm I M L (p + q) :=
  SmoothForm.wedgeWith (lieBracketCLM L) φ ψ

theorem lieWedge_def {p q : ℕ} (φ : SmoothForm I M L p) (ψ : SmoothForm I M L q) :
    lieWedge φ ψ = SmoothForm.wedgeWith (lieBracketCLM L) φ ψ := by rfl

@[simp]
theorem lieWedge_zero_left {p q : ℕ} (ψ : SmoothForm I M L q) :
    lieWedge (0 : SmoothForm I M L p) ψ = 0 := by
  simp [lieWedge_def]

@[simp]
theorem lieWedge_zero_right {p q : ℕ} (φ : SmoothForm I M L p) :
    lieWedge φ (0 : SmoothForm I M L q) = 0 := by
  simp [lieWedge_def]

theorem lieWedge_add_left {p q : ℕ} (φ₁ φ₂ : SmoothForm I M L p) (ψ : SmoothForm I M L q) :
    lieWedge (φ₁ + φ₂) ψ = lieWedge φ₁ ψ + lieWedge φ₂ ψ := by
  simp [lieWedge_def]

theorem lieWedge_add_right {p q : ℕ} (φ : SmoothForm I M L p) (ψ₁ ψ₂ : SmoothForm I M L q) :
    lieWedge φ (ψ₁ + ψ₂) = lieWedge φ ψ₁ + lieWedge φ ψ₂ := by
  simp [lieWedge_def]

theorem lieWedge_sub_left {p q : ℕ} (φ₁ φ₂ : SmoothForm I M L p) (ψ : SmoothForm I M L q) :
    lieWedge (φ₁ - φ₂) ψ = lieWedge φ₁ ψ - lieWedge φ₂ ψ := by
  simp [lieWedge_def]

theorem lieWedge_sub_right {p q : ℕ} (φ : SmoothForm I M L p) (ψ₁ ψ₂ : SmoothForm I M L q) :
    lieWedge φ (ψ₁ - ψ₂) = lieWedge φ ψ₁ - lieWedge φ ψ₂ := by
  simp [lieWedge_def]

theorem lieWedge_smul_left {p q : ℕ} (c : ℝ) (φ : SmoothForm I M L p) (ψ : SmoothForm I M L q) :
    lieWedge (c • φ) ψ = c • lieWedge φ ψ := by
  simp [lieWedge_def]

theorem lieWedge_smul_right {p q : ℕ} (c : ℝ) (φ : SmoothForm I M L p) (ψ : SmoothForm I M L q) :
    lieWedge φ (c • ψ) = c • lieWedge φ ψ := by
  simp [lieWedge_def]

private lemma flip_lieBracketCLM : (lieBracketCLM L).flip = -lieBracketCLM L := by
  ext x y
  simp [ContinuousLinearMap.flip_apply, lie_skew]

private lemma wedgeWith_neg_clm {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    {p q : ℕ} (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : SmoothForm I M F₁ p) (ψ : SmoothForm I M F₂ q) :
    SmoothForm.wedgeWith (-μ) φ ψ = -SmoothForm.wedgeWith μ φ ψ := by
  ext x v
  change (SmoothForm.wedgeWith (-μ) φ ψ).1 x v = -(SmoothForm.wedgeWith μ φ ψ).1 x v
  rw [SmoothForm.wedgeWith_apply, SmoothForm.wedgeWith_apply]
  have hneg : ∀ a b, (-μ) a b = -(μ a b) := fun _ _ ↦ rfl
  simp only [hneg, smul_neg, Finset.sum_neg_distrib]

/-- For `L`-valued `1`-forms `φ, ψ`, the Lie-wedge product is symmetric: `[φ ∧ ψ] = [ψ ∧ φ]`. -/
theorem lieWedge_comm_one_one (φ ψ : SmoothForm I M L 1) :
    lieWedge φ ψ = lieWedge ψ φ := by
  ext x v
  rw [lieWedge_def, SmoothForm.wedgeWith_flip, flip_lieBracketCLM, wedgeWith_neg_clm]
  have hcast : v ∘ Fin.cast (Nat.add_comm 1 1) = v := rfl
  rw [hcast]
  simp [lieWedge_def]

private lemma lieWedge_two_one_eq_neg (η : SmoothForm I M L 2) (A : SmoothForm I M L 1) :
    lieWedge η A = -lieWedge A η := by
  ext x v
  rw [lieWedge_def, SmoothForm.wedgeWith_flip, flip_lieBracketCLM, wedgeWith_neg_clm]
  have hcast : v ∘ Fin.cast (Nat.add_comm 1 2) = v := rfl
  rw [hcast]
  simp [lieWedge_def]

omit [NormedLieAlgebra ℝ L] [FiniteDimensional ℝ L] in
private lemma permThree_jacobi_sum (a : Fin 3 → L) :
    ∑ σ : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign σ : ℤ) • ⁅a (σ 0), ⁅a (σ 1), a (σ 2)⁆⁆ = 0 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2,
       Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
    decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hs1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 := by decide
  have hs01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  have hs12 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
  have hs02 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
  have hs_c1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 := by decide
  have hs_c2 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) = 1 := by decide
  simp only [hs1, hs01, hs12, hs02, hs_c1, hs_c2, Units.val_one, Units.val_neg, one_smul, neg_smul,
    Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul, Function.comp_apply]
  have h01_0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have h01_1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
  have h01_2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have h12_0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have h12_1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have h12_2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  have h02_0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have h02_1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have h02_2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
  rw [h01_0, h01_1, h01_2, h12_0, h12_1, h12_2, h02_0, h02_1, h02_2,
    h01_0, h01_2, h01_1]
  have hk1 : -⁅a 0, ⁅a 2, a 1⁆⁆ = ⁅a 0, ⁅a 1, a 2⁆⁆ := by
    rw [← lie_skew (a 1) (a 2), lie_neg]
  have hk2 : -⁅a 1, ⁅a 0, a 2⁆⁆ = ⁅a 1, ⁅a 2, a 0⁆⁆ := by
    rw [← lie_skew (a 2) (a 0), lie_neg]
  have hk3 : -⁅a 2, ⁅a 1, a 0⁆⁆ = ⁅a 2, ⁅a 0, a 1⁆⁆ := by
    rw [← lie_skew (a 0) (a 1), lie_neg]
  have hj : ⁅a 0, ⁅a 1, a 2⁆⁆ + ⁅a 1, ⁅a 2, a 0⁆⁆ + ⁅a 2, ⁅a 0, a 1⁆⁆ = 0 := by
    have hl := leibniz_lie (a 0) (a 1) (a 2)
    have hb1 : ⁅⁅a 0, a 1⁆, a 2⁆ = -⁅a 2, ⁅a 0, a 1⁆⁆ := neg_eq_iff_eq_neg.mp (lie_skew (a 2) _)
    have hb2 : ⁅a 1, ⁅a 0, a 2⁆⁆ = -⁅a 1, ⁅a 2, a 0⁆⁆ := neg_eq_iff_eq_neg.mp hk2
    rw [hb1, hb2] at hl
    rw [hl]
    abel
  have hgoal :
      ⁅a 0, ⁅a 1, a 2⁆⁆ +
        (-⁅a 1, ⁅a 0, a 2⁆⁆ +
          (-⁅a 0, ⁅a 2, a 1⁆⁆ +
            (-⁅a 2, ⁅a 1, a 0⁆⁆ + (⁅a 1, ⁅a 2, a 0⁆⁆ + ⁅a 2, ⁅a 0, a 1⁆⁆)))) = 0 := by
    rw [hk1, hk2, hk3]
    calc
      ⁅a 0, ⁅a 1, a 2⁆⁆ +
          (⁅a 1, ⁅a 2, a 0⁆⁆ +
            (⁅a 0, ⁅a 1, a 2⁆⁆ +
              (⁅a 2, ⁅a 0, a 1⁆⁆ + (⁅a 1, ⁅a 2, a 0⁆⁆ + ⁅a 2, ⁅a 0, a 1⁆⁆))))
        = (⁅a 0, ⁅a 1, a 2⁆⁆ + ⁅a 1, ⁅a 2, a 0⁆⁆ + ⁅a 2, ⁅a 0, a 1⁆⁆) +
          (⁅a 0, ⁅a 1, a 2⁆⁆ + ⁅a 1, ⁅a 2, a 0⁆⁆ + ⁅a 2, ⁅a 0, a 1⁆⁆) := by abel
      _ = 0 := by rw [hj, add_zero]
  simpa only [one_smul, neg_smul] using hgoal

/-- **Triple `1`-form Jacobi identity**: for every `L`-valued `1`-form `A`,
`[A ∧ [A ∧ A]] = 0`. -/
theorem lieWedge_jacobi_one (A : SmoothForm I M L 1) :
    lieWedge A (lieWedge A A) = 0 := by
  ext x v
  rw [lieWedge_def, SmoothForm.wedgeWith_apply (k := 1) (l := 2)]
  have hterm : ∀ σ : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign σ : ℤ) •
        lieBracketCLM L (A.1 x (fun i : Fin 1 ↦ v (σ (Fin.castAdd 2 i))))
          ((lieWedge A A).1 x (fun j : Fin 2 ↦ v (σ (Fin.natAdd 1 j)))) =
      (2 : ℝ) • ((Equiv.Perm.sign σ : ℤ) •
        ⁅A.1 x ![v (σ 0)], ⁅A.1 x ![v (σ 1)], A.1 x ![v (σ 2)]⁆⁆) := by
    intro σ
    have hv0 : (fun i : Fin 1 ↦ v (σ (Fin.castAdd 2 i))) = ![v (σ 0)] := by
      ext i; fin_cases i; rfl
    have hv12 : (fun j : Fin 2 ↦ v (σ (Fin.natAdd 1 j))) = ![v (σ 1), v (σ 2)] := by
      ext j; fin_cases j <;> rfl
    have hsk :
        ⁅A.1 x ![v (σ 1)], A.1 x ![v (σ 2)]⁆ - ⁅A.1 x ![v (σ 2)], A.1 x ![v (σ 1)]⁆ =
          (2 : ℝ) • ⁅A.1 x ![v (σ 1)], A.1 x ![v (σ 2)]⁆ := by
      rw [← lie_skew (A.1 x ![v (σ 2)]) (A.1 x ![v (σ 1)]), sub_neg_eq_add,
        ← two_smul ℝ ⁅A.1 x ![v (σ 1)], A.1 x ![v (σ 2)]⁆]
    rw [hv0, hv12, lieWedge_def, SmoothForm.wedgeWith_apply_one_one, lieBracketCLM_apply,
      lieBracketCLM_apply, lieBracketCLM_apply, hsk, lie_smul, smul_comm]
  change (((1 : ℕ).factorial : ℝ) * ((2 : ℕ).factorial : ℝ))⁻¹ •
      ∑ σ : Equiv.Perm (Fin 3),
        (Equiv.Perm.sign σ : ℤ) •
          lieBracketCLM L (A.1 x (fun i : Fin 1 ↦ v (σ (Fin.castAdd 2 i))))
            ((lieWedge A A).1 x (fun j : Fin 2 ↦ v (σ (Fin.natAdd 1 j)))) = 0
  simp only [hterm, ← Finset.smul_sum]
  rw [permThree_jacobi_sum (fun i ↦ A.1 x ![v i]), smul_zero, smul_zero]

end WithLie

section WithBilin

variable {E H M L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

/-- Wedge contraction `⟨φ ∧ ψ⟩_B ∈ Ω^{p+q}(M)` of `L`-valued smooth forms along an `ℝ`-bilinear
form `B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ`. -/
def bilinWedge {p q : ℕ} (B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (φ : SmoothForm I M L p) (ψ : SmoothForm I M L q) : SmoothForm I M ℝ (p + q) :=
  SmoothForm.wedgeWith (bilinFormCLM B) φ ψ

theorem bilinWedge_def {p q : ℕ} (B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (φ : SmoothForm I M L p) (ψ : SmoothForm I M L q) :
    bilinWedge B φ ψ = SmoothForm.wedgeWith (bilinFormCLM B) φ ψ := by rfl

@[simp]
theorem bilinWedge_zero_left {p q : ℕ} (B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (ψ : SmoothForm I M L q) :
    bilinWedge B (0 : SmoothForm I M L p) ψ = 0 := by
  simp [bilinWedge_def]

@[simp]
theorem bilinWedge_zero_right {p q : ℕ} (B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (φ : SmoothForm I M L p) :
    bilinWedge B φ (0 : SmoothForm I M L q) = 0 := by
  simp [bilinWedge_def]

theorem bilinWedge_add_left {p q : ℕ} (B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (φ₁ φ₂ : SmoothForm I M L p) (ψ : SmoothForm I M L q) :
    bilinWedge B (φ₁ + φ₂) ψ = bilinWedge B φ₁ ψ + bilinWedge B φ₂ ψ := by
  simp [bilinWedge_def]

theorem bilinWedge_add_right {p q : ℕ} (B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (φ : SmoothForm I M L p) (ψ₁ ψ₂ : SmoothForm I M L q) :
    bilinWedge B φ (ψ₁ + ψ₂) = bilinWedge B φ ψ₁ + bilinWedge B φ ψ₂ := by
  simp [bilinWedge_def]

theorem bilinWedge_sub_left {p q : ℕ} (B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (φ₁ φ₂ : SmoothForm I M L p) (ψ : SmoothForm I M L q) :
    bilinWedge B (φ₁ - φ₂) ψ = bilinWedge B φ₁ ψ - bilinWedge B φ₂ ψ := by
  simp [bilinWedge_def]

theorem bilinWedge_sub_right {p q : ℕ} (B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (φ : SmoothForm I M L p) (ψ₁ ψ₂ : SmoothForm I M L q) :
    bilinWedge B φ (ψ₁ - ψ₂) = bilinWedge B φ ψ₁ - bilinWedge B φ ψ₂ := by
  simp [bilinWedge_def]

theorem bilinWedge_smul_left {p q : ℕ} (B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (c : ℝ)
    (φ : SmoothForm I M L p) (ψ : SmoothForm I M L q) :
    bilinWedge B (c • φ) ψ = c • bilinWedge B φ ψ := by
  simp [bilinWedge_def]

theorem bilinWedge_smul_right {p q : ℕ} (B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (c : ℝ)
    (φ : SmoothForm I M L p) (ψ : SmoothForm I M L q) :
    bilinWedge B φ (c • ψ) = c • bilinWedge B φ ψ := by
  simp [bilinWedge_def]

/-- Symmetry `⟨φ ∧ ψ⟩_B = ⟨ψ ∧ φ⟩_B` for a symmetric bilinear form `B` when `φ` has degree `2` and
`ψ` has degree `1` (`2 + 1 = 1 + 2 = 3`). -/
theorem bilinWedge_comm_even_left {B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ} (hB : ∀ x y, B x y = B y x)
    (φ : SmoothForm I M L 2) (ψ : SmoothForm I M L 1) :
    bilinWedge B φ ψ = bilinWedge B ψ φ := by
  ext x v
  rw [bilinWedge_def, SmoothForm.wedgeWith_comm (bilinFormCLM B)
    (fun a b ↦ by simp [hB a b]) φ ψ x v]
  have hcast : v ∘ Fin.cast (Nat.add_comm 1 2) = v := rfl
  rw [hcast]
  norm_num [bilinWedge_def]

private lemma bilinWedge_comm_two_two {B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ} (hB : ∀ x y, B x y = B y x)
    (φ ψ : SmoothForm I M L 2) :
    bilinWedge B φ ψ = bilinWedge B ψ φ := by
  ext x v
  rw [bilinWedge_def, SmoothForm.wedgeWith_comm (bilinFormCLM B)
    (fun a b ↦ by simp [hB a b]) φ ψ x v]
  have hcast : v ∘ Fin.cast (Nat.add_comm 2 2) = v := rfl
  rw [hcast]
  norm_num [bilinWedge_def]

end WithBilin

end LieAndBilinWedge

/-! ### 2. Non-Abelian `1`-Form Connections and the First Bianchi Identity -/

section YangMillsAndBianchi

variable {E H M L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ⊤ M]
  [NormedLieRing L] [NormedLieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- Non-abelian Yang–Mills / Maurer–Cartan `2`-form curvature
`F(A) := dA + (1 / 2) [A ∧ A] ∈ Ω²(M, L)` of an `L`-valued `1`-form `A`. -/
def yangMillsCurvature (A : SmoothForm I M L 1) : SmoothForm I M L 2 :=
  mextDerivₗ I 1 A + (1 / 2 : ℝ) • lieWedge A A

theorem yangMillsCurvature_def (A : SmoothForm I M L 1) :
    yangMillsCurvature A = mextDerivₗ I 1 A + (1 / 2 : ℝ) • lieWedge A A := by rfl

@[simp]
theorem yangMillsCurvature_zero :
    yangMillsCurvature (0 : SmoothForm I M L 1) = 0 := by
  simp [yangMillsCurvature_def]

/-- Maurer–Cartan flatness condition `dA + (1 / 2) [A ∧ A] = 0` on `A ∈ Ω¹(M, L)`. -/
def IsFlatConnection (A : SmoothForm I M L 1) : Prop :=
  yangMillsCurvature A = 0

@[simp, grind =]
theorem isFlatConnection_iff (A : SmoothForm I M L 1) :
    IsFlatConnection A ↔ yangMillsCurvature A = 0 := Iff.rfl

/-- Covariant exterior derivative `D_A η := dη + (-1)^{p+1} [η ∧ A] ∈ Ω^{p+1}(M, L)` (equal to
`dη + [A ∧ η]` with degree `p + 1` preserved definitionally). -/
def covExtDeriv (A : SmoothForm I M L 1) (p : ℕ) (η : SmoothForm I M L p) :
    SmoothForm I M L (p + 1) :=
  mextDerivₗ I p η + (-1 : ℝ) ^ (p + 1) • lieWedge η A

theorem covExtDeriv_def (A : SmoothForm I M L 1) (p : ℕ) (η : SmoothForm I M L p) :
    covExtDeriv A p η = mextDerivₗ I p η + (-1 : ℝ) ^ (p + 1) • lieWedge η A := by rfl

/-- On `2`-forms `η ∈ Ω²(M, L)`, `covExtDeriv A 2 η = dη + [A ∧ η]`. -/
theorem covExtDeriv_two_eq (A : SmoothForm I M L 1) (η : SmoothForm I M L 2) :
    covExtDeriv A 2 η = mextDerivₗ I 2 η + lieWedge A η := by
  rw [covExtDeriv_def, lieWedge_two_one_eq_neg]
  have hp : (-1 : ℝ) ^ (2 + 1) = -1 := by norm_num
  rw [hp, neg_one_smul, neg_neg]

/-- Exterior derivative of `[A ∧ A]` for `A ∈ Ω¹(M, L)`: `d [A ∧ A] = -2 [A ∧ dA]`. -/
theorem mextDerivₗ_lieWedge_self_one (A : SmoothForm I M L 1) :
    mextDerivₗ I 2 (lieWedge A A) = (-2 : ℝ) • lieWedge A (mextDerivₗ I 1 A) := by
  change mextDerivₗ I (1 + 1) (SmoothForm.wedgeWith (lieBracketCLM L) A A) = _
  rw [SmoothForm.mextDerivₗ_wedgeWith]
  change lieWedge (mextDerivₗ I 1 A) A + (-1 : ℝ) ^ 1 • lieWedge A (mextDerivₗ I 1 A) = _
  rw [lieWedge_two_one_eq_neg, pow_one, neg_one_smul]
  calc
    -lieWedge A (mextDerivₗ I 1 A) + -lieWedge A (mextDerivₗ I 1 A)
      = (-1 : ℝ) • lieWedge A (mextDerivₗ I 1 A) + (-1 : ℝ) • lieWedge A (mextDerivₗ I 1 A) := by
        simp
    _ = (-2 : ℝ) • lieWedge A (mextDerivₗ I 1 A) := by
        rw [← add_smul]
        norm_num

/-- **First Bianchi Identity (`D_A F = 0`)**: for every smooth `L`-valued `1`-form `A`, the
covariant exterior derivative of its curvature `yangMillsCurvature A` vanishes identically. -/
theorem covExtDeriv_yangMillsCurvature (A : SmoothForm I M L 1) :
    covExtDeriv A 2 (yangMillsCurvature A) = 0 := by
  rw [covExtDeriv_two_eq]
  have hd2 : mextDerivₗ I 2 (mextDerivₗ I 1 A) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) A
  have hdF : mextDerivₗ I 2 (yangMillsCurvature A) = -lieWedge A (mextDerivₗ I 1 A) := by
    rw [yangMillsCurvature_def, map_add, hd2, zero_add, map_smul, mextDerivₗ_lieWedge_self_one,
      smul_smul]
    norm_num
  rw [hdF, yangMillsCurvature_def, lieWedge_add_right, lieWedge_smul_right, lieWedge_jacobi_one,
    smul_zero, add_zero, neg_add_cancel]

end YangMillsAndBianchi

/-! ### 3. Chern–Simons Three-Form and String `2`-Group Second Bianchi Identity -/

section ChernSimonsAndStringCurvature

variable {E H M L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ⊤ M]
  [NormedLieRing L] [NormedLieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- Non-abelian Chern–Simons `3`-form
`CS₃(A) := ⟨F(A) ∧ A⟩_k - (1 / 6) ⟨A ∧ [A ∧ A]⟩_k ∈ Ω³(M)` associated with a bilinear form `k`. -/
def chernSimonsThreeForm (k : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (A : SmoothForm I M L 1) :
    SmoothForm I M ℝ 3 :=
  bilinWedge k (yangMillsCurvature A) A - (1 / 6 : ℝ) • bilinWedge k A (lieWedge A A)

theorem chernSimonsThreeForm_def (k : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (A : SmoothForm I M L 1) :
    chernSimonsThreeForm k A =
      bilinWedge k (yangMillsCurvature A) A -
        (1 / 6 : ℝ) • bilinWedge k A (lieWedge A A) := by rfl

/-- String `2`-group / heterotic `3`-form curvature
`H := dB + (1 / 2) CS₃(A) = dB + (1 / 2) ⟨F ∧ A⟩_k - (1 / 12) ⟨A ∧ [A ∧ A]⟩_k`. -/
def stringCurvatureThreeForm (k : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (A : SmoothForm I M L 1) (B : SmoothForm I M ℝ 2) : SmoothForm I M ℝ 3 :=
  mextDerivₗ I 2 B + (1 / 2 : ℝ) • chernSimonsThreeForm k A

theorem stringCurvatureThreeForm_def (k : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (A : SmoothForm I M L 1) (B : SmoothForm I M ℝ 2) :
    stringCurvatureThreeForm k A B =
      mextDerivₗ I 2 B + (1 / 2 : ℝ) • chernSimonsThreeForm k A := by rfl

/-- Equivalent `(dA, A)` presentation
`CS₃(A) = ⟨dA ∧ A⟩_k + (1 / 3) ⟨A ∧ [A ∧ A]⟩_k` when `k` is symmetric. -/
theorem chernSimonsThreeForm_eq_mextDeriv
    {k : L →ₗ[ℝ] L →ₗ[ℝ] ℝ} (hsymm : ∀ x y, k x y = k y x) (A : SmoothForm I M L 1) :
    chernSimonsThreeForm k A =
      bilinWedge k (mextDerivₗ I 1 A) A + (1 / 3 : ℝ) • bilinWedge k A (lieWedge A A) := by
  rw [chernSimonsThreeForm_def, yangMillsCurvature_def, bilinWedge_add_left,
    bilinWedge_smul_left, bilinWedge_comm_even_left hsymm (lieWedge A A) A, sub_eq_add_neg,
    add_assoc]
  congr 1
  rw [← neg_smul, ← add_smul]
  norm_num

/-- On an abelian Lie algebra (`∀ x y, ⁅x, y⁆ = 0`), `stringCurvatureThreeForm` reduces to
`dB + (1 / 2) ⟨dA ∧ A⟩_k`. -/
theorem stringCurvatureThreeForm_of_abelian
    (k : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (hab : ∀ x y : L, ⁅x, y⁆ = 0)
    (A : SmoothForm I M L 1) (B : SmoothForm I M ℝ 2) :
    stringCurvatureThreeForm k A B =
      mextDerivₗ I 2 B + (1 / 2 : ℝ) • bilinWedge k (mextDerivₗ I 1 A) A := by
  have hclm : lieBracketCLM L = 0 := by ext x y; simp [hab]
  have hlw : lieWedge A A = 0 := by
    ext x v
    change (SmoothForm.wedgeWith (lieBracketCLM L) A A).1 x v = 0
    rw [hclm, SmoothForm.wedgeWith_apply]
    simp
  simp [stringCurvatureThreeForm_def, chernSimonsThreeForm_def, yangMillsCurvature_def, hlw]

private lemma ad_invariant_lieWedge_assoc
    {k : L →ₗ[ℝ] L →ₗ[ℝ] ℝ} (hk : DifferentialGraded.IsInvariantSymmBilinear k)
    (A : SmoothForm I M L 1) (η : SmoothForm I M L 2) :
    bilinWedge k A (lieWedge A η) = bilinWedge k η (lieWedge A A) := by
  have hcy := hk.cyclic_lie
  rcases (DifferentialGraded.isInvariantSymmBilinear_iff k).mp hk with ⟨hsymm, _, _⟩
  rw [← bilinWedge_comm_two_two hsymm (lieWedge A A) η]
  ext x v
  have hassoc := SmoothForm.wedgeWith_assoc_apply
    (μ₁₂ := lieBracketCLM L) (μ₁₂₃ := bilinFormCLM k)
    (μ₂₃ := lieBracketCLM L) (μ₁₂₃' := bilinFormCLM k)
    (fun a b c : L ↦ by
      simp only [bilinFormCLM_apply, lieBracketCLM_apply]
      rw [hcy a b c, hsymm ⁅b, c⁆ a])
    A A η x v
  have hcast : v ∘ Fin.cast (Nat.add_assoc 1 1 2).symm = v := rfl
  rw [hcast] at hassoc
  simpa [bilinWedge_def, lieWedge_def] using hassoc.symm

private lemma bilinWedge_lieWedge_self_four_eq_zero
    {k : L →ₗ[ℝ] L →ₗ[ℝ] ℝ} (hk : DifferentialGraded.IsInvariantSymmBilinear k)
    (A : SmoothForm I M L 1) :
    bilinWedge k (lieWedge A A) (lieWedge A A) = 0 := by
  have hcy := hk.cyclic_lie
  rcases (DifferentialGraded.isInvariantSymmBilinear_iff k).mp hk with ⟨hsymm, _, _⟩
  ext x v
  have hassoc := SmoothForm.wedgeWith_assoc_apply
    (μ₁₂ := lieBracketCLM L) (μ₁₂₃ := bilinFormCLM k)
    (μ₂₃ := lieBracketCLM L) (μ₁₂₃' := bilinFormCLM k)
    (fun a b c : L ↦ by
      simp only [bilinFormCLM_apply, lieBracketCLM_apply]
      rw [hcy a b c, hsymm ⁅b, c⁆ a])
    A A (lieWedge A A) x v
  have hcast : v ∘ Fin.cast (Nat.add_assoc 1 1 2).symm = v := rfl
  have hj0 : SmoothForm.wedgeWith (lieBracketCLM L) A (lieWedge A A) = 0 := by
    rw [← lieWedge_def]
    exact lieWedge_jacobi_one A
  rw [hcast, hj0, ← lieWedge_def, ← bilinWedge_def] at hassoc
  simpa using hassoc

/-- **Exterior derivative of the non-abelian Chern–Simons `3`-form**: for every invariant symmetric
bilinear form `k` on `L`, `d CS₃(A) = ⟨F(A) ∧ F(A)⟩_k`. -/
theorem mextDerivₗ_chernSimonsThreeForm
    {k : L →ₗ[ℝ] L →ₗ[ℝ] ℝ} (hk : DifferentialGraded.IsInvariantSymmBilinear k)
    (A : SmoothForm I M L 1) :
    mextDerivₗ I 3 (chernSimonsThreeForm k A) =
      bilinWedge k (yangMillsCurvature A) (yangMillsCurvature A) := by
  have hk' : DifferentialGraded.IsInvariantSymmBilinear k := hk
  rcases (DifferentialGraded.isInvariantSymmBilinear_iff k).mp hk with ⟨hsymm, _, _⟩
  rw [chernSimonsThreeForm_eq_mextDeriv hsymm A, map_add, map_smul]
  have hd2 : mextDerivₗ I 2 (mextDerivₗ I 1 A) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) A
  have hterm1 :
      mextDerivₗ I 3 (bilinWedge k (mextDerivₗ I 1 A) A) =
        bilinWedge k (mextDerivₗ I 1 A) (mextDerivₗ I 1 A) := by
    change mextDerivₗ I (2 + 1) (SmoothForm.wedgeWith (bilinFormCLM k) (mextDerivₗ I 1 A) A) = _
    rw [SmoothForm.mextDerivₗ_wedgeWith, hd2]
    change SmoothForm.wedgeWith (bilinFormCLM k) 0 A +
        (-1 : ℝ) ^ 2 • bilinWedge k (mextDerivₗ I 1 A) (mextDerivₗ I 1 A) = _
    have hp2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
    rw [hp2, one_smul]
    simp
  have hterm2 :
      mextDerivₗ I 3 (bilinWedge k A (lieWedge A A)) =
        (3 : ℝ) • bilinWedge k (mextDerivₗ I 1 A) (lieWedge A A) := by
    change mextDerivₗ I (1 + 2) (SmoothForm.wedgeWith (bilinFormCLM k) A (lieWedge A A)) = _
    rw [SmoothForm.mextDerivₗ_wedgeWith]
    change bilinWedge k (mextDerivₗ I 1 A) (lieWedge A A) +
        (-1 : ℝ) ^ 1 • bilinWedge k A (mextDerivₗ I 2 (lieWedge A A)) = _
    rw [mextDerivₗ_lieWedge_self_one, bilinWedge_smul_right,
      ad_invariant_lieWedge_assoc hk' A (mextDerivₗ I 1 A)]
    set X := bilinWedge k (mextDerivₗ I 1 A) (lieWedge A A)
    calc
      X + (-1 : ℝ) ^ 1 • ((-2 : ℝ) • X)
        = (1 : ℝ) • X + ((-1 : ℝ) * (-2 : ℝ)) • X := by rw [one_smul, pow_one, smul_smul]
      _ = (3 : ℝ) • X := by rw [← add_smul]; norm_num
  have hFF :
      bilinWedge k (yangMillsCurvature A) (yangMillsCurvature A) =
        bilinWedge k (mextDerivₗ I 1 A) (mextDerivₗ I 1 A) +
          bilinWedge k (mextDerivₗ I 1 A) (lieWedge A A) := by
    rw [yangMillsCurvature_def, bilinWedge_add_left, bilinWedge_add_right, bilinWedge_add_right,
      bilinWedge_smul_left, bilinWedge_smul_right, bilinWedge_smul_left, bilinWedge_smul_right,
      bilinWedge_lieWedge_self_four_eq_zero hk', smul_zero, smul_zero, add_zero,
      bilinWedge_comm_two_two hsymm (lieWedge A A) (mextDerivₗ I 1 A), add_assoc, ← add_smul]
    norm_num
  rw [hterm1, hterm2, smul_smul, hFF]
  norm_num

/-- **String `2`-Group / Green–Schwarz Second Bianchi Identity (`dH = (1 / 2) ⟨F ∧ F⟩_k`)**:
for every smooth `1`-form `A ∈ Ω¹(M, L)`, `2`-form `B ∈ Ω²(M)`, and invariant symmetric bilinear
form `k` on `L`, the exterior derivative of `stringCurvatureThreeForm k A B` equals
`(1 / 2) ⟨F(A) ∧ F(A)⟩_k`. -/
theorem mextDerivₗ_stringCurvatureThreeForm
    {k : L →ₗ[ℝ] L →ₗ[ℝ] ℝ} (hk : DifferentialGraded.IsInvariantSymmBilinear k)
    (A : SmoothForm I M L 1) (B : SmoothForm I M ℝ 2) :
    mextDerivₗ I 3 (stringCurvatureThreeForm k A B) =
      (1 / 2 : ℝ) • bilinWedge k (yangMillsCurvature A) (yangMillsCurvature A) := by
  have hdB : mextDerivₗ I 3 (mextDerivₗ I 2 B) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 2) B
  rw [stringCurvatureThreeForm_def, map_add, hdB, zero_add, map_smul,
    mextDerivₗ_chernSimonsThreeForm hk A]

end ChernSimonsAndStringCurvature

/-! ### 4. Twisted Even-Form Curvature Towers and Quadratic `7`-Form Bianchi Identities -/

section TwistedAndSevenFormCurvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Every real smooth `3`-form `H` on `M` satisfies `H ∧ H = 0` by odd graded skew-symmetry. -/
theorem wedge_self_threeForm_eq_zero [IsManifold I 1 M] (Hflux : SmoothForm I M ℝ 3) :
    SmoothForm.wedge Hflux Hflux = 0 := by
  ext x v
  have hcomm := SmoothForm.wedge_comm Hflux Hflux x v
  have hcast : v ∘ Fin.cast (Nat.add_comm 3 3) = v := rfl
  have hp : (-1 : ℝ) ^ (3 * 3) = -1 := by norm_num
  rw [hcast, hp, neg_one_smul] at hcomm
  change (SmoothForm.wedge Hflux Hflux).1 x v = 0
  linarith

section SmoothManifold

variable [IsManifold I ⊤ M]

/-- `H`-twisted even curvature step
`F_{2m+4} := d C_{2m+3} - C_{2m+1} ∧ H ∈ Ω^{2m+4}(M)` for odd-degree potentials `C_{2m+1}`,
`C_{2m+3}` and background `3`-form `H`. -/
def twistedEvenCurvature (Hflux : SmoothForm I M ℝ 3) {m : ℕ}
    (Cprev : SmoothForm I M ℝ (2 * m + 1)) (Cnext : SmoothForm I M ℝ (2 * m + 3)) :
    SmoothForm I M ℝ (2 * m + 4) :=
  mextDerivₗ I (2 * m + 3) Cnext - SmoothForm.wedge Cprev Hflux

theorem twistedEvenCurvature_def (Hflux : SmoothForm I M ℝ 3) {m : ℕ}
    (Cprev : SmoothForm I M ℝ (2 * m + 1)) (Cnext : SmoothForm I M ℝ (2 * m + 3)) :
    twistedEvenCurvature Hflux Cprev Cnext =
      mextDerivₗ I (2 * m + 3) Cnext - SmoothForm.wedge Cprev Hflux := by rfl

private lemma mextDerivₗ_wedge_odd_closed_threeForm {m : ℕ}
    {Hflux : SmoothForm I M ℝ 3} (hH : Hflux.IsClosed)
    (C : SmoothForm I M ℝ (2 * m + 1)) :
    mextDerivₗ I (2 * m + 4) (SmoothForm.wedge C Hflux) =
      SmoothForm.wedge (mextDerivₗ I (2 * m + 1) C) Hflux := by
  have hdH : mextDerivₗ I 3 Hflux = 0 :=
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero Hflux).mp hH
  change mextDerivₗ I ((2 * m + 1) + 3) (SmoothForm.wedge C Hflux) = _
  rw [SmoothForm.mextDerivₗ_wedge, hdH]
  change SmoothForm.wedge (mextDerivₗ I (2 * m + 1) C) Hflux +
      (-1 : ℝ) ^ (2 * m + 1) •
        LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
          (show (2 * m + 1) + (3 + 1) = (2 * m + 1) + 3 + 1 by omega)
          (SmoothForm.wedge C (0 : SmoothForm I M ℝ 4)) = _
  simp

private lemma wedge_assoc_three_three {p : ℕ} (η : SmoothForm I M ℝ p)
    (Hflux : SmoothForm I M ℝ 3) :
    SmoothForm.wedge (SmoothForm.wedge η Hflux) Hflux = 0 := by
  ext x v
  have hassoc := SmoothForm.wedge_assoc_apply η Hflux Hflux x v
  have hcast : v ∘ Fin.cast (Nat.add_assoc p 3 3).symm = v := rfl
  rw [hcast, wedge_self_threeForm_eq_zero Hflux] at hassoc
  simpa using hassoc

/-- **`H`-Twisted Even Curvature Bianchi Tower**: when `H` is closed (`dH = 0`),
1. at the base step (`F₂ = d C₁`, `F₄ = d C₃ - C₁ ∧ H`), `d F₂ = 0` and `d F₄ + F₂ ∧ H = 0`;
2. at every inductive step (`F_{2m+4} = d C_{2m+3} - C_{2m+1} ∧ H`,
   `F_{2m+6} = d C_{2m+5} - C_{2m+3} ∧ H`), `d F_{2m+6} + F_{2m+4} ∧ H = 0`. -/
theorem mextDerivₗ_twistedEvenCurvature
    {Hflux : SmoothForm I M ℝ 3} (hH : Hflux.IsClosed)
    (C₁ : SmoothForm I M ℝ 1) (C₃ : SmoothForm I M ℝ 3)
    {m : ℕ} (Cprev : SmoothForm I M ℝ (2 * m + 1))
    (Cmid : SmoothForm I M ℝ (2 * m + 3))
    (Cnext : SmoothForm I M ℝ (2 * m + 5)) :
    (mextDerivₗ I 1 C₁).IsClosed ∧
      mextDerivₗ I 4 (twistedEvenCurvature Hflux (m := 0) C₁ C₃) +
        SmoothForm.wedge (mextDerivₗ I 1 C₁) Hflux = 0 ∧
      mextDerivₗ I (2 * (m + 1) + 4) (twistedEvenCurvature Hflux (m := m + 1) Cmid Cnext) +
        SmoothForm.wedge (twistedEvenCurvature Hflux Cprev Cmid) Hflux = 0 := by
  refine ⟨SmoothForm.isClosed_mextDerivₗ C₁, ?_, ?_⟩
  · have hd2 : mextDerivₗ I 4 (mextDerivₗ I 3 C₃) = 0 :=
      LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 3) C₃
    rw [twistedEvenCurvature_def (m := 0), map_sub, hd2, zero_sub,
      mextDerivₗ_wedge_odd_closed_threeForm (m := 0) hH C₁, neg_add_cancel]
  · have hd2 : mextDerivₗ I (2 * (m + 1) + 4) (mextDerivₗ I (2 * (m + 1) + 3) Cnext) = 0 :=
      LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I (2 * (m + 1) + 3)) Cnext
    have hsub_wedge :
        SmoothForm.wedge (twistedEvenCurvature Hflux Cprev Cmid) Hflux =
          SmoothForm.wedge (mextDerivₗ I (2 * m + 3) Cmid) Hflux := by
      rw [twistedEvenCurvature_def, map_sub, LinearMap.sub_apply,
        wedge_assoc_three_three Cprev Hflux, sub_zero]
    rw [twistedEvenCurvature_def (m := m + 1), map_sub, hd2, zero_sub,
      mextDerivₗ_wedge_odd_closed_threeForm (m := m + 1) hH Cmid, hsub_wedge]
    exact neg_add_cancel _

/-- Quadratic `7`-form curvature `G₇ := d C₆ + C₃ ∧ d C₃ ∈ Ω⁷(M)` paired with `G₄ := d C₃ ∈ Ω⁴(M)`
for a `3`-form potential `C₃` and `6`-form potential `C₆`. -/
def quadraticSevenCurvature (C₃ : SmoothForm I M ℝ 3) (C₆ : SmoothForm I M ℝ 6) :
    SmoothForm I M ℝ 7 :=
  mextDerivₗ I 6 C₆ + SmoothForm.wedge C₃ (mextDerivₗ I 3 C₃)

theorem quadraticSevenCurvature_def (C₃ : SmoothForm I M ℝ 3) (C₆ : SmoothForm I M ℝ 6) :
    quadraticSevenCurvature C₃ C₆ =
      mextDerivₗ I 6 C₆ + SmoothForm.wedge C₃ (mextDerivₗ I 3 C₃) := by rfl

/-- **Quadratic `4`-Form / `7`-Form Bianchi Identities (`d G₄ = 0` and `d G₇ = G₄ ∧ G₄`)**:
for any smooth potentials `C₃ ∈ Ω³(M)` and `C₆ ∈ Ω⁶(M)` with `G₄ := d C₃` and
`G₇ := quadraticSevenCurvature C₃ C₆`, `G₄` is closed and `d G₇ = G₄ ∧ G₄`. -/
theorem mextDerivₗ_quadraticSevenCurvature (C₃ : SmoothForm I M ℝ 3) (C₆ : SmoothForm I M ℝ 6) :
    (mextDerivₗ I 3 C₃).IsClosed ∧
      mextDerivₗ I 7 (quadraticSevenCurvature C₃ C₆) =
        SmoothForm.wedge (mextDerivₗ I 3 C₃) (mextDerivₗ I 3 C₃) := by
  refine ⟨SmoothForm.isClosed_mextDerivₗ C₃, ?_⟩
  have hdC₆ : mextDerivₗ I 7 (mextDerivₗ I 6 C₆) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 6) C₆
  have hdG₄ : mextDerivₗ I 4 (mextDerivₗ I 3 C₃) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 3) C₃
  rw [quadraticSevenCurvature_def, map_add, hdC₆, zero_add]
  change mextDerivₗ I (3 + 4) (SmoothForm.wedge C₃ (mextDerivₗ I 3 C₃)) = _
  rw [SmoothForm.mextDerivₗ_wedge, hdG₄]
  change SmoothForm.wedge (mextDerivₗ I 3 C₃) (mextDerivₗ I 3 C₃) +
      (-1 : ℝ) ^ 3 • SmoothForm.wedge C₃ (0 : SmoothForm I M ℝ 5) = _
  simp

end SmoothManifold

end TwistedAndSevenFormCurvature

end HigherGauge
