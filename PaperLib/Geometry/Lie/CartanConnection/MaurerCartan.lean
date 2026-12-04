module

public import PaperLib.Geometry.Lie.CartanConnection.Bianchi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.ODE.Frobenius
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.DifferentialForm.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Maurer–Cartan Pure-Gauge Connections, Gauge Covariance, and Local Frobenius Integrability

On a smooth manifold `M` modeled on a real normed space `E` via `I`, this module develops:
1. **Smooth matrix/vector `0`-forms & pure-gauge connections**: `ofMatrixFun`, `ofVectorFun`,
   `evalZeroMatrix`, `oneZeroForm`, `oneMatrixForm`, `IsOrthogonalMatrixForm`, `matDiff`,
   `vecDiff`, `pureGaugeConn`, and `pureGaugeCoframe`.
2. **Maurer–Cartan identities & gauge covariance**: degree-`0` Leibniz rules,
   `matDiff_eq_matWedge_pureGaugeConn`, `isSkewForm_pureGaugeConn`,
   `curvature_pureGaugeConn_eq_zero`, `torsion_of_matDiff_eq`, `torsion_pureGaugeFrame`,
   `torsion_gaugeTransform`, and `curvature_gaugeTransform`.
3. **Local Frobenius & Poincaré integrability**: `exists_eventually_pureGauge_of_isFlat`
   (`Ω = 0` gives `ω = Hᵀ dH` locally) and `exists_eventually_pureGaugeCoframe_of_isCompatible`
   (`T = 0, Ω = 0` gives `e = Hᵀ dφ`, `ω = Hᵀ dH` locally).
4. **Non-trivial `SO(2)` & `SO(3)` witnesses**: `so2RotationForm` (`pureGaugeConn = J₂(-dθ)`) and
   non-abelian `so3EulerRotationForm`.

## References
- R. W. Sharpe, *Differential Geometry: Cartan's Generalization of Klein's Erlangen Program*,
  Springer-Verlag, New York (2000).
- A. Čap and J. Slovák, *Parabolic Geometries I*, American Mathematical Society (2009),
  doi:10.1090/surv/154.
- S. Kobayashi, *Transformation Groups in Differential Geometry*, Springer-Verlag, Berlin (1972),
  doi:10.1007/978-3-642-61981-6.
-/

public section

open Filter Set TauCeti
open scoped Manifold Matrix Topology

namespace PaperLib.CartanConnection

/-! ### Degree-zero matrix/vector `SmoothForm` calculus and pure-gauge connections -/

section ZeroFormHelpers
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {ι κ ν ρ : Type*}

private lemma cast_self_eq {n : ℕ} (h : n = n) (φ : SmoothForm I M ℝ n) :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h φ = φ := by
  rw [Subsingleton.elim h rfl]; rfl
private lemma sum_smoothForm_apply {γ : Type*} {n : ℕ} (s : Finset γ)
    (φ : γ → SmoothForm I M ℝ n) (x : M) (v : Fin n → TangentSpace I x) :
    (∑ c ∈ s, φ c).1 x v = ∑ c ∈ s, (φ c).1 x v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
      SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply, ih]
private lemma ofFunction_eval (f : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) (x : M) (v : Fin 0 → TangentSpace I x) :
    (SmoothForm.ofFunction f).1 x v = f x := by
  rw [Subsingleton.elim v 0]; exact congr_fun (SmoothForm.ofFunction_apply_zero f) x

/-- Pointwise evaluation of a `0`-form wedged on the left with a `k`-form. -/
theorem wedge_zero_left_apply {k : ℕ} (f : SmoothForm I M ℝ 0) (φ : SmoothForm I M ℝ k)
    (x : M) (v : Fin (0 + k) → TangentSpace I x) :
    (SmoothForm.wedge f φ).1 x v = f.1 x 0 * φ.1 x (v ∘ Fin.cast (Nat.add_comm k 0)) := by
  rw [wedge_comm_cast f φ, zero_mul, pow_zero, one_smul, SmoothForm.cast_apply,
    SmoothForm.wedge_apply_zero_right, mul_comm]
@[grind =] theorem wedge_zero_zero_apply (f g : SmoothForm I M ℝ 0) (x : M)
    (v : Fin 0 → TangentSpace I x) : (SmoothForm.wedge f g).1 x v = f.1 x 0 * g.1 x 0 := by
  rw [SmoothForm.wedge_apply_zero_right, Subsingleton.elim v 0]
@[grind =] theorem wedge_zero_one_apply (f : SmoothForm I M ℝ 0) (α : SmoothForm I M ℝ 1)
    (x : M) (v : Fin 1 → TangentSpace I x) : (SmoothForm.wedge f α).1 x v = f.1 x 0 * α.1 x v := by
  simpa using wedge_zero_left_apply f α x v
@[grind =] theorem wedge_zero_two_apply (f : SmoothForm I M ℝ 0) (β : SmoothForm I M ℝ 2)
    (x : M) (v : Fin 2 → TangentSpace I x) : (SmoothForm.wedge f β).1 x v = f.1 x 0 * β.1 x v := by
  simpa using wedge_zero_left_apply f β x v

/-- The constant `1` real smooth `0`-form on `M`. -/
noncomputable def oneZeroForm : SmoothForm I M ℝ 0 :=
  SmoothForm.ofFunction ⟨fun _ ↦ (1 : ℝ), contMDiff_const⟩
theorem oneZeroForm_def : (oneZeroForm : SmoothForm I M ℝ 0) =
    SmoothForm.ofFunction ⟨fun _ ↦ (1 : ℝ), contMDiff_const⟩ := by rfl
@[grind =] theorem oneZeroForm_apply_zero (x : M) :
    (oneZeroForm (I := I) (M := M)).1 x 0 = 1 := ofFunction_eval _ x 0
@[simp, grind =] theorem wedge_oneZeroForm_right {k : ℕ} (φ : SmoothForm I M ℝ k) :
    SmoothForm.wedge φ oneZeroForm = φ := SmoothBundleForm.ext fun x _ ↦ by
  rw [SmoothForm.wedge_apply_zero_right, oneZeroForm_apply_zero, mul_one]
@[simp, grind =] theorem wedge_oneZeroForm_left_zero (f : SmoothForm I M ℝ 0) :
    SmoothForm.wedge oneZeroForm f = f := SmoothBundleForm.ext fun x v ↦ by
  rw [wedge_zero_zero_apply, oneZeroForm_apply_zero, one_mul,
    Subsingleton.elim (α := Fin 0 → TangentSpace I x) v 0]
@[simp, grind =] theorem wedge_oneZeroForm_left_one (α : SmoothForm I M ℝ 1) :
    SmoothForm.wedge oneZeroForm α = α := SmoothBundleForm.ext fun x _ ↦ by
  rw [wedge_zero_one_apply, oneZeroForm_apply_zero, one_mul]
@[simp, grind =] theorem wedge_oneZeroForm_left_two (β : SmoothForm I M ℝ 2) :
    SmoothForm.wedge oneZeroForm β = β := SmoothBundleForm.ext fun x _ ↦ by
  rw [wedge_zero_two_apply, oneZeroForm_apply_zero, one_mul]

/-- Lift a smooth matrix-valued map `H : M → Matrix ι κ ℝ` to a matrix of smooth `0`-forms. -/
noncomputable def ofMatrixFun (H : M → Matrix ι κ ℝ)
    (hH : ∀ i j, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ H x i j)) :
    Matrix ι κ (SmoothForm I M ℝ 0) :=
  Matrix.of fun i j ↦ SmoothForm.ofFunction ⟨fun x ↦ H x i j, hH i j⟩
theorem ofMatrixFun_def (H : M → Matrix ι κ ℝ)
    (hH : ∀ i j, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ H x i j)) : ofMatrixFun H hH =
      Matrix.of fun i j ↦ SmoothForm.ofFunction ⟨fun x ↦ H x i j, hH i j⟩ := by rfl
@[simp, grind =] theorem ofMatrixFun_apply (H : M → Matrix ι κ ℝ)
    (hH : ∀ i j, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ H x i j)) (i : ι) (j : κ) :
    ofMatrixFun H hH i j = SmoothForm.ofFunction ⟨fun x ↦ H x i j, hH i j⟩ := by rfl

/-- Lift a smooth vector-valued map `φ : M → ι → ℝ` to a vector of smooth `0`-forms. -/
noncomputable def ofVectorFun (φ : M → ι → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ φ x i)) : ι → SmoothForm I M ℝ 0 :=
  fun i ↦ SmoothForm.ofFunction ⟨fun x ↦ φ x i, hφ i⟩
theorem ofVectorFun_def (φ : M → ι → ℝ) (hφ : ∀ i, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ φ x i)) :
    ofVectorFun φ hφ = fun i ↦ SmoothForm.ofFunction ⟨fun x ↦ φ x i, hφ i⟩ := by rfl
@[simp, grind =] theorem ofVectorFun_apply (φ : M → ι → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ φ x i)) (i : ι) :
    ofVectorFun φ hφ i = SmoothForm.ofFunction ⟨fun x ↦ φ x i, hφ i⟩ := by rfl

/-- Pointwise evaluation of a matrix of smooth `0`-forms as a real matrix at `x : M`. -/
noncomputable def evalZeroMatrix (H : Matrix ι κ (SmoothForm I M ℝ 0)) (x : M) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ (H i j).1 x 0
theorem evalZeroMatrix_def (H : Matrix ι κ (SmoothForm I M ℝ 0)) (x : M) :
    evalZeroMatrix H x = Matrix.of fun i j ↦ (H i j).1 x 0 := by rfl
@[simp, grind =] theorem evalZeroMatrix_apply (H : Matrix ι κ (SmoothForm I M ℝ 0)) (x : M)
    (i : ι) (j : κ) : evalZeroMatrix H x i j = (H i j).1 x 0 := by rfl
@[simp, grind =] theorem evalZeroMatrix_ofMatrixFun (H : M → Matrix ι κ ℝ)
    (hH : ∀ i j, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ H x i j)) (x : M) :
    evalZeroMatrix (ofMatrixFun H hH) x = H x :=
  Matrix.ext fun i j ↦ ofFunction_eval ⟨fun y ↦ H y i j, hH i j⟩ x 0
@[simp, grind =] theorem evalZeroMatrix_zero (x : M) :
    evalZeroMatrix (0 : Matrix ι κ (SmoothForm I M ℝ 0)) x = 0 := Matrix.ext fun _ _ ↦ by simp
@[simp, grind =] theorem evalZeroMatrix_add (A B : Matrix ι κ (SmoothForm I M ℝ 0)) (x : M) :
    evalZeroMatrix (A + B) x = evalZeroMatrix A x + evalZeroMatrix B x := by ext; simp
@[simp, grind =] theorem evalZeroMatrix_neg (A : Matrix ι κ (SmoothForm I M ℝ 0)) (x : M) :
    evalZeroMatrix (-A) x = -evalZeroMatrix A x := Matrix.ext fun _ _ ↦ by simp
@[simp, grind =] theorem evalZeroMatrix_sub (A B : Matrix ι κ (SmoothForm I M ℝ 0)) (x : M) :
    evalZeroMatrix (A - B) x = evalZeroMatrix A x - evalZeroMatrix B x := by ext; simp
@[simp, grind =] theorem evalZeroMatrix_smul (c : ℝ) (A : Matrix ι κ (SmoothForm I M ℝ 0))
    (x : M) : evalZeroMatrix (c • A) x = c • evalZeroMatrix A x := Matrix.ext fun _ _ ↦ by simp
@[simp, grind =] theorem evalZeroMatrix_transpose (A : Matrix ι κ (SmoothForm I M ℝ 0))
    (x : M) : evalZeroMatrix Aᵀ x = (evalZeroMatrix A x)ᵀ := Matrix.ext fun _ _ ↦ by simp
@[simp, grind =] theorem evalZeroMatrix_matWedge [Fintype κ]
    (A : Matrix ι κ (SmoothForm I M ℝ 0)) (B : Matrix κ ν (SmoothForm I M ℝ 0)) (x : M) :
    evalZeroMatrix (matWedge A B) x = evalZeroMatrix A x * evalZeroMatrix B x :=
  Matrix.ext fun _ _ ↦ by
    rw [evalZeroMatrix_apply, matWedge_apply, sum_smoothForm_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ wedge_zero_zero_apply _ _ x 0

/-- Identity matrix of smooth `0`-forms (`oneZeroForm` on the diagonal). -/
noncomputable def oneMatrixForm [DecidableEq ι] : Matrix ι ι (SmoothForm I M ℝ 0) :=
  Matrix.diagonal fun _ ↦ oneZeroForm
theorem oneMatrixForm_def [DecidableEq ι] : (oneMatrixForm : Matrix ι ι (SmoothForm I M ℝ 0)) =
    Matrix.diagonal fun _ ↦ oneZeroForm := by rfl
@[simp, grind =] theorem oneMatrixForm_apply_same [DecidableEq ι] (i : ι) :
    (oneMatrixForm (I := I) (M := M) (ι := ι)) i i = oneZeroForm := by simp [oneMatrixForm_def]
@[simp, grind =] theorem oneMatrixForm_apply_ne [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    (oneMatrixForm (I := I) (M := M) (ι := ι)) i j = 0 := by simp [oneMatrixForm_def, h]
@[simp, grind =] theorem oneMatrixForm_transpose [DecidableEq ι] :
    (oneMatrixForm (I := I) (M := M) (ι := ι))ᵀ = oneMatrixForm := by
  rw [oneMatrixForm_def, Matrix.diagonal_transpose]
@[simp, grind =] theorem evalZeroMatrix_oneMatrixForm [DecidableEq ι] (x : M) :
    evalZeroMatrix (oneMatrixForm (I := I) (M := M) (ι := ι)) x = 1 := Matrix.ext fun i j ↦ by
  rw [evalZeroMatrix_apply]; by_cases h : i = j
  · subst h; rw [oneMatrixForm_apply_same, oneZeroForm_apply_zero, Matrix.one_apply_eq]
  · rw [oneMatrixForm_apply_ne h, Matrix.one_apply_ne h]; rfl
theorem eq_iff_evalZeroMatrix_eq {A B : Matrix ι κ (SmoothForm I M ℝ 0)} :
    A = B ↔ ∀ x : M, evalZeroMatrix A x = evalZeroMatrix B x :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ Matrix.ext fun i j ↦ SmoothBundleForm.ext fun x v ↦ by
    rw [Subsingleton.elim v 0]; exact congr_arg (fun N : Matrix ι κ ℝ ↦ N i j) (h x)⟩

private lemma sum_oneMatrixForm_left [Fintype ι] [DecidableEq ι] {k : ℕ}
    (f : ι → SmoothForm I M ℝ k) (i : ι) {φ : SmoothForm I M ℝ (0 + k)}
    (hf : SmoothForm.wedge oneZeroForm (f i) = φ) :
    ∑ r, SmoothForm.wedge (oneMatrixForm (I := I) (M := M) (ι := ι) i r) (f r) = φ := by
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by rw [oneMatrixForm_apply_ne h.symm,
    LinearMap.map_zero₂]) (fun h ↦ absurd (Finset.mem_univ i) h), oneMatrixForm_apply_same, hf]

@[simp, grind =] theorem matWedge_oneMatrixForm_right [Fintype κ] [DecidableEq κ] {k : ℕ}
    (A : Matrix ι κ (SmoothForm I M ℝ k)) : matWedge A oneMatrixForm = A := Matrix.ext fun i j ↦
  by rw [matWedge_apply, Finset.sum_eq_single j (fun _ _ h ↦ by rw [oneMatrixForm_apply_ne h,
    map_zero]) (fun h ↦ absurd (Finset.mem_univ j) h), oneMatrixForm_apply_same,
    wedge_oneZeroForm_right]

section
variable [Fintype ι] [DecidableEq ι]
@[simp, grind =] theorem matWedge_oneMatrixForm_left_zero
    (A : Matrix ι κ (SmoothForm I M ℝ 0)) : matWedge oneMatrixForm A = A :=
  Matrix.ext fun i _ ↦ by rw [matWedge_apply]; exact sum_oneMatrixForm_left _ i (by simp)
@[simp, grind =] theorem matWedge_oneMatrixForm_left_one
    (A : Matrix ι κ (SmoothForm I M ℝ 1)) : matWedge oneMatrixForm A = A :=
  Matrix.ext fun i _ ↦ by rw [matWedge_apply]; exact sum_oneMatrixForm_left _ i (by simp)
@[simp, grind =] theorem matWedge_oneMatrixForm_left_two
    (A : Matrix ι κ (SmoothForm I M ℝ 2)) : matWedge oneMatrixForm A = A :=
  Matrix.ext fun i _ ↦ by rw [matWedge_apply]; exact sum_oneMatrixForm_left _ i (by simp)
@[simp, grind =] theorem matVecWedge_oneMatrixForm_zero (φ : ι → SmoothForm I M ℝ 0) :
    matVecWedge oneMatrixForm φ = φ :=
  funext fun i ↦ by rw [matVecWedge_apply]; exact sum_oneMatrixForm_left φ i (by simp)
@[simp, grind =] theorem matVecWedge_oneMatrixForm_one (e : ι → SmoothForm I M ℝ 1) :
    matVecWedge oneMatrixForm e = e :=
  funext fun i ↦ by rw [matVecWedge_apply]; exact sum_oneMatrixForm_left e i (by simp)
@[simp, grind =] theorem matVecWedge_oneMatrixForm_two (T : ι → SmoothForm I M ℝ 2) :
    matVecWedge oneMatrixForm T = T :=
  funext fun i ↦ by rw [matVecWedge_apply]; exact sum_oneMatrixForm_left T i (by simp)

/-- Pointwise orthogonality (`O(ι)`-valuedness) for a matrix of smooth `0`-forms. -/
def IsOrthogonalMatrixForm (H : Matrix ι ι (SmoothForm I M ℝ 0)) : Prop :=
  ∀ x : M, evalZeroMatrix H x ∈ Matrix.orthogonalGroup ι ℝ
theorem isOrthogonalMatrixForm_iff {H : Matrix ι ι (SmoothForm I M ℝ 0)} :
    IsOrthogonalMatrixForm H ↔ ∀ x : M, evalZeroMatrix H x ∈ Matrix.orthogonalGroup ι ℝ := Iff.rfl
theorem isOrthogonalMatrixForm_iff_mul_transpose {H : Matrix ι ι (SmoothForm I M ℝ 0)} :
    IsOrthogonalMatrixForm H ↔ ∀ x : M, evalZeroMatrix H x * (evalZeroMatrix H x)ᵀ = 1 :=
  forall_congr' fun _ ↦ Matrix.mem_orthogonalGroup_iff ι ℝ
theorem isOrthogonalMatrixForm_iff_transpose_mul {H : Matrix ι ι (SmoothForm I M ℝ 0)} :
    IsOrthogonalMatrixForm H ↔ ∀ x : M, (evalZeroMatrix H x)ᵀ * evalZeroMatrix H x = 1 :=
  forall_congr' fun _ ↦ Matrix.mem_orthogonalGroup_iff' ι ℝ
theorem isOrthogonalMatrixForm_iff_matWedge_mul_transpose {H : Matrix ι ι (SmoothForm I M ℝ 0)} :
    IsOrthogonalMatrixForm H ↔ matWedge H Hᵀ = oneMatrixForm := by
  rw [isOrthogonalMatrixForm_iff_mul_transpose, eq_iff_evalZeroMatrix_eq]; simp
theorem isOrthogonalMatrixForm_iff_matWedge_transpose_mul {H : Matrix ι ι (SmoothForm I M ℝ 0)} :
    IsOrthogonalMatrixForm H ↔ matWedge Hᵀ H = oneMatrixForm := by
  rw [isOrthogonalMatrixForm_iff_transpose_mul, eq_iff_evalZeroMatrix_eq]; simp
theorem IsOrthogonalMatrixForm.matWedge_mul_transpose {H : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hH : IsOrthogonalMatrixForm H) : matWedge H Hᵀ = oneMatrixForm :=
  isOrthogonalMatrixForm_iff_matWedge_mul_transpose.mp hH
theorem IsOrthogonalMatrixForm.matWedge_transpose_mul {H : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hH : IsOrthogonalMatrixForm H) : matWedge Hᵀ H = oneMatrixForm :=
  isOrthogonalMatrixForm_iff_matWedge_transpose_mul.mp hH
@[simp] theorem isOrthogonalMatrixForm_oneMatrixForm :
    IsOrthogonalMatrixForm (oneMatrixForm (I := I) (M := M) (ι := ι)) := by
  rw [isOrthogonalMatrixForm_iff_matWedge_transpose_mul, oneMatrixForm_transpose,
    matWedge_oneMatrixForm_right]
theorem IsOrthogonalMatrixForm.transpose {H : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hH : IsOrthogonalMatrixForm H) : IsOrthogonalMatrixForm Hᵀ := fun x ↦ by
  rw [evalZeroMatrix_transpose]; exact Matrix.transpose_mem_unitaryGroup_iff.mpr (hH x)
theorem IsOrthogonalMatrixForm.matWedge {A B : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hA : IsOrthogonalMatrixForm A) (hB : IsOrthogonalMatrixForm B) :
    IsOrthogonalMatrixForm (matWedge A B) := fun x ↦ by
  rw [evalZeroMatrix_matWedge]; exact Submonoid.mul_mem _ (hA x) (hB x)
theorem IsOrthogonalMatrixForm.ofMatrixFun {H : M → Matrix ι ι ℝ}
    (hH : ∀ i j, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ H x i j))
    (horth : ∀ x : M, H x ∈ Matrix.orthogonalGroup ι ℝ) :
    IsOrthogonalMatrixForm (ofMatrixFun H hH) := fun x ↦ by
  rw [evalZeroMatrix_ofMatrixFun]; exact horth x
end
end ZeroFormHelpers

section PureGaugeDefs
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {ι κ : Type*} {k : ℕ}

/-- Entrywise exterior derivative of a matrix of smooth differential `k`-forms. -/
noncomputable def matDiff (A : Matrix ι κ (SmoothForm I M ℝ k)) :
    Matrix ι κ (SmoothForm I M ℝ (k + 1)) := Matrix.of fun i j ↦ mextDerivₗ I k (A i j)
theorem matDiff_def (A : Matrix ι κ (SmoothForm I M ℝ k)) :
    matDiff A = Matrix.of fun i j ↦ mextDerivₗ I k (A i j) := by rfl
theorem matDiff_eq_map (A : Matrix ι κ (SmoothForm I M ℝ k)) :
    matDiff A = A.map (mextDerivₗ I k) := by rfl
@[simp, grind =] theorem matDiff_apply (A : Matrix ι κ (SmoothForm I M ℝ k)) (i : ι) (j : κ) :
    matDiff A i j = mextDerivₗ I k (A i j) := by rfl
@[simp, grind =] theorem matDiff_zero :
    matDiff (0 : Matrix ι κ (SmoothForm I M ℝ k)) = 0 := Matrix.ext fun _ _ ↦ by simp
@[simp, grind =] theorem matDiff_add (A B : Matrix ι κ (SmoothForm I M ℝ k)) :
    matDiff (A + B) = matDiff A + matDiff B := Matrix.ext fun _ _ ↦ by simp
@[simp, grind =] theorem matDiff_neg (A : Matrix ι κ (SmoothForm I M ℝ k)) :
    matDiff (-A) = -matDiff A := Matrix.ext fun _ _ ↦ by simp
@[simp, grind =] theorem matDiff_sub (A B : Matrix ι κ (SmoothForm I M ℝ k)) :
    matDiff (A - B) = matDiff A - matDiff B := Matrix.ext fun _ _ ↦ by simp
@[simp, grind =] theorem matDiff_smul (c : ℝ) (A : Matrix ι κ (SmoothForm I M ℝ k)) :
    matDiff (c • A) = c • matDiff A := Matrix.ext fun _ _ ↦ by simp
@[simp, grind =] theorem matDiff_transpose (A : Matrix ι κ (SmoothForm I M ℝ k)) :
    matDiff Aᵀ = (matDiff A)ᵀ := Matrix.ext fun _ _ ↦ by simp
@[simp, grind =] theorem matDiff_matDiff (A : Matrix ι κ (SmoothForm I M ℝ k)) :
    matDiff (matDiff A) = 0 :=
  Matrix.ext fun i j ↦ LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I k) (A i j)
@[simp, grind =] theorem matDiff_oneMatrixForm [DecidableEq ι] :
    matDiff (oneMatrixForm (I := I) (M := M) (ι := ι)) = 0 := Matrix.ext fun i j ↦ by
  by_cases h : i = j
  · subst h; refine SmoothBundleForm.ext fun x v ↦ ?_
    rw [matDiff_apply, oneMatrixForm_apply_same, show v = ![v 0] from funext fun r ↦ by
      fin_cases r; rfl, mextDerivₗ_zero_apply, show (fun y : M ↦ (oneZeroForm (I := I)
        (M := M)).1 y 0) = fun _ ↦ (1 : ℝ) from funext oneZeroForm_apply_zero,
      DFunLike.congr_fun (mvfderiv_const (I := I) (x := x) 1)]; rfl
  · simp [h]

/-- Componentwise exterior derivative of a vector of smooth differential `k`-forms. -/
noncomputable def vecDiff (φ : ι → SmoothForm I M ℝ k) : ι → SmoothForm I M ℝ (k + 1) :=
  fun i ↦ mextDerivₗ I k (φ i)
theorem vecDiff_def (φ : ι → SmoothForm I M ℝ k) :
    vecDiff φ = fun i ↦ mextDerivₗ I k (φ i) := by rfl
@[simp, grind =] theorem vecDiff_apply (φ : ι → SmoothForm I M ℝ k) (i : ι) :
    vecDiff φ i = mextDerivₗ I k (φ i) := by rfl
@[simp, grind =] theorem vecDiff_zero :
    vecDiff (0 : ι → SmoothForm I M ℝ k) = 0 := funext fun _ ↦ by simp
@[simp, grind =] theorem vecDiff_add (φ ψ : ι → SmoothForm I M ℝ k) :
    vecDiff (φ + ψ) = vecDiff φ + vecDiff ψ := funext fun _ ↦ by simp
@[simp, grind =] theorem vecDiff_neg (φ : ι → SmoothForm I M ℝ k) :
    vecDiff (-φ) = -vecDiff φ := funext fun _ ↦ by simp
@[simp, grind =] theorem vecDiff_sub (φ ψ : ι → SmoothForm I M ℝ k) :
    vecDiff (φ - ψ) = vecDiff φ - vecDiff ψ := funext fun _ ↦ by simp
@[simp, grind =] theorem vecDiff_smul (c : ℝ) (φ : ι → SmoothForm I M ℝ k) :
    vecDiff (c • φ) = c • vecDiff φ := funext fun _ ↦ by simp
@[simp, grind =] theorem vecDiff_vecDiff (φ : ι → SmoothForm I M ℝ k) : vecDiff (vecDiff φ) = 0 :=
  funext fun i ↦ LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I k) (φ i)
theorem vecDiff_eq_extCovDeriv_zero [Fintype ι] (α : ι → SmoothForm I M ℝ k) :
    vecDiff α = extCovDeriv (0 : Matrix ι ι (SmoothForm I M ℝ 1)) α :=
  (extCovDeriv_zero_conn α).symm

section
variable [Fintype ι]
/-- Pure-gauge Maurer–Cartan connection `ω_H = Hᵀ ∧ₘ dH` generated by a matrix `0`-form `H`. -/
noncomputable def pureGaugeConn (H : Matrix ι ι (SmoothForm I M ℝ 0)) :
    Matrix ι ι (SmoothForm I M ℝ 1) := matWedge Hᵀ (matDiff H)
theorem pureGaugeConn_def (H : Matrix ι ι (SmoothForm I M ℝ 0)) :
    pureGaugeConn H = matWedge Hᵀ (matDiff H) := by rfl
@[simp, grind =] theorem pureGaugeConn_apply (H : Matrix ι ι (SmoothForm I M ℝ 0)) (i j : ι) :
    pureGaugeConn H i j = ∑ k, SmoothForm.wedge (H k i) (mextDerivₗ I 0 (H k j)) := by
  simp [pureGaugeConn_def]
@[simp, grind =] theorem pureGaugeConn_oneMatrixForm [DecidableEq ι] :
    pureGaugeConn (oneMatrixForm (I := I) (M := M) (ι := ι)) = 0 := by
  rw [pureGaugeConn_def, matDiff_oneMatrixForm, matWedge_zero_right]

/-- Pure-gauge moving coframe `e_{H, φ} = Hᵀ ∧ᵥ dφ` generated by `H` and `φ`. -/
noncomputable def pureGaugeCoframe (H : Matrix ι ι (SmoothForm I M ℝ 0))
    (φ : ι → SmoothForm I M ℝ 0) : ι → SmoothForm I M ℝ 1 := matVecWedge Hᵀ (vecDiff φ)
theorem pureGaugeCoframe_def (H : Matrix ι ι (SmoothForm I M ℝ 0))
    (φ : ι → SmoothForm I M ℝ 0) : pureGaugeCoframe H φ = matVecWedge Hᵀ (vecDiff φ) := by rfl
@[simp, grind =] theorem pureGaugeCoframe_apply (H : Matrix ι ι (SmoothForm I M ℝ 0))
    (φ : ι → SmoothForm I M ℝ 0) (i : ι) :
    pureGaugeCoframe H φ i = ∑ k, SmoothForm.wedge (H k i) (mextDerivₗ I 0 (φ k)) := by
  simp [pureGaugeCoframe_def]
@[simp, grind =] theorem pureGaugeCoframe_oneMatrixForm [DecidableEq ι]
    (φ : ι → SmoothForm I M ℝ 0) : pureGaugeCoframe oneMatrixForm φ = vecDiff φ := by
  rw [pureGaugeCoframe_def, oneMatrixForm_transpose, matVecWedge_oneMatrixForm_one]
end
end PureGaugeDefs

/-! ### Algebraic and differential Maurer–Cartan identities and gauge covariance -/

section MaurerCartanIdentities
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {ι κ ν ρ : Type*}

private lemma mw_cast {n : ℕ} (h : n = n) (A : Matrix ι ρ (SmoothForm I M ℝ n)) :
    A.map (LinearEquiv.cast (R := ℝ) h) = A := Matrix.ext fun _ _ ↦ by
  rw [Matrix.map_apply, cast_self_eq]
private lemma mvw_cast {n : ℕ} (h : n = n) (v : ι → SmoothForm I M ℝ n) :
    (fun i ↦ LinearEquiv.cast (R := ℝ) h (v i)) = v := funext fun _ ↦ cast_self_eq _ _

section
variable [Fintype κ] [Fintype ν]
theorem matWedge_assoc_zero_zero_one (A : Matrix ι κ (SmoothForm I M ℝ 0))
    (B : Matrix κ ν (SmoothForm I M ℝ 0)) (C : Matrix ν ρ (SmoothForm I M ℝ 1)) :
    (A ∧ₘ B) ∧ₘ C = A ∧ₘ (B ∧ₘ C) := (matWedge_assoc A B C).trans (mw_cast _ _)
theorem matWedge_assoc_zero_one_one (A : Matrix ι κ (SmoothForm I M ℝ 0))
    (B : Matrix κ ν (SmoothForm I M ℝ 1)) (C : Matrix ν ρ (SmoothForm I M ℝ 1)) :
    (A ∧ₘ B) ∧ₘ C = A ∧ₘ (B ∧ₘ C) := (matWedge_assoc A B C).trans (mw_cast _ _)
theorem matWedge_assoc_one_zero_one (A : Matrix ι κ (SmoothForm I M ℝ 1))
    (B : Matrix κ ν (SmoothForm I M ℝ 0)) (C : Matrix ν ρ (SmoothForm I M ℝ 1)) :
    (A ∧ₘ B) ∧ₘ C = A ∧ₘ (B ∧ₘ C) := (matWedge_assoc A B C).trans (mw_cast _ _)
theorem matWedge_assoc_one_one_zero (A : Matrix ι κ (SmoothForm I M ℝ 1))
    (B : Matrix κ ν (SmoothForm I M ℝ 1)) (C : Matrix ν ρ (SmoothForm I M ℝ 0)) :
    (A ∧ₘ B) ∧ₘ C = A ∧ₘ (B ∧ₘ C) := (matWedge_assoc A B C).trans (mw_cast _ _)
theorem matWedge_assoc_zero_one_zero (A : Matrix ι κ (SmoothForm I M ℝ 0))
    (B : Matrix κ ν (SmoothForm I M ℝ 1)) (C : Matrix ν ρ (SmoothForm I M ℝ 0)) :
    (A ∧ₘ B) ∧ₘ C = A ∧ₘ (B ∧ₘ C) := (matWedge_assoc A B C).trans (mw_cast _ _)
theorem matWedge_assoc_one_zero_zero (A : Matrix ι κ (SmoothForm I M ℝ 1))
    (B : Matrix κ ν (SmoothForm I M ℝ 0)) (C : Matrix ν ρ (SmoothForm I M ℝ 0)) :
    (A ∧ₘ B) ∧ₘ C = A ∧ₘ (B ∧ₘ C) := (matWedge_assoc A B C).trans (mw_cast _ _)
theorem matWedge_matVecWedge_zero_zero_one (A : Matrix ι κ (SmoothForm I M ℝ 0))
    (B : Matrix κ ν (SmoothForm I M ℝ 0)) (α : ν → SmoothForm I M ℝ 1) :
    (A ∧ₘ B) ∧ᵥ α = A ∧ᵥ (B ∧ᵥ α) := (matWedge_matVecWedge A B α).trans (mvw_cast _ _)
theorem matWedge_matVecWedge_zero_one_one (A : Matrix ι κ (SmoothForm I M ℝ 0))
    (B : Matrix κ ν (SmoothForm I M ℝ 1)) (α : ν → SmoothForm I M ℝ 1) :
    (A ∧ₘ B) ∧ᵥ α = A ∧ᵥ (B ∧ᵥ α) := (matWedge_matVecWedge A B α).trans (mvw_cast _ _)
theorem matWedge_matVecWedge_one_zero_one (A : Matrix ι κ (SmoothForm I M ℝ 1))
    (B : Matrix κ ν (SmoothForm I M ℝ 0)) (α : ν → SmoothForm I M ℝ 1) :
    (A ∧ₘ B) ∧ᵥ α = A ∧ᵥ (B ∧ᵥ α) := (matWedge_matVecWedge A B α).trans (mvw_cast _ _)
theorem matWedge_matVecWedge_zero_zero_two (A : Matrix ι κ (SmoothForm I M ℝ 0))
    (B : Matrix κ ν (SmoothForm I M ℝ 0)) (α : ν → SmoothForm I M ℝ 2) :
    (A ∧ₘ B) ∧ᵥ α = A ∧ᵥ (B ∧ᵥ α) := (matWedge_matVecWedge A B α).trans (mvw_cast _ _)
end

private lemma mw_trans_comm {p q : ℕ} [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ p))
    (B : Matrix κ ν (SmoothForm I M ℝ q)) (hpq : p * q = 0) :
    (matWedge A B)ᵀ = (matWedge Bᵀ Aᵀ).map (LinearEquiv.cast (R := ℝ) (Nat.add_comm q p)) :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.transpose_apply, Matrix.map_apply, matWedge_apply, matWedge_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [wedge_comm_cast (A j r) (B r i), hpq, pow_zero, one_smul]; rfl
theorem matWedge_transpose_zero_one [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ 0))
    (B : Matrix κ ν (SmoothForm I M ℝ 1)) : (matWedge A B)ᵀ = matWedge Bᵀ Aᵀ :=
  (mw_trans_comm A B (zero_mul _)).trans (mw_cast _ _)
theorem matWedge_transpose_one_zero [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ 1))
    (B : Matrix κ ν (SmoothForm I M ℝ 0)) : (matWedge A B)ᵀ = matWedge Bᵀ Aᵀ :=
  (mw_trans_comm A B (mul_zero _)).trans (mw_cast _ _)
theorem matWedge_transpose_one_one [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ 1))
    (B : Matrix κ ν (SmoothForm I M ℝ 1)) : (matWedge A B)ᵀ = -matWedge Bᵀ Aᵀ :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.transpose_apply, Matrix.neg_apply, matWedge_apply, matWedge_apply,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [wedge_one_comm (A j r) (B r i)]; rfl

private lemma mextDerivₗ_sum_wedge_zero_zero [Fintype κ] (a b : κ → SmoothForm I M ℝ 0) :
    mextDerivₗ I 0 (∑ r, SmoothForm.wedge (a r) (b r)) =
      ∑ r, SmoothForm.wedge (mextDerivₗ I 0 (a r)) (b r) +
      ∑ r, SmoothForm.wedge (a r) (mextDerivₗ I 0 (b r)) := by
  rw [map_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by
    rw [SmoothForm.mextDerivₗ_wedge (a r) (b r), pow_zero, one_smul, cast_self_eq, cast_self_eq]
private lemma mextDerivₗ_sum_wedge_zero_one [Fintype κ]
    (a : κ → SmoothForm I M ℝ 0) (b : κ → SmoothForm I M ℝ 1) :
    mextDerivₗ I 1 (∑ r, SmoothForm.wedge (a r) (b r)) =
      ∑ r, SmoothForm.wedge (mextDerivₗ I 0 (a r)) (b r) +
      ∑ r, SmoothForm.wedge (a r) (mextDerivₗ I 1 (b r)) := by
  rw [map_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by
    rw [SmoothForm.mextDerivₗ_wedge (a r) (b r), pow_zero, one_smul, cast_self_eq, cast_self_eq]
theorem matDiff_matWedge_zero_zero [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ 0))
    (B : Matrix κ ν (SmoothForm I M ℝ 0)) :
    matDiff (matWedge A B) = matWedge (matDiff A) B + matWedge A (matDiff B) := Matrix.ext fun i j ↦
  by simpa [matDiff_apply, matWedge_apply] using mextDerivₗ_sum_wedge_zero_zero (A i) (B · j)
theorem matDiff_matWedge_zero_one [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ 0))
    (B : Matrix κ ν (SmoothForm I M ℝ 1)) :
    matDiff (matWedge A B) = matWedge (matDiff A) B + matWedge A (matDiff B) := Matrix.ext fun i j ↦
  by simpa [matDiff_apply, matWedge_apply] using mextDerivₗ_sum_wedge_zero_one (A i) (B · j)
theorem matDiff_matWedge_one_zero [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ 1))
    (B : Matrix κ ν (SmoothForm I M ℝ 0)) :
    matDiff (matWedge A B) = matWedge (matDiff A) B - matWedge A (matDiff B) := Matrix.ext fun i j ↦
  by rw [matDiff_apply, matWedge_apply, map_sum, Matrix.sub_apply, matWedge_apply, matWedge_apply,
       ← Finset.sum_sub_distrib]
     exact Finset.sum_congr rfl fun k _ ↦ by
       have hk := SmoothForm.mextDerivₗ_wedge (A i k) (B k j)
       rwa [pow_one, cast_self_eq, cast_self_eq, neg_smul, one_smul, ← sub_eq_add_neg] at hk
theorem vecDiff_matVecWedge_zero_zero [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ 0))
    (φ : κ → SmoothForm I M ℝ 0) :
    vecDiff (matVecWedge A φ) = matVecWedge (matDiff A) φ + matVecWedge A (vecDiff φ) :=
  funext fun i ↦ by simpa [vecDiff_apply, matVecWedge_apply] using
    mextDerivₗ_sum_wedge_zero_zero (A i) φ
theorem vecDiff_matVecWedge_zero_one [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ 0))
    (α : κ → SmoothForm I M ℝ 1) :
    vecDiff (matVecWedge A α) = matVecWedge (matDiff A) α + matVecWedge A (vecDiff α) :=
  funext fun i ↦ by simpa [vecDiff_apply, matVecWedge_apply] using
    mextDerivₗ_sum_wedge_zero_one (A i) α

section
variable [Fintype ι] [DecidableEq ι]
theorem matWedge_matDiff_transpose_add_pureGaugeConn {H : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hH : IsOrthogonalMatrixForm H) : matWedge (matDiff Hᵀ) H + pureGaugeConn H = 0 := by
  rw [pureGaugeConn_def, ← matDiff_matWedge_zero_zero Hᵀ H, hH.matWedge_transpose_mul,
    matDiff_oneMatrixForm]
theorem matWedge_matDiff_mul_transpose_add {H : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hH : IsOrthogonalMatrixForm H) : matWedge (matDiff H) Hᵀ + matWedge H (matDiff Hᵀ) = 0 := by
  rw [← matDiff_matWedge_zero_zero H Hᵀ, hH.matWedge_mul_transpose, matDiff_oneMatrixForm]

/-- Differential characterization of pure-gauge connections: `dH = H ∧ₘ (Hᵀ ∧ₘ dH)`. -/
theorem matDiff_eq_matWedge_pureGaugeConn {H : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hH : IsOrthogonalMatrixForm H) : matDiff H = matWedge H (pureGaugeConn H) := by
  rw [pureGaugeConn_def, ← matWedge_assoc_zero_zero_one, hH.matWedge_mul_transpose,
    matWedge_oneMatrixForm_left_one]

/-- Characterization `ω = pureGaugeConn H ↔ dH = H ∧ₘ ω` for orthogonal `H`. -/
theorem pureGaugeConn_eq_iff_matDiff_eq {H : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hH : IsOrthogonalMatrixForm H) (ω : Matrix ι ι (SmoothForm I M ℝ 1)) :
    ω = pureGaugeConn H ↔ matDiff H = matWedge H ω :=
  ⟨fun h ↦ h ▸ matDiff_eq_matWedge_pureGaugeConn hH, fun h ↦ by
    rw [← matWedge_oneMatrixForm_left_one ω, ← hH.matWedge_transpose_mul,
      matWedge_assoc_zero_zero_one, ← h, pureGaugeConn_def]⟩

/-- The pure-gauge connection of an orthogonal matrix `0`-form is skew-symmetric (`𝔰𝔬(ι)`). -/
theorem isSkewForm_pureGaugeConn {H : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hH : IsOrthogonalMatrixForm H) : IsSkewForm (pureGaugeConn H) := by
  rw [isSkewForm_iff_transpose, pureGaugeConn_def, matWedge_transpose_zero_one,
    Matrix.transpose_transpose, ← matDiff_transpose]
  exact eq_neg_of_add_eq_zero_left (matWedge_matDiff_transpose_add_pureGaugeConn hH)

/-- **Maurer–Cartan structural equation**: `curvature (pureGaugeConn H) = 0`. -/
@[simp] theorem curvature_pureGaugeConn_eq_zero {H : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hH : IsOrthogonalMatrixForm H) : curvature (pureGaugeConn H) = 0 := Matrix.ext fun _ _ ↦ by
  rw [curvature_apply, Matrix.zero_apply, ← matDiff_apply,
    show matDiff (pureGaugeConn H) = matWedge (matDiff Hᵀ) (matDiff H) by rw [pureGaugeConn_def,
      matDiff_matWedge_zero_one, matDiff_matDiff, matWedge_zero_right, add_zero],
    show matWedge (matDiff Hᵀ) (matDiff H) = -matWedge (pureGaugeConn H) (pureGaugeConn H) by
      rw [matDiff_eq_matWedge_pureGaugeConn hH, ← matWedge_assoc_one_zero_one,
        eq_neg_of_add_eq_zero_left (matWedge_matDiff_transpose_add_pureGaugeConn hH),
        matWedge_neg_left], Matrix.neg_apply, neg_add_cancel]

/-- Any pure-gauge connection of an orthogonal matrix `0`-form is flat (`IsFlat`). -/
theorem isFlat_pureGaugeConn {H : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hH : IsOrthogonalMatrixForm H) : IsFlat (pureGaugeConn H) :=
  isFlat_iff.mpr (curvature_pureGaugeConn_eq_zero hH)
end

/-- **Pure-gauge torsion identity**: `dH = H ∧ₘ ω` implies `H ∧ᵥ T(e, ω) = d(H ∧ᵥ e)`. -/
theorem torsion_of_matDiff_eq [Fintype ι] {H : Matrix ι ι (SmoothForm I M ℝ 0)}
    {ω : Matrix ι ι (SmoothForm I M ℝ 1)} (hH : matDiff H = matWedge H ω)
    (e : ι → SmoothForm I M ℝ 1) : matVecWedge H (torsion e ω) = vecDiff (matVecWedge H e) := by
  rw [show torsion e ω = vecDiff e + matVecWedge ω e from funext fun _ ↦ torsion_apply e ω _,
    matVecWedge_add_right, vecDiff_matVecWedge_zero_one, hH, matWedge_matVecWedge_zero_one_one]
  exact add_comm _ _

section
variable [Fintype ι] [DecidableEq ι]
/-- A pure-gauge coframe `e = Hᵀ ∧ᵥ dφ` is torsion-free with respect to `ω = Hᵀ ∧ₘ dH`. -/
@[simp] theorem torsion_pureGaugeFrame {H : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hH : IsOrthogonalMatrixForm H) (φ : ι → SmoothForm I M ℝ 0) :
    torsion (pureGaugeCoframe H φ) (pureGaugeConn H) = 0 := by
  have h0 : matVecWedge H (torsion (pureGaugeCoframe H φ) (pureGaugeConn H)) = 0 := by
    rw [torsion_of_matDiff_eq (matDiff_eq_matWedge_pureGaugeConn hH), pureGaugeCoframe_def,
      ← matWedge_matVecWedge_zero_zero_one, hH.matWedge_mul_transpose,
      matVecWedge_oneMatrixForm_one, vecDiff_vecDiff]
  rw [← matVecWedge_oneMatrixForm_two (torsion (pureGaugeCoframe H φ) (pureGaugeConn H)),
    ← hH.matWedge_transpose_mul, matWedge_matVecWedge_zero_zero_two, h0, matVecWedge_zero_right]
theorem isTorsionFree_pureGaugeFrame {H : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hH : IsOrthogonalMatrixForm H) (φ : ι → SmoothForm I M ℝ 0) :
    IsTorsionFree (pureGaugeCoframe H φ) (pureGaugeConn H) :=
  isTorsionFree_iff.mpr (torsion_pureGaugeFrame hH φ)
theorem isCompatible_pureGaugeFrame {H : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hH : IsOrthogonalMatrixForm H) (φ : ι → SmoothForm I M ℝ 0) :
    IsCompatible (pureGaugeCoframe H φ) (pureGaugeConn H) :=
  isCompatible_iff.mpr ⟨torsion_pureGaugeFrame hH φ, curvature_pureGaugeConn_eq_zero hH⟩
end

/-- Gauge transformation of a moving coframe `e` by a matrix `0`-form `G`: `G ∧ᵥ e`. -/
noncomputable def gaugeTransformCoframe [Fintype ι] (G : Matrix ι ι (SmoothForm I M ℝ 0))
    (e : ι → SmoothForm I M ℝ 1) : ι → SmoothForm I M ℝ 1 := matVecWedge G e
theorem gaugeTransformCoframe_def [Fintype ι] (G : Matrix ι ι (SmoothForm I M ℝ 0))
    (e : ι → SmoothForm I M ℝ 1) : gaugeTransformCoframe G e = matVecWedge G e := by rfl
@[simp, grind =] theorem gaugeTransformCoframe_apply [Fintype ι]
    (G : Matrix ι ι (SmoothForm I M ℝ 0)) (e : ι → SmoothForm I M ℝ 1) (i : ι) :
    gaugeTransformCoframe G e i = ∑ k, SmoothForm.wedge (G i k) (e k) := by
  simp [gaugeTransformCoframe_def]
@[simp, grind =] theorem gaugeTransformCoframe_oneMatrixForm [Fintype ι] [DecidableEq ι]
    (e : ι → SmoothForm I M ℝ 1) : gaugeTransformCoframe oneMatrixForm e = e :=
  matVecWedge_oneMatrixForm_one e

/-- Gauge transformation of a connection `1`-form `ω` by `G`: `G ∧ₘ ω ∧ₘ Gᵀ + G ∧ₘ dGᵀ`. -/
noncomputable def gaugeTransformConn [Fintype ι] (G : Matrix ι ι (SmoothForm I M ℝ 0))
    (ω : Matrix ι ι (SmoothForm I M ℝ 1)) : Matrix ι ι (SmoothForm I M ℝ 1) :=
  matWedge (matWedge G ω) Gᵀ + matWedge G (matDiff Gᵀ)
theorem gaugeTransformConn_def [Fintype ι] (G : Matrix ι ι (SmoothForm I M ℝ 0))
    (ω : Matrix ι ι (SmoothForm I M ℝ 1)) : gaugeTransformConn G ω =
      matWedge (matWedge G ω) Gᵀ + matWedge G (matDiff Gᵀ) := by rfl
@[simp, grind =] theorem gaugeTransformConn_apply [Fintype ι]
    (G : Matrix ι ι (SmoothForm I M ℝ 0)) (ω : Matrix ι ι (SmoothForm I M ℝ 1)) (i j : ι) :
    gaugeTransformConn G ω i j =
      matWedge (matWedge G ω) Gᵀ i j + matWedge G (matDiff Gᵀ) i j := by rfl
@[simp, grind =] theorem gaugeTransformConn_oneMatrixForm [Fintype ι] [DecidableEq ι]
    (ω : Matrix ι ι (SmoothForm I M ℝ 1)) : gaugeTransformConn oneMatrixForm ω = ω := by
  rw [gaugeTransformConn_def, oneMatrixForm_transpose, matDiff_oneMatrixForm, matWedge_zero_right,
    add_zero, matWedge_oneMatrixForm_left_one, matWedge_oneMatrixForm_right]
@[simp, grind =] theorem gaugeTransformConn_zero [Fintype ι]
    (G : Matrix ι ι (SmoothForm I M ℝ 0)) : gaugeTransformConn G 0 = pureGaugeConn Gᵀ := by
  rw [gaugeTransformConn_def, matWedge_zero_right, matWedge_zero_left, zero_add,
    pureGaugeConn_def, Matrix.transpose_transpose]

section
variable [Fintype ι] [DecidableEq ι]
/-- Gauge transformations by orthogonal `G` preserve skew-symmetry (`IsSkewForm`). -/
theorem IsSkewForm.gaugeTransformConn {G : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hG : IsOrthogonalMatrixForm G) {ω : Matrix ι ι (SmoothForm I M ℝ 1)} (hω : IsSkewForm ω) :
    IsSkewForm (PaperLib.CartanConnection.gaugeTransformConn G ω) :=
  (isSkewForm_iff_transpose.mpr <| by
    rw [matWedge_transpose_one_zero, matWedge_transpose_zero_one, Matrix.transpose_transpose,
      isSkewForm_iff_transpose.mp hω, matWedge_neg_left, matWedge_neg_right,
      ← matWedge_assoc_zero_one_zero]).add
    (by simpa only [pureGaugeConn_def, Matrix.transpose_transpose] using
      isSkewForm_pureGaugeConn hG.transpose)

/-- **Gauge covariance of torsion**: `T(G ∧ᵥ e, G • ω) = G ∧ᵥ T(e, ω)` for orthogonal `G`. -/
theorem torsion_gaugeTransform {G : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hG : IsOrthogonalMatrixForm G) (e : ι → SmoothForm I M ℝ 1)
    (ω : Matrix ι ι (SmoothForm I M ℝ 1)) :
    torsion (gaugeTransformCoframe G e) (gaugeTransformConn G ω) =
      matVecWedge G (torsion e ω) := by
  have hmul : matWedge (gaugeTransformConn G ω) G = matWedge G ω - matDiff G := by
    rw [gaugeTransformConn_def, matWedge_add_left, matWedge_assoc_one_zero_zero,
      hG.matWedge_transpose_mul, matWedge_oneMatrixForm_right, eq_neg_of_add_eq_zero_right
        (matWedge_matDiff_mul_transpose_add hG), matWedge_neg_left, matWedge_assoc_one_zero_zero,
      hG.matWedge_transpose_mul, matWedge_oneMatrixForm_right, ← sub_eq_add_neg]
  funext i; rw [torsion_apply, gaugeTransformCoframe_def, ← vecDiff_apply (matVecWedge G e),
    vecDiff_matVecWedge_zero_one, Pi.add_apply, ← matWedge_matVecWedge_one_zero_one, hmul,
    matVecWedge_sub_left, Pi.sub_apply, matWedge_matVecWedge_zero_one_one,
    show torsion e ω = vecDiff e + matVecWedge ω e from funext fun _ ↦ torsion_apply e ω _,
    matVecWedge_add_right, Pi.add_apply]; abel

/-- **Gauge covariance of curvature**: `Ω(G • ω) = G ∧ₘ Ω(ω) ∧ₘ Gᵀ` for orthogonal `G`. -/
theorem curvature_gaugeTransform {G : Matrix ι ι (SmoothForm I M ℝ 0)}
    (hG : IsOrthogonalMatrixForm G) (ω : Matrix ι ι (SmoothForm I M ℝ 1)) :
    curvature (gaugeTransformConn G ω) = matWedge (matWedge G (curvature ω)) Gᵀ := by
  let A := (G ∧ₘ ω) ∧ₘ Gᵀ; let B := G ∧ₘ matDiff Gᵀ
  have hdG : B = -(matDiff G ∧ₘ Gᵀ) :=
    eq_neg_of_add_eq_zero_right (matWedge_matDiff_mul_transpose_add hG)
  have hAG : A ∧ₘ G = G ∧ₘ ω := by
    dsimp [A]; rw [matWedge_assoc_one_zero_zero, hG.matWedge_transpose_mul,
      matWedge_oneMatrixForm_right]
  have hBX {κ} (X : Matrix ι κ (SmoothForm I M ℝ 1)) : B ∧ₘ (G ∧ₘ X) = -(matDiff G ∧ₘ X) := by
    rw [hdG, matWedge_neg_left, matWedge_assoc_one_zero_one _ Gᵀ, ← matWedge_assoc_zero_zero_one,
      hG.matWedge_transpose_mul, matWedge_oneMatrixForm_left_one]
  have hdA : matDiff A = (matDiff G ∧ₘ ω) ∧ₘ Gᵀ + (G ∧ₘ matDiff ω) ∧ₘ Gᵀ -
      (G ∧ₘ ω) ∧ₘ matDiff Gᵀ := by
    dsimp [A]; rw [matDiff_matWedge_one_zero, matDiff_matWedge_zero_one, matWedge_add_left]
  have hdB : matDiff B = matDiff G ∧ₘ matDiff Gᵀ := by
    dsimp [B]; rw [matDiff_matWedge_zero_one, matDiff_matDiff, matWedge_zero_right, add_zero]
  have hcurv : curvature (A + B) = (matDiff A + matDiff B) +
      (A ∧ₘ A + A ∧ₘ B + (B ∧ₘ A + B ∧ₘ B)) := Matrix.ext fun _ _ ↦ by
    simp only [curvature_apply, Matrix.add_apply, map_add, matDiff_apply, matWedge_add_left,
      matWedge_add_right]; abel
  have hRHS : (G ∧ₘ curvature ω) ∧ₘ Gᵀ = (G ∧ₘ matDiff ω) ∧ₘ Gᵀ + (G ∧ₘ (ω ∧ₘ ω)) ∧ₘ Gᵀ := by
    rw [← matWedge_add_left, ← matWedge_add_right]; congr 2
    exact Matrix.ext fun _ _ ↦ by simp [curvature_apply]
  rw [gaugeTransformConn_def, hcurv, hdA, hdB,
    show A ∧ₘ A = (G ∧ₘ (ω ∧ₘ ω)) ∧ₘ Gᵀ from by
      rw [show A ∧ₘ A = A ∧ₘ ((G ∧ₘ ω) ∧ₘ Gᵀ) from rfl, ← matWedge_assoc_one_one_zero,
        ← matWedge_assoc_one_zero_one, hAG, matWedge_assoc_zero_one_one],
    show A ∧ₘ B = (G ∧ₘ ω) ∧ₘ matDiff Gᵀ from by dsimp [B]; rw [← matWedge_assoc_one_zero_one, hAG],
    show B ∧ₘ A = -((matDiff G ∧ₘ ω) ∧ₘ Gᵀ) from by
      dsimp [A]; rw [← matWedge_assoc_one_one_zero, hBX, matWedge_neg_left,
        matWedge_assoc_one_one_zero],
    hBX (matDiff Gᵀ), hRHS]; abel

/-- Composition law: `gaugeTransformConn G (pureGaugeConn H) = pureGaugeConn (H ∧ₘ Gᵀ)`. -/
theorem gaugeTransformConn_pureGaugeConn {G H : Matrix ι ι (SmoothForm I M ℝ 0)}
    (_ : IsOrthogonalMatrixForm G) (hH : IsOrthogonalMatrixForm H) :
    gaugeTransformConn G (pureGaugeConn H) = pureGaugeConn (matWedge H Gᵀ) := by
  have hT : (matWedge H Gᵀ)ᵀ = matWedge G Hᵀ :=
    (mw_trans_comm H Gᵀ (zero_mul _)).trans (mw_cast _ _)
  rw [pureGaugeConn_def (matWedge H Gᵀ), hT, matDiff_matWedge_zero_zero H Gᵀ, matWedge_add_right,
    matWedge_assoc_zero_zero_one G Hᵀ (H ∧ₘ matDiff Gᵀ),
    ← matWedge_assoc_zero_zero_one Hᵀ H (matDiff Gᵀ), hH.matWedge_transpose_mul,
    matWedge_oneMatrixForm_left_one, ← matWedge_assoc_zero_one_zero (G ∧ₘ Hᵀ) _ Gᵀ,
    matWedge_assoc_zero_zero_one G Hᵀ (matDiff H), gaugeTransformConn_def, pureGaugeConn_def H,
    add_comm]
end
end MaurerCartanIdentities

/-! ### Local Frobenius and Poincaré integrability -/

private noncomputable def proj₂ (ι : Type*) (i j : ι) : (ι → ι → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ι → ℝ) i)
private noncomputable def oneFormToCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv
private lemma oneFormToCLM_apply_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E [⋀^Fin 1]→L[ℝ] ℝ) (u : E) : oneFormToCLM E φ u = φ ![u] :=
  (ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply ℝ E ℝ (0 : Fin 1) φ u).trans
    (congr_arg φ (funext fun r ↦ by fin_cases r; rfl))
private lemma extDeriv_constOfIsEmpty_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {y : E} (hg : DifferentiableAt ℝ g y) (v : E) :
    extDeriv (fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (g z)) y ![v] =
      fderiv ℝ g y v := by
  let ev0 := (ContinuousAlternatingMap.constOfIsEmptyLIE (𝕜 := ℝ) (E := E) (ι := Fin 0)
    (F := ℝ)).toContinuousLinearEquiv
  rw [extDeriv_apply_fin_one]
  exact congr_arg (fun L : E →L[ℝ] E [⋀^Fin 0]→L[ℝ] ℝ ↦ L v ![])
    (ev0.hasFDerivAt.comp y hg.hasFDerivAt).fderiv
private noncomputable def frobMulCLM (E ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] :
    (ι → ι → ℝ) →L[ℝ] (ι → ι → (E →L[ℝ] ℝ)) →L[ℝ] (E →L[ℝ] (ι → ι → ℝ)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A ↦ LinearMap.toContinuousLinearMap {
      toFun := fun B ↦ LinearMap.toContinuousLinearMap {
        toFun := fun v i j ↦ ∑ k, A i k * B k j v
        map_add' := fun _ _ ↦ by ext; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by ext; simp [mul_left_comm, Finset.mul_sum] }
      map_add' := fun _ _ ↦ by ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext; simp [mul_left_comm, Finset.mul_sum] }
    map_add' := fun _ _ ↦ by ext; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ by ext; simp [mul_assoc, Finset.mul_sum] }
private lemma frobMulCLM_apply {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (A : ι → ι → ℝ) (B : ι → ι → (E →L[ℝ] ℝ))
    (v : E) (i j : ι) : frobMulCLM E ι A B v i j = ∑ k, A i k * B k j v := rfl

section
universe u v
private lemma exists_frob_solution_any_univ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × F → E →L[ℝ] F} {s : Set (E × F)} {x₀ : E} {y₀ : F}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) (hs : s ∈ 𝓝 (x₀, y₀))
    (hint : ∀ᶠ p in 𝓝 (x₀, y₀), IsFrobeniusIntegrableAt f p) :
    ∃ (u : E → F) (V : Set E), IsOpen V ∧ x₀ ∈ V ∧ ContDiffOn ℝ (⊤ : ℕ∞) u V ∧
      u x₀ = y₀ ∧ ∀ x ∈ V, HasFDerivAt u (f (x, u x)) x := by
  let F' := ULift.{u} (Fin (Module.finrank ℝ F) → ℝ)
  have _ : FiniteDimensional ℝ F' := Module.Finite.equiv ULift.moduleEquiv.symm
  let L : F ≃L[ℝ] F' :=
    ((Module.finBasis ℝ F).equivFun.trans ULift.moduleEquiv.symm).toContinuousLinearEquiv
  let ψ : (E × F) ≃L[ℝ] (E × F') := (ContinuousLinearEquiv.refl ℝ E).prodCongr L
  let K : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F') :=
    ContinuousLinearMap.compL ℝ E F F' L.toContinuousLinearMap
  let g : E × F' → E →L[ℝ] F' := fun q ↦ K (f (ψ.symm q))
  have hg_sm : ContDiffOn ℝ (((⊤ : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) g (ψ.symm ⁻¹' s) :=
    top_add (1 : ℕ∞) ▸ K.contDiff.comp_contDiffOn
      (hf.comp ψ.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
  obtain ⟨U₀, hU₀_sub, hU₀_open, hp₀U₀⟩ := mem_nhds_iff.mp hs
  have hint' : ∀ᶠ q in 𝓝 (x₀, L y₀), IsFrobeniusIntegrableAt g q := by
    have hlim : Filter.Tendsto ψ.symm (𝓝 (x₀, L y₀)) (𝓝 (x₀, y₀)) :=
      (by ext <;> simp [ψ] : ψ.symm (x₀, L y₀) = (x₀, y₀)) ▸ ψ.symm.continuous.continuousAt.tendsto
    filter_upwards [hlim.eventually ((hU₀_open.eventually_mem hp₀U₀).and hint)] with q ⟨hqU, hqf⟩
    have hf_d := ((hf.mono hU₀_sub).contDiffAt (hU₀_open.mem_nhds hqU)).differentiableAt (by simp)
    have hfd (w : E × F') (v : E) :
        fderiv ℝ g q w v = L (fderiv ℝ f (ψ.symm q) (ψ.symm w) v) := by
      have hc : HasFDerivAt g _ q :=
        K.hasFDerivAt.comp q (hf_d.hasFDerivAt.comp q ψ.symm.hasFDerivAt)
      rw [hc.fderiv]; rfl
    rw [isFrobeniusIntegrableAt_iff] at hqf ⊢; intro u v
    have harg (z : E) : ψ.symm (z, g q z) = (z, f (ψ.symm q) z) := by ext <;> simp [ψ, g, K]
    rw [hfd (u, g q u) v, hfd (v, g q v) u, harg u, harg v, hqf u v]
  obtain ⟨vF, W, hW, hp₀W, hvF_sm, hv₀, -, hvsol⟩ :=
    exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt (n := (⊤ : ℕ∞)) hg_sm
      (ψ.symm.continuous.continuousAt.preimage_mem_nhds (by simpa [ψ] using hs)) hint'
  refine ⟨fun x ↦ L.symm (vF (x, L y₀)), {x | (x, L y₀) ∈ W},
    hW.preimage (continuous_id.prodMk continuous_const), hp₀W, L.symm.contDiff.comp_contDiffOn
      ((hvF_sm.of_le le_self_add).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ h ↦ h),
    by simp [hv₀], fun x hx ↦ ?_⟩
  have hsol := L.symm.hasFDerivAt.comp x (hvsol (x, L y₀) hx)
  rwa [show L.symm.toContinuousLinearMap.comp (g (x, vF (x, L y₀))) =
    f (x, L.symm (vF (x, L y₀))) from by ext v; simp [g, K, ψ]] at hsol
end

section ChartFrobeniusHelpers
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {ι : Type*} [Fintype ι]

private lemma inChartAt_matWedge_zero_one_apply (H₀ : Matrix ι ι (SmoothForm I M ℝ 0))
    (ω : Matrix ι ι (SmoothForm I M ℝ 1)) {x₀ x : M} (hx : x ∈ (extChartAt I x₀).source)
    (i j : ι) (v : E) : RoughForm.inChartAt (matWedge H₀ ω i j).1 x₀ (extChartAt I x₀ x) ![v] =
      ∑ k, (H₀ i k).1 x 0 * RoughForm.inChartAt (ω k j).1 x₀ (extChartAt I x₀ x) ![v] := by
  let w := mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (Set.range I) (extChartAt I x₀ x) v
  have hw (φ : RoughForm I M ℝ 1) :
      RoughForm.inChartAt φ x₀ (extChartAt I x₀ x) ![v] = φ x ![w] :=
    (RoughForm.inChartAt_apply φ x₀ _ ![v]).trans <| by
      rw [(extChartAt I x₀).left_inv hx]
      exact congr_arg (φ x) (funext fun r ↦ by fin_cases r; rfl)
  rw [hw, matWedge_apply, sum_smoothForm_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [wedge_zero_one_apply, hw]

private lemma inChartAt_matWedge_one_one_apply (A B : Matrix ι ι (SmoothForm I M ℝ 1))
    (x₀ : M) (y : E) (i j : ι) (v w : E) :
    RoughForm.inChartAt (matWedge A B i j).1 x₀ y ![v, w] =
      ∑ r, (RoughForm.inChartAt (A i r).1 x₀ y ![v] * RoughForm.inChartAt (B r j).1 x₀ y ![w] -
        RoughForm.inChartAt (A i r).1 x₀ y ![w] * RoughForm.inChartAt (B r j).1 x₀ y ![v]) := by
  let df := mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (Set.range I) y
  have hw2 (φ : RoughForm I M ℝ 2) : RoughForm.inChartAt φ x₀ y ![v, w] =
      φ ((extChartAt I x₀).symm y) ![df v, df w] := (RoughForm.inChartAt_apply φ x₀ y ![v, w]).trans
    (congr_arg (φ _) (funext fun r ↦ by fin_cases r <;> rfl))
  have hw1 (φ : RoughForm I M ℝ 1) (u : E) : RoughForm.inChartAt φ x₀ y ![u] =
      φ ((extChartAt I x₀).symm y) ![df u] := (RoughForm.inChartAt_apply φ x₀ y ![u]).trans
    (congr_arg (φ _) (funext fun r ↦ by fin_cases r; rfl))
  rw [hw2, matWedge_apply, sum_smoothForm_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [SmoothForm.wedge_apply_one_one, hw1, hw1, hw1, hw1]

private lemma transpose_matVecWedge_eq [DecidableEq ι] {H : Matrix ι ι (SmoothForm I M ℝ 0)}
    {α β : ι → SmoothForm I M ℝ 1} {x : M}
    (horth : (evalZeroMatrix H x)ᵀ * evalZeroMatrix H x = 1)
    (hβ : ∀ k, (β k).1 x = (matVecWedge H α k).1 x) (i : ι) :
    (α i).1 x = (matVecWedge Hᵀ β i).1 x := by
  ext v; rw [show v = ![v 0] from funext fun r ↦ by fin_cases r; rfl, matVecWedge_apply,
    sum_smoothForm_apply]
  have h1 (r : ι) : (∑ k, (H k i).1 x 0 * (H k r).1 x 0) = if i = r then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_arg (fun N : Matrix ι ι ℝ ↦ N i r) horth
  symm; trans ∑ r, (∑ k, (H k i).1 x 0 * (H k r).1 x 0) * (α r).1 x ![v 0]
  · simp only [Matrix.transpose_apply, wedge_zero_one_apply, hβ, matVecWedge_apply,
      sum_smoothForm_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Finset.sum_congr rfl fun r _ ↦ congr_arg (· * _) (h1 r)]; simp

private lemma matVecWedge_one_one_eq_of_eq_at {A : Matrix ι ι (SmoothForm I M ℝ 1)}
    {B : Matrix ι ι (SmoothForm I M ℝ 0)} {C : Matrix ι ι (SmoothForm I M ℝ 1)}
    {e : ι → SmoothForm I M ℝ 1} {x : M}
    (hABC : ∀ i j, (A i j).1 x = (matWedge B C i j).1 x) (i : ι) :
    (matVecWedge A e i).1 x = (matVecWedge B (matVecWedge C e) i).1 x := by
  ext v; rw [show v = ![v 0, v 1] from funext fun r ↦ by fin_cases r <;> rfl,
    matVecWedge_apply, matVecWedge_apply, sum_smoothForm_apply, sum_smoothForm_apply]
  have hsum (k : ι) (u : TangentSpace I x) :
      (matWedge B C i k).1 x ![u] = ∑ r, (B i r).1 x 0 * (C r k).1 x ![u] := by
    rw [matWedge_apply, sum_smoothForm_apply]
    exact Finset.sum_congr rfl fun r _ ↦ wedge_zero_one_apply (B i r) (C r k) x ![u]
  trans ∑ k, ∑ r, (B i r).1 x 0 * ((C r k).1 x ![v 0] * (e k).1 x ![v 1] -
      (C r k).1 x ![v 1] * (e k).1 x ![v 0])
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SmoothForm.wedge_apply_one_one, hABC i k, hsum k (v 0), hsum k (v 1), Finset.sum_mul,
      Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [wedge_zero_two_apply, matVecWedge_apply, sum_smoothForm_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [SmoothForm.wedge_apply_one_one]

private lemma inChartAt_mextDeriv_ofFunction_eq [IsManifold I (⊤ : ℕ∞) M]
    (f : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) {g : E → ℝ} {x₀ x : M} (hx_src : x ∈ (extChartAt I x₀).source)
    (hx_T : extChartAt I x₀ x ∈ interior (extChartAt I x₀).target)
    (heq : ∀ᶠ z in 𝓝 x, f z = g (extChartAt I x₀ z)) (v : E) :
    RoughForm.inChartAt (mextDerivₗ I 0 (SmoothForm.ofFunction f)).1 x₀
      (extChartAt I x₀ x) ![v] = fderiv ℝ g (extChartAt I x₀ x) v := by
  have _ : IsManifold I ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) M :=
    IsManifold.of_le (n := (⊤ : ℕ∞)) (by rw [← WithTop.coe_one, ← WithTop.coe_add, top_add])
  have hcont : Filter.Tendsto (extChartAt I x₀).symm (𝓝 (extChartAt I x₀ x)) (𝓝 x) := by
    simpa only [(extChartAt I x₀).left_inv hx_src] using
      (continuousAt_extChartAt_symm'' (interior_subset hx_T)).tendsto
  let ev0 := (ContinuousAlternatingMap.constOfIsEmptyLIE (𝕜 := ℝ) (E := E) (ι := Fin 0)
    (F := ℝ)).symm.toContinuousLinearEquiv
  have hconst_ev : (ev0 ∘ RoughForm.inChartAt (SmoothForm.ofFunction f).1 x₀)
      =ᶠ[𝓝 (extChartAt I x₀ x)] g := by
    filter_upwards [isOpen_interior.mem_nhds hx_T, hcont.eventually heq] with y hyT hyeq
    change RoughForm.inChartAt (SmoothForm.ofFunction f).1 x₀ y 0 = g y
    rw [RoughForm.inChartAt_apply, ofFunction_eval, hyeq,
      (extChartAt I x₀).right_inv (interior_subset hyT)]
  rw [mextDerivₗ_apply, ((SmoothForm.ofFunction f).isSmoothForm.of_le
    (by simp)).inChartAt_mextDeriv_eq_extDeriv x₀ hx_T, extDeriv_apply_fin_one]
  have hfd := (ev0.hasFDerivAt.comp (extChartAt I x₀ x)
    (((SmoothForm.ofFunction f).isSmoothForm.contDiffOn_inChartAt_interior_target x₀ |>.contDiffAt
      (isOpen_interior.mem_nhds hx_T)).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [show (fderiv ℝ (RoughForm.inChartAt (SmoothForm.ofFunction f).1 x₀) (extChartAt I x₀ x) v) ![]
      = (ev0.toContinuousLinearMap.comp (fderiv ℝ (RoughForm.inChartAt
        (SmoothForm.ofFunction f).1 x₀) (extChartAt I x₀ x))) v by
      rw [Subsingleton.elim (![] : Fin 0 → E) 0]; rfl,
    (congr_arg (fun L : E →L[ℝ] ℝ ↦ L v) hfd).symm, hconst_ev.fderiv_eq]
end ChartFrobeniusHelpers

section LocalFrobeniusAndPoincare
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ι : Type*} [Fintype ι]

omit [T2Space M] in
private lemma exists_chart_specialOrthogonal_solution [DecidableEq ι]
    (ω : Matrix ι ι (SmoothForm I M ℝ 1)) (x₀ : M)
    (hskew : ∀ᶠ x in 𝓝 x₀, ∀ i j, (ω j i).1 x = -(ω i j).1 x)
    (hflat : ∀ᶠ x in 𝓝 x₀, ∀ i j, (curvature ω i j).1 x = 0) :
    let y₀ : E := extChartAt I x₀ x₀
    ∃ (R : ℝ) (u : E → (ι → ι → ℝ)), 0 < R ∧
      Metric.ball y₀ R ⊆ interior (extChartAt I x₀).target ∧
      (Matrix.of (u y₀) = (1 : Matrix ι ι ℝ)) ∧ ContDiffOn ℝ (⊤ : ℕ∞) u (Metric.ball y₀ R) ∧
      ∀ y ∈ Metric.ball y₀ R, Matrix.of (u y) ∈ Matrix.specialOrthogonalGroup ι ℝ ∧
        ∀ i j : ι, ∀ v : E, fderiv ℝ (fun z ↦ u z i j) y v =
          ∑ k, u y i k * RoughForm.inChartAt (ω k j).1 x₀ y ![v] := by
  have _ : IsManifold I ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) M :=
    IsManifold.of_le (n := (⊤ : ℕ∞)) (by rw [← WithTop.coe_one, ← WithTop.coe_add, top_add])
  let y₀ : E := extChartAt I x₀ x₀; let T : Set E := interior (extChartAt I x₀).target
  let S (y : E) (k j : ι) : E →L[ℝ] ℝ := oneFormToCLM E (RoughForm.inChartAt (ω k j).1 x₀ y)
  let f : E × (ι → ι → ℝ) → E →L[ℝ] (ι → ι → ℝ) := fun p ↦ frobMulCLM E ι p.2 (S p.1)
  have hy₀T : y₀ ∈ T := mem_interior_iff_mem_nhds.mpr (extChartAt_target_mem_nhds x₀)
  have hS_sm : ContDiffOn ℝ (⊤ : ℕ∞) S T := contDiffOn_pi.2 fun k ↦ contDiffOn_pi.2 fun j ↦
    (oneFormToCLM E).contDiff.comp_contDiffOn
      ((ω k j).isSmoothForm.contDiffOn_inChartAt_interior_target x₀)
  have hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (T ×ˢ Set.univ) :=
    ((frobMulCLM E ι).contDiff.comp_contDiffOn contDiffOn_snd).clm_apply
      (hS_sm.comp contDiffOn_fst fun _ h ↦ h.1)
  have hsymm : Filter.Tendsto (extChartAt I x₀).symm (𝓝 y₀) (𝓝 x₀) := by
    simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm x₀).tendsto
  let I₀ : ι → ι → ℝ := fun i j ↦ (1 : Matrix ι ι ℝ) i j
  have hint : ∀ᶠ p : E × (ι → ι → ℝ) in 𝓝 (y₀, I₀), IsFrobeniusIntegrableAt f p := by
    filter_upwards [(continuousAt_fst : ContinuousAt Prod.fst (y₀, I₀)).eventually
      ((isOpen_interior.eventually_mem hy₀T).and (hsymm.eventually hflat))] with p ⟨hpT, hpflat⟩
    rw [isFrobeniusIntegrableAt_iff]
    have hS_fd :=
      ((hS_sm.contDiffAt (isOpen_interior.mem_nhds hpT)).differentiableAt (by simp)).hasFDerivAt
    intro v w; ext i j
    have hcalc (a b : E) : fderiv ℝ f p (a, f p a) b i j = ∑ k, p.2 i k *
        ((∑ r, S p.1 k r a * S p.1 r j b) + fderiv ℝ (fun z ↦ S z k j b) p.1 a) := by
      have hf_fd : HasFDerivAt f _ p := ((frobMulCLM E ι).hasFDerivAt.comp p
        (hasFDerivAt_snd (p := p))).clm_apply (hS_fd.comp p (hasFDerivAt_fst (p := p)))
      have hpt (k : ι) : fderiv ℝ S p.1 a k j b = fderiv ℝ (fun z ↦ S z k j b) p.1 a :=
        congr_arg (fun K : E →L[ℝ] ℝ ↦ K a) (((ContinuousLinearMap.apply ℝ ℝ b).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ E →L[ℝ] ℝ) j).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ι → E →L[ℝ] ℝ) k))
          ).hasFDerivAt.comp p.1 hS_fd).fderiv.symm
      rw [hf_fd.fderiv]; simp only [add_apply, Pi.add_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
        Function.comp_apply, f, frobMulCLM_apply, hpt]
      simp_rw [Finset.sum_mul, mul_add, Finset.mul_sum]
      rw [add_comm, Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ congr_arg (· + _)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hcalc v w, hcalc w v, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [← mul_sub]
    have hω_diff : DifferentiableAt ℝ (RoughForm.inChartAt (ω k j).1 x₀) p.1 :=
      (((ω k j).isSmoothForm.contDiffOn_inChartAt_interior_target x₀).contDiffAt
        (isOpen_interior.mem_nhds hpT)).differentiableAt (by simp)
    have h1 := congr_arg (fun φ : E [⋀^Fin 2]→L[ℝ] ℝ ↦ φ ![v, w])
      (((ω k j).isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq_extDeriv x₀ hpT)
    have hc := hpflat k j
    rw [curvature_apply, SmoothForm.add_toRoughForm, Pi.add_apply, mextDerivₗ_apply] at hc
    have hcomp : RoughForm.inChartAt (mextDeriv (ω k j).1 + (matWedge ω ω k j).1) x₀
        p.1 ![v, w] = 0 := by rw [RoughForm.inChartAt_apply, Pi.add_apply, hc]; rfl
    have h1form (φ : E [⋀^Fin 1]→L[ℝ] ℝ) (u : E) : φ (fun _ ↦ u) = oneFormToCLM E φ u :=
      (ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply ℝ E ℝ (0 : Fin 1) φ u).symm
    have hext := extDeriv_apply_pair_of_differentiableAt hω_diff v w; simp_rw [h1form] at hext
    rw [RoughForm.inChartAt_add, Pi.add_apply, ContinuousAlternatingMap.add_apply, h1, hext,
      inChartAt_matWedge_one_one_apply ω ω x₀ p.1 k j v w] at hcomp
    simp only [← oneFormToCLM_apply_vec] at hcomp
    have hterm : ((∑ r, S p.1 k r v * S p.1 r j w) + fderiv ℝ (fun z ↦ S z k j w) p.1 v) -
        ((∑ r, S p.1 k r w * S p.1 r j v) + fderiv ℝ (fun z ↦ S z k j v) p.1 w) = 0 := by
      change (fderiv ℝ (fun z ↦ S z k j w) p.1 v - fderiv ℝ (fun z ↦ S z k j v) p.1 w) +
        ∑ r, (S p.1 k r v * S p.1 r j w - S p.1 k r w * S p.1 r j v) = 0 at hcomp
      linarith [Finset.sum_sub_distrib (s := Finset.univ)
        (f := fun r ↦ S p.1 k r v * S p.1 r j w) (g := fun r ↦ S p.1 k r w * S p.1 r j v)]
    rw [hterm, mul_zero]
  obtain ⟨u, V, hV_open, hy₀V, huV_sm, hu₀, husol⟩ := exists_frob_solution_any_univ
    hf_sm ((isOpen_interior.prod isOpen_univ).mem_nhds ⟨hy₀T, trivial⟩) hint
  have hu_mat₀ : Matrix.of (u y₀) = (1 : Matrix ι ι ℝ) :=
    Matrix.ext fun i j ↦ congr_arg (fun A : ι → ι → ℝ ↦ A i j) hu₀
  have hdet_pos : ∀ᶠ y in 𝓝 y₀, (0 : ℝ) < (Matrix.of (u y)).det := ((Continuous.matrix_det
    (continuous_id : Continuous (Matrix.of : _ → Matrix ι ι ℝ))).continuousAt.comp
    (huV_sm.continuousOn.continuousAt (hV_open.mem_nhds hy₀V))).eventually (Ioi_mem_nhds
      (by change (0 : ℝ) < (Matrix.of (u y₀)).det; rw [hu_mat₀, Matrix.det_one]; exact one_pos))
  have hV_sol : ∀ᶠ y in 𝓝 y₀, y ∈ T ∧ y ∈ V ∧ HasFDerivAt u (f (y, u y)) y :=
    (isOpen_interior.eventually_mem hy₀T).and ((hV_open.eventually_mem hy₀V).mono fun y hy ↦
      ⟨hy, husol y hy⟩)
  obtain ⟨R, hR, hball⟩ :=
    Metric.mem_nhds_iff.mp (hV_sol.and (hdet_pos.and (hsymm.eventually hskew)))
  have horth_ball : ∀ y ∈ Metric.ball y₀ R, Matrix.of (u y) ∈ Matrix.orthogonalGroup ι ℝ := by
    intro y hy; rw [Matrix.mem_orthogonalGroup_iff]; refine Matrix.ext fun i j ↦ ?_
    let g : E → ℝ := fun z ↦ ∑ k : ι, u z i k * u z j k
    have hfd_g (z) (hz : z ∈ Metric.ball y₀ R) := HasFDerivAt.fun_sum (u := Finset.univ)
      fun k _ ↦ ((proj₂ ι i k).hasFDerivAt.comp z (hball hz).1.2.2).fun_mul
        ((proj₂ ι j k).hasFDerivAt.comp z (hball hz).1.2.2)
    have hfderiv_zero : (Metric.ball y₀ R).EqOn (fderiv ℝ g) 0 := fun z hz ↦ by
      have hg' : HasFDerivAt g _ z := hfd_g z hz; rw [hg'.fderiv]; ext v
      simp only [sum_apply, add_apply, smul_apply, Function.comp_apply, proj₂,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, f, frobMulCLM_apply,
        smul_eq_mul, Pi.zero_apply, zero_apply]
      have hsk (r s : ι) : S z s r v = -S z r s v := by
        simp only [S, oneFormToCLM_apply_vec, RoughForm.inChartAt_apply]
        rw [(hball hz).2.2 r s, ContinuousAlternatingMap.neg_apply]
      rw [Finset.sum_add_distrib]; simp_rw [Finset.mul_sum]; conv_lhs => lhs; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun r _ ↦ by rw [hsk k r]; ring
    have hconst := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball y₀ R).isPreconnected
      (fun z hz ↦ (hfd_g z hz).differentiableAt.differentiableWithinAt) hfderiv_zero hy
      (Metric.mem_ball_self hR)
    simpa only [g, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Function.comp_apply,
      proj₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using hconst.trans
      (by simp [g, show ∀ a b, u y₀ a b = (1 : Matrix ι ι ℝ) a b from fun a b ↦
        congr_arg (fun N : Matrix ι ι ℝ ↦ N a b) hu_mat₀, Matrix.one_apply] :
        g y₀ = (1 : Matrix ι ι ℝ) i j)
  refine ⟨R, u, hR, fun y hy ↦ (hball hy).1.1, hu_mat₀,
    huV_sm.mono fun y hy ↦ (hball hy).1.2.1, fun y hy ↦ ⟨?_, fun i j v ↦ ?_⟩⟩
  · rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨horth_ball y hy, (sq_eq_one_iff.mp ?_).resolve_right
      (ne_of_gt (lt_trans (by norm_num : (-1 : ℝ) < 0) (hball hy).2.1))⟩
    simpa only [pow_two, star_trivial] using (Matrix.det_of_mem_unitary (horth_ball y hy)).1
  · have hcomp : HasFDerivAt (fun z ↦ u z i j) _ y :=
      (proj₂ ι i j).hasFDerivAt.comp y (hball hy).1.2.2
    rw [hcomp.fderiv]; simp [proj₂, f, frobMulCLM_apply, S, oneFormToCLM_apply_vec]

omit [I.Boundaryless] in
private lemma exists_chart_cutoff_lift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : M} {R : ℝ} (hR : 0 < R)
    (hball_T : Metric.ball (extChartAt I x₀ x₀) R ⊆ interior (extChartAt I x₀).target)
    {u : E → F} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (Metric.ball (extChartAt I x₀ x₀) R)) :
    ∃ uM : M → F, ContMDiff I 𝓘(ℝ, F) (⊤ : ℕ∞) uM ∧
      ∀ᶠ x in 𝓝 x₀, x ∈ (extChartAt I x₀).source ∧
        extChartAt I x₀ x ∈ Metric.ball (extChartAt I x₀ x₀) (R / 4) ∧
        uM x = u (extChartAt I x₀ x) ∧ (∀ᶠ z in 𝓝 x, uM z = u (extChartAt I x₀ z)) := by
  classical
  let y₀ : E := extChartAt I x₀ x₀
  let b : ContDiffBump y₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let w : E → F := fun y ↦ if y ∈ Metric.ball y₀ R then b y • u y else 0
  have hb_sub : Metric.closedBall y₀ b.rOut ⊆ Metric.ball y₀ R := fun y hy ↦ Metric.mem_ball.mpr
    (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by change R / 2 < R; linarith))
  have hw_tsupp : tsupport w ⊆ Metric.closedBall y₀ b.rOut := closure_minimal (fun y hy ↦
    b.tsupport_eq ▸ subset_tsupport _ fun hb0 ↦ hy (by dsimp [w]; split_ifs <;> simp [hb0]))
    Metric.isClosed_closedBall
  have hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_iff_contDiffAt.mpr fun y ↦ by
    by_cases hy : y ∈ Metric.ball y₀ R
    · exact (b.contDiffAt.smul (hu.contDiffAt (Metric.isOpen_ball.mem_nhds
        hy))).congr_of_eventuallyEq (eventually_of_mem (Metric.isOpen_ball.mem_nhds hy)
          fun _ _ ↦ by dsimp [w]; split_ifs; rfl)
    · exact contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
        ((isClosed_tsupport w).isOpen_compl.mem_nhds fun hyw ↦ hy (hb_sub (hw_tsupp hyw)))
        fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz)
  obtain ⟨uM, huM_sm, -, -, huM_eq⟩ := TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq
    hw_smooth ((isCompact_closedBall y₀ b.rOut).of_isClosed_subset (isClosed_tsupport w) hw_tsupp)
    (hw_tsupp.trans (hb_sub.trans (hball_T.trans interior_subset)))
  have huM_nhds : ∀ᶠ x in 𝓝 x₀, x ∈ (extChartAt I x₀).source ∧
      extChartAt I x₀ x ∈ Metric.ball y₀ (R / 4) ∧ uM x = u (extChartAt I x₀ x) := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) x₀, (continuousAt_extChartAt (I := I) x₀
      ).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : 0 < R / 4)))]
      with x hx1 hx2
    have hx_mem : extChartAt I x₀ x ∈ Metric.ball y₀ R :=
      Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hx2) (by linarith))
    have huM_x : uM x = w (extChartAt I x₀ x) := by
      simpa only [(extChartAt I x₀).left_inv hx1] using
        huM_eq (extChartAt I x₀ x) (interior_subset (hball_T hx_mem))
    refine ⟨hx1, hx2, ?_⟩
    rw [huM_x]; dsimp only [w]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_mem h,
      b.one_of_mem_closedBall (le_of_lt (Metric.mem_ball.mp hx2)), one_smul]
  refine ⟨uM, huM_sm, ?_⟩
  filter_upwards [huM_nhds, huM_nhds.eventually_nhds] with x hx hzx
  exact ⟨hx.1, hx.2.1, hx.2.2, hzx.mono fun _ hz ↦ hz.2.2⟩

/-- **Local Frobenius integrability of flat skew-symmetric connections** (local germ version). -/
theorem exists_eventually_pureGauge_of_eventually_isFlat [DecidableEq ι]
    (ω : Matrix ι ι (SmoothForm I M ℝ 1)) (x₀ : M)
    (hskew : ∀ᶠ x in 𝓝 x₀, ∀ i j, (ω j i).1 x = -(ω i j).1 x)
    (hflat : ∀ᶠ x in 𝓝 x₀, ∀ i j, (curvature ω i j).1 x = 0) :
    ∃ H : Matrix ι ι (SmoothForm I M ℝ 0), evalZeroMatrix H x₀ = 1 ∧
      ∀ᶠ x in 𝓝 x₀, evalZeroMatrix H x ∈ Matrix.specialOrthogonalGroup ι ℝ ∧
        (∀ i j, (matDiff H i j).1 x = (matWedge H ω i j).1 x) ∧
        (∀ i j, (ω i j).1 x = (pureGaugeConn H i j).1 x) := by
  let y₀ : E := extChartAt I x₀ x₀
  obtain ⟨R, u, hR, hball_T, hu₀, hu_sm, hu_sol⟩ :=
    exists_chart_specialOrthogonal_solution ω x₀ hskew hflat
  obtain ⟨uM, huM_sm, huM_nhds⟩ := exists_chart_cutoff_lift (x₀ := x₀) hR hball_T hu_sm
  have hH_sm : ∀ i j, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ Matrix.of (uM x) i j) :=
    fun i j ↦ (proj₂ ι i j).contMDiff.comp huM_sm
  let H₀ : Matrix ι ι (SmoothForm I M ℝ 0) := ofMatrixFun (fun x ↦ Matrix.of (uM x)) hH_sm
  have hH₀_x₀ : evalZeroMatrix H₀ x₀ = 1 := by
    rw [evalZeroMatrix_ofMatrixFun]; rcases huM_nhds.self_of_nhds with ⟨_, _, hx₀, _⟩
    rw [show Matrix.of (uM x₀) = Matrix.of (u (extChartAt I x₀ x₀)) by rw [hx₀]]; exact hu₀
  refine ⟨H₀, hH₀_x₀, ?_⟩
  filter_upwards [huM_nhds] with x ⟨hx_src, hx_ball4, hx_eq, hx_nhds_eq⟩
  have hx_ball : extChartAt I x₀ x ∈ Metric.ball y₀ R :=
    Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hx_ball4) (by linarith))
  have hSO : evalZeroMatrix H₀ x ∈ Matrix.specialOrthogonalGroup ι ℝ := by
    rw [evalZeroMatrix_ofMatrixFun]; simpa only [hx_eq] using (hu_sol _ hx_ball).1
  have hdiff : ∀ i j, (matDiff H₀ i j).1 x = (matWedge H₀ ω i j).1 x := fun i j ↦ by
    rw [← (RoughForm.inChartAt_chart_eq_iff (α := x₀) hx_src)]; ext v
    rw [show v = ![v 0] from funext fun r ↦ by fin_cases r; rfl]
    let fc : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯ := ⟨fun z ↦ Matrix.of (uM z) i j, hH_sm i j⟩
    have hLHS := inChartAt_mextDeriv_ofFunction_eq fc hx_src (hball_T hx_ball)
      (g := fun y ↦ u y i j) (hx_nhds_eq.mono fun z hz ↦ show fc z = u (extChartAt I x₀ z) i j from
        congr_arg (fun A : ι → ι → ℝ ↦ A i j) hz) (v 0)
    have hRHS : RoughForm.inChartAt (matWedge H₀ ω i j).1 x₀ (extChartAt I x₀ x) ![v 0] =
        fderiv ℝ (fun y ↦ u y i j) (extChartAt I x₀ x) (v 0) := by
      rw [(hu_sol (extChartAt I x₀ x) hx_ball).2 i j (v 0),
        inChartAt_matWedge_zero_one_apply H₀ ω hx_src i j (v 0)]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show (H₀ i k).1 x 0 = u (extChartAt I x₀ x) i k from by
          change evalZeroMatrix H₀ x i k = _; rw [evalZeroMatrix_ofMatrixFun]
          exact congr_arg (fun A : ι → ι → ℝ ↦ A i k) hx_eq]
    rw [matDiff_apply, show H₀ i j = SmoothForm.ofFunction fc from rfl]; exact hLHS.trans hRHS.symm
  refine ⟨hSO, hdiff, fun i j ↦ ?_⟩
  rw [pureGaugeConn_def, matWedge_apply, ← matVecWedge_apply H₀ᵀ (fun k ↦ matDiff H₀ k j) i]
  exact transpose_matVecWedge_eq ((Matrix.mem_orthogonalGroup_iff' ι ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp hSO).1) (fun k ↦ by
      rw [hdiff k j, matWedge_apply, matVecWedge_apply] :
      ∀ k, (matDiff H₀ k j).1 x = (matVecWedge H₀ (fun r ↦ ω r j) k).1 x) i

/-- **Local Frobenius integrability of flat skew-symmetric connections**. -/
theorem exists_eventually_pureGauge_of_isFlat [DecidableEq ι]
    (ω : Matrix ι ι (SmoothForm I M ℝ 1)) (hskew : IsSkewForm ω) (hflat : IsFlat ω) (x₀ : M) :
    ∃ H : Matrix ι ι (SmoothForm I M ℝ 0), evalZeroMatrix H x₀ = 1 ∧
      ∀ᶠ x in 𝓝 x₀, evalZeroMatrix H x ∈ Matrix.specialOrthogonalGroup ι ℝ ∧
        (∀ i j, (matDiff H i j).1 x = (matWedge H ω i j).1 x) ∧
        (∀ i j, (ω i j).1 x = (pureGaugeConn H i j).1 x) :=
  exists_eventually_pureGauge_of_eventually_isFlat ω x₀
    (Eventually.of_forall fun _ i j ↦ by rw [isSkewForm_iff.mp hskew i j]; rfl)
    (Eventually.of_forall fun _ _ _ ↦ by rw [isFlat_iff.mp hflat]; rfl)

/-- **Local Poincaré integrability of compatible Cartan coframes** (local germ version). -/
theorem exists_eventually_pureGaugeCoframe_of_eventually_isCompatible [DecidableEq ι]
    (e : ι → SmoothForm I M ℝ 1) (ω : Matrix ι ι (SmoothForm I M ℝ 1)) (x₀ : M)
    (hskew : ∀ᶠ x in 𝓝 x₀, ∀ i j, (ω j i).1 x = -(ω i j).1 x)
    (htors : ∀ᶠ x in 𝓝 x₀, ∀ i, (torsion e ω i).1 x = 0)
    (hflat : ∀ᶠ x in 𝓝 x₀, ∀ i j, (curvature ω i j).1 x = 0) :
    ∃ (H : Matrix ι ι (SmoothForm I M ℝ 0)) (φ : ι → SmoothForm I M ℝ 0),
      evalZeroMatrix H x₀ = 1 ∧ (∀ i, (φ i).1 x₀ 0 = 0) ∧
      ∀ᶠ x in 𝓝 x₀, evalZeroMatrix H x ∈ Matrix.specialOrthogonalGroup ι ℝ ∧
        (∀ i j, (ω i j).1 x = (pureGaugeConn H i j).1 x) ∧
        (∀ i, (e i).1 x = (pureGaugeCoframe H φ i).1 x) := by
  have _ : IsManifold I ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) M :=
    IsManifold.of_le (n := (⊤ : ℕ∞)) (by rw [← WithTop.coe_one, ← WithTop.coe_add, top_add])
  obtain ⟨H, hHx₀, hH_nhds⟩ := exists_eventually_pureGauge_of_eventually_isFlat ω x₀ hskew hflat
  let η : ι → SmoothForm I M ℝ 1 := matVecWedge H e
  have hdη_nhds : ∀ᶠ x in 𝓝 x₀, ∀ i, (mextDerivₗ I 1 (η i)).1 x = 0 := by
    filter_upwards [hH_nhds, htors] with x hx htx i
    have hi := congr_fun (vecDiff_matVecWedge_zero_one H e) i; rw [vecDiff_apply] at hi
    rw [hi, Pi.add_apply, SmoothForm.add_toRoughForm, Pi.add_apply,
      matVecWedge_one_one_eq_of_eq_at hx.2.1 i]
    ext v; rw [show v = ![v 0, v 1] from funext fun r ↦ by fin_cases r <;> rfl,
      ContinuousAlternatingMap.add_apply, matVecWedge_apply, matVecWedge_apply,
      sum_smoothForm_apply, sum_smoothForm_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have htk := congr_arg (fun L : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ ↦ L ![v 0, v 1]) (htx k)
    simp only [torsion_apply, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at htk
    rw [wedge_zero_two_apply, wedge_zero_two_apply, ← mul_add, add_comm, vecDiff_apply, htk,
      mul_zero]
  let y₀ : E := extChartAt I x₀ x₀; let T : Set E := interior (extChartAt I x₀).target
  have hy₀T : y₀ ∈ T := mem_interior_iff_mem_nhds.mpr (extChartAt_target_mem_nhds x₀)
  have hsymm : Filter.Tendsto (extChartAt I x₀).symm (𝓝 y₀) (𝓝 x₀) := by
    simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm x₀).tendsto
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_interior.eventually_mem hy₀T).and (hsymm.eventually hdη_nhds))
  have hball_T : Metric.ball y₀ R ⊆ T := fun y hy ↦ (hball hy).1
  have hex_i : ∀ i : ι, ∃ g_i : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) g_i (Metric.ball y₀ R) ∧
      g_i y₀ = 0 ∧ ∀ y ∈ Metric.ball y₀ R,
        extDeriv (fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (g_i z)) y =
          RoughForm.inChartAt (η i).1 x₀ y := fun i ↦ by
    have hη_closed : ∀ y ∈ Metric.ball y₀ R, extDeriv (RoughForm.inChartAt (η i).1 x₀) y = 0 :=
      fun y hy ↦ by
        rw [← (((η i).isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq_extDeriv x₀
          (hball_T hy))]; ext _
        rw [← mextDerivₗ_apply (I := I) (k := 1), RoughForm.inChartAt_apply, (hball hy).2 i]; rfl
    obtain ⟨α_i, hα_sm, hα_y₀, hα_deriv⟩ := ((convex_ball y₀ R).starConvex
      (Metric.mem_ball_self hR)).exists_contDiffOn_forall_extDeriv_eq Metric.isOpen_ball
      (n := 0) (r := (⊤ : ℕ∞)) le_top
      (((η i).isSmoothForm.contDiffOn_inChartAt_interior_target x₀).mono hball_T) hη_closed
    let ev0 := (ContinuousAlternatingMap.constOfIsEmptyLIE (𝕜 := ℝ) (E := E) (ι := Fin 0)
      (F := ℝ)).symm.toContinuousLinearEquiv
    refine ⟨fun z ↦ ev0 (α_i z), ev0.contDiff.comp_contDiffOn hα_sm, by simp [hα_y₀],
      fun y hy ↦ ?_⟩
    rw [show (fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (ev0 (α_i z))) = α_i
      from funext fun z ↦ by ext a; simp [ev0, Subsingleton.elim a 0]]; exact hα_deriv y hy
  choose g hg_sm hg_y₀ hg_deriv using hex_i
  choose f hf_sm hf_nhds using fun i ↦ exists_chart_cutoff_lift (x₀ := x₀) hR hball_T (hg_sm i)
  let φ : ι → SmoothForm I M ℝ 0 := ofVectorFun (fun x i ↦ f i x) fun i ↦ hf_sm i
  have hφ_x₀ : ∀ i, (φ i).1 x₀ 0 = 0 := fun i ↦ by
    rcases (hf_nhds i).self_of_nhds with ⟨_, _, hx₀, _⟩
    let fc : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯ := ⟨fun x ↦ f i x, hf_sm i⟩
    rw [show φ i = SmoothForm.ofFunction fc from rfl, ofFunction_eval fc x₀ 0]
    exact hx₀.trans (hg_y₀ i)
  refine ⟨H, φ, hHx₀, hφ_x₀, ?_⟩
  filter_upwards [hH_nhds, eventually_all.mpr hf_nhds] with x hxH hfx
  refine ⟨hxH.1, hxH.2.2, fun i ↦ ?_⟩
  have heq_vec (k : ι) : (vecDiff φ k).1 x = (η k).1 x := by
    rcases hfx k with ⟨hx_src, hx_ball4, _, hfz⟩
    have hx_ball : extChartAt I x₀ x ∈ Metric.ball y₀ R :=
      Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hx_ball4) (by linarith))
    let fc : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯ := ⟨fun z ↦ f k z, hf_sm k⟩
    rw [← (RoughForm.inChartAt_chart_eq_iff (α := x₀) hx_src)]; ext v
    rw [show v = ![v 0] from funext fun r ↦ by fin_cases r; rfl, vecDiff_apply,
      show φ k = SmoothForm.ofFunction fc from rfl,
      inChartAt_mextDeriv_ofFunction_eq fc hx_src (hball_T hx_ball) hfz (v 0),
      ← hg_deriv k (extChartAt I x₀ x) hx_ball, extDeriv_constOfIsEmpty_apply
        (((hg_sm k).contDiffAt (Metric.isOpen_ball.mem_nhds hx_ball)).differentiableAt (by simp))
        (v 0)]
  exact transpose_matVecWedge_eq ((Matrix.mem_orthogonalGroup_iff' ι ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp hxH.1).1) heq_vec i

/-- **Local Poincaré integrability of compatible Cartan coframes**. -/
theorem exists_eventually_pureGaugeCoframe_of_isCompatible [DecidableEq ι]
    (e : ι → SmoothForm I M ℝ 1) (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (hskew : IsSkewForm ω) (hcomp : IsCompatible e ω) (x₀ : M) :
    ∃ (H : Matrix ι ι (SmoothForm I M ℝ 0)) (φ : ι → SmoothForm I M ℝ 0),
      evalZeroMatrix H x₀ = 1 ∧ (∀ i, (φ i).1 x₀ 0 = 0) ∧
      ∀ᶠ x in 𝓝 x₀, evalZeroMatrix H x ∈ Matrix.specialOrthogonalGroup ι ℝ ∧
        (∀ i j, (ω i j).1 x = (pureGaugeConn H i j).1 x) ∧
        (∀ i, (e i).1 x = (pureGaugeCoframe H φ i).1 x) :=
  let ⟨htors, hflat⟩ := isCompatible_iff.mp hcomp
  exists_eventually_pureGaugeCoframe_of_eventually_isCompatible e ω x₀
    (Eventually.of_forall fun _ i j ↦ by rw [isSkewForm_iff.mp hskew i j]; rfl)
    (Eventually.of_forall fun _ i ↦ by rw [htors]; rfl)
    (Eventually.of_forall fun _ i j ↦ by rw [hflat]; rfl)

end LocalFrobeniusAndPoincare

/-! ### Non-trivial `SO(2)` and `SO(3)` Maurer–Cartan witnesses -/

section RotationWitnesses
/-- Planar rotation matrix `R(θ) ∈ SO(2)` for a real angle `θ : ℝ`. -/
noncomputable def so2RotationMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]
theorem so2RotationMatrix_def (θ : ℝ) : so2RotationMatrix θ =
    Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by rfl
@[simp] theorem so2RotationMatrix_mem_specialOrthogonalGroup (θ : ℝ) :
    so2RotationMatrix θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [so2RotationMatrix_def, Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨rfl, ?_, ?_⟩ <;> simp [Real.cos_sq_add_sin_sq]

/-- Planar `SO(2)`-valued matrix `0`-form generated by a smooth angle field `θ : C^∞⟮I, M; ℝ⟯`. -/
noncomputable def so2RotationForm {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] (θ : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) :
    Matrix (Fin 2) (Fin 2) (SmoothForm I M ℝ 0) :=
  ofMatrixFun (fun x ↦ so2RotationMatrix (θ x)) fun i j ↦ by
    have hc := (Real.contDiff_cos (n := (⊤ : ℕ∞))).contMDiff.comp θ.contMDiff
    have hs := (Real.contDiff_sin (n := (⊤ : ℕ∞))).contMDiff.comp θ.contMDiff
    fin_cases i <;> fin_cases j <;> first | exact hc | exact hs | exact hs.neg

section SO2Witness
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
@[simp, grind =] theorem evalZeroMatrix_so2RotationForm (θ : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) (x : M) :
    evalZeroMatrix (so2RotationForm θ) x = so2RotationMatrix (θ x) :=
  evalZeroMatrix_ofMatrixFun _ _ x
theorem isOrthogonalMatrixForm_so2RotationForm (θ : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) :
    IsOrthogonalMatrixForm (so2RotationForm θ) := IsOrthogonalMatrixForm.ofMatrixFun _ fun _ ↦
  (Matrix.mem_specialOrthogonalGroup_iff.mp (so2RotationMatrix_mem_specialOrthogonalGroup _)).1
private lemma mextDerivₗ_ofFunction_comp_trig (θ : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) {g g' : ℝ → ℝ}
    (fg fg' : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) (hfg : (fg : M → ℝ) = fun x ↦ g (θ x))
    (hfg' : (fg' : M → ℝ) = fun x ↦ g' (θ x)) (hd : ∀ t : ℝ, HasDerivAt g (g' t) t) :
    mextDerivₗ I 0 (SmoothForm.ofFunction fg) = SmoothForm.wedge (SmoothForm.ofFunction fg')
      (mextDerivₗ I 0 (SmoothForm.ofFunction θ) : SmoothForm I M ℝ 1) :=
  SmoothBundleForm.ext fun x v ↦ by
    rw [show v = ![v 0] from funext fun r ↦ by fin_cases r; rfl, mextDerivₗ_apply,
      SmoothForm.coe_ofFunction, hfg, mextDeriv_ofFunction_comp_of_hasDerivAt
        (θ.contMDiff.mdifferentiableAt (by simp)) (hd (θ x)), ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, wedge_zero_one_apply, ofFunction_eval _ x 0, hfg', mextDerivₗ_apply,
      SmoothForm.coe_ofFunction]

/-- Explicit `𝔰𝔬(2)` formula: `pureGaugeConn (so2RotationForm θ) = J₂ (-dθ)`. -/
theorem pureGaugeConn_so2RotationForm (θ : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) :
    pureGaugeConn (so2RotationForm θ) =
      (finTwoSkewFormEquiv (-mextDerivₗ I 0 (SmoothForm.ofFunction θ))).1 := by
  let fc : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯ :=
    ⟨fun x ↦ Real.cos (θ x), (Real.contDiff_cos (n := (⊤ : ℕ∞))).contMDiff.comp θ.contMDiff⟩
  let fs : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯ :=
    ⟨fun x ↦ Real.sin (θ x), (Real.contDiff_sin (n := (⊤ : ℕ∞))).contMDiff.comp θ.contMDiff⟩
  let negfs : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯ := ⟨fun x ↦ -Real.sin (θ x), fs.contMDiff.neg⟩
  let c := SmoothForm.ofFunction fc; let s := SmoothForm.ofFunction fs
  let dθ : SmoothForm I M ℝ 1 := mextDerivₗ I 0 (SmoothForm.ofFunction θ)
  have hdc : mextDerivₗ I 0 c = -SmoothForm.wedge s dθ :=
    (mextDerivₗ_ofFunction_comp_trig θ fc negfs rfl rfl Real.hasDerivAt_cos).trans <|
      SmoothBundleForm.ext fun x v ↦ by
        rw [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
          wedge_zero_one_apply, wedge_zero_one_apply, ofFunction_eval, ofFunction_eval]
        exact neg_mul _ _
  have hds : mextDerivₗ I 0 s = SmoothForm.wedge c dθ :=
    mextDerivₗ_ofFunction_comp_trig θ fs fc rfl rfl Real.hasDerivAt_sin
  have heq {a b : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯} (h : (a : M → ℝ) = b) :
      SmoothForm.ofFunction a = SmoothForm.ofFunction b :=
    SmoothBundleForm.ext fun x _ ↦ by rw [ofFunction_eval, ofFunction_eval, h]
  have h00 : so2RotationForm θ 0 0 = c := by rw [so2RotationForm, ofMatrixFun_apply]; exact heq rfl
  have h10 : so2RotationForm θ 1 0 = s := by rw [so2RotationForm, ofMatrixFun_apply]; exact heq rfl
  have h11 : so2RotationForm θ 1 1 = c := by rw [so2RotationForm, ofMatrixFun_apply]; exact heq rfl
  have h01 : so2RotationForm θ 0 1 = -s :=
    (show so2RotationForm θ 0 1 = SmoothForm.ofFunction negfs by
      rw [so2RotationForm, ofMatrixFun_apply]; exact heq rfl).trans <|
      SmoothBundleForm.ext fun x _ ↦ by
        rw [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
          ofFunction_eval, ofFunction_eval]; rfl
  refine Matrix.ext fun i j ↦ ?_
  rw [pureGaugeConn_apply, Fin.sum_univ_two, finTwoSkewFormEquiv_apply]
  fin_cases i <;> fin_cases j <;> refine SmoothBundleForm.ext fun x v ↦ ?_ <;>
    (dsimp; simp only [h00, h01, h10, h11, map_neg, neg_neg, hdc, hds, LinearMap.neg_apply,
      SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
      wedge_zero_one_apply, show c.1 x 0 = Real.cos (θ x) from ofFunction_eval fc x 0,
      show s.1 x 0 = Real.sin (θ x) from ofFunction_eval fs x 0]
     have htrig : Real.cos (θ x) ^ 2 * dθ.1 x v + Real.sin (θ x) ^ 2 * dθ.1 x v = dθ.1 x v :=
       by rw [← add_mul, Real.cos_sq_add_sin_sq, one_mul]
     linarith [htrig])
theorem isSkewForm_pureGaugeConn_so2RotationForm (θ : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) :
    IsSkewForm (pureGaugeConn (so2RotationForm θ)) :=
  isSkewForm_pureGaugeConn (isOrthogonalMatrixForm_so2RotationForm θ)
theorem isFlat_pureGaugeConn_so2RotationForm (θ : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) :
    IsFlat (pureGaugeConn (so2RotationForm θ)) :=
  isFlat_pureGaugeConn (isOrthogonalMatrixForm_so2RotationForm θ)
end SO2Witness

/-- Concrete non-trivial `SO(2)` witness on `ℝ`: `pureGaugeConn (so2RotationForm id) ≠ 0`. -/
theorem so2RotationForm_id_pureGaugeConn_ne_zero :
    IsSkewForm (pureGaugeConn (so2RotationForm (I := 𝓘(ℝ, ℝ)) (M := ℝ) ContMDiffMap.id)) ∧
    IsFlat (pureGaugeConn (so2RotationForm (I := 𝓘(ℝ, ℝ)) (M := ℝ) ContMDiffMap.id)) ∧
    pureGaugeConn (so2RotationForm (I := 𝓘(ℝ, ℝ)) (M := ℝ) ContMDiffMap.id) ≠ 0 := by
  refine ⟨isSkewForm_pureGaugeConn_so2RotationForm _, isFlat_pureGaugeConn_so2RotationForm _, ?_⟩
  intro h0; let v₁ : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
  have h01 := congr_arg (fun A : Matrix (Fin 2) (Fin 2) (SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1) ↦
    (A 0 1).1 (0 : ℝ) ![v₁]) h0
  rw [pureGaugeConn_so2RotationForm, finTwoSkewFormEquiv_apply] at h01; dsimp at h01
  rw [mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero, mvfderiv,
    show (ContMDiffMap.id : ℝ → ℝ) = id from rfl,
    ((hasFDerivAt_id (0 : ℝ)).hasMFDerivAt).mfderiv] at h01
  change -(ContinuousLinearMap.id ℝ ℝ v₁) = (0 : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1).1 0 ![v₁] at h01
  simp [v₁] at h01

/-- Elementary rotation matrix about the `z`-axis in `SO(3)`. -/
noncomputable def so3ZRotationMatrix (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos α, -Real.sin α, 0], ![Real.sin α, Real.cos α, 0], ![0, 0, 1]]
/-- Elementary rotation matrix about the `x`-axis in `SO(3)`. -/
noncomputable def so3XRotationMatrix (β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, Real.cos β, -Real.sin β], ![0, Real.sin β, Real.cos β]]
theorem so3ZRotationMatrix_def (α : ℝ) : so3ZRotationMatrix α =
    Matrix.of ![![Real.cos α, -Real.sin α, 0], ![Real.sin α, Real.cos α, 0], ![0, 0, 1]] := by rfl
theorem so3XRotationMatrix_def (β : ℝ) : so3XRotationMatrix β =
    Matrix.of ![![1, 0, 0], ![0, Real.cos β, -Real.sin β], ![0, Real.sin β, Real.cos β]] := by rfl
@[simp] theorem so3ZRotationMatrix_mem_specialOrthogonalGroup (α : ℝ) :
    so3ZRotationMatrix α ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr <|
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [so3ZRotationMatrix_def,
      Matrix.mul_apply, Fin.sum_univ_three, ← pow_two, Real.cos_sq_add_sin_sq, mul_comm],
    by rw [Matrix.det_fin_three]; simp [so3ZRotationMatrix_def]
       nlinarith [Real.cos_sq_add_sin_sq α]⟩
@[simp] theorem so3XRotationMatrix_mem_specialOrthogonalGroup (β : ℝ) :
    so3XRotationMatrix β ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr <|
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [so3XRotationMatrix_def,
      Matrix.mul_apply, Fin.sum_univ_three, ← pow_two, Real.cos_sq_add_sin_sq, mul_comm],
    by rw [Matrix.det_fin_three]; simp [so3XRotationMatrix_def]
       nlinarith [Real.cos_sq_add_sin_sq β]⟩

/-- Smooth two-axis Euler rotation field `R_z(α) R_x(β)` in `SO(3)` over `M`. -/
noncomputable def so3EulerRotationForm {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] (α β : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) :
    Matrix (Fin 3) (Fin 3) (SmoothForm I M ℝ 0) :=
  ofMatrixFun (fun x ↦ so3ZRotationMatrix (α x) * so3XRotationMatrix (β x)) fun i j ↦ by
    have hc (γ : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) :=
      (Real.contDiff_cos (n := (⊤ : ℕ∞))).contMDiff.comp γ.contMDiff
    have hs (γ : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) :=
      (Real.contDiff_sin (n := (⊤ : ℕ∞))).contMDiff.comp γ.contMDiff
    have hZ (r s : Fin 3) : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ so3ZRotationMatrix (α x) r s) := by
      fin_cases r <;> fin_cases s <;>
        first | exact hc α | exact hs α | exact (hs α).neg | exact contMDiff_const
    have hX (r s : Fin 3) : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ so3XRotationMatrix (β x) r s) := by
      fin_cases r <;> fin_cases s <;>
        first | exact hc β | exact hs β | exact (hs β).neg | exact contMDiff_const
    simpa only [Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply] using
      ContMDiff.sum fun k _ ↦ (hZ i k).mul (hX k j)

section SO3Witness
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
@[simp, grind =] theorem evalZeroMatrix_so3EulerRotationForm (α β : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯)
    (x : M) : evalZeroMatrix (so3EulerRotationForm α β) x =
      so3ZRotationMatrix (α x) * so3XRotationMatrix (β x) := evalZeroMatrix_ofMatrixFun _ _ x
theorem evalZeroMatrix_so3EulerRotationForm_mem_specialOrthogonalGroup
    (α β : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) (x : M) :
    evalZeroMatrix (so3EulerRotationForm α β) x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  evalZeroMatrix_so3EulerRotationForm α β x ▸ Submonoid.mul_mem _
    (so3ZRotationMatrix_mem_specialOrthogonalGroup _)
    (so3XRotationMatrix_mem_specialOrthogonalGroup _)
theorem isOrthogonalMatrixForm_so3EulerRotationForm (α β : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) :
    IsOrthogonalMatrixForm (so3EulerRotationForm α β) :=
  IsOrthogonalMatrixForm.ofMatrixFun _ fun x ↦ (Matrix.mem_specialOrthogonalGroup_iff.mp
    (Submonoid.mul_mem _ (so3ZRotationMatrix_mem_specialOrthogonalGroup (α x))
      (so3XRotationMatrix_mem_specialOrthogonalGroup (β x)))).1
theorem isSkewForm_pureGaugeConn_so3EulerRotationForm (α β : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) :
    IsSkewForm (pureGaugeConn (so3EulerRotationForm α β)) :=
  isSkewForm_pureGaugeConn (isOrthogonalMatrixForm_so3EulerRotationForm α β)
theorem isFlat_pureGaugeConn_so3EulerRotationForm (α β : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯) :
    IsFlat (pureGaugeConn (so3EulerRotationForm α β)) :=
  isFlat_pureGaugeConn (isOrthogonalMatrixForm_so3EulerRotationForm α β)
end SO3Witness

-- Non-abelian `SO(3)` Maurer–Cartan witness on `ℝ × ℝ`: taking `α(x, y) = x` and `β(x, y) = y`,
-- `ω = pureGaugeConn (so3EulerRotationForm α β)` is skew-symmetric and flat with `ω ∧ₘ ω ≠ 0`.
example :
    let α : C^(⊤ : ℕ∞)⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯ := ⟨Prod.fst, contDiff_fst.contMDiff⟩
    let β : C^(⊤ : ℕ∞)⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯ := ⟨Prod.snd, contDiff_snd.contMDiff⟩
    let ω := pureGaugeConn (so3EulerRotationForm α β)
    IsSkewForm ω ∧ IsFlat ω ∧ matWedge ω ω ≠ 0 := by
  intro α β ω; have hskew := isSkewForm_pureGaugeConn_so3EulerRotationForm α β
  refine ⟨hskew, isFlat_pureGaugeConn_so3EulerRotationForm α β, fun hww ↦ ?_⟩
  let H := so3EulerRotationForm α β; let e₁ : ℝ × ℝ := (1, 0); let e₂ : ℝ × ℝ := (0, 1)
  have h02 := congr_arg (fun A : Matrix (Fin 3) (Fin 3) (SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 2) ↦
    (A 0 2).1 ((0 : ℝ), (0 : ℝ)) ![e₁, e₂]) hww
  have h00 : ω 0 0 = 0 := hskew.apply_self_eq_zero 0
  have h22 : ω 2 2 = 0 := hskew.apply_self_eq_zero 2
  rw [matWedge_apply, sum_smoothForm_apply, Fin.sum_univ_three, h00, h22, LinearMap.map_zero₂,
    map_zero, Matrix.zero_apply] at h02
  have heval (i j : Fin 3) (v : ℝ × ℝ) : (ω i j).1 ((0 : ℝ), (0 : ℝ)) ![v] = fderiv ℝ
      (fun p : ℝ × ℝ ↦ (so3ZRotationMatrix p.1 * so3XRotationMatrix p.2) i j) (0, 0) v := by
    have hH0 (a b : Fin 3) :
        (H a b).1 ((0 : ℝ), (0 : ℝ)) 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
      change evalZeroMatrix H ((0 : ℝ), (0 : ℝ)) a b = _
      rw [evalZeroMatrix_so3EulerRotationForm]; fin_cases a <;> fin_cases b <;>
        simp [α, β, so3ZRotationMatrix_def, so3XRotationMatrix_def, Matrix.mul_apply,
          Fin.sum_univ_three]
    dsimp only [ω]; rw [pureGaugeConn_apply, sum_smoothForm_apply, Finset.sum_congr rfl fun k _ ↦
      wedge_zero_one_apply (H k i) (mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 (H k j)) ((0 : ℝ), (0 : ℝ)) ![v],
      Finset.sum_eq_single i (fun k _ hki ↦ by rw [hH0 k i, Matrix.one_apply_ne hki, zero_mul])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), hH0 i i, Matrix.one_apply_eq, one_mul]
    exact (mextDerivₗ_zero_apply (H i j) ((0 : ℝ), (0 : ℝ)) v).trans <|
      (congr_arg (fun g : ℝ × ℝ → ℝ ↦ mvfderiv 𝓘(ℝ, ℝ × ℝ) g (0, 0) v) (funext fun p ↦ by
        change evalZeroMatrix H p i j = _; rw [evalZeroMatrix_so3EulerRotationForm]; rfl)).trans
        (mvfderiv_eq_fderiv_apply _ ((0 : ℝ), (0 : ℝ)) v)
  have htrig {a b : ℝ → ℝ} {a' b' : ℝ} (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0)
      (v : ℝ × ℝ) : fderiv ℝ (fun p : ℝ × ℝ ↦ a p.1 * b p.2) ((0 : ℝ), (0 : ℝ)) v =
        b 0 * (a' * v.1) + a 0 * (b' * v.2) := by
    rw [show (fun p : ℝ × ℝ ↦ a p.1 * b p.2) = (a ∘ Prod.fst) * (b ∘ Prod.snd) from rfl,
      ((ha.hasFDerivAt.comp ((0 : ℝ), (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).mul
        (hb.hasFDerivAt.comp ((0 : ℝ), (0 : ℝ))
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))).fderiv]; simp; ring
  have h01 (v : ℝ × ℝ) : (ω 0 1).1 ((0 : ℝ), (0 : ℝ)) ![v] = -v.1 := by
    rw [heval, show (fun p : ℝ × ℝ ↦ (so3ZRotationMatrix p.1 * so3XRotationMatrix p.2) 0 1) =
      fun p ↦ -Real.sin p.1 * Real.cos p.2 from funext fun p ↦ by simp [so3ZRotationMatrix_def,
        so3XRotationMatrix_def, Matrix.mul_apply, Fin.sum_univ_three],
      htrig (a := fun x ↦ -Real.sin x) (Real.hasDerivAt_sin 0).neg (Real.hasDerivAt_cos 0) v]; simp
  have h12 (v : ℝ × ℝ) : (ω 1 2).1 ((0 : ℝ), (0 : ℝ)) ![v] = -v.2 := by
    rw [heval, show (fun p : ℝ × ℝ ↦ (so3ZRotationMatrix p.1 * so3XRotationMatrix p.2) 1 2) =
      fun p ↦ -Real.cos p.1 * Real.sin p.2 from funext fun p ↦ by simp [so3ZRotationMatrix_def,
        so3XRotationMatrix_def, Matrix.mul_apply, Fin.sum_univ_three],
      htrig (a := fun x ↦ -Real.cos x) (Real.hasDerivAt_cos 0).neg (Real.hasDerivAt_sin 0) v]; simp
  change 0 + (SmoothForm.wedge (ω 0 1) (ω 1 2)).1 ((0 : ℝ), (0 : ℝ)) ![e₁, e₂] + 0 = 0 at h02
  rw [zero_add, add_zero, SmoothForm.wedge_apply_one_one (ω 0 1) (ω 1 2) (0, 0) e₁ e₂] at h02
  simp only [h01, h12] at h02; norm_num [e₁, e₂] at h02
end RotationWitnesses
end PaperLib.CartanConnection
