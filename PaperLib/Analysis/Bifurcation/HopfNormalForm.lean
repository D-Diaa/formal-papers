module

public import PaperLib.Analysis.Calculus.PeanoTaylor.Basic
public import PaperLib.Dynamics.PlanarPolynomial.EquilibriumClassification
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Canonical Hopf Normal Form and First Lyapunov Coefficient

Normal-form linear equivalence $S$ bringing a planar non-degenerate center Jacobian
($\det DF(x_0) > 0$, $\mathrm{tr}\,DF(x_0) = 0$) to skew-symmetric form
$\begin{pmatrix} 0 & -\omega \\ \omega & 0 \end{pmatrix}$, the first Lyapunov coefficient
$l_1(V, x_0)$ from Guckenheimer--Holmes (3.4.11), time-reversal sign flip, and Peano Taylor
jet identification for explicit cubic normal-form expansions.

## Main declarations

- `Bifurcation.hopfNormalFormLinearEquiv`: canonical orientation-fixing linear equivalence
  $S = \begin{pmatrix} m_{01} & 0 \\ -m_{00} & -\omega \end{pmatrix}$ conjugating a planar
  matrix $M$ with $\det M = \omega^2 > 0$ and $\mathrm{tr}\,M = 0$ to
  $\begin{pmatrix} 0 & -\omega \\ \omega & 0 \end{pmatrix}$.
- `Bifurcation.hopfNormalFormField`: conjugated normal-form vector field
  $\tilde{V}(y) = S^{-1} V(x_0 + S y)$ with its Fréchet derivative and $C^n$ transfer lemmas.
- `Bifurcation.hopfFirstLyapunov`: first Lyapunov coefficient $l_1(V, x_0)$ computed from the
  second- and third-order iterated Fréchet derivatives of `hopfNormalFormField`.
- `Bifurcation.hopfFirstLyapunov_neg_field`: exact sign-reversal identity
  $l_1(-V, x_0) = -l_1(V, x_0)$.
- `Bifurcation.hopfFirstLyapunov_eq_of_isLittleO`: Peano Taylor jet identification lemma equating
  $l_1(V, x_0)$ from any $o(\|y\|^3)$ cubic normal-form expansion.

## References

- J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations
  of Vector Fields*, Springer, 1983, §3.4, Eq. (3.4.11).
- L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Springer, 2001, §4.4.
-/

public section

open Asymptotics Filter Metric Set Topology

namespace Bifurcation

/-! ### 1. Canonical Hopf normal-form linear equivalence and normal field -/

private noncomputable def hopfNormalFormMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 0 1, 0; -M 0 0, -Real.sqrt M.det]

private lemma hopfNormalFormMatrix_det_eq {M : Matrix (Fin 2) (Fin 2) ℝ} :
    (hopfNormalFormMatrix M).det = -M 0 1 * Real.sqrt M.det := by
  simp [hopfNormalFormMatrix, Matrix.det_fin_two]

private lemma offDiag_mul_eq_of_det_pos_trace_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 < M.det) (htr : M.trace = 0) :
    M 0 1 * M 1 0 = -(M 0 0 ^ 2 + M.det) ∧ M 0 1 ≠ 0 := by
  have h11 : M 1 1 = -M 0 0 := by
    have ht := htr
    simp only [Matrix.trace_fin_two] at ht
    linarith
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = M.det := by
    simp [Matrix.det_fin_two]
  rw [h11] at hd
  have hprod : M 0 1 * M 1 0 = -(M 0 0 ^ 2 + M.det) := by linarith
  have hlt : M 0 1 * M 1 0 < 0 := by
    rw [hprod]
    linarith [sq_nonneg (M 0 0)]
  exact ⟨hprod, left_ne_zero_of_mul hlt.ne⟩

private lemma hopfNormalFormMatrix_det_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 < M.det) (htr : M.trace = 0) :
    (hopfNormalFormMatrix M).det ≠ 0 := by
  rw [hopfNormalFormMatrix_det_eq]
  exact mul_ne_zero (neg_ne_zero.mpr (offDiag_mul_eq_of_det_pos_trace_zero hdet htr).2)
    (Real.sqrt_pos.mpr hdet).ne'

/-- Canonical linear equivalence
$S = \begin{pmatrix} m_{01} & 0 \\ -m_{00} & -\omega \end{pmatrix}$ bringing a $2 \times 2$
real matrix $M$ with $\det M > 0$ and $\mathrm{tr}\,M = 0$ into skew-symmetric Hopf normal form
$\begin{pmatrix} 0 & -\omega \\ \omega & 0 \end{pmatrix}$ with $\omega = \sqrt{\det M} > 0$. -/
noncomputable def hopfNormalFormLinearEquiv {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 < M.det) (htr : M.trace = 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  PaperLib.Dynamics.linearEquivOfDetNeZero (hopfNormalFormMatrix M)
    (hopfNormalFormMatrix_det_ne_zero hdet htr)

theorem hopfNormalFormLinearEquiv_apply {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 < M.det) (htr : M.trace = 0) (y : ℝ × ℝ) :
    hopfNormalFormLinearEquiv hdet htr y =
      (M 0 1 * y.1, -M 0 0 * y.1 - Real.sqrt M.det * y.2) := by
  simp only [hopfNormalFormLinearEquiv, PaperLib.Dynamics.linearEquivOfDetNeZero_apply,
    hopfNormalFormMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ext <;> ring

private lemma hopfNormalFormLinearEquiv_congr {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M₁ = M₂) (hdet : 0 < M₁.det) (htr : M₁.trace = 0) :
    hopfNormalFormLinearEquiv hdet htr =
      hopfNormalFormLinearEquiv (hM ▸ hdet) (hM ▸ htr) := by
  subst hM; rfl

private lemma hopfNormalFormMatrix_conj {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 < M.det) (htr : M.trace = 0) :
    M * hopfNormalFormMatrix M =
      hopfNormalFormMatrix M * !![0, -Real.sqrt M.det; Real.sqrt M.det, 0] := by
  have h11 : M 1 1 = -M 0 0 := by
    have ht := htr
    simp only [Matrix.trace_fin_two] at ht
    linarith
  have hprod := (offDiag_mul_eq_of_det_pos_trace_zero hdet htr).1
  have hsq : Real.sqrt M.det * Real.sqrt M.det = M.det := Real.mul_self_sqrt hdet.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hopfNormalFormMatrix, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one, Fin.isValue,
      Fin.zero_eta, mul_zero, add_zero, zero_mul, zero_add, mul_neg, neg_mul]
  · ring
  · rw [h11]; linear_combination hprod + hsq
  · rw [h11]; ring

theorem hopfNormalFormLinearEquiv_symm_conj {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 < M.det) (htr : M.trace = 0) (y : ℝ × ℝ) :
    (hopfNormalFormLinearEquiv hdet htr).symm
        (PaperLib.Dynamics.matToPlanarCLM M (hopfNormalFormLinearEquiv hdet htr y)) =
      (-Real.sqrt M.det * y.2, Real.sqrt M.det * y.1) := by
  let e := hopfNormalFormLinearEquiv hdet htr
  have he : e = PaperLib.Dynamics.linearEquivOfDetNeZero (hopfNormalFormMatrix M)
      (hopfNormalFormMatrix_det_ne_zero hdet htr) := rfl
  change e.symm (PaperLib.Dynamics.matToPlanarCLM M (e y)) = _
  rw [he, PaperLib.Dynamics.linearConj_symm_of_matrix_eq M
    !![0, -Real.sqrt M.det; Real.sqrt M.det, 0] (hopfNormalFormMatrix M)
    (hopfNormalFormMatrix_det_ne_zero hdet htr) (hopfNormalFormMatrix_conj hdet htr)
    (PaperLib.Dynamics.linearEquivOfDetNeZero (hopfNormalFormMatrix M) _ y)]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  simp only [PaperLib.Dynamics.matToPlanarCLM_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ext <;> ring

private lemma hopfNormalFormLinearEquiv_neg_eq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 < M.det) (htr : M.trace = 0) (y : ℝ × ℝ) :
    have hdet' : 0 < (-M).det := by simpa [Matrix.det_fin_two] using hdet
    have htr' : (-M).trace = 0 := by simp [htr]
    hopfNormalFormLinearEquiv hdet' htr' y =
      hopfNormalFormLinearEquiv hdet htr (-y.1, y.2) := by
  intro hdet' htr'
  rw [hopfNormalFormLinearEquiv_apply hdet' htr', hopfNormalFormLinearEquiv_apply hdet htr]
  have hdet_eq : (-M).det = M.det := by simp [Matrix.det_fin_two]
  ext <;> simp [hdet_eq]

private lemma hopfNormalFormLinearEquiv_symm_neg_eq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 < M.det) (htr : M.trace = 0) (w : ℝ × ℝ) :
    have hdet' : 0 < (-M).det := by simpa [Matrix.det_fin_two] using hdet
    have htr' : (-M).trace = 0 := by simp [htr]
    (hopfNormalFormLinearEquiv hdet' htr').symm w =
      (-((hopfNormalFormLinearEquiv hdet htr).symm w).1,
        ((hopfNormalFormLinearEquiv hdet htr).symm w).2) := by
  intro hdet' htr'
  apply (hopfNormalFormLinearEquiv hdet' htr').injective
  rw [ContinuousLinearEquiv.apply_symm_apply, hopfNormalFormLinearEquiv_neg_eq hdet htr]
  simp only [neg_neg, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]

/-- Normal-form vector field $\tilde{V}(y) = S^{-1} V(x_0 + S y)$ associated to a planar field
$V$ at an equilibrium $x_0$ with $\det M > 0$ and $\mathrm{tr}\,M = 0$. -/
noncomputable def hopfNormalFormField (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : 0 < M.det) (htr : M.trace = 0)
    (y : ℝ × ℝ) : ℝ × ℝ :=
  (hopfNormalFormLinearEquiv hdet htr).symm
    (V (x₀ + hopfNormalFormLinearEquiv hdet htr y))

@[simp]
theorem hopfNormalFormField_apply (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : 0 < M.det) (htr : M.trace = 0)
    (y : ℝ × ℝ) :
    hopfNormalFormField V x₀ hdet htr y =
      (hopfNormalFormLinearEquiv hdet htr).symm
        (V (x₀ + hopfNormalFormLinearEquiv hdet htr y)) := by rfl

theorem hopfNormalFormField_contDiffAt {n : ℕ∞} {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hV : ContDiffAt ℝ n V x₀)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : 0 < M.det) (htr : M.trace = 0) :
    ContDiffAt ℝ n (hopfNormalFormField V x₀ hdet htr) (0, 0) := by
  let e := hopfNormalFormLinearEquiv hdet htr
  have hcomp : ContDiffAt ℝ n (fun y : ℝ × ℝ ↦ x₀ + e y) (0, 0) :=
    contDiffAt_const.add (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).contDiff.contDiffAt
  have he0 : e (0, 0) = (0, 0) := map_zero e
  have hx0 : x₀ + e (0, 0) = x₀ := by rw [he0]; exact add_zero x₀
  have hV' : ContDiffAt ℝ n V (x₀ + e (0, 0)) := by rwa [hx0]
  have hV_comp : ContDiffAt ℝ n (fun y ↦ V (x₀ + e y)) (0, 0) := hV'.comp (0, 0) hcomp
  exact (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).contDiff.contDiffAt.comp (0, 0) hV_comp

theorem hopfNormalFormField_hasFDerivAt {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : 0 < M.det) (htr : M.trace = 0)
    (hM : M = PaperLib.Dynamics.planarDerivMatrix V x₀)
    (hV_diff : DifferentiableAt ℝ V x₀) :
    HasFDerivAt (hopfNormalFormField V x₀ hdet htr)
      (PaperLib.Dynamics.matToPlanarCLM !![0, -Real.sqrt M.det; Real.sqrt M.det, 0]) (0, 0) := by
  let e := hopfNormalFormLinearEquiv hdet htr
  have h1 : HasFDerivAt (fun y : ℝ × ℝ ↦ x₀ + e y) (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
    simpa using (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.const_add x₀
  have he0 : e (0, 0) = (0, 0) := map_zero e
  have hx0 : x₀ + e (0, 0) = x₀ := by rw [he0]; exact add_zero x₀
  have h2 : HasFDerivAt V (PaperLib.Dynamics.matToPlanarCLM M) (x₀ + e (0, 0)) := by
    rw [hx0, hM, ← PaperLib.Dynamics.fderiv_eq_matToPlanarCLM]
    exact hV_diff.hasFDerivAt
  have hc := (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp (0, 0)
    (HasFDerivAt.comp (0, 0) h2 h1)
  refine hc.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun y ↦ ?_
  change e.symm (PaperLib.Dynamics.matToPlanarCLM M (e y)) = _
  rw [hopfNormalFormLinearEquiv_symm_conj hdet htr]
  simp only [PaperLib.Dynamics.matToPlanarCLM_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ext <;> ring

/-! ### 2. First Lyapunov coefficient and Taylor jet identification -/

private noncomputable def hopfFirstLyapunovFormula
    (om a20 a11 a02 b20 b11 b02 a30 _a21 a12 _a03 _b30 b21 _b12 b03 : ℝ) : ℝ :=
  (a30 + a12 + b21 + b03) / 16 +
    (a11 * (a20 + a02) - b11 * (b20 + b02) - a20 * b20 + a02 * b02) / (16 * om)

private lemma hopfFirstLyapunovFormula_sign_flip
    (om a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 : ℝ) :
    hopfFirstLyapunovFormula om
        a20 (-a11) a02 (-b20) b11 (-b02) (-a30) a21 (-a12) a03 b30 (-b21) b12 (-b03) =
      -hopfFirstLyapunovFormula om
        a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 := by
  simp only [hopfFirstLyapunovFormula]; ring

/-- **First Lyapunov coefficient** $l_1(V, x_0)$ of a planar vector field $V$ at an equilibrium
$x_0$ with $\det DF(x_0) > 0$ and $\mathrm{tr}\,DF(x_0) = 0$, given by the Guckenheimer--Holmes
formula (3.4.11) on the normal-form Taylor coefficients of
$\tilde{V}(y) = S^{-1} V(x_0 + S y)$ (totalized to $0$ outside the non-degenerate center locus). -/
noncomputable def hopfFirstLyapunov (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : ℝ :=
  let M := PaperLib.Dynamics.planarDerivMatrix V x₀
  if h : 0 < M.det ∧ M.trace = 0 then
    let Vnorm := hopfNormalFormField V x₀ h.1 h.2
    let om := Real.sqrt M.det
    let d2 := iteratedFDeriv ℝ 2 Vnorm (0, 0)
    let d3 := iteratedFDeriv ℝ 3 Vnorm (0, 0)
    let e₁ : ℝ × ℝ := (1, 0)
    let e₂ : ℝ × ℝ := (0, 1)
    hopfFirstLyapunovFormula om
      (d2 ![e₁, e₁]).1 (d2 ![e₁, e₂]).1 (d2 ![e₂, e₂]).1
      (d2 ![e₁, e₁]).2 (d2 ![e₁, e₂]).2 (d2 ![e₂, e₂]).2
      (d3 ![e₁, e₁, e₁]).1 (d3 ![e₁, e₁, e₂]).1
      (d3 ![e₁, e₂, e₂]).1 (d3 ![e₂, e₂, e₂]).1
      (d3 ![e₁, e₁, e₁]).2 (d3 ![e₁, e₁, e₂]).2
      (d3 ![e₁, e₂, e₂]).2 (d3 ![e₂, e₂, e₂]).2
  else 0

private lemma planarDerivMatrix_neg (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    PaperLib.Dynamics.planarDerivMatrix (fun x ↦ -V x) x₀ =
      -PaperLib.Dynamics.planarDerivMatrix V x₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PaperLib.Dynamics.planarDerivMatrix_def]

private noncomputable def flipFstCLE : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  { toFun := fun y ↦ (-y.1, y.2)
    invFun := fun y ↦ (-y.1, y.2)
    left_inv := fun ⟨_, _⟩ ↦ by simp
    right_inv := fun ⟨_, _⟩ ↦ by simp
    map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext <;> simp; ring
    map_smul' := fun _ ⟨_, _⟩ ↦ by ext <;> simp
    continuous_toFun := continuous_fst.neg.prodMk continuous_snd
    continuous_invFun := continuous_fst.neg.prodMk continuous_snd }

private noncomputable def flipSndCLE : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  { toFun := fun y ↦ (y.1, -y.2)
    invFun := fun y ↦ (y.1, -y.2)
    left_inv := fun ⟨_, _⟩ ↦ by simp
    right_inv := fun ⟨_, _⟩ ↦ by simp
    map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext <;> simp; ring
    map_smul' := fun _ ⟨_, _⟩ ↦ by ext <;> simp
    continuous_toFun := continuous_fst.prodMk continuous_snd.neg
    continuous_invFun := continuous_fst.prodMk continuous_snd.neg }

@[simp] private lemma flipFstCLE_apply (y : ℝ × ℝ) : flipFstCLE y = (-y.1, y.2) := rfl

@[simp] private lemma flipSndCLE_apply (y : ℝ × ℝ) : flipSndCLE y = (y.1, -y.2) := rfl

private lemma hopfNormalFormField_neg_eq (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ)
    (hdet : 0 < (PaperLib.Dynamics.planarDerivMatrix V x₀).det)
    (htr : (PaperLib.Dynamics.planarDerivMatrix V x₀).trace = 0) :
    have hdet' : 0 < (PaperLib.Dynamics.planarDerivMatrix (fun x ↦ -V x) x₀).det := by
      rw [planarDerivMatrix_neg]; simpa [Matrix.det_fin_two] using hdet
    have htr' : (PaperLib.Dynamics.planarDerivMatrix (fun x ↦ -V x) x₀).trace = 0 := by
      rw [planarDerivMatrix_neg]; simp [htr]
    hopfNormalFormField (fun x ↦ -V x) x₀ hdet' htr' =
      fun y ↦ flipSndCLE (hopfNormalFormField V x₀ hdet htr (flipFstCLE y)) := by
  intro hdet' htr'
  let M := PaperLib.Dynamics.planarDerivMatrix V x₀
  have hMneg : PaperLib.Dynamics.planarDerivMatrix (fun x ↦ -V x) x₀ = -M :=
    planarDerivMatrix_neg V x₀
  funext y
  dsimp only [hopfNormalFormField]
  rw [hopfNormalFormLinearEquiv_congr hMneg hdet' htr']
  rw [hopfNormalFormLinearEquiv_neg_eq hdet htr y]
  rw [map_neg, hopfNormalFormLinearEquiv_symm_neg_eq hdet htr]
  ext <;> simp

private lemma iteratedFDeriv_comp_flipCLE (g : (ℝ × ℝ) → (ℝ × ℝ)) (k : ℕ)
    (v : Fin k → ℝ × ℝ) :
    iteratedFDeriv ℝ k (fun y ↦ flipSndCLE (g (flipFstCLE y))) (0, 0) v =
      flipSndCLE (iteratedFDeriv ℝ k g (0, 0) (fun i ↦ flipFstCLE (v i))) := by
  have h1 : iteratedFDeriv ℝ k (flipSndCLE ∘ (g ∘ flipFstCLE)) (0, 0) =
      flipSndCLE.toContinuousLinearMap.compContinuousMultilinearMap
        (iteratedFDeriv ℝ k (g ∘ flipFstCLE) (0, 0)) :=
    flipSndCLE.iteratedFDeriv_comp_left
  have h2 : iteratedFDeriv ℝ k (g ∘ flipFstCLE) (0, 0) =
      (iteratedFDeriv ℝ k g (flipFstCLE (0, 0))).compContinuousLinearMap
        (fun _ ↦ flipFstCLE) := by
    simp only [← iteratedFDerivWithin_univ]
    have ht := flipFstCLE.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ
      (mem_univ (flipFstCLE (0, 0))) k
    rwa [preimage_univ] at ht
  change (iteratedFDeriv ℝ k (flipSndCLE ∘ (g ∘ flipFstCLE)) (0, 0)) v = _
  rw [h1, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, h2,
    show flipFstCLE (0, 0) = (0, 0) from map_zero flipFstCLE]
  rfl

/-- **Sign reversal of the first Lyapunov coefficient**: negating the planar vector field negates
its first Lyapunov coefficient unconditionally, $l_1(-V, x_0) = -l_1(V, x_0)$. -/
theorem hopfFirstLyapunov_neg_field (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    hopfFirstLyapunov (fun x ↦ -V x) x₀ = -hopfFirstLyapunov V x₀ := by
  let M := PaperLib.Dynamics.planarDerivMatrix V x₀
  have hMneg : PaperLib.Dynamics.planarDerivMatrix (fun x ↦ -V x) x₀ = -M :=
    planarDerivMatrix_neg V x₀
  have hdet_eq : (-M).det = M.det := by simp [Matrix.det_fin_two]
  have htr_eq : (-M).trace = -M.trace := by simp
  by_cases h : 0 < M.det ∧ M.trace = 0
  · have h' : 0 < (PaperLib.Dynamics.planarDerivMatrix (fun x ↦ -V x) x₀).det ∧
        (PaperLib.Dynamics.planarDerivMatrix (fun x ↦ -V x) x₀).trace = 0 := by
      rw [hMneg, hdet_eq, htr_eq]; exact ⟨h.1, by simp [h.2]⟩
    dsimp only [hopfFirstLyapunov]
    rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h)]
    have hdet_sqrt : Real.sqrt (PaperLib.Dynamics.planarDerivMatrix (fun x ↦ -V x) x₀).det =
        Real.sqrt M.det := by
      rw [hMneg, hdet_eq]
    rw [hdet_sqrt]
    have hnf := hopfNormalFormField_neg_eq V x₀ h.1 h.2
    let d2 := iteratedFDeriv ℝ 2 (hopfNormalFormField V x₀ h.1 h.2) (0, 0)
    let d3 := iteratedFDeriv ℝ 3 (hopfNormalFormField V x₀ h.1 h.2) (0, 0)
    have hd2 : ∀ v : Fin 2 → ℝ × ℝ,
        iteratedFDeriv ℝ 2 (hopfNormalFormField (fun x ↦ -V x) x₀ h'.1 h'.2) (0, 0) v =
          flipSndCLE (d2 (fun i ↦ flipFstCLE (v i))) := fun v ↦ by
      rw [hnf, iteratedFDeriv_comp_flipCLE]
    have hd3 : ∀ v : Fin 3 → ℝ × ℝ,
        iteratedFDeriv ℝ 3 (hopfNormalFormField (fun x ↦ -V x) x₀ h'.1 h'.2) (0, 0) v =
          flipSndCLE (d3 (fun i ↦ flipFstCLE (v i))) := fun v ↦ by
      rw [hnf, iteratedFDeriv_comp_flipCLE]
    have h_e11 : (fun i : Fin 2 ↦ flipFstCLE (![(1, 0), (1, 0)] i)) =
        ![-(1, 0), -(1, 0)] := by
      ext i <;> fin_cases i <;> simp
    have h_e12 : (fun i : Fin 2 ↦ flipFstCLE (![(1, 0), (0, 1)] i)) =
        ![-(1, 0), (0, 1)] := by
      ext i <;> fin_cases i <;> simp
    have h_e22 : (fun i : Fin 2 ↦ flipFstCLE (![(0, 1), (0, 1)] i)) =
        ![(0, 1), (0, 1)] := by
      ext i <;> fin_cases i <;> simp
    have h_e111 : (fun i : Fin 3 ↦ flipFstCLE (![(1, 0), (1, 0), (1, 0)] i)) =
        ![-(1, 0), -(1, 0), -(1, 0)] := by
      ext i <;> fin_cases i <;> simp
    have h_e112 : (fun i : Fin 3 ↦ flipFstCLE (![(1, 0), (1, 0), (0, 1)] i)) =
        ![-(1, 0), -(1, 0), (0, 1)] := by
      ext i <;> fin_cases i <;> simp
    have h_e122 : (fun i : Fin 3 ↦ flipFstCLE (![(1, 0), (0, 1), (0, 1)] i)) =
        ![-(1, 0), (0, 1), (0, 1)] := by
      ext i <;> fin_cases i <;> simp
    have h_e222 : (fun i : Fin 3 ↦ flipFstCLE (![(0, 1), (0, 1), (0, 1)] i)) =
        ![(0, 1), (0, 1), (0, 1)] := by
      ext i <;> fin_cases i <;> simp
    have hs11 : d2 ![-(1, 0), -(1, 0)] = d2 ![(1, 0), (1, 0)] := by
      have hm0 := d2.map_smul_univ (fun _ : Fin 2 ↦ (-1 : ℝ)) ![(1, 0), (1, 0)]
      have harg : (fun i : Fin 2 ↦ (-1 : ℝ) • ((![(1, 0), (1, 0)] : Fin 2 → ℝ × ℝ) i)) =
          ![-(1, 0), -(1, 0)] := by
        ext i <;> fin_cases i <;> simp [neg_smul]
      rw [harg] at hm0; rw [hm0]; simp
    have hs12 : d2 ![-(1, 0), (0, 1)] = -d2 ![(1, 0), (0, 1)] := by
      have hm0 := d2.map_smul_univ ![(-1 : ℝ), 1] ![(1, 0), (0, 1)]
      have harg : (fun i : Fin 2 ↦ ![(-1 : ℝ), 1] i • ((![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ) i)) =
          ![-(1, 0), (0, 1)] := by
        ext i <;> fin_cases i <;> simp [neg_smul, one_smul]
      rw [harg] at hm0; rw [hm0]; simp [Fin.prod_univ_two]
    have hs111 : d3 ![-(1, 0), -(1, 0), -(1, 0)] = -d3 ![(1, 0), (1, 0), (1, 0)] := by
      have hm0 := d3.map_smul_univ (fun _ : Fin 3 ↦ (-1 : ℝ)) ![(1, 0), (1, 0), (1, 0)]
      have harg : (fun i : Fin 3 ↦ (-1 : ℝ) • ((![(1, 0), (1, 0), (1, 0)] : Fin 3 → ℝ × ℝ) i)) =
          ![-(1, 0), -(1, 0), -(1, 0)] := by
        ext i <;> fin_cases i <;> simp [neg_smul]
      rw [harg] at hm0; rw [hm0]; norm_num
    have hs112 : d3 ![-(1, 0), -(1, 0), (0, 1)] = d3 ![(1, 0), (1, 0), (0, 1)] := by
      have hm0 := d3.map_smul_univ ![(-1 : ℝ), -1, 1] ![(1, 0), (1, 0), (0, 1)]
      have harg : (fun i : Fin 3 ↦
          ![(-1 : ℝ), -1, 1] i • ((![(1, 0), (1, 0), (0, 1)] : Fin 3 → ℝ × ℝ) i)) =
          ![-(1, 0), -(1, 0), (0, 1)] := by
        ext i <;> fin_cases i <;> simp [neg_smul, one_smul]
      rw [harg] at hm0; rw [hm0]; simp [Fin.prod_univ_succ]
    have hs122 : d3 ![-(1, 0), (0, 1), (0, 1)] = -d3 ![(1, 0), (0, 1), (0, 1)] := by
      have hm0 := d3.map_smul_univ ![(-1 : ℝ), 1, 1] ![(1, 0), (0, 1), (0, 1)]
      have harg : (fun i : Fin 3 ↦
          ![(-1 : ℝ), 1, 1] i • ((![(1, 0), (0, 1), (0, 1)] : Fin 3 → ℝ × ℝ) i)) =
          ![-(1, 0), (0, 1), (0, 1)] := by
        ext i <;> fin_cases i <;> simp [neg_smul, one_smul]
      rw [harg] at hm0; rw [hm0]; simp [Fin.prod_univ_succ]
    simp only [hd2, hd3, h_e11, h_e12, h_e22, h_e111, h_e112, h_e122, h_e222,
      hs11, hs12, hs111, hs112, hs122, flipSndCLE_apply, Prod.fst_neg, Prod.snd_neg, neg_neg]
    exact hopfFirstLyapunovFormula_sign_flip (Real.sqrt M.det)
      (d2 ![(1, 0), (1, 0)]).1 (d2 ![(1, 0), (0, 1)]).1 (d2 ![(0, 1), (0, 1)]).1
      (d2 ![(1, 0), (1, 0)]).2 (d2 ![(1, 0), (0, 1)]).2 (d2 ![(0, 1), (0, 1)]).2
      (d3 ![(1, 0), (1, 0), (1, 0)]).1 (d3 ![(1, 0), (1, 0), (0, 1)]).1
      (d3 ![(1, 0), (0, 1), (0, 1)]).1 (d3 ![(0, 1), (0, 1), (0, 1)]).1
      (d3 ![(1, 0), (1, 0), (1, 0)]).2 (d3 ![(1, 0), (1, 0), (0, 1)]).2
      (d3 ![(1, 0), (0, 1), (0, 1)]).2 (d3 ![(0, 1), (0, 1), (0, 1)]).2
  · have h' : ¬ (0 < (PaperLib.Dynamics.planarDerivMatrix (fun x ↦ -V x) x₀).det ∧
        (PaperLib.Dynamics.planarDerivMatrix (fun x ↦ -V x) x₀).trace = 0) := by
      rw [hMneg, hdet_eq, htr_eq]
      rintro ⟨hd, ht⟩; exact h ⟨hd, neg_eq_zero.mp ht⟩
    dsimp only [hopfFirstLyapunov]
    rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_right_of_eq_false (eq_false h), neg_zero]

private lemma cmm2_add_smul (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ × ℝ) (ℝ × ℝ))
    (e₁ e₂ : ℝ × ℝ) (a b : ℝ) (h21 : M ![e₂, e₁] = M ![e₁, e₂]) :
    M (fun _ : Fin 2 ↦ a • e₁ + b • e₂) =
      (a ^ 2) • M ![e₁, e₁] + (2 * a * b) • M ![e₁, e₂] + (b ^ 2) • M ![e₂, e₂] := by
  have hadd0 : ∀ x₁ x₂ z : ℝ × ℝ, M ![x₁ + x₂, z] = M ![x₁, z] + M ![x₂, z] := fun x₁ x₂ z ↦ by
    have ht := M.map_update_add ![x₁ + x₂, z] 0 x₁ x₂
    have c0 : Function.update ![x₁ + x₂, z] 0 (x₁ + x₂) = ![x₁ + x₂, z] := by
      ext i <;> fin_cases i <;> simp
    have c1 : Function.update ![x₁ + x₂, z] 0 x₁ = ![x₁, z] := by
      ext i <;> fin_cases i <;> simp
    have c2 : Function.update ![x₁ + x₂, z] 0 x₂ = ![x₂, z] := by
      ext i <;> fin_cases i <;> simp
    rwa [c0, c1, c2] at ht
  have hadd1 : ∀ x z₁ z₂ : ℝ × ℝ, M ![x, z₁ + z₂] = M ![x, z₁] + M ![x, z₂] := fun x z₁ z₂ ↦ by
    have ht := M.map_update_add ![x, z₁ + z₂] 1 z₁ z₂
    have c0 : Function.update ![x, z₁ + z₂] 1 (z₁ + z₂) = ![x, z₁ + z₂] := by
      ext i <;> fin_cases i <;> simp
    have c1 : Function.update ![x, z₁ + z₂] 1 z₁ = ![x, z₁] := by
      ext i <;> fin_cases i <;> simp
    have c2 : Function.update ![x, z₁ + z₂] 1 z₂ = ![x, z₂] := by
      ext i <;> fin_cases i <;> simp
    rwa [c0, c1, c2] at ht
  have hsm : ∀ s t : ℝ, ∀ u v : ℝ × ℝ, M ![s • u, t • v] = (s * t) • M ![u, v] := fun s t u v ↦ by
    have ht := M.map_smul_univ ![s, t] ![u, v]
    have ha : (fun i : Fin 2 ↦ ![s, t] i • ![u, v] i) = ![s • u, t • v] := by
      ext i <;> fin_cases i <;> simp
    rw [ha] at ht; rw [ht]; simp [Fin.prod_univ_two]
  have hfun : (fun _ : Fin 2 ↦ a • e₁ + b • e₂) = ![a • e₁ + b • e₂, a • e₁ + b • e₂] := by
    ext i <;> fin_cases i <;> rfl
  rw [hfun, hadd0, hadd1, hadd1, hsm, hsm, hsm, hsm, h21]
  ext <;> simp <;> ring

private lemma cmm3_add_smul (M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ ℝ × ℝ) (ℝ × ℝ))
    (e₁ e₂ : ℝ × ℝ) (a b : ℝ)
    (h121 : M ![e₁, e₂, e₁] = M ![e₁, e₁, e₂]) (h211 : M ![e₂, e₁, e₁] = M ![e₁, e₁, e₂])
    (h212 : M ![e₂, e₁, e₂] = M ![e₁, e₂, e₂]) (h221 : M ![e₂, e₂, e₁] = M ![e₁, e₂, e₂]) :
    M (fun _ : Fin 3 ↦ a • e₁ + b • e₂) =
      (a ^ 3) • M ![e₁, e₁, e₁] + (3 * a ^ 2 * b) • M ![e₁, e₁, e₂] +
        (3 * a * b ^ 2) • M ![e₁, e₂, e₂] + (b ^ 3) • M ![e₂, e₂, e₂] := by
  have hadd0 : ∀ x₁ x₂ z w : ℝ × ℝ,
      M ![x₁ + x₂, z, w] = M ![x₁, z, w] + M ![x₂, z, w] := fun x₁ x₂ z w ↦ by
    have ht := M.map_update_add ![x₁ + x₂, z, w] 0 x₁ x₂
    have c0 : Function.update ![x₁ + x₂, z, w] 0 (x₁ + x₂) = ![x₁ + x₂, z, w] := by
      ext i <;> fin_cases i <;> simp
    have c1 : Function.update ![x₁ + x₂, z, w] 0 x₁ = ![x₁, z, w] := by
      ext i <;> fin_cases i <;> simp
    have c2 : Function.update ![x₁ + x₂, z, w] 0 x₂ = ![x₂, z, w] := by
      ext i <;> fin_cases i <;> simp
    rwa [c0, c1, c2] at ht
  have hadd1 : ∀ x z₁ z₂ w : ℝ × ℝ,
      M ![x, z₁ + z₂, w] = M ![x, z₁, w] + M ![x, z₂, w] := fun x z₁ z₂ w ↦ by
    have ht := M.map_update_add ![x, z₁ + z₂, w] 1 z₁ z₂
    have c0 : Function.update ![x, z₁ + z₂, w] 1 (z₁ + z₂) = ![x, z₁ + z₂, w] := by
      ext i <;> fin_cases i <;> simp
    have c1 : Function.update ![x, z₁ + z₂, w] 1 z₁ = ![x, z₁, w] := by
      ext i <;> fin_cases i <;> simp
    have c2 : Function.update ![x, z₁ + z₂, w] 1 z₂ = ![x, z₂, w] := by
      ext i <;> fin_cases i <;> simp
    rwa [c0, c1, c2] at ht
  have hadd2 : ∀ x z w₁ w₂ : ℝ × ℝ,
      M ![x, z, w₁ + w₂] = M ![x, z, w₁] + M ![x, z, w₂] := fun x z w₁ w₂ ↦ by
    have ht := M.map_update_add ![x, z, w₁ + w₂] 2 w₁ w₂
    have c0 : Function.update ![x, z, w₁ + w₂] 2 (w₁ + w₂) = ![x, z, w₁ + w₂] := by
      ext i <;> fin_cases i <;> simp
    have c1 : Function.update ![x, z, w₁ + w₂] 2 w₁ = ![x, z, w₁] := by
      ext i <;> fin_cases i <;> simp
    have c2 : Function.update ![x, z, w₁ + w₂] 2 w₂ = ![x, z, w₂] := by
      ext i <;> fin_cases i <;> simp
    rwa [c0, c1, c2] at ht
  have hsm : ∀ r s t : ℝ, ∀ u v w : ℝ × ℝ,
      M ![r • u, s • v, t • w] = (r * s * t) • M ![u, v, w] := fun r s t u v w ↦ by
    have ht := M.map_smul_univ ![r, s, t] ![u, v, w]
    have ha : (fun i : Fin 3 ↦ ![r, s, t] i • ![u, v, w] i) = ![r • u, s • v, t • w] := by
      ext i <;> fin_cases i <;> simp
    rw [ha] at ht; rw [ht]; simp [Fin.prod_univ_succ]; ring_nf
  have hfun : (fun _ : Fin 3 ↦ a • e₁ + b • e₂) =
      ![a • e₁ + b • e₂, a • e₁ + b • e₂, a • e₁ + b • e₂] := by
    ext i <;> fin_cases i <;> rfl
  rw [hfun, hadd0, hadd1, hadd1, hadd2, hadd2, hadd2, hadd2,
    hsm, hsm, hsm, hsm, hsm, hsm, hsm, hsm, h121, h211, h212, h221]
  ext <;> simp <;> ring

theorem peanoTaylor_three_expand {f : (ℝ × ℝ) → (ℝ × ℝ)} {om : ℝ}
    (hf : PaperLib.PeanoTaylor.IteratedDifferentiableAt 3 f (0, 0)) (hf0 : f (0, 0) = 0)
    (hf1 : HasFDerivAt f (PaperLib.Dynamics.matToPlanarCLM !![0, -om; om, 0]) (0, 0)) (y : ℝ × ℝ) :
    PaperLib.PeanoTaylor.peanoTaylorPoly f 3 (0, 0) y =
      (-om * y.2, om * y.1) +
        (2⁻¹ * ((iteratedFDeriv ℝ 2 f (0, 0) ![(1, 0), (1, 0)]).1 * y.1 ^ 2 +
            2 * (iteratedFDeriv ℝ 2 f (0, 0) ![(1, 0), (0, 1)]).1 * y.1 * y.2 +
            (iteratedFDeriv ℝ 2 f (0, 0) ![(0, 1), (0, 1)]).1 * y.2 ^ 2),
         2⁻¹ * ((iteratedFDeriv ℝ 2 f (0, 0) ![(1, 0), (1, 0)]).2 * y.1 ^ 2 +
            2 * (iteratedFDeriv ℝ 2 f (0, 0) ![(1, 0), (0, 1)]).2 * y.1 * y.2 +
            (iteratedFDeriv ℝ 2 f (0, 0) ![(0, 1), (0, 1)]).2 * y.2 ^ 2)) +
        (6⁻¹ * ((iteratedFDeriv ℝ 3 f (0, 0) ![(1, 0), (1, 0), (1, 0)]).1 * y.1 ^ 3 +
            3 * (iteratedFDeriv ℝ 3 f (0, 0) ![(1, 0), (1, 0), (0, 1)]).1 * y.1 ^ 2 * y.2 +
            3 * (iteratedFDeriv ℝ 3 f (0, 0) ![(1, 0), (0, 1), (0, 1)]).1 * y.1 * y.2 ^ 2 +
            (iteratedFDeriv ℝ 3 f (0, 0) ![(0, 1), (0, 1), (0, 1)]).1 * y.2 ^ 3),
         6⁻¹ * ((iteratedFDeriv ℝ 3 f (0, 0) ![(1, 0), (1, 0), (1, 0)]).2 * y.1 ^ 3 +
            3 * (iteratedFDeriv ℝ 3 f (0, 0) ![(1, 0), (1, 0), (0, 1)]).2 * y.1 ^ 2 * y.2 +
            3 * (iteratedFDeriv ℝ 3 f (0, 0) ![(1, 0), (0, 1), (0, 1)]).2 * y.1 * y.2 ^ 2 +
            (iteratedFDeriv ℝ 3 f (0, 0) ![(0, 1), (0, 1), (0, 1)]).2 * y.2 ^ 3)) := by
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  have hy_eq : y = y.1 • e₁ + y.2 • e₂ := by ext <;> simp [e₁, e₂]
  let d2 := iteratedFDeriv ℝ 2 f (0, 0)
  let d3 := iteratedFDeriv ℝ 3 f (0, 0)
  have hd2_21 : d2 ![e₂, e₁] = d2 ![e₁, e₂] := by
    have hp := hf.iteratedFDeriv_perm_eq (by decide) (Equiv.swap (0 : Fin 2) 1) ![e₁, e₂]
    have hcomp : (![e₁, e₂] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![e₂, e₁] := by
      ext i <;> fin_cases i <;> simp [Function.comp_apply]
    rwa [hcomp] at hp
  have hd3_perm : ∀ σ : Equiv.Perm (Fin 3), ∀ v : Fin 3 → ℝ × ℝ, d3 (v ∘ σ) = d3 v := fun σ v ↦
    hf.iteratedFDeriv_perm_eq (by decide) σ v
  have hd3_121 : d3 ![e₁, e₂, e₁] = d3 ![e₁, e₁, e₂] := by
    have hp := hd3_perm (Equiv.swap (1 : Fin 3) 2) ![e₁, e₁, e₂]
    have hc : (![e₁, e₁, e₂] ∘ ⇑(Equiv.swap (1 : Fin 3) 2)) = ![e₁, e₂, e₁] := by
      ext i <;> fin_cases i <;> simp [Function.comp_apply, Equiv.swap_apply_def]
    rwa [hc] at hp
  have hd3_211 : d3 ![e₂, e₁, e₁] = d3 ![e₁, e₁, e₂] := by
    have hp := hd3_perm (Equiv.swap (0 : Fin 3) 2) ![e₁, e₁, e₂]
    have hc : (![e₁, e₁, e₂] ∘ ⇑(Equiv.swap (0 : Fin 3) 2)) = ![e₂, e₁, e₁] := by
      ext i <;> fin_cases i <;> simp [Function.comp_apply, Equiv.swap_apply_def]
    rwa [hc] at hp
  have hd3_212 : d3 ![e₂, e₁, e₂] = d3 ![e₁, e₂, e₂] := by
    have hp := hd3_perm (Equiv.swap (0 : Fin 3) 1) ![e₁, e₂, e₂]
    have hc : (![e₁, e₂, e₂] ∘ ⇑(Equiv.swap (0 : Fin 3) 1)) = ![e₂, e₁, e₂] := by
      ext i <;> fin_cases i <;> simp [Function.comp_apply, Equiv.swap_apply_def]
    rwa [hc] at hp
  have hd3_221 : d3 ![e₂, e₂, e₁] = d3 ![e₁, e₂, e₂] := by
    have hp := hd3_perm (Equiv.swap (0 : Fin 3) 2) ![e₁, e₂, e₂]
    have hc : (![e₁, e₂, e₂] ∘ ⇑(Equiv.swap (0 : Fin 3) 2)) = ![e₂, e₂, e₁] := by
      ext i <;> fin_cases i <;> simp [Function.comp_apply, Equiv.swap_apply_def]
    rwa [hc] at hp
  have hd2_expand : d2 (fun _ : Fin 2 ↦ y) =
      (y.1 ^ 2) • d2 ![e₁, e₁] + (2 * y.1 * y.2) • d2 ![e₁, e₂] +
        (y.2 ^ 2) • d2 ![e₂, e₂] := by
    rw [show (fun _ : Fin 2 ↦ y) = fun _ : Fin 2 ↦ y.1 • e₁ + y.2 • e₂ by
      funext _; exact hy_eq]
    exact cmm2_add_smul d2 e₁ e₂ y.1 y.2 hd2_21
  have hd3_expand : d3 (fun _ : Fin 3 ↦ y) =
      (y.1 ^ 3) • d3 ![e₁, e₁, e₁] + (3 * y.1 ^ 2 * y.2) • d3 ![e₁, e₁, e₂] +
        (3 * y.1 * y.2 ^ 2) • d3 ![e₁, e₂, e₂] + (y.2 ^ 3) • d3 ![e₂, e₂, e₂] := by
    rw [show (fun _ : Fin 3 ↦ y) = fun _ : Fin 3 ↦ y.1 • e₁ + y.2 • e₂ by
      funext _; exact hy_eq]
    exact cmm3_add_smul d3 e₁ e₂ y.1 y.2 hd3_121 hd3_211 hd3_212 hd3_221
  have hy0 : y - (0, 0) = y := by ext <;> simp
  rw [PaperLib.PeanoTaylor.peanoTaylorPoly_succ, PaperLib.PeanoTaylor.peanoTaylorPoly_two,
    hy0, hf0, hf1.fderiv, zero_add]
  have hL : (PaperLib.Dynamics.matToPlanarCLM !![0, -om; om, 0]) y = (-om * y.2, om * y.1) := by
    simp only [PaperLib.Dynamics.matToPlanarCLM_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]; ext <;> ring
  have h2_eq : (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) (0, 0) y y =
      (2 : ℝ)⁻¹ • d2 (fun _ : Fin 2 ↦ y) := by
    simp [d2, iteratedFDeriv_two_apply]
  rw [show Nat.factorial (2 + 1) = 6 by decide, Nat.cast_ofNat, hL, h2_eq, hd2_expand, hd3_expand]
  ext <;> simp [d2, d3] <;> ring

private lemma isLittleO_homog_deg_two_three_zero
    {Q₂ B₂ Q₃ B₃ : ℝ × ℝ → ℝ × ℝ}
    (hQ₂ : ∀ t : ℝ, ∀ v : ℝ × ℝ, Q₂ (t • v) = (t ^ 2) • Q₂ v)
    (hB₂ : ∀ t : ℝ, ∀ v : ℝ × ℝ, B₂ (t • v) = (t ^ 2) • B₂ v)
    (hQ₃ : ∀ t : ℝ, ∀ v : ℝ × ℝ, Q₃ (t • v) = (t ^ 3) • Q₃ v)
    (hB₃ : ∀ t : ℝ, ∀ v : ℝ × ℝ, B₃ (t • v) = (t ^ 3) • B₃ v)
    (hlo : (fun y : ℝ × ℝ ↦ (Q₂ y + Q₃ y) - (B₂ y + B₃ y)) =o[𝓝 (0 : ℝ × ℝ)]
      (fun y ↦ ‖y‖ ^ 3)) :
    ∀ v : ℝ × ℝ, Q₂ v = B₂ v ∧ Q₃ v = B₃ v := by
  intro v
  have hv_ray : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] 0) (𝓝 (0, 0)) := by
    have h0 : Tendsto (fun t : ℝ ↦ t • v) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • v)) :=
      (continuous_id.smul continuous_const).continuousAt
    rw [zero_smul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hcomp := hlo.comp_tendsto hv_ray
  have h2_tend : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ •
      ((Q₂ (t • v) + Q₃ (t • v)) - (B₂ (t • v) + B₃ (t • v)))) (𝓝[>] 0) (𝓝 (Q₂ v - B₂ v)) := by
    have hev : (fun t : ℝ ↦ (t ^ 2)⁻¹ •
        ((Q₂ (t • v) + Q₃ (t • v)) - (B₂ (t • v) + B₃ (t • v)))) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ (Q₂ v - B₂ v) + t • (Q₃ v - B₃ v) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      rw [hQ₂ t v, hB₂ t v, hQ₃ t v, hB₃ t v]
      ext <;> simp <;> field_simp [ht0] <;> ring
    have hlim : Tendsto (fun t : ℝ ↦ (Q₂ v - B₂ v) + t • (Q₃ v - B₃ v)) (𝓝[>] 0)
        (𝓝 ((Q₂ v - B₂ v) + (0 : ℝ) • (Q₃ v - B₃ v))) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt).mono_left
        nhdsWithin_le_nhds
    rw [zero_smul, add_zero] at hlim
    exact hlim.congr' hev.symm
  have h2_zero : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ •
      ((Q₂ (t • v) + Q₃ (t • v)) - (B₂ (t • v) + B₃ (t • v)))) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : (fun t : ℝ ↦ ‖(t ^ 2)⁻¹ •
        ((Q₂ (t • v) + Q₃ (t • v)) - (B₂ (t • v) + B₃ (t • v)))‖) =o[𝓝[>] 0]
        fun t : ℝ ↦ |t| * ‖v‖ ^ 3 := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [hcomp.bound hc, self_mem_nhdsWithin] with t ht_b ht_pos
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖(t ^ 2)⁻¹ • ((Q₂ (t • v) + Q₃ (t • v)) - (B₂ (t • v) + B₃ (t • v)))‖
          = (t ^ 2)⁻¹ * ‖(Q₂ (t • v) + Q₃ (t • v)) - (B₂ (t • v) + B₃ (t • v))‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht2.le)]
        _ ≤ (t ^ 2)⁻¹ * (c * ‖‖t • v‖ ^ 3‖) :=
            mul_le_mul_of_nonneg_left ht_b (inv_nonneg.mpr ht2.le)
        _ = c * ‖|t| * ‖v‖ ^ 3‖ := by
            rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3),
              Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) 3)),
              norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, mul_pow]
            field_simp [ht_pos.ne']
    have hlim_rhs : Tendsto (fun t : ℝ ↦ |t| * ‖v‖ ^ 3) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ |t| * ‖v‖ ^ 3) (𝓝 (0 : ℝ)) (𝓝 (|0| * ‖v‖ ^ 3)) :=
        (continuous_abs.mul continuous_const).continuousAt
      rw [abs_zero, zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    exact hbound.tendsto_zero_of_tendsto hlim_rhs
  have hQB2 : Q₂ v = B₂ v := sub_eq_zero.mp (tendsto_nhds_unique h2_tend h2_zero)
  have h3_tend : Tendsto (fun t : ℝ ↦ (t ^ 3)⁻¹ •
      ((Q₂ (t • v) + Q₃ (t • v)) - (B₂ (t • v) + B₃ (t • v)))) (𝓝[>] 0) (𝓝 (Q₃ v - B₃ v)) := by
    have hev : (fun t : ℝ ↦ (t ^ 3)⁻¹ •
        ((Q₂ (t • v) + Q₃ (t • v)) - (B₂ (t • v) + B₃ (t • v)))) =ᶠ[𝓝[>] 0]
        fun _ : ℝ ↦ Q₃ v - B₃ v := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      rw [hQ₂ t v, hB₂ t v, hQ₃ t v, hB₃ t v, hQB2]
      ext <;> simp <;> field_simp [ht0]
    exact tendsto_const_nhds.congr' hev.symm
  have h3_zero : Tendsto (fun t : ℝ ↦ (t ^ 3)⁻¹ •
      ((Q₂ (t • v) + Q₃ (t • v)) - (B₂ (t • v) + B₃ (t • v)))) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : (fun t : ℝ ↦ ‖(t ^ 3)⁻¹ •
        ((Q₂ (t • v) + Q₃ (t • v)) - (B₂ (t • v) + B₃ (t • v)))‖) =o[𝓝[>] 0]
        fun _ : ℝ ↦ ‖v‖ ^ 3 := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [hcomp.bound hc, self_mem_nhdsWithin] with t ht_b ht_pos
      have ht3 : 0 < t ^ 3 := pow_pos ht_pos 3
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖(t ^ 3)⁻¹ • ((Q₂ (t • v) + Q₃ (t • v)) - (B₂ (t • v) + B₃ (t • v)))‖
          = (t ^ 3)⁻¹ * ‖(Q₂ (t • v) + Q₃ (t • v)) - (B₂ (t • v) + B₃ (t • v))‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht3.le)]
        _ ≤ (t ^ 3)⁻¹ * (c * ‖‖t • v‖ ^ 3‖) :=
            mul_le_mul_of_nonneg_left ht_b (inv_nonneg.mpr ht3.le)
        _ = c * ‖‖v‖ ^ 3‖ := by
            rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3),
              Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3),
              norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, mul_pow]
            field_simp [ht_pos.ne']
    exact hbound.tendsto_zero_of_tendsto tendsto_const_nhds
  exact ⟨hQB2, sub_eq_zero.mp (tendsto_nhds_unique h3_tend h3_zero)⟩

/-- **Taylor jet identification for `hopfFirstLyapunov`**: if $V$ is $C^3$ at $x_0$ with
$V(x_0) = 0$, $\det DF(x_0) > 0$, $\mathrm{tr}\,DF(x_0) = 0$, and the normal-form field
$y \mapsto S^{-1} V(x_0 + S y)$ matches the explicit quadratic and cubic polynomial parts up to
$o(\|y\|^3)$ as $y \to 0$, then `hopfFirstLyapunov V x₀` equals the Guckenheimer--Holmes
formula evaluated on those explicit coefficients. -/
theorem hopfFirstLyapunov_eq_of_isLittleO
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hV0 : V x₀ = 0) (hV : ContDiffAt ℝ 3 V x₀)
    (hdet : 0 < (PaperLib.Dynamics.planarDerivMatrix V x₀).det)
    (htr : (PaperLib.Dynamics.planarDerivMatrix V x₀).trace = 0)
    (a20 a11 a02 b20 b11 b02 a30 a21 a12 a03 b30 b21 b12 b03 : ℝ)
    (hjet : (fun y : ℝ × ℝ ↦
      (hopfNormalFormLinearEquiv hdet htr).symm
          (V (x₀ + hopfNormalFormLinearEquiv hdet htr y)) -
        ((-Real.sqrt (PaperLib.Dynamics.planarDerivMatrix V x₀).det * y.2,
            Real.sqrt (PaperLib.Dynamics.planarDerivMatrix V x₀).det * y.1) +
          (2⁻¹ * (a20 * y.1 ^ 2 + 2 * a11 * y.1 * y.2 + a02 * y.2 ^ 2),
           2⁻¹ * (b20 * y.1 ^ 2 + 2 * b11 * y.1 * y.2 + b02 * y.2 ^ 2)) +
          (6⁻¹ * (a30 * y.1 ^ 3 + 3 * a21 * y.1 ^ 2 * y.2 + 3 * a12 * y.1 * y.2 ^ 2 +
              a03 * y.2 ^ 3),
           6⁻¹ * (b30 * y.1 ^ 3 + 3 * b21 * y.1 ^ 2 * y.2 + 3 * b12 * y.1 * y.2 ^ 2 +
              b03 * y.2 ^ 3))))
      =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 3) :
    hopfFirstLyapunov V x₀ =
      (a30 + a12 + b21 + b03) / 16 +
        (a11 * (a20 + a02) - b11 * (b20 + b02) - a20 * b20 + a02 * b02) /
          (16 * Real.sqrt (PaperLib.Dynamics.planarDerivMatrix V x₀).det) := by
  let M := PaperLib.Dynamics.planarDerivMatrix V x₀
  let om := Real.sqrt M.det
  let Vnorm := hopfNormalFormField V x₀ hdet htr
  have hVnorm_c3 : ContDiffAt ℝ 3 Vnorm (0, 0) :=
    hopfNormalFormField_contDiffAt hV hdet htr
  have hVnorm_id : PaperLib.PeanoTaylor.IteratedDifferentiableAt 3 Vnorm (0, 0) :=
    PaperLib.PeanoTaylor.ContDiffAt.iteratedDifferentiableAt hVnorm_c3 (by simp)
  have hVnorm0 : Vnorm (0, 0) = 0 := by
    simp only [Vnorm, hopfNormalFormField_apply]
    rw [show (0, 0) = (0 : ℝ × ℝ) from rfl, map_zero, add_zero, hV0, map_zero]
  have hVnorm_d1 :
      HasFDerivAt Vnorm (PaperLib.Dynamics.matToPlanarCLM !![0, -om; om, 0]) (0, 0) :=
    hopfNormalFormField_hasFDerivAt hdet htr rfl (hV.differentiableAt (by simp))
  have hpeano :
      (fun y : ℝ × ℝ ↦ Vnorm y - PaperLib.PeanoTaylor.peanoTaylorPoly Vnorm 3 (0, 0) y)
      =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 3 := by
    simpa only [← Prod.zero_eq_mk, sub_zero] using hVnorm_id.taylor_isLittleO (by decide)
  have hdiff_sub : (fun y : ℝ × ℝ ↦
      PaperLib.PeanoTaylor.peanoTaylorPoly Vnorm 3 (0, 0) y -
        ((-om * y.2, om * y.1) +
          (2⁻¹ * (a20 * y.1 ^ 2 + 2 * a11 * y.1 * y.2 + a02 * y.2 ^ 2),
           2⁻¹ * (b20 * y.1 ^ 2 + 2 * b11 * y.1 * y.2 + b02 * y.2 ^ 2)) +
          (6⁻¹ * (a30 * y.1 ^ 3 + 3 * a21 * y.1 ^ 2 * y.2 + 3 * a12 * y.1 * y.2 ^ 2 +
              a03 * y.2 ^ 3),
           6⁻¹ * (b30 * y.1 ^ 3 + 3 * b21 * y.1 ^ 2 * y.2 + 3 * b12 * y.1 * y.2 ^ 2 +
              b03 * y.2 ^ 3))))
      =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 3 := by
    have hsub := hjet.sub hpeano
    refine hsub.congr_left fun y ↦ ?_
    simp only [Vnorm, hopfNormalFormField_apply, M, om]
    abel
  let d2 := iteratedFDeriv ℝ 2 Vnorm (0, 0)
  let d3 := iteratedFDeriv ℝ 3 Vnorm (0, 0)
  let Q₂ : ℝ × ℝ → ℝ × ℝ := fun y ↦
    (2⁻¹ * ((d2 ![(1, 0), (1, 0)]).1 * y.1 ^ 2 + 2 * (d2 ![(1, 0), (0, 1)]).1 * y.1 * y.2 +
        (d2 ![(0, 1), (0, 1)]).1 * y.2 ^ 2),
     2⁻¹ * ((d2 ![(1, 0), (1, 0)]).2 * y.1 ^ 2 + 2 * (d2 ![(1, 0), (0, 1)]).2 * y.1 * y.2 +
        (d2 ![(0, 1), (0, 1)]).2 * y.2 ^ 2))
  let B₂ : ℝ × ℝ → ℝ × ℝ := fun y ↦
    (2⁻¹ * (a20 * y.1 ^ 2 + 2 * a11 * y.1 * y.2 + a02 * y.2 ^ 2),
     2⁻¹ * (b20 * y.1 ^ 2 + 2 * b11 * y.1 * y.2 + b02 * y.2 ^ 2))
  let Q₃ : ℝ × ℝ → ℝ × ℝ := fun y ↦
    (6⁻¹ * ((d3 ![(1, 0), (1, 0), (1, 0)]).1 * y.1 ^ 3 +
        3 * (d3 ![(1, 0), (1, 0), (0, 1)]).1 * y.1 ^ 2 * y.2 +
        3 * (d3 ![(1, 0), (0, 1), (0, 1)]).1 * y.1 * y.2 ^ 2 +
        (d3 ![(0, 1), (0, 1), (0, 1)]).1 * y.2 ^ 3),
     6⁻¹ * ((d3 ![(1, 0), (1, 0), (1, 0)]).2 * y.1 ^ 3 +
        3 * (d3 ![(1, 0), (1, 0), (0, 1)]).2 * y.1 ^ 2 * y.2 +
        3 * (d3 ![(1, 0), (0, 1), (0, 1)]).2 * y.1 * y.2 ^ 2 +
        (d3 ![(0, 1), (0, 1), (0, 1)]).2 * y.2 ^ 3))
  let B₃ : ℝ × ℝ → ℝ × ℝ := fun y ↦
    (6⁻¹ * (a30 * y.1 ^ 3 + 3 * a21 * y.1 ^ 2 * y.2 + 3 * a12 * y.1 * y.2 ^ 2 +
        a03 * y.2 ^ 3),
     6⁻¹ * (b30 * y.1 ^ 3 + 3 * b21 * y.1 ^ 2 * y.2 + 3 * b12 * y.1 * y.2 ^ 2 +
        b03 * y.2 ^ 3))
  have hlo' : (fun y : ℝ × ℝ ↦ (Q₂ y + Q₃ y) - (B₂ y + B₃ y)) =o[𝓝 (0 : ℝ × ℝ)]
      fun y ↦ ‖y‖ ^ 3 := by
    refine hdiff_sub.congr_left fun y ↦ ?_
    rw [peanoTaylor_three_expand hVnorm_id hVnorm0 hVnorm_d1 y]
    dsimp only [Q₂, B₂, Q₃, B₃, d2, d3]
    ext <;> simp <;> ring
  have h_eq := isLittleO_homog_deg_two_three_zero
    (fun t v ↦ by ext <;> simp [Q₂] <;> ring)
    (fun t v ↦ by ext <;> simp [B₂] <;> ring)
    (fun t v ↦ by ext <;> simp [Q₃] <;> ring)
    (fun t v ↦ by ext <;> simp [B₃] <;> ring) hlo'
  have h10 := h_eq (1, 0)
  have h01 := h_eq (0, 1)
  have h11 := h_eq (1, 1)
  have hm11 := h_eq (1, -1)
  have ha20 : (d2 ![(1, 0), (1, 0)]).1 = a20 := by
    have := congrArg Prod.fst h10.1; simp only [Q₂, B₂] at this; linarith
  have hb20 : (d2 ![(1, 0), (1, 0)]).2 = b20 := by
    have := congrArg Prod.snd h10.1; simp only [Q₂, B₂] at this; linarith
  have ha02 : (d2 ![(0, 1), (0, 1)]).1 = a02 := by
    have := congrArg Prod.fst h01.1; simp only [Q₂, B₂] at this; linarith
  have hb02 : (d2 ![(0, 1), (0, 1)]).2 = b02 := by
    have := congrArg Prod.snd h01.1; simp only [Q₂, B₂] at this; linarith
  have ha11 : (d2 ![(1, 0), (0, 1)]).1 = a11 := by
    have := congrArg Prod.fst h11.1; simp only [Q₂, B₂] at this; linarith
  have hb11 : (d2 ![(1, 0), (0, 1)]).2 = b11 := by
    have := congrArg Prod.snd h11.1; simp only [Q₂, B₂] at this; linarith
  have ha30 : (d3 ![(1, 0), (1, 0), (1, 0)]).1 = a30 := by
    have := congrArg Prod.fst h10.2; simp only [Q₃, B₃] at this; linarith
  have ha03 : (d3 ![(0, 1), (0, 1), (0, 1)]).1 = a03 := by
    have := congrArg Prod.fst h01.2; simp only [Q₃, B₃] at this; linarith
  have hb30 : (d3 ![(1, 0), (1, 0), (1, 0)]).2 = b30 := by
    have := congrArg Prod.snd h10.2; simp only [Q₃, B₃] at this; linarith
  have hb03 : (d3 ![(0, 1), (0, 1), (0, 1)]).2 = b03 := by
    have := congrArg Prod.snd h01.2; simp only [Q₃, B₃] at this; linarith
  have ha12 : (d3 ![(1, 0), (0, 1), (0, 1)]).1 = a12 := by
    have h_p := congrArg Prod.fst h11.2
    have h_m := congrArg Prod.fst hm11.2
    simp only [Q₃, B₃] at h_p h_m
    linarith
  have hb21 : (d3 ![(1, 0), (1, 0), (0, 1)]).2 = b21 := by
    have h_p := congrArg Prod.snd h11.2
    have h_m := congrArg Prod.snd hm11.2
    simp only [Q₃, B₃] at h_p h_m
    linarith
  dsimp only [hopfFirstLyapunov]
  rw [dite_eq_left_of_eq_true (eq_true ⟨hdet, htr⟩)]
  change hopfFirstLyapunovFormula om
      (d2 ![(1, 0), (1, 0)]).1 (d2 ![(1, 0), (0, 1)]).1 (d2 ![(0, 1), (0, 1)]).1
      (d2 ![(1, 0), (1, 0)]).2 (d2 ![(1, 0), (0, 1)]).2 (d2 ![(0, 1), (0, 1)]).2
      (d3 ![(1, 0), (1, 0), (1, 0)]).1 (d3 ![(1, 0), (1, 0), (0, 1)]).1
      (d3 ![(1, 0), (0, 1), (0, 1)]).1 (d3 ![(0, 1), (0, 1), (0, 1)]).1
      (d3 ![(1, 0), (1, 0), (1, 0)]).2 (d3 ![(1, 0), (1, 0), (0, 1)]).2
      (d3 ![(1, 0), (0, 1), (0, 1)]).2 (d3 ![(0, 1), (0, 1), (0, 1)]).2 = _
  rw [ha20, ha11, ha02, hb20, hb11, hb02, ha30, ha12, hb21, hb03]
  rfl

end Bifurcation
