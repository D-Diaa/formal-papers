module

public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Calculus.RieszKernelApproximation
import PaperLib.Analysis.Matrix.DuhamelFourierContinuity
import PaperLib.Analysis.Matrix.PencilKernelPositivity
import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Positivity of Even Trace Derivatives Along Hermitian Pencils

Heinävaara's theorem on the nonnegativity of even-order derivatives of
$t \mapsto \mathrm{Re}\,\mathrm{tr}(f(X + tY))$ at $t = 0$ for Hermitian matrices $X, Y$
whenever $f^{(m)} \ge 0$ everywhere for even $m$, proved unconditionally under standard Lean
axioms via Pick-function resolvent contour positivity, 2×2 Hermitian block dilation, Riesz kernel
mollifier approximation, and Fourier–Duhamel continuity, together with the normalized-trace and
polynomial corollaries, a direct $C^2$ second-derivative proof via the Daleckii–Krein Hessian, and
a sharp third-derivative counterexample showing evenness of $m$ cannot be dropped.

## Main results

* `PaperLib.Matrix.heinavaara_even_trace_deriv_nonneg`: Heinävaara's even-order trace derivative
  positivity theorem (O. Heinävaara (2025), *Tracial joint spectral measures*, *Invent. Math.*
  239(2), 505–526, Corollary 1.2).
* `PaperLib.Matrix.normalizedTrace_heinavaara_even_trace_deriv_nonneg`,
  `PaperLib.Matrix.aeval_heinavaara_even_trace_deriv_nonneg`: normalized-trace and polynomial
  `Polynomial.aeval` specializations.
* `PaperLib.Matrix.re_iteratedDeriv_two_trace_cfc_nonneg`: direct $C^2$ second-derivative proof via
  `Matrix.hasFDerivAt_traceSpectralGradCLM`, `Matrix.re_traceSpectralHessianCLM_self_nonneg`, and
  `monotone_of_deriv_nonneg`.
* `PaperLib.Matrix.counterexample_odd_three_trace_deriv_neg`: explicit $1 \times 1$ complex
  counterexample showing evenness of the derivative order cannot be omitted.

## References

* O. Heinävaara, *Tracial joint spectral measures*, *Invent. Math.* 239(2) (2025), 505–526,
  Corollary 1.2, DOI:10.1007/s00222-024-01311-0.
-/

public section

open Filter Matrix PaperLib Polynomial Topology
open scoped Matrix Polynomial

namespace PaperLib.Matrix

section HeinavaaraProof

private def rclikeToComplex (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun z := (RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I
  map_one' := by simp
  map_mul' x y := by
    apply Complex.ext
    · simp [RCLike.mul_re]
    · simp [RCLike.mul_im]
  map_zero' := by simp
  map_add' x y := by
    apply Complex.ext
    · simp
    · simp

private lemma rclikeToComplex_star {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    rclikeToComplex 𝕜 (star x) = star (rclikeToComplex 𝕜 x) := by
  apply Complex.ext
  · simp [rclikeToComplex]
  · simp [rclikeToComplex]

private lemma rclikeToComplex_algebraMap {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) :
    rclikeToComplex 𝕜 (algebraMap ℝ 𝕜 r) = (r : ℂ) := by
  simp [rclikeToComplex, RCLike.algebraMap_eq_ofReal]

private lemma rclikeToComplex_real_smul {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) (z : 𝕜) :
    rclikeToComplex 𝕜 (r • z) = r • rclikeToComplex 𝕜 z := by
  rw [RCLike.real_smul_eq_coe_mul, ← RCLike.algebraMap_eq_ofReal, map_mul,
    rclikeToComplex_algebraMap, Complex.real_smul]

private lemma isHermitian_map_rclikeToComplex
    {ι : Type*} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    (A.map (rclikeToComplex 𝕜)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply]
  rw [← rclikeToComplex_star, ← Matrix.conjTranspose_apply, hA.eq]

private lemma re_trace_cfc_eq_complex
    {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [RCLike 𝕜]
    {H : Matrix ι ι 𝕜} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    RCLike.re (cfc f H).trace =
      Complex.re (cfc f (H.map (rclikeToComplex 𝕜))).trace := by
  set φ := rclikeToComplex 𝕜
  set Hc : Matrix ι ι ℂ := H.map φ
  have hHc : Hc.IsHermitian := isHermitian_map_rclikeToComplex hH
  set U : Matrix ι ι 𝕜 := (hH.eigenvectorUnitary : Matrix ι ι 𝕜)
  set Uc : Matrix ι ι ℂ := U.map φ
  have hUc_conj : Ucᴴ = Uᴴ.map φ := by
    ext i j
    simp only [Uc, Matrix.conjTranspose_apply, Matrix.map_apply]
    exact (rclikeToComplex_star (U j i)).symm
  have hUc_unit : Ucᴴ * Uc = 1 := by
    have h1 : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
    rw [hUc_conj, ← Matrix.map_mul, h1, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have hHc_diag : Hc = Uc * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Ucᴴ := by
    have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hH.spectral_theorem
    calc Hc = (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ).map φ := by
          rw [← hspec]
      _ = Uc * (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).map φ * Ucᴴ := by
          rw [Matrix.map_mul, Matrix.map_mul, hUc_conj]
      _ = Uc * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Ucᴴ := by
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [φ, rclikeToComplex]
          · simp [hij]
  have hchar : Hc.charpoly =
      (Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))).charpoly := by
    conv_lhs => rw [hHc_diag]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUc_unit, Matrix.one_mul]
  have hchar_c : Hc.charpoly =
      (Matrix.diagonal (fun i ↦ (hHc.eigenvalues i : ℂ))).charpoly := by
    set V : Matrix ι ι ℂ := (hHc.eigenvectorUnitary : Matrix ι ι ℂ)
    have hV_unit : Vᴴ * V = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose] using
        Unitary.star_mul_self_of_mem hHc.eigenvectorUnitary.2
    have hspec : Hc = V * Matrix.diagonal (fun i ↦ (hHc.eigenvalues i : ℂ)) * Vᴴ := by
      simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hHc.spectral_theorem
    conv_lhs => rw [hspec]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV_unit, Matrix.one_mul]
  have hdiag_roots (d : ι → ℝ) :
      (Matrix.diagonal (fun i ↦ (d i : ℂ))).charpoly.roots =
        Finset.univ.val.map (fun i ↦ (d i : ℂ)) := by
    rw [Matrix.charpoly_diagonal,
      show (∏ i : ι, (Polynomial.X - Polynomial.C (d i : ℂ))) =
        ((Finset.univ.val.map (fun i ↦ (d i : ℂ))).map
          (fun α ↦ Polynomial.X - Polynomial.C α)).prod by
        rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C]
  have hroots_eq : Finset.univ.val.map (fun i ↦ (hHc.eigenvalues i : ℂ)) =
      Finset.univ.val.map (fun i ↦ (hH.eigenvalues i : ℂ)) := by
    rw [← hdiag_roots hHc.eigenvalues, ← hchar_c, hchar, hdiag_roots hH.eigenvalues]
  have heig_eq : Finset.univ.val.map hHc.eigenvalues = Finset.univ.val.map hH.eigenvalues := by
    have hre := congrArg (Multiset.map Complex.re) hroots_eq
    simpa only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] using hre
  have hsum_eq : ∑ i : ι, f (hH.eigenvalues i) = ∑ i : ι, f (hHc.eigenvalues i) := by
    have hmap := congrArg (fun s : Multiset ℝ ↦ (s.map f).sum) heig_eq.symm
    simpa only [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum] using hmap
  rw [hH.trace_cfc, hHc.trace_cfc, map_sum, Complex.re_sum]
  simp only [RCLike.ofReal_re]
  exact hsum_eq

private lemma iteratedDeriv_eval_eq_eval_iterate_derivative (m : ℕ) (p : ℝ[X]) :
    iteratedDeriv m (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ (Polynomial.derivative^[m] p).eval x := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hd : deriv (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ p.derivative.eval x := by
      ext x
      exact (p.hasDerivAt x).deriv
    rw [hd]
    exact ih p.derivative

private lemma matrix_affine_pow_poly_natDegree_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) (d : ℕ) :
    let M : Matrix ι ι ℂ[X] := X.map Polynomial.C + (Polynomial.X : ℂ[X]) • Y.map Polynomial.C
    ∀ i j : ι, ((M ^ d) i j).natDegree ≤ d := by
  intro M
  have hM_deg : ∀ i j : ι, (M i j).natDegree ≤ 1 := fun i j ↦ by
    dsimp [M]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · calc ((Polynomial.X : ℂ[X]) * Polynomial.C (Y i j)).natDegree
          ≤ (Polynomial.X : ℂ[X]).natDegree + (Polynomial.C (Y i j)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 := by simp
  induction d with
  | zero =>
    intro i j
    by_cases hij : i = j <;> simp [hij]
  | succ d ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k _ ↦ ?_⟩
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add (ih i k) (hM_deg k j))

private lemma iteratedDeriv_re_trace_cfc_poly_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {m : ℕ} {P : ℝ[X]} (hP : P.natDegree < m) :
    iteratedDeriv m (fun t : ℝ ↦
      Complex.re (cfc (fun x : ℝ ↦ P.eval x) (X + t • Y)).trace) 0 = 0 := by
  set M : Matrix ι ι ℂ[X] := X.map Polynomial.C + (Polynomial.X : ℂ[X]) • Y.map Polynomial.C
  have hM_eval : ∀ (t : ℝ) (d : ℕ),
      (M ^ d).map (Polynomial.evalRingHom (t : ℂ)) = (X + t • Y) ^ d := by
    intro t d
    induction d with
    | zero =>
      simp [Matrix.map_one]
    | succ d ih =>
      rw [pow_succ, pow_succ, Matrix.map_mul, ih]
      congr 1
      ext i j
      simp [M, Complex.real_smul]
      ring
  set QC : ℂ[X] := ∑ d ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff d : ℂ) * (M ^ d).trace
  have hQC_deg : QC.natDegree < m := by
    have hle : QC.natDegree ≤ P.natDegree := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun d hd ↦ ?_⟩
      have hd_le : d ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp only [Polynomial.natDegree_C, zero_add]
      refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun i _ ↦ (matrix_affine_pow_poly_natDegree_le X Y d i i).trans hd_le⟩
    exact lt_of_le_of_lt hle hP
  have hQC_eval : ∀ t : ℝ,
      QC.eval (t : ℂ) = (cfc (fun x : ℝ ↦ P.eval x) (X + t • Y)).trace := by
    intro t
    have hXY : (X + t • Y).IsHermitian :=
      hX.add (hY.smul (IsSelfAdjoint.all t))
    rw [cfc_polynomial P (X + t • Y) hXY.isSelfAdjoint]
    conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [map_sum, Matrix.trace_sum]
    dsimp [QC]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      Complex.real_smul]
    rw [← hM_eval t d]
    congr 1
    simp [Matrix.trace, Matrix.diag, ← Polynomial.coe_evalRingHom, map_sum]
  set QR : ℝ[X] := ∑ d ∈ Finset.range (QC.natDegree + 1),
    Polynomial.C (QC.coeff d).re * Polynomial.X ^ d
  have hQR_deg : QR.natDegree < m := by
    have hle : QR.natDegree ≤ QC.natDegree := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun d hd ↦ ?_⟩
      have hd_le : d ≤ QC.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hd_le
    exact lt_of_le_of_lt hle hQC_deg
  have hQR_eval : ∀ t : ℝ,
      Complex.re (cfc (fun x : ℝ ↦ P.eval x) (X + t • Y)).trace = QR.eval t := by
    intro t
    rw [← hQC_eval t]
    conv_lhs => rw [QC.as_sum_range_C_mul_X_pow]
    dsimp [QR]
    rw [← Polynomial.coe_evalRingHom, ← Polynomial.coe_evalRingHom, map_sum, Complex.re_sum,
      map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hfun : (fun t : ℝ ↦ Complex.re (cfc (fun x : ℝ ↦ P.eval x) (X + t • Y)).trace) =
      fun t : ℝ ↦ QR.eval t := funext hQR_eval
  simp [hfun, iteratedDeriv_eval_eq_eval_iterate_derivative,
    Polynomial.iterate_derivative_eq_zero hQR_deg]

private lemma contDiff_kernel_rpow (u : ℝ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ ((s - u) ^ 2 + ε ^ 2) ^ ((k : ℝ) - 1 / 2)) := by
  have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ (s - u) ^ 2 + ε ^ 2) :=
    ((contDiff_id.sub contDiff_const).pow 2).add contDiff_const
  refine hbase.rpow_const_of_ne fun s ↦ ?_
  positivity

private lemma iteratedDeriv_zero_fun (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun _ : ℝ ↦ (0 : ℝ)) t = 0 := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) :=
      funext ih
    rw [hfun, deriv_const]

private lemma iteratedDeriv_finset_sum_smooth {α : Type*} (s : Finset α)
    (F : α → ℝ → ℝ) (hF : ∀ a ∈ s, ContDiff ℝ (⊤ : ℕ∞) (F a)) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun x : ℝ ↦ ∑ a ∈ s, F a x) t =
      ∑ a ∈ s, iteratedDeriv m (F a) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact iteratedDeriv_zero_fun m t
  | insert a s ha ih =>
    have hFa : ContDiffAt ℝ m (F a) t :=
      ((hF a (Finset.mem_insert_self a s)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hFs : ContDiffAt ℝ m (fun x : ℝ ↦ ∑ b ∈ s, F b x) t := by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ ∑ b ∈ s, F b x) :=
        ContDiff.sum fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)
      exact (hcd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hfun : (fun x : ℝ ↦ ∑ b ∈ insert a s, F b x) =
        fun x : ℝ ↦ F a x + ∑ b ∈ s, F b x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, iteratedDeriv_fun_add hFa hFs, Finset.sum_insert ha,
      ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)]

private lemma heinavaara_even_trace_deriv_nonneg_complex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {m : ℕ} (hm : Even m) {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hf_deriv : ∀ x : ℝ, 0 ≤ iteratedDeriv m f x) :
    0 ≤ iteratedDeriv m (fun t : ℝ ↦ Complex.re (cfc f (X + t • Y)).trace) 0 := by
  have hf_inf : ContDiff ℝ (⊤ : ℕ∞) f := hf.of_le le_top
  obtain ⟨k, rfl⟩ := hm
  rw [← two_mul] at hf_deriv ⊢
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.mul_zero, iteratedDeriv_zero, zero_smul, add_zero]
    rw [hX.trace_cfc, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simpa [iteratedDeriv_zero] using hf_deriv (hX.eigenvalues i)
  · obtain ⟨R, hR, C, hC, hbound⟩ :=
      exists_C_norm_iteratedDeriv_re_trace_cfc_le hX hY (2 * k)
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hη' : 0 < η / (C + 1) := div_pos hη (by linarith)
    obtain ⟨ε, hε, n, w, u, P, hw_nonneg, hP_deg, happrox⟩ :=
      PaperLib.Real.exists_mollifier_sum_approx_of_iteratedDeriv_nonneg hk hR hf_inf hf_deriv hη'
    set K : Fin n → ℝ → ℝ := fun r s ↦ ((s - u r) ^ 2 + ε ^ 2) ^ ((k : ℝ) - 1 / 2)
    set S : ℝ → ℝ := fun s ↦ ∑ r : Fin n, w r * K r s
    set h : ℝ → ℝ := fun s ↦ S s + P.eval s
    set d : ℝ → ℝ := fun s ↦ f s - h s
    have hK_cd : ∀ r : Fin n, ContDiff ℝ (⊤ : ℕ∞) (K r) := fun r ↦
      contDiff_kernel_rpow (u r) hε k
    have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S :=
      ContDiff.sum fun r _ ↦ contDiff_const.mul (hK_cd r)
    have hP_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ P.eval s) := by
      simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) P (⊤ : ℕ∞))
    have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := hS_cd.add hP_cd
    have hd_cd : ContDiff ℝ (⊤ : ℕ∞) d := hf_inf.sub hh_cd
    have hdecomp : (fun t : ℝ ↦ Complex.re (cfc f (X + t • Y)).trace) =
        fun t : ℝ ↦ Complex.re (cfc d (X + t • Y)).trace +
          ((∑ r : Fin n, w r * Complex.re (cfc (K r) (X + t • Y)).trace) +
            Complex.re (cfc (fun s : ℝ ↦ P.eval s) (X + t • Y)).trace) := by
      ext t
      have hXY : (X + t • Y).IsHermitian := hX.add (hY.smul (IsSelfAdjoint.all t))
      have hre_tr (g : ℝ → ℝ) : Complex.re (cfc g (X + t • Y)).trace =
          ∑ i : ι, g (hXY.eigenvalues i) := by
        rw [hXY.trace_cfc, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      simp only [hre_tr, d, h, S, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hd_tr_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ ↦ Complex.re (cfc d (X + t • Y)).trace) :=
      contDiff_re_trace_cfc_affine hX hY hd_cd
    have hK_tr_cd : ∀ r : Fin n, ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ ↦ w r * Complex.re (cfc (K r) (X + t • Y)).trace) := fun r ↦
      contDiff_const.mul (contDiff_re_trace_cfc_affine hX hY (hK_cd r))
    have hS_tr_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ ↦ ∑ r : Fin n, w r * Complex.re (cfc (K r) (X + t • Y)).trace) :=
      ContDiff.sum fun r _ ↦ hK_tr_cd r
    have hP_tr_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ ↦ Complex.re (cfc (fun s : ℝ ↦ P.eval s) (X + t • Y)).trace) :=
      contDiff_re_trace_cfc_affine hX hY hP_cd
    have hiter : iteratedDeriv (2 * k) (fun t : ℝ ↦ Complex.re (cfc f (X + t • Y)).trace) 0 =
        iteratedDeriv (2 * k) (fun t : ℝ ↦ Complex.re (cfc d (X + t • Y)).trace) 0 +
          (∑ r : Fin n, w r * iteratedDeriv (2 * k)
            (fun t : ℝ ↦ Complex.re (cfc (K r) (X + t • Y)).trace) 0) := by
      rw [hdecomp,
        iteratedDeriv_fun_add
          (hd_tr_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          ((hS_tr_cd.add hP_tr_cd).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
        iteratedDeriv_fun_add
          (hS_tr_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          (hP_tr_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
        iteratedDeriv_re_trace_cfc_poly_eq_zero hX hY hP_deg, add_zero,
        iteratedDeriv_finset_sum_smooth Finset.univ _ (fun r _ ↦ hK_tr_cd r)]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [iteratedDeriv_const_mul_field]
    have hsum_nonneg : 0 ≤ ∑ r : Fin n, w r * iteratedDeriv (2 * k)
        (fun t : ℝ ↦ Complex.re (cfc (K r) (X + t • Y)).trace) 0 :=
      Finset.sum_nonneg fun r _ ↦
        mul_nonneg (hw_nonneg r)
          (re_iteratedDeriv_even_trace_cfc_sq_add_rpow_nonneg hX hY (u r) hε hk)
    have hrem_le : |iteratedDeriv (2 * k) (fun t : ℝ ↦ Complex.re (cfc d (X + t • Y)).trace) 0| ≤
        C * (η / (C + 1)) := hbound d hd_cd (η / (C + 1)) happrox
    have hCη : C * (η / (C + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < C + 1)]
      nlinarith
    have hrem_ge : -η ≤ iteratedDeriv (2 * k)
        (fun t : ℝ ↦ Complex.re (cfc d (X + t • Y)).trace) 0 := by
      linarith [(abs_le.mp hrem_le).1]
    linarith [hiter, hsum_nonneg, hrem_ge]

end HeinavaaraProof

/-- **Heinävaara's even-order trace derivative positivity theorem** (O. Heinävaara (2025),
*Tracial joint spectral measures*, *Invent. Math.* 239(2), 505–526, Corollary 1.2). If `X` and `Y`
are Hermitian matrices over `𝕜` (`ℝ` or `ℂ`), `m` is even, and `f : ℝ → ℝ` is real-analytic with
`0 ≤ iteratedDeriv m f x` for all `x : ℝ`, then the `m`-th derivative of
`t ↦ RCLike.re (cfc f (X + t • Y)).trace` at `t = 0` is nonnegative. -/
theorem heinavaara_even_trace_deriv_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [RCLike 𝕜]
    {X Y : Matrix ι ι 𝕜} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {m : ℕ} (hm : Even m) {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hf_deriv : ∀ x : ℝ, 0 ≤ iteratedDeriv m f x) :
    0 ≤ iteratedDeriv m (fun t : ℝ ↦ RCLike.re (cfc f (X + t • Y)).trace) 0 := by
  set Xc : Matrix ι ι ℂ := X.map (rclikeToComplex 𝕜)
  set Yc : Matrix ι ι ℂ := Y.map (rclikeToComplex 𝕜)
  have hXc : Xc.IsHermitian := isHermitian_map_rclikeToComplex hX
  have hYc : Yc.IsHermitian := isHermitian_map_rclikeToComplex hY
  have hfun : (fun t : ℝ ↦ RCLike.re (cfc f (X + t • Y)).trace) =
      fun t : ℝ ↦ Complex.re (cfc f (Xc + t • Yc)).trace := by
    ext t
    have hXY : (X + t • Y).IsHermitian := hX.add (hY.smul (IsSelfAdjoint.all t))
    have hmap : (X + t • Y).map (rclikeToComplex 𝕜) = Xc + t • Yc := by
      ext i j
      simp [Xc, Yc, rclikeToComplex_real_smul]
    rw [re_trace_cfc_eq_complex hXY f, hmap]
  rw [hfun]
  exact heinavaara_even_trace_deriv_nonneg_complex hXc hYc hm hf hf_deriv

/-- **Normalized-trace corollary of Heinävaara's theorem.** Under the hypotheses of
`PaperLib.Matrix.heinavaara_even_trace_deriv_nonneg` for nonempty `ι`, the `m`-th derivative of the
normalized real trace `t ↦ RCLike.re ((Fintype.card ι : 𝕜)⁻¹ * (cfc f (X + t • Y)).trace)` at
`t = 0` is nonnegative. -/
theorem normalizedTrace_heinavaara_even_trace_deriv_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [RCLike 𝕜] [Nonempty ι]
    {X Y : Matrix ι ι 𝕜} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {m : ℕ} (hm : Even m) {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hf_deriv : ∀ x : ℝ, 0 ≤ iteratedDeriv m f x) :
    0 ≤ iteratedDeriv m (fun t : ℝ ↦
      RCLike.re (((Fintype.card ι : 𝕜)⁻¹) * (cfc f (X + t • Y)).trace)) 0 := by
  have hfun : (fun t : ℝ ↦ RCLike.re (((Fintype.card ι : 𝕜)⁻¹) * (cfc f (X + t • Y)).trace)) =
      fun t : ℝ ↦ (Fintype.card ι : ℝ)⁻¹ * RCLike.re (cfc f (X + t • Y)).trace := by
    ext t
    rw [show (Fintype.card ι : 𝕜)⁻¹ = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : 𝕜) by simp]
    exact RCLike.re_ofReal_mul _ _
  rw [hfun, iteratedDeriv_const_mul_field]
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact mul_nonneg hcard.le (heinavaara_even_trace_deriv_nonneg hX hY hm hf hf_deriv)

/-- **Polynomial specialization of Heinävaara's theorem.** For any real polynomial `p : ℝ[X]`
whose `m`-th formal derivative is globally nonnegative on `ℝ` with `m` even, the `m`-th
derivative of `t ↦ RCLike.re (Polynomial.aeval (X + t • Y) (p.map (algebraMap ℝ 𝕜))).trace` at
`t = 0` is nonnegative. -/
theorem aeval_heinavaara_even_trace_deriv_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [RCLike 𝕜]
    {X Y : Matrix ι ι 𝕜} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {m : ℕ} (hm : Even m) (p : ℝ[X])
    (hp_deriv : ∀ x : ℝ, 0 ≤ (Polynomial.derivative^[m] p).eval x) :
    0 ≤ iteratedDeriv m (fun t : ℝ ↦
      RCLike.re (Polynomial.aeval (X + t • Y) (p.map (algebraMap ℝ 𝕜))).trace) 0 := by
  have hXY : ∀ t : ℝ, (X + t • Y).IsHermitian := fun t ↦ by
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, star_trivial, hX.eq, hY.eq]
  have hfun : (fun t : ℝ ↦
      RCLike.re (Polynomial.aeval (X + t • Y) (p.map (algebraMap ℝ 𝕜))).trace) =
      fun t : ℝ ↦ RCLike.re (cfc (fun x : ℝ ↦ p.eval x) (X + t • Y)).trace := by
    ext t
    rw [Polynomial.aeval_map_algebraMap, ← cfc_polynomial p (X + t • Y) (hXY t).isSelfAdjoint]
  rw [hfun]
  have hcd : ContDiff ℝ ⊤ (fun x : ℝ ↦ p.eval x) := by
    simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) p ⊤)
  have hf_deriv : ∀ x : ℝ, 0 ≤ iteratedDeriv m (fun x : ℝ ↦ p.eval x) x := fun x ↦ by
    rw [iteratedDeriv_eval_eq_eval_iterate_derivative]
    exact hp_deriv x
  exact heinavaara_even_trace_deriv_nonneg hX hY hm hcd hf_deriv

/-- **Second-order trace derivative positivity (under standard Lean axioms).** For Hermitian
matrices `X` and `Y` and `f : ℝ → ℝ` of class `C²` with `0 ≤ deriv (deriv f) x` for all `x : ℝ`,
the second derivative of `t ↦ RCLike.re (cfc f (X + t • Y)).trace` at `t = 0` is nonnegative. -/
theorem re_iteratedDeriv_two_trace_cfc_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [RCLike 𝕜]
    {X Y : Matrix ι ι 𝕜} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_deriv : ∀ x : ℝ, 0 ≤ deriv (deriv f) x) :
    0 ≤ iteratedDeriv 2 (fun t : ℝ ↦ RCLike.re (cfc f (X + t • Y)).trace) 0 := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
  let A₀ : selfAdjoint (Matrix ι ι 𝕜) := ⟨X, hX.isSelfAdjoint⟩
  let H : selfAdjoint (Matrix ι ι 𝕜) := ⟨Y, hY.isSelfAdjoint⟩
  let γ : ℝ → selfAdjoint (Matrix ι ι 𝕜) := fun t ↦ A₀ + t • H
  have hγ_coe : ∀ t : ℝ, ((γ t : selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜) = X + t • Y :=
    fun _ ↦ rfl
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ H t := fun t ↦ by
    convert ((hasDerivAt_id t).smul_const H).const_add A₀ using 1 <;> simp [γ]
  have hg1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ RCLike.re (cfc f (X + s • Y)).trace)
      (RCLike.re (traceSpectralGradCLM f (γ t) H)) t := fun t ↦ by
    have hcomp := (RCLike.reCLM.hasFDerivAt.comp (γ t)
      (hasFDerivAt_traceSpectralFun (hf.of_le (by norm_num)) (γ t))).comp_hasDerivAt t
      (hγ_deriv t)
    simpa only [Function.comp_def, RCLike.reCLM_apply, ContinuousLinearMap.comp_apply,
      traceSpectralFun_def, hγ_coe] using hcomp
  have hderiv1 : deriv (fun s : ℝ ↦ RCLike.re (cfc f (X + s • Y)).trace) =
      fun t : ℝ ↦ RCLike.re (traceSpectralGradCLM f (γ t) H) := by
    ext t
    exact (hg1 t).deriv
  have hg2 : HasDerivAt (fun t : ℝ ↦ RCLike.re (traceSpectralGradCLM f (γ t) H))
      (RCLike.re (traceSpectralHessianCLM f A₀ H H)) 0 := by
    have hγ0 : γ 0 = A₀ := by simp [γ]
    have hgrad := hasFDerivAt_traceSpectralGradCLM hf A₀
    rw [← hγ0] at hgrad
    have hcomp := ((RCLike.reCLM.hasFDerivAt.comp (traceSpectralGradCLM f (γ 0))
      ((ContinuousLinearMap.apply ℝ 𝕜 H).hasFDerivAt)).comp (γ 0) hgrad).comp_hasDerivAt 0
      (hγ_deriv 0)
    simpa only [Function.comp_def, RCLike.reCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, hγ0] using hcomp
  have hit2 : iteratedDeriv 2 (fun t : ℝ ↦ RCLike.re (cfc f (X + t • Y)).trace) 0 =
      RCLike.re (traceSpectralHessianCLM f A₀ H H) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1]
    exact hg2.deriv
  rw [hit2]
  have hdf_diff : Differentiable ℝ (deriv f) := by
    rw [← iteratedDeriv_one]
    exact hf.differentiable_iteratedDeriv 1 (by norm_num)
  have hmono : Monotone (deriv f) := monotone_of_deriv_nonneg hdf_diff hf_deriv
  refine re_traceSpectralHessianCLM_self_nonneg (fun i j ↦ ?_) H
  dsimp only
  set hA₀ : (A₀ : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A₀.2
  rcases eq_or_ne (hA₀.eigenvalues j) (hA₀.eigenvalues i) with h | h
  · rw [h, dslope_same]
    exact hf_deriv _
  · rw [dslope_of_ne _ h, slope_def_field]
    rcases lt_or_gt_of_ne h with hlt | hlt
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmono hlt.le)) (sub_nonpos.mpr hlt.le)
    · exact div_nonneg (sub_nonneg.mpr (hmono hlt.le)) (sub_nonneg.mpr hlt.le)

/-- **Odd-order sharpness counterexample (under standard Lean axioms).** For `m = 3` (odd),
evenness cannot be dropped in `PaperLib.Matrix.heinavaara_even_trace_deriv_nonneg`: taking `X = 0`,
`Y = -1` in `M₁(ℂ)` and `f x = x ^ 3` satisfies `0 ≤ iteratedDeriv 3 f x` for all `x : ℝ`,
while the third trace derivative at `t = 0` equals `-6 < 0`. -/
theorem counterexample_odd_three_trace_deriv_neg :
    ∃ (f : ℝ → ℝ) (X Y : Matrix (Fin 1) (Fin 1) ℂ),
      X.IsHermitian ∧ Y.IsHermitian ∧ ContDiff ℝ ⊤ f ∧
        (∀ x, 0 ≤ iteratedDeriv 3 f x) ∧
        iteratedDeriv 3 (fun t : ℝ ↦ RCLike.re (cfc f (X + t • Y)).trace) 0 < 0 := by
  refine ⟨fun x : ℝ ↦ x ^ 3, 0, -1, isHermitian_zero, isHermitian_one.neg,
    contDiff_id.pow 3, fun x ↦ ?_, ?_⟩
  · rw [iteratedDeriv_pow]
    norm_num
  · have hXY : ∀ t : ℝ, ((0 : Matrix (Fin 1) (Fin 1) ℂ) + t • (-1)).IsHermitian := fun t ↦ by
      rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_zero,
        conjTranspose_neg, conjTranspose_one, star_trivial]
    have hfun : (fun t : ℝ ↦
        RCLike.re (cfc (fun x : ℝ ↦ x ^ 3) ((0 : Matrix (Fin 1) (Fin 1) ℂ) + t • (-1))).trace) =
        fun t : ℝ ↦ -(t ^ 3) := by
      ext t
      rw [cfc_pow_id (R := ℝ) ((0 : Matrix (Fin 1) (Fin 1) ℂ) + t • (-1)) 3
        (hXY t).isSelfAdjoint]
      rw [show (0 : Matrix (Fin 1) (Fin 1) ℂ) + t • (-1) = (-t) • (1 : Matrix (Fin 1) (Fin 1) ℂ) by
        simp [smul_neg]]
      rw [smul_pow, one_pow, trace_smul, trace_one, Fintype.card_fin, Nat.cast_one,
        RCLike.real_smul_eq_coe_mul, mul_one]
      norm_cast
      ring
    rw [hfun, iteratedDeriv_fun_neg, iteratedDeriv_pow]
    norm_num

end PaperLib.Matrix
