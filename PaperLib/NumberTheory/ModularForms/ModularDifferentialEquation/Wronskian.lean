module

public import PaperLib.NumberTheory.ModularForms.QuasiModular

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Holomorphic Wronskians, Quasimodular Orbit Bases, and Low-Depth Dimension Formulas

For holomorphic functions $y_0, \dots, y_m : \mathbb{H} \to \mathbb{C}$ on the upper half-plane,
we define the normalized Wronskian matrix $(D^j y_s(\tau))_{0 \le j, s \le m}$ and its determinant,
and prove by local disk reduction and analytic continuation that vanishing of the Wronskian on
$\mathbb{H}$ implies $\mathbb{C}$-linear dependence. For a level-one quasimodular form
$f \in \widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z}))$ with component witness
$F = (F_0, \dots, F_r)$, we construct its weight-$(w - r)$ covariant orbit basis
$(y_0, \dots, y_r)$, prove $\mathbb{C}$-linear independence when $f \ne 0$, construct the
$(r + 1) \times (r + 1)$ symmetric-power representation of $\mathrm{SL}_2(\mathbb{Z})$ governing
the right slash action on $(y_0, \dots, y_r)$ and prove its determinant equals $1$, establish
repeated factorization by $\Delta$ for level-one modular forms vanishing at $i\infty$, and compute
$\dim_{\mathbb{C}} \widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z}))$ for $r \le 4$, all under
standard Lean axioms.

## Main definitions

- `PaperLib.Derivative.wronskianMatrix`, `PaperLib.Derivative.wronskianDet`: normalized
  holomorphic Wronskian matrix $(D^j y_s(\tau))_{0 \le j, s \le m}$ and its determinant on
  $\mathbb{H}$.
- `PaperLib.ModularForm.quasiModularOrbitBasis`: weight-$(w - r)$ covariant orbit basis
  $(y_0, \dots, y_r)$ attached to a quasimodular witness $F$.
- `PaperLib.ModularForm.symPowMatrix`: $(r + 1) \times (r + 1)$ symmetric-power representation
  of $\mathrm{SL}_2(\mathbb{Z})$.

## Main results

- `PaperLib.Derivative.mdifferentiable_wronskianDet`,
  `PaperLib.Derivative.wronskianMatrix_sum_smul`, `PaperLib.Derivative.wronskianDet_sum_smul`,
  `PaperLib.Derivative.exists_linearDependent_of_wronskianDet_eq_zero`,
  `PaperLib.Derivative.wronskianDet_ne_zero_of_linearIndependent`: holomorphy, column-change law,
  and linear independence criterion for the holomorphic Wronskian on $\mathbb{H}$.
- `PaperLib.ModularForm.eq_zero_of_periodic_sum_tau_pow_eq_zero`,
  `PaperLib.ModularForm.IsQuasiModularWitness.periodic`,
  `PaperLib.ModularForm.IsQuasiModularWitness.isBoundedAtImInfty`,
  `PaperLib.ModularForm.linearIndependent_quasiModularOrbitBasis`: polynomial-in-$\tau$
  independence over $1$-periodic functions, component regularity, and linear independence of the
  quasimodular orbit basis.
- `PaperLib.ModularForm.slash_sub_depth_eq_sum_quasiModularOrbitBasis`,
  `PaperLib.ModularForm.quasiModularOrbitBasis_slash`, `PaperLib.ModularForm.det_symPowMatrix`:
  slash transformation of the orbit basis via `symPowMatrix` and unimodularity.
- `PaperLib.ModularForm.exists_discriminant_pow_mul_of_qExpansion_coeff_eq_zero`,
  `PaperLib.ModularForm.weight_ge_and_ne_two_of_qExpansion_coeff_eq_zero`,
  `PaperLib.ModularForm.quasiModularSubmodule_top_eq_bot_of_odd`,
  `PaperLib.ModularForm.finrank_quasiModularSubmodule_top_zero`,
  `PaperLib.ModularForm.finrank_quasiModularSubmodule_top_of_le_four`,
  `PaperLib.ModularForm.finrank_quasiModularSubmodule_top_of_dvd_twelve`: $\Delta^v$ factorization,
  weight bounds, and low-depth quasimodular dimension formulas.

## References

- M. Kaneko and D. Zagier, *A Generalized Jacobi Theta Function and Quasimodular Forms*,
  in *The Moduli Space of Curves*, Birkhäuser, 1995, DOI:10.1007/978-1-4612-4264-2_6.
- M. Kaneko and M. Koike, *On Modular Forms Arising from a Differential Equation of Hypergeometric
  Type*, Ramanujan J. 7 (2003), DOI:10.1023/a:1026291027692.
- P. J. Grabner, *Quasimodular forms as solutions of modular differential equations*,
  Int. J. Number Theory 16 (2020), DOI:10.1142/s1793042120501158.
-/

public noncomputable section

namespace PaperLib

open UpperHalfPlane hiding I
open Real Complex Matrix.SpecialLinearGroup ModularGroup _root_.Derivative _root_.ModularForm
open scoped Manifold Matrix MatrixGroups ModularForm Polynomial Topology

/-! ### 1. Holomorphic Wronskian Nonvanishing on $\mathbb{H}$ -/
namespace Derivative

/-- The $(m + 1) \times (m + 1)$ normalized Wronskian matrix
$(D^j y_s(\tau))_{0 \le j, s \le m}$ of a tuple $y : \mathrm{Fin}(m + 1) \to \mathbb{H} \to
\mathbb{C}$ evaluated at $\tau \in \mathbb{H}$, where $D = (2\pi i)^{-1} \frac{d}{d\tau}$. -/
def wronskianMatrix {m : ℕ} (y : Fin (m + 1) → ℍ → ℂ) (τ : ℍ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun j s : Fin (m + 1) ↦ ((normalizedDerivOfComplex)^[(j : ℕ)] (y s)) τ

/-- Entrywise formula for `PaperLib.Derivative.wronskianMatrix`. -/
@[grind =] theorem wronskianMatrix_apply {m : ℕ} (y : Fin (m + 1) → ℍ → ℂ) (τ : ℍ)
    (j s : Fin (m + 1)) :
    wronskianMatrix y τ j s = ((normalizedDerivOfComplex)^[(j : ℕ)] (y s)) τ := (rfl)

/-- The normalized Wronskian determinant $\det(D^j y_s(\tau))_{0 \le j, s \le m}$ on
$\mathbb{H}$. -/
def wronskianDet {m : ℕ} (y : Fin (m + 1) → ℍ → ℂ) (τ : ℍ) : ℂ := (wronskianMatrix y τ).det

/-- Pointwise evaluation formula for `PaperLib.Derivative.wronskianDet`. -/
@[grind =] theorem wronskianDet_apply {m : ℕ} (y : Fin (m + 1) → ℍ → ℂ) (τ : ℍ) :
    wronskianDet y τ = (wronskianMatrix y τ).det := (rfl)

private lemma mdifferentiable_iterate_normalizedDerivOfComplex {g : ℍ → ℂ} (hg : MDiff g)
    (j : ℕ) : MDiff ((normalizedDerivOfComplex)^[j] g) := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact normalizedDerivOfComplex_mdifferentiable ih

/-- Holomorphy of the normalized Wronskian determinant of holomorphic functions on $\mathbb{H}$. -/
theorem mdifferentiable_wronskianDet {m : ℕ} {y : Fin (m + 1) → ℍ → ℂ}
    (hy : ∀ s, MDiff (y s)) : MDiff (wronskianDet y) := by
  have hfn : wronskianDet y = ∑ σ : Equiv.Perm (Fin (m + 1)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • ∏ s : Fin (m + 1),
        (normalizedDerivOfComplex)^[(σ s : ℕ)] (y s) := by
    ext τ
    simp [wronskianDet_apply, wronskianMatrix_apply, Matrix.det_apply, Finset.sum_apply,
      Finset.prod_apply, Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  refine MDifferentiable.sum fun σ _ ↦ ?_
  refine MDifferentiable.const_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) ?_
  classical
  exact Finset.prod_induction _ (fun f : ℍ → ℂ ↦ MDiff f) (fun _ _ h₁ h₂ ↦ h₁.mul h₂)
    mdifferentiable_const fun s _ ↦ mdifferentiable_iterate_normalizedDerivOfComplex (hy s) _

private lemma normalizedDerivOfComplex_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (g : ι → ℍ → ℂ) (hg : ∀ i ∈ s, MDiff (g i)) :
    normalizedDerivOfComplex (∑ i ∈ s, c i • g i) =
      ∑ i ∈ s, c i • normalizedDerivOfComplex (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact normalizedDerivOfComplex_const 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      normalizedDerivOfComplex_add _ _
        (MDifferentiable.const_smul (c a) (hg a (Finset.mem_insert_self a s)))
        (MDifferentiable.sum fun i hi ↦
          MDifferentiable.const_smul (c i) (hg i (Finset.mem_insert_of_mem hi))),
      normalizedDerivOfComplex_smul _ _ (hg a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

private lemma iterate_normalizedDerivOfComplex_sum_smul {m : ℕ} {y : Fin (m + 1) → ℍ → ℂ}
    (hy : ∀ s, MDiff (y s)) (c : Fin (m + 1) → ℂ) (j : ℕ) :
    (normalizedDerivOfComplex)^[j] (∑ s, c s • y s) =
      ∑ s, c s • (normalizedDerivOfComplex)^[j] (y s) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, normalizedDerivOfComplex_sum_smul _ _ _
      fun s _ ↦ mdifferentiable_iterate_normalizedDerivOfComplex (hy s) j]
    simp_rw [Function.iterate_succ_apply']

/-- Right matrix multiplication of `PaperLib.Derivative.wronskianMatrix` under $\mathbb{C}$-linear
change of columns. -/
theorem wronskianMatrix_sum_smul {m : ℕ} {y : Fin (m + 1) → ℍ → ℂ}
    (hy : ∀ s, MDiff (y s)) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (τ : ℍ) :
    wronskianMatrix (fun t ↦ ∑ s, A s t • y s) τ = wronskianMatrix y τ * A := by
  ext j t; rw [wronskianMatrix_apply, iterate_normalizedDerivOfComplex_sum_smul hy]
  simp [wronskianMatrix_apply, Matrix.mul_apply, Finset.sum_apply, mul_comm]

/-- Scalar change of columns multiplies `PaperLib.Derivative.wronskianDet` by the matrix
determinant. -/
theorem wronskianDet_sum_smul {m : ℕ} {y : Fin (m + 1) → ℍ → ℂ}
    (hy : ∀ s, MDiff (y s)) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (τ : ℍ) :
    wronskianDet (fun t ↦ ∑ s, A s t • y s) τ = wronskianDet y τ * A.det := by
  rw [wronskianDet_apply, wronskianMatrix_sum_smul hy, Matrix.det_mul, ← wronskianDet_apply]

private lemma iterate_normalizedDerivOfComplex_eq_iteratedDeriv (g : ℍ → ℂ) (j : ℕ) (τ : ℍ) :
    ((normalizedDerivOfComplex)^[j] g) τ =
      (2 * π * I)⁻¹ ^ j * iteratedDeriv j (g ∘ ofComplex) (τ : ℂ) := by
  induction j generalizing τ with
  | zero => simp [ofComplex_apply]
  | succ j ih =>
    rw [Function.iterate_succ_apply', normalizedDerivOfComplex]
    have hev : (((normalizedDerivOfComplex)^[j] g) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        fun w ↦ (2 * π * I)⁻¹ ^ j * iteratedDeriv j (g ∘ ofComplex) w := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      have hcoe := congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos hw)
      simpa [Function.comp_apply, hcoe] using ih (ofComplex w)
    rw [hev.deriv_eq, deriv_const_mul_field, ← iteratedDeriv_succ, pow_succ']; ring

private lemma differentiableOn_iteratedDeriv_of_isOpen {U : Set ℂ} (hU : IsOpen U)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (j : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv j g) U := by
  induction j with
  | zero => simpa using hg
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv hU

private lemma differentiableOn_matrix_det {n : ℕ} {U : Set ℂ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) U) :
    DifferentiableOn ℂ (fun z ↦ (A z).det) U := by
  have hfn : (fun z ↦ (A z).det) = fun z ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin n, A z (σ j) j := by
    ext z; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hfn]; refine DifferentiableOn.fun_sum fun σ _ ↦ ?_
  have hprod : ∀ s : Finset (Fin n), DifferentiableOn ℂ (fun z ↦ ∏ j ∈ s, A z (σ j) j) U := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp [differentiableOn_const]
    | insert a s ha ih => simpa [Finset.prod_insert ha] using (hA (σ a) a).fun_mul ih
  exact (hprod Finset.univ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)

private lemma differentiableOn_adjugate_apply {n : ℕ} {U : Set ℂ}
    {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) U) (i j : Fin n) :
    DifferentiableOn ℂ (fun z ↦ (A z).adjugate i j) U := by
  have hfn : (fun z ↦ (A z).adjugate i j) =
      fun z ↦ (Matrix.updateRow (A z) j (Pi.single i 1)).det := by
    ext z; exact Matrix.adjugate_apply (A z) i j
  rw [hfn]; refine differentiableOn_matrix_det fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr; simp [Matrix.updateRow_self, differentiableOn_const]
  · simpa [Matrix.updateRow_ne hr] using hA r c

private lemma exists_ball_linearDependent_of_det_iteratedDeriv_eq_zero {n : ℕ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) {f : Fin n → ℂ → ℂ}
    (hf : ∀ s, DifferentiableOn ℂ (f s) (Metric.ball z₀ r))
    (hW : ∀ z ∈ Metric.ball z₀ r,
      (Matrix.of fun j s : Fin n ↦ iteratedDeriv (j : ℕ) (f s) z).det = 0) :
    ∃ z₁ : ℂ, ∃ r₁ > 0, Metric.ball z₁ r₁ ⊆ Metric.ball z₀ r ∧
      ∃ c : Fin n → ℂ, c ≠ 0 ∧ ∀ z ∈ Metric.ball z₁ r₁, ∑ s, c s * f s z = 0 := by
  induction n generalizing z₀ r with
  | zero => exact absurd (hW z₀ (Metric.mem_ball_self hr)) (by simp)
  | succ n ih =>
    let M : ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      fun z ↦ Matrix.of fun i j ↦ iteratedDeriv (i : ℕ) (f j) z
    let N : ℂ → Matrix (Fin n) (Fin n) ℂ :=
      fun z ↦ Matrix.of fun i k ↦ iteratedDeriv (i : ℕ) (f k.castSucc) z
    by_cases hN_all : ∀ z ∈ Metric.ball z₀ r, (N z).det = 0
    · obtain ⟨z₁, r₁, hr₁, hsub, c', hc', hsum'⟩ := ih hr (fun k ↦ hf k.castSucc) hN_all
      refine ⟨z₁, r₁, hr₁, hsub, Fin.snoc c' 0, ?_, fun z hz ↦ ?_⟩
      · intro h0; apply hc'; ext k; simpa using congrFun h0 k.castSucc
      · rw [Fin.sum_univ_castSucc]; simpa using hsum' z hz
    · push Not at hN_all
      obtain ⟨z₁, hz₁, hNz₁⟩ := hN_all
      have hM_diff (i j : Fin (n + 1)) :
          DifferentiableOn ℂ (fun z ↦ M z i j) (Metric.ball z₀ r) :=
        differentiableOn_iteratedDeriv_of_isOpen Metric.isOpen_ball (hf j) (i : ℕ)
      have hN_diff : DifferentiableOn ℂ (fun z ↦ (N z).det) (Metric.ball z₀ r) :=
        differentiableOn_matrix_det fun i k ↦ hM_diff i.castSucc k.castSucc
      have hnhds : Metric.ball z₀ r ∩ {w : ℂ | (N w).det ≠ 0} ∈ 𝓝 z₁ :=
        Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz₁)
          ((hN_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz₁)).eventually_ne
            hNz₁)
      obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      have hsub : Metric.ball z₁ r₁ ⊆ Metric.ball z₀ r := fun z hz ↦ (hball hz).1
      have hN_ne : ∀ z ∈ Metric.ball z₁ r₁, (N z).det ≠ 0 := fun z hz ↦ (hball hz).2
      let u : Fin n → ℂ → ℂ := fun k z ↦
        -(((N z).adjugate *ᵥ fun i : Fin n ↦ M z i.castSucc (Fin.last n)) k) / (N z).det
      let b : Fin (n + 1) → ℂ → ℂ := Fin.snoc u (fun _ ↦ 1)
      have hb_diff (j : Fin (n + 1)) : DifferentiableOn ℂ (b j) (Metric.ball z₁ r₁) := by
        refine j.lastCases (by simp [b, differentiableOn_const]) fun k ↦ ?_
        simp only [b, Fin.snoc_castSucc, u, Matrix.mulVec, dotProduct]
        refine DifferentiableOn.div (DifferentiableOn.neg ?_) (hN_diff.mono hsub) hN_ne
        exact DifferentiableOn.fun_sum fun i _ ↦
          (differentiableOn_adjugate_apply (fun a c ↦ (hM_diff a.castSucc c.castSucc).mono
            hsub) k i).fun_mul ((hM_diff i.castSucc (Fin.last n)).mono hsub)
      have hMb (z : ℂ) (hz : z ∈ Metric.ball z₁ r₁) : M z *ᵥ (fun j ↦ b j z) = 0 := by
        obtain ⟨v₀, hv₀, hMv₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hW z (hsub hz))
        have hv_last : v₀ (Fin.last n) ≠ 0 := by
          intro hlast
          have hNv : N z *ᵥ (fun k ↦ v₀ k.castSucc) = 0 := by
            ext i; have hi := congrFun hMv₀ i.castSucc
            simpa [M, N, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hlast] using hi
          have hinit := Matrix.eq_zero_of_mulVec_eq_zero (hN_ne z hz) hNv
          exact hv₀ (funext fun j ↦ j.lastCases hlast fun k ↦ congrFun hinit k)
        let v : Fin (n + 1) → ℂ := fun j ↦ v₀ j / v₀ (Fin.last n)
        have hv1 : v (Fin.last n) = 1 := div_self hv_last
        have hMv : M z *ᵥ v = 0 := by
          ext i; simp only [v, Matrix.mulVec, dotProduct, ← mul_div_assoc, ← Finset.sum_div]
          rw [show ∑ j, M z i j * v₀ j = (M z *ᵥ v₀) i from rfl, hMv₀, Pi.zero_apply, zero_div]
        have hbv : (fun j ↦ b j z) = v := by
          ext j; refine j.lastCases (by simp [b, hv1]) fun k ↦ ?_
          have htop : N z *ᵥ (fun l ↦ v l.castSucc) =
              -fun i : Fin n ↦ M z i.castSucc (Fin.last n) := by
            ext i; have hi := congrFun hMv i.castSucc
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hv1, mul_one,
              Pi.neg_apply, Pi.zero_apply, M, N, Matrix.of_apply, Fin.val_castSucc] at hi ⊢
            linear_combination hi
          have hadj := congrFun (congrArg ((N z).adjugate *ᵥ ·) htop) k
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
            Matrix.mulVec_neg] at hadj
          simp only [b, Fin.snoc_castSucc, u]
          simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hadj
          rw [div_eq_iff (hN_ne z hz), mul_comm]
          exact hadj.symm
        rwa [hbv]
      have hb_deriv (j : Fin (n + 1)) : Set.EqOn (deriv (b j)) 0 (Metric.ball z₁ r₁) := by
        intro z hz; simp only [Pi.zero_apply]
        refine j.lastCases (by simp [b]) fun k ↦ ?_
        have hNdb : N z *ᵥ (fun l : Fin n ↦ deriv (b l.castSucc) z) = 0 := by
          ext i
          let g : ℂ → ℂ := fun w ↦ ∑ s : Fin (n + 1), M w i.castSucc s * b s w
          have hg0 : g =ᶠ[𝓝 z] 0 := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
            exact congrFun (hMb w hw) i.castSucc
          have hdg0 : deriv g z = 0 := by rw [hg0.deriv_eq]; simp
          have hM_at (s : Fin (n + 1)) : HasDerivAt (fun w ↦ M w i.castSucc s)
              (M z i.succ s) z := by
            have hd := ((hM_diff i.castSucc s) z (hsub hz)).differentiableAt
              (Metric.isOpen_ball.mem_nhds (hsub hz))
            simpa [M, Fin.val_castSucc, Fin.val_succ, iteratedDeriv_succ] using hd.hasDerivAt
          have hb_at (s : Fin (n + 1)) : HasDerivAt (b s) (deriv (b s) z) z :=
            ((hb_diff s z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
          have hg_at : HasDerivAt g (∑ s : Fin (n + 1),
              (M z i.succ s * b s z + M z i.castSucc s * deriv (b s) z)) z :=
            HasDerivAt.fun_sum fun s _ ↦ (hM_at s).mul (hb_at s)
          rw [hg_at.deriv, Finset.sum_add_distrib,
            show ∑ s : Fin (n + 1), M z i.succ s * b s z = (M z *ᵥ fun s ↦ b s z) i.succ from rfl,
            hMb z hz, Pi.zero_apply, zero_add, Fin.sum_univ_castSucc] at hdg0
          simpa [b, N, M, Matrix.mulVec, dotProduct] using hdg0
        exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (hN_ne z hz) hNdb) k
      have hb_const (j : Fin (n + 1)) (z : ℂ) (hz : z ∈ Metric.ball z₁ r₁) :
          b j z = b j z₁ :=
        Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₁ r₁).isPreconnected
          (hb_diff j) (hb_deriv j) hz (Metric.mem_ball_self hr₁)
      refine ⟨z₁, r₁, hr₁, hsub, fun j ↦ b j z₁, ?_, fun z hz ↦ ?_⟩
      · intro h0; simpa [b] using congrFun h0 (Fin.last n)
      · have h0 := congrFun (hMb z hz) 0
        simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Fin.val_zero,
          iteratedDeriv_zero] at h0
        simpa [hb_const _ z hz, mul_comm] using h0

/-- **Holomorphic Wronskian nonvanishing on $\mathbb{H}$**: if holomorphic functions
$y_0, \dots, y_m : \mathbb{H} \to \mathbb{C}$ have identically vanishing Wronskian determinant on
$\mathbb{H}$, then there exists a nonzero scalar tuple $c \in \mathbb{C}^{m+1} \setminus \{0\}$
such that $\sum_{s=0}^m c_s y_s(\tau) = 0$ for all $\tau \in \mathbb{H}$. -/
theorem exists_linearDependent_of_wronskianDet_eq_zero {m : ℕ} {y : Fin (m + 1) → ℍ → ℂ}
    (hy : ∀ s, MDiff (y s)) (hW : ∀ τ : ℍ, wronskianDet y τ = 0) :
    ∃ c : Fin (m + 1) → ℂ, c ≠ 0 ∧ ∀ τ : ℍ, ∑ s, c s * y s τ = 0 := by
  have hball_sub : Metric.ball Complex.I (1 / 2) ⊆ upperHalfPlaneSet := by
    intro z hz
    have him := (abs_im_le_norm (z - Complex.I)).trans_lt (mem_ball_iff_norm.mp hz)
    rw [Complex.sub_im, Complex.I_im, abs_lt] at him
    change 0 < z.im; linarith
  have hf_diff (s : Fin (m + 1)) :
      DifferentiableOn ℂ (y s ∘ ofComplex) (Metric.ball Complex.I (1 / 2)) :=
    (UpperHalfPlane.mdifferentiable_iff.mp (hy s)).mono hball_sub
  have h2piI : (2 * (π : ℂ) * I)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  have hdet_ball : ∀ z ∈ Metric.ball Complex.I (1 / 2),
      (Matrix.of fun j s : Fin (m + 1) ↦ iteratedDeriv (j : ℕ) (y s ∘ ofComplex) z).det = 0 := by
    intro z hz
    have hz_pos : 0 < z.im := hball_sub hz
    let τ : ℍ := ofComplex z
    have hτ : (τ : ℂ) = z := congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos hz_pos)
    have hmat : wronskianMatrix y τ =
        Matrix.diagonal (fun j : Fin (m + 1) ↦ (2 * (π : ℂ) * I)⁻¹ ^ (j : ℕ)) *
          Matrix.of (fun j s : Fin (m + 1) ↦ iteratedDeriv (j : ℕ) (y s ∘ ofComplex) z) := by
      ext j s
      rw [wronskianMatrix_apply, iterate_normalizedDerivOfComplex_eq_iteratedDeriv, hτ,
        Matrix.diagonal_mul, Matrix.of_apply]
    have h0 := hW τ
    rw [wronskianDet_apply, hmat, Matrix.det_mul, Matrix.det_diagonal] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _
      h2piI)
  obtain ⟨z₁, r₁, hr₁, hsub, c, hc, hsum⟩ :=
    exists_ball_linearDependent_of_det_iteratedDeriv_eq_zero (by norm_num : (0 : ℝ) < 1 / 2)
      hf_diff hdet_ball
  refine ⟨c, hc, fun τ ↦ ?_⟩
  let g : ℂ → ℂ := fun z ↦ ∑ s : Fin (m + 1), c s * (y s ∘ ofComplex) z
  have hg_ana : AnalyticOnNhd ℂ g upperHalfPlaneSet :=
    (DifferentiableOn.fun_sum fun s _ ↦ (UpperHalfPlane.mdifferentiable_iff.mp (hy s)).const_mul
      (c s)).analyticOnNhd isOpen_upperHalfPlaneSet
  have hg_ev : g =ᶠ[𝓝 z₁] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)] with z hz
    exact hsum z hz
  have hconv : Convex ℝ upperHalfPlaneSet := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.im := hx
    have hy' : 0 < y.im := hy
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (by ring_nf; exact le_rfl) (mul_pos hb' hy')
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx') (mul_nonneg hb hy'.le)
  have hg_zero := hg_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconv.isPreconnected
    (hball_sub (hsub (Metric.mem_ball_self hr₁))) hg_ev τ.im_pos
  simpa [g, ofComplex_apply] using hg_zero

/-- **Contrapositive Wronskian criterion**: if holomorphic functions
$y_0, \dots, y_m : \mathbb{H} \to \mathbb{C}$ are $\mathbb{C}$-linearly independent, then their
normalized Wronskian determinant does not vanish identically on $\mathbb{H}$. -/
theorem wronskianDet_ne_zero_of_linearIndependent {m : ℕ} {y : Fin (m + 1) → ℍ → ℂ}
    (hy : ∀ s, MDiff (y s)) (hli : LinearIndependent ℂ y) : wronskianDet y ≠ 0 := by
  intro hW
  obtain ⟨c, hc, hsum⟩ := exists_linearDependent_of_wronskianDet_eq_zero hy
    (fun τ ↦ congrFun hW τ)
  refine hc (funext fun s ↦ Fintype.linearIndependent_iff.mp hli c ?_ s)
  ext τ; simpa [Finset.sum_apply] using hsum τ

end Derivative

/-! ### 2. Polynomial-in-$\tau$ Independence and the Quasimodular Orbit Basis -/
namespace ModularForm

/-- **Polynomial-in-$\tau$ independence over $1$-periodic functions**: if $1$-periodic functions
$G_0, \dots, G_r : \mathbb{H} \to \mathbb{C}$ satisfy $\sum_{k=0}^r G_k(\tau) \tau^k = 0$ for all
$\tau \in \mathbb{H}$, then $G_k = 0$ for every $0 \le k \le r$. -/
theorem eq_zero_of_periodic_sum_tau_pow_eq_zero {r : ℕ} {G : Fin (r + 1) → ℍ → ℂ}
    (hper : ∀ k τ, G k (ModularGroup.T • τ) = G k τ)
    (hsum : ∀ τ : ℍ, ∑ k : Fin (r + 1), G k τ * (τ : ℂ) ^ (k : ℕ) = 0) :
    ∀ k, G k = 0 := by
  have hper_pow (n : ℕ) (k : Fin (r + 1)) (τ : ℍ) :
      G k ((ModularGroup.T ^ n) • τ) = G k τ := by
    induction n generalizing τ with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, hper, ih]
  have hcoe_pow (n : ℕ) (τ : ℍ) :
      (((ModularGroup.T ^ n) • τ : ℍ) : ℂ) = (τ : ℂ) + (n : ℂ) := by
    simpa [UpperHalfPlane.coe_vadd, add_comm] using
      congrArg UpperHalfPlane.coe (UpperHalfPlane.modular_T_zpow_smul τ (n : ℤ))
  intro k; ext τ
  let P : ℂ[X] := ∑ j : Fin (r + 1), Polynomial.C (G j τ) * Polynomial.X ^ (j : ℕ)
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P
      ((Set.infinite_range_of_injective (f := fun n : ℕ ↦ (τ : ℂ) + (n : ℂ))
        fun m n h ↦ Nat.cast_injective (add_left_cancel h)).mono ?_)
    rintro _ ⟨n, rfl⟩
    change P.eval ((τ : ℂ) + (n : ℂ)) = 0
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← hcoe_pow n τ, ← hper_pow n _ τ]
    exact hsum ((ModularGroup.T ^ n) • τ)
  have hcoeff : P.coeff (k : ℕ) = 0 := by rw [hP0, Polynomial.coeff_zero]
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_boole] at hcoeff
  rwa [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right (Fin.val_ne_of_ne hjk.symm))
    (by simp), ite_eq_left rfl] at hcoeff

/-- The weight-$(w - r)$ covariant orbit basis $y_0, \dots, y_r : \mathbb{H} \to \mathbb{C}$
attached to a depth-$r$ quasimodular component witness $F : \mathrm{Fin}(r + 1) \to \mathbb{H}
\to \mathbb{C}$, defined by
$y_s(\tau) = \sum_{m=0}^s \binom{r - m}{s - m} (2\pi i)^{-m} \tau^{s - m} F_m(\tau)$. -/
def quasiModularOrbitBasis (r : ℕ) (F : Fin (r + 1) → ℍ → ℂ) (s : Fin (r + 1)) (τ : ℍ) : ℂ :=
  ∑ m : Fin (r + 1),
    if (m : ℕ) ≤ (s : ℕ) then
      ((r - (m : ℕ)).choose ((s : ℕ) - (m : ℕ)) : ℂ) *
        (2 * Real.pi * Complex.I)⁻¹ ^ (m : ℕ) * (τ : ℂ) ^ ((s : ℕ) - (m : ℕ)) * F m τ
    else 0

/-- Pointwise evaluation formula for `PaperLib.ModularForm.quasiModularOrbitBasis`. -/
@[grind =] theorem quasiModularOrbitBasis_apply (r : ℕ) (F : Fin (r + 1) → ℍ → ℂ)
    (s : Fin (r + 1)) (τ : ℍ) :
    quasiModularOrbitBasis r F s τ = ∑ m : Fin (r + 1),
      if (m : ℕ) ≤ (s : ℕ) then
        ((r - (m : ℕ)).choose ((s : ℕ) - (m : ℕ)) : ℂ) *
          (2 * Real.pi * Complex.I)⁻¹ ^ (m : ℕ) * (τ : ℂ) ^ ((s : ℕ) - (m : ℕ)) * F m τ
      else 0 := (rfl)

/-- The $0$-th element of `PaperLib.ModularForm.quasiModularOrbitBasis` equals $F_0$. -/
@[simp] theorem quasiModularOrbitBasis_zero (r : ℕ) (F : Fin (r + 1) → ℍ → ℂ) :
    quasiModularOrbitBasis r F 0 = F 0 := by
  ext τ; rw [quasiModularOrbitBasis_apply, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0
    exact ite_eq_right
      (Nat.not_le_of_gt (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hm0)))
  · simp

/-- Each member of `PaperLib.ModularForm.quasiModularOrbitBasis` is holomorphic on $\mathbb{H}$
whenever all witness components $F_m$ are holomorphic. -/
theorem mdifferentiable_quasiModularOrbitBasis {r : ℕ} {F : Fin (r + 1) → ℍ → ℂ}
    (hF : ∀ m, MDiff (F m)) (s : Fin (r + 1)) :
    MDiff (quasiModularOrbitBasis r F s) := by
  have hfn : quasiModularOrbitBasis r F s = ∑ m : Fin (r + 1),
      if (m : ℕ) ≤ (s : ℕ) then
        (fun τ : ℍ ↦ ((r - (m : ℕ)).choose ((s : ℕ) - (m : ℕ)) : ℂ) *
          (2 * Real.pi * Complex.I)⁻¹ ^ (m : ℕ) * (τ : ℂ) ^ ((s : ℕ) - (m : ℕ)) * F m τ)
      else 0 := by
    ext τ; simp only [quasiModularOrbitBasis_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> rfl
  rw [hfn]
  refine MDifferentiable.sum fun m _ ↦ ?_
  split_ifs
  · exact (mdifferentiable_const.mul (UpperHalfPlane.mdifferentiable_coe.pow _)).mul (hF m)
  · exact mdifferentiable_const

/-- Every component $F_m$ of a level-one quasimodular witness is $1$-periodic on $\mathbb{H}$. -/
theorem IsQuasiModularWitness.periodic {w : ℤ} {r : ℕ} {f : ℍ → ℂ}
    {F : Fin (r + 1) → ℍ → ℂ} (hF : IsQuasiModularWitness ⊤ w r f F)
    (m : Fin (r + 1)) (τ : ℍ) : F m (ModularGroup.T • τ) = F m τ := by
  have hT10 : (ModularGroup.T 1 0 : ℤ) = 0 := by decide
  have hT11 : (ModularGroup.T 1 1 : ℤ) = 1 := by decide
  have hTdenom (z : ℍ) : denom ModularGroup.T z = 1 := by
    rw [ModularGroup.denom_apply, hT10, hT11]; simp
  have hTdef (z : ℍ) : slAutomorphicDefect ModularGroup.T z = 0 := by
    rw [slAutomorphicDefect_apply, hT10]; simp
  let P : ℂ[X] := ∑ j : Fin (r + 1),
    Polynomial.C (F j (ModularGroup.T • τ) - F j τ) * Polynomial.X ^ (j : ℕ)
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P
      ((infinite_range_slAutomorphicDefect (⊤ : Subgroup SL(2, ℤ)) (ModularGroup.T • τ)).mono ?_)
    rintro _ ⟨⟨γ, -⟩, rfl⟩
    change P.eval (slAutomorphicDefect γ (ModularGroup.T • τ)) = 0
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      sub_mul, Finset.sum_sub_distrib]
    have hmul : (f ∣[w] (γ * ModularGroup.T)) τ = (f ∣[w] γ) (ModularGroup.T • τ) := by
      rw [SlashAction.slash_mul, SL_slash_apply, hTdenom, _root_.one_zpow, mul_one]
    have hlhs : ∑ j : Fin (r + 1), F j τ * slAutomorphicDefect γ (ModularGroup.T • τ) ^ (j : ℕ) =
        (f ∣[w] (γ * ModularGroup.T)) τ := by
      rw [(isQuasiModularWitness_iff.mp hF).2.2 (γ * ModularGroup.T) trivial τ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [slAutomorphicDefect_mul, Pi.add_apply, hTdef, add_zero, SL_slash_apply, hTdenom,
        _root_.one_zpow, mul_one]
    have hrhs := (isQuasiModularWitness_iff.mp hF).2.2 γ trivial (ModularGroup.T • τ)
    rw [← hrhs, hlhs, hmul, sub_self]
  have hm : P.coeff (m : ℕ) = 0 := by rw [hP0, Polynomial.coeff_zero]
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_boole] at hm
  rw [Finset.sum_eq_single m (fun j _ hjm ↦ ite_eq_right (Fin.val_ne_of_ne hjm.symm))
    (by simp), ite_eq_left rfl] at hm
  exact sub_eq_zero.mp hm

/-- Every component $F_m$ of a level-one quasimodular witness is bounded as
$\mathrm{Im}(\tau) \to \infty$. -/
theorem IsQuasiModularWitness.isBoundedAtImInfty {w : ℤ} {r : ℕ} {f : ℍ → ℂ}
    {F : Fin (r + 1) → ℍ → ℂ} (hF : IsQuasiModularWitness ⊤ w r f F)
    (m : Fin (r + 1)) : IsBoundedAtImInfty (F m) := by
  have hc : IsCusp OnePoint.infty ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) := by
    rw [← MonoidHom.range_eq_map (mapGL ℝ)]
    exact isCusp_SL2Z_iff'.mpr ⟨1, by simp⟩
  exact OnePoint.isBoundedAt_infty_iff.mp ((isQuasiModularWitness_iff.mp hF).2.1 m hc)

/-- **Linear independence of the quasimodular orbit basis**: if $F$ witnesses
$f \in \widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z}))$ and $f \ne 0$, then
`quasiModularOrbitBasis r F` is $\mathbb{C}$-linearly independent on $\mathbb{H}$. -/
theorem linearIndependent_quasiModularOrbitBasis {w : ℤ} {r : ℕ} {f : ℍ → ℂ}
    {F : Fin (r + 1) → ℍ → ℂ} (hF : IsQuasiModularWitness ⊤ w r f F) (hf : f ≠ 0) :
    LinearIndependent ℂ (quasiModularOrbitBasis r F) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let G : Fin (r + 1) → ℍ → ℂ := fun k τ ↦ ∑ s : Fin (r + 1), ∑ m : Fin (r + 1),
    if (m : ℕ) + (k : ℕ) = (s : ℕ) then
      c s * ((r - (m : ℕ)).choose (k : ℕ) : ℂ) *
        (2 * Real.pi * Complex.I)⁻¹ ^ (m : ℕ) * F m τ
    else 0
  have hG_per (k : Fin (r + 1)) (τ : ℍ) : G k (ModularGroup.T • τ) = G k τ := by
    simp only [G, IsQuasiModularWitness.periodic hF _ τ]
  have hG_sum (τ : ℍ) : ∑ k : Fin (r + 1), G k τ * (τ : ℂ) ^ (k : ℕ) = 0 := by
    have hτ : ∑ s : Fin (r + 1), c s * quasiModularOrbitBasis r F s τ = 0 := by
      simpa [Finset.sum_apply] using congrFun hc τ
    rw [← hτ]
    simp only [G, Finset.sum_mul, quasiModularOrbitBasis_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : (m : ℕ) ≤ (s : ℕ)
    · rw [Finset.sum_eq_single (⟨(s : ℕ) - (m : ℕ), by omega⟩ : Fin (r + 1))]
      · simp only [hm, ite_true]
        rw [ite_eq_left (by omega : (m : ℕ) + ((s : ℕ) - (m : ℕ)) = (s : ℕ))]; ring
      · intro k _ hk
        rw [ite_eq_right fun heq ↦ hk (Fin.ext (by simp; omega)), zero_mul]
      · simp
    · rw [ite_eq_right hm, mul_zero]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right (by omega), zero_mul]
  have hG0 := eq_zero_of_periodic_sum_tau_pow_eq_zero hG_per hG_sum
  obtain ⟨τ₀, hτ₀⟩ := Function.ne_iff.mp hf
  intro k
  generalize hd : r - (k : ℕ) = d
  induction d using Nat.strong_induction_on generalizing k with
  | _ d ih =>
    have hk0 := congrFun (hG0 k) τ₀
    simp only [G, Pi.zero_apply] at hk0
    rw [Finset.sum_eq_single k] at hk0
    · rw [Finset.sum_eq_single 0] at hk0
      · simp only [Fin.val_zero, zero_add, ite_true, Nat.sub_zero, pow_zero, mul_one,
          hF.apply_zero] at hk0
        have hch : ((r.choose (k : ℕ) : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)).ne'
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hk0).resolve_right hτ₀)).resolve_right hch
      · intro m _ hm0
        refine ite_eq_right fun heq ↦ hm0 (Fin.ext ?_)
        simpa using Nat.add_right_cancel (heq.trans (zero_add _).symm)
      · simp
    · intro s _ hsk
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      split_ifs with hmk
      · have hne : (s : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hsk
        have hcs : c s = 0 := ih (r - (s : ℕ)) (by omega) (k := s) rfl
        simp [hcs]
      · rfl
    · simp

/-! ### 3. Symmetric-Power Representation of $\mathrm{SL}_2(\mathbb{Z})$ with Determinant $1$ -/

/-- The $(r + 1) \times (r + 1)$ symmetric-power matrix attached to
$\gamma = \begin{psmallmatrix} a & b \\ c & d \end{psmallmatrix} \in \mathrm{SL}_2(\mathbb{Z})$,
whose $(s, t)$-entry is the coefficient of $X^t$ in $(a X + c)^s (b X + d)^{r - s}$. -/
def symPowMatrix (r : ℕ) (γ : SL(2, ℤ)) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.of fun s t : Fin (r + 1) ↦
    (((Polynomial.C (γ 0 0 : ℂ) * Polynomial.X + Polynomial.C (γ 1 0 : ℂ)) ^ (s : ℕ) *
      (Polynomial.C (γ 0 1 : ℂ) * Polynomial.X +
        Polynomial.C (γ 1 1 : ℂ)) ^ (r - (s : ℕ))).coeff (t : ℕ))

/-- Entrywise polynomial-coefficient formula for `PaperLib.ModularForm.symPowMatrix`. -/
@[grind =] theorem symPowMatrix_apply (r : ℕ) (γ : SL(2, ℤ)) (s t : Fin (r + 1)) :
    symPowMatrix r γ s t =
      (((Polynomial.C (γ 0 0 : ℂ) * Polynomial.X + Polynomial.C (γ 1 0 : ℂ)) ^ (s : ℕ) *
        (Polynomial.C (γ 0 1 : ℂ) * Polynomial.X +
          Polynomial.C (γ 1 1 : ℂ)) ^ (r - (s : ℕ))).coeff (t : ℕ)) := (rfl)

/-- **Weight-$(w - r)$ slash expansion in the quasimodular orbit basis**: for any depth-$r$
witness $F$ of $f \in \widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z}))$ and
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$,
$(f \mid_{w - r} \gamma)(\tau) = \sum_{s=0}^r \gamma_{1,0}^s \gamma_{1,1}^{r - s} y_s(\tau)$. -/
theorem slash_sub_depth_eq_sum_quasiModularOrbitBasis {w : ℤ} {r : ℕ} {f : ℍ → ℂ}
    {F : Fin (r + 1) → ℍ → ℂ} (hF : IsQuasiModularWitness ⊤ w r f F)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    (f ∣[w - (r : ℤ)] γ) τ =
      ∑ s : Fin (r + 1),
        (γ 1 0 : ℂ) ^ (s : ℕ) * (γ 1 1 : ℂ) ^ (r - (s : ℕ)) * quasiModularOrbitBasis r F s τ := by
  have hd : denom γ τ ≠ 0 := denom_ne_zero γ τ
  have hshift : (f ∣[w - (r : ℤ)] γ) τ = (f ∣[w] γ) τ * denom γ τ ^ r := by
    rw [SL_slash_apply, SL_slash_apply, show -(w - (r : ℤ)) = -w + (r : ℕ) by omega,
      zpow_add₀ hd, zpow_natCast, mul_assoc]
  rw [hshift, (isQuasiModularWitness_iff.mp hF).2.2 γ trivial τ, Finset.sum_mul]
  simp only [quasiModularOrbitBasis_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm_le : (m : ℕ) ≤ r := Nat.le_of_lt_succ m.isLt
  have hr_pow : denom γ τ ^ r = denom γ τ ^ (m : ℕ) * denom γ τ ^ (r - (m : ℕ)) := by
    rw [← pow_add, Nat.add_sub_of_le hm_le]
  have hdenom_pow : slAutomorphicDefect γ τ ^ (m : ℕ) * denom γ τ ^ r =
      (2 * Real.pi * Complex.I)⁻¹ ^ (m : ℕ) * (γ 1 0 : ℂ) ^ (m : ℕ) *
        denom γ τ ^ (r - (m : ℕ)) := by
    rw [hr_pow, ← mul_assoc (slAutomorphicDefect γ τ ^ (m : ℕ)), slAutomorphicDefect_apply,
      mul_pow, div_pow, mul_assoc ((2 * Real.pi * Complex.I)⁻¹ ^ (m : ℕ)),
      div_mul_cancel₀ _ (pow_ne_zero _ hd)]
  rw [mul_assoc (F m τ), hdenom_pow, show denom γ τ = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) from
    ModularGroup.denom_apply γ τ, add_pow, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum,
    Finset.mul_sum]
  symm
  simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun s ↦ ⟨(s : ℕ) - (m : ℕ), by omega⟩)
    (fun j ↦ ⟨(m : ℕ) + (j : ℕ), by omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun s hs ↦ Fin.ext (by have := (Finset.mem_filter.mp hs).2; dsimp; omega))
    (fun j _ ↦ Fin.ext (by dsimp; omega))
    fun s hs ↦ ?_
  have hms : (m : ℕ) ≤ (s : ℕ) := (Finset.mem_filter.mp hs).2
  have hpow : (γ 1 0 : ℂ) ^ (s : ℕ) =
      (γ 1 0 : ℂ) ^ (m : ℕ) * (γ 1 0 : ℂ) ^ ((s : ℕ) - (m : ℕ)) := by
    rw [← pow_add, Nat.add_sub_of_le hms]
  dsimp only
  rw [mul_pow, show r - (m : ℕ) - ((s : ℕ) - (m : ℕ)) = r - (s : ℕ) by omega, hpow]
  ring

/-- **Right slash equivariance of the quasimodular orbit basis**: under weight-$(w - r)$ slashing
by $\gamma \in \mathrm{SL}_2(\mathbb{Z})$, the $t$-th orbit element transforms by the $t$-th
column of `symPowMatrix r γ`. -/
theorem quasiModularOrbitBasis_slash {w : ℤ} {r : ℕ} {f : ℍ → ℂ} {F : Fin (r + 1) → ℍ → ℂ}
    (hF : IsQuasiModularWitness ⊤ w r f F) (γ : SL(2, ℤ)) (t : Fin (r + 1)) :
    (quasiModularOrbitBasis r F t ∣[w - (r : ℤ)] γ) =
      ∑ s : Fin (r + 1), symPowMatrix r γ s t • quasiModularOrbitBasis r F s := by
  ext τ
  let P : Fin (r + 1) → ℂ[X] := fun s ↦
    (Polynomial.C (γ 0 0 : ℂ) * Polynomial.X + Polynomial.C (γ 1 0 : ℂ)) ^ (s : ℕ) *
      (Polynomial.C (γ 0 1 : ℂ) * Polynomial.X + Polynomial.C (γ 1 1 : ℂ)) ^ (r - (s : ℕ))
  let Q : ℂ[X] := (∑ s : Fin (r + 1), Polynomial.C (quasiModularOrbitBasis r F s τ) * P s) -
    ∑ u : Fin (r + 1),
      Polynomial.C ((quasiModularOrbitBasis r F u ∣[w - (r : ℤ)] γ) τ) * Polynomial.X ^ (u : ℕ)
  have hQ0 : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Q
      ((Set.infinite_range_of_injective (f := fun n : ℕ ↦ (n : ℂ)) Nat.cast_injective).mono ?_)
    rintro _ ⟨n, rfl⟩
    let δ : SL(2, ℤ) := lowerUpperProduct 1 (n : ℤ) 0
    have hδ10 : (δ 1 0 : ℂ) = (n : ℂ) := by simp [δ]
    have hδ11 : (δ 1 1 : ℂ) = 1 := by simp [δ]
    have hδγ10 : ((δ * γ : SL(2, ℤ)) 1 0 : ℂ) = (γ 0 0 : ℂ) * (n : ℂ) + (γ 1 0 : ℂ) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, hδ10, hδ11, mul_comm]
    have hδγ11 : ((δ * γ : SL(2, ℤ)) 1 1 : ℂ) = (γ 0 1 : ℂ) * (n : ℂ) + (γ 1 1 : ℂ) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, hδ10, hδ11, mul_comm]
    have hδ_slash : f ∣[w - (r : ℤ)] δ =
        ∑ u : Fin (r + 1), ((n : ℂ) ^ (u : ℕ)) • quasiModularOrbitBasis r F u := by
      ext z; simp [slash_sub_depth_eq_sum_quasiModularOrbitBasis hF δ z, hδ10, hδ11,
        Finset.sum_apply]
    have hrhs : ∑ u : Fin (r + 1),
        (quasiModularOrbitBasis r F u ∣[w - (r : ℤ)] γ) τ * (n : ℂ) ^ (u : ℕ) =
          (f ∣[w - (r : ℤ)] (δ * γ)) τ := by
      rw [SlashAction.slash_mul, hδ_slash, SlashAction.sum_slash, Finset.sum_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [SL_smul_slash, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hlhs : ∑ s : Fin (r + 1), quasiModularOrbitBasis r F s τ * (P s).eval (n : ℂ) =
        (f ∣[w - (r : ℤ)] (δ * γ)) τ := by
      rw [slash_sub_depth_eq_sum_quasiModularOrbitBasis hF (δ * γ) τ, hδγ10, hδγ11]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]; ring
    change Q.eval (n : ℂ) = 0
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hlhs, hrhs, sub_self]
  have ht : Q.coeff (t : ℕ) = 0 := by rw [hQ0, Polynomial.coeff_zero]
  simp only [Q, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_boole] at ht
  rw [Finset.sum_eq_single t (fun u _ hut ↦ ite_eq_right (Fin.val_ne_of_ne hut.symm)) (by simp),
    ite_eq_left rfl, sub_eq_zero] at ht
  rw [← ht]; simp [Finset.sum_apply, symPowMatrix_apply, P, mul_comm]

private lemma exists_const_one_witness (r : ℕ) :
    ∃ F : Fin (r + 1) → ℍ → ℂ, IsQuasiModularWitness ⊤ 0 r (Function.const ℍ 1) F :=
  mem_quasiModularSubmodule_iff.mp (mono_depth_quasiModularSubmodule (Nat.zero_le r)
    (mem_quasiModularSubmodule_zero_iff.mpr
      ⟨(ModularForm.const 1).mcast rfl (MonoidHom.range_eq_map (mapGL ℝ)).symm, rfl⟩))

/-- The symmetric-power matrix of $1 \in \mathrm{SL}_2(\mathbb{Z})$ is the identity matrix. -/
@[simp] theorem symPowMatrix_one (r : ℕ) : symPowMatrix r 1 = 1 := by
  obtain ⟨F, hF⟩ := exists_const_one_witness r
  have hli := linearIndependent_quasiModularOrbitBasis hF
    (fun h ↦ one_ne_zero (congrFun h UpperHalfPlane.I))
  ext s t
  refine Fintype.linearIndependent_iffₛ.mp hli (fun u ↦ symPowMatrix r 1 u t)
    (fun u ↦ (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) u t) ?_ s
  rw [← quasiModularOrbitBasis_slash hF 1 t, SlashAction.slash_one]
  symm; rw [Finset.sum_eq_single t]
  · simp
  · intro u _ hut; simp [Matrix.one_apply_ne hut]
  · simp

/-- Anti-multiplicativity `symPowMatrix r (γ₁ * γ₂) = symPowMatrix r γ₂ * symPowMatrix r γ₁`
matching the right slash action on row vectors. -/
theorem symPowMatrix_mul (r : ℕ) (γ₁ γ₂ : SL(2, ℤ)) :
    symPowMatrix r (γ₁ * γ₂) = symPowMatrix r γ₂ * symPowMatrix r γ₁ := by
  obtain ⟨F, hF⟩ := exists_const_one_witness r
  have hli := linearIndependent_quasiModularOrbitBasis hF
    (fun h ↦ one_ne_zero (congrFun h UpperHalfPlane.I))
  ext s t
  refine Fintype.linearIndependent_iffₛ.mp hli (fun u ↦ symPowMatrix r (γ₁ * γ₂) u t)
    (fun u ↦ (symPowMatrix r γ₂ * symPowMatrix r γ₁) u t) ?_ s
  rw [← quasiModularOrbitBasis_slash hF (γ₁ * γ₂) t, SlashAction.slash_mul,
    quasiModularOrbitBasis_slash hF γ₁ t, SlashAction.sum_slash]
  simp_rw [SL_smul_slash, quasiModularOrbitBasis_slash hF γ₂, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp [Matrix.mul_apply, Finset.sum_smul, mul_comm]

private lemma det_symPowMatrix_neg_one (r : ℕ) :
    (symPowMatrix r (-1 : SL(2, ℤ))).det = 1 := by
  have h00 : ((-1 : SL(2, ℤ)) 0 0 : ℤ) = -1 := by decide
  have h10 : ((-1 : SL(2, ℤ)) 1 0 : ℤ) = 0 := by decide
  have h01 : ((-1 : SL(2, ℤ)) 0 1 : ℤ) = 0 := by decide
  have h11 : ((-1 : SL(2, ℤ)) 1 1 : ℤ) = -1 := by decide
  have hmat : symPowMatrix r (-1 : SL(2, ℤ)) = ((-1 : ℂ) ^ r) • 1 := by
    ext s t; have hs : (s : ℕ) ≤ r := Nat.le_of_lt_succ s.isLt
    rw [symPowMatrix_apply, h00, h10, h01, h11]
    have hpoly : ((Polynomial.C ((-1 : ℤ) : ℂ) * Polynomial.X + Polynomial.C ((0 : ℤ) : ℂ)) ^
          (s : ℕ) * (Polynomial.C ((0 : ℤ) : ℂ) * Polynomial.X + Polynomial.C ((-1 : ℤ) : ℂ)) ^
          (r - (s : ℕ))) = Polynomial.C ((-1 : ℂ) ^ r) * Polynomial.X ^ (s : ℕ) := by
      simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, Polynomial.C_0, zero_mul, add_zero,
        zero_add, mul_pow, ← Polynomial.C_pow]
      rw [mul_right_comm, ← Polynomial.C_mul, ← pow_add, Nat.add_sub_of_le hs]
    rw [hpoly, Polynomial.coeff_C_mul_X_pow]
    by_cases hst : s = t
    · subst hst; simp
    · rw [ite_eq_right (Fin.val_ne_of_ne (Ne.symm hst))]; simp [hst]
  rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← pow_mul]
  exact (Nat.even_mul_succ_self r).neg_one_pow

private lemma det_symPowMatrix_T (r : ℕ) : (symPowMatrix r ModularGroup.T).det = 1 := by
  have h00 : (ModularGroup.T 0 0 : ℤ) = 1 := by decide
  have h10 : (ModularGroup.T 1 0 : ℤ) = 0 := by decide
  have h01 : (ModularGroup.T 0 1 : ℤ) = 1 := by decide
  have h11 : (ModularGroup.T 1 1 : ℤ) = 1 := by decide
  have hpoly (s : Fin (r + 1)) :
      ((Polynomial.C (ModularGroup.T 0 0 : ℂ) * Polynomial.X +
          Polynomial.C (ModularGroup.T 1 0 : ℂ)) ^ (s : ℕ) *
        (Polynomial.C (ModularGroup.T 0 1 : ℂ) * Polynomial.X +
          Polynomial.C (ModularGroup.T 1 1 : ℂ)) ^ (r - (s : ℕ))) =
        (Polynomial.X + 1) ^ (r - (s : ℕ)) * Polynomial.X ^ (s : ℕ) := by
    rw [h00, h10, h01, h11]; simp [mul_comm]
  have htri : (symPowMatrix r ModularGroup.T).BlockTriangular id := by
    intro s t hts
    have hlt : (t : ℕ) < (s : ℕ) := hts
    rw [symPowMatrix_apply, hpoly, Polynomial.coeff_mul_X_pow', ite_eq_right (not_le_of_gt hlt)]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun s _ ↦ ?_
  rw [symPowMatrix_apply, hpoly, Polynomial.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero]
  simp [Polynomial.eval_pow]

/-- **Unimodularity of the symmetric-power representation**: for every $r \ge 0$ and
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$, $\det(\mathrm{symPowMatrix}(r, \gamma)) = 1$. -/
@[simp] theorem det_symPowMatrix (r : ℕ) (γ : SL(2, ℤ)) :
    (symPowMatrix r γ).det = 1 := by
  let d : SL(2, ℤ) →* ℂ :=
    { toFun g := (symPowMatrix r g).det
      map_one' := by rw [symPowMatrix_one, Matrix.det_one]
      map_mul' g₁ g₂ := by rw [symPowMatrix_mul, Matrix.det_mul, mul_comm] }
  have hdT : d ModularGroup.T = 1 := det_symPowMatrix_T r
  have hd_neg : d (-1) = 1 := det_symPowMatrix_neg_one r
  have hS_sq : ModularGroup.S ^ 2 = (-1 : SL(2, ℤ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hST_cube : (ModularGroup.S * ModularGroup.T) ^ 3 = (-1 : SL(2, ℤ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hdS_sq : d ModularGroup.S ^ 2 = 1 := by rw [← map_pow, hS_sq, hd_neg]
  have hdS_cube : d ModularGroup.S ^ 3 = 1 := by
    have h := congrArg d hST_cube
    rw [map_pow, map_mul, hdT, mul_one, hd_neg] at h
    exact h
  have hdS : d ModularGroup.S = 1 := by
    calc d ModularGroup.S = d ModularGroup.S * 1 := (mul_one _).symm
      _ = d ModularGroup.S * d ModularGroup.S ^ 2 := by rw [hdS_sq]
      _ = d ModularGroup.S ^ 3 := (pow_succ' _ 2).symm
      _ = 1 := hdS_cube
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [_root_.SpecialLinearGroup.SL2Z_generators]; trivial
  exact Subgroup.closure_induction (p := fun g _ ↦ d g = 1)
    (fun g hg ↦ by rcases hg with rfl | rfl; exacts [hdS, hdT])
    d.map_one (fun _ _ _ _ h₁ h₂ ↦ by rw [map_mul, h₁, h₂, mul_one])
    (fun g _ hg ↦ by rw [map_inv, hg, inv_one]) hmem

/-! ### 4. Level-One $\Delta^v$ Factorization and Low-Depth Dimension Formulas -/

/-- **Repeated $\Delta$ factorization on $\mathrm{SL}_2(\mathbb{Z})$**: if a level-one modular form
$W \in M_K(\mathrm{SL}_2(\mathbb{Z}))$ has vanishing $q$-expansion coefficients in all degrees
$0 \le m < v$, then $W = \Delta^v B$ for a level-one modular form
$B \in M_{K - 12v}(\mathrm{SL}_2(\mathbb{Z}))$. -/
theorem exists_discriminant_pow_mul_of_qExpansion_coeff_eq_zero {K : ℤ} {v : ℕ}
    (W : ModularForm 𝒮ℒ K) (hW : ∀ m < v, (qExpansion 1 W).coeff m = 0) :
    ∃ B : ModularForm 𝒮ℒ (K - 12 * (v : ℤ)),
      ∀ τ : ℍ, W τ = discriminant τ ^ v * B τ := by
  induction v generalizing K with
  | zero =>
    exact ⟨W.mcast (by ring) rfl, fun τ ↦ by simp⟩
  | succ v ih =>
    have h0 : (qExpansion 1 W).coeff 0 = 0 := hW 0 (Nat.zero_lt_succ v)
    let W' : ModularForm 𝒮ℒ (K - 12) := CuspForm.discriminantEquiv (toCuspForm W h0)
    have hW'_coeff : ∀ m < v, (qExpansion 1 W').coeff m = 0 := by
      have hord : ((v + 1 : ℕ) : ℕ∞) ≤ (qExpansion 1 W).order :=
        PowerSeries.nat_le_order _ _ hW
      rw [qExpansion_eq_qExpansion_discriminant_mul W h0, PowerSeries.order_mul,
        discriminant_qExpansion_order, show ((v + 1 : ℕ) : ℕ∞) = 1 + (v : ℕ∞) by
          push_cast; exact add_comm _ _] at hord
      have hord' : (v : ℕ∞) ≤ (qExpansion 1 W').order :=
        (ENat.add_le_add_iff_left (ENat.one_ne_top)).mp hord
      exact fun m hm ↦ PowerSeries.coeff_of_lt_order m
        ((Nat.cast_lt.mpr hm).trans_le hord')
    obtain ⟨B', hB'⟩ := ih W' hW'_coeff
    refine ⟨B'.mcast (by push_cast; ring) rfl, fun τ ↦ ?_⟩
    have hmul : discriminant τ * W' τ = W τ :=
      discriminant_mul_discriminantEquiv_apply (toCuspForm W h0) τ
    rw [← hmul, hB' τ, ModularForm.mcast_apply, pow_succ', mul_assoc]

/-- **Weight lower bound, weight-$2$ exclusion, and parity from cusp vanishing**: if a nonzero
level-one modular form $W \in M_K(\mathrm{SL}_2(\mathbb{Z}))$ vanishes at $i\infty$ to order at
least $v$, then $12v \le K$, $K - 12v \ne 2$, and $K$ is even. -/
theorem weight_ge_and_ne_two_of_qExpansion_coeff_eq_zero {K : ℤ} {v : ℕ}
    {W : ModularForm 𝒮ℒ K} (hW_ne : W ≠ 0)
    (hv : ∀ m < v, (qExpansion 1 W).coeff m = 0) :
    12 * (v : ℤ) ≤ K ∧ K - 12 * (v : ℤ) ≠ 2 ∧ Even K := by
  obtain ⟨B, hB⟩ := exists_discriminant_pow_mul_of_qExpansion_coeff_eq_zero W hv
  have hB_ne : B ≠ 0 := by
    intro h0; apply hW_ne; ext τ; simp [hB τ, h0]
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt; push Not at hlt
    exact hB_ne (rank_zero_iff_forall_zero.mp
      (levelOne_neg_weight_rank_zero (by omega : K - 12 * (v : ℤ) < 0)) B)
  · intro h2
    exact hB_ne ((ModularForm.mcast_eq_zero_iff h2 rfl B).mp
      (rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero (B.mcast h2 rfl)))
  · by_contra hnot_even
    exact hW_ne (levelOne_odd_weight_eq_zero (Int.not_even_iff_odd.mp hnot_even) W)

/-- **Vanishing of odd-weight level-one quasimodular forms**: for every odd weight $w \in
\mathbb{Z}$ and depth $r \ge 0$, $\widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z})) = \{0\}$. -/
theorem quasiModularSubmodule_top_eq_bot_of_odd {w : ℤ} (hw : Odd w) (r : ℕ) :
    quasiModularSubmodule ⊤ w r = ⊥ := by
  rw [eq_bot_iff]; intro f hf
  obtain ⟨g, hg⟩ := (kanekoZagierEquiv ⊤ w r).surjective ⟨f, hf⟩
  have hg0 : g = 0 := by
    ext j τ
    have hodd : Odd (w - 2 * (j : ℤ)) := hw.sub_even (even_two_mul _)
    have hj0 := levelOne_odd_weight_eq_zero hodd
      ((g j).mcast rfl (MonoidHom.range_eq_map (mapGL ℝ)))
    simpa using DFunLike.congr_fun hj0 τ
  exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val ((hg0 ▸ hg).symm.trans (map_zero _)))

private lemma finrank_modularForm_top_map_of_even_ge_neg_eight {k : ℤ}
    (hk_ge : -8 ≤ k) (hke : Even k) :
    (Module.finrank ℂ (ModularForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) k) : ℤ) =
      if k % 12 = 2 then k / 12 else k / 12 + 1 := by
  have heq : ModularForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) k ≃ₗ[ℂ] ModularForm 𝒮ℒ k :=
    { toFun f := f.mcast rfl (MonoidHom.range_eq_map (mapGL ℝ))
      invFun f := f.mcast rfl (MonoidHom.range_eq_map (mapGL ℝ)).symm
      left_inv _ := by ext; rfl
      right_inv _ := by ext; rfl
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl }
  rw [heq.finrank_eq]
  rcases lt_or_ge k 0 with hk_neg | hk_nonneg
  · rw [Module.finrank_eq_zero_of_rank_eq_zero (levelOne_neg_weight_rank_zero hk_neg)]
    obtain ⟨m, rfl⟩ := hke; omega
  · lift k to ℕ using hk_nonneg
    have hM := Module.finrank_eq_of_rank_eq (dimension_level_one k (mod_cast hke))
    rw [hM]
    have hdiv : ((k / 12 : ℕ) : ℤ) = (k : ℤ) / 12 := by omega
    have hmod : (k ≡ 2 [MOD 12]) ↔ ((k : ℤ) % 12 = 2) := by
      simp only [Nat.ModEq, Nat.reduceMod]
      omega
    by_cases hk2 : k ≡ 2 [MOD 12]
    · rw [ite_eq_left hk2, ite_eq_left (hmod.mp hk2), hdiv]
    · rw [ite_eq_right hk2, ite_eq_right (mt hmod.mpr hk2), Nat.cast_add, Nat.cast_one, hdiv]

private lemma if_emod_twelve_shift (q c : ℤ) :
    (if (12 * q + c) % 12 = 2 then (12 * q + c) / 12 else (12 * q + c) / 12 + 1) =
      q + if c % 12 = 2 then c / 12 else c / 12 + 1 := by
  have hmod : (12 * q + c) % 12 = c % 12 := by omega
  have hdiv : (12 * q + c) / 12 = q + c / 12 := by omega
  rw [hmod, hdiv]; split_ifs <;> ring

/-- **Low-depth quasimodular dimension formula ($1 \le r \le 4$)**: for even $w \ge 0$ and
$1 \le r \le 4$,
$\dim_{\mathbb{C}} \widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z})) = \lfloor w(r+1)/12 \rfloor
+ 1$, except when $r = 4$ and $w \equiv 10 \pmod{12}$, where the $+1$ term drops to $0$. -/
theorem finrank_quasiModularSubmodule_top_of_le_four {w : ℤ} {r : ℕ}
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (hw0 : 0 ≤ w) (hwe : Even w) :
    Module.finrank ℂ (quasiModularSubmodule ⊤ w r) =
      (w * ((r : ℤ) + 1) / 12).toNat + if r = 4 ∧ w % 12 = 10 then 0 else 1 := by
  rw [finrank_quasiModularSubmodule]
  apply Nat.cast_injective (R := ℤ)
  have hdiv_nonneg : 0 ≤ w * ((r : ℤ) + 1) / 12 :=
    Int.ediv_nonneg (mul_nonneg hw0 (by positivity)) (by norm_num)
  rw [Nat.cast_sum, Nat.cast_add, Int.toNat_of_nonneg hdiv_nonneg]
  have hterm (j : Fin (r + 1)) :
      (Module.finrank ℂ (ModularForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ))
        (w - 2 * (j : ℤ))) : ℤ) =
        if (w - 2 * (j : ℤ)) % 12 = 2 then (w - 2 * (j : ℤ)) / 12
        else (w - 2 * (j : ℤ)) / 12 + 1 :=
    finrank_modularForm_top_map_of_even_ge_neg_eight (by have := j.isLt; omega)
      (hwe.sub (even_two_mul _))
  simp_rw [hterm]
  obtain ⟨m, rfl⟩ := hwe
  let q : ℤ := m / 6
  let t : ℤ := m % 6
  have ht0 : 0 ≤ t := Int.emod_nonneg m (by norm_num)
  have ht6 : t < 6 := Int.emod_lt_of_pos m (by norm_num)
  have hw_eq : m + m = 12 * q + 2 * t := by dsimp [q, t]; omega
  rw [hw_eq]
  have hshift (c : ℤ) :
      (if (12 * q + 2 * t - c) % 12 = 2 then (12 * q + 2 * t - c) / 12
       else (12 * q + 2 * t - c) / 12 + 1) =
        q + if (2 * t - c) % 12 = 2 then (2 * t - c) / 12 else (2 * t - c) / 12 + 1 := by
    rw [show 12 * q + 2 * t - c = 12 * q + (2 * t - c) by ring]
    exact if_emod_twelve_shift q (2 * t - c)
  simp_rw [hshift]
  have hw_mod : (12 * q + 2 * t) % 12 = (2 * t) % 12 := by omega
  rw [hw_mod]
  interval_cases r <;> interval_cases t <;>
    (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero,
       Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
     norm_num; omega)

/-- **Depth-zero quasimodular dimension formula**: for even $w \ge 0$,
$\dim_{\mathbb{C}} \widetilde{M}_w^{\le 0}(\mathrm{SL}_2(\mathbb{Z}))$ equals $\lfloor w/12 \rfloor$
if $w \equiv 2 \pmod{12}$ and $\lfloor w/12 \rfloor + 1$ otherwise. -/
theorem finrank_quasiModularSubmodule_top_zero {w : ℤ} (hw0 : 0 ≤ w) (hwe : Even w) :
    Module.finrank ℂ (quasiModularSubmodule ⊤ w 0) =
      (w / 12).toNat + if w % 12 = 2 then 0 else 1 := by
  rw [finrank_quasiModularSubmodule, Fin.sum_univ_one]
  apply Nat.cast_injective (R := ℤ)
  have hdiv_nonneg : 0 ≤ w / 12 := Int.ediv_nonneg hw0 (by norm_num)
  have hw_zero : w - 2 * (((0 : Fin 1) : ℕ) : ℤ) = w := by simp
  rw [hw_zero, Nat.cast_add, Int.toNat_of_nonneg hdiv_nonneg,
    finrank_modularForm_top_map_of_even_ge_neg_eight (by omega) hwe]
  split_ifs <;> simp

/-- **Low-depth quasimodular dimension formula when $12 \mid w(r + 1)$**: for $0 \le r \le 4$ and
even $w \ge 0$ satisfying $12 \mid w(r + 1)$,
$\dim_{\mathbb{C}} \widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z})) = w(r + 1)/12 + 1$. -/
theorem finrank_quasiModularSubmodule_top_of_dvd_twelve {w : ℤ} {r : ℕ}
    (hr4 : r ≤ 4) (hw0 : 0 ≤ w) (hwe : Even w) (hdvd : (12 : ℤ) ∣ w * ((r : ℤ) + 1)) :
    Module.finrank ℂ (quasiModularSubmodule ⊤ w r) =
      (w * ((r : ℤ) + 1) / 12).toNat + 1 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [finrank_quasiModularSubmodule_top_zero hw0 hwe]
    obtain ⟨c, hc⟩ := hdvd
    simp only [Nat.cast_zero, zero_add, mul_one] at hc ⊢
    split_ifs <;> omega
  · rw [finrank_quasiModularSubmodule_top_of_le_four (Nat.one_le_iff_ne_zero.mpr hr0) hr4 hw0 hwe]
    have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    obtain ⟨c, hc⟩ := hdvd
    interval_cases r <;> (push_cast at hc ⊢; split_ifs <;> omega)

end ModularForm
end PaperLib
end
