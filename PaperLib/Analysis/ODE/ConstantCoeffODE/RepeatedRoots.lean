module

public import PaperLib.Analysis.ODE.ConstantCoeffODE.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Repeated Characteristic Roots for Constant-Coefficient Scalar ODEs

Paper-independent algebraic and analytic theory extending
`PaperLib.Analysis.ODE.ConstantCoeffODE.Basic` to constant-coefficient scalar linear homogeneous
ODEs $P(\mathrm{D})y = 0$ with arbitrary (possibly repeated) real and complex characteristic
roots:

1. **Exponential-polynomial modes and smoothness**: complex modes `PaperLib.ODE.cexpPow`
   ($t^k e^{rt}$), real modes `PaperLib.ODE.rexpPow` ($t^k e^{rt}$), and real damped-oscillatory
   modes `PaperLib.ODE.rexpCosPow` ($t^k e^{\lambda t} \cos(\mu t)$) and `PaperLib.ODE.rexpSinPow`
   ($t^k e^{\lambda t} \sin(\mu t)$), together with real/imaginary bridge identities and
   $C^\omega / C^\infty$ smoothness.
2. **Operator composition and real/imaginary projection**: smoothness preservation
   (`PaperLib.ODE.contDiff_polyDiffOp_add`, `PaperLib.ODE.contDiff_polyDiffOp`,
   `PaperLib.ODE.contDiff_realPolyDiffOp_add`, `PaperLib.ODE.contDiff_realPolyDiffOp`), full
   operator multiplication $(PQ)(\mathrm{D}) = P(\mathrm{D}) \circ Q(\mathrm{D})$
   (`PaperLib.ODE.polyDiffOp_mul`, `PaperLib.ODE.realPolyDiffOp_mul`), and real/imaginary
   projections (`PaperLib.ODE.realPolyDiffOp_re`, `PaperLib.ODE.realPolyDiffOp_im`).
3. **Repeated-root annihilation and undetermined-coefficients evaluation**: ladder identity
   $(\mathrm{D} - r)(t^{k+1} e^{rt}) = (k+1) t^k e^{rt}$
   (`PaperLib.ODE.polyDiffOp_X_sub_C_cexpPow_succ`), annihilation
   $(\mathrm{D} - r)^s(t^k e^{rt}) = 0$ ($k < s$), factorial resonance
   $(\mathrm{D} - r)^s(t^s e^{rt}) = s! e^{rt}$, and divisibility corollaries over $\mathbb{C}$
   and $\mathbb{R}$.
4. **Linear independence on sets with nonempty interior**: coefficient uniqueness for vanishing
   sums $\sum_{i \in S} Q_i(t) e^{r_i t} = 0$ (`PaperLib.ODE.eq_zero_of_sum_poly_cexp_eq_zero_on`),
   $\mathbb{C}$-linear independence (`PaperLib.ODE.linearIndependent_cexpPow_on`), and
   $\mathbb{R}$-linear independence of the combined real/oscillatory family
   (`PaperLib.ODE.linearIndependent_real_modes_on`).
5. **Complete real fundamental basis existence and concrete witnesses**: existence of
   $\deg_{\mathbb{N}}(P)$ smooth real linearly independent solutions for any nonzero
   $P \in \mathbb{R}[X]$ (`PaperLib.ODE.exists_real_mode_basis`), with witnesses for $(X - 1)^3$
   and $(X^2 + 1)^2$.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.ODE.cexpPow`, `PaperLib.ODE.rexpPow`, `PaperLib.ODE.rexpCosPow`,
  `PaperLib.ODE.rexpSinPow`, `PaperLib.ODE.cexpPow_re_eq_rexpCosPow`,
  `PaperLib.ODE.cexpPow_im_eq_rexpSinPow`, `PaperLib.ODE.contDiff_cexpPow`,
  `PaperLib.ODE.contDiff_rexpPow`, `PaperLib.ODE.contDiff_rexpCosPow`,
  `PaperLib.ODE.contDiff_rexpSinPow`.
* `PaperLib.ODE.contDiff_polyDiffOp_add`, `PaperLib.ODE.contDiff_polyDiffOp`,
  `PaperLib.ODE.contDiff_realPolyDiffOp_add`, `PaperLib.ODE.contDiff_realPolyDiffOp`,
  `PaperLib.ODE.polyDiffOp_mul`, `PaperLib.ODE.realPolyDiffOp_mul`,
  `PaperLib.ODE.realPolyDiffOp_re`, `PaperLib.ODE.realPolyDiffOp_im`.
* `PaperLib.ODE.polyDiffOp_X_sub_C_cexpPow_succ`,
  `PaperLib.ODE.polyDiffOp_X_sub_C_pow_cexpPow_eq_zero`,
  `PaperLib.ODE.polyDiffOp_X_sub_C_pow_cexpPow_self`,
  `PaperLib.ODE.polyDiffOp_cexpPow_eq_zero_of_dvd`,
  `PaperLib.ODE.polyDiffOp_cexpPow_of_mul_X_sub_C_pow`,
  `PaperLib.ODE.realPolyDiffOp_rexpPow_eq_zero_of_dvd`,
  `PaperLib.ODE.realPolyDiffOp_rexpPow_of_mul_X_sub_C_pow`,
  `PaperLib.ODE.realPolyDiffOp_rexpCosPow_eq_zero_of_dvd`,
  `PaperLib.ODE.realPolyDiffOp_rexpSinPow_eq_zero_of_dvd`.
* `PaperLib.ODE.eq_zero_of_sum_poly_cexp_eq_zero_on`,
  `PaperLib.ODE.linearIndependent_cexpPow_on`, `PaperLib.ODE.linearIndependent_real_modes_on`,
  `PaperLib.ODE.exists_real_mode_basis`.

## References

* E. Hairer, S. P. Nørsett, and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, Springer, 1987, `doi:10.1007/978-3-662-12607-3`.
* E. J. Putzer, *Avoiding the Jordan Canonical Form in the Discussion of Linear Systems with
  Constant Coefficients*, Amer. Math. Monthly **73** (1966), 2–7,
  `doi:10.1080/00029890.1966.11970714`.
* L. Gårding, *Linear hyperbolic partial differential equations with constant coefficients*,
  Acta Math. **85** (1951), 1–62, `doi:10.1007/bf02395740`.
-/

public section

open scoped ContDiff
open Polynomial

namespace PaperLib.ODE

/-! ### Private Calculus and Polynomial Helpers -/

private lemma hasDerivAt_cexp_const_mul (r : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (r * (t : ℂ))) (r * Complex.exp (r * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ r * (t : ℂ)) r x := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt).const_mul r
  simpa only [mul_comm (Complex.exp _)] using hlin.cexp

private lemma nat_cast_add_infty (k : ℕ) : (k : WithTop ℕ∞) + ∞ = ∞ := by
  change ((k : ℕ∞) : WithTop ℕ∞) + ((⊤ : ℕ∞) : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞)
  norm_cast

private lemma infty_add_one : (∞ : WithTop ℕ∞) + 1 = ∞ := by
  rw [add_comm]; exact nat_cast_add_infty 1

private lemma nat_cast_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by
  rw [← nat_cast_add_infty k]; exact le_self_add

private lemma contDiff_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (k : ℕ) (m : WithTop ℕ∞) {y : ℝ → F},
      ContDiff ℝ ((k : WithTop ℕ∞) + m) y → ContDiff ℝ m (iteratedDeriv k y)
  | 0, _, _, hy => by simpa only [Nat.cast_zero, zero_add, iteratedDeriv_zero] using hy
  | k + 1, m, y, hy => by
    have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) + m = ((k : WithTop ℕ∞) + m) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_right_comm]
    have hy' := contDiff_succ_iff_deriv.mp (hcast ▸ hy)
    rw [iteratedDeriv_succ']
    exact contDiff_iteratedDeriv (F := F) k m hy'.2.2

private lemma iteratedDeriv_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    ∀ (k : ℕ) {y : ℝ → E}, ContDiff ℝ (k : WithTop ℕ∞) y → ∀ x : ℝ,
      iteratedDeriv k (fun t ↦ L (y t)) x = L (iteratedDeriv k y x)
  | 0, _, _, _ => by simp
  | k + 1, y, hy, x => by
    have hy' := contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((k : WithTop ℕ∞) + 1) y by
      simpa only [Nat.cast_add, Nat.cast_one] using hy)
    have hderiv : deriv (fun t ↦ L (y t)) = fun t ↦ L (deriv y t) :=
      funext fun t ↦ (L.hasFDerivAt.comp_hasDerivAt t (hy'.1 t).hasDerivAt).deriv
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_comp_clm L k hy'.2.2 x, iteratedDeriv_succ']

private lemma poly_eval_eq_zero_of_open_nonempty {P : ℂ[X]} {U : Set ℝ}
    (hU : IsOpen U) (hUne : U.Nonempty) (hP : ∀ t ∈ U, P.eval (t : ℂ) = 0) : P = 0 := by
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hsub : Set.Ioo (x₀ - ε) (x₀ + ε) ⊆ U := fun t ht ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hinfC : ((fun t : ℝ ↦ (t : ℂ)) '' Set.Ioo (x₀ - ε) (x₀ + ε)).Infinite :=
    (Set.Ioo_infinite (by linarith)).image Complex.ofReal_injective.injOn
  refine Polynomial.eq_zero_of_infinite_isRoot P (hinfC.mono ?_)
  rintro _ ⟨t, ht, rfl⟩; exact hP t (hsub ht)

private lemma iteratedDeriv_eq_zero_on_open {f : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U) :
    ∀ (m : ℕ), (∀ t ∈ U, f t = 0) → ∀ t ∈ U, iteratedDeriv m f t = 0
  | 0, hf, t, ht => by simpa only [iteratedDeriv_zero] using hf t ht
  | m + 1, hf, t, ht => by
    have hev : iteratedDeriv m f =ᶠ[nhds t] fun _ ↦ (0 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨U, hU.mem_nhds ht, iteratedDeriv_eq_zero_on_open hU m hf⟩
    rw [iteratedDeriv_succ, hev.deriv_eq, deriv_const]

private noncomputable def shiftDeriv (c : ℂ) (P : ℂ[X]) : ℂ[X] :=
  derivative P + C c * P

private lemma shiftDeriv_eq_zero_imp {c : ℂ} (hc : c ≠ 0) {P : ℂ[X]}
    (h : shiftDeriv c P = 0) : P = 0 := by
  by_contra hP
  have hcoeff : (shiftDeriv c P).coeff P.natDegree = 0 := by rw [h, coeff_zero]
  rw [shiftDeriv, coeff_add, coeff_C_mul] at hcoeff
  have hderiv : (derivative P).coeff P.natDegree = 0 := by
    rcases eq_or_ne P.natDegree 0 with hdeg | hdeg
    · rw [eq_C_of_natDegree_eq_zero hdeg, derivative_C, coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_derivative_le P) (Nat.pred_lt hdeg))
  rw [hderiv, zero_add] at hcoeff
  exact mul_ne_zero hc (leadingCoeff_ne_zero.mpr hP) hcoeff

private lemma shiftDeriv_iterate_eq_zero_imp {c : ℂ} (hc : c ≠ 0) :
    ∀ (m : ℕ) {P : ℂ[X]}, (shiftDeriv c)^[m] P = 0 → P = 0
  | 0, _, h => h
  | m + 1, _, h => shiftDeriv_eq_zero_imp hc
      (shiftDeriv_iterate_eq_zero_imp hc m (by rwa [Function.iterate_succ_apply] at h))

private lemma derivative_iterate_eq_zero_of_natDegree_lt :
    ∀ (m : ℕ) (P : ℂ[X]), P.natDegree < m → derivative^[m] P = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, P, h => by
    rw [Function.iterate_succ_apply]
    rcases eq_or_ne P.natDegree 0 with hdeg | hdeg
    · rw [eq_C_of_natDegree_eq_zero hdeg, derivative_C]
      clear h hdeg
      induction m with
      | zero => rfl
      | succ _ ih => rw [Function.iterate_succ_apply, derivative_zero, ih]
    · exact derivative_iterate_eq_zero_of_natDegree_lt m (derivative P)
        (lt_of_le_of_lt (natDegree_derivative_le P) (by omega))

private lemma contDiff_poly_eval_cexp (P : ℂ[X]) (c : ℂ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ P.eval (t : ℂ) * Complex.exp (c * (t : ℂ))) := by
  have hpoly : ContDiff ℝ ∞ (fun t : ℝ ↦ P.eval (t : ℂ)) := by
    have heq : (fun t : ℝ ↦ P.eval (t : ℂ)) =
        fun t : ℝ ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (t : ℂ) ^ k :=
      funext fun t ↦ P.eval_eq_sum_range (t : ℂ)
    rw [heq]
    exact ContDiff.sum fun k _ ↦
      ((Complex.ofRealCLM.contDiff (n := ∞)).pow k).const_smul (P.coeff k)
  exact hpoly.mul (((Complex.ofRealCLM.contDiff (n := ∞)).const_smul c).cexp)

private lemma deriv_poly_eval_cexp (P : ℂ[X]) (c : ℂ) :
    deriv (fun t : ℝ ↦ P.eval (t : ℂ) * Complex.exp (c * (t : ℂ))) =
      fun t : ℝ ↦ (shiftDeriv c P).eval (t : ℂ) * Complex.exp (c * (t : ℂ)) := by
  ext t
  have h1 : HasDerivAt (fun u : ℝ ↦ P.eval (u : ℂ)) ((derivative P).eval (t : ℂ)) t :=
    (P.hasDerivAt (t : ℂ)).comp_ofReal
  have hmul : HasDerivAt (fun u : ℝ ↦ P.eval (u : ℂ) * Complex.exp (c * (u : ℂ)))
      ((derivative P).eval (t : ℂ) * Complex.exp (c * (t : ℂ)) +
        P.eval (t : ℂ) * (c * Complex.exp (c * (t : ℂ)))) t :=
    h1.mul (hasDerivAt_cexp_const_mul c t)
  rw [hmul.deriv, shiftDeriv, eval_add, eval_mul, eval_C]
  ring

private lemma iteratedDeriv_poly_eval_cexp :
    ∀ (m : ℕ) (P : ℂ[X]) (c : ℂ) (t : ℝ),
      iteratedDeriv m (fun u : ℝ ↦ P.eval (u : ℂ) * Complex.exp (c * (u : ℂ))) t =
        ((shiftDeriv c)^[m] P).eval (t : ℂ) * Complex.exp (c * (t : ℂ))
  | 0, _, _, _ => by simp
  | m + 1, P, c, t => by
    rw [iteratedDeriv_succ', deriv_poly_eval_cexp,
      iteratedDeriv_poly_eval_cexp m (shiftDeriv c P) c t, Function.iterate_succ_apply]

private lemma iteratedDeriv_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i)) :
    ∀ (m : ℕ) (t : ℝ),
      iteratedDeriv m (fun u ↦ ∑ i ∈ S, f i u) t = ∑ i ∈ S, iteratedDeriv m (f i) t
  | 0, _ => by simp
  | m + 1, t => by
    have hderiv : deriv (fun u ↦ ∑ i ∈ S, f i u) = fun u ↦ ∑ i ∈ S, deriv (f i) u := by
      ext u
      have hdiff : ∀ i ∈ S, DifferentiableAt ℝ (f i) u := fun i hi ↦
        ((hf i hi).of_le (nat_cast_le_infty 1)).differentiable (by simp) u
      exact (HasDerivAt.fun_sum fun i hi ↦ (hdiff i hi).hasDerivAt).deriv
    have hf' : ∀ i ∈ S, ContDiff ℝ ∞ (deriv (f i)) := fun i hi ↦
      (infty_add_one.symm ▸ hf i hi).deriv'
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_finset_sum S hf' m t]
    exact Finset.sum_congr rfl fun i _ ↦ congrFun iteratedDeriv_succ'.symm t

private lemma coeff_sum_fin_C_mul_X_pow {n : ℕ} (a : Fin n → ℂ) (k : Fin n) :
    (∑ j : Fin n, C (a j) * X ^ (j : ℕ)).coeff (k : ℕ) = a k := by
  change Polynomial.lcoeff ℂ (k : ℕ) (∑ j : Fin n, C (a j) * X ^ (j : ℕ)) = a k
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [Finset.sum_eq_single k]
  · rw [coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h.symm) hj)]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

private lemma rootMultiplicity_conj_map_ofReal (P : ℝ[X]) (w : ℂ) :
    (P.map (algebraMap ℝ ℂ)).rootMultiplicity (starRingEnd ℂ w) =
      (P.map (algebraMap ℝ ℂ)).rootMultiplicity w := by
  set Pc : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hmap : Pc.map (starRingEnd ℂ) = Pc := by
    rw [Polynomial.map_map]; congr 1; ext x; simp
  have hle : ∀ z : ℂ, Pc.rootMultiplicity z ≤ Pc.rootMultiplicity (starRingEnd ℂ z) := by
    intro z
    rcases eq_or_ne Pc 0 with h0 | h0
    · simp [h0]
    · rw [le_rootMultiplicity_iff h0]
      have hmd := Polynomial.map_dvd (starRingEnd ℂ) (pow_rootMultiplicity_dvd Pc z)
      rwa [hmap, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hmd
  have hge := hle (starRingEnd ℂ w)
  simp only [starRingEnd_self_apply] at hge
  exact le_antisymm hge (hle w)

/-! ### 1. Exponential-Polynomial Mode Functions and Smoothness -/

/-- Complex exponential-polynomial mode $t \mapsto t^k \exp(r t)$ for $r \in \mathbb{C}$ and
$k \in \mathbb{N}$. -/
noncomputable def cexpPow (r : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ k * Complex.exp (r * (t : ℂ))

/-- Function-level defining formula for `PaperLib.ODE.cexpPow`. -/
theorem cexpPow_def (r : ℂ) (k : ℕ) :
    cexpPow r k = fun t : ℝ ↦ (t : ℂ) ^ k * Complex.exp (r * (t : ℂ)) := by rfl

/-- Pointwise evaluation formula for `PaperLib.ODE.cexpPow`. -/
@[simp, grind =] theorem cexpPow_apply (r : ℂ) (k : ℕ) (t : ℝ) :
    cexpPow r k t = (t : ℂ) ^ k * Complex.exp (r * (t : ℂ)) := by rfl

/-- The zeroth-degree complex exponential-polynomial mode is $t \mapsto \exp(r t)$. -/
theorem cexpPow_zero (r : ℂ) (t : ℝ) : cexpPow r 0 t = Complex.exp (r * (t : ℂ)) := by
  simp [cexpPow_apply]

/-- Real exponential-polynomial mode $t \mapsto t^k \exp(r t)$ for $r \in \mathbb{R}$ and
$k \in \mathbb{N}$. -/
noncomputable def rexpPow (r : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  t ^ k * Real.exp (r * t)

/-- Function-level defining formula for `PaperLib.ODE.rexpPow`. -/
theorem rexpPow_def (r : ℝ) (k : ℕ) :
    rexpPow r k = fun t : ℝ ↦ t ^ k * Real.exp (r * t) := by rfl

/-- Pointwise evaluation formula for `PaperLib.ODE.rexpPow`. -/
@[simp, grind =] theorem rexpPow_apply (r : ℝ) (k : ℕ) (t : ℝ) :
    rexpPow r k t = t ^ k * Real.exp (r * t) := by rfl

/-- The zeroth-degree real exponential-polynomial mode is $t \mapsto \exp(r t)$. -/
theorem rexpPow_zero (r t : ℝ) : rexpPow r 0 t = Real.exp (r * t) := by
  simp [rexpPow_apply]

/-- Real damped cosine exponential-polynomial mode
$t \mapsto t^k \exp(\lambda t) \cos(\mu t)$. -/
noncomputable def rexpCosPow (lam mu : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  t ^ k * Real.exp (lam * t) * Real.cos (mu * t)

/-- Function-level defining formula for `PaperLib.ODE.rexpCosPow`. -/
theorem rexpCosPow_def (lam mu : ℝ) (k : ℕ) :
    rexpCosPow lam mu k = fun t : ℝ ↦ t ^ k * Real.exp (lam * t) * Real.cos (mu * t) := by rfl

/-- Pointwise evaluation formula for `PaperLib.ODE.rexpCosPow`. -/
@[simp, grind =] theorem rexpCosPow_apply (lam mu : ℝ) (k : ℕ) (t : ℝ) :
    rexpCosPow lam mu k t = t ^ k * Real.exp (lam * t) * Real.cos (mu * t) := by rfl

/-- The zeroth-degree real damped cosine mode is $t \mapsto \exp(\lambda t) \cos(\mu t)$. -/
theorem rexpCosPow_zero (lam mu t : ℝ) :
    rexpCosPow lam mu 0 t = Real.exp (lam * t) * Real.cos (mu * t) := by
  simp [rexpCosPow_apply]

/-- Real damped sine exponential-polynomial mode
$t \mapsto t^k \exp(\lambda t) \sin(\mu t)$. -/
noncomputable def rexpSinPow (lam mu : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  t ^ k * Real.exp (lam * t) * Real.sin (mu * t)

/-- Function-level defining formula for `PaperLib.ODE.rexpSinPow`. -/
theorem rexpSinPow_def (lam mu : ℝ) (k : ℕ) :
    rexpSinPow lam mu k = fun t : ℝ ↦ t ^ k * Real.exp (lam * t) * Real.sin (mu * t) := by rfl

/-- Pointwise evaluation formula for `PaperLib.ODE.rexpSinPow`. -/
@[simp, grind =] theorem rexpSinPow_apply (lam mu : ℝ) (k : ℕ) (t : ℝ) :
    rexpSinPow lam mu k t = t ^ k * Real.exp (lam * t) * Real.sin (mu * t) := by rfl

/-- The zeroth-degree real damped sine mode is $t \mapsto \exp(\lambda t) \sin(\mu t)$. -/
theorem rexpSinPow_zero (lam mu t : ℝ) :
    rexpSinPow lam mu 0 t = Real.exp (lam * t) * Real.sin (mu * t) := by
  simp [rexpSinPow_apply]

/-- For a real rate $r \in \mathbb{R}$, `PaperLib.ODE.cexpPow (r : ℂ) k t` is the complex cast of
`PaperLib.ODE.rexpPow r k t`. -/
theorem cexpPow_ofReal (r : ℝ) (k : ℕ) (t : ℝ) :
    cexpPow (r : ℂ) k t = (rexpPow r k t : ℂ) := by
  simp only [cexpPow_apply, rexpPow_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp]

/-- The real part of `PaperLib.ODE.cexpPow (r : ℂ) k t` for $r \in \mathbb{R}$ is
`PaperLib.ODE.rexpPow r k t`. -/
theorem cexpPow_ofReal_re (r : ℝ) (k : ℕ) (t : ℝ) :
    (cexpPow (r : ℂ) k t).re = rexpPow r k t := by
  rw [cexpPow_ofReal, Complex.ofReal_re]

/-- The real part of `PaperLib.ODE.cexpPow ⟨lam, mu⟩ k t` is
`PaperLib.ODE.rexpCosPow lam mu k t`. -/
theorem cexpPow_re_eq_rexpCosPow (lam mu : ℝ) (k : ℕ) (t : ℝ) :
    (cexpPow (⟨lam, mu⟩ : ℂ) k t).re = rexpCosPow lam mu k t := by
  rw [cexpPow_apply, rexpCosPow_apply, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    Complex.exp_re]
  have hmul : (⟨lam, mu⟩ : ℂ) * (t : ℂ) = ⟨lam * t, mu * t⟩ := by apply Complex.ext <;> simp
  rw [hmul, mul_assoc]

/-- The imaginary part of `PaperLib.ODE.cexpPow ⟨lam, mu⟩ k t` is
`PaperLib.ODE.rexpSinPow lam mu k t`. -/
theorem cexpPow_im_eq_rexpSinPow (lam mu : ℝ) (k : ℕ) (t : ℝ) :
    (cexpPow (⟨lam, mu⟩ : ℂ) k t).im = rexpSinPow lam mu k t := by
  rw [cexpPow_apply, rexpSinPow_apply, ← Complex.ofReal_pow, Complex.im_ofReal_mul,
    Complex.exp_im]
  have hmul : (⟨lam, mu⟩ : ℂ) * (t : ℂ) = ⟨lam * t, mu * t⟩ := by apply Complex.ext <;> simp
  rw [hmul, mul_assoc]

/-- Every complex exponential-polynomial mode `PaperLib.ODE.cexpPow r k` is `ContDiff ℝ n` for
all $n \in \mathbb{N}\infty\omega$. -/
theorem contDiff_cexpPow (r : ℂ) (k : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (cexpPow r k) := by
  rw [cexpPow_def]
  exact ((Complex.ofRealCLM.contDiff (n := n)).pow k).mul
    (((Complex.ofRealCLM.contDiff (n := n)).const_smul r).cexp)

/-- Every real exponential-polynomial mode `PaperLib.ODE.rexpPow r k` is `ContDiff ℝ n` for all
$n \in \mathbb{N}\infty\omega$. -/
theorem contDiff_rexpPow (r : ℝ) (k : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (rexpPow r k) := by
  rw [rexpPow_def]
  exact (contDiff_id.pow k).mul ((contDiff_const.mul contDiff_id).exp)

/-- Every real damped cosine mode `PaperLib.ODE.rexpCosPow lam mu k` is `ContDiff ℝ n` for all
$n \in \mathbb{N}\infty\omega$. -/
theorem contDiff_rexpCosPow (lam mu : ℝ) (k : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (rexpCosPow lam mu k) := by
  rw [rexpCosPow_def]
  exact ((contDiff_id.pow k).mul ((contDiff_const.mul contDiff_id).exp)).mul
    ((contDiff_const.mul contDiff_id).cos)

/-- Every real damped sine mode `PaperLib.ODE.rexpSinPow lam mu k` is `ContDiff ℝ n` for all
$n \in \mathbb{N}\infty\omega$. -/
theorem contDiff_rexpSinPow (lam mu : ℝ) (k : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (rexpSinPow lam mu k) := by
  rw [rexpSinPow_def]
  exact ((contDiff_id.pow k).mul ((contDiff_const.mul contDiff_id).exp)).mul
    ((contDiff_const.mul contDiff_id).sin)

/-! ### 2. Polynomial Operator Composition and Real/Imaginary Projection -/

/-- Finite- and infinite-order smoothness preservation for `PaperLib.ODE.polyDiffOp`: if $y$ is
of class $C^{\deg_{\mathbb{N}}(P) + m}$, then $P(\mathrm{D})y$ is of class $C^m$. -/
theorem contDiff_polyDiffOp_add (P : ℂ[X]) (m : WithTop ℕ∞) {y : ℝ → ℂ}
    (hy : ContDiff ℝ ((P.natDegree : WithTop ℕ∞) + m) y) :
    ContDiff ℝ m (polyDiffOp P y) := by
  rw [polyDiffOp_def]
  refine ContDiff.sum fun k hk ↦ ?_
  have hk' : (k : WithTop ℕ∞) ≤ (P.natDegree : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact (contDiff_iteratedDeriv k m (hy.of_le (add_le_add hk' le_rfl))).const_smul (P.coeff k)

/-- Smoothness preservation for `PaperLib.ODE.polyDiffOp`: $P(\mathrm{D})$ maps
$C^\infty(\mathbb{R}, \mathbb{C})$ into itself. -/
theorem contDiff_polyDiffOp (P : ℂ[X]) {y : ℝ → ℂ} (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (polyDiffOp P y) :=
  contDiff_polyDiffOp_add P ∞ (by rwa [nat_cast_add_infty])

/-- Finite- and infinite-order smoothness preservation for `PaperLib.ODE.realPolyDiffOp`: if $y$
is of class $C^{\deg_{\mathbb{N}}(P) + m}$, then $P(\mathrm{D})y$ is of class $C^m$. -/
theorem contDiff_realPolyDiffOp_add (P : ℝ[X]) (m : WithTop ℕ∞) {y : ℝ → ℝ}
    (hy : ContDiff ℝ ((P.natDegree : WithTop ℕ∞) + m) y) :
    ContDiff ℝ m (realPolyDiffOp P y) := by
  rw [realPolyDiffOp_def]
  refine ContDiff.sum fun k hk ↦ ?_
  have hk' : (k : WithTop ℕ∞) ≤ (P.natDegree : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact (contDiff_iteratedDeriv k m (hy.of_le (add_le_add hk' le_rfl))).const_smul (P.coeff k)

/-- Smoothness preservation for `PaperLib.ODE.realPolyDiffOp`: $P(\mathrm{D})$ maps
$C^\infty(\mathbb{R}, \mathbb{R})$ into itself. -/
theorem contDiff_realPolyDiffOp (P : ℝ[X]) {y : ℝ → ℝ} (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (realPolyDiffOp P y) :=
  contDiff_realPolyDiffOp_add P ∞ (by rwa [nat_cast_add_infty])

/-- Full polynomial operator composition over $\mathbb{C}$: for
$y \in C^\infty(\mathbb{R}, \mathbb{C})$, $(PQ)(\mathrm{D})y(x) = P(\mathrm{D})(Q(\mathrm{D})y)(x)$.
-/
theorem polyDiffOp_mul (P Q : ℂ[X]) {y : ℝ → ℂ} (hy : ContDiff ℝ ∞ y) (x : ℝ) :
    polyDiffOp (P * Q) y x = polyDiffOp P (polyDiffOp Q y) x := by
  induction Q using Polynomial.induction_on generalizing y x with
  | C a =>
    have hfun : polyDiffOp (C a) y = fun t ↦ a * y t := funext fun t ↦ polyDiffOp_C a y t
    rw [mul_comm, polyDiffOp_C_mul, hfun, polyDiffOp_const_mul]
  | add Q₁ Q₂ ih₁ ih₂ =>
    have hfun : polyDiffOp (Q₁ + Q₂) y = polyDiffOp Q₁ y + polyDiffOp Q₂ y :=
      funext fun t ↦ polyDiffOp_add_left Q₁ Q₂ y t
    have hcd₁ := ((contDiff_polyDiffOp Q₁ hy).of_le (nat_cast_le_infty P.natDegree)).contDiffAt
      (x := x)
    have hcd₂ := ((contDiff_polyDiffOp Q₂ hy).of_le (nat_cast_le_infty P.natDegree)).contDiffAt
      (x := x)
    rw [mul_add, polyDiffOp_add_left, ih₁ hy x, ih₂ hy x, hfun, polyDiffOp_add P hcd₁ hcd₂]
  | monomial n a ih =>
    have hstep : C a * X ^ (n + 1) = (C a * X ^ n) * X := by ring
    have hdy : ContDiff ℝ ∞ (deriv y) := (infty_add_one.symm ▸ hy).deriv'
    have hfun : polyDiffOp (C a * X ^ n) (deriv y) = polyDiffOp ((C a * X ^ n) * X) y :=
      funext fun t ↦ (polyDiffOp_mul_X (C a * X ^ n) y t).symm
    rw [hstep, ← mul_assoc, polyDiffOp_mul_X, ih hdy x, hfun]

/-- Full polynomial operator composition over $\mathbb{R}$: for
$y \in C^\infty(\mathbb{R}, \mathbb{R})$, $(PQ)(\mathrm{D})y(x) = P(\mathrm{D})(Q(\mathrm{D})y)(x)$.
-/
theorem realPolyDiffOp_mul (P Q : ℝ[X]) {y : ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (x : ℝ) :
    realPolyDiffOp (P * Q) y x = realPolyDiffOp P (realPolyDiffOp Q y) x := by
  apply Complex.ofReal_injective
  have hyC : ContDiff ℝ ∞ (fun t : ℝ ↦ (y t : ℂ)) :=
    (Complex.ofRealCLM.contDiff (n := ∞)).comp hy
  have hQfun : polyDiffOp (Q.map (algebraMap ℝ ℂ)) (fun t ↦ (y t : ℂ)) =
      fun t ↦ (realPolyDiffOp Q y t : ℂ) :=
    funext fun t ↦ polyDiffOp_map_ofReal Q (hy.of_le (nat_cast_le_infty Q.natDegree)) t
  rw [← polyDiffOp_map_ofReal (P * Q) (hy.of_le (nat_cast_le_infty (P * Q).natDegree)) x,
    Polynomial.map_mul, polyDiffOp_mul (P.map (algebraMap ℝ ℂ)) (Q.map (algebraMap ℝ ℂ)) hyC x,
    hQfun, polyDiffOp_map_ofReal P ((contDiff_realPolyDiffOp Q hy).of_le
      (nat_cast_le_infty P.natDegree)) x]

/-- Taking real parts commutes with real-coefficient differential operators applied to smooth
complex-valued functions. -/
theorem realPolyDiffOp_re (P : ℝ[X]) {y : ℝ → ℂ} (hy : ContDiff ℝ ∞ y) (x : ℝ) :
    realPolyDiffOp P (fun t ↦ (y t).re) x =
      (polyDiffOp (P.map (algebraMap ℝ ℂ)) y x).re := by
  rw [realPolyDiffOp_apply, polyDiffOp_apply,
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hiter := iteratedDeriv_comp_clm Complex.reCLM k (hy.of_le (nat_cast_le_infty k)) x
  simp only [Complex.reCLM_apply] at hiter
  rw [coeff_map, Complex.coe_algebraMap, Complex.re_ofReal_mul, hiter]

/-- Taking imaginary parts commutes with real-coefficient differential operators applied to smooth
complex-valued functions. -/
theorem realPolyDiffOp_im (P : ℝ[X]) {y : ℝ → ℂ} (hy : ContDiff ℝ ∞ y) (x : ℝ) :
    realPolyDiffOp P (fun t ↦ (y t).im) x =
      (polyDiffOp (P.map (algebraMap ℝ ℂ)) y x).im := by
  rw [realPolyDiffOp_apply, polyDiffOp_apply,
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hiter := iteratedDeriv_comp_clm Complex.imCLM k (hy.of_le (nat_cast_le_infty k)) x
  simp only [Complex.imCLM_apply] at hiter
  rw [coeff_map, Complex.coe_algebraMap, Complex.im_ofReal_mul, hiter]

/-! ### 3. Action of $(D - r)^s$ and $P(D)$ on Repeated-Root Modes -/

/-- Ladder identity: $(\mathrm{D} - r)(t^{k+1} e^{rt}) = (k + 1) t^k e^{rt}$. -/
theorem polyDiffOp_X_sub_C_cexpPow_succ (r : ℂ) (k : ℕ) (t : ℝ) :
    polyDiffOp (X - C r) (cexpPow r (k + 1)) t = ((k + 1 : ℕ) : ℂ) * cexpPow r k t := by
  rw [polyDiffOp_X_sub_C]
  have hpow : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (k + 1))
      (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k) t := by
    simpa only [Nat.add_sub_cancel] using (hasDerivAt_pow (k + 1) (t : ℂ)).comp_ofReal
  have hprod : HasDerivAt (cexpPow r (k + 1))
      ((((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k) * Complex.exp (r * (t : ℂ)) +
        (t : ℂ) ^ (k + 1) * (r * Complex.exp (r * (t : ℂ)))) t := by
    rw [cexpPow_def]
    exact hpow.mul (hasDerivAt_cexp_const_mul r t)
  rw [hprod.deriv, cexpPow_apply, cexpPow_apply]
  ring

/-- Annihilation of repeated-root complex modes: $(\mathrm{D} - r)^s (t^k e^{rt}) = 0$ whenever
$k < s$. -/
theorem polyDiffOp_X_sub_C_pow_cexpPow_eq_zero {r : ℂ} {k s : ℕ} (hks : k < s) (t : ℝ) :
    polyDiffOp ((X - C r) ^ s) (cexpPow r k) t = 0 := by
  induction k generalizing s t with
  | zero =>
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hks)
    rw [pow_succ, polyDiffOp_mul _ _ (contDiff_cexpPow r 0 ∞) t]
    have hinner : polyDiffOp (X - C r) (cexpPow r 0) = 0 := by
      ext u
      rw [show cexpPow r 0 = fun v : ℝ ↦ Complex.exp (r * (v : ℂ)) from
        funext (cexpPow_zero r), polyDiffOp_cexp]
      simp
    rw [hinner, polyDiffOp_zero_fun]
  | succ k ih =>
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt hks))
    rw [pow_succ, polyDiffOp_mul _ _ (contDiff_cexpPow r (k + 1) ∞) t]
    have hinner : polyDiffOp (X - C r) (cexpPow r (k + 1)) =
        fun u ↦ ((k + 1 : ℕ) : ℂ) * cexpPow r k u :=
      funext (polyDiffOp_X_sub_C_cexpPow_succ r k)
    rw [hinner, polyDiffOp_const_mul, ih (Nat.lt_of_succ_lt_succ hks) t, mul_zero]

/-- Resonant undetermined-coefficients identity:
$(\mathrm{D} - r)^s (t^s e^{rt}) = s! e^{rt}$. -/
theorem polyDiffOp_X_sub_C_pow_cexpPow_self (r : ℂ) (s : ℕ) (t : ℝ) :
    polyDiffOp ((X - C r) ^ s) (cexpPow r s) t =
      (s.factorial : ℂ) * Complex.exp (r * (t : ℂ)) := by
  induction s generalizing t with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, polyDiffOp_mul _ _ (contDiff_cexpPow r (s + 1) ∞) t]
    have hinner : polyDiffOp (X - C r) (cexpPow r (s + 1)) =
        fun u ↦ ((s + 1 : ℕ) : ℂ) * cexpPow r s u :=
      funext (polyDiffOp_X_sub_C_cexpPow_succ r s)
    rw [hinner, polyDiffOp_const_mul, ih t, Nat.factorial_succ, Nat.cast_mul, mul_assoc]

/-- If $(X - C(r))^s \mid P$ in $\mathbb{C}[X]$ and $k < s$, then
$P(\mathrm{D})(t^k e^{rt}) = 0$. -/
theorem polyDiffOp_cexpPow_eq_zero_of_dvd {P : ℂ[X]} {r : ℂ} {s k : ℕ}
    (hdvd : (X - C r) ^ s ∣ P) (hks : k < s) (t : ℝ) :
    polyDiffOp P (cexpPow r k) t = 0 := by
  rcases hdvd with ⟨Q, rfl⟩
  rw [mul_comm, polyDiffOp_mul Q ((X - C r) ^ s) (contDiff_cexpPow r k ∞) t]
  have hinner : polyDiffOp ((X - C r) ^ s) (cexpPow r k) = 0 :=
    funext (polyDiffOp_X_sub_C_pow_cexpPow_eq_zero hks)
  rw [hinner, polyDiffOp_zero_fun]

/-- Complex undetermined-coefficients evaluation:
$(Q(X)(X - C(r))^s)(\mathrm{D})(t^s e^{rt}) = Q(r)\, s!\, e^{rt}$. -/
theorem polyDiffOp_cexpPow_of_mul_X_sub_C_pow (Q : ℂ[X]) (r : ℂ) (s : ℕ) (t : ℝ) :
    polyDiffOp (Q * (X - C r) ^ s) (cexpPow r s) t =
      Q.eval r * (s.factorial : ℂ) * Complex.exp (r * (t : ℂ)) := by
  rw [polyDiffOp_mul Q ((X - C r) ^ s) (contDiff_cexpPow r s ∞) t]
  have hinner : polyDiffOp ((X - C r) ^ s) (cexpPow r s) =
      fun u : ℝ ↦ (s.factorial : ℂ) * Complex.exp (r * (u : ℂ)) :=
    funext (polyDiffOp_X_sub_C_pow_cexpPow_self r s)
  rw [hinner, polyDiffOp_const_mul, polyDiffOp_cexp]
  ring

/-- If $(X - C(r))^s \mid P$ in $\mathbb{R}[X]$ and $k < s$, then
$P(\mathrm{D})(t^k e^{rt}) = 0$ over $\mathbb{R}$. -/
theorem realPolyDiffOp_rexpPow_eq_zero_of_dvd {P : ℝ[X]} {r : ℝ} {s k : ℕ}
    (hdvd : (X - C r) ^ s ∣ P) (hks : k < s) (t : ℝ) :
    realPolyDiffOp P (rexpPow r k) t = 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero,
    ← polyDiffOp_map_ofReal P ((contDiff_rexpPow r k ∞).of_le (nat_cast_le_infty P.natDegree)) t]
  have hfun : (fun u : ℝ ↦ (rexpPow r k u : ℂ)) = cexpPow (r : ℂ) k :=
    funext fun u ↦ (cexpPow_ofReal r k u).symm
  have hdvdC : (X - C (r : ℂ)) ^ s ∣ P.map (algebraMap ℝ ℂ) := by
    simpa only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Complex.coe_algebraMap] using Polynomial.map_dvd (algebraMap ℝ ℂ) hdvd
  exact hfun ▸ polyDiffOp_cexpPow_eq_zero_of_dvd hdvdC hks t

/-- Real undetermined-coefficients evaluation:
$(Q(X)(X - C(r))^s)(\mathrm{D})(t^s e^{rt}) = Q(r)\, s!\, e^{rt}$ over $\mathbb{R}$. -/
theorem realPolyDiffOp_rexpPow_of_mul_X_sub_C_pow (Q : ℝ[X]) (r : ℝ) (s : ℕ) (t : ℝ) :
    realPolyDiffOp (Q * (X - C r) ^ s) (rexpPow r s) t =
      Q.eval r * (s.factorial : ℝ) * Real.exp (r * t) := by
  apply Complex.ofReal_injective
  have hcd := (contDiff_rexpPow r s ∞).of_le (nat_cast_le_infty (Q * (X - C r) ^ s).natDegree)
  rw [← polyDiffOp_map_ofReal (Q * (X - C r) ^ s) hcd t]
  have hfun : (fun u : ℝ ↦ (rexpPow r s u : ℂ)) = cexpPow (r : ℂ) s :=
    funext fun u ↦ (cexpPow_ofReal r s u).symm
  rw [hfun, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Complex.coe_algebraMap, polyDiffOp_cexpPow_of_mul_X_sub_C_pow,
    Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_at_apply,
    Complex.coe_algebraMap]
  push_cast
  rfl

/-- If $(X - C(\lambda + i\mu))^s \mid P_{\mathbb{C}}$ and $k < s$, then the real damped cosine
mode `PaperLib.ODE.rexpCosPow lam mu k` is annihilated by `PaperLib.ODE.realPolyDiffOp P`. -/
theorem realPolyDiffOp_rexpCosPow_eq_zero_of_dvd {P : ℝ[X]} {lam mu : ℝ} {s k : ℕ}
    (hdvd : (X - C (⟨lam, mu⟩ : ℂ)) ^ s ∣ P.map (algebraMap ℝ ℂ)) (hks : k < s) (t : ℝ) :
    realPolyDiffOp P (rexpCosPow lam mu k) t = 0 := by
  have hfun : rexpCosPow lam mu k = fun u ↦ (cexpPow (⟨lam, mu⟩ : ℂ) k u).re :=
    funext fun u ↦ (cexpPow_re_eq_rexpCosPow lam mu k u).symm
  rw [hfun, realPolyDiffOp_re P (contDiff_cexpPow ⟨lam, mu⟩ k ∞) t,
    polyDiffOp_cexpPow_eq_zero_of_dvd hdvd hks t, Complex.zero_re]

/-- If $(X - C(\lambda + i\mu))^s \mid P_{\mathbb{C}}$ and $k < s$, then the real damped sine
mode `PaperLib.ODE.rexpSinPow lam mu k` is annihilated by `PaperLib.ODE.realPolyDiffOp P`. -/
theorem realPolyDiffOp_rexpSinPow_eq_zero_of_dvd {P : ℝ[X]} {lam mu : ℝ} {s k : ℕ}
    (hdvd : (X - C (⟨lam, mu⟩ : ℂ)) ^ s ∣ P.map (algebraMap ℝ ℂ)) (hks : k < s) (t : ℝ) :
    realPolyDiffOp P (rexpSinPow lam mu k) t = 0 := by
  have hfun : rexpSinPow lam mu k = fun u ↦ (cexpPow (⟨lam, mu⟩ : ℂ) k u).im :=
    funext fun u ↦ (cexpPow_im_eq_rexpSinPow lam mu k u).symm
  rw [hfun, realPolyDiffOp_im P (contDiff_cexpPow ⟨lam, mu⟩ k ∞) t,
    polyDiffOp_cexpPow_eq_zero_of_dvd hdvd hks t, Complex.zero_im]

/-! ### 4. Linear Independence on Sets with Nonempty Interior -/

/-- Uniqueness of polynomial coefficients in a vanishing finite exponential-polynomial sum on any
subset $J \subseteq \mathbb{R}$ with nonempty interior: if $r$ is injective on $S$ and
$\sum_{i \in S} Q_i(t) e^{r_i t} = 0$ for all $t \in J$, then $Q_i = 0$ for all $i \in S$. -/
theorem eq_zero_of_sum_poly_cexp_eq_zero_on {ι : Type*} (S : Finset ι) {r : ι → ℂ}
    (hr : Set.InjOn r S) {Q : ι → ℂ[X]} {J : Set ℝ} (hJ : (interior J).Nonempty)
    (hsum : ∀ t ∈ J, ∑ i ∈ S, (Q i).eval (t : ℂ) * Complex.exp (r i * (t : ℂ)) = 0) :
    ∀ i ∈ S, Q i = 0 := by
  classical
  set U : Set ℝ := interior J
  have hU : IsOpen U := isOpen_interior
  have hsumU : ∀ t ∈ U, ∑ i ∈ S, (Q i).eval (t : ℂ) * Complex.exp (r i * (t : ℂ)) = 0 :=
    fun t ht ↦ hsum t (interior_subset ht)
  clear hsum
  induction S using Finset.induction generalizing Q with
  | empty => exact fun i hi ↦ absurd hi (Finset.notMem_empty i)
  | insert i₀ S' hi₀ ih =>
    have hshift : ∀ t ∈ U,
        ∑ i ∈ insert i₀ S',
          (Q i).eval (t : ℂ) * Complex.exp ((r i - r i₀) * (t : ℂ)) = 0 := by
      intro t ht
      have h0 := congrArg (· * Complex.exp (-(r i₀ * (t : ℂ)))) (hsumU t ht)
      rw [zero_mul, Finset.sum_mul] at h0
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h0
      rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    set m : ℕ := (Q i₀).natDegree + 1
    have hdiff := iteratedDeriv_eq_zero_on_open hU m hshift
    have hcd : ∀ i ∈ insert i₀ S',
        ContDiff ℝ ∞ (fun u : ℝ ↦ (Q i).eval (u : ℂ) * Complex.exp ((r i - r i₀) * (u : ℂ))) :=
      fun i _ ↦ contDiff_poly_eval_cexp (Q i) (r i - r i₀)
    have hreduced : ∀ t ∈ U,
        ∑ i ∈ S', ((shiftDeriv (r i - r i₀))^[m] (Q i)).eval (t : ℂ) *
          Complex.exp (r i * (t : ℂ)) = 0 := by
      intro t ht
      have h1 := hdiff t ht
      rw [iteratedDeriv_finset_sum (insert i₀ S') hcd m t, Finset.sum_insert hi₀] at h1
      have hlead :
          iteratedDeriv m
            (fun u : ℝ ↦ (Q i₀).eval (u : ℂ) * Complex.exp ((r i₀ - r i₀) * (u : ℂ))) t = 0 := by
        rw [iteratedDeriv_poly_eval_cexp, sub_self,
          show shiftDeriv 0 = derivative from funext fun P ↦ by simp [shiftDeriv],
          derivative_iterate_eq_zero_of_natDegree_lt m (Q i₀) (Nat.lt_succ_self _),
          eval_zero, zero_mul]
      rw [hlead, zero_add] at h1
      have h2 := congrArg (· * Complex.exp (r i₀ * (t : ℂ))) h1
      rw [zero_mul, Finset.sum_mul] at h2
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h2
      rw [iteratedDeriv_poly_eval_cexp, mul_assoc, ← Complex.exp_add]; congr 2; ring
    have hS'_iter := ih (hr.mono fun x hx ↦ Finset.mem_insert_of_mem hx) hreduced
    have hS' : ∀ i ∈ S', Q i = 0 := fun i hi ↦ by
      have hne : r i - r i₀ ≠ 0 := fun heq ↦
        hi₀ ((hr (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self i₀ S')
          (sub_eq_zero.mp heq)) ▸ hi)
      exact shiftDeriv_iterate_eq_zero_imp hne m (hS'_iter i hi)
    have hi₀_zero : Q i₀ = 0 := poly_eval_eq_zero_of_open_nonempty hU hJ fun t ht ↦ by
      have h0 := hsumU t ht
      rw [Finset.sum_insert hi₀,
        Finset.sum_eq_zero fun i hi ↦ by rw [hS' i hi, eval_zero, zero_mul], add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right (Complex.exp_ne_zero _)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hi₀_zero
    · exact hS' i hi'

/-- $\mathbb{C}$-linear independence of complex repeated-root modes `PaperLib.ODE.cexpPow (r i) k`
restricted to any subset $J \subseteq \mathbb{R}$ with nonempty interior. -/
theorem linearIndependent_cexpPow_on {ι : Type*} {r : ι → ℂ} (hr : Function.Injective r)
    (m : ι → ℕ) {J : Set ℝ} (hJ : (interior J).Nonempty) :
    LinearIndependent ℂ
      (fun p : (i : ι) × Fin (m i) ↦ fun t : J ↦ cexpPow (r p.1) (p.2 : ℕ) t) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum p hp
  set S : Finset ι := s.image Sigma.fst
  let a : ∀ i : ι, Fin (m i) → ℂ := fun i k ↦ if ⟨i, k⟩ ∈ s then g ⟨i, k⟩ else 0
  let Q : ι → ℂ[X] := fun i ↦ ∑ k : Fin (m i), C (a i k) * X ^ (k : ℕ)
  have hQsum : ∀ t ∈ J, ∑ i ∈ S, (Q i).eval (t : ℂ) * Complex.exp (r i * (t : ℂ)) = 0 := by
    intro t ht
    have hpt := congrFun hsum ⟨t, ht⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
    rw [← hpt]
    have h1 : ∑ i ∈ S, (Q i).eval (t : ℂ) * Complex.exp (r i * (t : ℂ)) =
        ∑ i ∈ S, ∑ k ∈ (Finset.univ : Finset (Fin (m i))),
          a i k * cexpPow (r i) (k : ℕ) t := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Polynomial.evalRingHom (t : ℂ) (Q i) * Complex.exp (r i * (t : ℂ)) = _
      simp only [Q, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [cexpPow_apply, mul_assoc]
    have hsigma : ∑ q ∈ S.sigma (fun i ↦ (Finset.univ : Finset (Fin (m i)))),
        a q.1 q.2 * cexpPow (r q.1) (q.2 : ℕ) t =
        ∑ i ∈ S, ∑ k ∈ (Finset.univ : Finset (Fin (m i))),
          a i k * cexpPow (r i) (k : ℕ) t :=
      Finset.sum_sigma S (fun i ↦ (Finset.univ : Finset (Fin (m i))))
        (fun q ↦ a q.1 q.2 * cexpPow (r q.1) (q.2 : ℕ) t)
    rw [h1, ← hsigma]
    have hsub : s ⊆ S.sigma (fun i ↦ (Finset.univ : Finset (Fin (m i)))) := by
      intro q hq
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hq, Finset.mem_univ q.2⟩
    rw [← Finset.sum_sdiff hsub]
    have hzero : ∑ q ∈ S.sigma (fun i ↦ (Finset.univ : Finset (Fin (m i)))) \ s,
        a q.1 q.2 * cexpPow (r q.1) (q.2 : ℕ) t = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hq' : q ∉ s := (Finset.mem_sdiff.mp hq).2
      simp [a, hq']
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    simp [a, hq]
  have hQ0 := eq_zero_of_sum_poly_cexp_eq_zero_on S hr.injOn hJ hQsum
  have hcoeff : (Q p.1).coeff (p.2 : ℕ) = 0 := by
    rw [hQ0 p.1 (Finset.mem_image_of_mem Sigma.fst hp), coeff_zero]
  rw [coeff_sum_fin_C_mul_X_pow (a p.1) p.2] at hcoeff
  simpa only [a, Sigma.eta, ite_eq_left_iff.mpr (fun h ↦ absurd hp h)] using hcoeff

private lemma ofReal_rexpCosPow_eq (z : ℂ) (k : ℕ) (t : ℝ) :
    (rexpCosPow z.re z.im k t : ℂ) =
      (1 / 2 : ℂ) * cexpPow z k t + (1 / 2 : ℂ) * cexpPow (starRingEnd ℂ z) k t := by
  have hre : rexpCosPow z.re z.im k t = (cexpPow z k t).re := by
    simpa only [Complex.eta] using (cexpPow_re_eq_rexpCosPow z.re z.im k t).symm
  have hconj : starRingEnd ℂ (cexpPow z k t) = cexpPow (starRingEnd ℂ z) k t := by
    simp only [cexpPow_apply, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]
  rw [hre, ← hconj, Complex.re_eq_add_conj]; ring

private lemma ofReal_rexpSinPow_eq (z : ℂ) (k : ℕ) (t : ℝ) :
    (rexpSinPow z.re z.im k t : ℂ) =
      (-Complex.I / 2) * cexpPow z k t + (Complex.I / 2) * cexpPow (starRingEnd ℂ z) k t := by
  have him : rexpSinPow z.re z.im k t = (cexpPow z k t).im := by
    simpa only [Complex.eta] using (cexpPow_im_eq_rexpSinPow z.re z.im k t).symm
  have hconj : starRingEnd ℂ (cexpPow z k t) = cexpPow (starRingEnd ℂ z) k t := by
    simp only [cexpPow_apply, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]
  rw [him, ← hconj, Complex.im_eq_sub_conj]
  apply Complex.ext <;> (simp [div_eq_mul_inv]; ring)

/-- $\mathbb{R}$-linear independence of the combined real mode family
($t^k e^{r_i t}$, $t^k e^{\lambda_j t} \cos(\mu_j t)$, $t^k e^{\lambda_j t} \sin(\mu_j t)$)
associated to distinct real roots $r_i \in \mathbb{R}$ and distinct upper-half-plane roots
$z_j = \lambda_j + i \mu_j$ ($\mu_j > 0$), restricted to any subset $J \subseteq \mathbb{R}$ with
nonempty interior. -/
theorem linearIndependent_real_modes_on {p q : ℕ} {r : Fin p → ℝ} (hr : Function.Injective r)
    (mr : Fin p → ℕ) {z : Fin q → ℂ} (hz : Function.Injective z) (hzim : ∀ j, 0 < (z j).im)
    (mc : Fin q → ℕ) {J : Set ℝ} (hJ : (interior J).Nonempty) :
    LinearIndependent ℝ
      (fun idx : ((i : Fin p) × Fin (mr i)) ⊕ ((j : Fin q) × Fin (mc j) × Bool) ↦
        match idx with
        | Sum.inl ⟨i, k⟩ => fun t : J ↦ rexpPow (r i) (k : ℕ) t
        | Sum.inr ⟨j, k, false⟩ => fun t : J ↦ rexpCosPow (z j).re (z j).im (k : ℕ) t
        | Sum.inr ⟨j, k, true⟩ => fun t : J ↦ rexpSinPow (z j).re (z j).im (k : ℕ) t) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  let ρ : Fin p ⊕ Fin q ⊕ Fin q → ℂ := fun u ↦
    match u with
    | Sum.inl i => (r i : ℂ)
    | Sum.inr (Sum.inl j) => z j
    | Sum.inr (Sum.inr j) => starRingEnd ℂ (z j)
  have hρ : Function.Injective ρ := by
    rintro (i₁ | j₁ | j₁) (i₂ | j₂ | j₂) h
    · exact congrArg Sum.inl (hr (Complex.ofReal_injective h))
    · exfalso; have := congrArg Complex.im h; simp only [ρ, Complex.ofReal_im] at this
      linarith [hzim j₂]
    · exfalso; have := congrArg Complex.im h
      simp only [ρ, Complex.ofReal_im, Complex.conj_im] at this; linarith [hzim j₂]
    · exfalso; have := congrArg Complex.im h; simp only [ρ, Complex.ofReal_im] at this
      linarith [hzim j₁]
    · exact congrArg (Sum.inr ∘ Sum.inl) (hz h)
    · exfalso; have := congrArg Complex.im h; simp only [ρ, Complex.conj_im] at this
      linarith [hzim j₁, hzim j₂]
    · exfalso; have := congrArg Complex.im h
      simp only [ρ, Complex.ofReal_im, Complex.conj_im] at this; linarith [hzim j₁]
    · exfalso; have := congrArg Complex.im h; simp only [ρ, Complex.conj_im] at this
      linarith [hzim j₁, hzim j₂]
    · exact congrArg (Sum.inr ∘ Sum.inr) (hz ((starRingEnd ℂ).injective h))
  let aPos : ∀ j : Fin q, Fin (mc j) → ℂ := fun j k ↦
    (c (Sum.inr ⟨j, k, false⟩) : ℂ) * (1 / 2 : ℂ) +
      (c (Sum.inr ⟨j, k, true⟩) : ℂ) * (-Complex.I / 2)
  let aNeg : ∀ j : Fin q, Fin (mc j) → ℂ := fun j k ↦
    (c (Sum.inr ⟨j, k, false⟩) : ℂ) * (1 / 2 : ℂ) +
      (c (Sum.inr ⟨j, k, true⟩) : ℂ) * (Complex.I / 2)
  let Q : (Fin p ⊕ Fin q ⊕ Fin q) → ℂ[X] := fun u ↦
    match u with
    | Sum.inl i => ∑ k : Fin (mr i), C (c (Sum.inl ⟨i, k⟩) : ℂ) * X ^ (k : ℕ)
    | Sum.inr (Sum.inl j) => ∑ k : Fin (mc j), C (aPos j k) * X ^ (k : ℕ)
    | Sum.inr (Sum.inr j) => ∑ k : Fin (mc j), C (aNeg j k) * X ^ (k : ℕ)
  have hQsum : ∀ t ∈ J,
      ∑ u : Fin p ⊕ Fin q ⊕ Fin q, (Q u).eval (t : ℂ) * Complex.exp (ρ u * (t : ℂ)) = 0 := by
    intro t ht
    have hpt := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun hsum ⟨t, ht⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Complex.ofReal_zero, Complex.ofReal_sum, Complex.ofReal_mul] at hpt
    rw [← hpt, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    congr 1
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Polynomial.evalRingHom (t : ℂ) (Q (Sum.inl i)) *
          Complex.exp ((r i : ℂ) * (t : ℂ)) = _
      simp only [Q, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [mul_assoc]
    · rw [← Finset.sum_add_distrib, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_prod_type]
      change Polynomial.evalRingHom (t : ℂ) (Q (Sum.inr (Sum.inl j))) *
          Complex.exp (z j * (t : ℂ)) +
        Polynomial.evalRingHom (t : ℂ) (Q (Sum.inr (Sum.inr j))) *
          Complex.exp (starRingEnd ℂ (z j) * (t : ℂ)) = _
      simp only [Q, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.sum_bool]
      simp only [aPos, aNeg, Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X,
        ofReal_rexpCosPow_eq, ofReal_rexpSinPow_eq, cexpPow_apply]
      ring
  have hQ0 : ∀ u, Q u = 0 := fun u ↦
    eq_zero_of_sum_poly_cexp_eq_zero_on Finset.univ hρ.injOn hJ hQsum u (Finset.mem_univ u)
  rintro (⟨i, k⟩ | ⟨j, k, b⟩)
  · have hcoeff : (Q (Sum.inl i)).coeff (k : ℕ) = 0 := by rw [hQ0 (Sum.inl i), coeff_zero]
    rw [show (Q (Sum.inl i)).coeff (k : ℕ) = (c (Sum.inl ⟨i, k⟩) : ℂ) from
      coeff_sum_fin_C_mul_X_pow (fun k' ↦ (c (Sum.inl ⟨i, k'⟩) : ℂ)) k] at hcoeff
    exact Complex.ofReal_eq_zero.mp hcoeff
  · have hcoeff : (Q (Sum.inr (Sum.inl j))).coeff (k : ℕ) = 0 := by
      rw [hQ0 (Sum.inr (Sum.inl j)), coeff_zero]
    rw [show (Q (Sum.inr (Sum.inl j))).coeff (k : ℕ) = aPos j k from
      coeff_sum_fin_C_mul_X_pow (aPos j) k] at hcoeff
    cases b
    · simpa [aPos, div_eq_mul_inv] using congrArg Complex.re hcoeff
    · simpa [aPos, div_eq_mul_inv] using congrArg Complex.im hcoeff

/-! ### 5. Complete Real Fundamental Mode Basis and Concrete Witnesses -/

/-- Existence of a complete real fundamental mode basis for any nonzero real constant-coefficient
operator $P(\mathrm{D})$: there exist $\deg_{\mathbb{N}}(P)$ smooth real functions annihilated
by $P(\mathrm{D})$ whose restrictions to every subset $J \subseteq \mathbb{R}$ with nonempty
interior are $\mathbb{R}$-linearly independent. -/
theorem exists_real_mode_basis (P : ℝ[X]) (hP : P ≠ 0) :
    ∃ f : Fin P.natDegree → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (f i)) ∧
      (∀ i x, realPolyDiffOp P (f i) x = 0) ∧
      (∀ J : Set ℝ, (interior J).Nonempty →
        LinearIndependent ℝ (fun i : Fin P.natDegree ↦ fun t : J ↦ f i t)) := by
  classical
  set Pc : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have _hPc : Pc ≠ 0 := Polynomial.map_ne_zero hP
  have hdeg : Pc.natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P
  have hroots_card : Pc.roots.card = P.natDegree := hdeg ▸ IsAlgClosed.card_roots_eq_natDegree
  set R : Finset ℂ := Pc.roots.toFinset
  set R₀ : Finset ℂ := R.filter fun w ↦ w.im = 0
  set Rpos : Finset ℂ := R.filter fun w ↦ 0 < w.im
  set Rneg : Finset ℂ := R.filter fun w ↦ w.im < 0
  have hcount_conj : ∀ w : ℂ, Pc.roots.count (starRingEnd ℂ w) = Pc.roots.count w := fun w ↦ by
    rw [Polynomial.count_roots, Polynomial.count_roots]; exact rootMultiplicity_conj_map_ofReal P w
  have hmem_conj : ∀ w : ℂ, w ∈ Pc.roots → starRingEnd ℂ w ∈ Pc.roots := fun w hw ↦ by
    rwa [← Multiset.count_pos, hcount_conj, Multiset.count_pos]
  have hsum_neg : ∑ w ∈ Rneg, Pc.roots.count w = ∑ w ∈ Rpos, Pc.roots.count w := by
    refine Finset.sum_nbij (starRingEnd ℂ) ?_ (fun _ _ _ _ h ↦ (starRingEnd ℂ).injective h) ?_
      (fun w _ ↦ (hcount_conj w).symm)
    · intro w hw
      simp only [Rneg, Rpos, R, Finset.mem_filter, Multiset.mem_toFinset] at hw ⊢
      exact ⟨hmem_conj w hw.1, by simp [hw.2]⟩
    · intro w hw
      simp only [Rpos, R, Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset] at hw
      refine ⟨starRingEnd ℂ w, ?_, by simp⟩
      simp only [Rneg, R, Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset]
      exact ⟨hmem_conj w hw.1, by simp [hw.2]⟩
  have hR_union : R = R₀ ∪ (Rpos ∪ Rneg) := by
    ext w; simp only [R₀, Rpos, Rneg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hw
      rcases lt_trichotomy w.im 0 with hlt | heq | hgt
      · exact Or.inr (Or.inr ⟨hw, hlt⟩)
      · exact Or.inl ⟨hw, heq⟩
      · exact Or.inr (Or.inl ⟨hw, hgt⟩)
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hdisj1 : Disjoint R₀ (Rpos ∪ Rneg) := Finset.disjoint_left.mpr fun w hw₀ hwpn ↦ by
    simp only [R₀, Rpos, Rneg, Finset.mem_filter, Finset.mem_union] at hw₀ hwpn
    rcases hwpn with ⟨_, hgt⟩ | ⟨_, hlt⟩ <;> linarith [hw₀.2]
  have hdisj2 : Disjoint Rpos Rneg := Finset.disjoint_left.mpr fun w hwp hwn ↦ by
    simp only [Rpos, Rneg, Finset.mem_filter] at hwp hwn; linarith [hwp.2, hwn.2]
  have hsum_total :
      (∑ w ∈ R₀, Pc.roots.count w) + 2 * (∑ w ∈ Rpos, Pc.roots.count w) = P.natDegree := by
    rw [← hroots_card, ← Multiset.toFinset_sum_count_eq Pc.roots,
      show Pc.roots.toFinset = R from rfl, hR_union, Finset.sum_union hdisj1,
      Finset.sum_union hdisj2, hsum_neg, two_mul]
  let e₀ : Fin R₀.card ≃ R₀ := R₀.equivFin.symm
  let epos : Fin Rpos.card ≃ Rpos := Rpos.equivFin.symm
  let r : Fin R₀.card → ℝ := fun i ↦ (e₀ i : ℂ).re
  let mr : Fin R₀.card → ℕ := fun i ↦ Pc.roots.count (e₀ i : ℂ)
  let z : Fin Rpos.card → ℂ := fun j ↦ (epos j : ℂ)
  let mc : Fin Rpos.card → ℕ := fun j ↦ Pc.roots.count (epos j : ℂ)
  have hr_coe : ∀ i : Fin R₀.card, (r i : ℂ) = (e₀ i : ℂ) := fun i ↦ by
    apply Complex.ext <;> simp [r, (Finset.mem_filter.mp (e₀ i).2).2]
  have hr_inj : Function.Injective r := fun i₁ i₂ h ↦
    e₀.injective (Subtype.ext (by rw [← hr_coe i₁, ← hr_coe i₂, h]))
  have hz_inj : Function.Injective z := fun j₁ j₂ h ↦ epos.injective (Subtype.ext h)
  have hzim : ∀ j : Fin Rpos.card, 0 < (z j).im := fun j ↦ (Finset.mem_filter.mp (epos j).2).2
  let Idx := ((i : Fin R₀.card) × Fin (mr i)) ⊕ ((j : Fin Rpos.card) × Fin (mc j) × Bool)
  have hcard : Fintype.card Idx = P.natDegree := by
    simp only [Idx, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    have hs₀ : ∑ i : Fin R₀.card, mr i = ∑ w ∈ R₀, Pc.roots.count w := by
      rw [← Finset.sum_attach R₀ (fun w ↦ Pc.roots.count w)]
      exact Fintype.sum_equiv e₀ _ _ (fun _ ↦ rfl)
    have hspos : ∑ j : Fin Rpos.card, mc j * 2 = 2 * ∑ w ∈ Rpos, Pc.roots.count w := by
      rw [← Finset.sum_mul, mul_comm, ← Finset.sum_attach Rpos (fun w ↦ Pc.roots.count w)]
      exact congrArg (2 * ·) (Fintype.sum_equiv epos _ _ (fun _ ↦ rfl))
    rw [hs₀, hspos, hsum_total]
  let eIdx : Fin P.natDegree ≃ Idx := (Fintype.equivFinOfCardEq hcard).symm
  let modeFun : Idx → ℝ → ℝ := fun idx ↦
    match idx with
    | Sum.inl ⟨i, k⟩ => rexpPow (r i) (k : ℕ)
    | Sum.inr ⟨j, k, false⟩ => rexpCosPow (z j).re (z j).im (k : ℕ)
    | Sum.inr ⟨j, k, true⟩ => rexpSinPow (z j).re (z j).im (k : ℕ)
  refine ⟨fun i ↦ modeFun (eIdx i), ?_, ?_, ?_⟩
  · intro i
    dsimp only
    rcases eIdx i with ⟨i₀, k⟩ | ⟨j, k, b⟩
    · exact contDiff_rexpPow (r i₀) (k : ℕ) ∞
    · cases b
      · exact contDiff_rexpCosPow (z j).re (z j).im (k : ℕ) ∞
      · exact contDiff_rexpSinPow (z j).re (z j).im (k : ℕ) ∞
  · intro i x
    dsimp only
    rcases eIdx i with ⟨i₀, k⟩ | ⟨j, k, b⟩
    · have hfun : rexpPow (r i₀) (k : ℕ) = fun t ↦ (cexpPow (r i₀ : ℂ) (k : ℕ) t).re :=
        funext fun t ↦ (cexpPow_ofReal_re (r i₀) (k : ℕ) t).symm
      have hdvd : (X - C (r i₀ : ℂ)) ^ (mr i₀) ∣ Pc := by
        rw [show mr i₀ = Pc.rootMultiplicity (r i₀ : ℂ) by
          simp only [mr, ← hr_coe i₀, Polynomial.count_roots]]
        exact pow_rootMultiplicity_dvd Pc (r i₀ : ℂ)
      change realPolyDiffOp P (rexpPow (r i₀) (k : ℕ)) x = 0
      rw [hfun, realPolyDiffOp_re P (contDiff_cexpPow (r i₀ : ℂ) (k : ℕ) ∞) x,
        polyDiffOp_cexpPow_eq_zero_of_dvd hdvd k.isLt x, Complex.zero_re]
    · have hdvd : (X - C (⟨(z j).re, (z j).im⟩ : ℂ)) ^ (mc j) ∣ Pc := by
        rw [Complex.eta (z j), show mc j = Pc.rootMultiplicity (z j) by
          simp only [mc, z, Polynomial.count_roots]]
        exact pow_rootMultiplicity_dvd Pc (z j)
      cases b
      · exact realPolyDiffOp_rexpCosPow_eq_zero_of_dvd hdvd k.isLt x
      · exact realPolyDiffOp_rexpSinPow_eq_zero_of_dvd hdvd k.isLt x
  · intro J hJ
    convert (linearIndependent_real_modes_on hr_inj mr hz_inj hzim mc hJ).comp
      eIdx eIdx.injective using 1
    ext i t
    dsimp only [Function.comp_apply]
    rcases eIdx i with ⟨i₀, k⟩ | ⟨j, k, b⟩
    · rfl
    · cases b <;> rfl

/-- Concrete repeated real-root witness for $P(X) = (X - 1)^3$: the modes $e^t$, $t e^t$, and
$t^2 e^t$ are smooth, annihilated by $(D - 1)^3$, and $\mathbb{R}$-linearly independent on any
set with nonempty interior, while the resonant mode $t^3 e^t$ evaluates to $6 e^t$. -/
private theorem realPolyDiffOp_X_sub_one_cube_witness :
    (∀ k : Fin 3, ContDiff ℝ ∞ (rexpPow 1 (k : ℕ))) ∧
    (∀ (k : Fin 3) (t : ℝ), realPolyDiffOp ((X - C (1 : ℝ)) ^ 3) (rexpPow 1 (k : ℕ)) t = 0) ∧
    (∀ t : ℝ, realPolyDiffOp ((X - C (1 : ℝ)) ^ 3) (rexpPow 1 3) t = 6 * Real.exp t) ∧
    (∀ J : Set ℝ, (interior J).Nonempty →
      LinearIndependent ℝ (fun k : Fin 3 ↦ fun t : J ↦ rexpPow 1 (k : ℕ) t)) := by
  refine ⟨fun k ↦ contDiff_rexpPow 1 (k : ℕ) ∞,
    fun k t ↦ realPolyDiffOp_rexpPow_eq_zero_of_dvd dvd_rfl k.isLt t, ?_, ?_⟩
  · intro t
    have h := realPolyDiffOp_rexpPow_of_mul_X_sub_C_pow (1 : ℝ[X]) 1 3 t
    simp only [one_mul, eval_one, Nat.factorial] at h
    norm_num at h ⊢
    exact h
  · intro J hJ
    have hli := linearIndependent_real_modes_on
      (p := 1) (q := 0) (r := fun _ ↦ (1 : ℝ))
      (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ 3)
      (z := Fin.elim0) (fun a ↦ Fin.elim0 a) (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j) hJ
    let e : Fin 3 → ((_ : Fin 1) × Fin 3) ⊕ ((j : Fin 0) × Fin (Fin.elim0 j) × Bool) :=
      fun k ↦ Sum.inl ⟨0, k⟩
    have he : Function.Injective e := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2
    exact hli.comp e he

/-- Concrete repeated complex-root (biharmonic) witness for $P(X) = (X^2 + 1)^2$: the four modes
$\cos t$, $\sin t$, $t \cos t$, and $t \sin t$ are smooth, annihilated by $(D^2 + 1)^2$, and
$\mathbb{R}$-linearly independent on any set with nonempty interior. -/
private theorem realPolyDiffOp_X_sq_add_one_sq_witness :
    let modes : Fin 4 → ℝ → ℝ :=
      ![rexpCosPow 0 1 0, rexpSinPow 0 1 0, rexpCosPow 0 1 1, rexpSinPow 0 1 1]
    (∀ i, ContDiff ℝ ∞ (modes i)) ∧
    (∀ i t, realPolyDiffOp ((X ^ 2 + 1) ^ 2) (modes i) t = 0) ∧
    (∀ J : Set ℝ, (interior J).Nonempty →
      LinearIndependent ℝ (fun i : Fin 4 ↦ fun t : J ↦ modes i t)) := by
  intro modes
  have hdvd : (X - C (⟨0, 1⟩ : ℂ)) ^ 2 ∣ (((X ^ 2 + 1) ^ 2 : ℝ[X]).map (algebraMap ℝ ℂ)) := by
    refine ⟨(X + C Complex.I) ^ 2, ?_⟩
    rw [show (⟨0, 1⟩ : ℂ) = Complex.I from rfl, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    have hC : C Complex.I * C Complex.I = (-1 : ℂ[X]) := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have hfac : (X ^ 2 + 1 : ℂ[X]) = (X - C Complex.I) * (X + C Complex.I) := by
      calc (X ^ 2 + 1 : ℂ[X]) = X ^ 2 - (-1 : ℂ[X]) := by ring
        _ = X ^ 2 - C Complex.I * C Complex.I := by rw [hC]
        _ = (X - C Complex.I) * (X + C Complex.I) := by ring
    rw [hfac, mul_pow]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact contDiff_rexpCosPow 0 1 0 ∞
    · exact contDiff_rexpSinPow 0 1 0 ∞
    · exact contDiff_rexpCosPow 0 1 1 ∞
    · exact contDiff_rexpSinPow 0 1 1 ∞
  · intro i t
    fin_cases i
    · exact realPolyDiffOp_rexpCosPow_eq_zero_of_dvd hdvd (by omega) t
    · exact realPolyDiffOp_rexpSinPow_eq_zero_of_dvd hdvd (by omega) t
    · exact realPolyDiffOp_rexpCosPow_eq_zero_of_dvd hdvd (by omega) t
    · exact realPolyDiffOp_rexpSinPow_eq_zero_of_dvd hdvd (by omega) t
  · intro J hJ
    have hli := linearIndependent_real_modes_on
      (p := 0) (q := 1) (r := Fin.elim0) (fun a ↦ Fin.elim0 a) (fun i ↦ Fin.elim0 i)
      (z := fun _ ↦ (⟨0, 1⟩ : ℂ)) (fun a b _ ↦ Subsingleton.elim a b)
      (fun _ ↦ by norm_num) (fun _ ↦ 2) hJ
    let e : Fin 4 → ((i : Fin 0) × Fin (Fin.elim0 i)) ⊕ ((_ : Fin 1) × Fin 2 × Bool) :=
      ![Sum.inr ⟨0, 0, false⟩, Sum.inr ⟨0, 0, true⟩, Sum.inr ⟨0, 1, false⟩, Sum.inr ⟨0, 1, true⟩]
    have he : Function.Injective e := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp [e] at h ⊢
    convert hli.comp e he using 1
    ext i t
    fin_cases i <;> rfl

end PaperLib.ODE

end
