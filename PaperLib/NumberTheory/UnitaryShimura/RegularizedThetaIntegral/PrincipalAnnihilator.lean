module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Degenerate Principal Series, Euler–Capelli Operators, and Cusp Annihilation

Archimedean radial Siegel Levi scaling on `U(n, n)`, genuine real-variable Euler–Capelli
differential operators `θ_t = t · d/dt`, annihilation of divergent cusp exponents, and the
Kudla–Rallis scalar multiplier polynomial `c(s)` (Kudla–Rallis 1994, §§1–2, Ichino 2004, §2,
Yamana 2014, §3):

1. **Siegel Parabolic Levi Scaling and Radial Principal Series Sections**:
   `weilPoint`, `siegelModulusExp`, `principalPowerSection`, Levi multiplicativity on `(0, ∞)`,
   and Weil critical point specialization `s₀(m, n) = (m - n) / 2`.
2. **Euler Scaling Differential Operator and Polynomial Action**:
   `eulerDerivOp`, `shiftEulerOp`, `iterEulerDerivOp`, `evalEulerPoly`, `annihilatorChain`,
   `annihilatorPoly`, eigenfunction calculus on `(u : ℂ) ^ λ`, equivalence of factored chains
   with polynomial operators on `C^∞((a, ∞), ℂ)`, and permutation invariance.
3. **Annihilation of Bad Cusp Asymptotics and Regularized Tail Integrability**:
   Exact vanishing of `annihilatorChain` on bad cusp power sums, isolation of smooth decaying
   remainders, Lebesgue `IntegrableOn` transition on `Set.Ici t₀` (`t₀ > 0`), and closed-form
   improper tail integration.
4. **Kudla–Rallis Scalar Multiplier Polynomial, Witnesses, and Resonance Sharpness**:
   `kudlaRallisPoly`, `kudlaRallisPolynomial`, exact zero locus, nonvanishing outside the
   critical set, simple-resonance formal derivative nonvanishing, concrete `U(1, 1)` and
   `U(2, 2)` witnesses, and resonant sharpness counterexamples.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Polynomial Set
open scoped ContDiff Topology

namespace UnitaryShimura.PrincipalAnnihilator

/-! ### 1. Siegel Parabolic Levi Scaling and Degenerate Principal Series Sections -/

/-- The Weil critical point `s₀(m, n) = (m - n) / 2 ∈ ℂ` attached to an `m`-dimensional
Hermitian space and the quasi-split unitary group `U(n, n)`
(`\label{def:us-pa-weil-point}`). -/
def weilPoint (m n : ℕ) : ℂ := ((m : ℂ) - (n : ℂ)) / 2

/-- The normalized Siegel parabolic Levi modulus exponent `ν_n(s) = s + n / 2 ∈ ℂ` on `U(n, n)`
(`\label{def:us-pa-siegel-modulus-exp}`). -/
def siegelModulusExp (n : ℕ) (s : ℂ) : ℂ := s + (n : ℂ) / 2

/-- Radial degenerate principal series power section `Φ_{s, n}(t) = (t : ℂ) ^ (s + n / 2)`
governing positive archimedean Siegel Levi scaling `t ∈ (0, ∞)`
(`\label{def:us-pa-principal-power-section}`). -/
def principalPowerSection (s : ℂ) (n : ℕ) (t : ℝ) : ℂ := (t : ℂ) ^ siegelModulusExp n s

/-- At equal Hermitian and unitary Witt ranks `m = n`, the Weil critical point vanishes
(`\label{lem:us-pa-weil-point-self}`). -/
@[simp] theorem weilPoint_self (n : ℕ) : weilPoint n n = 0 := by simp [weilPoint]

/-- At Witt rank `n = 0`, `siegelModulusExp 0 s = s` (`\label{lem:us-pa-modulus-zero-left}`). -/
@[simp] theorem siegelModulusExp_zero_left (s : ℂ) : siegelModulusExp 0 s = s := by
  simp [siegelModulusExp]

/-- Evaluating `siegelModulusExp` at `weilPoint m n` eliminates `n` and yields `(m : ℂ) / 2`,
matching the zero-orbital Weil representation scaling (`\label{lem:us-pa-modulus-weil-point}`). -/
@[simp] theorem siegelModulusExp_weilPoint (m n : ℕ) :
    siegelModulusExp n (weilPoint m n) = (m : ℂ) / 2 := by
  dsimp [siegelModulusExp, weilPoint]
  ring

/-- Normalization `Φ_{s, n}(1) = 1` at the identity radial Levi coordinate `t = 1`
(`\label{lem:us-pa-section-one}`). -/
@[simp] theorem principalPowerSection_one (s : ℂ) (n : ℕ) : principalPowerSection s n 1 = 1 := by
  simp [principalPowerSection]

/-- Nonvanishing `Φ_{s, n}(t) ≠ 0` on the positive radial Levi ray `0 < t`
(`\label{lem:us-pa-section-ne-zero}`). -/
theorem principalPowerSection_ne_zero (s : ℂ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    principalPowerSection s n t ≠ 0 := by
  rw [principalPowerSection, Complex.cpow_ne_zero_iff]
  left
  exact Complex.ofReal_ne_zero.mpr ht.ne'

/-- Multiplicative character law `Φ_{s, n}(t₁ * t₂) = Φ_{s, n}(t₁) * Φ_{s, n}(t₂)` along
positive radial Siegel Levi elements `t₁, t₂ > 0` (`\label{prop:us-pa-section-mul}`). -/
theorem principalPowerSection_mul {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (s : ℂ) (n : ℕ) :
    principalPowerSection s n (t₁ * t₂) =
      principalPowerSection s n t₁ * principalPowerSection s n t₂ := by
  have ht12 : 0 < t₁ * t₂ := mul_pos ht₁ ht₂
  have hne1 : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁.ne'
  have hne2 : (t₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₂.ne'
  have hne12 : ((t₁ * t₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht12.ne'
  rw [principalPowerSection, principalPowerSection, principalPowerSection]
  rw [Complex.cpow_def_of_ne_zero hne12, Complex.cpow_def_of_ne_zero hne1,
    Complex.cpow_def_of_ne_zero hne2]
  rw [← Complex.ofReal_log ht12.le, ← Complex.ofReal_log ht₁.le, ← Complex.ofReal_log ht₂.le]
  rw [Real.log_mul ht₁.ne' ht₂.ne', Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Specialization of `principalPowerSection` at the Weil critical point `s₀(m, n)` recovers
`(t : ℂ) ^ ((m : ℂ) / 2)` (`\label{cor:us-pa-section-weil}`). -/
theorem principalPowerSection_weilPoint (m n : ℕ) (t : ℝ) :
    principalPowerSection (weilPoint m n) n t = (t : ℂ) ^ ((m : ℂ) / 2) := by
  rw [principalPowerSection, siegelModulusExp_weilPoint]

/-! ### 2. Euler Scaling Differential Operators and Iterated Eigenfunction Calculus -/

/-- The radial Euler scaling differential operator `(θ_t F)(t) = t * deriv F t` on `ℝ → ℂ`
(`\label{def:us-pa-euler-deriv-op}`). -/
def eulerDerivOp (F : ℝ → ℂ) (t : ℝ) : ℂ := (t : ℂ) * deriv F t

/-- The shifted first-order Euler differential operator `(𝒟_α F)(t) = t * deriv F t - α * F t`
(`\label{def:us-pa-shift-euler-op}`). -/
def shiftEulerOp (α : ℂ) (F : ℝ → ℂ) (t : ℝ) : ℂ := eulerDerivOp F t - α * F t

/-- Iterated powers `θ_t^[k]` of the Euler scaling differential operator
(`\label{def:us-pa-iter-euler-op}`). -/
def iterEulerDerivOp : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, F => F
  | k + 1, F => eulerDerivOp (iterEulerDerivOp k F)

/-- Polynomial Euler differential action `(P(θ_t) F)(t) = ∑ k ∈ P.support, P.coeff k * (θ_t^k F)(t)`
(`\label{def:us-pa-eval-euler-poly}`). -/
def evalEulerPoly (P : Polynomial ℂ) (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  P.sum fun k c => c * iterEulerDerivOp k F t

/-- Factored Euler–Capelli differential annihilator chain `𝒟_{[\alpha₁, ..., \alpha_r]}` obtained
by composing shifted Euler operators (`\label{def:us-pa-annihilator-chain}`). -/
def annihilatorChain : List ℂ → (ℝ → ℂ) → ℝ → ℂ
  | [], F => F
  | α :: roots, F => shiftEulerOp α (annihilatorChain roots F)

/-- Characteristic annihilator polynomial `P_B(X) = ∏_{α ∈ B} (X - C α) ∈ ℂ[X]` attached to a
finite list of bad cusp exponents (`\label{def:us-pa-annihilator-poly}`). -/
def annihilatorPoly : List ℂ → Polynomial ℂ
  | [] => 1
  | α :: roots => (Polynomial.X - Polynomial.C α) * annihilatorPoly roots

/-- Zero-order iterated Euler operator identity `θ_t^0 F = F` (`\label{lem:us-pa-iter-zero}`). -/
@[simp] theorem iterEulerDerivOp_zero (F : ℝ → ℂ) : iterEulerDerivOp 0 F = F := rfl

/-- Constant polynomial `C c ∈ ℂ[X]` acts by scalar multiplication `c * F t`
(`\label{lem:us-pa-poly-const}`). -/
@[simp] theorem evalEulerPoly_C (c : ℂ) (F : ℝ → ℂ) (t : ℝ) :
    evalEulerPoly (Polynomial.C c) F t = c * F t := by
  rw [evalEulerPoly, Polynomial.sum_C_index (by simp)]
  rfl

/-- Indeterminate polynomial `X ∈ ℂ[X]` acts as `eulerDerivOp` (`\label{lem:us-pa-poly-x}`). -/
@[simp] theorem evalEulerPoly_X (F : ℝ → ℂ) (t : ℝ) :
    evalEulerPoly Polynomial.X F t = eulerDerivOp F t := by
  rw [evalEulerPoly, ← Polynomial.monomial_one_one_eq_X]
  rw [Polynomial.sum_monomial_index 1 _ (by simp)]
  simp [iterEulerDerivOp]

/-- Empty annihilator chain acts as the identity operator (`\label{lem:us-pa-chain-nil}`). -/
@[simp] theorem annihilatorChain_nil (F : ℝ → ℂ) : annihilatorChain [] F = F := rfl

/-- Concatenation composition law `𝒟_{B₁ ++ B₂} F = 𝒟_{B₁}(𝒟_{B₂} F)`
(`\label{lem:us-pa-chain-append}`). -/
@[simp] theorem annihilatorChain_append (badExps₁ badExps₂ : List ℂ) (F : ℝ → ℂ) :
    annihilatorChain (badExps₁ ++ badExps₂) F =
      annihilatorChain badExps₁ (annihilatorChain badExps₂ F) := by
  induction badExps₁ with
  | nil => rfl
  | cons α tail ih =>
      dsimp [annihilatorChain]
      rw [ih]

/-- Evaluation formula `P_B(z) = ∏_{α ∈ B} (z - α)` for `annihilatorPoly`
(`\label{lem:us-pa-poly-eval}`). -/
@[simp] theorem annihilatorPoly_eval (badExps : List ℂ) (z : ℂ) :
    (annihilatorPoly badExps).eval z = (badExps.map fun α => z - α).prod := by
  induction badExps with
  | nil => simp [annihilatorPoly]
  | cons α tail ih => simp [annihilatorPoly, ih]

/-! #### Internal Smoothness, Germ Locality, and Linearity Helpers -/

private lemma eulerDerivOp_congr_Ioi {a : ℝ} {F G : ℝ → ℂ}
    (hFG : ∀ u : ℝ, a < u → F u = G u) {t : ℝ} (ht : a < t) :
    eulerDerivOp F t = eulerDerivOp G t := by
  have hev : F =ᶠ[𝓝 t] G := Filter.eventually_of_mem (Ioi_mem_nhds ht) fun u hu => hFG u hu
  rw [eulerDerivOp, eulerDerivOp, hev.deriv_eq]

private lemma shiftEulerOp_congr_Ioi (α : ℂ) {a : ℝ} {F G : ℝ → ℂ}
    (hFG : ∀ u : ℝ, a < u → F u = G u) {t : ℝ} (ht : a < t) :
    shiftEulerOp α F t = shiftEulerOp α G t := by
  rw [shiftEulerOp, shiftEulerOp, eulerDerivOp_congr_Ioi hFG ht, hFG t ht]

private lemma eulerDerivOp_const_mul (c : ℂ) (F : ℝ → ℂ) (t : ℝ) :
    eulerDerivOp (fun u => c * F u) t = c * eulerDerivOp F t := by
  rw [eulerDerivOp, eulerDerivOp, deriv_const_mul_field]
  ring

private lemma shiftEulerOp_const_mul (α c : ℂ) (F : ℝ → ℂ) (t : ℝ) :
    shiftEulerOp α (fun u => c * F u) t = c * shiftEulerOp α F t := by
  rw [shiftEulerOp, shiftEulerOp, eulerDerivOp_const_mul]
  ring

private lemma annihilatorChain_const_mul (badExps : List ℂ) (c : ℂ) (F : ℝ → ℂ) :
    annihilatorChain badExps (fun u => c * F u) = fun u => c * annihilatorChain badExps F u := by
  induction badExps with
  | nil => rfl
  | cons α tail ih =>
      ext t
      dsimp [annihilatorChain]
      rw [ih, shiftEulerOp_const_mul]

private lemma contDiffOn_ofReal_Ioi (a : ℝ) :
    ContDiffOn ℝ ∞ (fun u : ℝ => (u : ℂ)) (Set.Ioi a) :=
  Complex.ofRealCLM.contDiff.contDiffOn

private lemma contDiffOn_eulerDerivOp {a : ℝ} {F : ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi a)) :
    ContDiffOn ℝ ∞ (eulerDerivOp F) (Set.Ioi a) := by
  have hderiv : ContDiffOn ℝ ∞ (deriv F) (Set.Ioi a) :=
    (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hF |>.2
  exact (contDiffOn_ofReal_Ioi a).mul hderiv

private lemma contDiffOn_shiftEulerOp (α : ℂ) {a : ℝ} {F : ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi a)) :
    ContDiffOn ℝ ∞ (shiftEulerOp α F) (Set.Ioi a) :=
  (contDiffOn_eulerDerivOp hF).sub (contDiffOn_const.mul hF)

private lemma contDiffOn_iterEulerDerivOp (k : ℕ) {a : ℝ} {F : ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi a)) :
    ContDiffOn ℝ ∞ (iterEulerDerivOp k F) (Set.Ioi a) := by
  induction k with
  | zero => exact hF
  | succ m ih => exact contDiffOn_eulerDerivOp ih

private lemma contDiffOn_annihilatorChain (badExps : List ℂ) {a : ℝ} {F : ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi a)) :
    ContDiffOn ℝ ∞ (annihilatorChain badExps F) (Set.Ioi a) := by
  induction badExps with
  | nil => exact hF
  | cons α tail ih => exact contDiffOn_shiftEulerOp α ih

private lemma differentiableAt_of_contDiffOn_Ioi {a : ℝ} {F : ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi a)) {t : ℝ} (ht : a < t) :
    DifferentiableAt ℝ F t := by
  have hd : DifferentiableOn ℝ F (Set.Ioi a) :=
    (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hF |>.1
  exact (hd t ht).differentiableAt (Ioi_mem_nhds ht)

private lemma eulerDerivOp_add {F G : ℝ → ℂ} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) (hG : DifferentiableAt ℝ G t) :
    eulerDerivOp (fun u => F u + G u) t = eulerDerivOp F t + eulerDerivOp G t := by
  have hsum : deriv (fun u => F u + G u) t = deriv F t + deriv G t := deriv_add hF hG
  rw [eulerDerivOp, eulerDerivOp, eulerDerivOp, hsum, mul_add]

private lemma shiftEulerOp_add (α : ℂ) {F G : ℝ → ℂ} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) (hG : DifferentiableAt ℝ G t) :
    shiftEulerOp α (fun u => F u + G u) t = shiftEulerOp α F t + shiftEulerOp α G t := by
  rw [shiftEulerOp, shiftEulerOp, shiftEulerOp, eulerDerivOp_add hF hG]
  ring

private lemma annihilatorChain_add_Ioi (badExps : List ℂ) {a : ℝ} {F G : ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi a)) (hG : ContDiffOn ℝ ∞ G (Set.Ioi a))
    {t : ℝ} (ht : a < t) :
    annihilatorChain badExps (fun u => F u + G u) t =
      annihilatorChain badExps F t + annihilatorChain badExps G t := by
  induction badExps generalizing t with
  | nil => rfl
  | cons α tail ih =>
      dsimp [annihilatorChain]
      have hcongr : ∀ u : ℝ, a < u →
          annihilatorChain tail (fun v => F v + G v) u =
            annihilatorChain tail F u + annihilatorChain tail G u :=
        fun u hu => ih hu
      rw [shiftEulerOp_congr_Ioi α hcongr ht]
      have hdF : DifferentiableAt ℝ (annihilatorChain tail F) t :=
        differentiableAt_of_contDiffOn_Ioi (contDiffOn_annihilatorChain tail hF) ht
      have hdG : DifferentiableAt ℝ (annihilatorChain tail G) t :=
        differentiableAt_of_contDiffOn_Ioi (contDiffOn_annihilatorChain tail hG) ht
      exact shiftEulerOp_add α hdF hdG

private lemma contDiffOn_cpow_Ioi (lam : ℂ) :
    ContDiffOn ℝ ∞ (fun u : ℝ => (u : ℂ) ^ lam) (Set.Ioi 0) := by
  have hlog : ContDiffOn ℝ ∞ Real.log (Set.Ioi 0) :=
    Real.contDiffOn_log.mono fun u hu => Set.mem_compl_singleton_iff.mpr (ne_of_gt hu)
  have hclog : ContDiffOn ℝ ∞ (fun u : ℝ => (Real.log u : ℂ) * lam) (Set.Ioi 0) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hlog).mul contDiffOn_const
  refine hclog.cexp.congr fun u hu => ?_
  have hne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu)
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (le_of_lt hu)]

private lemma evalEulerPoly_monomial (k : ℕ) (c : ℂ) (F : ℝ → ℂ) (t : ℝ) :
    evalEulerPoly (Polynomial.monomial k c) F t = c * iterEulerDerivOp k F t := by
  rw [evalEulerPoly, Polynomial.sum_monomial_index c _ (by simp)]

private lemma evalEulerPoly_add (P Q : Polynomial ℂ) (F : ℝ → ℂ) (t : ℝ) :
    evalEulerPoly (P + Q) F t = evalEulerPoly P F t + evalEulerPoly Q F t := by
  rw [evalEulerPoly, evalEulerPoly, evalEulerPoly]
  exact Polynomial.sum_add_index P Q _ (fun _ => by simp) (fun _ _ _ => add_mul _ _ _)

private lemma evalEulerPoly_sub (P Q : Polynomial ℂ) (F : ℝ → ℂ) (t : ℝ) :
    evalEulerPoly (P - Q) F t = evalEulerPoly P F t - evalEulerPoly Q F t := by
  have hneg : ∀ R : Polynomial ℂ, evalEulerPoly (-R) F t = -evalEulerPoly R F t := by
    intro R
    refine Polynomial.induction_on' R ?_ ?_
    · intro P₁ P₂ h₁ h₂
      rw [neg_add, evalEulerPoly_add, evalEulerPoly_add, h₁, h₂, neg_add]
    · intro k c
      rw [← map_neg, evalEulerPoly_monomial, evalEulerPoly_monomial, neg_mul]
  rw [sub_eq_add_neg, evalEulerPoly_add, hneg, ← sub_eq_add_neg]

private lemma contDiffOn_evalEulerPoly (P : Polynomial ℂ) {a : ℝ} {F : ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi a)) :
    ContDiffOn ℝ ∞ (evalEulerPoly P F) (Set.Ioi a) := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro P₁ P₂ h₁ h₂
    have heq : evalEulerPoly (P₁ + P₂) F = fun u => evalEulerPoly P₁ F u + evalEulerPoly P₂ F u :=
      funext fun u => evalEulerPoly_add P₁ P₂ F u
    rw [heq]
    exact h₁.add h₂
  · intro k c
    have heq : evalEulerPoly (Polynomial.monomial k c) F =
        fun u => c * iterEulerDerivOp k F u :=
      funext fun u => evalEulerPoly_monomial k c F u
    rw [heq]
    exact contDiffOn_const.mul (contDiffOn_iterEulerDerivOp k hF)

private lemma eulerDerivOp_evalEulerPoly (Q : Polynomial ℂ) {a : ℝ} {F : ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi a)) {t : ℝ} (ht : a < t) :
    eulerDerivOp (evalEulerPoly Q F) t = evalEulerPoly (Polynomial.X * Q) F t := by
  refine Polynomial.induction_on' Q ?_ ?_
  · intro Q₁ Q₂ h₁ h₂
    have heq : evalEulerPoly (Q₁ + Q₂) F =
        fun u => evalEulerPoly Q₁ F u + evalEulerPoly Q₂ F u :=
      funext fun u => evalEulerPoly_add Q₁ Q₂ F u
    have hd₁ : DifferentiableAt ℝ (evalEulerPoly Q₁ F) t :=
      differentiableAt_of_contDiffOn_Ioi (contDiffOn_evalEulerPoly Q₁ hF) ht
    have hd₂ : DifferentiableAt ℝ (evalEulerPoly Q₂ F) t :=
      differentiableAt_of_contDiffOn_Ioi (contDiffOn_evalEulerPoly Q₂ hF) ht
    rw [heq, eulerDerivOp_add hd₁ hd₂, h₁, h₂, mul_add, evalEulerPoly_add]
  · intro k c
    have heq : evalEulerPoly (Polynomial.monomial k c) F =
        fun u => c * iterEulerDerivOp k F u :=
      funext fun u => evalEulerPoly_monomial k c F u
    rw [heq, eulerDerivOp_const_mul, Polynomial.X_mul_monomial, evalEulerPoly_monomial]
    rfl

private lemma evalEulerPoly_C_mul (α : ℂ) (Q : Polynomial ℂ) (F : ℝ → ℂ) (t : ℝ) :
    evalEulerPoly (Polynomial.C α * Q) F t = α * evalEulerPoly Q F t := by
  refine Polynomial.induction_on' Q ?_ ?_
  · intro Q₁ Q₂ h₁ h₂
    rw [mul_add, evalEulerPoly_add, evalEulerPoly_add, h₁, h₂, mul_add]
  · intro k c
    rw [Polynomial.C_mul_monomial, evalEulerPoly_monomial, evalEulerPoly_monomial, mul_assoc]

/-! #### Main Eigenfunction and Operator Equivalence Theorems -/

/-- Fundamental Euler eigenfunction identity `θ_t(u ↦ u^λ)(t) = λ * t^λ` on `0 < t`
(`\label{prop:us-pa-euler-cpow}`). -/
theorem eulerDerivOp_cpow (lam : ℂ) {t : ℝ} (ht : 0 < t) :
    eulerDerivOp (fun u : ℝ => (u : ℂ) ^ lam) t = lam * (t : ℂ) ^ lam := by
  by_cases hlam : lam = 0
  · subst hlam
    have hconst : (fun u : ℝ => (u : ℂ) ^ (0 : ℂ)) = fun _ => 1 := by
      ext u
      exact Complex.cpow_zero (u : ℂ)
    rw [eulerDerivOp, hconst]
    simp
  · have ht_ne : t ≠ 0 := ht.ne'
    have htc_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
    have hderiv : deriv (fun u : ℝ => (u : ℂ) ^ lam) t = lam * (t : ℂ) ^ (lam - 1) :=
      (hasDerivAt_ofReal_cpow_const ht_ne hlam).deriv
    rw [eulerDerivOp, hderiv]
    calc
      (t : ℂ) * (lam * (t : ℂ) ^ (lam - 1))
          = lam * ((t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (lam - 1)) := by
            rw [Complex.cpow_one]
            ring
      _ = lam * (t : ℂ) ^ ((1 : ℂ) + (lam - 1)) := by
            rw [← Complex.cpow_add 1 (lam - 1) htc_ne]
      _ = lam * (t : ℂ) ^ lam := by
            congr 2
            ring

/-- Shifted Euler eigenfunction identity `𝒟_α(u ↦ u^λ)(t) = (λ - α) * t^λ` for `0 < t`
(`\label{prop:us-pa-shift-cpow}`). -/
theorem shiftEulerOp_cpow (α lam : ℂ) {t : ℝ} (ht : 0 < t) :
    shiftEulerOp α (fun u : ℝ => (u : ℂ) ^ lam) t = (lam - α) * (t : ℂ) ^ lam := by
  rw [shiftEulerOp, eulerDerivOp_cpow lam ht]
  ring

private lemma iterEulerDerivOp_cpow (k : ℕ) (lam : ℂ) {t : ℝ} (ht : 0 < t) :
    iterEulerDerivOp k (fun u : ℝ => (u : ℂ) ^ lam) t = lam ^ k * (t : ℂ) ^ lam := by
  induction k generalizing t with
  | zero =>
      simp [iterEulerDerivOp]
  | succ m ih =>
      dsimp [iterEulerDerivOp]
      have hcongr : ∀ u : ℝ, 0 < u →
          iterEulerDerivOp m (fun v : ℝ => (v : ℂ) ^ lam) u = lam ^ m * (u : ℂ) ^ lam :=
        fun u hu => ih hu
      rw [eulerDerivOp_congr_Ioi hcongr ht, eulerDerivOp_const_mul, eulerDerivOp_cpow lam ht]
      ring

/-- Spectral mapping theorem for polynomial Euler operators:
`(P(θ_t)(u ↦ u^λ))(t) = P.eval λ * t^λ` for all `0 < t` (`\label{thm:us-pa-poly-cpow}`). -/
theorem evalEulerPoly_cpow (P : Polynomial ℂ) (lam : ℂ) {t : ℝ} (ht : 0 < t) :
    evalEulerPoly P (fun u : ℝ => (u : ℂ) ^ lam) t = P.eval lam * (t : ℂ) ^ lam := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro P₁ P₂ h₁ h₂
    rw [evalEulerPoly_add, h₁, h₂, Polynomial.eval_add, add_mul]
  · intro k c
    rw [evalEulerPoly_monomial, iterEulerDerivOp_cpow k lam ht, Polynomial.eval_monomial]
    ring

/-- On `C^∞((a, ∞), ℂ)`, the factored differential chain `annihilatorChain badExps` agrees
identically with the polynomial Euler operator `evalEulerPoly (annihilatorPoly badExps)`
(`\label{thm:us-pa-chain-eq-poly}`). -/
theorem annihilatorChain_eq_evalEulerPoly (badExps : List ℂ) {a : ℝ} {F : ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi a)) {t : ℝ} (ht : a < t) :
    annihilatorChain badExps F t = evalEulerPoly (annihilatorPoly badExps) F t := by
  induction badExps generalizing t with
  | nil =>
      dsimp [annihilatorChain, annihilatorPoly]
      rw [← Polynomial.C_1, evalEulerPoly_C, one_mul]
  | cons α tail ih =>
      dsimp [annihilatorChain, annihilatorPoly]
      have hcongr : ∀ u : ℝ, a < u →
          annihilatorChain tail F u = evalEulerPoly (annihilatorPoly tail) F u :=
        fun u hu => ih hu
      rw [shiftEulerOp_congr_Ioi α hcongr ht]
      rw [shiftEulerOp, eulerDerivOp_evalEulerPoly (annihilatorPoly tail) hF ht]
      rw [← evalEulerPoly_C_mul α (annihilatorPoly tail) F t]
      rw [← evalEulerPoly_sub, sub_mul]

/-- Ordering independence of factored Euler–Capelli annihilator chains on smooth functions:
permuting `badExps` preserves `annihilatorChain badExps F` on `(a, ∞)`
(`\label{cor:us-pa-chain-perm}`). -/
theorem annihilatorChain_perm {badExps₁ badExps₂ : List ℂ}
    (hperm : badExps₁.Perm badExps₂) {a : ℝ} {F : ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi a)) {t : ℝ} (ht : a < t) :
    annihilatorChain badExps₁ F t = annihilatorChain badExps₂ F t := by
  have hpoly_eq : ∀ L : List ℂ,
      annihilatorPoly L = (L.map fun α => Polynomial.X - Polynomial.C α).prod := by
    intro L
    induction L with
    | nil => rfl
    | cons β rest ihL =>
        dsimp [annihilatorPoly]
        rw [List.map_cons, List.prod_cons, ihL]
  have hp : annihilatorPoly badExps₁ = annihilatorPoly badExps₂ := by
    rw [hpoly_eq badExps₁, hpoly_eq badExps₂]
    exact (hperm.map _).prod_eq
  rw [annihilatorChain_eq_evalEulerPoly badExps₁ hF ht,
    annihilatorChain_eq_evalEulerPoly badExps₂ hF ht, hp]

/-- Iterated polynomial eigenvalue theorem: for any finite list `badExps` of complex exponents
and any `lam : ℂ`, `(𝒟_{badExps}(u ↦ u^λ))(t) = (∏_{α ∈ badExps} (λ - α)) * t^λ` on `0 < t`
(`\label{thm:us-pa-chain-cpow}`). -/
theorem annihilatorChain_cpow (badExps : List ℂ) (lam : ℂ) {t : ℝ} (ht : 0 < t) :
    annihilatorChain badExps (fun u : ℝ => (u : ℂ) ^ lam) t =
      (badExps.map fun α => lam - α).prod * (t : ℂ) ^ lam := by
  rw [annihilatorChain_eq_evalEulerPoly badExps (contDiffOn_cpow_Ioi lam) ht]
  rw [evalEulerPoly_cpow (annihilatorPoly badExps) lam ht, annihilatorPoly_eval]

/-! ### 3. Exact Annihilation of Bad Cusp Asymptotics and Regularized Integrability -/

/-- Exact annihilation of a bad cusp power: if `lam ∈ badExps`, then
`annihilatorChain badExps (fun u => (u : ℂ) ^ lam) t = 0` for all `0 < t`
(`\label{cor:us-pa-kill-single}`). -/
theorem annihilatorChain_cpow_eq_zero {badExps : List ℂ} {lam : ℂ}
    (hmem : lam ∈ badExps) {t : ℝ} (ht : 0 < t) :
    annihilatorChain badExps (fun u : ℝ => (u : ℂ) ^ lam) t = 0 := by
  rw [annihilatorChain_cpow badExps lam ht]
  have hzero_mem : (0 : ℂ) ∈ badExps.map fun α => lam - α := by
    rw [List.mem_map]
    exact ⟨lam, hmem, sub_self lam⟩
  rw [List.prod_eq_zero hzero_mem, zero_mul]

private lemma contDiffOn_cuspSum {ι : Type*} (I : Finset ι) (a : ι → ℂ) (exps : ι → ℂ) :
    ContDiffOn ℝ ∞ (fun u : ℝ => ∑ i ∈ I, a i * (u : ℂ) ^ exps i) (Set.Ioi 0) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact contDiffOn_const
  | @insert j s hj ih =>
      have hheq : (fun u : ℝ => ∑ i ∈ insert j s, a i * (u : ℂ) ^ exps i) =
          fun u : ℝ => a j * (u : ℂ) ^ exps j + ∑ i ∈ s, a i * (u : ℂ) ^ exps i := by
        ext u
        exact Finset.sum_insert hj
      rw [hheq]
      exact (contDiffOn_const.mul (contDiffOn_cpow_Ioi (exps j))).add ih

/-- Exact annihilation of finite linear combinations of bad cusp powers on `0 < t`
(`\label{thm:us-pa-kill-cusp-sum}`). -/
theorem annihilatorChain_cuspSum_eq_zero {ι : Type*} (I : Finset ι) (a : ι → ℂ)
    (exps : ι → ℂ) (badExps : List ℂ) (hbad : ∀ i ∈ I, exps i ∈ badExps)
    {t : ℝ} (ht : 0 < t) :
    annihilatorChain badExps (fun u : ℝ => ∑ i ∈ I, a i * (u : ℂ) ^ exps i) t = 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      have hzero : (fun u : ℝ => ∑ i ∈ (∅ : Finset ι), a i * (u : ℂ) ^ exps i) =
          fun u : ℝ => (0 : ℂ) * (u : ℂ) ^ (0 : ℂ) := by
        ext u
        simp
      rw [hzero, annihilatorChain_const_mul]
      simp
  | @insert j s hj ih =>
      have hheq : (fun u : ℝ => ∑ i ∈ insert j s, a i * (u : ℂ) ^ exps i) =
          fun u : ℝ => a j * (u : ℂ) ^ exps j + ∑ i ∈ s, a i * (u : ℂ) ^ exps i := by
        ext u
        exact Finset.sum_insert hj
      have hc1 : ContDiffOn ℝ ∞ (fun u : ℝ => a j * (u : ℂ) ^ exps j) (Set.Ioi 0) :=
        contDiffOn_const.mul (contDiffOn_cpow_Ioi (exps j))
      have hc2 : ContDiffOn ℝ ∞ (fun u : ℝ => ∑ i ∈ s, a i * (u : ℂ) ^ exps i) (Set.Ioi 0) :=
        contDiffOn_cuspSum s a exps
      rw [hheq, annihilatorChain_add_Ioi badExps hc1 hc2 ht]
      rw [annihilatorChain_const_mul]
      dsimp only
      have hj_bad : exps j ∈ badExps := hbad j (Finset.mem_insert_self j s)
      have hs_bad : ∀ i ∈ s, exps i ∈ badExps :=
        fun i hi => hbad i (Finset.mem_insert_of_mem hi)
      rw [annihilatorChain_cpow_eq_zero hj_bad ht, ih hs_bad, mul_zero, add_zero]

/-- Cusp-isolation identity: for `F(u) = ∑_{i ∈ I} a_i * u^{λ_i} + R(u)` with `λ_i ∈ badExps`
and `R ∈ C^∞((0, ∞), ℂ)`, `annihilatorChain badExps F` equals `annihilatorChain badExps R`
everywhere on `(0, ∞)` (`\label{thm:us-pa-cusp-remainder}`). -/
theorem annihilatorChain_cuspAsymptotic_eq_remainder {ι : Type*} (I : Finset ι) (a : ι → ℂ)
    (exps : ι → ℂ) (badExps : List ℂ) (hbad : ∀ i ∈ I, exps i ∈ badExps)
    {R : ℝ → ℂ} (hR : ContDiffOn ℝ ∞ R (Set.Ioi 0)) {t : ℝ} (ht : 0 < t) :
    annihilatorChain badExps
        (fun u : ℝ => (∑ i ∈ I, a i * (u : ℂ) ^ exps i) + R u) t =
      annihilatorChain badExps R t := by
  rw [annihilatorChain_add_Ioi badExps (contDiffOn_cuspSum I a exps) hR ht]
  rw [annihilatorChain_cuspSum_eq_zero I a exps badExps hbad ht, zero_add]

/-- Regularized cusp integrability and set-integral identity on `Set.Ici t₀` (`t₀ > 0`):
killing the bad cusp sum turns `F = B_cusp + R` into an `IntegrableOn` function whose improper
integral on `[t₀, ∞)` equals that of `annihilatorChain badExps R`
(`\label{thm:us-pa-regularized-integrable}`). -/
theorem integrableOn_Ici_annihilatorChain_cuspAsymptotic {ι : Type*} (I : Finset ι)
    (a : ι → ℂ) (exps : ι → ℂ) (badExps : List ℂ) (hbad : ∀ i ∈ I, exps i ∈ badExps)
    {R : ℝ → ℂ} (hR : ContDiffOn ℝ ∞ R (Set.Ioi 0)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hInt : IntegrableOn (annihilatorChain badExps R) (Set.Ici t₀)) :
    IntegrableOn
        (annihilatorChain badExps
          (fun u : ℝ => (∑ i ∈ I, a i * (u : ℂ) ^ exps i) + R u))
        (Set.Ici t₀) ∧
      (∫ t in Set.Ici t₀,
          annihilatorChain badExps
            (fun u : ℝ => (∑ i ∈ I, a i * (u : ℂ) ^ exps i) + R u) t) =
        ∫ t in Set.Ici t₀, annihilatorChain badExps R t := by
  have heq : Set.EqOn
      (annihilatorChain badExps
        (fun u : ℝ => (∑ i ∈ I, a i * (u : ℂ) ^ exps i) + R u))
      (annihilatorChain badExps R) (Set.Ici t₀) := by
    intro t ht
    have hpos : 0 < t := lt_of_lt_of_le ht₀ ht
    exact annihilatorChain_cuspAsymptotic_eq_remainder I a exps badExps hbad hR hpos
  refine ⟨hInt.congr_fun heq.symm measurableSet_Ici, ?_⟩
  exact setIntegral_congr_fun measurableSet_Ici heq

/-- Divergence-to-integrability transition: for a bad cusp exponent `lam ∈ badExps` with
`-1 ≤ lam.re` and a decaying exponent `μ` with `μ.re < -1`, `u ↦ u^lam + u^μ` is not
`IntegrableOn` `[t₀, ∞)` (`t₀ > 0`), whereas its `annihilatorChain badExps` image is
`IntegrableOn` `[t₀, ∞)` (`\label{thm:us-pa-divergent-to-integrable}`). -/
theorem divergent_cusp_regularized_by_annihilator {lam μ : ℂ} {badExps : List ℂ}
    (hlam_mem : lam ∈ badExps) (hlam_div : -1 ≤ lam.re) (hμ : μ.re < -1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ¬ IntegrableOn (fun u : ℝ => (u : ℂ) ^ lam + (u : ℂ) ^ μ) (Set.Ici t₀) ∧
      IntegrableOn
        (annihilatorChain badExps (fun u : ℝ => (u : ℂ) ^ lam + (u : ℂ) ^ μ))
        (Set.Ici t₀) := by
  have hμ_Ioi : IntegrableOn (fun u : ℝ => (u : ℂ) ^ μ) (Set.Ioi t₀) :=
    integrableOn_Ioi_cpow_of_lt hμ ht₀
  have hμ_Ici : IntegrableOn (fun u : ℝ => (u : ℂ) ^ μ) (Set.Ici t₀) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hμ_Ioi
  refine ⟨?_, ?_⟩
  · intro hsum
    have hsub : IntegrableOn
        (fun u : ℝ => ((u : ℂ) ^ lam + (u : ℂ) ^ μ) - (u : ℂ) ^ μ) (Set.Ici t₀) :=
      hsum.sub hμ_Ici
    have hlam_Ici : IntegrableOn (fun u : ℝ => (u : ℂ) ^ lam) (Set.Ici t₀) := by
      refine hsub.congr_fun ?_ measurableSet_Ici
      intro u _
      ring
    have hlam_Ioi : IntegrableOn (fun u : ℝ => (u : ℂ) ^ lam) (Set.Ioi t₀) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mp hlam_Ici
    have hlt : lam.re < -1 := (integrableOn_Ioi_cpow_iff ht₀).mp hlam_Ioi
    linarith
  · have hR_eq : Set.EqOn
        (annihilatorChain badExps (fun u : ℝ => (u : ℂ) ^ μ))
        (fun u : ℝ => (badExps.map fun α => μ - α).prod * (u : ℂ) ^ μ)
        (Set.Ici t₀) := by
      intro t ht
      exact annihilatorChain_cpow badExps μ (lt_of_lt_of_le ht₀ ht)
    have hR_int : IntegrableOn
        (annihilatorChain badExps (fun u : ℝ => (u : ℂ) ^ μ)) (Set.Ici t₀) :=
      IntegrableOn.congr_fun (hμ_Ici.const_mul _) hR_eq.symm measurableSet_Ici
    have heq_tot : Set.EqOn
        (annihilatorChain badExps (fun u : ℝ => (u : ℂ) ^ lam + (u : ℂ) ^ μ))
        (annihilatorChain badExps (fun u : ℝ => (u : ℂ) ^ μ))
        (Set.Ici t₀) := by
      intro t ht
      have hpos : 0 < t := lt_of_lt_of_le ht₀ ht
      rw [annihilatorChain_add_Ioi badExps (contDiffOn_cpow_Ioi lam) (contDiffOn_cpow_Ioi μ) hpos]
      rw [annihilatorChain_cpow_eq_zero hlam_mem hpos, zero_add]
    exact hR_int.congr_fun heq_tot.symm measurableSet_Ici

/-- Closed-form improper integral on `[t₀, ∞)` (`t₀ > 0`) after annihilating a finite bad cusp
combination from a power-decaying tail `c * u^μ` with `μ.re < -1`
(`\label{cor:us-pa-regularized-cpow-integral}`). -/
theorem integral_Ici_annihilatorChain_cuspAsymptotic_cpow {ι : Type*} (I : Finset ι)
    (a : ι → ℂ) (exps : ι → ℂ) (badExps : List ℂ) (hbad : ∀ i ∈ I, exps i ∈ badExps)
    (c : ℂ) {μ : ℂ} (hμ : μ.re < -1) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (∫ t in Set.Ici t₀,
        annihilatorChain badExps
          (fun u : ℝ => (∑ i ∈ I, a i * (u : ℂ) ^ exps i) + c * (u : ℂ) ^ μ) t) =
      -c * (badExps.map fun α => μ - α).prod * (t₀ : ℂ) ^ (μ + 1) / (μ + 1) := by
  have hR_smooth : ContDiffOn ℝ ∞ (fun u : ℝ => c * (u : ℂ) ^ μ) (Set.Ioi 0) :=
    contDiffOn_const.mul (contDiffOn_cpow_Ioi μ)
  have hR_eq : Set.EqOn
      (annihilatorChain badExps (fun u : ℝ => c * (u : ℂ) ^ μ))
      (fun t : ℝ => (c * (badExps.map fun α => μ - α).prod) * (t : ℂ) ^ μ)
      (Set.Ici t₀) := by
    intro t ht
    rw [annihilatorChain_const_mul]
    dsimp
    rw [annihilatorChain_cpow badExps μ (lt_of_lt_of_le ht₀ ht), mul_assoc]
  have hμ_Ici : IntegrableOn (fun t : ℝ => (t : ℂ) ^ μ) (Set.Ici t₀) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_Ioi_cpow_of_lt hμ ht₀)
  have hR_int : IntegrableOn
      (annihilatorChain badExps (fun u : ℝ => c * (u : ℂ) ^ μ)) (Set.Ici t₀) :=
    IntegrableOn.congr_fun (hμ_Ici.const_mul _) hR_eq.symm measurableSet_Ici
  have hmain := (integrableOn_Ici_annihilatorChain_cuspAsymptotic
    I a exps badExps hbad hR_smooth ht₀ hR_int).2
  rw [hmain, setIntegral_congr_fun measurableSet_Ici hR_eq]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_Ici_eq_integral_Ioi]
  rw [integral_Ioi_cpow_of_lt hμ ht₀]
  ring

/-! ### 4. Kudla–Rallis Scalar Multiplier Polynomial, Witnesses, and Resonance Sharpness -/

/-- Kudla–Rallis scalar multiplier `c_{B, n}(s) = ∏_{α ∈ B} (s + n / 2 - α)` acting on the
degenerate principal series `I_n(s, χ_V)` (`\label{def:us-pa-kr-scalar-poly}`). -/
def kudlaRallisPoly (badExps : List ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  (badExps.map fun α => siegelModulusExp n s - α).prod

/-- Polynomial avatar `C_{B, n}(X) = P_B(X + C (n / 2)) ∈ ℂ[X]` of the Kudla–Rallis scalar
multiplier (`\label{def:us-pa-kr-polynomial}`). -/
def kudlaRallisPolynomial (badExps : List ℂ) (n : ℕ) : Polynomial ℂ :=
  (annihilatorPoly badExps).comp (Polynomial.X + Polynomial.C ((n : ℂ) / 2))

/-- Evaluating `kudlaRallisPolynomial badExps n` at `s` recovers `kudlaRallisPoly badExps n s`
(`\label{lem:us-pa-kr-poly-eval}`). -/
@[simp] theorem kudlaRallisPolynomial_eval (badExps : List ℂ) (n : ℕ) (s : ℂ) :
    (kudlaRallisPolynomial badExps n).eval s = kudlaRallisPoly badExps n s := by
  simp [kudlaRallisPolynomial, kudlaRallisPoly, siegelModulusExp]

/-- Empty bad-exponent list gives unit Kudla–Rallis multiplier `c_{[], n}(s) = 1`
(`\label{lem:us-pa-kr-poly-nil}`). -/
@[simp] theorem kudlaRallisPoly_nil (n : ℕ) (s : ℂ) : kudlaRallisPoly [] n s = 1 := rfl

/-- Multiplicativity `c_{B₁ ++ B₂, n}(s) = c_{B₁, n}(s) * c_{B₂, n}(s)` under list concatenation
(`\label{lem:us-pa-kr-poly-append}`). -/
@[simp] theorem kudlaRallisPoly_append (badExps₁ badExps₂ : List ℂ) (n : ℕ) (s : ℂ) :
    kudlaRallisPoly (badExps₁ ++ badExps₂) n s =
      kudlaRallisPoly badExps₁ n s * kudlaRallisPoly badExps₂ n s := by
  simp [kudlaRallisPoly]

/-- Degenerate principal series eigenvalue theorem: `annihilatorChain badExps` acts on
`principalPowerSection s n` on `0 < t` by the scalar `kudlaRallisPoly badExps n s`
(`\label{thm:us-pa-kr-eigenvalue}`). -/
theorem annihilatorChain_principalPowerSection (badExps : List ℂ) (s : ℂ) (n : ℕ)
    {t : ℝ} (ht : 0 < t) :
    annihilatorChain badExps (principalPowerSection s n) t =
      kudlaRallisPoly badExps n s * principalPowerSection s n t := by
  exact annihilatorChain_cpow badExps (siegelModulusExp n s) ht

/-- Exact zero-locus characterization of `kudlaRallisPoly`:
`c_{B, n}(s) = 0 ↔ ∃ α ∈ B, s + n / 2 = α` (`\label{thm:us-pa-kr-zero-set}`). -/
theorem kudlaRallisPoly_eq_zero_iff (badExps : List ℂ) (n : ℕ) (s : ℂ) :
    kudlaRallisPoly badExps n s = 0 ↔ ∃ α ∈ badExps, s + (n : ℂ) / 2 = α := by
  rw [kudlaRallisPoly, List.prod_eq_zero_iff, List.mem_map]
  constructor
  · rintro ⟨α, hmem, hsub⟩
    exact ⟨α, hmem, sub_eq_zero.mp hsub⟩
  · rintro ⟨α, hmem, heq⟩
    exact ⟨α, hmem, sub_eq_zero.mpr heq⟩

/-- Nonvanishing of `kudlaRallisPoly` outside the critical exponent set `siegelModulusExp n s ∈ B`
(`\label{cor:us-pa-kr-nonvanishing}`). -/
theorem kudlaRallisPoly_ne_zero (badExps : List ℂ) (n : ℕ) {s : ℂ}
    (hs : siegelModulusExp n s ∉ badExps) :
    kudlaRallisPoly badExps n s ≠ 0 := by
  intro hzero
  obtain ⟨α, hmem, heq⟩ := (kudlaRallisPoly_eq_zero_iff badExps n s).mp hzero
  apply hs
  rw [siegelModulusExp, heq]
  exact hmem

/-- Meromorphic division identity: when `siegelModulusExp n s ∉ badExps`, dividing by
`kudlaRallisPoly badExps n s` recovers `principalPowerSection s n t` for `0 < t`
(`\label{cor:us-pa-normalized-section}`). -/
theorem normalized_annihilator_principalPowerSection (badExps : List ℂ) (n : ℕ) {s : ℂ}
    (hs : siegelModulusExp n s ∉ badExps) {t : ℝ} (ht : 0 < t) :
    (kudlaRallisPoly badExps n s)⁻¹ *
        annihilatorChain badExps (principalPowerSection s n) t =
      principalPowerSection s n t := by
  rw [annihilatorChain_principalPowerSection badExps s n ht]
  rw [← mul_assoc, inv_mul_cancel₀ (kudlaRallisPoly_ne_zero badExps n hs), one_mul]

/-- Simple-resonance formal derivative nonvanishing: if `B = ν_n(s₀) :: B'` with `ν_n(s₀) ∉ B'`,
then `C_{B, n}(s₀) = 0` while `(C_{B, n})'(s₀) = c_{B', n}(s₀) ≠ 0`, enabling first-order
Laurent division (`\label{thm:us-pa-simple-resonance-deriv}`). -/
theorem kudlaRallisPolynomial_derivative_at_simple_resonance (tailExps : List ℂ) (n : ℕ)
    {s₀ : ℂ} (hsimple : siegelModulusExp n s₀ ∉ tailExps) :
    let B := siegelModulusExp n s₀ :: tailExps
    (kudlaRallisPolynomial B n).eval s₀ = 0 ∧
      (Polynomial.derivative (kudlaRallisPolynomial B n)).eval s₀ =
        kudlaRallisPoly tailExps n s₀ ∧
      (Polynomial.derivative (kudlaRallisPolynomial B n)).eval s₀ ≠ 0 := by
  dsimp only
  have hfac : kudlaRallisPolynomial (siegelModulusExp n s₀ :: tailExps) n =
      (Polynomial.X - Polynomial.C s₀) * kudlaRallisPolynomial tailExps n := by
    rw [kudlaRallisPolynomial, annihilatorPoly, Polynomial.mul_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, ← kudlaRallisPolynomial]
    congr 1
    dsimp [siegelModulusExp]
    rw [map_add, add_sub_add_right_eq_sub]
  have hval : (kudlaRallisPolynomial (siegelModulusExp n s₀ :: tailExps) n).eval s₀ = 0 := by
    rw [hfac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul]
  have hder : (Polynomial.derivative
        (kudlaRallisPolynomial (siegelModulusExp n s₀ :: tailExps) n)).eval s₀ =
      kudlaRallisPoly tailExps n s₀ := by
    rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero, kudlaRallisPolynomial_eval]
  refine ⟨hval, hder, ?_⟩
  rw [hder]
  exact kudlaRallisPoly_ne_zero tailExps n hsimple

/-- Concrete non-resonant first-term witness on `U(1, 1)` at rank `m = 2, n = 1` killing the
constant cusp exponent `B = [0]` at `s₀(2, 1) = 1 / 2`, where `c_{[0], 1}(1 / 2) = 1 ≠ 0`
(`\label{prop:us-pa-witness-u11-m2}`). -/
theorem unitary_u11_m2_constant_term_witness :
    weilPoint 2 1 = 1 / 2 ∧
      siegelModulusExp 1 (weilPoint 2 1) = 1 ∧
      kudlaRallisPoly [0] 1 (weilPoint 2 1) = 1 ∧
      kudlaRallisPoly [0] 1 (weilPoint 2 1) ≠ 0 ∧
      (kudlaRallisPolynomial [0] 1).eval (1 / 2) = 1 ∧
      ∀ t : ℝ, 0 < t →
        annihilatorChain [0] (fun _ => (1 : ℂ)) t = 0 ∧
          annihilatorChain [0] (principalPowerSection (1 / 2) 1) t =
            principalPowerSection (1 / 2) 1 t := by
  have hw : weilPoint 2 1 = 1 / 2 := by
    norm_num [weilPoint]
  have hm : siegelModulusExp 1 (weilPoint 2 1) = 1 := by
    norm_num [siegelModulusExp_weilPoint]
  have hc : kudlaRallisPoly [0] 1 (weilPoint 2 1) = 1 := by
    simp [kudlaRallisPoly, hm]
  refine ⟨hw, hm, hc, ?_, ?_, ?_⟩
  · rw [hc]
    exact one_ne_zero
  · rw [kudlaRallisPolynomial_eval, ← hw, hc]
  · intro t ht
    refine ⟨?_, ?_⟩
    · have hone : (fun _ : ℝ => (1 : ℂ)) = fun u : ℝ => (u : ℂ) ^ (0 : ℂ) := by
        ext u
        exact (Complex.cpow_zero (u : ℂ)).symm
      rw [hone]
      exact annihilatorChain_cpow_eq_zero (List.mem_singleton.mpr rfl) ht
    · rw [annihilatorChain_principalPowerSection [0] (1 / 2) 1 ht, ← hw, hc, one_mul]

/-- Concrete central critical witness on `U(2, 2)` at rank `m = 2, n = 2` (`s₀(2, 2) = 0`)
killing `B = [0]` with `c_{[0], 2}(0) = 1` (`\label{prop:us-pa-witness-u22-m2}`). -/
theorem unitary_u22_m2_central_witness :
    weilPoint 2 2 = 0 ∧
      siegelModulusExp 2 (weilPoint 2 2) = 1 ∧
      kudlaRallisPoly [0] 2 0 = 1 ∧
      (kudlaRallisPolynomial [0] 2).eval 0 = 1 ∧
      (annihilatorPoly [0]).eval 1 = 1 ∧
      ∀ t : ℝ, 0 < t →
        evalEulerPoly (annihilatorPoly [0]) (principalPowerSection 0 2) t = (t : ℂ) := by
  have hm : siegelModulusExp 2 0 = 1 := by
    dsimp [siegelModulusExp]
    norm_num
  refine ⟨weilPoint_self 2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [weilPoint_self, hm]
  · simp [kudlaRallisPoly, hm]
  · simp [kudlaRallisPoly, hm]
  · simp
  · intro t ht
    have hsec : principalPowerSection 0 2 = fun u : ℝ => (u : ℂ) ^ (1 : ℂ) := by
      ext u
      rw [principalPowerSection, hm]
    rw [hsec, evalEulerPoly_cpow (annihilatorPoly [0]) 1 ht]
    simp

/-- Concrete two-step annihilator witness on `U(2, 2)` at rank `m = 4, n = 2` with
`B = [0, 1]`, killing `1 + u` and multiplying `Φ_{1, 2}` by `2`
(`\label{prop:us-pa-witness-u22-m4}`). -/
theorem unitary_u22_m4_two_step_witness :
    weilPoint 4 2 = 1 ∧
      siegelModulusExp 2 (weilPoint 4 2) = 2 ∧
      (annihilatorPoly [0, 1]).eval 2 = 2 ∧
      kudlaRallisPoly [0, 1] 2 (weilPoint 4 2) = 2 ∧
      ∀ t : ℝ, 0 < t →
        annihilatorChain [0, 1] (fun u : ℝ => 1 + (u : ℂ)) t = 0 ∧
          annihilatorChain [0, 1] (principalPowerSection 1 2) t =
            2 * principalPowerSection 1 2 t := by
  have hw : weilPoint 4 2 = 1 := by norm_num [weilPoint]
  have hm : siegelModulusExp 2 (weilPoint 4 2) = 2 := by norm_num [siegelModulusExp_weilPoint]
  have hkr : kudlaRallisPoly [0, 1] 2 (weilPoint 4 2) = 2 := by norm_num [kudlaRallisPoly, hm]
  refine ⟨hw, hm, ?_, hkr, ?_⟩
  · norm_num [annihilatorPoly]
  · intro t ht
    refine ⟨?_, ?_⟩
    · have hlin : (fun u : ℝ => 1 + (u : ℂ)) =
          fun u : ℝ => (u : ℂ) ^ (0 : ℂ) + (u : ℂ) ^ (1 : ℂ) := by
        ext u
        rw [Complex.cpow_zero, Complex.cpow_one]
      rw [hlin]
      rw [annihilatorChain_add_Ioi [0, 1] (contDiffOn_cpow_Ioi 0) (contDiffOn_cpow_Ioi 1) ht]
      have h0 : (0 : ℂ) ∈ ([0, 1] : List ℂ) := by simp
      have h1 : (1 : ℂ) ∈ ([0, 1] : List ℂ) := by simp
      rw [annihilatorChain_cpow_eq_zero h0 ht, annihilatorChain_cpow_eq_zero h1 ht, add_zero]
    · have hkr1 : kudlaRallisPoly [0, 1] 2 1 = 2 := hw ▸ hkr
      rw [annihilatorChain_principalPowerSection [0, 1] 1 2 ht, hkr1]

/-- Concrete numerical witness for `eulerDerivOp`, `shiftEulerOp`, `iterEulerDerivOp`, and
`evalEulerPoly` on the cubic power `g₃(u) = (u : ℂ) ^ 3` at `t = 2`
(`\label{prop:us-pa-witness-cubic-ops}`). -/
theorem euler_operators_cubic_witness :
    eulerDerivOp (fun u : ℝ => (u : ℂ) ^ (3 : ℂ)) 2 = 24 ∧
      shiftEulerOp 1 (fun u : ℝ => (u : ℂ) ^ (3 : ℂ)) 2 = 16 ∧
      iterEulerDerivOp 2 (fun u : ℝ => (u : ℂ) ^ (3 : ℂ)) 2 = 72 ∧
      evalEulerPoly (Polynomial.X ^ 2 - 1) (fun u : ℝ => (u : ℂ) ^ (3 : ℂ)) 2 = 64 := by
  have ht : (0 : ℝ) < 2 := by norm_num
  have hpow : ((2 : ℝ) : ℂ) ^ (3 : ℂ) = 8 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eulerDerivOp_cpow 3 ht, hpow]
    norm_num
  · rw [shiftEulerOp_cpow 1 3 ht, hpow]
    norm_num
  · rw [iterEulerDerivOp_cpow 2 3 ht, hpow]
    norm_num
  · rw [evalEulerPoly_cpow (Polynomial.X ^ 2 - 1) 3 ht, hpow]
    simp
    norm_num

/-- Second-term range resonance vanishing: whenever the Weil exponent `(m : ℂ) / 2` belongs to
`badExps`, `kudlaRallisPoly badExps n (weilPoint m n) = 0` and `annihilatorChain badExps`
annihilates `principalPowerSection (weilPoint m n) n` on `(0, ∞)`
(`\label{thm:us-pa-resonance-vanishing}`). -/
theorem kudlaRallisPoly_weilPoint_eq_zero_of_resonance {badExps : List ℂ} {m n : ℕ}
    (hres : ((m : ℂ) / 2) ∈ badExps) :
    kudlaRallisPoly badExps n (weilPoint m n) = 0 ∧
      ∀ t : ℝ, 0 < t →
        annihilatorChain badExps (principalPowerSection (weilPoint m n) n) t = 0 := by
  have hzero : kudlaRallisPoly badExps n (weilPoint m n) = 0 := by
    rw [kudlaRallisPoly_eq_zero_iff]
    refine ⟨(m : ℂ) / 2, hres, ?_⟩
    have hm := siegelModulusExp_weilPoint m n
    rwa [siegelModulusExp] at hm
  refine ⟨hzero, ?_⟩
  intro t ht
  rw [annihilatorChain_principalPowerSection badExps (weilPoint m n) n ht, hzero, zero_mul]

/-- Resonance sharpness on `U(1, 1)`: resonant bad exponent lists `[0]` (`m = 0`) and
`[0, 1 / 2]` (`m = 1`) force `c(s₀) = 0`, obstructing any scalar inverse to `𝒟_B` at `t = 1`
(`\label{prop:us-pa-resonance-sharpness}`). -/
theorem unitary_u11_resonance_sharpness :
    siegelModulusExp 1 (weilPoint 0 1) = 0 ∧
      kudlaRallisPoly [0] 1 (weilPoint 0 1) = 0 ∧
      siegelModulusExp 1 (weilPoint 1 1) = 1 / 2 ∧
      kudlaRallisPoly [0, 1 / 2] 1 (weilPoint 1 1) = 0 ∧
      ∀ γ : ℂ,
        γ * annihilatorChain [0, 1 / 2] (principalPowerSection (weilPoint 1 1) 1) 1 ≠
          principalPowerSection (weilPoint 1 1) 1 1 := by
  have hm0 : siegelModulusExp 1 (weilPoint 0 1) = 0 := by
    rw [siegelModulusExp_weilPoint]
    norm_num
  have hm1 : siegelModulusExp 1 (weilPoint 1 1) = 1 / 2 := by
    rw [siegelModulusExp_weilPoint]
    norm_num
  have hres0 : (((0 : ℕ) : ℂ) / 2) ∈ ([0] : List ℂ) := by simp
  have hres1 : (((1 : ℕ) : ℂ) / 2) ∈ ([0, 1 / 2] : List ℂ) := by simp
  have hv0 := (kudlaRallisPoly_weilPoint_eq_zero_of_resonance (n := 1) hres0).1
  have hv1 := kudlaRallisPoly_weilPoint_eq_zero_of_resonance (n := 1) hres1
  refine ⟨hm0, hv0, hm1, hv1.1, ?_⟩
  intro γ hγ
  have hkill : annihilatorChain [0, 1 / 2] (principalPowerSection (weilPoint 1 1) 1) 1 = 0 :=
    hv1.2 1 zero_lt_one
  rw [hkill, mul_zero, principalPowerSection_one] at hγ
  exact zero_ne_one hγ

end UnitaryShimura.PrincipalAnnihilator
