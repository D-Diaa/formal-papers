module

public import PaperLib.Probability.Ergodic.KingmanSubadditive

/-!
# Invertible Linear Operator Cocycles and Top Lyapunov Exponents

This module develops invertible continuous linear operator cocycles over dynamical systems,
subadditivity and two-sided Birkhoff domination of their log-norm sequences, strong and
almost-everywhere strong measurability of iterated operator compositions, the Furstenberg--Kesten
top Lyapunov exponent theorem (both subadditive expectation asymptotics and Kingman pointwise and
$L^1$ convergence with ergodic constant collapse), scalar homothety reductions, and concrete
positive and negative top Lyapunov exponent witnesses:

- Recursive forward cocycles of continuous linear automorphisms (`MeasureTheory.linearEquivCocycle`)
  and continuous linear endomorphisms (`MeasureTheory.operatorCocycle`) over an arbitrary self-map
  $T : \Omega \to \Omega$ on a seminormed space $V$ over a nontrivially normed field $\mathbb{K}$,
  with composition cocycle laws
  $A^{(m+n)}(\omega) = A^{(n)}(T^m \omega) \circ A^{(m)}(\omega)$ and inverse telescoping
  $(A^{(n+1)}(\omega))^{-1} = (A^{(n)}(\omega))^{-1} \circ A(T^n \omega)^{-1}$.
- Operator-norm strict positivity $\|A^{(n)}(\omega)\| > 0$ on nontrivial normed spaces, guarded
  log-norm cocycles (`MeasureTheory.logOperatorCocycle`), pointwise subadditivity
  $F_{m+n}(\omega) \le F_m(\omega) + F_n(T^m \omega)$, and two-sided Birkhoff sum bounds
  $-S_n(\log \|A^{-1}\|)(\omega) \le F_n(\omega) \le S_n(\log \|A\|)(\omega)$.
- Strong measurability and $\mu$-almost-everywhere strong measurability of forward and inverse
  operator cocycles, together with the Furstenberg--Kesten theorem: under a $\mu$-preserving map
  $T$ and $L^1(\mu)$ integrability of $\log \|A\|$ and $\log \|A^{-1}\|$,
  `MeasureTheory.logOperatorCocycle` is an integrable subadditive cocycle bounded below by
  $-\int \log \|A^{-1}\| \, d\mu$, and on finite measure spaces
  $\frac{1}{n} \log \|A^{(n)}(\omega)\|$ converges $\mu$-a.e. and in $L^1(\mu)$ to the
  $\mathcal{I}_T$-measurable integrable top Lyapunov exponent (`MeasureTheory.topLyapunovExponent`,
  `MeasureTheory.MeasurePreserving.exists_topLyapunovExponent`), collapsing $\mu$-almost everywhere
  to `MeasureTheory.subadditiveConstant` under ergodicity on probability spaces.
- Exact Birkhoff reduction for scalar unit cocycles (`MeasureTheory.logOperatorCocycle_smulLeft`)
  and concrete expanding and contracting witnesses on `(Bool, uniformBoolMeasure)` under the
  ergodic flip `Bool.not` with exact asymptotic and almost-everywhere top Lyapunov exponents
  $(\log 2 + \log 3) / 2 > 0$ and $-(\log 2 + \log 3) / 2 < 0$.

## Main declarations

- `MeasureTheory.linearEquivCocycle`: iterated continuous linear equivalence cocycle
  $A^{(n)}(\omega) \in V \simeq_L[\mathbb{K}] V$.
- `MeasureTheory.operatorCocycle`: iterated continuous linear operator cocycle
  $A^{(n)}(\omega) \in V \to_L[\mathbb{K}] V$.
- `MeasureTheory.logOperatorCocycle`: log-norm sequence
  $F_n(\omega) := \log \|A^{(n)}(\omega)\|$.
- `MeasureTheory.topLyapunovExponent`: canonical $\mathcal{I}_T$-measurable top Lyapunov exponent
  $\lambda_1(\omega) = \lim_{n \to \infty} \frac{1}{n} \log \|A^{(n)}(\omega)\|$.
- `MeasureTheory.norm_operatorCocycle_pos`: strict positivity $\|A^{(n)}(\omega)\| > 0$ for all
  $n \in \mathbb{N}$ and $\omega \in \Omega$ when $V$ is nontrivial.
- `MeasureTheory.MeasurePreserving.isSubadditiveCocycle_logOperatorCocycle`:
  `logOperatorCocycle T A` is a subadditive cocycle over $T$ with respect to $\mu$.
- `MeasureTheory.MeasurePreserving.neg_integral_log_symm_le_integral_logOperatorCocycle_div`,
  `MeasureTheory.MeasurePreserving.bddBelow_integral_logOperatorCocycle_div`: normalized
  log-norm expectation lower bound and bounded-belowness on `Set.Ici 1`.
- `MeasureTheory.MeasurePreserving.exists_topLyapunovExponent`,
  `MeasureTheory.ae_tendsto_logOperatorCocycle_div_topLyapunovExponent`,
  `MeasureTheory.tendsto_integral_abs_logOperatorCocycle_div_sub_topLyapunovExponent`,
  `MeasureTheory.integral_topLyapunovExponent`: Furstenberg--Kesten pointwise and $L^1$ convergence
  to the top Lyapunov exponent on finite measure spaces.
- `Ergodic.topLyapunovExponent_ae_eq_subadditiveConstant`,
  `Ergodic.ae_tendsto_logOperatorCocycle_div_subadditiveConstant`,
  `Ergodic.tendsto_integral_abs_logOperatorCocycle_div_sub_subadditiveConstant`: ergodic collapse of
  the top Lyapunov exponent to `subadditiveConstant (logOperatorCocycle T A) μ`.
- `MeasureTheory.expandingBoolLinearEquiv`, `MeasureTheory.contractingBoolLinearEquiv`,
  `MeasureTheory.ae_tendsto_expandingBoolLinearEquiv_div`,
  `MeasureTheory.exists_nontrivial_pos_and_neg_lyapunovExponent`: concrete ergodic witnesses with
  strictly positive and strictly negative top Lyapunov exponents.
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Invertible continuous linear operator cocycles -/

section OperatorCocycleAlgebra

variable {Ω 𝕜 V : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Forward dynamical cocycle of continuous `𝕜`-linear automorphisms of `V` over `T : Ω → Ω`,
defined recursively by `A^{(0)}(ω) = id_V` and `A^{(n+1)}(ω) = A(T^n ω) ∘ A^{(n)}(ω)` via
`ContinuousLinearEquiv.trans`. -/
def linearEquivCocycle (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) : ℕ → Ω → V ≃L[𝕜] V
  | 0, _ => ContinuousLinearEquiv.refl 𝕜 V
  | n + 1, ω => (linearEquivCocycle T A n ω).trans (A (T^[n] ω))

/-- Definitional recursion expansion of `linearEquivCocycle`. -/
lemma linearEquivCocycle_def (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) :
    linearEquivCocycle T A n =
      Nat.rec (motive := fun _ ↦ Ω → V ≃L[𝕜] V) (fun _ ↦ ContinuousLinearEquiv.refl 𝕜 V)
        (fun k ih ω ↦ (ih ω).trans (A (T^[k] ω))) n := by
  induction n with
  | zero => rfl
  | succ k ih => exact funext fun ω ↦ congrArg (·.trans (A (T^[k] ω))) (congrFun ih ω)

/-- At horizon `0`, `linearEquivCocycle T A 0 ω` is the identity equivalence on `V`. -/
@[simp, grind =]
lemma linearEquivCocycle_zero (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (ω : Ω) :
    linearEquivCocycle T A 0 ω = ContinuousLinearEquiv.refl 𝕜 V := rfl

/-- One-step recursion `linearEquivCocycle T A (n + 1) ω = (linearEquivCocycle T A n ω).trans
(A (T^[n] ω))`, corresponding to `(A (T^[n] ω)) ∘ (linearEquivCocycle T A n ω)`. -/
@[simp, grind =]
lemma linearEquivCocycle_succ (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) (ω : Ω) :
    linearEquivCocycle T A (n + 1) ω = (linearEquivCocycle T A n ω).trans (A (T^[n] ω)) := rfl

/-- At horizon `1`, `linearEquivCocycle T A 1 ω = A ω`. -/
@[grind =]
lemma linearEquivCocycle_one (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (ω : Ω) :
    linearEquivCocycle T A 1 ω = A ω := by ext; rfl

/-- Multiplicative cocycle law for `linearEquivCocycle`: following `m` steps from `ω` and then `n`
steps from `T^[m] ω` agrees with `m + n` steps from `ω`. -/
theorem linearEquivCocycle_add (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (m n : ℕ) (ω : Ω) :
    linearEquivCocycle T A (m + n) ω =
      (linearEquivCocycle T A m ω).trans (linearEquivCocycle T A n (T^[m] ω)) := by
  induction n with
  | zero => ext; rfl
  | succ k ih =>
    rw [← add_assoc, linearEquivCocycle_succ, linearEquivCocycle_succ, ih,
      add_comm m k, Function.iterate_add_apply]; rfl

/-- Initial-step decomposition `linearEquivCocycle T A (n + 1) ω =
(A ω).trans (linearEquivCocycle T A n (T ω))`. -/
theorem linearEquivCocycle_succ_right (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) (ω : Ω) :
    linearEquivCocycle T A (n + 1) ω =
      (A ω).trans (linearEquivCocycle T A n (T ω)) := by
  simpa only [add_comm 1 n, linearEquivCocycle_one, Function.iterate_one] using
    linearEquivCocycle_add T A 1 n ω

/-- The cocycle generated by the constant identity equivalence is identically the identity. -/
@[simp, grind =]
theorem linearEquivCocycle_refl (T : Ω → Ω) (n : ℕ) (ω : Ω) :
    linearEquivCocycle T (fun _ ↦ ContinuousLinearEquiv.refl 𝕜 V) n ω =
      ContinuousLinearEquiv.refl 𝕜 V := by
  induction n with
  | zero => rfl
  | succ k ih => ext; simp [ih]

/-- Forward continuous linear operator cocycle $A^{(n)}(\omega) \in V \to_L[\mathbb{K}] V$ obtained
by coercing `linearEquivCocycle T A n ω` into the normed space of continuous `𝕜`-linear
endomorphisms of `V`. -/
def operatorCocycle (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) (ω : Ω) : V →L[𝕜] V :=
  (linearEquivCocycle T A n ω : V →L[𝕜] V)

/-- Definitional expansion of `operatorCocycle` as the coercion of `linearEquivCocycle`. -/
lemma operatorCocycle_def (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) (ω : Ω) :
    operatorCocycle T A n ω = (linearEquivCocycle T A n ω : V →L[𝕜] V) := rfl

/-- Pointwise evaluation of `operatorCocycle` agrees with `linearEquivCocycle`. -/
@[simp, grind =]
lemma operatorCocycle_apply (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) (ω : Ω) (v : V) :
    operatorCocycle T A n ω v = linearEquivCocycle T A n ω v := rfl

/-- At horizon `0`, `operatorCocycle T A 0 ω` is `ContinuousLinearMap.id 𝕜 V`. -/
@[simp, grind =]
lemma operatorCocycle_zero (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (ω : Ω) :
    operatorCocycle T A 0 ω = ContinuousLinearMap.id 𝕜 V := rfl

/-- One-step recursion $A^{(n+1)}(\omega) = A(T^n \omega) \circ A^{(n)}(\omega)$ in `V →L[𝕜] V`. -/
@[simp, grind =]
lemma operatorCocycle_succ (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) (ω : Ω) :
    operatorCocycle T A (n + 1) ω =
      (A (T^[n] ω) : V →L[𝕜] V).comp (operatorCocycle T A n ω) :=
  rfl

/-- At horizon `1`, `operatorCocycle T A 1 ω` is `(A ω : V →L[𝕜] V)`. -/
@[grind =]
lemma operatorCocycle_one (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (ω : Ω) :
    operatorCocycle T A 1 ω = (A ω : V →L[𝕜] V) := by ext; rfl

/-- **Operator cocycle identity**: $A^{(m+n)}(\omega) = A^{(n)}(T^m \omega) \circ A^{(m)}(\omega)$
in `V →L[𝕜] V`. -/
theorem operatorCocycle_add (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (m n : ℕ) (ω : Ω) :
    operatorCocycle T A (m + n) ω =
      (operatorCocycle T A n (T^[m] ω)).comp (operatorCocycle T A m ω) := by
  rw [operatorCocycle_def, linearEquivCocycle_add, ← ContinuousLinearEquiv.comp_coe]
  rfl

/-- Initial-step factorization $A^{(n+1)}(\omega) = A^{(n)}(T \omega) \circ A(\omega)$. -/
theorem operatorCocycle_succ_right (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) (ω : Ω) :
    operatorCocycle T A (n + 1) ω =
      (operatorCocycle T A n (T ω)).comp (A ω : V →L[𝕜] V) := by
  simpa only [add_comm 1 n, operatorCocycle_one, Function.iterate_one] using
    operatorCocycle_add T A 1 n ω

/-- The operator cocycle of the constant identity equivalence is identically `id`. -/
@[simp, grind =]
theorem operatorCocycle_refl (T : Ω → Ω) (n : ℕ) (ω : Ω) :
    operatorCocycle T (fun _ ↦ ContinuousLinearEquiv.refl 𝕜 V) n ω =
      ContinuousLinearMap.id 𝕜 V := by
  rw [operatorCocycle_def, linearEquivCocycle_refl]
  rfl

/-- Left-inverse identity $(A^{(n)}(\omega))^{-1} \circ A^{(n)}(\omega) = \mathrm{id}_V$. -/
theorem symm_comp_operatorCocycle (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) (ω : Ω) :
    ((linearEquivCocycle T A n ω).symm : V →L[𝕜] V).comp (operatorCocycle T A n ω) =
      ContinuousLinearMap.id 𝕜 V :=
  (linearEquivCocycle T A n ω).coe_symm_comp_coe

/-- Right-inverse identity $A^{(n)}(\omega) \circ (A^{(n)}(\omega))^{-1} = \mathrm{id}_V$. -/
theorem operatorCocycle_comp_symm (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) (ω : Ω) :
    (operatorCocycle T A n ω).comp ((linearEquivCocycle T A n ω).symm : V →L[𝕜] V) =
      ContinuousLinearMap.id 𝕜 V :=
  (linearEquivCocycle T A n ω).coe_comp_coe_symm

/-- Reverse-order step recursion for the inverse operator cocycle:
$(A^{(n+1)}(\omega))^{-1} = (A^{(n)}(\omega))^{-1} \circ A(T^n \omega)^{-1}$. -/
theorem symm_linearEquivCocycle_succ (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) (ω : Ω) :
    ((linearEquivCocycle T A (n + 1) ω).symm : V →L[𝕜] V) =
      ((linearEquivCocycle T A n ω).symm : V →L[𝕜] V).comp ((A (T^[n] ω)).symm : V →L[𝕜] V) := by
  ext
  simp

/-- Submultiplicativity of the operator norm along `operatorCocycle`:
$\|A^{(m+n)}(\omega)\| \le \|A^{(m)}(\omega)\| \cdot \|A^{(n)}(T^m \omega)\|$. -/
theorem norm_operatorCocycle_add_le (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (m n : ℕ) (ω : Ω) :
    ‖operatorCocycle T A (m + n) ω‖ ≤
      ‖operatorCocycle T A m ω‖ * ‖operatorCocycle T A n (T^[m] ω)‖ := by
  rw [operatorCocycle_add, mul_comm]
  exact (operatorCocycle T A n (T^[m] ω)).opNorm_comp_le (operatorCocycle T A m ω)

/-- Submultiplicativity of the operator norm along the inverse cocycle:
$\|(A^{(m+n)}(\omega))^{-1}\| \le
\|(A^{(m)}(\omega))^{-1}\| \cdot \|(A^{(n)}(T^m \omega))^{-1}\|$. -/
theorem norm_symm_linearEquivCocycle_add_le (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (m n : ℕ) (ω : Ω) :
    ‖((linearEquivCocycle T A (m + n) ω).symm : V →L[𝕜] V)‖ ≤
      ‖((linearEquivCocycle T A m ω).symm : V →L[𝕜] V)‖ *
        ‖((linearEquivCocycle T A n (T^[m] ω)).symm : V →L[𝕜] V)‖ := by
  have hsymm :
      ((linearEquivCocycle T A (m + n) ω).symm : V →L[𝕜] V) =
        ((linearEquivCocycle T A m ω).symm : V →L[𝕜] V).comp
          ((linearEquivCocycle T A n (T^[m] ω)).symm : V →L[𝕜] V) := by
    ext
    simp [linearEquivCocycle_add]
  rw [hsymm]
  exact ((linearEquivCocycle T A m ω).symm : V →L[𝕜] V).opNorm_comp_le _

/-- Scalar homothety reduction for `operatorCocycle`: when `A ω` scales `V` by a unit `u ω : 𝕜ˣ`,
`operatorCocycle T A n ω` scales `V` by the orbit product `∏ j ∈ Finset.range n, u (T^[j] ω)`. -/
theorem operatorCocycle_smulLeft (T : Ω → Ω) (u : Ω → 𝕜ˣ) (n : ℕ) (ω : Ω) :
    operatorCocycle T
      (fun ω' ↦ ContinuousLinearEquiv.smulLeft (M₁ := V) (R₁ := 𝕜) (u ω')) n ω =
      (∏ j ∈ Finset.range n, (u (T^[j] ω) : 𝕜)) • ContinuousLinearMap.id 𝕜 V := by
  induction n with
  | zero => simp
  | succ k ih =>
    ext v
    rw [operatorCocycle_succ, ContinuousLinearMap.comp_apply, ih]
    simp only [Finset.prod_range_succ, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def,
      smul_smul, mul_comm]

/-- The *log-norm cocycle* $F_n(\omega) := \log \|A^{(n)}(\omega)\|$ associated with a continuous
linear automorphism family `A : Ω → V ≃L[𝕜] V` over `T : Ω → Ω`. On a nontrivial normed space `V`,
`‖operatorCocycle T A n ω‖` is strictly positive for all `n` and `ω`, so `Real.log` is evaluated
strictly inside `(0, ∞)`. -/
noncomputable def logOperatorCocycle (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) (ω : Ω) : ℝ :=
  Real.log ‖operatorCocycle T A n ω‖

/-- Definitional expansion of `logOperatorCocycle`. -/
lemma logOperatorCocycle_def (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) (ω : Ω) :
    logOperatorCocycle T A n ω = Real.log ‖operatorCocycle T A n ω‖ := rfl

/-- At horizon `1`, `logOperatorCocycle T A 1 ω = Real.log ‖(A ω : V →L[𝕜] V)‖`. -/
@[grind =]
lemma logOperatorCocycle_one (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (ω : Ω) :
    logOperatorCocycle T A 1 ω = Real.log ‖(A ω : V →L[𝕜] V)‖ := by
  rw [logOperatorCocycle_def, operatorCocycle_one]

end OperatorCocycleAlgebra

/-! ### 2. Operator-norm positivity and two-sided Birkhoff log-norm bounds -/

section NormPositivityAndLogBounds

variable {Ω 𝕜 V : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Nontrivial V]

/-- Lower bound `-Real.log ‖(e.symm : V →L[𝕜] V)‖ ≤ Real.log ‖(e : V →L[𝕜] V)‖` for any continuous
linear automorphism `e` of a nontrivial normed space `V`. -/
private lemma neg_log_norm_symm_le_log_norm (e : V ≃L[𝕜] V) :
    -Real.log ‖(e.symm : V →L[𝕜] V)‖ ≤ Real.log ‖(e : V →L[𝕜] V)‖ := by
  rw [neg_le_iff_add_nonneg, ← Real.log_mul e.norm_pos.ne' e.symm.norm_pos.ne']
  exact Real.log_nonneg e.one_le_norm_mul_norm_symm

/-- **Strict positivity of operator cocycle norms**: on a nontrivial normed space `V`,
`0 < ‖operatorCocycle T A n ω‖` holds for every `n : ℕ` and every `ω : Ω`, guarding `Real.log`
away from `0`. -/
theorem norm_operatorCocycle_pos (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) (ω : Ω) :
    0 < ‖operatorCocycle T A n ω‖ :=
  (linearEquivCocycle T A n ω).norm_pos

/-- Strict positivity `0 < ‖((linearEquivCocycle T A n ω).symm : V →L[𝕜] V)‖` for the inverse
operator cocycle at every `n : ℕ` and `ω : Ω`. -/
theorem norm_symm_linearEquivCocycle_pos (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) (ω : Ω) :
    0 < ‖((linearEquivCocycle T A n ω).symm : V →L[𝕜] V)‖ :=
  (linearEquivCocycle T A n ω).norm_symm_pos

/-- At horizon `0` on a nontrivial normed space `V`, `‖id_V‖ = 1` gives
`logOperatorCocycle T A 0 ω = 0`. -/
@[simp, grind =]
lemma logOperatorCocycle_zero (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (ω : Ω) :
    logOperatorCocycle T A 0 ω = 0 := by
  simp [logOperatorCocycle_def, ContinuousLinearMap.norm_id]

/-- For the constant identity equivalence on a nontrivial normed space `V`, `logOperatorCocycle`
vanishes identically. -/
@[simp, grind =]
theorem logOperatorCocycle_refl (T : Ω → Ω) (n : ℕ) (ω : Ω) :
    logOperatorCocycle T (fun _ ↦ ContinuousLinearEquiv.refl 𝕜 V) n ω = 0 := by
  simp [logOperatorCocycle_def, ContinuousLinearMap.norm_id]

/-- **Pointwise subadditivity of `logOperatorCocycle`**: for all `m, n : ℕ` and `ω : Ω`,
`logOperatorCocycle T A (m + n) ω ≤
logOperatorCocycle T A m ω + logOperatorCocycle T A n (T^[m] ω)`. -/
theorem logOperatorCocycle_add_le (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (m n : ℕ) (ω : Ω) :
    logOperatorCocycle T A (m + n) ω ≤
      logOperatorCocycle T A m ω + logOperatorCocycle T A n (T^[m] ω) := by
  rw [logOperatorCocycle_def, logOperatorCocycle_def, logOperatorCocycle_def,
    ← Real.log_mul (norm_operatorCocycle_pos T A m ω).ne'
      (norm_operatorCocycle_pos T A n (T^[m] ω)).ne']
  exact Real.log_le_log (norm_operatorCocycle_pos T A (m + n) ω)
    (norm_operatorCocycle_add_le T A m n ω)

/-- **Upper Birkhoff sum bound**: for every `n : ℕ` and `ω : Ω`,
`logOperatorCocycle T A n ω ≤ birkhoffSum T (fun ω' ↦ Real.log ‖(A ω' : V →L[𝕜] V)‖) n ω`. -/
theorem logOperatorCocycle_le_birkhoffSum (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) (ω : Ω) :
    logOperatorCocycle T A n ω ≤
      birkhoffSum T (fun ω' ↦ Real.log ‖(A ω' : V →L[𝕜] V)‖) n ω := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep := logOperatorCocycle_add_le T A k 1 ω
    rw [logOperatorCocycle_one] at hstep
    rw [birkhoffSum_succ_apply]
    exact hstep.trans (add_le_add_left ih _)

/-- **Lower Birkhoff sum bound**: for every `n : ℕ` and `ω : Ω`,
`-birkhoffSum T (fun ω' ↦ Real.log ‖((A ω').symm : V →L[𝕜] V)‖) n ω ≤ logOperatorCocycle T A n ω`.
-/
theorem neg_birkhoffSum_symm_le_logOperatorCocycle (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ)
    (ω : Ω) :
    -birkhoffSum T (fun ω' ↦ Real.log ‖((A ω').symm : V →L[𝕜] V)‖) n ω ≤
      logOperatorCocycle T A n ω := by
  have hsymm_le :
      Real.log ‖((linearEquivCocycle T A n ω).symm : V →L[𝕜] V)‖ ≤
        birkhoffSum T (fun ω' ↦ Real.log ‖((A ω').symm : V →L[𝕜] V)‖) n ω := by
    induction n with
    | zero =>
      simp [ContinuousLinearEquiv.refl_symm,
        show ((ContinuousLinearEquiv.refl 𝕜 V : V ≃L[𝕜] V) : V →L[𝕜] V) =
          ContinuousLinearMap.id 𝕜 V from rfl,
        ContinuousLinearMap.norm_id]
    | succ k ih =>
      rw [birkhoffSum_succ_apply]
      have hlog :
          Real.log ‖((linearEquivCocycle T A (k + 1) ω).symm : V →L[𝕜] V)‖ ≤
            Real.log ‖((linearEquivCocycle T A k ω).symm : V →L[𝕜] V)‖ +
              Real.log ‖((A (T^[k] ω)).symm : V →L[𝕜] V)‖ := by
        rw [← Real.log_mul (norm_symm_linearEquivCocycle_pos T A k ω).ne'
          (A (T^[k] ω)).norm_symm_pos.ne']
        refine Real.log_le_log (norm_symm_linearEquivCocycle_pos T A (k + 1) ω) ?_
        rw [symm_linearEquivCocycle_succ]
        exact ((linearEquivCocycle T A k ω).symm : V →L[𝕜] V).opNorm_comp_le _
      exact hlog.trans (add_le_add_left ih _)
  exact (neg_le_neg hsymm_le).trans (neg_log_norm_symm_le_log_norm (linearEquivCocycle T A n ω))

/-- Pointwise absolute-value domination of `logOperatorCocycle T A n ω` by the maximum of the
forward and inverse log-norm Birkhoff sums, handling arbitrary negative or positive signs of
`Real.log ‖A ω‖` and `Real.log ‖(A ω).symm‖`. -/
theorem abs_logOperatorCocycle_le (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (n : ℕ) (ω : Ω) :
    |logOperatorCocycle T A n ω| ≤
      max (birkhoffSum T (fun ω' ↦ Real.log ‖(A ω' : V →L[𝕜] V)‖) n ω)
        (birkhoffSum T (fun ω' ↦ Real.log ‖((A ω').symm : V →L[𝕜] V)‖) n ω) := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [neg_birkhoffSum_symm_le_logOperatorCocycle T A n ω,
      le_max_right (birkhoffSum T (fun ω' ↦ Real.log ‖(A ω' : V →L[𝕜] V)‖) n ω)
        (birkhoffSum T (fun ω' ↦ Real.log ‖((A ω').symm : V →L[𝕜] V)‖) n ω)]
  · exact (logOperatorCocycle_le_birkhoffSum T A n ω).trans (le_max_left _ _)

/-- Exact Birkhoff sum formula for the log-norm cocycle of scalar homotheties `u : Ω → 𝕜ˣ` on any
nontrivial normed space `V`: since `‖c • id_V‖ = ‖c‖`, subadditivity becomes exact additivity
`logOperatorCocycle T (smulLeft ∘ u) n ω = birkhoffSum T (fun ω' ↦ Real.log ‖(u ω' : 𝕜)‖) n ω`. -/
theorem logOperatorCocycle_smulLeft (T : Ω → Ω) (u : Ω → 𝕜ˣ) (n : ℕ) (ω : Ω) :
    logOperatorCocycle T
      (fun ω' ↦ ContinuousLinearEquiv.smulLeft (M₁ := V) (R₁ := 𝕜) (u ω')) n ω =
      birkhoffSum T (fun ω' ↦ Real.log ‖(u ω' : 𝕜)‖) n ω := by
  rw [logOperatorCocycle_def, operatorCocycle_smulLeft, norm_smul, ContinuousLinearMap.norm_id,
    mul_one, norm_prod, Real.log_prod fun j _ ↦ norm_ne_zero_iff.mpr (Units.ne_zero _),
    birkhoffSum]

end NormPositivityAndLogBounds

/-! ### 3. Measurability and Furstenberg--Kesten subadditive cocycle theorem -/

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- If `T : Ω → Ω` is measurable and `ω ↦ (A ω : V →L[𝕜] V)` is strongly measurable, then
`operatorCocycle T A n` is strongly measurable for every `n : ℕ`. -/
theorem StronglyMeasurable.operatorCocycle (hT : Measurable T) {A : Ω → V ≃L[𝕜] V}
    (hA : StronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V))) (n : ℕ) :
    StronglyMeasurable (MeasureTheory.operatorCocycle T A n) := by
  induction n with
  | zero =>
    change StronglyMeasurable (fun _ : Ω ↦ ContinuousLinearMap.id 𝕜 V)
    exact stronglyMeasurable_const
  | succ k ih =>
    exact (continuous_fst.clm_comp continuous_snd).comp_stronglyMeasurable
      ((hA.comp_measurable (hT.iterate k)).prodMk ih)

/-- If `T : Ω → Ω` is measurable and `ω ↦ ((A ω).symm : V →L[𝕜] V)` is strongly measurable, then
`ω ↦ ((linearEquivCocycle T A n ω).symm : V →L[𝕜] V)` is strongly measurable for every `n : ℕ`. -/
theorem StronglyMeasurable.symm_linearEquivCocycle (hT : Measurable T) {A : Ω → V ≃L[𝕜] V}
    (hA_symm : StronglyMeasurable (fun ω ↦ ((A ω).symm : V →L[𝕜] V))) (n : ℕ) :
    StronglyMeasurable (fun ω ↦ ((linearEquivCocycle T A n ω).symm : V →L[𝕜] V)) := by
  induction n with
  | zero =>
    change StronglyMeasurable (fun _ : Ω ↦ ContinuousLinearMap.id 𝕜 V)
    exact stronglyMeasurable_const
  | succ k ih =>
    have heq :
        (fun ω ↦ ((linearEquivCocycle T A (k + 1) ω).symm : V →L[𝕜] V)) =
          fun ω ↦ ((linearEquivCocycle T A k ω).symm : V →L[𝕜] V).comp
            ((A (T^[k] ω)).symm : V →L[𝕜] V) :=
      funext fun ω ↦ symm_linearEquivCocycle_succ T A k ω
    rw [heq]
    exact (continuous_fst.clm_comp continuous_snd).comp_stronglyMeasurable
      (ih.prodMk (hA_symm.comp_measurable (hT.iterate k)))

/-- If `T : Ω → Ω` is measurable and `ω ↦ (A ω : V →L[𝕜] V)` is strongly measurable, then
`logOperatorCocycle T A n` is measurable for every `n : ℕ`. -/
theorem StronglyMeasurable.measurable_logOperatorCocycle (hT : Measurable T) {A : Ω → V ≃L[𝕜] V}
    (hA : StronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V))) (n : ℕ) :
    Measurable (MeasureTheory.logOperatorCocycle T A n) :=
  Real.measurable_log.comp (hA.operatorCocycle hT n).norm.measurable

/-- If `T` is quasi-measure-preserving with respect to `μ` and `ω ↦ (A ω : V →L[𝕜] V)` is
`μ`-almost-everywhere strongly measurable, then `operatorCocycle T A n` is `μ`-almost-everywhere
strongly measurable for every `n : ℕ`. -/
theorem AEStronglyMeasurable.operatorCocycle (hT : QuasiMeasurePreserving T μ μ)
    {A : Ω → V ≃L[𝕜] V} (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ) (n : ℕ) :
    AEStronglyMeasurable (MeasureTheory.operatorCocycle T A n) μ := by
  induction n with
  | zero =>
    change AEStronglyMeasurable (fun _ : Ω ↦ ContinuousLinearMap.id 𝕜 V) μ
    exact aestronglyMeasurable_const
  | succ k ih =>
    exact (continuous_fst.clm_comp continuous_snd).comp_aestronglyMeasurable
      ((hA.comp_quasiMeasurePreserving (hT.iterate k)).prodMk ih)

/-- If `T` is quasi-measure-preserving with respect to `μ` and `ω ↦ (A ω : V →L[𝕜] V)` is
`μ`-almost-everywhere strongly measurable, then `logOperatorCocycle T A n` is
`μ`-almost-everywhere strongly measurable for every `n : ℕ`. -/
theorem AEStronglyMeasurable.logOperatorCocycle (hT : QuasiMeasurePreserving T μ μ)
    {A : Ω → V ≃L[𝕜] V} (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ) (n : ℕ) :
    AEStronglyMeasurable (MeasureTheory.logOperatorCocycle T A n) μ :=
  (Real.measurable_log.comp_aemeasurable
    (hA.operatorCocycle hT n).norm.aemeasurable).aestronglyMeasurable

end Measurability

section FurstenbergKestenSubadditive

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Nontrivial V]

/-- **Integrability of `logOperatorCocycle`**: if `T` preserves `μ`, `ω ↦ (A ω : V →L[𝕜] V)` is
`μ`-a.e. strongly measurable, and both `ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖` and
`ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖` belong to `L¹(μ)`, then `logOperatorCocycle T A n` is
`μ`-integrable for every `n : ℕ` (without requiring `FiniteMeasure μ` or strong measurability of
`ω ↦ (A ω).symm`). -/
theorem MeasurePreserving.integrable_logOperatorCocycle (hT : MeasurePreserving T μ μ)
    {A : Ω → V ≃L[𝕜] V} (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ) (n : ℕ) :
    Integrable (logOperatorCocycle T A n) μ := by
  have hint_b1 : Integrable (birkhoffSum T (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) n) μ := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [birkhoffSum_zero]
    · exact (hT.isSubadditiveCocycle_birkhoffSum hint_A).integrable
        (Nat.one_le_iff_ne_zero.mpr hn0)
  have hint_b2 : Integrable (birkhoffSum T (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) n) μ := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [birkhoffSum_zero]
    · exact (hT.isSubadditiveCocycle_birkhoffSum hint_symm).integrable
        (Nat.one_le_iff_ne_zero.mpr hn0)
  refine (hint_b1.sup hint_b2).mono' (hA.logOperatorCocycle hT.quasiMeasurePreserving n) ?_
  exact Eventually.of_forall fun ω ↦ by
    simpa only [Real.norm_eq_abs, Pi.sup_apply] using abs_logOperatorCocycle_le T A n ω

/-- **Furstenberg--Kesten subadditive cocycle property**: if `T` preserves `μ`,
`ω ↦ (A ω : V →L[𝕜] V)` is `μ`-a.e. strongly measurable, and both `log ‖A‖` and `log ‖A⁻¹‖` are
`μ`-integrable, then `logOperatorCocycle T A` is an integrable subadditive cocycle over `T` with
respect to `μ`. -/
theorem MeasurePreserving.isSubadditiveCocycle_logOperatorCocycle (hT : MeasurePreserving T μ μ)
    {A : Ω → V ≃L[𝕜] V} (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ) :
    IsSubadditiveCocycle T (logOperatorCocycle T A) μ :=
  IsSubadditiveCocycle.of_forall_le
    (fun n _ ↦ hT.integrable_logOperatorCocycle hA hint_A hint_symm n)
    (fun m n _ _ ω ↦ logOperatorCocycle_add_le T A m n ω)

/-- **Furstenberg--Kesten normalized expectation lower bound**: for every `n ≥ 1`,
`-∫ ω, Real.log ‖((A ω).symm : V →L[𝕜] V)‖ ∂μ ≤ (∫ ω, logOperatorCocycle T A n ω ∂μ) / n`. -/
theorem MeasurePreserving.neg_integral_log_symm_le_integral_logOperatorCocycle_div
    (hT : MeasurePreserving T μ μ) {A : Ω → V ≃L[𝕜] V}
    (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ)
    {n : ℕ} (hn : 1 ≤ n) :
    -∫ ω, Real.log ‖((A ω).symm : V →L[𝕜] V)‖ ∂μ ≤
      (∫ ω, logOperatorCocycle T A n ω ∂μ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hneg_cocycle := hT.isSubadditiveCocycle_neg_birkhoffSum hint_symm
  have hlog_int := hT.integrable_logOperatorCocycle hA hint_A hint_symm n
  have hle_int :
      ∫ ω, -birkhoffSum T (fun ω' ↦ Real.log ‖((A ω').symm : V →L[𝕜] V)‖) n ω ∂μ ≤
        ∫ ω, logOperatorCocycle T A n ω ∂μ :=
    integral_mono (hneg_cocycle.integrable hn) hlog_int
      (neg_birkhoffSum_symm_le_logOperatorCocycle T A n)
  have hbirk_int :
      (∫ ω, birkhoffSum T (fun ω' ↦ Real.log ‖((A ω').symm : V →L[𝕜] V)‖) n ω ∂μ) / (n : ℝ) =
        ∫ ω, Real.log ‖((A ω).symm : V →L[𝕜] V)‖ ∂μ := by
    have h1 := (hT.isSubadditiveCocycle_birkhoffSum hint_symm).integral_div_le_integral_one hT hn
    have h2 :=
      (hT.isSubadditiveCocycle_neg_birkhoffSum hint_symm).integral_div_le_integral_one hT hn
    simp only [birkhoffSum_one, integral_neg, neg_div] at h1 h2
    linarith
  rw [integral_neg] at hle_int
  have hdiv :
      -(∫ ω, birkhoffSum T (fun ω' ↦ Real.log ‖((A ω').symm : V →L[𝕜] V)‖) n ω ∂μ) / (n : ℝ) ≤
        (∫ ω, logOperatorCocycle T A n ω ∂μ) / (n : ℝ) :=
    div_le_div_of_nonneg_right hle_int hn_pos.le
  rwa [neg_div, hbirk_int] at hdiv

/-- **Furstenberg--Kesten bounded-belowness**: the normalized log-norm expectations
`(∫ ω, logOperatorCocycle T A n ω ∂μ) / n` (`n ≥ 1`) are bounded below in `ℝ`. -/
theorem MeasurePreserving.bddBelow_integral_logOperatorCocycle_div
    (hT : MeasurePreserving T μ μ) {A : Ω → V ≃L[𝕜] V}
    (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ) :
    BddBelow ((fun n : ℕ ↦ (∫ ω, logOperatorCocycle T A n ω ∂μ) / (n : ℝ)) '' Set.Ici 1) := by
  refine ⟨-∫ ω, Real.log ‖((A ω).symm : V →L[𝕜] V)‖ ∂μ, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  exact hT.neg_integral_log_symm_le_integral_logOperatorCocycle_div hA hint_A hint_symm hn

/-- Lower bound `-∫ ω, Real.log ‖((A ω).symm : V →L[𝕜] V)‖ ∂μ ≤
subadditiveConstant (logOperatorCocycle T A) μ` for the asymptotic top Lyapunov exponent. -/
theorem MeasurePreserving.neg_integral_log_symm_le_subadditiveConstant_logOperatorCocycle
    (hT : MeasurePreserving T μ μ) {A : Ω → V ≃L[𝕜] V}
    (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ) :
    -∫ ω, Real.log ‖((A ω).symm : V →L[𝕜] V)‖ ∂μ ≤
      subadditiveConstant (logOperatorCocycle T A) μ := by
  rw [subadditiveConstant_def]
  refine le_csInf (Set.nonempty_Ici.image _) ?_
  rintro _ ⟨n, hn, rfl⟩
  exact hT.neg_integral_log_symm_le_integral_logOperatorCocycle_div hA hint_A hint_symm hn

/-- Upper bound `subadditiveConstant (logOperatorCocycle T A) μ ≤
∫ ω, Real.log ‖(A ω : V →L[𝕜] V)‖ ∂μ` for the asymptotic top Lyapunov exponent. -/
theorem MeasurePreserving.subadditiveConstant_logOperatorCocycle_le_integral_log
    (hT : MeasurePreserving T μ μ) {A : Ω → V ≃L[𝕜] V}
    (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ) :
    subadditiveConstant (logOperatorCocycle T A) μ ≤
      ∫ ω, Real.log ‖(A ω : V →L[𝕜] V)‖ ∂μ := by
  have hle :=
    subadditiveConstant_le_integral_div
      (hT.bddBelow_integral_logOperatorCocycle_div hA hint_A hint_symm) le_rfl
  simpa only [Nat.cast_one, div_one, logOperatorCocycle_one] using hle

/-- **Fekete convergence of normalized log-norm expectations**: under `T`-invariance of `μ` and
`L¹(μ)` integrability of `log ‖A‖` and `log ‖A⁻¹‖`, `(∫ ω, logOperatorCocycle T A n ω ∂μ) / n`
converges as `n → ∞` to `subadditiveConstant (logOperatorCocycle T A) μ`. -/
theorem MeasurePreserving.tendsto_integral_logOperatorCocycle_div
    (hT : MeasurePreserving T μ μ) {A : Ω → V ≃L[𝕜] V}
    (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ) :
    Tendsto (fun n : ℕ ↦ (∫ ω, logOperatorCocycle T A n ω ∂μ) / (n : ℝ)) atTop
      (𝓝 (subadditiveConstant (logOperatorCocycle T A) μ)) :=
  (hT.isSubadditiveCocycle_logOperatorCocycle hA hint_A
    hint_symm).tendsto_integral_div_subadditiveConstant hT
    (hT.bddBelow_integral_logOperatorCocycle_div hA hint_A hint_symm)

end FurstenbergKestenSubadditive

/-! ### 4. Furstenberg--Kesten top Lyapunov exponent convergence -/

section TopLyapunovExponentDefs

variable {Ω : Type*} [MeasurableSpace Ω]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The canonical `MeasurableSpace.invariants T`-measurable *top Lyapunov exponent*
$\lambda_1(\omega) = \lim_{n \to \infty} \frac{1}{n} \log \|A^{(n)}(\omega)\|$ of an invertible
continuous linear operator cocycle `A : Ω → V ≃L[𝕜] V` over `T` with respect to `μ`, defined via
`MeasureTheory.subadditiveLimit T (logOperatorCocycle T A) μ`. -/
noncomputable def topLyapunovExponent (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (μ : Measure Ω) : Ω → ℝ :=
  subadditiveLimit T (logOperatorCocycle T A) μ

/-- Definitional expansion of `topLyapunovExponent` as `subadditiveLimit` applied to
`logOperatorCocycle`. -/
lemma topLyapunovExponent_def (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (μ : Measure Ω) :
    topLyapunovExponent T A μ = subadditiveLimit T (logOperatorCocycle T A) μ := rfl

/-- `topLyapunovExponent T A μ` is measurable with respect to the `T`-invariant `σ`-algebra
`MeasurableSpace.invariants T`. -/
theorem measurable_invariants_topLyapunovExponent (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V)
    (μ : Measure Ω) :
    Measurable[MeasurableSpace.invariants T] (topLyapunovExponent T A μ) :=
  measurable_invariants_subadditiveLimit T (logOperatorCocycle T A) μ

/-- Function-level `T`-invariance `topLyapunovExponent T A μ ∘ T = topLyapunovExponent T A μ`. -/
@[simp, grind =]
theorem topLyapunovExponent_comp (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (μ : Measure Ω) :
    topLyapunovExponent T A μ ∘ T = topLyapunovExponent T A μ :=
  subadditiveLimit_comp T (logOperatorCocycle T A) μ

/-- Pointwise `T`-invariance `topLyapunovExponent T A μ (T ω) = topLyapunovExponent T A μ ω`. -/
theorem topLyapunovExponent_comp_apply (T : Ω → Ω) (A : Ω → V ≃L[𝕜] V) (μ : Measure Ω) (ω : Ω) :
    topLyapunovExponent T A μ (T ω) = topLyapunovExponent T A μ ω :=
  subadditiveLimit_comp_apply T (logOperatorCocycle T A) μ ω

end TopLyapunovExponentDefs

section FurstenbergKestenConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω}
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Nontrivial V]

/-- On a finite measure space `(Ω, μ)` with a `μ`-preserving map `T`, if `ω ↦ (A ω : V →L[𝕜] V)` is
`μ`-almost-everywhere strongly measurable (for instance when `StronglyMeasurable`) and both
`log ‖A‖` and `log ‖A⁻¹‖` belong to `L¹(μ)`, then `topLyapunovExponent T A μ` is `μ`-integrable. -/
theorem integrable_topLyapunovExponent (hT : MeasurePreserving T μ μ) {A : Ω → V ≃L[𝕜] V}
    (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ) :
    Integrable (topLyapunovExponent T A μ) μ :=
  integrable_subadditiveLimit hT
    (hT.isSubadditiveCocycle_logOperatorCocycle hA hint_A hint_symm)
    (hT.bddBelow_integral_logOperatorCocycle_div hA hint_A hint_symm)

/-- Expectation identity `∫ ω, topLyapunovExponent T A μ ω ∂μ =
subadditiveConstant (logOperatorCocycle T A) μ`. -/
theorem integral_topLyapunovExponent (hT : MeasurePreserving T μ μ) {A : Ω → V ≃L[𝕜] V}
    (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ) :
    ∫ ω, topLyapunovExponent T A μ ω ∂μ = subadditiveConstant (logOperatorCocycle T A) μ :=
  integral_subadditiveLimit hT
    (hT.isSubadditiveCocycle_logOperatorCocycle hA hint_A hint_symm)
    (hT.bddBelow_integral_logOperatorCocycle_div hA hint_A hint_symm)

/-- **Furstenberg--Kesten pointwise almost-everywhere convergence**: on a finite measure space,
`logOperatorCocycle T A n ω / n` converges as `n → ∞` to `topLyapunovExponent T A μ ω` for
`μ`-almost every `ω ∈ Ω`. -/
theorem ae_tendsto_logOperatorCocycle_div_topLyapunovExponent (hT : MeasurePreserving T μ μ)
    {A : Ω → V ≃L[𝕜] V} (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ logOperatorCocycle T A n ω / (n : ℝ)) atTop
      (𝓝 (topLyapunovExponent T A μ ω)) :=
  ae_tendsto_subadditiveLimit hT
    (hT.isSubadditiveCocycle_logOperatorCocycle hA hint_A hint_symm)
    (hT.bddBelow_integral_logOperatorCocycle_div hA hint_A hint_symm)

/-- **Furstenberg--Kesten `L¹(μ)` convergence**: on a finite measure space,
`∫ ω, |logOperatorCocycle T A n ω / n - topLyapunovExponent T A μ ω| ∂μ → 0` as `n → ∞`. -/
theorem tendsto_integral_abs_logOperatorCocycle_div_sub_topLyapunovExponent
    (hT : MeasurePreserving T μ μ) {A : Ω → V ≃L[𝕜] V}
    (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, |logOperatorCocycle T A n ω / (n : ℝ) - topLyapunovExponent T A μ ω| ∂μ)
      atTop (𝓝 0) :=
  tendsto_integral_abs_sub_subadditiveLimit hT
    (hT.isSubadditiveCocycle_logOperatorCocycle hA hint_A hint_symm)
    (hT.bddBelow_integral_logOperatorCocycle_div hA hint_A hint_symm)

/-- **Furstenberg--Kesten Top Lyapunov Exponent Theorem.** Let `(Ω, μ)` be a finite measure space,
`T : Ω → Ω` preserve `μ`, `V` be a nontrivial normed space over a nontrivially normed field `𝕜`, and
`A : Ω → V ≃L[𝕜] V` satisfy `AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ` (in particular
holding whenever `ω ↦ (A ω : V →L[𝕜] V)` is `StronglyMeasurable`) with both `log ‖A‖` and
`log ‖A⁻¹‖` in `L¹(μ)`. Then there exists an integrable `MeasurableSpace.invariants T`-measurable
top Lyapunov exponent `Λ₁ : Ω → ℝ` with
`∫ ω, Λ₁ ω ∂μ = subadditiveConstant (logOperatorCocycle T A) μ` such that
`Real.log ‖operatorCocycle T A n ω‖ / n` converges to `Λ₁ ω` both for `μ`-almost every `ω ∈ Ω` and
in `L¹(μ)`. -/
theorem MeasurePreserving.exists_topLyapunovExponent (hT : MeasurePreserving T μ μ)
    {A : Ω → V ≃L[𝕜] V} (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ) :
    ∃ Λ₁ : Ω → ℝ, Measurable[MeasurableSpace.invariants T] Λ₁ ∧ Integrable Λ₁ μ ∧
      ∫ ω, Λ₁ ω ∂μ = subadditiveConstant (logOperatorCocycle T A) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ Real.log ‖operatorCocycle T A n ω‖ / (n : ℝ)) atTop
        (𝓝 (Λ₁ ω))) ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, |Real.log ‖operatorCocycle T A n ω‖ / (n : ℝ) - Λ₁ ω| ∂μ)
        atTop (𝓝 0) :=
  ⟨topLyapunovExponent T A μ,
    measurable_invariants_topLyapunovExponent T A μ,
    integrable_topLyapunovExponent hT hA hint_A hint_symm,
    integral_topLyapunovExponent hT hA hint_A hint_symm,
    ae_tendsto_logOperatorCocycle_div_topLyapunovExponent hT hA hint_A hint_symm,
    tendsto_integral_abs_logOperatorCocycle_div_sub_topLyapunovExponent hT hA hint_A hint_symm⟩

end FurstenbergKestenConvergence

section FurstenbergKestenErgodic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Nontrivial V]

/-- On an ergodic probability space, `topLyapunovExponent T A μ` coincides `μ`-almost everywhere
with the deterministic constant `subadditiveConstant (logOperatorCocycle T A) μ`. -/
theorem _root_.Ergodic.topLyapunovExponent_ae_eq_subadditiveConstant (hT : Ergodic T μ)
    {A : Ω → V ≃L[𝕜] V} (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ) :
    topLyapunovExponent T A μ =ᵐ[μ] fun _ ↦ subadditiveConstant (logOperatorCocycle T A) μ :=
  hT.subadditiveLimit_ae_eq_subadditiveConstant
    (hT.toMeasurePreserving.isSubadditiveCocycle_logOperatorCocycle hA hint_A hint_symm)
    (hT.toMeasurePreserving.bddBelow_integral_logOperatorCocycle_div hA hint_A hint_symm)

/-- **Furstenberg--Kesten ergodic pointwise convergence**: on a probability space `(Ω, μ)` with an
ergodic map `T`, `logOperatorCocycle T A n ω / n` converges as `n → ∞` to the deterministic top
Lyapunov exponent `subadditiveConstant (logOperatorCocycle T A) μ` for `μ`-almost every `ω ∈ Ω`. -/
theorem _root_.Ergodic.ae_tendsto_logOperatorCocycle_div_subadditiveConstant (hT : Ergodic T μ)
    {A : Ω → V ≃L[𝕜] V} (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ logOperatorCocycle T A n ω / (n : ℝ)) atTop
      (𝓝 (subadditiveConstant (logOperatorCocycle T A) μ)) :=
  hT.ae_tendsto_div_subadditiveConstant
    (hT.toMeasurePreserving.isSubadditiveCocycle_logOperatorCocycle hA hint_A hint_symm)
    (hT.toMeasurePreserving.bddBelow_integral_logOperatorCocycle_div hA hint_A hint_symm)

/-- **Furstenberg--Kesten ergodic `L¹(μ)` convergence**: on a probability space `(Ω, μ)` with an
ergodic map `T`, `logOperatorCocycle T A n / n` converges in `L¹(μ)` to
`subadditiveConstant (logOperatorCocycle T A) μ`. -/
theorem _root_.Ergodic.tendsto_integral_abs_logOperatorCocycle_div_sub_subadditiveConstant
    (hT : Ergodic T μ) {A : Ω → V ≃L[𝕜] V}
    (hA : AEStronglyMeasurable (fun ω ↦ (A ω : V →L[𝕜] V)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : V →L[𝕜] V)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : V →L[𝕜] V)‖) μ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, |logOperatorCocycle T A n ω / (n : ℝ) -
          subadditiveConstant (logOperatorCocycle T A) μ| ∂μ)
      atTop (𝓝 0) :=
  hT.tendsto_integral_abs_div_sub_subadditiveConstant
    (hT.toMeasurePreserving.isSubadditiveCocycle_logOperatorCocycle hA hint_A hint_symm)
    (hT.toMeasurePreserving.bddBelow_integral_logOperatorCocycle_div hA hint_A hint_symm)

end FurstenbergKestenErgodic

/-! ### 5. Concrete expanding and contracting Lyapunov witnesses on `Bool` -/

section BoolLyapunovWitnesses

/-- Real unit observable on `Bool` taking value `2` at `true` and `3` at `false`. -/
noncomputable def expandingBoolUnit (b : Bool) : ℝˣ :=
  if b then Units.mk0 2 (by norm_num) else Units.mk0 3 (by norm_num)

/-- Definitional expansion of `expandingBoolUnit`. -/
lemma expandingBoolUnit_def (b : Bool) :
    expandingBoolUnit b = if b then Units.mk0 2 (by norm_num) else Units.mk0 3 (by norm_num) := rfl

/-- Value of `expandingBoolUnit` at `true` coerced to `ℝ`. -/
@[simp, grind =] lemma val_expandingBoolUnit_true : ((expandingBoolUnit true : ℝˣ) : ℝ) = 2 := rfl

/-- Value of `expandingBoolUnit` at `false` coerced to `ℝ`. -/
@[simp, grind =] lemma val_expandingBoolUnit_false : ((expandingBoolUnit false : ℝˣ) : ℝ) = 3 := rfl

/-- Concrete expanding continuous linear automorphism family on `ℝ` over `Bool`, scaling by `2` on
`true` and by `3` on `false`. -/
noncomputable def expandingBoolLinearEquiv (b : Bool) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (expandingBoolUnit b)

/-- Definitional expansion of `expandingBoolLinearEquiv`. -/
lemma expandingBoolLinearEquiv_def (b : Bool) :
    expandingBoolLinearEquiv b = ContinuousLinearEquiv.smulLeft (expandingBoolUnit b) := rfl

/-- Evaluation of `expandingBoolLinearEquiv b` on `x : ℝ`. -/
@[simp, grind =] lemma expandingBoolLinearEquiv_apply (b : Bool) (x : ℝ) :
    expandingBoolLinearEquiv b x = ((expandingBoolUnit b : ℝˣ) : ℝ) * x := rfl

/-- Concrete contracting continuous linear automorphism family on `ℝ` over `Bool`, scaling by
`2⁻¹` on `true` and by `3⁻¹` on `false`. -/
noncomputable def contractingBoolLinearEquiv (b : Bool) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (expandingBoolUnit b)⁻¹

/-- Definitional expansion of `contractingBoolLinearEquiv`. -/
lemma contractingBoolLinearEquiv_def (b : Bool) :
    contractingBoolLinearEquiv b = ContinuousLinearEquiv.smulLeft (expandingBoolUnit b)⁻¹ := rfl

/-- Evaluation of `contractingBoolLinearEquiv b` on `x : ℝ`. -/
@[simp, grind =] lemma contractingBoolLinearEquiv_apply (b : Bool) (x : ℝ) :
    contractingBoolLinearEquiv b x = (((expandingBoolUnit b)⁻¹ : ℝˣ) : ℝ) * x := rfl

/-- Exact asymptotic top Lyapunov exponent `(Real.log 2 + Real.log 3) / 2` for
`expandingBoolLinearEquiv` over the ergodic flip `Bool.not` on `(Bool, uniformBoolMeasure)`. -/
theorem subadditiveConstant_expandingBoolLinearEquiv :
    subadditiveConstant (logOperatorCocycle Bool.not expandingBoolLinearEquiv)
      uniformBoolMeasure = (Real.log 2 + Real.log 3) / 2 := by
  have hlog :
      logOperatorCocycle Bool.not expandingBoolLinearEquiv =
        fun n b ↦ birkhoffSum Bool.not (fun b' ↦ Real.log ‖(expandingBoolUnit b' : ℝ)‖) n b := by
    ext n b
    exact logOperatorCocycle_smulLeft Bool.not expandingBoolUnit n b
  rw [hlog, measurePreserving_not_uniformBoolMeasure.subadditiveConstant_birkhoffSum
    Integrable.of_finite, uniformBoolMeasure_def, integral_smul_measure,
    integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac, integral_dirac]
  simp only [val_expandingBoolUnit_false, val_expandingBoolUnit_true, Real.norm_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Strict positivity `0 < subadditiveConstant` for `expandingBoolLinearEquiv` over `Bool.not`. -/
theorem subadditiveConstant_expandingBoolLinearEquiv_pos :
    0 < subadditiveConstant (logOperatorCocycle Bool.not expandingBoolLinearEquiv)
      uniformBoolMeasure := by
  rw [subadditiveConstant_expandingBoolLinearEquiv]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- Pointwise almost-everywhere Furstenberg--Kesten convergence on `(Bool, uniformBoolMeasure)` for
`expandingBoolLinearEquiv` along the ergodic flip `not`:
`Real.log ‖operatorCocycle not expandingBoolLinearEquiv n b‖ / n → (Real.log 2 + Real.log 3) / 2`.
-/
theorem ae_tendsto_expandingBoolLinearEquiv_div :
    ∀ᵐ b ∂uniformBoolMeasure,
      Tendsto
        (fun n : ℕ ↦ Real.log ‖operatorCocycle not expandingBoolLinearEquiv n b‖ / (n : ℝ))
        atTop (𝓝 ((Real.log 2 + Real.log 3) / 2)) := by
  have hsm : StronglyMeasurable (fun b ↦ (expandingBoolLinearEquiv b : ℝ →L[ℝ] ℝ)) :=
    StronglyMeasurable.of_discrete
  have hae :=
    ergodic_not_uniformBoolMeasure.ae_tendsto_logOperatorCocycle_div_subadditiveConstant
      hsm.aestronglyMeasurable Integrable.of_finite Integrable.of_finite
  rwa [subadditiveConstant_expandingBoolLinearEquiv] at hae

/-- Exact asymptotic top Lyapunov exponent `-(Real.log 2 + Real.log 3) / 2` for
`contractingBoolLinearEquiv` over the ergodic flip `Bool.not` on `(Bool, uniformBoolMeasure)`. -/
theorem subadditiveConstant_contractingBoolLinearEquiv :
    subadditiveConstant (logOperatorCocycle Bool.not contractingBoolLinearEquiv)
      uniformBoolMeasure = -(Real.log 2 + Real.log 3) / 2 := by
  have hlog :
      logOperatorCocycle Bool.not contractingBoolLinearEquiv =
        fun n b ↦ birkhoffSum Bool.not
          (fun b' ↦ Real.log ‖(((expandingBoolUnit b')⁻¹ : ℝˣ) : ℝ)‖) n b := by
    ext n b
    exact logOperatorCocycle_smulLeft Bool.not (fun b' ↦ (expandingBoolUnit b')⁻¹) n b
  rw [hlog, measurePreserving_not_uniformBoolMeasure.subadditiveConstant_birkhoffSum
    Integrable.of_finite, uniformBoolMeasure_def, integral_smul_measure,
    integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac, integral_dirac]
  simp only [Units.val_inv_eq_inv_val, val_expandingBoolUnit_false, val_expandingBoolUnit_true,
    norm_inv, Real.norm_ofNat, Real.log_inv, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Strict negativity `subadditiveConstant < 0` for `contractingBoolLinearEquiv` over `Bool.not`.
-/
theorem subadditiveConstant_contractingBoolLinearEquiv_neg :
    subadditiveConstant (logOperatorCocycle Bool.not contractingBoolLinearEquiv)
      uniformBoolMeasure < 0 := by
  rw [subadditiveConstant_contractingBoolLinearEquiv]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- **Nontrivial positive and negative top Lyapunov exponent witnesses**: on the nontrivial ergodic
probability space `(Bool, uniformBoolMeasure, Bool.not)` and nontrivial normed space `ℝ`, there
exist strongly measurable invertible continuous linear operator cocycles satisfying all
Furstenberg--Kesten integrability hypotheses with strictly positive and strictly negative asymptotic
top Lyapunov exponents. -/
theorem exists_nontrivial_pos_and_neg_lyapunovExponent :
    ∃ (μ : Measure Bool) (T : Bool → Bool) (A₁ A₂ : Bool → ℝ ≃L[ℝ] ℝ),
      Nontrivial Bool ∧ Nontrivial ℝ ∧ IsProbabilityMeasure μ ∧ Ergodic T μ ∧
        StronglyMeasurable (fun b ↦ (A₁ b : ℝ →L[ℝ] ℝ)) ∧
        StronglyMeasurable (fun b ↦ ((A₁ b).symm : ℝ →L[ℝ] ℝ)) ∧
        Integrable (fun b ↦ Real.log ‖(A₁ b : ℝ →L[ℝ] ℝ)‖) μ ∧
        Integrable (fun b ↦ Real.log ‖((A₁ b).symm : ℝ →L[ℝ] ℝ)‖) μ ∧
        StronglyMeasurable (fun b ↦ (A₂ b : ℝ →L[ℝ] ℝ)) ∧
        StronglyMeasurable (fun b ↦ ((A₂ b).symm : ℝ →L[ℝ] ℝ)) ∧
        Integrable (fun b ↦ Real.log ‖(A₂ b : ℝ →L[ℝ] ℝ)‖) μ ∧
        Integrable (fun b ↦ Real.log ‖((A₂ b).symm : ℝ →L[ℝ] ℝ)‖) μ ∧
        IsSubadditiveCocycle T (logOperatorCocycle T A₁) μ ∧
        IsSubadditiveCocycle T (logOperatorCocycle T A₂) μ ∧
        0 < subadditiveConstant (logOperatorCocycle T A₁) μ ∧
        subadditiveConstant (logOperatorCocycle T A₂) μ < 0 := by
  have hsm_pos : StronglyMeasurable (fun b ↦ (expandingBoolLinearEquiv b : ℝ →L[ℝ] ℝ)) :=
    StronglyMeasurable.of_discrete
  have hsm_neg : StronglyMeasurable (fun b ↦ (contractingBoolLinearEquiv b : ℝ →L[ℝ] ℝ)) :=
    StronglyMeasurable.of_discrete
  refine ⟨uniformBoolMeasure, Bool.not, expandingBoolLinearEquiv, contractingBoolLinearEquiv,
    inferInstance, inferInstance, inferInstance, ergodic_not_uniformBoolMeasure,
    hsm_pos, StronglyMeasurable.of_discrete, Integrable.of_finite, Integrable.of_finite,
    hsm_neg, StronglyMeasurable.of_discrete, Integrable.of_finite, Integrable.of_finite,
    measurePreserving_not_uniformBoolMeasure.isSubadditiveCocycle_logOperatorCocycle
      hsm_pos.aestronglyMeasurable Integrable.of_finite Integrable.of_finite,
    measurePreserving_not_uniformBoolMeasure.isSubadditiveCocycle_logOperatorCocycle
      hsm_neg.aestronglyMeasurable Integrable.of_finite Integrable.of_finite,
    subadditiveConstant_expandingBoolLinearEquiv_pos,
    subadditiveConstant_contractingBoolLinearEquiv_neg⟩

end BoolLyapunovWitnesses

end MeasureTheory
