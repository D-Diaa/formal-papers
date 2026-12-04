module

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Dynamics.Flow.OfLipschitz
public import TauCeti.Dynamics.Flow.TimeDependent

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order Acceleration Fields, Oscillator Decompositions, and Clock Suspensions

Under standard Lean axioms, coordinate calculus and structural theory for competitive modes
analysis of autonomous and non-autonomous differential equations on $\mathbb{R}^n$ (`Fin n → ℝ`):

1. **Second-order autonomous acceleration field (`PaperLib.Dynamics.secondOrderField`) and global
   Lipschitz flow bridge**: coordinate definition
   $(\mathcal{A}f)_i(x) = \sum_j f_j(x)\,\partial_j f_i(x)$, Fréchet directional derivative and
   Jacobian-vector representations, $C^1$ regularity for $C^2$ vector fields, trajectory chain
   rule along integral curves and globally Lipschitz flows, and global `LipschitzWith` /
   `TauCeti.flowOfLipschitz` acceleration identities for differentiable and $C^1$ fields with
   uniformly bounded partial derivatives.
2. **Second-order oscillator decompositions (`PaperLib.Dynamics.IsCoordIndependent`,
   `PaperLib.Dynamics.IsOscillatorDecomp`)**: coordinate-independence closure and
   vanishing-partial properties, canonical hyperplane forcing
   `PaperLib.Dynamics.oscillatorForcing`, canonical Hadamard integral mode frequency
   `PaperLib.Dynamics.oscillatorFreq`, unconditional uniqueness of forcing, global uniqueness of
   continuous mode frequencies via topological density of $\{x \mid x_i \neq 0\}$, and Hadamard
   existence (hence unique existence) for $C^2$ autonomous fields.
3. **Non-autonomous clock suspension (`PaperLib.Dynamics.nonautClockField`),
   `TauCeti.timeDependentFlow` bridge, and pairwise alignment count
   (`PaperLib.Dynamics.modeAlignmentPairs`)**: $(n + 1)$-dimensional autonomous suspension
   $(x, t) \mapsto (f(t, x), 1)$, trajectory lift equivalence, second-order non-autonomous
   reduction
   $(\mathcal{A}F)_i(x, t) = \sum_j f_j(t, x)\,\partial_j f_i(t, x) + \partial_t f_i(t, x)$ and
   $(\mathcal{A}F)_n = 0$, global `LipschitzWith` equivalence and bounded-partial criteria for
   `PaperLib.Dynamics.nonautClockField` and `TauCeti.timeDependentSuspension`, flow intertwining
   with `TauCeti.timeDependentFlow`, lifting and rigidity of oscillator decompositions on the
   clock mode, and the alignment-locus count $\binom{n + 1}{2} = \binom{n}{2} + n$.

## Main definitions

- `PaperLib.Dynamics.secondOrderField`: the second-order autonomous acceleration field
  $(\mathcal{A}f)_i(x) = \sum_j f_j(x)\,\partial_j f_i(x)$.
- `PaperLib.Dynamics.IsCoordIndependent`: predicate asserting independence of a scalar function
  from coordinate `i`.
- `PaperLib.Dynamics.IsOscillatorDecomp`: second-order oscillator decomposition
  $(\mathcal{A}f)_i(x) = -x_i\,g_i(x) + h_i(x)$ with `i`-independent forcing `h i`.
- `PaperLib.Dynamics.oscillatorForcing`: canonical hyperplane forcing
  $h_i^{\mathrm{can}}(x) = (\mathcal{A}f)_i(x[i \mapsto 0])$.
- `PaperLib.Dynamics.oscillatorFreq`: canonical Hadamard integral mode-frequency function
  $g_i^{\mathrm{can}}(x) = -\int_0^1 \partial_i (\mathcal{A}f)_i(x[i \mapsto s x_i])\,\mathrm{d}s$.
- `PaperLib.Dynamics.nonautClockField`: the $(n + 1)$-dimensional autonomous clock suspension
  $(x, t) \mapsto (f(t, x), 1)$.
- `PaperLib.Dynamics.modeAlignmentPairs`: the finite set of strictly ordered mode-index pairs
  `{(i, j) : Fin m × Fin m | i < j}`.

## Main results

- **Acceleration field & autonomous Lipschitz flow**: `PaperLib.Dynamics.secondOrderField_zero`,
  `PaperLib.Dynamics.secondOrderField_const`,
  `PaperLib.Dynamics.secondOrderField_eq_fderiv_apply`,
  `PaperLib.Dynamics.secondOrderField_eq_of_hasFDerivAt`,
  `PaperLib.Dynamics.secondOrderField_eq_mulVec_coordJacobianMatrix`,
  `PaperLib.Dynamics.contDiff_secondOrderField_apply`,
  `PaperLib.Dynamics.contDiff_secondOrderField`,
  `PaperLib.Dynamics.hasDerivAt_comp_eq_secondOrderField`,
  `PaperLib.Dynamics.hasDerivAt_comp_eq_secondOrderField_of_coord`,
  `PaperLib.Dynamics.deriv_deriv_eq_secondOrderField`,
  `PaperLib.Dynamics.hasDerivAt_flowOfLipschitz_secondOrderField`,
  `PaperLib.Dynamics.deriv_deriv_flowOfLipschitz_eq_secondOrderField`,
  `PaperLib.Dynamics.lipschitzWith_of_partialDeriv_sum_le`,
  `PaperLib.Dynamics.lipschitzWith_of_bounded_partialDeriv`,
  `PaperLib.Dynamics.hasDerivAt_flowOfLipschitz_secondOrderField_of_bounded_partialDeriv`,
  `PaperLib.Dynamics.deriv_deriv_flowOfLipschitz_eq_secondOrderField_of_bounded_partialDeriv`.
- **Oscillator decomposition**: `PaperLib.Dynamics.isCoordIndependent_oscillatorForcing`,
  `PaperLib.Dynamics.IsOscillatorDecomp.eq_oscillatorForcing`,
  `PaperLib.Dynamics.IsOscillatorDecomp.forcing_unique`,
  `PaperLib.Dynamics.IsOscillatorDecomp.freq_eq_of_ne_zero`,
  `PaperLib.Dynamics.IsOscillatorDecomp.eq_of_continuous`,
  `PaperLib.Dynamics.continuous_oscillatorFreq`,
  `PaperLib.Dynamics.continuous_oscillatorForcing`,
  `PaperLib.Dynamics.isOscillatorDecomp_oscillatorFreq`,
  `PaperLib.Dynamics.exists_continuous_isOscillatorDecomp_of_contDiff`,
  `PaperLib.Dynamics.existsUnique_continuous_isOscillatorDecomp_of_contDiff`.
- **Non-autonomous suspension, Lipschitz flow & mode pairs**:
  `PaperLib.Dynamics.hasDerivAt_snoc_nonautClockField_iff`,
  `PaperLib.Dynamics.forall_hasDerivAt_snoc_nonautClockField_iff`,
  `PaperLib.Dynamics.secondOrderField_nonautClockField_last`,
  `PaperLib.Dynamics.differentiableAt_nonautClockField_castSucc_iff`,
  `PaperLib.Dynamics.differentiable_nonautClockField_iff`,
  `PaperLib.Dynamics.partialDeriv_nonautClockField_snoc_castSucc_castSucc`,
  `PaperLib.Dynamics.partialDeriv_nonautClockField_snoc_castSucc_last`,
  `PaperLib.Dynamics.secondOrderField_nonautClockField_snoc_castSucc`,
  `PaperLib.Dynamics.isOscillatorDecomp_nonautClockField_snoc`,
  `PaperLib.Dynamics.isOscillatorDecomp_nonautClockField_snoc_of_snoc`,
  `PaperLib.Dynamics.IsOscillatorDecomp.nonautClockField_forcing_last`,
  `PaperLib.Dynamics.IsOscillatorDecomp.nonautClockField_freq_last_of_ne_zero`,
  `PaperLib.Dynamics.IsOscillatorDecomp.nonautClockField_freq_last_of_continuous`,
  `PaperLib.Dynamics.lipschitzWith_nonautClockField_iff`,
  `PaperLib.Dynamics.lipschitzWith_nonautClockField_of_bounded_partialDeriv`,
  `PaperLib.Dynamics.lipschitzWith_timeDependentSuspension_of_bounded_partialDeriv`,
  `PaperLib.Dynamics.flowOfLipschitz_nonautClockField_snoc`,
  `PaperLib.Dynamics.hasDerivAt_timeDependentFlow_secondOrderField_nonautClockField`,
  `PaperLib.Dynamics.choose_succ_two`, `PaperLib.Dynamics.card_modeAlignmentPairs`,
  `PaperLib.Dynamics.card_modeAlignmentPairs_succ`, `PaperLib.Dynamics.card_filter_lt_fin_succ`.

## References

- W. Yao, P. Yu, C. Essex, and M. Davison, *Competitive modes and their application*,
  International Journal of Bifurcation and Chaos **16** (2006), 497–522.
  DOI: `10.1142/s0218127406014976`.
- R. A. Van Gorder, *Emergence of chaotic regimes in the generalized Lorenz canonical form: a
  competitive modes analysis*, Nonlinear Dynamics **62** (2010), 427–436.
  DOI: `10.1007/s11071-010-9917-x`.
- S. R. Choudhury and R. A. Van Gorder, *Competitive modes as reliable predictors of chaos versus
  hyperchaos and as geometric mappings accurately delimiting attractors*, Nonlinear Dynamics **69**
  (2012), 2255–2267. DOI: `10.1007/s11071-012-0424-0`.
- C. Chicone, *Ordinary Differential Equations with Applications*, 2nd ed., Texts in Applied
  Mathematics **34**, Springer, New York, 2006. DOI: `10.1007/0-387-35794-7`.
- J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences **42**, Springer-Verlag, New York, 1983.
  DOI: `10.1007/978-1-4612-1140-2`.
-/

public section

namespace PaperLib.Dynamics

open Filter Set Topology
open scoped NNReal

/-! ### Second-order autonomous acceleration field -/

section SecondOrderField

variable {n : ℕ}

/-- The second-order autonomous acceleration field associated to a first-order vector field
`f : (Fin n → ℝ) → Fin n → ℝ`:
$(\mathcal{A}f)_i(x) = \sum_{j} f_j(x)\,\partial_j f_i(x)$. -/
@[expose] noncomputable def secondOrderField (f : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  ∑ j : Fin n, f x j * partialDeriv j (fun y ↦ f y i) x

/-- Definitional equality for `PaperLib.Dynamics.secondOrderField`. -/
theorem secondOrderField_def (f : (Fin n → ℝ) → Fin n → ℝ) :
    secondOrderField f = fun x i ↦ ∑ j : Fin n, f x j * partialDeriv j (fun y ↦ f y i) x := rfl

/-- Coordinate evaluation of `PaperLib.Dynamics.secondOrderField`. -/
@[simp, grind =]
theorem secondOrderField_apply (f : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    secondOrderField f x i = ∑ j : Fin n, f x j * partialDeriv j (fun y ↦ f y i) x := rfl

/-- The second-order acceleration field of the zero vector field vanishes identically. -/
theorem secondOrderField_zero (x : Fin n → ℝ) (i : Fin n) :
    secondOrderField (0 : (Fin n → ℝ) → Fin n → ℝ) x i = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ by simp

/-- The second-order acceleration field of any constant vector field vanishes identically. -/
theorem secondOrderField_const (c : Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    secondOrderField (fun _ ↦ c) x i = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by rw [partialDeriv_const, mul_zero]

/-- Representation of `secondOrderField f x i` as the Fréchet derivative of `y ↦ f y i` at `x`
evaluated along `f x`. -/
theorem secondOrderField_eq_fderiv_apply (f : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ)
    (i : Fin n) :
    secondOrderField f x i = fderiv ℝ (fun y ↦ f y i) x (f x) := by
  rw [fderiv_apply_eq_dotProduct_grad, secondOrderField_apply, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [grad_apply, mul_comm]

/-- If `y ↦ f y i` has Fréchet derivative `L` at `x`, then `secondOrderField f x i = L (f x)`. -/
theorem secondOrderField_eq_of_hasFDerivAt {f : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    {i : Fin n} {L : (Fin n → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt (fun y ↦ f y i) L x) :
    secondOrderField f x i = L (f x) := by
  rw [secondOrderField_eq_fderiv_apply, hf.fderiv]

/-- Matrix-vector representation:
`secondOrderField f x = (coordJacobianMatrix f x).mulVec (f x)`. -/
theorem secondOrderField_eq_mulVec_coordJacobianMatrix (f : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) :
    secondOrderField f x = (coordJacobianMatrix f x).mulVec (f x) := by
  ext i
  simp only [secondOrderField_apply, Matrix.mulVec, dotProduct, coordJacobianMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Each coordinate of `secondOrderField f` is `C^1` when `f` is `C^2`. -/
theorem contDiff_secondOrderField_apply {f : (Fin n → ℝ) → Fin n → ℝ} (hf : ContDiff ℝ 2 f)
    (i : Fin n) : ContDiff ℝ 1 (fun x ↦ secondOrderField f x i) := by
  have hfi : ContDiff ℝ 2 (fun y ↦ f y i) := contDiff_pi.mp hf i
  refine ContDiff.sum fun j _ ↦ ?_
  have hfj : ContDiff ℝ 1 (fun y ↦ f y j) := (contDiff_pi.mp hf j).of_le one_le_two
  have hpd : ContDiff ℝ 1 (partialDeriv j (fun y ↦ f y i)) :=
    (hfi.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact hfj.mul hpd

/-- The vector field `secondOrderField f` is `C^1` when `f` is `C^2`. -/
theorem contDiff_secondOrderField {f : (Fin n → ℝ) → Fin n → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (secondOrderField f) :=
  contDiff_pi.mpr (contDiff_secondOrderField_apply hf)

/-- Trajectory chain rule: along a curve `x : ℝ → Fin n → ℝ` satisfying
`HasDerivAt x (f (x t)) t`, if `y ↦ f y i` is differentiable at `x t`, then `s ↦ f (x s) i` has
derivative `secondOrderField f (x t) i` at `t`. -/
theorem hasDerivAt_comp_eq_secondOrderField {f : (Fin n → ℝ) → Fin n → ℝ}
    {x : ℝ → Fin n → ℝ} {t : ℝ} {i : Fin n} (hx : HasDerivAt x (f (x t)) t)
    (hf : DifferentiableAt ℝ (fun y ↦ f y i) (x t)) :
    HasDerivAt (fun s ↦ f (x s) i) (secondOrderField f (x t) i) t := by
  rw [secondOrderField_eq_fderiv_apply]
  exact hf.hasFDerivAt.comp_hasDerivAt t hx

/-- Coordinatewise trajectory chain rule: if `HasDerivAt (fun s ↦ x s j) (f (x t) j) t` holds for
all `j : Fin n` and `y ↦ f y i` is differentiable at `x t`, then `s ↦ f (x s) i` has derivative
`secondOrderField f (x t) i` at `t`. -/
theorem hasDerivAt_comp_eq_secondOrderField_of_coord {f : (Fin n → ℝ) → Fin n → ℝ}
    {x : ℝ → Fin n → ℝ} {t : ℝ} {i : Fin n}
    (hx : ∀ j : Fin n, HasDerivAt (fun s ↦ x s j) (f (x t) j) t)
    (hf : DifferentiableAt ℝ (fun y ↦ f y i) (x t)) :
    HasDerivAt (fun s ↦ f (x s) i) (secondOrderField f (x t) i) t :=
  hasDerivAt_comp_eq_secondOrderField (hasDerivAt_pi.mpr hx) hf

/-- Second-derivative identity along a global solution of `x' = f(x)`: if
`∀ s, HasDerivAt x (f (x s)) s` and `y ↦ f y i` is differentiable at `x t`, then
`deriv (deriv fun s ↦ x s i) t = secondOrderField f (x t) i`. -/
theorem deriv_deriv_eq_secondOrderField {f : (Fin n → ℝ) → Fin n → ℝ}
    {x : ℝ → Fin n → ℝ} {t : ℝ} {i : Fin n} (hx : ∀ s, HasDerivAt x (f (x s)) s)
    (hf : DifferentiableAt ℝ (fun y ↦ f y i) (x t)) :
    deriv (deriv fun s ↦ x s i) t = secondOrderField f (x t) i := by
  have hd : deriv (fun s ↦ x s i) = fun s ↦ f (x s) i :=
    funext fun s ↦ (hasDerivAt_pi.mp (hx s) i).deriv
  rw [hd]
  exact (hasDerivAt_comp_eq_secondOrderField (hx t) hf).deriv

/-- Flow specialization of the trajectory chain rule for `TauCeti.flowOfLipschitz`. -/
theorem hasDerivAt_flowOfLipschitz_secondOrderField {f : (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hlip : LipschitzWith K f) (x₀ : Fin n → ℝ) {t : ℝ} {i : Fin n}
    (hf : DifferentiableAt ℝ (fun y ↦ f y i) (TauCeti.flowOfLipschitz f hlip t x₀)) :
    HasDerivAt (fun s ↦ f (TauCeti.flowOfLipschitz f hlip s x₀) i)
      (secondOrderField f (TauCeti.flowOfLipschitz f hlip t x₀) i) t :=
  hasDerivAt_comp_eq_secondOrderField (TauCeti.hasDerivAt_flowOfLipschitz hlip x₀ t) hf

/-- Second-derivative identity along any orbit of `TauCeti.flowOfLipschitz`. -/
theorem deriv_deriv_flowOfLipschitz_eq_secondOrderField {f : (Fin n → ℝ) → Fin n → ℝ}
    {K : ℝ≥0} (hlip : LipschitzWith K f) (x₀ : Fin n → ℝ) {t : ℝ} {i : Fin n}
    (hf : DifferentiableAt ℝ (fun y ↦ f y i) (TauCeti.flowOfLipschitz f hlip t x₀)) :
    deriv (deriv fun s ↦ TauCeti.flowOfLipschitz f hlip s x₀ i) t =
      secondOrderField f (TauCeti.flowOfLipschitz f hlip t x₀) i :=
  deriv_deriv_eq_secondOrderField (TauCeti.hasDerivAt_flowOfLipschitz hlip x₀) hf

/-- Mean-value global Lipschitz bound on `Fin n → ℝ` (equipped with the `ℓ^∞` sup norm): if
`f : (Fin n → ℝ) → Fin n → ℝ` is differentiable and each Jacobian row `ℓ^1` sum satisfies
`∑ j, |partialDeriv j (fun y ↦ f y i) x| ≤ C` with `0 ≤ C`, then `f` is globally
`⟨C, hC⟩`-Lipschitz. -/
theorem lipschitzWith_of_partialDeriv_sum_le {f : (Fin n → ℝ) → Fin n → ℝ} {C : ℝ}
    (hf : Differentiable ℝ f) (hC : 0 ≤ C)
    (hbound : ∀ (x : Fin n → ℝ) (i : Fin n),
      ∑ j : Fin n, |partialDeriv j (fun y ↦ f y i) x| ≤ C) :
    LipschitzWith ⟨C, hC⟩ f := by
  refine lipschitzWith_of_nnNorm_fderiv_le hf fun x ↦ Subtype.mk_le_mk.mpr ?_
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg v))).mpr fun i ↦ ?_
  have hcoord : fderiv ℝ f x v i = fderiv ℝ (fun y ↦ f y i) x v := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using
      (DFunLike.congr_fun (fderiv_apply (hf x) i) v).symm
  rw [hcoord, fderiv_apply_eq_dotProduct_grad, dotProduct, Real.norm_eq_abs]
  calc |∑ j : Fin n, grad (fun y ↦ f y i) x j * v j|
      ≤ ∑ j : Fin n, |grad (fun y ↦ f y i) x j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |partialDeriv j (fun y ↦ f y i) x| * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [grad_apply, abs_mul, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin n, |partialDeriv j (fun y ↦ f y i) x| * ‖v‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : Fin n, |partialDeriv j (fun y ↦ f y i) x|) * ‖v‖ :=
          (Finset.sum_mul _ _ _).symm
    _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (hbound x i) (norm_nonneg v)

/-- Uniform entrywise partial-derivative bound implies global Lipschitz continuity on `Fin n → ℝ`:
if `f : (Fin n → ℝ) → Fin n → ℝ` is differentiable and every coordinate partial derivative
satisfies `|partialDeriv j (fun y ↦ f y i) x| ≤ C` (`0 ≤ C`), then `f` is globally
`⟨(n : ℝ) * C, mul_nonneg (Nat.cast_nonneg n) hC⟩`-Lipschitz. -/
theorem lipschitzWith_of_bounded_partialDeriv {f : (Fin n → ℝ) → Fin n → ℝ} {C : ℝ}
    (hf : Differentiable ℝ f) (hC : 0 ≤ C)
    (hbound : ∀ (x : Fin n → ℝ) (i j : Fin n),
      |partialDeriv j (fun y ↦ f y i) x| ≤ C) :
    LipschitzWith ⟨(n : ℝ) * C, mul_nonneg (Nat.cast_nonneg n) hC⟩ f := by
  refine lipschitzWith_of_partialDeriv_sum_le hf (mul_nonneg (Nat.cast_nonneg n) hC) fun x i ↦ ?_
  calc ∑ j : Fin n, |partialDeriv j (fun y ↦ f y i) x|
      ≤ ∑ _ : Fin n, C := Finset.sum_le_sum fun j _ ↦ hbound x i j
    _ = (n : ℝ) * C := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- For a `C^1` autonomous vector field `f : (Fin n → ℝ) → Fin n → ℝ` with uniformly bounded
coordinate partial derivatives `|partialDeriv j (fun y ↦ f y i) x| ≤ C` (`0 ≤ C`), the velocity
components along the global flow `TauCeti.flowOfLipschitz` satisfy the second-order acceleration
identity at every initial state `x₀`, time `t`, and coordinate `i`. -/
theorem hasDerivAt_flowOfLipschitz_secondOrderField_of_bounded_partialDeriv
    {f : (Fin n → ℝ) → Fin n → ℝ} {C : ℝ} (hf : ContDiff ℝ 1 f) (hC : 0 ≤ C)
    (hbound : ∀ (x : Fin n → ℝ) (i j : Fin n),
      |partialDeriv j (fun y ↦ f y i) x| ≤ C)
    (x₀ : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    HasDerivAt
      (fun s ↦ f (TauCeti.flowOfLipschitz f
        (lipschitzWith_of_bounded_partialDeriv (hf.differentiable one_ne_zero) hC hbound) s x₀) i)
      (secondOrderField f (TauCeti.flowOfLipschitz f
        (lipschitzWith_of_bounded_partialDeriv (hf.differentiable one_ne_zero) hC hbound) t x₀) i)
      t :=
  hasDerivAt_flowOfLipschitz_secondOrderField
    (lipschitzWith_of_bounded_partialDeriv (hf.differentiable one_ne_zero) hC hbound) x₀
    (differentiableAt_pi.mp (hf.differentiable one_ne_zero _) i)

/-- Second-derivative identity along `TauCeti.flowOfLipschitz` for a `C^1` autonomous vector field
with uniformly bounded coordinate partial derivatives. -/
theorem deriv_deriv_flowOfLipschitz_eq_secondOrderField_of_bounded_partialDeriv
    {f : (Fin n → ℝ) → Fin n → ℝ} {C : ℝ} (hf : ContDiff ℝ 1 f) (hC : 0 ≤ C)
    (hbound : ∀ (x : Fin n → ℝ) (i j : Fin n),
      |partialDeriv j (fun y ↦ f y i) x| ≤ C)
    (x₀ : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    deriv (deriv fun s ↦ TauCeti.flowOfLipschitz f
      (lipschitzWith_of_bounded_partialDeriv (hf.differentiable one_ne_zero) hC hbound) s x₀ i) t =
      secondOrderField f (TauCeti.flowOfLipschitz f
        (lipschitzWith_of_bounded_partialDeriv (hf.differentiable one_ne_zero) hC hbound) t x₀) i :=
  deriv_deriv_flowOfLipschitz_eq_secondOrderField
    (lipschitzWith_of_bounded_partialDeriv (hf.differentiable one_ne_zero) hC hbound) x₀
    (differentiableAt_pi.mp (hf.differentiable one_ne_zero _) i)

end SecondOrderField

/-! ### Oscillator decompositions, uniqueness, and Hadamard existence -/

section OscillatorDecomp

variable {n : ℕ}

/-- Predicate stating that `h : (Fin n → ℝ) → ℝ` is independent of the `i`-th coordinate `x i`. -/
@[expose] def IsCoordIndependent (i : Fin n) (h : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x v, h (Function.update x i v) = h x

/-- Definitional equality for `PaperLib.Dynamics.IsCoordIndependent`. -/
theorem isCoordIndependent_def (i : Fin n) (h : (Fin n → ℝ) → ℝ) :
    IsCoordIndependent i h = (∀ x v, h (Function.update x i v) = h x) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsCoordIndependent`. -/
@[grind =]
theorem isCoordIndependent_iff {i : Fin n} {h : (Fin n → ℝ) → ℝ} :
    IsCoordIndependent i h ↔ ∀ x v, h (Function.update x i v) = h x := Iff.rfl

/-- Evaluating a coordinate-independent function after setting coordinate `i` to `0` leaves its
value unchanged. -/
theorem IsCoordIndependent.update_zero {i : Fin n} {h : (Fin n → ℝ) → ℝ}
    (hh : IsCoordIndependent i h) (x : Fin n → ℝ) :
    h (Function.update x i 0) = h x :=
  hh x 0

/-- Two vectors agreeing on all coordinates `j ≠ i` have equal values under any function
independent of coordinate `i`. -/
theorem IsCoordIndependent.eq_of_eq_of_ne {i : Fin n} {h : (Fin n → ℝ) → ℝ}
    (hh : IsCoordIndependent i h) {x y : Fin n → ℝ} (hxy : ∀ j ≠ i, x j = y j) :
    h x = h y := by
  have hy : Function.update x i (y i) = y := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, hxy j hji]
  rw [← hy, hh x (y i)]

/-- Characterization of `IsCoordIndependent i h` via invariance under arbitrary changes to
coordinate `i`. -/
theorem isCoordIndependent_iff_eq_of_eq_of_ne {i : Fin n} {h : (Fin n → ℝ) → ℝ} :
    IsCoordIndependent i h ↔ ∀ x y : Fin n → ℝ, (∀ j ≠ i, x j = y j) → h x = h y :=
  ⟨fun hh _ _ hxy ↦ hh.eq_of_eq_of_ne hxy,
    fun hh x v ↦ hh (Function.update x i v) x fun _ hji ↦ Function.update_of_ne hji v x⟩

/-- Every constant function is independent of coordinate `i`. -/
theorem isCoordIndependent_const (i : Fin n) (c : ℝ) :
    IsCoordIndependent i (fun _ : Fin n → ℝ ↦ c) :=
  fun _ _ ↦ rfl

/-- Every coordinate projection `x ↦ x j` with `j ≠ i` is independent of coordinate `i`. -/
theorem isCoordIndependent_coord_of_ne {i j : Fin n} (hij : j ≠ i) :
    IsCoordIndependent i (fun x : Fin n → ℝ ↦ x j) :=
  fun x v ↦ Function.update_of_ne hij v x

/-- Pointwise addition preserves `IsCoordIndependent i`. -/
theorem IsCoordIndependent.add {i : Fin n} {h₁ h₂ : (Fin n → ℝ) → ℝ}
    (hh₁ : IsCoordIndependent i h₁) (hh₂ : IsCoordIndependent i h₂) :
    IsCoordIndependent i (fun x ↦ h₁ x + h₂ x) :=
  fun x v ↦ by simp only [hh₁ x v, hh₂ x v]

/-- Pointwise subtraction preserves `IsCoordIndependent i`. -/
theorem IsCoordIndependent.sub {i : Fin n} {h₁ h₂ : (Fin n → ℝ) → ℝ}
    (hh₁ : IsCoordIndependent i h₁) (hh₂ : IsCoordIndependent i h₂) :
    IsCoordIndependent i (fun x ↦ h₁ x - h₂ x) :=
  fun x v ↦ by simp only [hh₁ x v, hh₂ x v]

/-- Pointwise negation preserves `IsCoordIndependent i`. -/
theorem IsCoordIndependent.neg {i : Fin n} {h : (Fin n → ℝ) → ℝ}
    (hh : IsCoordIndependent i h) :
    IsCoordIndependent i (fun x ↦ -h x) :=
  fun x v ↦ by simp only [hh x v]

/-- Scalar multiplication preserves `IsCoordIndependent i`. -/
theorem IsCoordIndependent.const_mul {i : Fin n} {h : (Fin n → ℝ) → ℝ} (c : ℝ)
    (hh : IsCoordIndependent i h) :
    IsCoordIndependent i (fun x ↦ c * h x) :=
  fun x v ↦ by simp only [hh x v]

/-- Pointwise multiplication preserves `IsCoordIndependent i`. -/
theorem IsCoordIndependent.mul {i : Fin n} {h₁ h₂ : (Fin n → ℝ) → ℝ}
    (hh₁ : IsCoordIndependent i h₁) (hh₂ : IsCoordIndependent i h₂) :
    IsCoordIndependent i (fun x ↦ h₁ x * h₂ x) :=
  fun x v ↦ by simp only [hh₁ x v, hh₂ x v]

/-- Any function independent of coordinate `i` has vanishing `i`-th partial derivative
everywhere. -/
theorem IsCoordIndependent.partialDeriv_eq_zero {i : Fin n} {h : (Fin n → ℝ) → ℝ}
    (hh : IsCoordIndependent i h) (x : Fin n → ℝ) :
    partialDeriv i h x = 0 := by
  by_cases hdiff : DifferentiableAt ℝ h x
  · let φ : ℝ → Fin n → ℝ := fun s ↦ Function.update x i (x i + s)
    have hφ0 : φ 0 = x := by simp [φ]
    have hφ : HasDerivAt φ (Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ)) 0 := by
      rw [hasDerivAt_pi]
      intro j
      by_cases hji : j = i
      · subst hji
        simpa only [φ, Function.update_self, Pi.single_eq_same] using
          (hasDerivAt_id' (0 : ℝ)).const_add (x j)
      · simpa only [φ, Function.update_of_ne hji, Pi.single_eq_of_ne hji] using
          hasDerivAt_const (0 : ℝ) (x j)
    have hcomp := (hφ0.symm ▸ hdiff.hasFDerivAt).comp_hasDerivAt 0 hφ
    have hconst : h ∘ φ = fun _ : ℝ ↦ h x := funext fun s ↦ hh x (x i + s)
    rw [hconst] at hcomp
    have hd := hcomp.unique (hasDerivAt_const (0 : ℝ) (h x))
    rwa [hφ0, ← partialDeriv_apply] at hd
  · simp [partialDeriv_apply, fderiv_zero_of_not_differentiableAt hdiff]

/-- Second-order oscillator decomposition of an autonomous vector field `f` into mode-frequency
functions `g` and coordinate-independent mode-forcing functions `h`:
$(\mathcal{A}f)_i(x) = -x_i\,g_i(x) + h_i(x)$ with `IsCoordIndependent i (h i)` for all `i`. -/
@[expose] def IsOscillatorDecomp (f : (Fin n → ℝ) → Fin n → ℝ)
    (g h : Fin n → (Fin n → ℝ) → ℝ) : Prop :=
  (∀ i, IsCoordIndependent i (h i)) ∧
    ∀ i x, secondOrderField f x i = -(x i) * g i x + h i x

/-- Definitional equality for `PaperLib.Dynamics.IsOscillatorDecomp`. -/
theorem isOscillatorDecomp_def (f : (Fin n → ℝ) → Fin n → ℝ)
    (g h : Fin n → (Fin n → ℝ) → ℝ) :
    IsOscillatorDecomp f g h =
      ((∀ i, IsCoordIndependent i (h i)) ∧
        ∀ i x, secondOrderField f x i = -(x i) * g i x + h i x) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsOscillatorDecomp`. -/
@[grind =]
theorem isOscillatorDecomp_iff {f : (Fin n → ℝ) → Fin n → ℝ}
    {g h : Fin n → (Fin n → ℝ) → ℝ} :
    IsOscillatorDecomp f g h ↔
      (∀ i, IsCoordIndependent i (h i)) ∧
        ∀ i x, secondOrderField f x i = -(x i) * g i x + h i x := Iff.rfl

/-- Canonical mode-forcing function of `f` in mode `i`, obtained by restricting
`secondOrderField f · i` to the hyperplane `x i = 0`. -/
@[expose] noncomputable def oscillatorForcing (f : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  secondOrderField f (Function.update x i 0) i

/-- Definitional equality for `PaperLib.Dynamics.oscillatorForcing`. -/
theorem oscillatorForcing_def (f : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) :
    oscillatorForcing f i = fun x ↦ secondOrderField f (Function.update x i 0) i := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.oscillatorForcing`. -/
@[simp, grind =]
theorem oscillatorForcing_apply (f : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    oscillatorForcing f i x = secondOrderField f (Function.update x i 0) i := rfl

/-- Canonical Hadamard integral mode-frequency function of `f` in mode `i`:
$g_i(x) = -\int_0^1 \partial_i (\mathcal{A}f)_i(x[i \mapsto s x_i])\,\mathrm{d}s$. -/
@[expose] noncomputable def oscillatorFreq (f : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  -∫ s in (0 : ℝ)..1,
    partialDeriv i (fun y ↦ secondOrderField f y i) (Function.update x i (s * x i))

/-- Definitional equality for `PaperLib.Dynamics.oscillatorFreq`. -/
theorem oscillatorFreq_def (f : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) :
    oscillatorFreq f i = fun x ↦ -∫ s in (0 : ℝ)..1,
      partialDeriv i (fun y ↦ secondOrderField f y i) (Function.update x i (s * x i)) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.oscillatorFreq`. -/
@[simp, grind =]
theorem oscillatorFreq_apply (f : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    oscillatorFreq f i x = -∫ s in (0 : ℝ)..1,
      partialDeriv i (fun y ↦ secondOrderField f y i) (Function.update x i (s * x i)) := rfl

/-- `oscillatorForcing f i` is always independent of coordinate `i`. -/
theorem isCoordIndependent_oscillatorForcing (f : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) :
    IsCoordIndependent i (oscillatorForcing f i) :=
  fun x v ↦ by simp only [oscillatorForcing_apply, Function.update_idem]

/-- In every oscillator decomposition `(g, h)` of `f`, the forcing term `h i x` equals
`oscillatorForcing f i x`. -/
theorem IsOscillatorDecomp.eq_oscillatorForcing {f : (Fin n → ℝ) → Fin n → ℝ}
    {g h : Fin n → (Fin n → ℝ) → ℝ} (hd : IsOscillatorDecomp f g h) (i : Fin n)
    (x : Fin n → ℝ) :
    h i x = oscillatorForcing f i x := by
  have h0 := hd.2 i (Function.update x i 0)
  rw [Function.update_self, neg_zero, zero_mul, zero_add, (hd.1 i).update_zero x] at h0
  exact h0.symm

/-- Functional equality `h = oscillatorForcing f` for any oscillator decomposition `(g, h)`. -/
theorem IsOscillatorDecomp.forcing_eq {f : (Fin n → ℝ) → Fin n → ℝ}
    {g h : Fin n → (Fin n → ℝ) → ℝ} (hd : IsOscillatorDecomp f g h) :
    h = oscillatorForcing f :=
  funext fun i ↦ funext fun x ↦ hd.eq_oscillatorForcing i x

/-- Unconditional uniqueness of the forcing family `h` across all oscillator decompositions of
`f`. -/
theorem IsOscillatorDecomp.forcing_unique {f : (Fin n → ℝ) → Fin n → ℝ}
    {g₁ h₁ g₂ h₂ : Fin n → (Fin n → ℝ) → ℝ} (hd₁ : IsOscillatorDecomp f g₁ h₁)
    (hd₂ : IsOscillatorDecomp f g₂ h₂) : h₁ = h₂ :=
  hd₁.forcing_eq.trans hd₂.forcing_eq.symm

/-- Off the hyperplane `x i = 0`, any two oscillator decompositions of `f` agree on `g i x`. -/
theorem IsOscillatorDecomp.freq_eq_of_ne_zero {f : (Fin n → ℝ) → Fin n → ℝ}
    {g₁ h₁ g₂ h₂ : Fin n → (Fin n → ℝ) → ℝ} (hd₁ : IsOscillatorDecomp f g₁ h₁)
    (hd₂ : IsOscillatorDecomp f g₂ h₂) {i : Fin n} {x : Fin n → ℝ} (hx : x i ≠ 0) :
    g₁ i x = g₂ i x := by
  have hh : h₁ i x = h₂ i x := by rw [hd₁.forcing_unique hd₂]
  have heq : -(x i) * g₁ i x + h₁ i x = -(x i) * g₂ i x + h₂ i x :=
    (hd₁.2 i x).symm.trans (hd₂.2 i x)
  rw [hh, add_left_inj] at heq
  exact mul_left_cancel₀ (neg_ne_zero.mpr hx) heq

private lemma tendsto_update_inv_succ_of_eq_zero {i : Fin n} {x : Fin n → ℝ} (hx : x i = 0) :
    Tendsto (fun k : ℕ ↦ Function.update x i (1 / ((k : ℝ) + 1))) atTop (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro j
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self, hx]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · simp only [Function.update_of_ne hji]
    exact tendsto_const_nhds

/-- Uniqueness of continuous oscillator decompositions: if `(g₁, h₁)` and `(g₂, h₂)` decompose `f`,
then `h₁ = h₂` unconditionally, and if `g₁ i` and `g₂ i` are continuous for all `i`, then
`g₁ = g₂`. -/
theorem IsOscillatorDecomp.eq_of_continuous {f : (Fin n → ℝ) → Fin n → ℝ}
    {g₁ h₁ g₂ h₂ : Fin n → (Fin n → ℝ) → ℝ} (hd₁ : IsOscillatorDecomp f g₁ h₁)
    (hd₂ : IsOscillatorDecomp f g₂ h₂) (hg₁ : ∀ i, Continuous (g₁ i))
    (hg₂ : ∀ i, Continuous (g₂ i)) : g₁ = g₂ ∧ h₁ = h₂ := by
  refine ⟨funext fun i ↦ funext fun x ↦ ?_, hd₁.forcing_unique hd₂⟩
  by_cases hx : x i = 0
  · let y : ℕ → Fin n → ℝ := fun k ↦ Function.update x i (1 / ((k : ℝ) + 1))
    have hy_tend : Tendsto y atTop (𝓝 x) := tendsto_update_inv_succ_of_eq_zero hx
    have hy_eq : ∀ k : ℕ, g₁ i (y k) = g₂ i (y k) := fun k ↦ by
      refine hd₁.freq_eq_of_ne_zero hd₂ ?_
      simp only [y, Function.update_self]
      exact one_div_ne_zero (by positivity)
    have ht₁ : Tendsto (fun k ↦ g₁ i (y k)) atTop (𝓝 (g₁ i x)) :=
      ((hg₁ i).continuousAt.tendsto).comp hy_tend
    have ht₂ : Tendsto (fun k ↦ g₁ i (y k)) atTop (𝓝 (g₂ i x)) := by
      simpa only [Function.comp_def, hy_eq] using ((hg₂ i).continuousAt.tendsto).comp hy_tend
    exact tendsto_nhds_unique ht₁ ht₂
  · exact hd₁.freq_eq_of_ne_zero hd₂ hx

private lemma continuous_update_ray (i : Fin n) :
    Continuous (fun p : (Fin n → ℝ) × ℝ ↦ Function.update p.1 i (p.2 * p.1 i)) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self]
    exact continuous_snd.mul ((continuous_apply j).comp continuous_fst)
  · simp only [Function.update_of_ne hji]
    exact (continuous_apply j).comp continuous_fst

private lemma continuous_partialDeriv_secondOrderField {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin n) :
    Continuous (partialDeriv i (fun y ↦ secondOrderField f y i)) := by
  have hS : ContDiff ℝ 1 (fun y ↦ secondOrderField f y i) :=
    contDiff_secondOrderField_apply hf i
  exact (hS.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- For a `C^2` vector field `f`, the Hadamard integrand defining `oscillatorFreq f i x` is
interval-integrable on `[0, 1]`. -/
theorem intervalIntegrable_oscillatorFreq_integrand {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin n) (x : Fin n → ℝ) :
    IntervalIntegrable
      (fun s : ℝ ↦ partialDeriv i (fun y ↦ secondOrderField f y i)
        (Function.update x i (s * x i)))
      MeasureTheory.volume 0 1 := by
  have hcont : Continuous (fun s : ℝ ↦
      partialDeriv i (fun y ↦ secondOrderField f y i) (Function.update x i (s * x i))) :=
    (continuous_partialDeriv_secondOrderField hf i).comp
      ((continuous_update_ray i).comp (continuous_const.prodMk continuous_id))
  exact hcont.intervalIntegrable 0 1

/-- For a `C^2` autonomous vector field `f`, each `oscillatorFreq f i` is continuous. -/
theorem continuous_oscillatorFreq {f : (Fin n → ℝ) → Fin n → ℝ} (hf : ContDiff ℝ 2 f)
    (i : Fin n) : Continuous (oscillatorFreq f i) := by
  rw [oscillatorFreq_def]
  have hjoint : Continuous (Function.uncurry fun (x : Fin n → ℝ) (s : ℝ) ↦
      partialDeriv i (fun y ↦ secondOrderField f y i) (Function.update x i (s * x i))) :=
    (continuous_partialDeriv_secondOrderField hf i).comp (continuous_update_ray i)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1).neg

/-- For a `C^2` autonomous vector field `f`, each `oscillatorForcing f i` is continuous. -/
theorem continuous_oscillatorForcing {f : (Fin n → ℝ) → Fin n → ℝ} (hf : ContDiff ℝ 2 f)
    (i : Fin n) : Continuous (oscillatorForcing f i) := by
  rw [oscillatorForcing_def]
  have hupd : Continuous (fun x : Fin n → ℝ ↦ Function.update x i 0) := by
    refine continuous_pi fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; exact continuous_const
    · simp only [Function.update_of_ne hji]; exact continuous_apply j
  exact (contDiff_secondOrderField_apply hf i).continuous.comp hupd

/-- Hadamard oscillator decomposition theorem: for any `C^2` autonomous vector field `f`,
`(oscillatorFreq f, oscillatorForcing f)` is a second-order oscillator decomposition of `f`. -/
theorem isOscillatorDecomp_oscillatorFreq {f : (Fin n → ℝ) → Fin n → ℝ} (hf : ContDiff ℝ 2 f) :
    IsOscillatorDecomp f (oscillatorFreq f) (oscillatorForcing f) := by
  refine ⟨isCoordIndependent_oscillatorForcing f, fun i x ↦ ?_⟩
  let S : (Fin n → ℝ) → ℝ := fun y ↦ secondOrderField f y i
  have hS_diff : Differentiable ℝ S :=
    (contDiff_secondOrderField_apply hf i).differentiable one_ne_zero
  let γ : ℝ → Fin n → ℝ := fun s ↦ Function.update x i (s * x i)
  have hγ : ∀ s : ℝ, HasDerivAt γ ((x i) • Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ)) s :=
    fun s ↦ by
      rw [hasDerivAt_pi]
      intro j
      by_cases hji : j = i
      · subst hji
        have hid : HasDerivAt (fun τ : ℝ ↦ τ • x j) ((1 : ℝ) • x j) s :=
          (hasDerivAt_id' s).smul_const (x j)
        simpa only [γ, Function.update_self, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one, one_mul] using hid
      · simpa only [γ, Function.update_of_ne hji, Pi.smul_apply, Pi.single_eq_of_ne hji,
          smul_zero] using hasDerivAt_const s (x j)
  have hSγ : ∀ s : ℝ, HasDerivAt (fun τ ↦ S (γ τ)) (x i * partialDeriv i S (γ s)) s := fun s ↦ by
    have hc := (hS_diff (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)
    rw [map_smul, smul_eq_mul, ← partialDeriv_apply] at hc
    exact hc
  have hint : IntervalIntegrable (fun s : ℝ ↦ x i * partialDeriv i S (γ s))
      MeasureTheory.volume 0 1 :=
    (intervalIntegrable_oscillatorFreq_integrand hf i x).const_mul (x i)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hSγ s) hint
  have hγ1 : γ 1 = x := by simp [γ]
  have hγ0 : γ 0 = Function.update x i 0 := by simp [γ]
  rw [hγ1, hγ0, intervalIntegral.integral_const_mul] at hftc
  simp only [oscillatorFreq_apply, oscillatorForcing_apply, S, γ] at hftc ⊢
  linarith

/-- Existence of a continuous second-order oscillator decomposition for any `C^2` autonomous
vector field on `Fin n → ℝ`. -/
theorem exists_continuous_isOscillatorDecomp_of_contDiff {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ContDiff ℝ 2 f) :
    ∃ g h : Fin n → (Fin n → ℝ) → ℝ,
      (∀ i, Continuous (g i)) ∧ (∀ i, Continuous (h i)) ∧ IsOscillatorDecomp f g h :=
  ⟨oscillatorFreq f, oscillatorForcing f, continuous_oscillatorFreq hf,
    continuous_oscillatorForcing hf, isOscillatorDecomp_oscillatorFreq hf⟩

/-- Existence and uniqueness of a continuous second-order oscillator decomposition `(g, h)` for any
`C^2` autonomous vector field `f`. -/
theorem existsUnique_continuous_isOscillatorDecomp_of_contDiff {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ContDiff ℝ 2 f) :
    ∃! p : (Fin n → (Fin n → ℝ) → ℝ) × (Fin n → (Fin n → ℝ) → ℝ),
      (∀ i, Continuous (p.1 i)) ∧ (∀ i, Continuous (p.2 i)) ∧ IsOscillatorDecomp f p.1 p.2 := by
  refine ⟨(oscillatorFreq f, oscillatorForcing f),
    ⟨continuous_oscillatorFreq hf, continuous_oscillatorForcing hf,
      isOscillatorDecomp_oscillatorFreq hf⟩, ?_⟩
  rintro ⟨g, h⟩ ⟨hg, _, hd⟩
  have heq := hd.eq_of_continuous (isOscillatorDecomp_oscillatorFreq hf) hg
    (continuous_oscillatorFreq hf)
  exact Prod.ext heq.1 heq.2

end OscillatorDecomp

/-! ### Non-autonomous `(n + 1)`-dimensional clock suspension and pairwise alignment count -/

section NonautClockSuspension

variable {n : ℕ}

/-- The `(n + 1)`-dimensional autonomous clock suspension of a non-autonomous vector field
`f : ℝ → (Fin n → ℝ) → Fin n → ℝ`, adjoining `x_{n+1} = t` as `Fin.last n` with velocity `1`. -/
@[expose] def nonautClockField (f : ℝ → (Fin n → ℝ) → Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  Fin.snoc (f (y (Fin.last n)) (Fin.init y)) 1

/-- Definitional equality for `PaperLib.Dynamics.nonautClockField`. -/
theorem nonautClockField_def (f : ℝ → (Fin n → ℝ) → Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    nonautClockField f y = Fin.snoc (f (y (Fin.last n)) (Fin.init y)) 1 := rfl

/-- Evaluation of `PaperLib.Dynamics.nonautClockField` on `Fin.snoc x t`. -/
@[simp, grind =]
theorem nonautClockField_snoc (f : ℝ → (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    nonautClockField f (Fin.snoc x t) = Fin.snoc (f t x) 1 := by
  simp [nonautClockField]

/-- Spatial coordinate evaluation (`i.castSucc`) of `PaperLib.Dynamics.nonautClockField`. -/
@[simp, grind =]
theorem nonautClockField_castSucc (f : ℝ → (Fin n → ℝ) → Fin n → ℝ) (y : Fin (n + 1) → ℝ)
    (i : Fin n) :
    nonautClockField f y i.castSucc = f (y (Fin.last n)) (Fin.init y) i := by
  simp [nonautClockField]

/-- Clock coordinate evaluation (`Fin.last n`) of `PaperLib.Dynamics.nonautClockField`. -/
@[simp, grind =]
theorem nonautClockField_last (f : ℝ → (Fin n → ℝ) → Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    nonautClockField f y (Fin.last n) = 1 := by
  simp [nonautClockField]

/-- Pointwise trajectory lift equivalence: `s ↦ Fin.snoc (x s) s` has derivative
`nonautClockField f (Fin.snoc (x t) t)` at `t` iff `x` has derivative `f t (x t)` at `t`. -/
theorem hasDerivAt_snoc_nonautClockField_iff (f : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ Fin.snoc (x s) s) (nonautClockField f (Fin.snoc (x t) t)) t ↔
      HasDerivAt x (f t (x t)) t := by
  rw [nonautClockField_snoc, hasDerivAt_pi, hasDerivAt_pi]
  constructor
  · intro h i
    simpa only [Fin.snoc_castSucc] using h i.castSucc
  · intro h k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simpa only [Fin.snoc_last] using hasDerivAt_id' t
    · simpa only [Fin.snoc_castSucc] using h i

/-- Global trajectory lift equivalence between `x' = f t (x t)` on `Fin n → ℝ` and the autonomous
clock-suspended ODE `y' = nonautClockField f y` along `t ↦ Fin.snoc (x t) t`. -/
theorem forall_hasDerivAt_snoc_nonautClockField_iff (f : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) :
    (∀ t, HasDerivAt (fun s ↦ Fin.snoc (x s) s) (nonautClockField f (Fin.snoc (x t) t)) t) ↔
      ∀ t, HasDerivAt x (f t (x t)) t :=
  forall_congr' (hasDerivAt_snoc_nonautClockField_iff f x)

/-- The clock coordinate `Fin.last n` of `secondOrderField (nonautClockField f)` vanishes
identically. -/
@[grind =]
theorem secondOrderField_nonautClockField_last (f : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (y : Fin (n + 1) → ℝ) :
    secondOrderField (nonautClockField f) y (Fin.last n) = 0 := by
  simp only [secondOrderField_apply, nonautClockField_last, partialDeriv_const, mul_zero,
    Finset.sum_const_zero]

/-- Fréchet differentiability of `y ↦ nonautClockField f y i.castSucc` at `Fin.snoc x t` is
equivalent to joint Fréchet differentiability of `(s, z) ↦ f s z i` at `(t, x)`. -/
theorem differentiableAt_nonautClockField_castSucc_iff (f : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    DifferentiableAt ℝ (fun y ↦ nonautClockField f y i.castSucc) (Fin.snoc x t) ↔
      DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ f p.1 p.2 i) (t, x) := by
  constructor
  · intro hf
    have hφ : DifferentiableAt ℝ
        (fun p : ℝ × (Fin n → ℝ) ↦ Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1) (t, x) := by
      rw [differentiableAt_pi]
      intro k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simpa only [Fin.snoc_last] using (by fun_prop : DifferentiableAt ℝ Prod.fst (t, x))
      · simpa only [Fin.snoc_castSucc] using
          (by fun_prop : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ p.2 j) (t, x))
    have hcomp := hf.comp (t, x) hφ
    simpa only [Function.comp_def, nonautClockField_castSucc, Fin.snoc_last, Fin.init_snoc]
      using hcomp
  · intro hf
    let y₀ : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) x t
    have hψ : DifferentiableAt ℝ (fun y : Fin (n + 1) → ℝ ↦ (y (Fin.last n), Fin.init y)) y₀ :=
      (differentiableAt_apply (𝕜 := ℝ) (Fin.last n) y₀).prodMk
        (differentiableAt_pi.mpr fun j ↦ by
          simpa only [Fin.init_def] using differentiableAt_apply (𝕜 := ℝ) j.castSucc y₀)
    have hψ_eq : (fun y : Fin (n + 1) → ℝ ↦ (y (Fin.last n), Fin.init y)) y₀ = (t, x) := by
      simp [y₀]
    have hcomp := (hψ_eq ▸ hf).comp y₀ hψ
    simpa only [Function.comp_def, nonautClockField_castSucc, y₀] using hcomp

/-- Global Fréchet differentiability of `nonautClockField f` on `Fin (n + 1) → ℝ` is equivalent
to joint Fréchet differentiability of `(t, x) ↦ f t x` on `ℝ × (Fin n → ℝ)`. -/
theorem differentiable_nonautClockField_iff (f : ℝ → (Fin n → ℝ) → Fin n → ℝ) :
    Differentiable ℝ (nonautClockField f) ↔
      Differentiable ℝ (fun p : ℝ × (Fin n → ℝ) ↦ f p.1 p.2) := by
  constructor
  · intro hF ⟨t, x⟩
    rw [differentiableAt_pi]
    intro i
    exact (differentiableAt_nonautClockField_castSucc_iff f x t i).mp
      (differentiableAt_pi.mp (hF (Fin.snoc x t)) i.castSucc)
  · intro hf y
    rw [differentiableAt_pi]
    intro k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [nonautClockField_last]
      exact differentiableAt_const 1
    · rw [← Fin.snoc_init_self y]
      exact (differentiableAt_nonautClockField_castSucc_iff f (Fin.init y) (y (Fin.last n)) i).mpr
        (differentiableAt_pi.mp (hf (y (Fin.last n), Fin.init y)) i)

/-- Spatial partial derivative (`j.castSucc`) of the `i.castSucc` component of
`nonautClockField f` at `Fin.snoc x t`. -/
theorem partialDeriv_nonautClockField_snoc_castSucc_castSucc
    {f : ℝ → (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ} {t : ℝ} {i : Fin n}
    (hf : DifferentiableAt ℝ (fun y ↦ nonautClockField f y i.castSucc) (Fin.snoc x t))
    (j : Fin n) :
    partialDeriv j.castSucc (fun y ↦ nonautClockField f y i.castSucc) (Fin.snoc x t) =
      partialDeriv j (fun z ↦ f t z i) x := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    ContinuousLinearMap.pi fun k : Fin (n + 1) ↦
      Fin.lastCases (motive := fun _ ↦ (Fin n → ℝ) →L[ℝ] ℝ) 0
        (fun m ↦ ContinuousLinearMap.proj m) k
  have hι : HasFDerivAt (fun z : Fin n → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) z t) L x := by
    rw [hasFDerivAt_pi]
    intro k
    refine Fin.lastCases ?_ (fun m ↦ ?_) k
    · simpa only [L, Fin.snoc_last, ContinuousLinearMap.pi_apply, Fin.lastCases_last]
        using hasFDerivAt_const (𝕜 := ℝ) t x
    · simpa only [L, Fin.snoc_castSucc, ContinuousLinearMap.pi_apply, Fin.lastCases_castSucc]
        using hasFDerivAt_apply (𝕜 := ℝ) m x
  have hcomp := hf.hasFDerivAt.comp x hι
  have heval := congrArg (fun M ↦ M (Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ))) hcomp.fderiv
  have hvec : L (Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ)) =
      Pi.single (M := fun _ : Fin (n + 1) ↦ ℝ) j.castSucc (1 : ℝ) := by
    ext k
    refine Fin.lastCases ?_ (fun m ↦ ?_) k
    · simp [L]
    · simp [L, Pi.single_apply, Fin.castSucc_inj]
  have hfn : ((fun y ↦ nonautClockField f y i.castSucc) ∘
      fun z : Fin n → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) z t) = fun z ↦ f t z i := by
    funext z; simp
  rw [hfn] at heval
  simpa only [partialDeriv_apply, ContinuousLinearMap.comp_apply, hvec] using heval.symm

/-- Clock partial derivative (`Fin.last n`) of the `i.castSucc` component of `nonautClockField f`
at `Fin.snoc x t`. -/
theorem partialDeriv_nonautClockField_snoc_castSucc_last
    {f : ℝ → (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ} {t : ℝ} {i : Fin n}
    (hf : DifferentiableAt ℝ (fun y ↦ nonautClockField f y i.castSucc) (Fin.snoc x t)) :
    partialDeriv (Fin.last n) (fun y ↦ nonautClockField f y i.castSucc) (Fin.snoc x t) =
      deriv (fun s ↦ f s x i) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x s)
      (Pi.single (M := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n) (1 : ℝ)) t := by
    rw [hasDerivAt_pi]
    intro k
    refine Fin.lastCases ?_ (fun m ↦ ?_) k
    · simpa only [Fin.snoc_last, Pi.single_eq_same] using hasDerivAt_id' t
    · simpa only [Fin.snoc_castSucc, Pi.single_eq_of_ne (Fin.castSucc_ne_last m)]
        using hasDerivAt_const t (x m)
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt t hline
  have hfn : ((fun y ↦ nonautClockField f y i.castSucc) ∘
      Fin.snoc (α := fun _ ↦ ℝ) x) = fun s ↦ f s x i := by
    funext s; simp
  rw [hfn] at hcomp
  simpa only [partialDeriv_apply] using hcomp.deriv.symm

/-- Second-order reduction for non-autonomous clock suspensions: when the `i`-th suspended
component is Fréchet differentiable at `Fin.snoc x t`,
`secondOrderField (nonautClockField f) (Fin.snoc x t) i.castSucc` splits into the frozen-time
spatial acceleration plus the explicit time derivative `deriv (fun s ↦ f s x i) t`. -/
theorem secondOrderField_nonautClockField_snoc_castSucc {f : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {x : Fin n → ℝ} {t : ℝ} {i : Fin n}
    (hf : DifferentiableAt ℝ (fun y ↦ nonautClockField f y i.castSucc) (Fin.snoc x t)) :
    secondOrderField (nonautClockField f) (Fin.snoc x t) i.castSucc =
      (∑ j : Fin n, f t x j * partialDeriv j (fun z ↦ f t z i) x) +
        deriv (fun s ↦ f s x i) t := by
  rw [secondOrderField_apply, Fin.sum_univ_castSucc]
  simp only [nonautClockField_snoc, Fin.snoc_castSucc, Fin.snoc_last, one_mul,
    partialDeriv_nonautClockField_snoc_castSucc_last hf]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦
    congrArg (f t x j * ·) (partialDeriv_nonautClockField_snoc_castSucc_castSucc hf j)

/-- Extending spatial mode families `g₀, h₀ : Fin n → (Fin (n + 1) → ℝ) → ℝ` by `0` in the clock
mode `Fin.last n` yields an oscillator decomposition of `nonautClockField f`. -/
theorem isOscillatorDecomp_nonautClockField_snoc {f : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {g₀ h₀ : Fin n → (Fin (n + 1) → ℝ) → ℝ}
    (hcoord : ∀ i : Fin n, IsCoordIndependent i.castSucc (h₀ i))
    (hdec : ∀ (i : Fin n) (y : Fin (n + 1) → ℝ),
      secondOrderField (nonautClockField f) y i.castSucc =
        -(y i.castSucc) * g₀ i y + h₀ i y) :
    IsOscillatorDecomp (nonautClockField f) (Fin.snoc g₀ 0) (Fin.snoc h₀ 0) := by
  refine ⟨fun k ↦ ?_, fun k y ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [Fin.snoc_last]; exact fun _ _ ↦ rfl
    · simpa only [Fin.snoc_castSucc] using hcoord i
  · refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp
    · simpa only [Fin.snoc_castSucc] using hdec i y

/-- Variant of `isOscillatorDecomp_nonautClockField_snoc` stated on `Fin.snoc x t`. -/
theorem isOscillatorDecomp_nonautClockField_snoc_of_snoc {f : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {g₀ h₀ : Fin n → (Fin (n + 1) → ℝ) → ℝ}
    (hcoord : ∀ i : Fin n, IsCoordIndependent i.castSucc (h₀ i))
    (hdec : ∀ (i : Fin n) (x : Fin n → ℝ) (t : ℝ),
      secondOrderField (nonautClockField f) (Fin.snoc x t) i.castSucc =
        -(x i) * g₀ i (Fin.snoc x t) + h₀ i (Fin.snoc x t)) :
    IsOscillatorDecomp (nonautClockField f) (Fin.snoc g₀ 0) (Fin.snoc h₀ 0) := by
  refine isOscillatorDecomp_nonautClockField_snoc hcoord fun i y ↦ ?_
  have hy := hdec i (Fin.init y) (y (Fin.last n))
  rwa [Fin.snoc_init_self, Fin.init_def] at hy

/-- In any oscillator decomposition `(G, H)` of `nonautClockField f`, the clock-mode forcing
`H (Fin.last n)` vanishes identically. -/
theorem IsOscillatorDecomp.nonautClockField_forcing_last {f : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {G H : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hd : IsOscillatorDecomp (nonautClockField f) G H) :
    H (Fin.last n) = 0 := by
  ext y
  rw [hd.eq_oscillatorForcing, oscillatorForcing_apply, secondOrderField_nonautClockField_last,
    Pi.zero_apply]

/-- In any oscillator decomposition `(G, H)` of `nonautClockField f`, `G (Fin.last n) y = 0`
whenever `y (Fin.last n) ≠ 0`. -/
theorem IsOscillatorDecomp.nonautClockField_freq_last_of_ne_zero
    {f : ℝ → (Fin n → ℝ) → Fin n → ℝ} {G H : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hd : IsOscillatorDecomp (nonautClockField f) G H) {y : Fin (n + 1) → ℝ}
    (hy : y (Fin.last n) ≠ 0) :
    G (Fin.last n) y = 0 := by
  have hlast := hd.2 (Fin.last n) y
  rw [secondOrderField_nonautClockField_last, hd.nonautClockField_forcing_last, Pi.zero_apply,
    add_zero] at hlast
  exact (mul_eq_zero.mp hlast.symm).resolve_left (neg_ne_zero.mpr hy)

/-- In any oscillator decomposition `(G, H)` of `nonautClockField f` whose clock-mode frequency
`G (Fin.last n)` is continuous, `G (Fin.last n) = 0` identically. -/
theorem IsOscillatorDecomp.nonautClockField_freq_last_of_continuous
    {f : ℝ → (Fin n → ℝ) → Fin n → ℝ} {G H : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hd : IsOscillatorDecomp (nonautClockField f) G H) (hG : Continuous (G (Fin.last n))) :
    G (Fin.last n) = 0 := by
  ext y
  by_cases hy : y (Fin.last n) = 0
  · let z : ℕ → Fin (n + 1) → ℝ := fun k ↦ Function.update y (Fin.last n) (1 / ((k : ℝ) + 1))
    have hz_tend : Tendsto z atTop (𝓝 y) := tendsto_update_inv_succ_of_eq_zero hy
    have hz_zero : ∀ k : ℕ, G (Fin.last n) (z k) = 0 := fun k ↦
      hd.nonautClockField_freq_last_of_ne_zero (by
        simp only [z, Function.update_self]
        exact one_div_ne_zero (by positivity))
    have ht₁ : Tendsto (fun k ↦ G (Fin.last n) (z k)) atTop (𝓝 (G (Fin.last n) y)) :=
      hG.continuousAt.tendsto.comp hz_tend
    have ht₂ : Tendsto (fun k ↦ G (Fin.last n) (z k)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [hz_zero] using (tendsto_const_nhds (x := (0 : ℝ)))
    exact tendsto_nhds_unique ht₁ ht₂
  · exact hd.nonautClockField_freq_last_of_ne_zero hy

private lemma norm_snoc_eq_norm_prod (x : Fin n → ℝ) (t : ℝ) :
    ‖Fin.snoc (α := fun _ ↦ ℝ) x t‖ = ‖(t, x)‖ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (t, x))).mpr fun k ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simpa only [Fin.snoc_last, Prod.norm_def] using le_max_left ‖t‖ ‖x‖
    · simpa only [Fin.snoc_castSucc, Prod.norm_def] using
        (norm_le_pi_norm x i).trans (le_max_right ‖t‖ ‖x‖)
  · rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · simpa only [Fin.snoc_last] using
        norm_le_pi_norm (Fin.snoc (α := fun _ ↦ ℝ) x t) (Fin.last n)
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
      simpa only [Fin.snoc_castSucc] using
        norm_le_pi_norm (Fin.snoc (α := fun _ ↦ ℝ) x t) i.castSucc

private lemma dist_snoc_eq_dist_prod (x₁ x₂ : Fin n → ℝ) (t₁ t₂ : ℝ) :
    dist (Fin.snoc (α := fun _ ↦ ℝ) x₁ t₁) (Fin.snoc (α := fun _ ↦ ℝ) x₂ t₂) =
      dist (t₁, x₁) (t₂, x₂) := by
  have hsub : Fin.snoc (α := fun _ ↦ ℝ) x₁ t₁ - Fin.snoc (α := fun _ ↦ ℝ) x₂ t₂ =
      Fin.snoc (α := fun _ ↦ ℝ) (x₁ - x₂) (t₁ - t₂) := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
  rw [dist_eq_norm, hsub, norm_snoc_eq_norm_prod]
  exact (dist_eq_norm (t₁, x₁) (t₂, x₂)).symm

/-- Because `(t, x) ↦ Fin.snoc x t` is an `ℓ^∞` isometry intertwining
`TauCeti.timeDependentSuspension f` with `nonautClockField f`, the two autonomous suspensions
have identical global Lipschitz constants for every `K : ℝ≥0`. -/
theorem lipschitzWith_nonautClockField_iff {f : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0} :
    LipschitzWith K (nonautClockField f) ↔
      LipschitzWith K (TauCeti.timeDependentSuspension f) := by
  rw [lipschitzWith_iff_dist_le_mul, lipschitzWith_iff_dist_le_mul]
  constructor
  · rintro hF ⟨t₁, x₁⟩ ⟨t₂, x₂⟩
    have h := hF (Fin.snoc x₁ t₁) (Fin.snoc x₂ t₂)
    rwa [nonautClockField_snoc, nonautClockField_snoc, dist_snoc_eq_dist_prod,
      dist_snoc_eq_dist_prod, ← TauCeti.timeDependentSuspension_apply,
      ← TauCeti.timeDependentSuspension_apply] at h
  · intro hv y₁ y₂
    rw [← Fin.snoc_init_self y₁, ← Fin.snoc_init_self y₂, nonautClockField_snoc,
      nonautClockField_snoc, dist_snoc_eq_dist_prod, dist_snoc_eq_dist_prod,
      ← TauCeti.timeDependentSuspension_apply, ← TauCeti.timeDependentSuspension_apply]
    exact hv (y₁ (Fin.last n), Fin.init y₁) (y₂ (Fin.last n), Fin.init y₂)

/-- Global Lipschitz bound for `PaperLib.Dynamics.nonautClockField`: if
`f : ℝ → (Fin n → ℝ) → Fin n → ℝ` is jointly differentiable on `ℝ × (Fin n → ℝ)` with spatial
partial derivatives bounded by `C` (`0 ≤ C`) and time derivatives bounded by `Cₜ` (`0 ≤ Cₜ`),
then `nonautClockField f` is globally `⟨(n : ℝ) * C + Cₜ, ...⟩`-Lipschitz on `Fin (n + 1) → ℝ`. -/
theorem lipschitzWith_nonautClockField_of_bounded_partialDeriv
    {f : ℝ → (Fin n → ℝ) → Fin n → ℝ} {C Cₜ : ℝ}
    (hf : Differentiable ℝ (fun p : ℝ × (Fin n → ℝ) ↦ f p.1 p.2))
    (hC : 0 ≤ C) (hCₜ : 0 ≤ Cₜ)
    (hspatial : ∀ (t : ℝ) (x : Fin n → ℝ) (i j : Fin n),
      |partialDeriv j (fun y ↦ f t y i) x| ≤ C)
    (htime : ∀ (t : ℝ) (x : Fin n → ℝ) (i : Fin n),
      |deriv (fun s ↦ f s x i) t| ≤ Cₜ) :
    LipschitzWith
      ⟨(n : ℝ) * C + Cₜ, add_nonneg (mul_nonneg (Nat.cast_nonneg n) hC) hCₜ⟩
      (nonautClockField f) := by
  have hF : Differentiable ℝ (nonautClockField f) :=
    (differentiable_nonautClockField_iff f).mpr hf
  refine lipschitzWith_of_partialDeriv_sum_le hF
    (add_nonneg (mul_nonneg (Nat.cast_nonneg n) hC) hCₜ) fun y k ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp only [nonautClockField_last, partialDeriv_const, abs_zero, Finset.sum_const_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg n) hC) hCₜ
  · rw [← Fin.snoc_init_self y, Fin.sum_univ_castSucc]
    have hdiff : DifferentiableAt ℝ (fun z ↦ nonautClockField f z i.castSucc)
        (Fin.snoc (Fin.init y) (y (Fin.last n))) := by
      rw [Fin.snoc_init_self]
      exact differentiableAt_pi.mp (hF y) i.castSucc
    rw [partialDeriv_nonautClockField_snoc_castSucc_last hdiff]
    refine add_le_add ?_ (htime (y (Fin.last n)) (Fin.init y) i)
    calc ∑ j : Fin n,
          |partialDeriv j.castSucc (fun z ↦ nonautClockField f z i.castSucc)
            (Fin.snoc (Fin.init y) (y (Fin.last n)))|
        = ∑ j : Fin n, |partialDeriv j (fun z ↦ f (y (Fin.last n)) z i) (Fin.init y)| :=
          Finset.sum_congr rfl fun j _ ↦
            congrArg abs (partialDeriv_nonautClockField_snoc_castSucc_castSucc hdiff j)
      _ ≤ ∑ _ : Fin n, C :=
          Finset.sum_le_sum fun j _ ↦ hspatial (y (Fin.last n)) (Fin.init y) i j
      _ = (n : ℝ) * C := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Global Lipschitz bound for `TauCeti.timeDependentSuspension`: if
`f : ℝ → (Fin n → ℝ) → Fin n → ℝ` is jointly differentiable on `ℝ × (Fin n → ℝ)` with spatial
partial derivatives bounded by `C` (`0 ≤ C`) and time derivatives bounded by `Cₜ` (`0 ≤ Cₜ`),
then `TauCeti.timeDependentSuspension f` is globally `⟨(n : ℝ) * C + Cₜ, ...⟩`-Lipschitz on
`ℝ × (Fin n → ℝ)`. -/
theorem lipschitzWith_timeDependentSuspension_of_bounded_partialDeriv
    {f : ℝ → (Fin n → ℝ) → Fin n → ℝ} {C Cₜ : ℝ}
    (hf : Differentiable ℝ (fun p : ℝ × (Fin n → ℝ) ↦ f p.1 p.2))
    (hC : 0 ≤ C) (hCₜ : 0 ≤ Cₜ)
    (hspatial : ∀ (t : ℝ) (x : Fin n → ℝ) (i j : Fin n),
      |partialDeriv j (fun y ↦ f t y i) x| ≤ C)
    (htime : ∀ (t : ℝ) (x : Fin n → ℝ) (i : Fin n),
      |deriv (fun s ↦ f s x i) t| ≤ Cₜ) :
    LipschitzWith
      ⟨(n : ℝ) * C + Cₜ, add_nonneg (mul_nonneg (Nat.cast_nonneg n) hC) hCₜ⟩
      (TauCeti.timeDependentSuspension f) :=
  lipschitzWith_nonautClockField_iff.mp
    (lipschitzWith_nonautClockField_of_bounded_partialDeriv hf hC hCₜ hspatial htime)

/-- Exact intertwining between the autonomous flow `TauCeti.flowOfLipschitz (nonautClockField f)`
on `Fin (n + 1) → ℝ` and the non-autonomous evolution `TauCeti.timeDependentFlow f` on
`Fin n → ℝ`: evolving `Fin.snoc x₀ t₀` for elapsed time `t - t₀` yields
`Fin.snoc (TauCeti.timeDependentFlow f hv t₀ t x₀) t`. -/
theorem flowOfLipschitz_nonautClockField_snoc {f : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {K K' : ℝ≥0} (hF : LipschitzWith K (nonautClockField f))
    (hv : LipschitzWith K' (TauCeti.timeDependentSuspension f))
    (t₀ t : ℝ) (x₀ : Fin n → ℝ) :
    TauCeti.flowOfLipschitz (nonautClockField f) hF (t - t₀) (Fin.snoc x₀ t₀) =
      Fin.snoc (TauCeti.timeDependentFlow f hv t₀ t x₀) t := by
  let γ : ℝ → Fin (n + 1) → ℝ :=
    fun s ↦ Fin.snoc (TauCeti.timeDependentFlow f hv t₀ (t₀ + s) x₀) (t₀ + s)
  have hγ : ∀ s : ℝ, HasDerivAt γ (nonautClockField f (γ s)) s := fun s ↦ by
    have hu : HasDerivAt
        (fun u ↦ Fin.snoc (TauCeti.timeDependentFlow f hv t₀ u x₀) u)
        (nonautClockField f (γ s)) (t₀ + s) :=
      (hasDerivAt_snoc_nonautClockField_iff f
        (fun u ↦ TauCeti.timeDependentFlow f hv t₀ u x₀) (t₀ + s)).mpr
        (TauCeti.hasDerivAt_timeDependentFlow f hv t₀ (t₀ + s) x₀)
    exact hu.comp_const_add t₀ s
  have heq := TauCeti.eq_flowOfLipschitz hF hγ (t - t₀)
  have h0 : γ 0 = Fin.snoc x₀ t₀ := by
    simp only [γ, add_zero, TauCeti.timeDependentFlow_self]
  have ht : γ (t - t₀) = Fin.snoc (TauCeti.timeDependentFlow f hv t₀ t x₀) t := by
    simp only [γ, add_sub_cancel]
  rw [h0, ht] at heq
  exact heq.symm

/-- Second-order chain rule along `TauCeti.timeDependentFlow`: if `(s, z) ↦ f s z i` is Fréchet
differentiable at `(t, TauCeti.timeDependentFlow f hv t₀ t x₀)`, then the velocity coordinate
`s ↦ f s (TauCeti.timeDependentFlow f hv t₀ s x₀) i` has derivative
`secondOrderField (nonautClockField f) (Fin.snoc (TauCeti.timeDependentFlow f hv t₀ t x₀) t)
i.castSucc` at `t`. -/
theorem hasDerivAt_timeDependentFlow_secondOrderField_nonautClockField
    {f : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension f))
    (t₀ : ℝ) (x₀ : Fin n → ℝ) {t : ℝ} {i : Fin n}
    (hf : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ f p.1 p.2 i)
      (t, TauCeti.timeDependentFlow f hv t₀ t x₀)) :
    HasDerivAt (fun s ↦ f s (TauCeti.timeDependentFlow f hv t₀ s x₀) i)
      (secondOrderField (nonautClockField f)
        (Fin.snoc (TauCeti.timeDependentFlow f hv t₀ t x₀) t) i.castSucc) t := by
  have hsnoc := (hasDerivAt_snoc_nonautClockField_iff f
    (fun s ↦ TauCeti.timeDependentFlow f hv t₀ s x₀) t).mpr
    (TauCeti.hasDerivAt_timeDependentFlow f hv t₀ t x₀)
  have hdiff := (differentiableAt_nonautClockField_castSucc_iff f
    (TauCeti.timeDependentFlow f hv t₀ t x₀) t i).mpr hf
  simpa only [nonautClockField_snoc, Fin.snoc_castSucc] using
    hasDerivAt_comp_eq_secondOrderField hsnoc hdiff

end NonautClockSuspension

/-! ### Ordered mode-alignment pairs and binomial count -/

section ModeAlignmentPairs

/-- The finite set of strictly ordered mode-index pairs `{(i, j) : Fin m × Fin m | i < j}`. -/
@[expose] def modeAlignmentPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.filter (fun p : Fin m × Fin m ↦ p.1 < p.2) Finset.univ

/-- Definitional equality for `PaperLib.Dynamics.modeAlignmentPairs`. -/
theorem modeAlignmentPairs_def (m : ℕ) :
    modeAlignmentPairs m = Finset.filter (fun p : Fin m × Fin m ↦ p.1 < p.2) Finset.univ := rfl

/-- Membership characterization for `PaperLib.Dynamics.modeAlignmentPairs`. -/
@[simp, grind =]
theorem mem_modeAlignmentPairs {m : ℕ} {p : Fin m × Fin m} :
    p ∈ modeAlignmentPairs m ↔ p.1 < p.2 := by
  simp [modeAlignmentPairs]

/-- Binomial identity $\binom{n + 1}{2} = \binom{n}{2} + n$ counting additional alignment pairs
under a 1-dimensional clock suspension. -/
theorem choose_succ_two (n : ℕ) : Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]

/-- Adjoining one mode increases the number of ordered mode-alignment pairs by `n`. -/
theorem card_modeAlignmentPairs_succ (n : ℕ) :
    (modeAlignmentPairs (n + 1)).card = (modeAlignmentPairs n).card + n := by
  let e₁ : Fin n × Fin n ↪ Fin (n + 1) × Fin (n + 1) :=
    ⟨fun p ↦ (p.1.castSucc, p.2.castSucc), fun p q h ↦ by
      cases p; cases q
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
      exact Prod.ext h.1 h.2⟩
  let e₂ : Fin n ↪ Fin (n + 1) × Fin (n + 1) :=
    ⟨fun i ↦ (i.castSucc, Fin.last n), fun _ _ h ↦ Fin.castSucc_inj.mp (congrArg Prod.fst h)⟩
  have hdisj : Disjoint ((modeAlignmentPairs n).map e₁) (Finset.univ.map e₂) := by
    rw [Finset.disjoint_left]
    rintro _ hp hq
    rcases Finset.mem_map.mp hp with ⟨⟨i, j⟩, _, rfl⟩
    rcases Finset.mem_map.mp hq with ⟨k, _, hk⟩
    exact Fin.castSucc_ne_last j (congrArg Prod.snd hk).symm
  have hunion : modeAlignmentPairs (n + 1) =
      (modeAlignmentPairs n).map e₁ ∪ Finset.univ.map e₂ := by
    ext ⟨a, b⟩
    simp only [mem_modeAlignmentPairs, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
      true_and, e₁, e₂]
    constructor
    · refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · intro hab
        have ha : a ≠ Fin.last n := ne_of_lt hab
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr ha
        exact Or.inr ⟨i, rfl⟩
      · intro hab
        have ha : a ≠ Fin.last n := ne_of_lt (hab.trans (Fin.castSucc_lt_last j))
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr ha
        exact Or.inl ⟨(i, j), Fin.castSucc_lt_castSucc_iff.mp hab, rfl⟩
    · rintro (⟨⟨i, j⟩, hij, heq⟩ | ⟨i, heq⟩)
      · injection heq with ha hb
        rw [← ha, ← hb]
        exact Fin.castSucc_lt_castSucc_iff.mpr hij
      · injection heq with ha hb
        rw [← ha, ← hb]
        exact Fin.castSucc_lt_last i
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_fin]

/-- Explicit `Finset.filter` form of `card_modeAlignmentPairs_succ`. -/
theorem card_filter_lt_fin_succ (n : ℕ) :
    (Finset.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2) Finset.univ).card =
      (Finset.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) Finset.univ).card + n :=
  card_modeAlignmentPairs_succ n

/-- In dimension `m`, there are exactly $\binom{m}{2}$ strictly ordered mode-alignment pairs. -/
theorem card_modeAlignmentPairs (m : ℕ) :
    (modeAlignmentPairs m).card = Nat.choose m 2 := by
  induction m with
  | zero => rfl
  | succ n ih => rw [card_modeAlignmentPairs_succ, ih, choose_succ_two]

end ModeAlignmentPairs

end PaperLib.Dynamics
