module

public import PaperLib.Dynamics.Complex.FiberedMultiCurve.Basic

import PaperLib.Dynamics.Ergodic.UniqueErgodicity
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Multi-Curve Multipliers and Lifted Linearization

Local dynamical theory for invariant multi-curves in continuous fibered polynomial skew-products
over irrational circle rotations:

1. **Multi-curve multipliers and dynamical classifications**:
   `PaperLib.Dynamics.multiCurveMultiplier`, deck-shift and unfolding-independence
   (`PaperLib.Dynamics.multiCurveMultiplier_deckShift_eq`,
   `PaperLib.Dynamics.multiCurveMultiplier_eq_of_unfolding`), and attracting, repelling,
   indifferent, and super-attracting multi-curves (`PaperLib.Dynamics.IsAttractingMultiCurve`,
   `PaperLib.Dynamics.IsRepellingMultiCurve`, `PaperLib.Dynamics.IsIndifferentMultiCurve`,
   `PaperLib.Dynamics.IsSuperAttractingMultiCurve`).
2. **Lifted affine linearization over irrational rotations**: Kronecker–Weyl Birkhoff telescoping
   linearization for attracting and repelling invariant $n$-curves
   (`PaperLib.Dynamics.exists_lifted_affine_conjugacy_attracting`,
   `PaperLib.Dynamics.exists_lifted_affine_conjugacy_repelling`) and the $n = 1$ invariant-curve
   cases (`PaperLib.Dynamics.exists_affine_conjugacy_attracting`,
   `PaperLib.Dynamics.exists_affine_conjugacy_repelling`).

## Main declarations

- `PaperLib.Dynamics.multiCurveMultiplier`,
  `PaperLib.Dynamics.multiCurveMultiplier_deckShift_eq`,
  `PaperLib.Dynamics.multiCurveMultiplier_eq_of_unfolding`
- `PaperLib.Dynamics.IsAttractingMultiCurve`, `PaperLib.Dynamics.IsRepellingMultiCurve`,
  `PaperLib.Dynamics.IsIndifferentMultiCurve`, `PaperLib.Dynamics.IsSuperAttractingMultiCurve`
- `PaperLib.Dynamics.exists_lifted_affine_conjugacy_attracting`,
  `PaperLib.Dynamics.exists_lifted_affine_conjugacy_repelling`,
  `PaperLib.Dynamics.exists_affine_conjugacy_attracting`,
  `PaperLib.Dynamics.exists_affine_conjugacy_repelling`

## References

- J. Milnor, *Dynamics in One Complex Variable*, Vieweg+Teubner Verlag, Wiesbaden, 2000,
  doi:10.1007/978-3-663-08092-3.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, doi:10.1017/cbo9780511809187.
- O. Sester, *Hyperbolicité des polynômes fibrés*, Bull. Soc. Math. France **127** (1999),
  393–428, doi:10.24033/bsmf.2354.
- T. H. Jäger and J. Stark, *Towards a classification for quasiperiodically forced circle
  homeomorphisms*, J. London Math. Soc. **73** (2006), 727–744, doi:10.1112/s0024610706022782.
- M. Ponce, *Towards a semi-local study of parabolic invariant curves for fibered holomorphic
  maps*, Ergodic Theory Dynam. Systems **32** (2011), 2056–2070, doi:10.1017/s0143385711000708.
-/

public section

open Filter Function MeasureTheory Metric Polynomial Set Topology

namespace PaperLib.Dynamics

open _root_.Dynamics

private lemma coeff_finset_sum' {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha _ => simp [Finset.sum_insert ha]

private lemma circleCovering_sub_eq_of_eq_zero {n : ℕ} {c : UnitAddCircle}
    (hc : circleCovering n c = 0) (θ : UnitAddCircle) :
    circleCovering n (θ - c) = circleCovering n θ := by
  simp only [circleCovering_apply, nsmul_sub] at hc ⊢
  rw [hc, sub_zero]

private lemma circleCovering_add_eq_of_eq_zero {n : ℕ} {c : UnitAddCircle}
    (hc : circleCovering n c = 0) (θ : UnitAddCircle) :
    circleCovering n (θ + c) = circleCovering n θ := by
  simp only [circleCovering_apply, nsmul_add] at hc ⊢
  rw [hc, add_zero]

/-- Action of `circleRotation` by the lifted angle $(\alpha + \tau) / n$ as addition by
`PaperLib.Dynamics.liftedStepAngle n α τ`. -/
@[simp]
lemma circleRotation_liftedStepAngle {n : ℕ} (α : ℝ) (τ : Fin n) (θ : UnitAddCircle) :
    circleRotation ((α + ((τ : ℕ) : ℝ)) / (n : ℝ)) θ = θ + liftedStepAngle n α τ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  change circleRotation ((α + ((τ : ℕ) : ℝ)) / (n : ℝ)) (t : UnitAddCircle) =
    (t : UnitAddCircle) + (((α + ((τ : ℕ) : ℝ)) / (n : ℝ) : ℝ) : UnitAddCircle)
  rw [circleRotation_coe, ← AddCircle.coe_add, add_comm]

/-! ### Multi-curve multipliers and dynamical classifications -/

section MultipliersAndClassifications

/-- Fibered multiplier $\kappa_f(\Gamma) = \kappa(\tilde{\gamma})$ of an $n$-curve with unfolding
$\tilde{\gamma} : \mathbb{T}^1 \to \mathbb{C}$ for a fibered polynomial $p_\theta$, evaluated on the
lifted family $\hat{p}_\theta = p_{n\cdot\theta}$. -/
@[expose]
noncomputable def multiCurveMultiplier (n : ℕ) (p : UnitAddCircle → ℂ[X])
    (γt : UnitAddCircle → ℂ) : ℝ :=
  curveMultiplier (fun θ ↦ p (circleCovering n θ)) γt

/-- Evaluation characterization of `PaperLib.Dynamics.multiCurveMultiplier`. -/
@[grind =]
lemma multiCurveMultiplier_apply (n : ℕ) (p : UnitAddCircle → ℂ[X]) (γt : UnitAddCircle → ℂ) :
    multiCurveMultiplier n p γt = curveMultiplier (fun θ ↦ p (circleCovering n θ)) γt := rfl

/-- Nonnegativity of `PaperLib.Dynamics.multiCurveMultiplier`. -/
theorem multiCurveMultiplier_nonneg (n : ℕ) (p : UnitAddCircle → ℂ[X])
    (γt : UnitAddCircle → ℂ) : 0 ≤ multiCurveMultiplier n p γt :=
  curveMultiplier_nonneg _ _

/-- When `HasIntegrableCurveMultiplier` fails for the lifted fiber derivative,
`multiCurveMultiplier n p γt = 0`. -/
theorem multiCurveMultiplier_eq_zero_of_not_hasIntegrableCurveMultiplier {n : ℕ}
    {p : UnitAddCircle → ℂ[X]} {γt : UnitAddCircle → ℂ}
    (h : ¬ HasIntegrableCurveMultiplier (fun θ ↦ p (circleCovering n θ)) γt) :
    multiCurveMultiplier n p γt = 0 :=
  curveMultiplier_eq_zero_of_not_hasIntegrableCurveMultiplier h

/-- When the lifted fiber derivative fails to be Haar-a.e.\ nonzero,
`multiCurveMultiplier n p γt = 0`. -/
theorem multiCurveMultiplier_eq_zero_of_not_ae_deriv_ne_zero {n : ℕ}
    {p : UnitAddCircle → ℂ[X]} {γt : UnitAddCircle → ℂ}
    (h : ¬ ∀ᵐ θ ∂AddCircle.haarAddCircle,
      (Polynomial.derivative (p (circleCovering n θ))).eval (γt θ) ≠ 0) :
    multiCurveMultiplier n p γt = 0 :=
  curveMultiplier_eq_zero_of_not_ae_deriv_ne_zero h

/-- In the super-attracting case, `multiCurveMultiplier n p γt = 0`. -/
theorem multiCurveMultiplier_eq_zero_of_forall_deriv_eq_zero {n : ℕ}
    {p : UnitAddCircle → ℂ[X]} {γt : UnitAddCircle → ℂ}
    (h0 : ∀ θ : UnitAddCircle,
      (Polynomial.derivative (p (circleCovering n θ))).eval (γt θ) = 0) :
    multiCurveMultiplier n p γt = 0 :=
  curveMultiplier_eq_zero_of_forall_deriv_eq_zero h0

/-- Exponential integral formula for `PaperLib.Dynamics.multiCurveMultiplier` when
`HasIntegrableCurveMultiplier` holds for the lifted fiber derivative. -/
theorem multiCurveMultiplier_eq_exp_of_hasIntegrableCurveMultiplier {n : ℕ}
    {p : UnitAddCircle → ℂ[X]} {γt : UnitAddCircle → ℂ}
    (h : HasIntegrableCurveMultiplier (fun θ ↦ p (circleCovering n θ)) γt) :
    multiCurveMultiplier n p γt =
      Real.exp (∫ θ : UnitAddCircle,
        Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)‖
        ∂AddCircle.haarAddCircle) :=
  curveMultiplier_eq_exp_of_hasIntegrableCurveMultiplier h

/-- Strict positivity of `PaperLib.Dynamics.multiCurveMultiplier` when
`HasIntegrableCurveMultiplier` holds for the lifted fiber derivative. -/
theorem multiCurveMultiplier_pos_of_hasIntegrableCurveMultiplier {n : ℕ}
    {p : UnitAddCircle → ℂ[X]} {γt : UnitAddCircle → ℂ}
    (h : HasIntegrableCurveMultiplier (fun θ ↦ p (circleCovering n θ)) γt) :
    0 < multiCurveMultiplier n p γt :=
  curveMultiplier_pos_of_hasIntegrableCurveMultiplier h

private lemma hasIntegrableCurveMultiplier_add_of_circleCovering_eq_zero {n : ℕ}
    {p : UnitAddCircle → ℂ[X]} {γt : UnitAddCircle → ℂ} {c : UnitAddCircle}
    (hc : circleCovering n c = 0)
    (h : HasIntegrableCurveMultiplier (fun θ ↦ p (circleCovering n θ)) γt) :
    HasIntegrableCurveMultiplier (fun θ ↦ p (circleCovering n θ)) (fun θ ↦ γt (θ + c)) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [(MeasureTheory.measurePreserving_add_right
      AddCircle.haarAddCircle c).quasiMeasurePreserving.tendsto_ae.eventually h.ae_ne_zero]
      with θ hθ
    rw [circleCovering_add_eq_of_eq_zero hc θ] at hθ
    exact hθ
  · let g : UnitAddCircle → ℝ := fun θ ↦
      Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)‖
    have hcomp : (fun θ : UnitAddCircle ↦
        Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt (θ + c))‖) =
        g ∘ (· + c) :=
      funext fun θ ↦ by simp only [g, Function.comp_apply, circleCovering_add_eq_of_eq_zero hc]
    rw [hcomp]
    exact ((MeasureTheory.measurePreserving_add_right AddCircle.haarAddCircle
      c).integrable_comp_emb (measurableEmbedding_addRight c)).mpr h.integrable

/-- Invariance of `PaperLib.Dynamics.multiCurveMultiplier` under any deck-transformation shift
$\theta \mapsto \theta + c$ with $n \cdot c = 0$. -/
theorem multiCurveMultiplier_add_eq_of_circleCovering_eq_zero {n : ℕ}
    (p : UnitAddCircle → ℂ[X]) (γt : UnitAddCircle → ℂ) {c : UnitAddCircle}
    (hc : circleCovering n c = 0) :
    multiCurveMultiplier n p (fun θ ↦ γt (θ + c)) = multiCurveMultiplier n p γt := by
  by_cases hint : HasIntegrableCurveMultiplier (fun θ ↦ p (circleCovering n θ)) γt
  · have hint' := hasIntegrableCurveMultiplier_add_of_circleCovering_eq_zero hc hint
    rw [multiCurveMultiplier_eq_exp_of_hasIntegrableCurveMultiplier hint',
      multiCurveMultiplier_eq_exp_of_hasIntegrableCurveMultiplier hint]
    congr 1
    have hcongr : (fun θ : UnitAddCircle ↦
        Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt (θ + c))‖) =
        fun θ : UnitAddCircle ↦
          Real.log ‖(Polynomial.derivative (p (circleCovering n (θ + c)))).eval (γt (θ + c))‖ :=
      funext fun θ ↦ by rw [circleCovering_add_eq_of_eq_zero hc]
    rw [hcongr]
    exact MeasureTheory.integral_add_right_eq_self
      (fun θ : UnitAddCircle ↦
        Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)‖) c
  · have hint' : ¬ HasIntegrableCurveMultiplier (fun θ ↦ p (circleCovering n θ))
        (fun θ ↦ γt (θ + c)) := by
      intro hshift
      have hneg : circleCovering n (-c) = 0 := by
        simpa [circleCovering_apply] using hc
      have hback := hasIntegrableCurveMultiplier_add_of_circleCovering_eq_zero hneg hshift
      exact hint (by simpa [add_assoc] using hback)
    rw [multiCurveMultiplier_eq_zero_of_not_hasIntegrableCurveMultiplier hint',
      multiCurveMultiplier_eq_zero_of_not_hasIntegrableCurveMultiplier hint]

/-- Invariance of `PaperLib.Dynamics.multiCurveMultiplier` under integer deck shifts
$\theta \mapsto \theta + k / n$ (`1 ≤ n`). -/
theorem multiCurveMultiplier_deckShift_eq {n : ℕ} (hn : 1 ≤ n)
    (p : UnitAddCircle → ℂ[X]) (γt : UnitAddCircle → ℂ) (k : ℤ) :
    multiCurveMultiplier n p
        (fun θ ↦ γt (θ + (((k : ℝ) / (n : ℝ) : ℝ) : UnitAddCircle))) =
      multiCurveMultiplier n p γt := by
  refine multiCurveMultiplier_add_eq_of_circleCovering_eq_zero p γt ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [circleCovering_coe, mul_div_cancel₀ _ hn0]
  exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (k : ℝ) 0).mpr ⟨k, by ring⟩

/-- Independence of `PaperLib.Dynamics.multiCurveMultiplier` from the choice of continuous
unfolding curve (with injective `multiCurveMap n`) generating the same $n$-curve (`1 ≤ n`). -/
theorem multiCurveMultiplier_eq_of_unfolding {n : ℕ} (hn : 1 ≤ n)
    (p : UnitAddCircle → ℂ[X]) {γt₁ γt₂ : UnitAddCircle → ℂ}
    (h1 : Continuous γt₁ ∧ Function.Injective (multiCurveMap n γt₁))
    (h2 : Continuous γt₂ ∧ Function.Injective (multiCurveMap n γt₂))
    (hset : multiCurveSet n γt₁ = multiCurveSet n γt₂) :
    multiCurveMultiplier n p γt₁ = multiCurveMultiplier n p γt₂ := by
  have hmem : (circleCovering n 0, γt₁ 0) ∈ multiCurveSet n γt₂ := by
    rw [← hset]
    exact ⟨0, rfl⟩
  obtain ⟨c, hc0, hcg⟩ := mem_multiCurveSet_iff.mp hmem
  have hc : circleCovering n c = 0 := by simpa [circleCovering_apply] using hc0
  let γt₃ : UnitAddCircle → ℂ := fun θ ↦ γt₂ (θ + c)
  have h3c : Continuous γt₃ := h2.1.comp (continuous_add_const c)
  have h3inj : Function.Injective (multiCurveMap n γt₃) := by
    intro x y hxy
    have hxy' : multiCurveMap n γt₂ (x + c) = multiCurveMap n γt₂ (y + c) := by
      simpa only [multiCurveMap_apply, γt₃, circleCovering_add_eq_of_eq_zero hc] using hxy
    exact add_right_cancel (h2.2 hxy')
  have hset32 : multiCurveSet n γt₃ = multiCurveSet n γt₂ := by
    ext ⟨θ, z⟩
    simp only [mem_multiCurveSet_iff, γt₃]
    constructor
    · rintro ⟨t, ht1, ht2⟩
      exact ⟨t + c, (circleCovering_add_eq_of_eq_zero hc t).trans ht1, ht2⟩
    · rintro ⟨t, ht1, ht2⟩
      refine ⟨t - c, (circleCovering_sub_eq_of_eq_zero hc t).trans ht1, ?_⟩
      simpa [sub_add_cancel] using ht2
  have heq : γt₁ = γt₃ := existsUnique_unfolding_of_basePt hn h1.1 h3c h3inj
    (hset.trans hset32.symm) (by simp [γt₃, hcg])
  rw [heq]
  exact multiCurveMultiplier_add_eq_of_circleCovering_eq_zero p γt₂ hc

/-- An $n$-curve $\Gamma$ is an *attracting invariant $n$-curve* for $p_\theta$ over rotation by
$\alpha$ if $1 \le n$ and $\Gamma$ is induced by a continuous unfolding $\tilde{\gamma}$ (with
$\theta \mapsto (n \cdot \theta, \tilde{\gamma}(\theta))$ injective on $\mathbb{T}^1$) that is an
attracting invariant curve for the lifted family $\hat{p}_\theta = p_{n\cdot\theta}$ over
$(\alpha + \tau)/n$ for some jumping index $\tau \in \mathrm{Fin}\,n$. -/
@[expose]
def IsAttractingMultiCurve (n : ℕ) (p : UnitAddCircle → ℂ[X]) (α : ℝ)
    (Γ : Set (UnitAddCircle × ℂ)) : Prop :=
  1 ≤ n ∧ ∃ (γt : UnitAddCircle → ℂ) (τ : Fin n),
    Function.Injective (multiCurveMap n γt) ∧ Γ = multiCurveSet n γt ∧
      IsAttractingInvariantCurve (fun θ ↦ p (circleCovering n θ))
        ((α + ((τ : ℕ) : ℝ)) / (n : ℝ)) γt

/-- Characterization of `PaperLib.Dynamics.IsAttractingMultiCurve`. -/
@[grind =]
lemma isAttractingMultiCurve_iff {n : ℕ} {p : UnitAddCircle → ℂ[X]} {α : ℝ}
    {Γ : Set (UnitAddCircle × ℂ)} :
    IsAttractingMultiCurve n p α Γ ↔
      1 ≤ n ∧ ∃ (γt : UnitAddCircle → ℂ) (τ : Fin n),
        Function.Injective (multiCurveMap n γt) ∧ Γ = multiCurveSet n γt ∧
          IsAttractingInvariantCurve (fun θ ↦ p (circleCovering n θ))
            ((α + ((τ : ℕ) : ℝ)) / (n : ℝ)) γt := Iff.rfl

/-- An $n$-curve $\Gamma$ is a *repelling invariant $n$-curve* for $p_\theta$ over rotation by
$\alpha$ if its unfolding (with injective `multiCurveMap n`) is a repelling invariant curve for
the lifted family. -/
@[expose]
def IsRepellingMultiCurve (n : ℕ) (p : UnitAddCircle → ℂ[X]) (α : ℝ)
    (Γ : Set (UnitAddCircle × ℂ)) : Prop :=
  1 ≤ n ∧ ∃ (γt : UnitAddCircle → ℂ) (τ : Fin n),
    Function.Injective (multiCurveMap n γt) ∧ Γ = multiCurveSet n γt ∧
      IsRepellingInvariantCurve (fun θ ↦ p (circleCovering n θ))
        ((α + ((τ : ℕ) : ℝ)) / (n : ℝ)) γt

/-- Characterization of `PaperLib.Dynamics.IsRepellingMultiCurve`. -/
@[grind =]
lemma isRepellingMultiCurve_iff {n : ℕ} {p : UnitAddCircle → ℂ[X]} {α : ℝ}
    {Γ : Set (UnitAddCircle × ℂ)} :
    IsRepellingMultiCurve n p α Γ ↔
      1 ≤ n ∧ ∃ (γt : UnitAddCircle → ℂ) (τ : Fin n),
        Function.Injective (multiCurveMap n γt) ∧ Γ = multiCurveSet n γt ∧
          IsRepellingInvariantCurve (fun θ ↦ p (circleCovering n θ))
            ((α + ((τ : ℕ) : ℝ)) / (n : ℝ)) γt := Iff.rfl

/-- An $n$-curve $\Gamma$ is an *indifferent invariant $n$-curve* for $p_\theta$ over rotation by
$\alpha$ if its unfolding (with injective `multiCurveMap n`) is an indifferent invariant curve for
the lifted family. -/
@[expose]
def IsIndifferentMultiCurve (n : ℕ) (p : UnitAddCircle → ℂ[X]) (α : ℝ)
    (Γ : Set (UnitAddCircle × ℂ)) : Prop :=
  1 ≤ n ∧ ∃ (γt : UnitAddCircle → ℂ) (τ : Fin n),
    Function.Injective (multiCurveMap n γt) ∧ Γ = multiCurveSet n γt ∧
      IsIndifferentInvariantCurve (fun θ ↦ p (circleCovering n θ))
        ((α + ((τ : ℕ) : ℝ)) / (n : ℝ)) γt

/-- Characterization of `PaperLib.Dynamics.IsIndifferentMultiCurve`. -/
@[grind =]
lemma isIndifferentMultiCurve_iff {n : ℕ} {p : UnitAddCircle → ℂ[X]} {α : ℝ}
    {Γ : Set (UnitAddCircle × ℂ)} :
    IsIndifferentMultiCurve n p α Γ ↔
      1 ≤ n ∧ ∃ (γt : UnitAddCircle → ℂ) (τ : Fin n),
        Function.Injective (multiCurveMap n γt) ∧ Γ = multiCurveSet n γt ∧
          IsIndifferentInvariantCurve (fun θ ↦ p (circleCovering n θ))
            ((α + ((τ : ℕ) : ℝ)) / (n : ℝ)) γt := Iff.rfl

/-- An $n$-curve $\Gamma$ is a *super-attracting invariant $n$-curve* for $p_\theta$ over rotation
by $\alpha$ if its unfolding (with injective `multiCurveMap n`) is a super-attracting invariant
curve for the lifted family. -/
@[expose]
def IsSuperAttractingMultiCurve (n : ℕ) (p : UnitAddCircle → ℂ[X]) (α : ℝ)
    (Γ : Set (UnitAddCircle × ℂ)) : Prop :=
  1 ≤ n ∧ ∃ (γt : UnitAddCircle → ℂ) (τ : Fin n),
    Function.Injective (multiCurveMap n γt) ∧ Γ = multiCurveSet n γt ∧
      IsSuperAttractingInvariantCurve (fun θ ↦ p (circleCovering n θ))
        ((α + ((τ : ℕ) : ℝ)) / (n : ℝ)) γt

/-- Characterization of `PaperLib.Dynamics.IsSuperAttractingMultiCurve`. -/
@[grind =]
lemma isSuperAttractingMultiCurve_iff {n : ℕ} {p : UnitAddCircle → ℂ[X]} {α : ℝ}
    {Γ : Set (UnitAddCircle × ℂ)} :
    IsSuperAttractingMultiCurve n p α Γ ↔
      1 ≤ n ∧ ∃ (γt : UnitAddCircle → ℂ) (τ : Fin n),
        Function.Injective (multiCurveMap n γt) ∧ Γ = multiCurveSet n γt ∧
          IsSuperAttractingInvariantCurve (fun θ ↦ p (circleCovering n θ))
            ((α + ((τ : ℕ) : ℝ)) / (n : ℝ)) γt := Iff.rfl

/-- Every attracting invariant $n$-curve is a dynamically invariant $n$-curve. -/
theorem isInvariantMultiCurve_of_isAttractingMultiCurve {n : ℕ} {p : UnitAddCircle → ℂ[X]}
    {α : ℝ} {Γ : Set (UnitAddCircle × ℂ)} (h : IsAttractingMultiCurve n p α Γ) :
    IsInvariantMultiCurve n (fun θ z ↦ (p θ).eval z) α Γ := by
  rcases h with ⟨hn, γt, τ, hinj, rfl, ⟨hγt, hinv⟩, _, _⟩
  exact ⟨hn, γt, τ, hγt, hinj, rfl, fun θ ↦ by simpa using hinv θ⟩

/-- Every repelling invariant $n$-curve is a dynamically invariant $n$-curve. -/
theorem isInvariantMultiCurve_of_isRepellingMultiCurve {n : ℕ} {p : UnitAddCircle → ℂ[X]}
    {α : ℝ} {Γ : Set (UnitAddCircle × ℂ)} (h : IsRepellingMultiCurve n p α Γ) :
    IsInvariantMultiCurve n (fun θ z ↦ (p θ).eval z) α Γ := by
  rcases h with ⟨hn, γt, τ, hinj, rfl, ⟨hγt, hinv⟩, _, _⟩
  exact ⟨hn, γt, τ, hγt, hinj, rfl, fun θ ↦ by simpa using hinv θ⟩

/-- Every indifferent invariant $n$-curve is a dynamically invariant $n$-curve. -/
theorem isInvariantMultiCurve_of_isIndifferentMultiCurve {n : ℕ} {p : UnitAddCircle → ℂ[X]}
    {α : ℝ} {Γ : Set (UnitAddCircle × ℂ)} (h : IsIndifferentMultiCurve n p α Γ) :
    IsInvariantMultiCurve n (fun θ z ↦ (p θ).eval z) α Γ := by
  rcases h with ⟨hn, γt, τ, hinj, rfl, ⟨hγt, hinv⟩, _, _⟩
  exact ⟨hn, γt, τ, hγt, hinj, rfl, fun θ ↦ by simpa using hinv θ⟩

/-- Every super-attracting invariant $n$-curve is attracting. -/
theorem isAttractingMultiCurve_of_isSuperAttractingMultiCurve {n : ℕ}
    {p : UnitAddCircle → ℂ[X]} {α : ℝ} {Γ : Set (UnitAddCircle × ℂ)}
    (h : IsSuperAttractingMultiCurve n p α Γ) :
    IsAttractingMultiCurve n p α Γ := by
  rcases h with ⟨hn, γt, τ, hinj, rfl, hinv, h0⟩
  refine ⟨hn, γt, τ, hinj, rfl, hinv, Or.inl h0, ?_⟩
  rw [curveMultiplier_eq_zero_of_forall_deriv_eq_zero h0]
  exact zero_lt_one

end MultipliersAndClassifications

/-! ### Birkhoff telescoping and lifted affine linearization -/

section LiftedLinearization

private lemma sum_sub_sum_succ (N : ℕ) (u : ℕ → ℝ) :
    (∑ k ∈ Finset.range N, u k) - (∑ k ∈ Finset.range N, u (k + 1)) = u 0 - u N := by
  induction N with
  | zero => simp
  | @succ m ihm =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    calc
      (∑ x ∈ Finset.range m, u x + u m) - (∑ x ∈ Finset.range m, u (x + 1) + u (m + 1))
        = (∑ x ∈ Finset.range m, u x - ∑ x ∈ Finset.range m, u (x + 1)) + u m - u (m + 1) := by
          ring
      _ = (u 0 - u m) + u m - u (m + 1) := by rw [ihm]
      _ = u 0 - u (m + 1) := by ring

private lemma birkhoffTelescope_sum (N : ℕ) (u : ℕ → ℝ) :
    (∑ k ∈ Finset.range N, ((N : ℝ) - 1 - (k : ℝ)) * u k) -
      (∑ k ∈ Finset.range N, ((N : ℝ) - 1 - (k : ℝ)) * u (k + 1)) =
      (N : ℝ) * u 0 - ∑ k ∈ Finset.range N, u k := by
  induction N with
  | zero => simp
  | @succ N ih =>
    have h1 : ∑ k ∈ Finset.range (N + 1), (((N + 1 : ℕ) : ℝ) - 1 - (k : ℝ)) * u k =
        (∑ k ∈ Finset.range N, ((N : ℝ) - 1 - (k : ℝ)) * u k) +
          ∑ k ∈ Finset.range N, u k := by
      rw [Finset.sum_range_succ]
      have hterm : (((N + 1 : ℕ) : ℝ) - 1 - (N : ℝ)) * u N = 0 := by
        push_cast; ring
      rw [hterm, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    have h2 : ∑ k ∈ Finset.range (N + 1), (((N + 1 : ℕ) : ℝ) - 1 - (k : ℝ)) * u (k + 1) =
        (∑ k ∈ Finset.range N, ((N : ℝ) - 1 - (k : ℝ)) * u (k + 1)) +
          ∑ k ∈ Finset.range N, u (k + 1) := by
      rw [Finset.sum_range_succ]
      have hterm : (((N + 1 : ℕ) : ℝ) - 1 - (N : ℝ)) * u (N + 1) = 0 := by
        push_cast; ring
      rw [hterm, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    rw [h1, h2]
    have hsum_succ : ∑ k ∈ Finset.range (N + 1), u k =
        (∑ k ∈ Finset.range N, u k) + u N := Finset.sum_range_succ u N
    rw [hsum_succ]
    calc
      ((∑ k ∈ Finset.range N, ((N : ℝ) - 1 - (k : ℝ)) * u k) + ∑ k ∈ Finset.range N, u k) -
          ((∑ k ∈ Finset.range N, ((N : ℝ) - 1 - (k : ℝ)) * u (k + 1)) +
            ∑ k ∈ Finset.range N, u (k + 1))
        = ((∑ k ∈ Finset.range N, ((N : ℝ) - 1 - (k : ℝ)) * u k) -
            (∑ k ∈ Finset.range N, ((N : ℝ) - 1 - (k : ℝ)) * u (k + 1))) +
            ((∑ k ∈ Finset.range N, u k) - (∑ k ∈ Finset.range N, u (k + 1))) := by ring
      _ = ((N : ℝ) * u 0 - ∑ k ∈ Finset.range N, u k) + (u 0 - u N) := by
          rw [ih, sum_sub_sum_succ N u]
      _ = (((N + 1 : ℕ) : ℝ) * u 0 - ((∑ k ∈ Finset.range N, u k) + u N)) := by
          push_cast; ring

/-- For an irrational rotation angle $\alpha$ and $n \ge 1$, the lifted step angle
$(\alpha + \tau) / n \pmod{1}$ has infinite additive order in `UnitAddCircle`. -/
lemma addOrderOf_liftedStepAngle_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : Irrational α) (τ : Fin n) :
    addOrderOf (liftedStepAngle n α τ) = 0 := by
  change addOrderOf (((α + ((τ : ℕ) : ℝ)) / (n : ℝ) : ℝ) : UnitAddCircle) = 0
  rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
  intro ⟨q, hq⟩
  apply hα
  refine ⟨q * (n : ℚ) - (τ : ℚ), ?_⟩
  have hq' : (α + ((τ : ℕ) : ℝ)) / (n : ℝ) = (q : ℝ) := hq.symm
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hnR] at hq' ⊢
  linarith

/-- Kronecker--Weyl Birkhoff telescoping coboundary lemma: if $\beta \in \mathbb{T}^1$ has
infinite additive order and $\int_{\mathbb{T}^1} \varphi\, d\theta < L$, then there exists a
continuous weight $g \in C(\mathbb{T}^1, \mathbb{R})$ such that
$\varphi(\theta) + g(\theta) - g(\theta + \beta) < L$ for all $\theta \in \mathbb{T}^1$. -/
lemma exists_continuous_birkhoffWeight_lt {β : UnitAddCircle}
    (hβ : addOrderOf β = 0) (φ : C(UnitAddCircle, ℝ))
    {L : ℝ} (hL : ∫ θ : UnitAddCircle, φ θ ∂AddCircle.haarAddCircle < L) :
    ∃ g : C(UnitAddCircle, ℝ), ∀ θ : UnitAddCircle, φ θ + g θ - g (θ + β) < L := by
  have hunif := AddCircle.tendstoUniformly_cesaro_add_left hβ φ
  rw [Metric.tendstoUniformly_iff] at hunif
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif (L - ∫ θ, φ θ ∂AddCircle.haarAddCircle)
    (sub_pos.mpr hL))
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have havg : ∀ θ : UnitAddCircle,
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, φ (θ + k • β) < L := by
    intro θ
    have hdist := hN₀ N (le_max_left N₀ 1) θ
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    linarith
  let gFun : UnitAddCircle → ℝ := fun θ ↦
    (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ((N : ℝ) - 1 - (k : ℝ)) * φ (θ + k • β)
  have hg_cont : Continuous gFun := by
    dsimp only [gFun]
    fun_prop
  refine ⟨⟨fun θ ↦ -gFun θ, hg_cont.neg⟩, fun θ ↦ ?_⟩
  change φ θ + -gFun θ - -gFun (θ + β) < L
  have hshift : ∀ k : ℕ, (θ + β) + k • β = θ + (k + 1) • β := fun k ↦ by
    rw [succ_nsmul]
    abel
  have hdiff : gFun θ - gFun (θ + β) =
      φ θ - (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, φ (θ + k • β) := by
    dsimp only [gFun]
    simp only [hshift, ← mul_sub]
    rw [birkhoffTelescope_sum N (fun k ↦ φ (θ + k • β))]
    simp only [zero_smul, add_zero, mul_sub]
    rw [inv_mul_cancel_left₀ hN_pos.ne']
  rw [show φ θ + -gFun θ - -gFun (θ + β) = φ θ - (gFun θ - gFun (θ + β)) by ring, hdiff,
    sub_sub_cancel]
  exact havg θ

private lemma exists_continuous_birkhoffWeight_gt {β : UnitAddCircle}
    (hβ : addOrderOf β = 0) (φ : C(UnitAddCircle, ℝ))
    {L : ℝ} (hL : L < ∫ θ : UnitAddCircle, φ θ ∂AddCircle.haarAddCircle) :
    ∃ g : C(UnitAddCircle, ℝ), ∀ θ : UnitAddCircle, L < φ θ + g θ - g (θ + β) := by
  have hneg : ∫ θ : UnitAddCircle, (-φ) θ ∂AddCircle.haarAddCircle < -L := by
    have hint : ∫ θ : UnitAddCircle, (-φ) θ ∂AddCircle.haarAddCircle =
        -∫ θ : UnitAddCircle, φ θ ∂AddCircle.haarAddCircle :=
      MeasureTheory.integral_neg (fun θ ↦ φ θ)
    rw [hint]
    exact neg_lt_neg hL
  obtain ⟨g, hg⟩ := exists_continuous_birkhoffWeight_lt hβ (-φ) hneg
  refine ⟨-g, fun θ ↦ ?_⟩
  have h1 := neg_lt_neg (hg θ)
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1

private lemma continuous_coeff_finset_pow {X : Type*} [TopologicalSpace X]
    (S : X → ℂ[X]) (hS : ∀ m : ℕ, Continuous fun x ↦ (S x).coeff m) (k : ℕ) :
    ∀ m : ℕ, Continuous fun x ↦ ((S x) ^ k).coeff m := by
  induction k with
  | zero =>
    intro m
    simp only [pow_zero, Polynomial.coeff_one]
    exact continuous_const
  | succ k ih =>
    intro m
    simp_rw [pow_succ, Polynomial.coeff_mul]
    fun_prop

private lemma isContinuousFibredPoly_affineConj
    {p : UnitAddCircle → ℂ[X]} (hp : IsContinuousFibredPoly p)
    (n : ℕ) (β : UnitAddCircle) {a b : UnitAddCircle → ℂ}
    (ha : Continuous a) (ha0 : ∀ θ, a θ ≠ 0) (hb : Continuous b) :
    IsContinuousFibredPoly (fun θ : UnitAddCircle ↦
      Polynomial.C ((a (θ + β))⁻¹) *
        ((p (circleCovering n θ)).comp (Polynomial.C (a θ) * Polynomial.X + Polynomial.C (b θ)) -
          Polynomial.C (b (θ + β)))) := by
  obtain ⟨⟨D, hD⟩, hcoeff⟩ := hp
  let L : UnitAddCircle → ℂ[X] := fun θ ↦ Polynomial.C (a θ) * Polynomial.X + Polynomial.C (b θ)
  have hL_deg : ∀ θ : UnitAddCircle, (L θ).natDegree ≤ 1 := fun θ ↦ by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hL_coeff : ∀ m : ℕ, Continuous fun θ : UnitAddCircle ↦ (L θ).coeff m := by
    intro m
    simp only [L, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C]
    rcases m with _ | _ | m
    · simp only [one_ne_zero, ↓reduceIte, mul_zero, zero_add]
      exact hb
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, mul_one, add_zero]
      exact ha
    · simp only [Nat.right_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        mul_zero, add_zero]
      exact continuous_const (X := UnitAddCircle) (Y := ℂ)
  refine ⟨⟨D, fun θ ↦ ?_⟩, fun m ↦ ?_⟩
  · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_comp_le) ?_
    calc
      (p (circleCovering n θ)).natDegree * (L θ).natDegree
        ≤ D * 1 := Nat.mul_le_mul (hD _) (hL_deg θ)
      _ = D := mul_one D
  · have hcomp_eq : ∀ θ : UnitAddCircle,
        (p (circleCovering n θ)).comp (L θ) =
          ∑ k ∈ Finset.range (D + 1),
            Polynomial.C ((p (circleCovering n θ)).coeff k) * (L θ) ^ k := by
      intro θ
      change (p (circleCovering n θ)).eval₂ Polynomial.C (L θ) =
        ∑ k ∈ Finset.range (D + 1),
          Polynomial.C ((p (circleCovering n θ)).coeff k) * (L θ) ^ k
      rw [Polynomial.eval₂_eq_sum_range' Polynomial.C (Nat.lt_succ_of_le (hD _))]
    have hcomp_coeff : ∀ r : ℕ, Continuous fun θ : UnitAddCircle ↦
        ((p (circleCovering n θ)).comp (L θ)).coeff r := by
      intro r
      simp_rw [hcomp_eq, coeff_finset_sum', Polynomial.coeff_C_mul]
      have hterm : ∀ k : ℕ, Continuous fun θ : UnitAddCircle ↦
          (p (circleCovering n θ)).coeff k * ((L θ) ^ k).coeff r :=
        fun k ↦ ((hcoeff k).comp (continuous_circleCovering n)).mul
          (continuous_coeff_finset_pow L hL_coeff k r)
      fun_prop
    have ha_inv : Continuous fun θ : UnitAddCircle ↦ (a (θ + β))⁻¹ :=
      (ha.comp (continuous_add_const β)).inv₀ fun θ ↦ ha0 (θ + β)
    have hb_shift : Continuous fun θ : UnitAddCircle ↦ (Polynomial.C (b (θ + β))).coeff m := by
      simp only [Polynomial.coeff_C]
      rcases m with _ | m
      · simp only [↓reduceIte]
        exact hb.comp (continuous_add_const β)
      · simp only [Nat.add_one_ne_zero, ↓reduceIte]
        exact continuous_const (X := UnitAddCircle) (Y := ℂ)
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub]
    exact ha_inv.mul ((hcomp_coeff m).sub hb_shift)

private lemma eval_affineConj_zero
    (p : UnitAddCircle → ℂ[X]) (n : ℕ) (β : UnitAddCircle) (a b : UnitAddCircle → ℂ)
    (hinv : ∀ θ : UnitAddCircle, (p (circleCovering n θ)).eval (b θ) = b (θ + β))
    (θ : UnitAddCircle) :
    (Polynomial.C ((a (θ + β))⁻¹) *
      ((p (circleCovering n θ)).comp (Polynomial.C (a θ) * Polynomial.X + Polynomial.C (b θ)) -
        Polynomial.C (b (θ + β)))).eval 0 = 0 := by
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, mul_zero, zero_add, hinv θ, sub_self]

private lemma derivative_eval_affineConj_zero
    (p : UnitAddCircle → ℂ[X]) (n : ℕ) (β : UnitAddCircle) (a b : UnitAddCircle → ℂ)
    (θ : UnitAddCircle) :
    (Polynomial.derivative (Polynomial.C ((a (θ + β))⁻¹) *
      ((p (circleCovering n θ)).comp (Polynomial.C (a θ) * Polynomial.X + Polynomial.C (b θ)) -
        Polynomial.C (b (θ + β))))).eval 0 =
      (a (θ + β))⁻¹ *
        ((Polynomial.derivative (p (circleCovering n θ))).eval (b θ) * a θ) := by
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_C_mul,
    Polynomial.derivative_X, Polynomial.derivative_C, mul_one, add_zero]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, mul_zero, zero_add]
  ring

/-- Lifted affine linearization for attracting invariant $n$-curves over irrational rotations
(`1 ≤ n`): for any bound $c > \kappa_f(\Gamma)$, there exists a continuous lifted affine change of
coordinates $z = \tilde{a}(\theta) w + \tilde{\gamma}(\theta)$ such that the conjugated lifted
family $\tilde{q}_\theta$ fixes $w = 0$ and satisfies
$\lVert \tilde{q}_\theta'(0) \rVert < c$ for all $\theta \in \mathbb{T}^1$. -/
theorem exists_lifted_affine_conjugacy_lt {n : ℕ} (hn : 1 ≤ n)
    {p : UnitAddCircle → ℂ[X]} (hp : IsContinuousFibredPoly p)
    {α : ℝ} (hα : Irrational α) {γt : UnitAddCircle → ℂ} (hγt : Continuous γt)
    (τ : Fin n)
    (hinv : ∀ θ : UnitAddCircle,
      (p (circleCovering n θ)).eval (γt θ) = γt (θ + liftedStepAngle n α τ))
    (hne : ∀ θ : UnitAddCircle,
      (Polynomial.derivative (p (circleCovering n θ))).eval (γt θ) ≠ 0)
    {c : ℝ} (hc : multiCurveMultiplier n p γt < c) :
    ∃ a b : UnitAddCircle → ℂ,
      Continuous a ∧ (∀ θ : UnitAddCircle, a θ ≠ 0) ∧ Continuous b ∧ b = γt ∧
        (let q : UnitAddCircle → ℂ[X] := fun θ ↦
          Polynomial.C ((a (θ + liftedStepAngle n α τ))⁻¹) *
            ((p (circleCovering n θ)).comp
              (Polynomial.C (a θ) * Polynomial.X + Polynomial.C (b θ)) -
              Polynomial.C (b (θ + liftedStepAngle n α τ)))
        IsContinuousFibredPoly q ∧
          (∀ θ : UnitAddCircle, (q θ).eval 0 = 0) ∧
          (∀ θ : UnitAddCircle, ‖(Polynomial.derivative (q θ)).eval 0‖ < c)) := by
  have hc_pos : 0 < c := lt_of_le_of_lt (multiCurveMultiplier_nonneg n p γt) hc
  have hlog_lt : ∫ θ : UnitAddCircle,
      Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)‖
      ∂AddCircle.haarAddCircle < Real.log c := by
    rw [← Real.exp_lt_exp,
      ← multiCurveMultiplier_eq_exp_of_hasIntegrableCurveMultiplier
        ((hp.comp_circleCovering n).hasIntegrableCurveMultiplier_of_ne_zero hγt hne),
      Real.exp_log hc_pos]
    exact hc
  have hφ_cont : Continuous fun θ : UnitAddCircle ↦
      Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)‖ :=
    ((hp.comp_circleCovering n).continuous_derivative_eval.comp
      (continuous_id.prodMk hγt)).norm.log fun θ ↦ norm_ne_zero_iff.mpr (hne θ)
  obtain ⟨g, hg⟩ := exists_continuous_birkhoffWeight_lt
    (addOrderOf_liftedStepAngle_eq_zero hn hα τ) ⟨_, hφ_cont⟩ hlog_lt
  let a : UnitAddCircle → ℂ := fun θ ↦ (Real.exp (g θ) : ℂ)
  have ha : Continuous a := Complex.continuous_ofReal.comp (Real.continuous_exp.comp g.continuous)
  have ha0 : ∀ θ : UnitAddCircle, a θ ≠ 0 :=
    fun θ ↦ Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (g θ))
  refine ⟨a, γt, ha, ha0, hγt, rfl,
    isContinuousFibredPoly_affineConj hp n (liftedStepAngle n α τ) ha ha0 hγt,
    eval_affineConj_zero p n (liftedStepAngle n α τ) a γt hinv, fun θ ↦ ?_⟩
  rw [derivative_eval_affineConj_zero]
  have hnorm : ‖(a (θ + liftedStepAngle n α τ))⁻¹ *
      ((Polynomial.derivative (p (circleCovering n θ))).eval (γt θ) * a θ)‖ =
      Real.exp (Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)‖ +
        g θ - g (θ + liftedStepAngle n α τ)) := by
    simp only [a, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [show Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)‖ +
        g θ - g (θ + liftedStepAngle n α τ) =
        (-g (θ + liftedStepAngle n α τ)) +
          (Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)‖ + g θ)
        by ring]
    rw [Real.exp_add, Real.exp_neg, Real.exp_add,
      Real.exp_log (norm_pos_iff.mpr (hne θ))]
  rw [hnorm]
  calc
    Real.exp (Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)‖ +
        g θ - g (θ + liftedStepAngle n α τ))
      < Real.exp (Real.log c) := Real.exp_lt_exp.mpr (hg θ)
    _ = c := Real.exp_log hc_pos

/-- Attracting lifted affine linearization: if $\kappa_f(\Gamma) < 1$ (with nonvanishing fiber
derivative), there exists $c < 1$ and a continuous lifted affine conjugacy making
$\lVert \tilde{q}_\theta'(0) \rVert < c$ uniformly on $\mathbb{T}^1$. -/
theorem exists_lifted_affine_conjugacy_attracting {n : ℕ} (hn : 1 ≤ n)
    {p : UnitAddCircle → ℂ[X]} (hp : IsContinuousFibredPoly p)
    {α : ℝ} (hα : Irrational α) {γt : UnitAddCircle → ℂ} (hγt : Continuous γt)
    (τ : Fin n)
    (hinv : ∀ θ : UnitAddCircle,
      (p (circleCovering n θ)).eval (γt θ) = γt (θ + liftedStepAngle n α τ))
    (hne : ∀ θ : UnitAddCircle,
      (Polynomial.derivative (p (circleCovering n θ))).eval (γt θ) ≠ 0)
    (hκ : multiCurveMultiplier n p γt < 1) :
    ∃ c : ℝ, c < 1 ∧ ∃ a b : UnitAddCircle → ℂ,
      Continuous a ∧ (∀ θ : UnitAddCircle, a θ ≠ 0) ∧ Continuous b ∧ b = γt ∧
        (let q : UnitAddCircle → ℂ[X] := fun θ ↦
          Polynomial.C ((a (θ + liftedStepAngle n α τ))⁻¹) *
            ((p (circleCovering n θ)).comp
              (Polynomial.C (a θ) * Polynomial.X + Polynomial.C (b θ)) -
              Polynomial.C (b (θ + liftedStepAngle n α τ)))
        IsContinuousFibredPoly q ∧
          (∀ θ : UnitAddCircle, (q θ).eval 0 = 0) ∧
          (∀ θ : UnitAddCircle, ‖(Polynomial.derivative (q θ)).eval 0‖ < c)) := by
  refine ⟨(multiCurveMultiplier n p γt + 1) / 2, by linarith, ?_⟩
  exact exists_lifted_affine_conjugacy_lt hn hp hα hγt τ hinv hne (by linarith)

/-- Lifted affine linearization for repelling invariant $n$-curves over irrational rotations
(`1 ≤ n`): for any bound $c < \kappa_f(\Gamma)$ (`0 < c`), there exists a continuous lifted
affine change of coordinates such that the conjugated lifted family $\tilde{q}_\theta$ fixes
$w = 0$ and satisfies $c < \lVert \tilde{q}_\theta'(0) \rVert$ for all
$\theta \in \mathbb{T}^1$. -/
theorem exists_lifted_affine_conjugacy_gt {n : ℕ} (hn : 1 ≤ n)
    {p : UnitAddCircle → ℂ[X]} (hp : IsContinuousFibredPoly p)
    {α : ℝ} (hα : Irrational α) {γt : UnitAddCircle → ℂ} (hγt : Continuous γt)
    (τ : Fin n)
    (hinv : ∀ θ : UnitAddCircle,
      (p (circleCovering n θ)).eval (γt θ) = γt (θ + liftedStepAngle n α τ))
    (hne : ∀ θ : UnitAddCircle,
      (Polynomial.derivative (p (circleCovering n θ))).eval (γt θ) ≠ 0)
    {c : ℝ} (hc₀ : 0 < c) (hc : c < multiCurveMultiplier n p γt) :
    ∃ a b : UnitAddCircle → ℂ,
      Continuous a ∧ (∀ θ : UnitAddCircle, a θ ≠ 0) ∧ Continuous b ∧ b = γt ∧
        (let q : UnitAddCircle → ℂ[X] := fun θ ↦
          Polynomial.C ((a (θ + liftedStepAngle n α τ))⁻¹) *
            ((p (circleCovering n θ)).comp
              (Polynomial.C (a θ) * Polynomial.X + Polynomial.C (b θ)) -
              Polynomial.C (b (θ + liftedStepAngle n α τ)))
        IsContinuousFibredPoly q ∧
          (∀ θ : UnitAddCircle, (q θ).eval 0 = 0) ∧
          (∀ θ : UnitAddCircle, c < ‖(Polynomial.derivative (q θ)).eval 0‖)) := by
  have hlog_gt : Real.log c < ∫ θ : UnitAddCircle,
      Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)‖
      ∂AddCircle.haarAddCircle := by
    rw [← Real.exp_lt_exp,
      ← multiCurveMultiplier_eq_exp_of_hasIntegrableCurveMultiplier
        ((hp.comp_circleCovering n).hasIntegrableCurveMultiplier_of_ne_zero hγt hne),
      Real.exp_log hc₀]
    exact hc
  have hφ_cont : Continuous fun θ : UnitAddCircle ↦
      Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)‖ :=
    ((hp.comp_circleCovering n).continuous_derivative_eval.comp
      (continuous_id.prodMk hγt)).norm.log fun θ ↦ norm_ne_zero_iff.mpr (hne θ)
  obtain ⟨g, hg⟩ := exists_continuous_birkhoffWeight_gt
    (addOrderOf_liftedStepAngle_eq_zero hn hα τ) ⟨_, hφ_cont⟩ hlog_gt
  let a : UnitAddCircle → ℂ := fun θ ↦ (Real.exp (g θ) : ℂ)
  have ha : Continuous a := Complex.continuous_ofReal.comp (Real.continuous_exp.comp g.continuous)
  have ha0 : ∀ θ : UnitAddCircle, a θ ≠ 0 :=
    fun θ ↦ Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (g θ))
  refine ⟨a, γt, ha, ha0, hγt, rfl,
    isContinuousFibredPoly_affineConj hp n (liftedStepAngle n α τ) ha ha0 hγt,
    eval_affineConj_zero p n (liftedStepAngle n α τ) a γt hinv, fun θ ↦ ?_⟩
  rw [derivative_eval_affineConj_zero]
  have hnorm : ‖(a (θ + liftedStepAngle n α τ))⁻¹ *
      ((Polynomial.derivative (p (circleCovering n θ))).eval (γt θ) * a θ)‖ =
      Real.exp (Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)‖ +
        g θ - g (θ + liftedStepAngle n α τ)) := by
    simp only [a, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [show Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)‖ +
        g θ - g (θ + liftedStepAngle n α τ) =
        (-g (θ + liftedStepAngle n α τ)) +
          (Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)‖ + g θ)
        by ring]
    rw [Real.exp_add, Real.exp_neg, Real.exp_add,
      Real.exp_log (norm_pos_iff.mpr (hne θ))]
  rw [hnorm]
  calc
    c = Real.exp (Real.log c) := (Real.exp_log hc₀).symm
    _ < Real.exp (Real.log ‖(Polynomial.derivative (p (circleCovering n θ))).eval (γt θ)‖ +
        g θ - g (θ + liftedStepAngle n α τ)) := Real.exp_lt_exp.mpr (hg θ)

/-- Repelling lifted affine linearization: if $1 < \kappa_f(\Gamma)$ (with nonvanishing fiber
derivative), there exists $c > 1$ and a continuous lifted affine conjugacy making
$c < \lVert \tilde{q}_\theta'(0) \rVert$ uniformly on $\mathbb{T}^1$. -/
theorem exists_lifted_affine_conjugacy_repelling {n : ℕ} (hn : 1 ≤ n)
    {p : UnitAddCircle → ℂ[X]} (hp : IsContinuousFibredPoly p)
    {α : ℝ} (hα : Irrational α) {γt : UnitAddCircle → ℂ} (hγt : Continuous γt)
    (τ : Fin n)
    (hinv : ∀ θ : UnitAddCircle,
      (p (circleCovering n θ)).eval (γt θ) = γt (θ + liftedStepAngle n α τ))
    (hne : ∀ θ : UnitAddCircle,
      (Polynomial.derivative (p (circleCovering n θ))).eval (γt θ) ≠ 0)
    (hκ : 1 < multiCurveMultiplier n p γt) :
    ∃ c : ℝ, 1 < c ∧ ∃ a b : UnitAddCircle → ℂ,
      Continuous a ∧ (∀ θ : UnitAddCircle, a θ ≠ 0) ∧ Continuous b ∧ b = γt ∧
        (let q : UnitAddCircle → ℂ[X] := fun θ ↦
          Polynomial.C ((a (θ + liftedStepAngle n α τ))⁻¹) *
            ((p (circleCovering n θ)).comp
              (Polynomial.C (a θ) * Polynomial.X + Polynomial.C (b θ)) -
              Polynomial.C (b (θ + liftedStepAngle n α τ)))
        IsContinuousFibredPoly q ∧
          (∀ θ : UnitAddCircle, (q θ).eval 0 = 0) ∧
          (∀ θ : UnitAddCircle, c < ‖(Polynomial.derivative (q θ)).eval 0‖)) := by
  refine ⟨(1 + multiCurveMultiplier n p γt) / 2, by linarith, ?_⟩
  exact exists_lifted_affine_conjugacy_gt hn hp hα hγt τ hinv hne (by linarith) (by linarith)

/-- Base ($n = 1$) affine linearization for an attracting invariant curve with nonvanishing fiber
derivative. -/
theorem exists_affine_conjugacy_attracting {p : UnitAddCircle → ℂ[X]}
    (hp : IsContinuousFibredPoly p) {α : ℝ} (hα : Irrational α)
    {u : UnitAddCircle → ℂ} (hu : IsAttractingInvariantCurve p α u)
    (hne : ∀ θ : UnitAddCircle, (Polynomial.derivative (p θ)).eval (u θ) ≠ 0) :
    ∃ c : ℝ, c < 1 ∧ ∃ a b : UnitAddCircle → ℂ,
      Continuous a ∧ (∀ θ : UnitAddCircle, a θ ≠ 0) ∧ Continuous b ∧ b = u ∧
        (let q : UnitAddCircle → ℂ[X] := fun θ ↦
          Polynomial.C ((a (circleRotation α θ))⁻¹) *
            ((p θ).comp (Polynomial.C (a θ) * Polynomial.X + Polynomial.C (b θ)) -
              Polynomial.C (b (circleRotation α θ)))
        IsContinuousFibredPoly q ∧
          (∀ θ : UnitAddCircle, (q θ).eval 0 = 0) ∧
          (∀ θ : UnitAddCircle, ‖(Polynomial.derivative (q θ)).eval 0‖ < c)) := by
  have hcov1 : ∀ θ : UnitAddCircle, circleCovering 1 θ = θ := fun θ ↦ by
    rw [circleCovering_apply, one_smul]
  have hstep1 : liftedStepAngle 1 α ⟨0, Nat.zero_lt_one⟩ = (α : UnitAddCircle) :=
    (one_smul ℕ _).symm.trans (nsmul_liftedStepAngle le_rfl α ⟨0, Nat.zero_lt_one⟩)
  have hrot_eq : ∀ θ : UnitAddCircle,
      θ + liftedStepAngle 1 α ⟨0, Nat.zero_lt_one⟩ = circleRotation α θ := fun θ ↦ by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [hstep1, circleRotation_coe, ← AddCircle.coe_add, add_comm]
  have hinv1 : ∀ θ : UnitAddCircle,
      (p (circleCovering 1 θ)).eval (u θ) =
        u (θ + liftedStepAngle 1 α ⟨0, Nat.zero_lt_one⟩) := fun θ ↦ by
    rw [hcov1, hrot_eq]
    exact hu.1.2 θ
  have hne1 : ∀ θ : UnitAddCircle,
      (Polynomial.derivative (p (circleCovering 1 θ))).eval (u θ) ≠ 0 := fun θ ↦ by
    rw [hcov1]
    exact hne θ
  have hκ1 : multiCurveMultiplier 1 p u < 1 := by
    have heq : (fun θ : UnitAddCircle ↦ p (circleCovering 1 θ)) = p := funext fun θ ↦ by
      rw [hcov1]
    rw [multiCurveMultiplier_apply, heq]
    exact hu.2.2
  obtain ⟨c, hc, a, b, ha, ha0, hb, hbu, hq1, hq2, hq3⟩ :=
    exists_lifted_affine_conjugacy_attracting le_rfl hp hα hu.1.1 ⟨0, Nat.zero_lt_one⟩
      hinv1 hne1 hκ1
  let q : UnitAddCircle → ℂ[X] := fun θ ↦
    Polynomial.C ((a (circleRotation α θ))⁻¹) *
      ((p θ).comp (Polynomial.C (a θ) * Polynomial.X + Polynomial.C (b θ)) -
        Polynomial.C (b (circleRotation α θ)))
  have hq_eq : q =
      fun θ : UnitAddCircle ↦
        Polynomial.C ((a (θ + liftedStepAngle 1 α ⟨0, Nat.zero_lt_one⟩))⁻¹) *
          ((p (circleCovering 1 θ)).comp
            (Polynomial.C (a θ) * Polynomial.X + Polynomial.C (b θ)) -
            Polynomial.C (b (θ + liftedStepAngle 1 α ⟨0, Nat.zero_lt_one⟩))) := by
    ext θ
    dsimp only [q]
    rw [hcov1, hrot_eq]
  refine ⟨c, hc, a, b, ha, ha0, hb, hbu, ?_⟩
  change IsContinuousFibredPoly q ∧
    (∀ θ : UnitAddCircle, (q θ).eval 0 = 0) ∧
    (∀ θ : UnitAddCircle, ‖(Polynomial.derivative (q θ)).eval 0‖ < c)
  refine ⟨hq_eq ▸ hq1, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · have h2 := hq2 θ
    dsimp only at h2
    rw [hcov1, hrot_eq] at h2
    exact h2
  · have h3 := hq3 θ
    dsimp only at h3
    rw [hcov1, hrot_eq] at h3
    exact h3

/-- Base ($n = 1$) affine linearization for a repelling invariant curve with nonvanishing fiber
derivative. -/
theorem exists_affine_conjugacy_repelling {p : UnitAddCircle → ℂ[X]}
    (hp : IsContinuousFibredPoly p) {α : ℝ} (hα : Irrational α)
    {u : UnitAddCircle → ℂ} (hu : IsRepellingInvariantCurve p α u)
    (hne : ∀ θ : UnitAddCircle, (Polynomial.derivative (p θ)).eval (u θ) ≠ 0) :
    ∃ c : ℝ, 1 < c ∧ ∃ a b : UnitAddCircle → ℂ,
      Continuous a ∧ (∀ θ : UnitAddCircle, a θ ≠ 0) ∧ Continuous b ∧ b = u ∧
        (let q : UnitAddCircle → ℂ[X] := fun θ ↦
          Polynomial.C ((a (circleRotation α θ))⁻¹) *
            ((p θ).comp (Polynomial.C (a θ) * Polynomial.X + Polynomial.C (b θ)) -
              Polynomial.C (b (circleRotation α θ)))
        IsContinuousFibredPoly q ∧
          (∀ θ : UnitAddCircle, (q θ).eval 0 = 0) ∧
          (∀ θ : UnitAddCircle, c < ‖(Polynomial.derivative (q θ)).eval 0‖)) := by
  have hcov1 : ∀ θ : UnitAddCircle, circleCovering 1 θ = θ := fun θ ↦ by
    rw [circleCovering_apply, one_smul]
  have hstep1 : liftedStepAngle 1 α ⟨0, Nat.zero_lt_one⟩ = (α : UnitAddCircle) :=
    (one_smul ℕ _).symm.trans (nsmul_liftedStepAngle le_rfl α ⟨0, Nat.zero_lt_one⟩)
  have hrot_eq : ∀ θ : UnitAddCircle,
      θ + liftedStepAngle 1 α ⟨0, Nat.zero_lt_one⟩ = circleRotation α θ := fun θ ↦ by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [hstep1, circleRotation_coe, ← AddCircle.coe_add, add_comm]
  have hinv1 : ∀ θ : UnitAddCircle,
      (p (circleCovering 1 θ)).eval (u θ) =
        u (θ + liftedStepAngle 1 α ⟨0, Nat.zero_lt_one⟩) := fun θ ↦ by
    rw [hcov1, hrot_eq]
    exact hu.1.2 θ
  have hne1 : ∀ θ : UnitAddCircle,
      (Polynomial.derivative (p (circleCovering 1 θ))).eval (u θ) ≠ 0 := fun θ ↦ by
    rw [hcov1]
    exact hne θ
  have hκ1 : 1 < multiCurveMultiplier 1 p u := by
    have heq : (fun θ : UnitAddCircle ↦ p (circleCovering 1 θ)) = p := funext fun θ ↦ by
      rw [hcov1]
    rw [multiCurveMultiplier_apply, heq]
    exact hu.2.2
  obtain ⟨c, hc, a, b, ha, ha0, hb, hbu, hq1, hq2, hq3⟩ :=
    exists_lifted_affine_conjugacy_repelling le_rfl hp hα hu.1.1 ⟨0, Nat.zero_lt_one⟩
      hinv1 hne1 hκ1
  let q : UnitAddCircle → ℂ[X] := fun θ ↦
    Polynomial.C ((a (circleRotation α θ))⁻¹) *
      ((p θ).comp (Polynomial.C (a θ) * Polynomial.X + Polynomial.C (b θ)) -
        Polynomial.C (b (circleRotation α θ)))
  have hq_eq : q =
      fun θ : UnitAddCircle ↦
        Polynomial.C ((a (θ + liftedStepAngle 1 α ⟨0, Nat.zero_lt_one⟩))⁻¹) *
          ((p (circleCovering 1 θ)).comp
            (Polynomial.C (a θ) * Polynomial.X + Polynomial.C (b θ)) -
            Polynomial.C (b (θ + liftedStepAngle 1 α ⟨0, Nat.zero_lt_one⟩))) := by
    ext θ
    dsimp only [q]
    rw [hcov1, hrot_eq]
  refine ⟨c, hc, a, b, ha, ha0, hb, hbu, ?_⟩
  change IsContinuousFibredPoly q ∧
    (∀ θ : UnitAddCircle, (q θ).eval 0 = 0) ∧
    (∀ θ : UnitAddCircle, c < ‖(Polynomial.derivative (q θ)).eval 0‖)
  refine ⟨hq_eq ▸ hq1, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · have h2 := hq2 θ
    dsimp only at h2
    rw [hcov1, hrot_eq] at h2
    exact h2
  · have h3 := hq3 θ
    dsimp only at h3
    rw [hcov1, hrot_eq] at h3
    exact h3

end LiftedLinearization

end PaperLib.Dynamics
