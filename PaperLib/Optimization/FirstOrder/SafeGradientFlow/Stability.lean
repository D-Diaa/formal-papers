module

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Optimization.FirstOrder.SafeGradientFlow.Basic
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
import PaperLib.Analysis.Matrix.FractionalPower
import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.Matrix.TransientGrowth.Planar
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Matrix.PosDef

/-!
# Local Saddle Linearization and Hurwitz Spectrum of Safe Gradient Flows

Local active-set locking and smooth equality-constrained saddle representation (`activeConVec`,
`activeGrad`, `activeGram`, `saddleMult`, `saddleFlow`), explicit SGF Jacobian `sgfJacobian` and
quadratic Taylor remainder under `C^1`/`C^2`/`C^3` data, and real negative spectrum / Hurwitz
stability of `sgfJacobian` under SSOSC (`isHurwitzStable_sgfJacobian_of_ssosc`).

Continuous-time Lyapunov operators, spectral constants `e₁, e₂`, exact square-root Lyapunov
perturbed stability bounds, and `Fin 2` witnesses live in
`PaperLib.Optimization.FirstOrder.SafeGradientFlow.LyapunovBound`.

## Main declarations

- `PaperLib.Optimization.NonlinearProgram.ActiveIdx`,
  `PaperLib.Optimization.NonlinearProgram.activeConVec`,
  `PaperLib.Optimization.NonlinearProgram.activeGrad`,
  `PaperLib.Optimization.NonlinearProgram.activeGram`,
  `PaperLib.Optimization.NonlinearProgram.saddleMult`,
  `PaperLib.Optimization.NonlinearProgram.saddleFlow`,
  `PaperLib.Optimization.NonlinearProgram.exists_ball_safeGradientFlow_eq_saddleFlow`.
- `PaperLib.Optimization.NonlinearProgram.lagrangianHessianOp`,
  `PaperLib.Optimization.NonlinearProgram.sgfJacobian`,
  `PaperLib.Optimization.NonlinearProgram.hasFDerivAt_safeGradientFlow_of_isKKTPoint`,
  `PaperLib.Optimization.NonlinearProgram.contDiffAt_safeGradientFlow_of_isKKTPoint`,
  `PaperLib.Optimization.NonlinearProgram.exists_ball_norm_safeGradientFlow_sub_sgfJacobian_le`,
  `PaperLib.Optimization.NonlinearProgram.sgfJacobian_charpoly_root_real_neg_of_ssosc`,
  `PaperLib.Optimization.NonlinearProgram.isHurwitzStable_sgfJacobian_of_ssosc`.

## References

- A. Allibhoy and J. Cortés, *Control Barrier Function-Based Design of Gradient Flows for
  Constrained Nonlinear Programming*, IEEE Trans. Autom. Control 69(6) (2024), 3479–3494.
- A. D. Ames, S. Coogan, M. Egerstedt, G. Notomista, K. Sreenath, and P. Tabuada, *Control
  Barrier Functions: Theory and Applications*, 18th European Control Conference (ECC 2019),
  DOI: 10.23919/ECC.2019.8796030.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  DOI: 10.1007/978-3-642-02431-3.
-/

public section

open Filter Matrix Set _root_.Optimization
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace PaperLib.Optimization

/-! ### 1. Local Active-Set Locking and Smooth Saddle Representation -/

section ActiveSetSaddle

open scoped Matrix.Norms.L2Operator

namespace NonlinearProgram

section BasicDefs
variable {ι ιEq ιIneq : Type*}

/-- Active inequality index subtype `{j : ιIneq // j ∈ P.activeSet xStar}` at `xStar`. -/
abbrev ActiveIdx (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (xStar : EuclideanSpace ℝ ι) : Type _ :=
  {j : ιIneq // j ∈ P.activeSet xStar}

/-- Stacked active constraint vector `c(x) : ιEq ⊕ ActiveIdx P xStar → ℝ` combining equality
constraints `h_i(x)` and negated active inequality constraints `-g_j(x)`. -/
@[expose]
noncomputable def activeConVec (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (xStar x : EuclideanSpace ℝ ι) : ιEq ⊕ ActiveIdx P xStar → ℝ :=
  Sum.elim (fun i ↦ P.eqCon i x) (fun j ↦ -P.ineqCon j.1 x)

theorem activeConVec_def (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (xStar x : EuclideanSpace ℝ ι) :
    activeConVec P xStar x = Sum.elim (fun i ↦ P.eqCon i x) (fun j ↦ -P.ineqCon j.1 x) :=
  rfl

@[simp, grind =]
theorem activeConVec_inl (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (xStar x : EuclideanSpace ℝ ι) (i : ιEq) :
    activeConVec P xStar x (Sum.inl i) = P.eqCon i x := rfl

@[simp, grind =]
theorem activeConVec_inr (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (xStar x : EuclideanSpace ℝ ι) (j : ActiveIdx P xStar) :
    activeConVec P xStar x (Sum.inr j) = -P.ineqCon j.1 x := rfl

/-- Stacked active gradient family `W(x)ᵀ` whose columns are `∇ h_i(x)` and `-∇ g_j(x)` for
`j ∈ P.activeSet xStar`. -/
@[expose]
noncomputable def activeGrad [Fintype ι] (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (xStar x : EuclideanSpace ℝ ι) : ιEq ⊕ ActiveIdx P xStar → EuclideanSpace ℝ ι :=
  Sum.elim (fun i ↦ ∇ (P.eqCon i) x) (fun j ↦ -∇ (P.ineqCon j.1) x)

theorem activeGrad_def [Fintype ι] (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (xStar x : EuclideanSpace ℝ ι) :
    activeGrad P xStar x = Sum.elim (fun i ↦ ∇ (P.eqCon i) x) (fun j ↦ -∇ (P.ineqCon j.1) x) :=
  rfl

@[simp, grind =]
theorem activeGrad_inl [Fintype ι] (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (xStar x : EuclideanSpace ℝ ι) (i : ιEq) :
    activeGrad P xStar x (Sum.inl i) = ∇ (P.eqCon i) x := rfl

@[simp, grind =]
theorem activeGrad_inr [Fintype ι] (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (xStar x : EuclideanSpace ℝ ι) (j : ActiveIdx P xStar) :
    activeGrad P xStar x (Sum.inr j) = -∇ (P.ineqCon j.1) x := rfl

/-- Gram matrix `G(x) = W(x) W(x)ᵀ` of the stacked active constraint gradients. -/
@[expose]
noncomputable def activeGram [Fintype ι] (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (xStar x : EuclideanSpace ℝ ι) :
    Matrix (ιEq ⊕ ActiveIdx P xStar) (ιEq ⊕ ActiveIdx P xStar) ℝ :=
  Matrix.of fun p q ↦ ⟪activeGrad P xStar x p, activeGrad P xStar x q⟫_ℝ

theorem activeGram_def [Fintype ι] (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (xStar x : EuclideanSpace ℝ ι) :
    activeGram P xStar x =
      Matrix.of fun p q ↦ ⟪activeGrad P xStar x p, activeGrad P xStar x q⟫_ℝ :=
  rfl

@[simp, grind =]
theorem activeGram_apply [Fintype ι] (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (xStar x : EuclideanSpace ℝ ι) (p q : ιEq ⊕ ActiveIdx P xStar) :
    activeGram P xStar x p q = ⟪activeGrad P xStar x p, activeGrad P xStar x q⟫_ℝ :=
  rfl

end BasicDefs

section ActiveGramFinite
variable {ι ιEq ιIneq : Type*} [Fintype ι]

private lemma activeGrad_linearIndependent_of_hasLICQ
    [Finite ιEq] [Finite ιIneq]
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {x : EuclideanSpace ℝ ι}
    (hlicq : P.HasLICQ x) :
    LinearIndependent ℝ (activeGrad P x x) := by
  classical
  let _ : Fintype ιEq := Fintype.ofFinite _
  let _ : Fintype ιIneq := Fintype.ofFinite _
  have hgrad := (P.hasLICQ_iff_gradient x).1 hlicq
  rw [Fintype.linearIndependent_iff] at hgrad ⊢
  intro c hc
  have hc' : ∑ k : ιEq ⊕ {j : ιIneq // j ∈ P.activeSet x},
      (Sum.elim (fun i ↦ c (Sum.inl i)) (fun j ↦ -c (Sum.inr j))) k •
        (Sum.elim (fun i ↦ ∇ (P.eqCon i) x) (fun j ↦ ∇ (P.ineqCon j.1) x)) k = 0 := by
    rw [Fintype.sum_sum_type] at hc ⊢
    simpa [Sum.elim_inl, Sum.elim_inr, neg_smul, smul_neg, activeGrad_inl, activeGrad_inr] using hc
  have hz := hgrad _ hc'
  rintro (i | j)
  · exact hz (Sum.inl i)
  · have hzj := hz (Sum.inr j)
    change -c (Sum.inr j) = 0 at hzj
    exact neg_eq_zero.1 hzj

private lemma linearIndependent_activeGrad_of_isPosDef_activeGram
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) (xStar x : EuclideanSpace ℝ ι)
    [Finite ιEq] [Finite (ActiveIdx P xStar)] :
    (activeGram P xStar x).PosDef ↔ LinearIndependent ℝ (activeGrad P xStar x) := by
  classical
  let _ : Fintype ιEq := Fintype.ofFinite _
  let _ : Fintype (ActiveIdx P xStar) := Fintype.ofFinite _
  have hsymm : (activeGram P xStar x).IsHermitian := by
    ext p q
    simp [activeGram_apply, real_inner_comm]
  have hquad : ∀ c : ιEq ⊕ ActiveIdx P xStar → ℝ,
      c ⬝ᵥ (activeGram P xStar x *ᵥ c) =
        ‖∑ k, c k • activeGrad P xStar x k‖ ^ 2 := fun c ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change c p * ∑ q, activeGram P xStar x p q * c q =
      ∑ q, c p * (c q * ⟪activeGrad P xStar x p, activeGrad P xStar x q⟫_ℝ)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [activeGram_apply]; ring
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun hpd c hc ↦ ?_, fun hli ↦ Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun c hc ↦ ?_⟩
  · by_contra hne
    have hne' : c ≠ 0 := fun h0 ↦ hne fun i ↦ congr_fun h0 i
    have hpos := hpd.dotProduct_mulVec_pos hne'
    rw [star_trivial, hquad c, hc, norm_zero, sq, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · rw [star_trivial, hquad c]
    exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hc (funext (hli c h0)))

private lemma activeGram_posDef_of_hasLICQ
    [Finite ιEq] [Finite ιIneq]
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {xStar : EuclideanSpace ℝ ι}
    (hlicq : P.HasLICQ xStar) :
    (activeGram P xStar xStar).PosDef :=
  (linearIndependent_activeGrad_of_isPosDef_activeGram P xStar xStar).2
    (activeGrad_linearIndependent_of_hasLICQ P hlicq)

end ActiveGramFinite

variable {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq] [Fintype ιIneq]

/-- Local equality-constrained saddle multiplier map
`α(x) := G(x)⁻¹ *ᵥ (fun k ↦ -⟪activeGrad x k, ∇ f(x)⟫ + β * activeConVec x k)`. -/
@[expose]
noncomputable def saddleMult (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) (xStar x : EuclideanSpace ℝ ι) : ιEq ⊕ ActiveIdx P xStar → ℝ := by
  classical
  exact (activeGram P xStar x)⁻¹ *ᵥ
    (fun k ↦ -⟪activeGrad P xStar x k, ∇ P.obj x⟫_ℝ + β * activeConVec P xStar x k)

theorem saddleMult_def (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) (xStar x : EuclideanSpace ℝ ι) :
    saddleMult P β xStar x = by
      classical
      exact (activeGram P xStar x)⁻¹ *ᵥ
        (fun k ↦ -⟪activeGrad P xStar x k, ∇ P.obj x⟫_ℝ + β * activeConVec P xStar x k) :=
  rfl

/-- Smooth local equality-constrained saddle representation of Safe Gradient Flow:
`saddleFlow P β xStar x = -∇ f(x) - ∑ k, saddleMult P β xStar x k • activeGrad P xStar x k`. -/
@[expose]
noncomputable def saddleFlow (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) (xStar x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := by
  classical
  exact -∇ P.obj x - ∑ k, saddleMult P β xStar x k • activeGrad P xStar x k

theorem saddleFlow_def (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) (xStar x : EuclideanSpace ℝ ι) :
    saddleFlow P β xStar x = by
      classical
      exact -∇ P.obj x - ∑ k, saddleMult P β xStar x k • activeGrad P xStar x k :=
  rfl

private lemma contDiffAt_gradient_of_contDiffAt {k : ℕ}
    {φ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hφ : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) φ x) :
    ContDiffAt ℝ k (∇ φ) x :=
  (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap.contDiff.contDiffAt.comp
    x (hφ.fderiv_right (by exact_mod_cast (by omega : k + 1 ≤ k + 1)))

private lemma continuousAt_gradient_of_contDiffAt_one
    {φ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hφ : ContDiffAt ℝ 1 φ x) :
    ContinuousAt (∇ φ) x :=
  (contDiffAt_gradient_of_contDiffAt (k := 0) (by simpa using hφ)).continuousAt

omit [Fintype ιEq] [Fintype ιIneq] in
private lemma contDiffAt_activeConVec_entry
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) (xStar : EuclideanSpace ℝ ι)
    {x : EuclideanSpace ℝ ι} {k : ℕ∞ω}
    (hEq : ∀ i, ContDiffAt ℝ k (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ k (P.ineqCon j) x)
    (p : ιEq ⊕ ActiveIdx P xStar) :
    ContDiffAt ℝ k (fun y ↦ activeConVec P xStar y p) x := by
  rcases p with i | j
  · simpa only [activeConVec_inl] using hEq i
  · simpa only [activeConVec_inr] using (hIneq j.1).neg

omit [Fintype ιEq] [Fintype ιIneq] in
private lemma contDiffAt_activeGrad_entry
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) (xStar : EuclideanSpace ℝ ι)
    {x : EuclideanSpace ℝ ι} {k : ℕ}
    (hEq : ∀ i, ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (P.ineqCon j) x)
    (p : ιEq ⊕ ActiveIdx P xStar) :
    ContDiffAt ℝ k (fun y ↦ activeGrad P xStar y p) x := by
  rcases p with i | j
  · simpa only [activeGrad_inl] using contDiffAt_gradient_of_contDiffAt (hEq i)
  · simpa only [activeGrad_inr] using (contDiffAt_gradient_of_contDiffAt (hIneq j.1)).neg

omit [Fintype ιEq] [Fintype ιIneq] in
private lemma contDiffAt_activeGram_entry
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) (xStar : EuclideanSpace ℝ ι)
    {x : EuclideanSpace ℝ ι} {k : ℕ}
    (hEq : ∀ i, ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (P.ineqCon j) x)
    (p q : ιEq ⊕ ActiveIdx P xStar) :
    ContDiffAt ℝ k (fun y ↦ activeGram P xStar y p q) x := by
  have hp := contDiffAt_activeGrad_entry P xStar hEq hIneq p
  have hq := contDiffAt_activeGrad_entry P xStar hEq hIneq q
  simpa only [activeGram_apply] using hp.inner ℝ hq

private lemma contDiffAt_matrix_inv_entry {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : EuclideanSpace ℝ ι → Matrix κ κ ℝ} {x : EuclideanSpace ℝ ι} {k : ℕ}
    (hM : ∀ p q : κ, ContDiffAt ℝ k (fun y ↦ M y p q) x) (hU : IsUnit (M x))
    (p q : κ) :
    ContDiffAt ℝ k (fun y ↦ (M y)⁻¹ p q) x := by
  classical
  have hdet : ContDiffAt ℝ k (fun y ↦ (M y).det) x := by
    have heq : (fun y ↦ (M y).det) = fun y ↦ ∑ σ : Equiv.Perm κ,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : κ, M y (σ r) r := by
      ext y; simp [Matrix.det_apply']
    rw [heq]
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul <|
      contDiffAt_prod fun r _ ↦ hM (σ r) r
  have hadj : ContDiffAt ℝ k (fun y ↦ (M y).adjugate p q) x := by
    have heq : (fun y ↦ (M y).adjugate p q) = fun y ↦
        (Matrix.updateRow (M y) q (Pi.single p (1 : ℝ))).det := by
      ext y; rw [Matrix.adjugate_apply]
    rw [heq]
    have hdet' : (fun y ↦ (Matrix.updateRow (M y) q (Pi.single p (1 : ℝ))).det) =
        fun y ↦ ∑ σ : Equiv.Perm κ, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ r : κ, (Matrix.updateRow (M y) q (Pi.single p (1 : ℝ))) (σ r) r := by
      ext y; simp [Matrix.det_apply']
    rw [hdet']
    refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul <| contDiffAt_prod fun r _ ↦ ?_
    by_cases h : σ r = q
    · simp only [Matrix.updateRow_apply, h, ↓reduceIte]; exact contDiffAt_const
    · simp only [Matrix.updateRow_apply, h, ↓reduceIte]; exact hM (σ r) r
  have hdet_ne : (M x).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have heq : (fun y ↦ (M y)⁻¹ p q) = fun y ↦ (M y).det⁻¹ * (M y).adjugate p q := by
    ext y; simp [Matrix.inv_def]
  rw [heq]
  exact (hdet.inv hdet_ne).mul hadj

private lemma contDiffAt_saddleMult_entry
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) {xStar x : EuclideanSpace ℝ ι} {k : ℕ}
    (hf : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (P.ineqCon j) x)
    (hpd : (activeGram P xStar x).PosDef)
    (p : ιEq ⊕ ActiveIdx P xStar) :
    ContDiffAt ℝ k (fun y ↦ saddleMult P β xStar y p) x := by
  classical
  have hgradf : ContDiffAt ℝ k (∇ P.obj) x := contDiffAt_gradient_of_contDiffAt hf
  have hg := fun q ↦ contDiffAt_activeGrad_entry P xStar hEq hIneq q
  have hc := fun q ↦ contDiffAt_activeConVec_entry P xStar hEq hIneq q
  have hG : ∀ a b, ContDiffAt ℝ k (fun y ↦ activeGram P xStar y a b) x :=
    contDiffAt_activeGram_entry P xStar hEq hIneq
  have hGinv : ∀ a b, ContDiffAt ℝ k (fun y ↦ (activeGram P xStar y)⁻¹ a b) x :=
    fun a b ↦ contDiffAt_matrix_inv_entry hG hpd.isUnit a b
  have hrhs : ∀ q, ContDiffAt ℝ k
      (fun y ↦ -⟪activeGrad P xStar y q, ∇ P.obj y⟫_ℝ + β * activeConVec P xStar y q) x :=
    fun q ↦ (((hg q).inner ℝ hgradf).neg).add
      (contDiffAt_const.mul ((hc q).of_le (Nat.cast_le.2 (Nat.le_succ k))))
  have heq : (fun y ↦ saddleMult P β xStar y p) =
      fun y ↦ ∑ q : ιEq ⊕ ActiveIdx P xStar, (activeGram P xStar y)⁻¹ p q *
        (-⟪activeGrad P xStar y q, ∇ P.obj y⟫_ℝ + β * activeConVec P xStar y q) := by
    ext y
    rw [saddleMult_def]
    simp only [mulVec, dotProduct]
  rw [heq]
  exact ContDiffAt.sum fun q _ ↦ (hGinv p q).mul (hrhs q)

private lemma contDiffAt_saddleFlow
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) {xStar x : EuclideanSpace ℝ ι} {k : ℕ}
    (hf : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (P.ineqCon j) x)
    (hpd : (activeGram P xStar x).PosDef) :
    ContDiffAt ℝ k (saddleFlow P β xStar) x := by
  classical
  have hgradf : ContDiffAt ℝ k (∇ P.obj) x := contDiffAt_gradient_of_contDiffAt hf
  have hg := fun p ↦ contDiffAt_activeGrad_entry P xStar hEq hIneq p
  have hmult := fun p ↦ contDiffAt_saddleMult_entry P β hf hEq hIneq hpd p
  have heq : saddleFlow P β xStar =
      fun y ↦ -∇ P.obj y - ∑ p : ιEq ⊕ ActiveIdx P xStar,
        saddleMult P β xStar y p • activeGrad P xStar y p := by
    ext y
    rw [saddleFlow_def]
  rw [heq]
  exact hgradf.neg.sub (ContDiffAt.sum fun p _ ↦ (hmult p).smul (hg p))

omit [Fintype ιEq] in
private lemma sum_active_neg_grad
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    {xStar : EuclideanSpace ℝ ι} (lamStar : ιIneq → ℝ)
    [DecidablePred (fun j : ιIneq ↦ j ∈ P.activeSet xStar)]
    (hinact_zero : ∀ j, j ∉ P.activeSet xStar → lamStar j = 0)
    (y : EuclideanSpace ℝ ι) :
    ∑ j : ActiveIdx P xStar, lamStar j.1 • (-∇ (P.ineqCon j.1) y) =
      -(∑ j : ιIneq, lamStar j • ∇ (P.ineqCon j) y) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ j ∈ P.activeSet xStar)]
  have hinact : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∉ P.activeSet xStar),
      lamStar j • ∇ (P.ineqCon j) y = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hinact_zero j (Finset.mem_filter.1 hj).2, zero_smul]
  rw [hinact, add_zero, ← Finset.sum_neg_distrib]
  symm
  let F := Finset.univ.filter (fun j : ιIneq ↦ j ∈ P.activeSet xStar)
  have hsub : ∑ j ∈ F, -(lamStar j • ∇ (P.ineqCon j) y) =
      ∑ j : ActiveIdx P xStar, -(lamStar j.1 • ∇ (P.ineqCon j.1) y) :=
    Finset.sum_subtype F (fun _ ↦ by simp [F]) (fun j ↦ -(lamStar j • ∇ (P.ineqCon j) y))
  rw [hsub]
  exact Finset.sum_congr rfl fun j _ ↦ (smul_neg _ _).symm

private lemma saddleMult_xStar_eq
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) {xStar : EuclideanSpace ℝ ι} {μStar : ιEq → ℝ} {lamStar : ιIneq → ℝ}
    (hkkt : P.IsKKTPoint xStar μStar lamStar) (hlicq : P.HasLICQ xStar) :
    saddleMult P β xStar xStar = Sum.elim (fun i ↦ -μStar i) (fun j ↦ lamStar j.1) := by
  classical
  have hpd := activeGram_posDef_of_hasLICQ P hlicq
  obtain ⟨hfeas, -, -, hstat⟩ := (P.isKKTPoint_iff_gradient xStar μStar lamStar).1 hkkt
  have hfeas' := (P.isFeasible_iff xStar).1 hfeas
  have hc0 : activeConVec P xStar xStar = 0 := by
    ext p
    rcases p with i | j
    · exact hfeas'.1 i
    · have hj : P.ineqCon j.1 xStar = 0 := (P.mem_activeSet_iff).1 j.2
      simp [hj]
  have hsum_lam : ∑ j : ActiveIdx P xStar, lamStar j.1 • (-∇ (P.ineqCon j.1) xStar) =
      -(∑ j : ιIneq, lamStar j • ∇ (P.ineqCon j) xStar) :=
    sum_active_neg_grad P lamStar (fun j hj ↦ hkkt.lam_eq_zero_of_not_mem_activeSet hj) xStar
  let αStar : ιEq ⊕ ActiveIdx P xStar → ℝ := Sum.elim (fun i ↦ -μStar i) (fun j ↦ lamStar j.1)
  have hgradf_eq : -∇ P.obj xStar = ∑ k, αStar k • activeGrad P xStar xStar k := by
    rw [Fintype.sum_sum_type]
    simp only [αStar, Sum.elim_inl, Sum.elim_inr, activeGrad_inl, activeGrad_inr, neg_smul,
      Finset.sum_neg_distrib, hsum_lam]
    have hstat' : ∇ P.obj xStar =
        (∑ i, μStar i • ∇ (P.eqCon i) xStar) + (∑ j, lamStar j • ∇ (P.ineqCon j) xStar) := by
      rw [← sub_eq_zero]; abel_nf at hstat ⊢; exact hstat
    rw [hstat']
    abel
  have hrhs : (fun k ↦ -⟪activeGrad P xStar xStar k, ∇ P.obj xStar⟫_ℝ +
      β * activeConVec P xStar xStar k) = activeGram P xStar xStar *ᵥ αStar := by
    ext k
    rw [hc0, Pi.zero_apply, mul_zero, add_zero, ← inner_neg_right, hgradf_eq, inner_sum]
    simp_rw [real_inner_smul_right, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [activeGram_apply, mul_comm]
  rw [saddleMult_def, hrhs, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit), one_mulVec]

private lemma saddleFlow_xStar_eq_zero
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) {xStar : EuclideanSpace ℝ ι} {μStar : ιEq → ℝ} {lamStar : ιIneq → ℝ}
    (hkkt : P.IsKKTPoint xStar μStar lamStar) (hlicq : P.HasLICQ xStar) :
    saddleFlow P β xStar xStar = 0 := by
  classical
  obtain ⟨-, -, -, hstat⟩ := (P.isKKTPoint_iff_gradient xStar μStar lamStar).1 hkkt
  rw [saddleFlow_def, saddleMult_xStar_eq P β hkkt hlicq, Fintype.sum_sum_type]
  have hsum_lam : ∑ j : ActiveIdx P xStar, lamStar j.1 • (-∇ (P.ineqCon j.1) xStar) =
      -(∑ j : ιIneq, lamStar j • ∇ (P.ineqCon j) xStar) :=
    sum_active_neg_grad P lamStar (fun j hj ↦ hkkt.lam_eq_zero_of_not_mem_activeSet hj) xStar
  simp only [Sum.elim_inl, Sum.elim_inr, activeGrad_inl, activeGrad_inr, neg_smul,
    Finset.sum_neg_distrib, hsum_lam]
  have hstat_neg := congrArg Neg.neg hstat
  simp only [neg_zero] at hstat_neg
  abel_nf at hstat_neg ⊢
  exact hstat_neg

private lemma activeGrad_inner_saddleFlow
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) {xStar x : EuclideanSpace ℝ ι}
    (hpd : (activeGram P xStar x).PosDef)
    (k : ιEq ⊕ ActiveIdx P xStar) :
    ⟪activeGrad P xStar x k, saddleFlow P β xStar x⟫_ℝ = -β * activeConVec P xStar x k := by
  classical
  have hG : activeGram P xStar x *ᵥ saddleMult P β xStar x =
      fun q ↦ -⟪activeGrad P xStar x q, ∇ P.obj x⟫_ℝ + β * activeConVec P xStar x q := by
    rw [saddleMult_def, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit), one_mulVec]
  rw [saddleFlow_def, inner_sub_right, inner_neg_right, inner_sum]
  simp_rw [real_inner_smul_right]
  have hsum : ∑ q, saddleMult P β xStar x q * ⟪activeGrad P xStar x k, activeGrad P xStar x q⟫_ℝ =
      (activeGram P xStar x *ᵥ saddleMult P β xStar x) k := by
    simp only [mulVec, dotProduct, activeGram_apply]
    exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
  rw [hsum, hG]
  ring

/-- **Local Active-Set Locking and Smooth Equality-Constrained Saddle Representation**:
near any $C^1$ KKT triple `(xStar, μStar, lamStar)` satisfying LICQ and strict complementarity with
`β > 0`, there is an open ball `Metric.ball xStar r₀` (`r₀ > 0`) on which `activeGram xStar x` is
positive definite, `safeGradientSet P β x` is nonempty, `safeGradientFlow P β x = saddleFlow P β
xStar x`, all active inequality multipliers `saddleMult P β xStar x (Sum.inr j)` are strictly
positive, and all inactive inequality constraints `j ∉ P.activeSet xStar` satisfy strict slackness
in `safeGradientSet`. -/
theorem exists_ball_safeGradientFlow_eq_saddleFlow
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {β : ℝ} (hβ : 0 < β)
    {xStar : EuclideanSpace ℝ ι} {μStar : ιEq → ℝ} {lamStar : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 1 P.obj xStar)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) xStar)
    (hIneq : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) xStar)
    (hkkt : P.IsKKTPoint xStar μStar lamStar)
    (hlicq : P.HasLICQ xStar)
    (hstrict : P.HasStrictComplementarity xStar lamStar) :
    ∃ r₀ > 0, ∀ x ∈ Metric.ball xStar r₀,
      (activeGram P xStar x).PosDef ∧
      (safeGradientSet P β x).Nonempty ∧
      safeGradientFlow P β x = saddleFlow P β xStar x ∧
      (∀ i : ιEq, ⟪∇ (P.eqCon i) x, safeGradientFlow P β x⟫_ℝ = -β * P.eqCon i x) ∧
      (∀ j ∈ P.activeSet xStar,
        ⟪-∇ (P.ineqCon j) x, safeGradientFlow P β x⟫_ℝ = β * P.ineqCon j x) ∧
      (∀ j : ActiveIdx P xStar, 0 < saddleMult P β xStar x (Sum.inr j)) ∧
      (∀ j : ιIneq, j ∉ P.activeSet xStar →
        ⟪-∇ (P.ineqCon j) x, safeGradientFlow P β x⟫_ℝ < β * P.ineqCon j x) := by
  classical
  have hgrad_ineq : ∀ j, ContinuousAt (∇ (P.ineqCon j)) xStar :=
    fun j ↦ continuousAt_gradient_of_contDiffAt_one (hIneq j)
  have hpd0 : (activeGram P xStar xStar).PosDef := activeGram_posDef_of_hasLICQ P hlicq
  have hG_cont : ContinuousAt (activeGram P xStar) xStar :=
    continuousAt_pi.2 fun p ↦ continuousAt_pi.2 fun q ↦
      (contDiffAt_activeGram_entry P (k := 0) xStar (by simpa using hEq)
        (by simpa using hIneq) p q).continuousAt
  have hev_pd : ∀ᶠ x in 𝓝 xStar, (activeGram P xStar x).PosDef := by
    have hopen : IsOpen {M : Matrix (ιEq ⊕ ActiveIdx P xStar) (ιEq ⊕ ActiveIdx P xStar) ℝ |
        ∀ c : ιEq ⊕ ActiveIdx P xStar → ℝ, c ≠ 0 → 0 < star c ⬝ᵥ M *ᵥ c} := by
      simpa only [RCLike.re_to_real] using
        (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := ιEq ⊕ ActiveIdx P xStar) (𝕜 := ℝ))
    have hmem : ∀ c : ιEq ⊕ ActiveIdx P xStar → ℝ, c ≠ 0 →
        0 < star c ⬝ᵥ activeGram P xStar xStar *ᵥ c :=
      fun c hc ↦ hpd0.dotProduct_mulVec_pos hc
    filter_upwards [hG_cont.eventually (hopen.mem_nhds hmem)] with x hx
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ hx
    ext p q
    simp [activeGram_apply, real_inner_comm]
  have hmult_cont : ∀ p : ιEq ⊕ ActiveIdx P xStar,
      ContinuousAt (fun x ↦ saddleMult P β xStar x p) xStar := fun p ↦
    (contDiffAt_saddleMult_entry P β (k := 0) (by simpa using hf)
      (by simpa using hEq) (by simpa using hIneq) hpd0 p).continuousAt
  have hflow_cont : ContinuousAt (saddleFlow P β xStar) xStar :=
    (contDiffAt_saddleFlow P β (k := 0) (by simpa using hf)
      (by simpa using hEq) (by simpa using hIneq) hpd0).continuousAt
  have hmult0 : saddleMult P β xStar xStar =
      Sum.elim (fun i ↦ -μStar i) (fun j ↦ lamStar j.1) :=
    saddleMult_xStar_eq P β hkkt hlicq
  have hflow0 : saddleFlow P β xStar xStar = 0 :=
    saddleFlow_xStar_eq_zero P β hkkt hlicq
  have hev_mult_pos : ∀ᶠ x in 𝓝 xStar, ∀ j : ActiveIdx P xStar,
      0 < saddleMult P β xStar x (Sum.inr j) := by
    refine Filter.eventually_all.2 fun j ↦ ?_
    have hval : 0 < saddleMult P β xStar xStar (Sum.inr j) := by
      rw [hmult0]
      exact hstrict.pos j.2
    exact (hmult_cont (Sum.inr j)).eventually (isOpen_Ioi.mem_nhds hval)
  have hfeas0 : P.IsFeasible xStar := ((P.isKKTPoint_iff xStar μStar lamStar).1 hkkt).1
  have hev_inact : ∀ᶠ x in 𝓝 xStar, ∀ j : ιIneq, j ∉ P.activeSet xStar →
      ⟪-∇ (P.ineqCon j) x, saddleFlow P β xStar x⟫_ℝ < β * P.ineqCon j x := by
    refine Filter.eventually_all.2 fun j ↦ ?_
    by_cases hj : j ∈ P.activeSet xStar
    · exact Eventually.of_forall fun _ h ↦ absurd hj h
    · have hc : ContinuousAt (fun x ↦ ⟪-∇ (P.ineqCon j) x, saddleFlow P β xStar x⟫_ℝ -
          β * P.ineqCon j x) xStar :=
        ((hgrad_ineq j).neg.inner hflow_cont).sub
          (continuousAt_const.mul (hIneq j).continuousAt)
      have hpos : 0 < β * P.ineqCon j xStar :=
        mul_pos hβ (hfeas0.ineqCon_pos_of_not_mem_activeSet hj)
      have hlt0 : ⟪-∇ (P.ineqCon j) xStar, saddleFlow P β xStar xStar⟫_ℝ -
          β * P.ineqCon j xStar < 0 := by
        rw [hflow0, inner_zero_right, zero_sub]
        linarith
      filter_upwards [hc.eventually (isOpen_Iio.mem_nhds hlt0)] with x hx _
      exact sub_neg.1 hx
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 (hev_pd.and (hev_mult_pos.and hev_inact))
  refine ⟨r₀, hr₀, fun x hx ↦ ?_⟩
  obtain ⟨hpd, hmult_pos, hinact⟩ := hball hx
  have heq_row : ∀ i : ιEq, ⟪∇ (P.eqCon i) x, saddleFlow P β xStar x⟫_ℝ = -β * P.eqCon i x :=
    fun i ↦ by
      simpa only [activeGrad_inl, activeConVec_inl] using
        activeGrad_inner_saddleFlow P β hpd (Sum.inl i)
  have hact_row : ∀ j ∈ P.activeSet xStar,
      ⟪-∇ (P.ineqCon j) x, saddleFlow P β xStar x⟫_ℝ = β * P.ineqCon j x :=
    fun j hj ↦ by
      have h := activeGrad_inner_saddleFlow P β hpd (Sum.inr ⟨j, hj⟩)
      simp only [activeGrad_inr, activeConVec_inr, mul_neg] at h
      linarith
  have hz_mem : saddleFlow P β xStar x ∈ safeGradientSet P β x := by
    rw [mem_safeGradientSet_iff P]
    refine ⟨heq_row, fun j ↦ ?_⟩
    by_cases hj : j ∈ P.activeSet xStar
    · exact (hact_row j hj).le
    · exact (hinact j hj).le
  have hne_x : (safeGradientSet P β x).Nonempty := ⟨saddleFlow P β xStar x, hz_mem⟩
  let μ_qp : ιEq → ℝ := fun i ↦ saddleMult P β xStar x (Sum.inl i)
  let lam_qp : ιIneq → ℝ := fun j ↦
    if hj : j ∈ P.activeSet xStar then saddleMult P β xStar x (Sum.inr ⟨j, hj⟩) else 0
  have hlam_nn : ∀ j, 0 ≤ lam_qp j := fun j ↦ by
    dsimp only [lam_qp]
    split_ifs with hj
    · exact (hmult_pos ⟨j, hj⟩).le
    · exact le_rfl
  have hcompl : ∀ j,
      lam_qp j * (⟪-∇ (P.ineqCon j) x, saddleFlow P β xStar x⟫_ℝ - β * P.ineqCon j x) = 0 :=
    fun j ↦ by
      dsimp only [lam_qp]
      split_ifs with hj
      · rw [hact_row j hj, sub_self, mul_zero]
      · rw [zero_mul]
  have hsum_lam_qp : ∑ j : ιIneq, lam_qp j • (-∇ (P.ineqCon j) x) =
      ∑ j : ActiveIdx P xStar,
        saddleMult P β xStar x (Sum.inr j) • activeGrad P xStar x (Sum.inr j) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ j ∈ P.activeSet xStar)]
    have hinact_sum : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∉ P.activeSet xStar),
        lam_qp j • (-∇ (P.ineqCon j) x) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjn : j ∉ P.activeSet xStar := (Finset.mem_filter.1 hj).2
        dsimp only [lam_qp]
        by_cases h : j ∈ P.activeSet xStar
        · exact absurd h hjn
        · simp [h]
    rw [hinact_sum, add_zero]
    let F := Finset.univ.filter (fun j : ιIneq ↦ j ∈ P.activeSet xStar)
    have hsub : ∑ j ∈ F, lam_qp j • (-∇ (P.ineqCon j) x) =
        ∑ j : ActiveIdx P xStar, lam_qp j.1 • (-∇ (P.ineqCon j.1) x) :=
      Finset.sum_subtype F (fun _ ↦ by simp [F]) (fun j ↦ lam_qp j • (-∇ (P.ineqCon j) x))
    rw [hsub]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [lam_qp]
    split_ifs with h
    · rw [activeGrad_inr]
    · exact absurd j.2 h
  have hstat : saddleFlow P β xStar x + ∇ P.obj x + ∑ i, μ_qp i • ∇ (P.eqCon i) x +
      ∑ j, lam_qp j • (-∇ (P.ineqCon j) x) = 0 := by
    rw [saddleFlow_def, Fintype.sum_sum_type, hsum_lam_qp]
    simp only [μ_qp, activeGrad_inl]
    abel
  have hflow_eq : saddleFlow P β xStar x = safeGradientFlow P β x :=
    (eq_safeGradientFlow_iff_exists_kkt hz_mem).2 ⟨μ_qp, lam_qp, hlam_nn, hcompl, hstat⟩
  refine ⟨hpd, hne_x, hflow_eq.symm, ?_, ?_, hmult_pos, ?_⟩
  · simpa only [← hflow_eq] using heq_row
  · simpa only [← hflow_eq] using hact_row
  · simpa only [← hflow_eq] using hinact

end NonlinearProgram

end ActiveSetSaddle

/-! ### 2. Explicit SGF Jacobian, Quadratic Taylor Remainder, and Hurwitz Spectrum under SSOSC -/

section JacobianAndSpectrum

variable {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq] [Fintype ιIneq]

namespace NonlinearProgram

/-- Symmetric continuous linear operator `H_L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι`
representing the second Fréchet derivative `P.lagrangianSecondDeriv xStar μStar lamStar` via
`⟪u, H_L v⟫_ℝ = P.lagrangianSecondDeriv xStar μStar lamStar u v`. -/
@[expose]
noncomputable def lagrangianHessianOp (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (xStar : EuclideanSpace ℝ ι) (μStar : ιEq → ℝ) (lamStar : ιIneq → ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap).comp
    (P.lagrangianSecondDeriv xStar μStar lamStar)

theorem lagrangianHessianOp_def (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (xStar : EuclideanSpace ℝ ι) (μStar : ιEq → ℝ) (lamStar : ιIneq → ℝ) :
    lagrangianHessianOp P xStar μStar lamStar =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap).comp
        (P.lagrangianSecondDeriv xStar μStar lamStar) :=
  rfl

@[simp, grind =]
theorem inner_lagrangianHessianOp (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (xStar : EuclideanSpace ℝ ι) (μStar : ιEq → ℝ) (lamStar : ιIneq → ℝ)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, lagrangianHessianOp P xStar μStar lamStar v⟫_ℝ =
      P.lagrangianSecondDeriv xStar μStar lamStar v u := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

theorem inner_lagrangianHessianOp_eq (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    {xStar : EuclideanSpace ℝ ι} (μStar : ιEq → ℝ) (lamStar : ιIneq → ℝ)
    (hf : ContDiffAt ℝ 2 P.obj xStar)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) xStar)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) xStar)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, lagrangianHessianOp P xStar μStar lamStar v⟫_ℝ =
      P.lagrangianSecondDeriv xStar μStar lamStar u v := by
  rw [inner_lagrangianHessianOp, P.lagrangianSecondDeriv_symm μStar lamStar hf hEq hIneq]

/-- Explicit SGF Jacobian operator at `(xStar, μStar, lamStar)`:
`J_F v = -Π_K (H_L v) - β • Π_{K^⊥} v`, where `K = P.activeKernel xStar`, `Π_K` is the
orthogonal projection onto `K`, `Π_{K^⊥} = id - Π_K`, and `H_L` is `lagrangianHessianOp P`. -/
@[expose]
noncomputable def sgfJacobian (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) (xStar : EuclideanSpace ℝ ι) (μStar : ιEq → ℝ) (lamStar : ιIneq → ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  -((Submodule.starProjection (P.activeKernel xStar)).comp
      (lagrangianHessianOp P xStar μStar lamStar)) -
    β • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) -
      Submodule.starProjection (P.activeKernel xStar))

theorem sgfJacobian_def (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) (xStar : EuclideanSpace ℝ ι) (μStar : ιEq → ℝ) (lamStar : ιIneq → ℝ) :
    sgfJacobian P β xStar μStar lamStar =
      -(Submodule.starProjection (P.activeKernel xStar)).comp
          (lagrangianHessianOp P xStar μStar lamStar) -
        β • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) -
          Submodule.starProjection (P.activeKernel xStar)) :=
  rfl

@[simp, grind =]
theorem sgfJacobian_apply (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) (xStar : EuclideanSpace ℝ ι) (μStar : ιEq → ℝ) (lamStar : ιIneq → ℝ)
    (v : EuclideanSpace ℝ ι) :
    sgfJacobian P β xStar μStar lamStar v =
      -Submodule.starProjection (P.activeKernel xStar)
          (lagrangianHessianOp P xStar μStar lamStar v) -
        β • (v - Submodule.starProjection (P.activeKernel xStar) v) :=
  rfl

private lemma activeGrad_sub_toDual_eq_gradient_lagrangian
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    {xStar : EuclideanSpace ℝ ι} {μStar : ιEq → ℝ} {lamStar : ιIneq → ℝ}
    [DecidablePred (fun j : ιIneq ↦ j ∈ P.activeSet xStar)]
    (hkkt : P.IsKKTPoint xStar μStar lamStar)
    (y : EuclideanSpace ℝ ι)
    (hf : DifferentiableAt ℝ P.obj y)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) y)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) y) :
    ∇ P.obj y +
      ∑ k : ιEq ⊕ ActiveIdx P xStar,
        (Sum.elim (fun i ↦ -μStar i) (fun j ↦ lamStar j.1)) k • activeGrad P xStar y k =
      ∇ (fun z ↦ P.lagrangian z μStar lamStar) y := by
  rw [P.gradient_lagrangian μStar lamStar hf hEq hIneq, Fintype.sum_sum_type]
  have hsum_lam : ∑ j : ActiveIdx P xStar, lamStar j.1 • (-∇ (P.ineqCon j.1) y) =
      -(∑ j : ιIneq, lamStar j • ∇ (P.ineqCon j) y) :=
    sum_active_neg_grad P lamStar (fun j hj ↦ hkkt.lam_eq_zero_of_not_mem_activeSet hj) y
  simp only [Sum.elim_inl, Sum.elim_inr, activeGrad_inl, activeGrad_inr, neg_smul,
    Finset.sum_neg_distrib, hsum_lam]
  abel

omit [Fintype ιIneq] in
private lemma starProjection_activeKernel_eq
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    {xStar : EuclideanSpace ℝ ι}
    [Fintype (ActiveIdx P xStar)]
    (v : EuclideanSpace ℝ ι) (γ : ιEq ⊕ ActiveIdx P xStar → ℝ)
    (hGγ : activeGram P xStar xStar *ᵥ γ = fun q ↦ ⟪activeGrad P xStar xStar q, v⟫_ℝ) :
    Submodule.starProjection (P.activeKernel xStar) v =
      v - ∑ p : ιEq ⊕ ActiveIdx P xStar, γ p • activeGrad P xStar xStar p := by
  let p₀ : EuclideanSpace ℝ ι := v - ∑ k, γ k • activeGrad P xStar xStar k
  have hp₀_mem : p₀ ∈ P.activeKernel xStar := by
    rw [P.mem_activeKernel_iff_gradient]
    have hinner : ∀ k : ιEq ⊕ ActiveIdx P xStar, ⟪activeGrad P xStar xStar k, p₀⟫_ℝ = 0 :=
      fun k ↦ by
        dsimp only [p₀]
        rw [inner_sub_right, inner_sum]
        simp_rw [real_inner_smul_right]
        have hsum : ∑ q, γ q * ⟪activeGrad P xStar xStar k, activeGrad P xStar xStar q⟫_ℝ =
            (activeGram P xStar xStar *ᵥ γ) k := by
          simp only [mulVec, dotProduct, activeGram_apply]
          exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
        rw [hsum, hGγ, sub_self]
    refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
    · simpa only [activeGrad_inl] using hinner (Sum.inl i)
    · have h := hinner (Sum.inr ⟨j, hj⟩)
      simpa only [activeGrad_inr, inner_neg_left, neg_eq_zero] using h
  have hp₀_orth : ∀ w ∈ P.activeKernel xStar, ⟪v - p₀, w⟫_ℝ = 0 := fun w hw ↦ by
    have hvsub : v - p₀ = ∑ k, γ k • activeGrad P xStar xStar k := by dsimp [p₀]; abel
    rw [hvsub, sum_inner]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [real_inner_smul_left]
    rw [P.mem_activeKernel_iff_gradient] at hw
    rcases k with i | j
    · rw [activeGrad_inl, hw.1 i, mul_zero]
    · rw [activeGrad_inr, inner_neg_left, hw.2 j.1 j.2, neg_zero, mul_zero]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp₀_mem hp₀_orth

private lemma hasFDerivAt_saddleFlow_of_isKKTPoint
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) (β : ℝ)
    {xStar : EuclideanSpace ℝ ι} {μStar : ιEq → ℝ} {lamStar : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 2 P.obj xStar)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) xStar)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) xStar)
    (hkkt : P.IsKKTPoint xStar μStar lamStar) (hlicq : P.HasLICQ xStar) :
    HasFDerivAt (saddleFlow P β xStar) (sgfJacobian P β xStar μStar lamStar) xStar := by
  classical
  have hf_diff : DifferentiableAt ℝ P.obj xStar := hf.differentiableAt (by norm_num)
  have hEq_diff : ∀ i, DifferentiableAt ℝ (P.eqCon i) xStar :=
    fun i ↦ (hEq i).differentiableAt (by norm_num)
  have hIneq_diff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) xStar :=
    fun j ↦ (hIneq j).differentiableAt (by norm_num)
  have hpd := activeGram_posDef_of_hasLICQ P hlicq
  let κ := ιEq ⊕ ActiveIdx P xStar
  let αStar : κ → ℝ := Sum.elim (fun i ↦ -μStar i) (fun j ↦ lamStar j.1)
  let δα : EuclideanSpace ℝ ι → κ → ℝ := fun y ↦ saddleMult P β xStar y - αStar
  have hδα_xStar : δα xStar = 0 := by
    dsimp [δα, αStar]
    rw [saddleMult_xStar_eq P β hkkt hlicq, sub_self]
  have hL_cd : ContDiffAt ℝ 2 (fun z ↦ P.lagrangian z μStar lamStar) xStar :=
    P.contDiffAt_lagrangian μStar lamStar hf hEq hIneq
  have hgradL_cd : ContDiffAt ℝ 1 (∇ (fun z ↦ P.lagrangian z μStar lamStar)) xStar :=
    contDiffAt_gradient_of_contDiffAt (k := 1) hL_cd
  have hgradL_diff : DifferentiableAt ℝ (∇ (fun z ↦ P.lagrangian z μStar lamStar)) xStar :=
    hgradL_cd.differentiableAt one_ne_zero
  have hgradL_fd : HasFDerivAt (∇ (fun z ↦ P.lagrangian z μStar lamStar))
      (lagrangianHessianOp P xStar μStar lamStar) xStar := by
    have hd := hgradL_diff.hasFDerivAt
    refine hd.congr_fderiv ?_
    ext v u
    have heq : ∇ (fun z ↦ P.lagrangian z μStar lamStar) =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap) ∘
          (fderiv ℝ (fun z ↦ P.lagrangian z μStar lamStar)) := rfl
    rw [heq,
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap.hasFDerivAt.comp
        xStar ((hL_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero).hasFDerivAt).fderiv]
    rfl
  have hmult_diff : ∀ k : κ, DifferentiableAt ℝ (fun y ↦ saddleMult P β xStar y k) xStar :=
    fun k ↦ (contDiffAt_saddleMult_entry P β (k := 1) hf hEq hIneq hpd k).differentiableAt
      one_ne_zero
  have hδα_entry_diff : ∀ k : κ, DifferentiableAt ℝ (fun y ↦ δα y k) xStar :=
    fun k ↦ (hmult_diff k).sub (differentiableAt_const (αStar k))
  have hc_fd : ∀ q : κ, HasFDerivAt (fun y ↦ activeConVec P xStar y q)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (activeGrad P xStar xStar q)) xStar := by
    intro q
    rcases q with i | j
    · exact ((hEq i).differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt
    · have hg : HasFDerivAt (P.ineqCon j.1)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (∇ (P.ineqCon j.1) xStar)) xStar :=
        ((hIneq j.1).differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt
      exact hg.fun_neg.congr_fderiv (by rw [activeGrad_inr, map_neg])
  have hG_fd : ∀ k : κ, HasFDerivAt (fun y ↦ activeGrad P xStar y k)
      (fderiv ℝ (fun y ↦ activeGrad P xStar y k) xStar) xStar := fun k ↦
    ((contDiffAt_activeGrad_entry P xStar (k := 1) hEq hIneq k).differentiableAt
      one_ne_zero).hasFDerivAt
  have hsum_fd : HasFDerivAt
      (fun y ↦ ∑ k : κ, δα y k • activeGrad P xStar y k)
      (∑ k : κ, (fderiv ℝ (fun z ↦ δα z k) xStar).smulRight (activeGrad P xStar xStar k))
      xStar := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have h1 := (hδα_entry_diff k).hasFDerivAt.smul (hG_fd k)
    have hδαk : δα xStar k = 0 := congr_fun hδα_xStar k
    rw [hδαk, zero_smul, zero_add] at h1
    exact h1
  have hev_eq : saddleFlow P β xStar =ᶠ[𝓝 xStar]
      fun y ↦ -∇ (fun z ↦ P.lagrangian z μStar lamStar) y -
        ∑ k : κ, δα y k • activeGrad P xStar y k := by
    filter_upwards [(hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      Filter.eventually_all.2 fun i ↦
        ((hEq i).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      Filter.eventually_all.2 fun j ↦
        ((hIneq j).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)]
      with y hyf hyeq hyineq
    rw [saddleFlow_def, ← activeGrad_sub_toDual_eq_gradient_lagrangian P hkkt y hyf hyeq hyineq]
    simp only [δα, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    abel
  have hrhs_diff : HasFDerivAt (fun y ↦ -∇ (fun z ↦ P.lagrangian z μStar lamStar) y -
      ∑ k : κ, δα y k • activeGrad P xStar y k) _ xStar := hgradL_fd.neg.sub hsum_fd
  have hflow_fd := hrhs_diff.congr_of_eventuallyEq hev_eq
  let W_rhs : EuclideanSpace ℝ ι → κ → ℝ := fun y q ↦
    -⟪activeGrad P xStar y q, ∇ (fun z ↦ P.lagrangian z μStar lamStar) y⟫_ℝ +
      β * activeConVec P xStar y q
  have hev_Gδα : (fun y ↦ activeGram P xStar y *ᵥ δα y) =ᶠ[𝓝 xStar] W_rhs := by
    have hpd_ev : ∀ᶠ y in 𝓝 xStar, (activeGram P xStar y).PosDef := by
      have hGc : ContinuousAt (activeGram P xStar) xStar :=
        continuousAt_pi.2 fun p ↦ continuousAt_pi.2 fun q ↦
          (contDiffAt_activeGram_entry P (k := 0) xStar (fun i ↦ (hEq i).of_le one_le_two)
            (fun j ↦ (hIneq j).of_le one_le_two) p q).continuousAt
      have hopen : IsOpen {M : Matrix κ κ ℝ | ∀ c : κ → ℝ, c ≠ 0 → 0 < star c ⬝ᵥ M *ᵥ c} := by
        simpa only [RCLike.re_to_real] using
          (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := κ) (𝕜 := ℝ))
      filter_upwards [hGc.eventually (hopen.mem_nhds fun c hc ↦ hpd.dotProduct_mulVec_pos hc)]
        with y hy
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ hy
      ext p q; simp [activeGram_apply, real_inner_comm]
    filter_upwards [hpd_ev,
      (hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      Filter.eventually_all.2 fun i ↦
        ((hEq i).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      Filter.eventually_all.2 fun j ↦
        ((hIneq j).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)]
      with y hypd hyf hyeq hyineq
    have hmult_id : activeGram P xStar y *ᵥ saddleMult P β xStar y =
        fun q ↦ -⟪activeGrad P xStar y q, ∇ P.obj y⟫_ℝ + β * activeConVec P xStar y q := by
      rw [saddleMult_def, mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hypd.isUnit), one_mulVec]
    ext q
    simp only [δα, mulVec_sub, Pi.sub_apply, hmult_id]
    have hGq : (activeGram P xStar y *ᵥ αStar) q =
        ⟪activeGrad P xStar y q, ∑ r, αStar r • activeGrad P xStar y r⟫_ℝ := by
      rw [inner_sum]
      simp_rw [real_inner_smul_right, mulVec, dotProduct, activeGram_apply]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hGq]
    have hsum_L := activeGrad_sub_toDual_eq_gradient_lagrangian P hkkt y hyf hyeq hyineq
    have hsub_eq : ∑ r, αStar r • activeGrad P xStar y r =
        ∇ (fun z ↦ P.lagrangian z μStar lamStar) y - ∇ P.obj y := by
      dsimp only [αStar]
      rw [← hsum_L]
      abel
    rw [hsub_eq, inner_sub_right]
    dsimp only [W_rhs]
    ring
  have hW_rhs_fd : ∀ q : κ, HasFDerivAt (fun y ↦ W_rhs y q)
      (-(innerSL ℝ (activeGrad P xStar xStar q)).comp (lagrangianHessianOp P xStar μStar lamStar) +
        β • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (activeGrad P xStar xStar q))
      xStar := by
    intro q
    have hgradL0 : ∇ (fun z ↦ P.lagrangian z μStar lamStar) xStar = 0 := by
      have hk :=
        (P.isKKTPoint_iff_gradient_lagrangian μStar lamStar hf_diff hEq_diff hIneq_diff).1 hkkt
      exact hk.2.2.2
    have h1 := ((hG_fd q).inner ℝ hgradL_fd).neg.add ((hc_fd q).const_mul β)
    refine h1.congr_fderiv ?_
    ext v
    simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, hgradL0, inner_zero_right, add_zero, smul_apply, smul_eq_mul,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
  have hGδα_fd : ∀ p : κ, HasFDerivAt (fun y ↦ (activeGram P xStar y *ᵥ δα y) p)
      (∑ r : κ, (activeGram P xStar xStar p r) • fderiv ℝ (fun z ↦ δα z r) xStar) xStar := by
    intro p
    simp only [mulVec, dotProduct]
    refine HasFDerivAt.fun_sum fun r _ ↦ ?_
    have hGp_diff : DifferentiableAt ℝ (fun y ↦ activeGram P xStar y p r) xStar :=
      (contDiffAt_activeGram_entry P (k := 1) xStar hEq hIneq p r).differentiableAt one_ne_zero
    have h1 := hGp_diff.hasFDerivAt.mul (hδα_entry_diff r).hasFDerivAt
    have h0 : δα xStar r = 0 := congr_fun hδα_xStar r
    rw [h0, zero_smul, add_zero] at h1
    exact h1
  have hfderiv_δα : ∀ v : EuclideanSpace ℝ ι, ∀ q : κ,
      fderiv ℝ (fun z ↦ δα z q) xStar v =
        ((activeGram P xStar xStar)⁻¹ *ᵥ
          (fun r ↦ -⟪activeGrad P xStar xStar r, lagrangianHessianOp P xStar μStar lamStar v⟫_ℝ +
            β * ⟪activeGrad P xStar xStar r, v⟫_ℝ)) q := by
    intro v q
    have hv_eq : activeGram P xStar xStar *ᵥ (fun r ↦ fderiv ℝ (fun z ↦ δα z r) xStar v) =
        fun r ↦ -⟪activeGrad P xStar xStar r, lagrangianHessianOp P xStar μStar lamStar v⟫_ℝ +
          β * ⟪activeGrad P xStar xStar r, v⟫_ℝ := by
      ext r
      have hev_r : (fun y ↦ (activeGram P xStar y *ᵥ δα y) r) =ᶠ[𝓝 xStar] fun y ↦ W_rhs y r :=
        hev_Gδα.mono fun y hy ↦ congr_fun hy r
      have hderiv_r := (hGδα_fd r).unique ((hW_rhs_fd r).congr_of_eventuallyEq hev_r)
      have hr := congr_arg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦ L v) hderiv_r
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        add_apply, neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        InnerProductSpace.toDual_apply_apply] at hr
      rw [← hr]
      simp only [mulVec, dotProduct]
      exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl
    rw [← hv_eq, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit), one_mulVec]
  refine hflow_fd.congr_fderiv ?_
  ext v
  simp only [sub_apply, neg_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, sgfJacobian_apply]
  let γ₁ : κ → ℝ := (activeGram P xStar xStar)⁻¹ *ᵥ
    (fun q ↦ ⟪activeGrad P xStar xStar q, lagrangianHessianOp P xStar μStar lamStar v⟫_ℝ)
  have hγ₁ : activeGram P xStar xStar *ᵥ γ₁ =
      fun q ↦ ⟪activeGrad P xStar xStar q, lagrangianHessianOp P xStar μStar lamStar v⟫_ℝ := by
    dsimp only [γ₁]
    rw [mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit), one_mulVec]
  let γ₂ : κ → ℝ := (activeGram P xStar xStar)⁻¹ *ᵥ (fun q ↦ ⟪activeGrad P xStar xStar q, v⟫_ℝ)
  have hγ₂ : activeGram P xStar xStar *ᵥ γ₂ = fun q ↦ ⟪activeGrad P xStar xStar q, v⟫_ℝ := by
    dsimp only [γ₂]
    rw [mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit), one_mulVec]
  have h1 : ∑ k : κ, fderiv ℝ (fun z ↦ δα z k) xStar v • activeGrad P xStar xStar k =
      (-∑ k : κ, γ₁ k • activeGrad P xStar xStar k) +
      β • ∑ k : κ, γ₂ k • activeGrad P xStar xStar k := by
    have hsplit : ∀ k : κ, fderiv ℝ (fun z ↦ δα z k) xStar v = -γ₁ k + β * γ₂ k := by
      intro k
      dsimp only [γ₁, γ₂]
      rw [hfderiv_δα v k, ← Pi.neg_apply, ← smul_eq_mul, ← Pi.smul_apply, ← Pi.add_apply]
      rw [← Matrix.mulVec_neg, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
      congr 1
    simp_rw [hsplit, add_smul, neg_smul, mul_smul]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum]
  have hfull : -lagrangianHessianOp P xStar μStar lamStar v -
      ∑ k : κ, (fderiv ℝ (fun z ↦ δα z k) xStar) v • activeGrad P xStar xStar k =
      -Submodule.starProjection (P.activeKernel xStar)
          (lagrangianHessianOp P xStar μStar lamStar v) -
        β • (v - Submodule.starProjection (P.activeKernel xStar) v) := by
    rw [h1,
      starProjection_activeKernel_eq P (lagrangianHessianOp P xStar μStar lamStar v) γ₁ hγ₁,
      starProjection_activeKernel_eq P v γ₂ hγ₂]
    have hs1 : ∑ k : κ, γ₁ k • activeGrad P xStar xStar k =
        ∑ p : ιEq ⊕ ActiveIdx P xStar, γ₁ p • activeGrad P xStar xStar p :=
      Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl
    have hs2 : ∑ k : κ, γ₂ k • activeGrad P xStar xStar k =
        ∑ p : ιEq ⊕ ActiveIdx P xStar, γ₂ p • activeGrad P xStar xStar p :=
      Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl
    rw [hs1, hs2]
    abel_nf
  exact congrArg (fun x : EuclideanSpace ℝ ι ↦ x.ofLp _) hfull

/-- **Fréchet differentiability and explicit Jacobian of `safeGradientFlow P β`** at a $C^2$ KKT
point `(xStar, μStar, lamStar)` satisfying LICQ and strict complementarity (`0 < β`). -/
theorem hasFDerivAt_safeGradientFlow_of_isKKTPoint
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {β : ℝ} (hβ : 0 < β)
    {xStar : EuclideanSpace ℝ ι} {μStar : ιEq → ℝ} {lamStar : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 2 P.obj xStar)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) xStar)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) xStar)
    (hkkt : P.IsKKTPoint xStar μStar lamStar)
    (hlicq : P.HasLICQ xStar)
    (hstrict : P.HasStrictComplementarity xStar lamStar) :
    HasFDerivAt (safeGradientFlow P β) (sgfJacobian P β xStar μStar lamStar) xStar := by
  classical
  obtain ⟨r₀, hr₀, hball⟩ := exists_ball_safeGradientFlow_eq_saddleFlow P hβ
    (hf.of_le one_le_two) (fun i ↦ (hEq i).of_le one_le_two)
    (fun j ↦ (hIneq j).of_le one_le_two) hkkt hlicq hstrict
  have hev : safeGradientFlow P β =ᶠ[𝓝 xStar] saddleFlow P β xStar := by
    filter_upwards [Metric.ball_mem_nhds xStar hr₀] with x hx
    exact (hball x hx).2.2.1
  exact (hasFDerivAt_saddleFlow_of_isKKTPoint P β hf hEq hIneq hkkt hlicq).congr_of_eventuallyEq hev

/-- **$C^1$ local regularity of `safeGradientFlow P β`** at a $C^2$ KKT point satisfying LICQ and
strict complementarity (`0 < β`). -/
theorem contDiffAt_safeGradientFlow_of_isKKTPoint
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {β : ℝ} (hβ : 0 < β)
    {xStar : EuclideanSpace ℝ ι} {μStar : ιEq → ℝ} {lamStar : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 2 P.obj xStar)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) xStar)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) xStar)
    (hkkt : P.IsKKTPoint xStar μStar lamStar)
    (hlicq : P.HasLICQ xStar)
    (hstrict : P.HasStrictComplementarity xStar lamStar) :
    ContDiffAt ℝ 1 (safeGradientFlow P β) xStar := by
  classical
  obtain ⟨r₀, hr₀, hball⟩ := exists_ball_safeGradientFlow_eq_saddleFlow P hβ
    (hf.of_le one_le_two) (fun i ↦ (hEq i).of_le one_le_two)
    (fun j ↦ (hIneq j).of_le one_le_two) hkkt hlicq hstrict
  have hev : safeGradientFlow P β =ᶠ[𝓝 xStar] saddleFlow P β xStar := by
    filter_upwards [Metric.ball_mem_nhds xStar hr₀] with x hx
    exact (hball x hx).2.2.1
  have hpd := activeGram_posDef_of_hasLICQ P hlicq
  exact (contDiffAt_saddleFlow P β (k := 1) hf hEq hIneq hpd).congr_of_eventuallyEq hev

/-- **Quadratic Taylor Remainder for `safeGradientFlow P β`**: under $C^3$ regularity, LICQ, and
strict complementarity at a KKT point `(xStar, μStar, lamStar)` with `β > 0`, there exist `r₂ > 0`
and `L > 0` such that `‖safeGradientFlow P β x - J_F (x - xStar)‖ ≤ L * ‖x - xStar‖ ^ 2` for all
`x ∈ Metric.ball xStar r₂`. -/
theorem exists_ball_norm_safeGradientFlow_sub_sgfJacobian_le
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {β : ℝ} (hβ : 0 < β)
    {xStar : EuclideanSpace ℝ ι} {μStar : ιEq → ℝ} {lamStar : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 3 P.obj xStar)
    (hEq : ∀ i, ContDiffAt ℝ 3 (P.eqCon i) xStar)
    (hIneq : ∀ j, ContDiffAt ℝ 3 (P.ineqCon j) xStar)
    (hkkt : P.IsKKTPoint xStar μStar lamStar)
    (hlicq : P.HasLICQ xStar)
    (hstrict : P.HasStrictComplementarity xStar lamStar) :
    ∃ r₂ > 0, ∃ L > 0, ∀ x ∈ Metric.ball xStar r₂,
      ‖safeGradientFlow P β x - sgfJacobian P β xStar μStar lamStar (x - xStar)‖ ≤
        L * ‖x - xStar‖ ^ 2 := by
  classical
  have h2f : ContDiffAt ℝ 2 P.obj xStar := hf.of_le (by norm_num)
  have h2Eq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) xStar := fun i ↦ (hEq i).of_le (by norm_num)
  have h2Ineq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) xStar := fun j ↦ (hIneq j).of_le (by norm_num)
  have hpd := activeGram_posDef_of_hasLICQ P hlicq
  have hsad_c2 : ContDiffAt ℝ 2 (saddleFlow P β xStar) xStar :=
    contDiffAt_saddleFlow P β (k := 2) hf hEq hIneq hpd
  have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ (saddleFlow P β xStar)) xStar :=
    hsad_c2.fderiv_right (by norm_num)
  obtain ⟨K, t, ht_nhds, hK_lip⟩ := hfd_c1.exists_lipschitzOnWith
  obtain ⟨r_sad, hr_sad, hball_sad⟩ := exists_ball_safeGradientFlow_eq_saddleFlow P hβ
    (hf.of_le (by norm_num)) (fun i ↦ (hEq i).of_le (by norm_num))
    (fun j ↦ (hIneq j).of_le (by norm_num)) hkkt hlicq hstrict
  have hev_diff : ∀ᶠ y in 𝓝 xStar, DifferentiableAt ℝ (saddleFlow P β xStar) y :=
    (hsad_c2.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  obtain ⟨r_t, hr_t, hball_t⟩ := Metric.mem_nhds_iff.1 ht_nhds
  obtain ⟨r_d, hr_d, hball_d⟩ := Metric.eventually_nhds_iff.1 hev_diff
  let r₂ : ℝ := min r_sad (min r_t r_d)
  have hr₂ : 0 < r₂ := lt_min hr_sad (lt_min hr_t hr_d)
  let L : ℝ := (K : ℝ) / 2 + 1
  have hL : 0 < L := by positivity
  refine ⟨r₂, hr₂, L, hL, fun x hx ↦ ?_⟩
  have hx_ball_sad : x ∈ Metric.ball xStar r_sad :=
    lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_left _ _)
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, xStar + τ • (x - xStar) ∈ Metric.ball xStar r₂ := by
    intro τ hτ
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
    have hnorm : ‖x - xStar‖ < r₂ := by simpa [dist_eq_norm] using Metric.mem_ball.1 hx
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt hnorm
  have hseg_t : ∀ τ ∈ Icc (0 : ℝ) 1, xStar + τ • (x - xStar) ∈ t := fun τ hτ ↦
    hball_t (lt_of_lt_of_le (Metric.mem_ball.1 (hseg τ hτ))
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hseg_diff : ∀ τ ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (saddleFlow P β xStar) (xStar + τ • (x - xStar)) := fun τ hτ ↦
    hball_d (lt_of_lt_of_le (Metric.mem_ball.1 (hseg τ hτ))
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hseg_bound : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (saddleFlow P β xStar) (xStar + τ • (x - xStar)) -
        fderiv ℝ (saddleFlow P β xStar) xStar‖ ≤ (K : ℝ) * τ * ‖x - xStar‖ := fun τ hτ ↦ by
    have hdist := hK_lip.dist_le_mul (xStar + τ • (x - xStar)) (hseg_t τ hτ) xStar
      (hball_t (Metric.mem_ball_self hr_t))
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hτ.1] at hdist
    linarith
  have hrem := norm_sub_fderiv_le_of_fderiv_bound_segment zero_le_one hseg_diff hseg_bound
  have hfd_eq : fderiv ℝ (saddleFlow P β xStar) xStar = sgfJacobian P β xStar μStar lamStar :=
    (hasFDerivAt_saddleFlow_of_isKKTPoint P β h2f h2Eq h2Ineq hkkt hlicq).fderiv
  have hsad0 : saddleFlow P β xStar xStar = 0 :=
    saddleFlow_xStar_eq_zero P β hkkt hlicq
  simp only [one_smul, add_sub_cancel, one_pow, mul_one, hsad0, sub_zero, hfd_eq,
    ← (hball_sad x hx_ball_sad).2.2.1] at hrem
  have hKL : (K : ℝ) / 2 ≤ L := by dsimp [L]; linarith
  exact hrem.trans (mul_le_mul_of_nonneg_right hKL (sq_nonneg _))

private lemma activeKernel_proj_invariant_sgfJacobian
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) (xStar : EuclideanSpace ℝ ι) (μStar : ιEq → ℝ) (lamStar : ιIneq → ℝ)
    (v : EuclideanSpace ℝ ι) :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) -
        Submodule.starProjection (P.activeKernel xStar))
        (sgfJacobian P β xStar μStar lamStar v) =
      (-β) • (v - Submodule.starProjection (P.activeKernel xStar) v) := by
  let K := P.activeKernel xStar
  let projK := Submodule.starProjection K
  let projKp := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) - projK
  have hidem_proj : ∀ w : EuclideanSpace ℝ ι, projK (projK w) = projK w := fun w ↦
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem K w)
  have hker : projKp (projK (lagrangianHessianOp P xStar μStar lamStar v)) = 0 := by
    change projK (lagrangianHessianOp P xStar μStar lamStar v) -
      projK (projK (lagrangianHessianOp P xStar μStar lamStar v)) = 0
    rw [hidem_proj, sub_self]
  have hidem : projKp (v - projK v) = v - projK v := by
    change (v - projK v) - projK (v - projK v) = v - projK v
    rw [map_sub, hidem_proj, sub_self, sub_zero]
  change projKp (-projK (lagrangianHessianOp P xStar μStar lamStar v) - β • (v - projK v)) = _
  rw [map_sub, map_neg, hker, neg_zero, zero_sub, map_smul, hidem, neg_smul]

omit [Fintype ι] in
private lemma complex_eigenvector_split_sgfJacobian [Finite ι]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) {z : ℂ}
    (hz : Polynomial.aeval z (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).charpoly = 0) :
    ∃ u w : EuclideanSpace ℝ ι, (u ≠ 0 ∨ w ≠ 0) ∧
      A u = z.re • u - z.im • w ∧ A w = z.im • u + z.re • w := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  let M : Matrix ι ι ℝ := LinearMap.toMatrix b b (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
  have hM_cp : M.charpoly = (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).charpoly :=
    LinearMap.charpoly_toMatrix _ b
  have hzM : Polynomial.aeval z M.charpoly = 0 := hM_cp ▸ hz
  have haeval : (M.map (algebraMap ℝ ℂ)).charpoly.eval z = 0 := by
    rwa [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [Matrix.eval_charpoly] at haeval
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr haeval
  have hmv : (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
    apply eq_of_sub_eq_zero
    rw [sub_eq_zero]
    rw [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero] at hv_eq
    have hdiag : (Matrix.diagonal fun _ : ι ↦ z) *ᵥ v = z • v := by
      ext i; simp [Matrix.mulVec_diagonal]
    rw [hdiag] at hv_eq
    exact hv_eq.symm
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (v i).re)
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (v i).im)
  have hne : u ≠ 0 ∨ w ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hv_ne
    ext i
    have hu0 : (v i).re = 0 := congrArg (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i) h0.1
    have hw0 : (v i).im = 0 := congrArg (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i) h0.2
    exact Complex.ext hu0 hw0
  have hM_act : ∀ x : EuclideanSpace ℝ ι, A x = WithLp.toLp 2 (M *ᵥ x.ofLp) := fun x ↦ by
    apply WithLp.ofLp_injective 2
    ext i
    have hcomp : x = ∑ j : ι, (EuclideanSpace.basisFun ι ℝ).repr x j •
        (EuclideanSpace.basisFun ι ℝ) j :=
      ((EuclideanSpace.basisFun ι ℝ).sum_repr x).symm
    conv_lhs => rw [hcomp]
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_repr]
    simp only [M, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have heq_coord : ∀ i : ι,
      ((M *ᵥ u.ofLp) i : ℂ) + ((M *ᵥ w.ofLp) i : ℂ) * Complex.I =
        ((z.re • u - z.im • w).ofLp i : ℂ) + ((z.im • u + z.re • w).ofLp i : ℂ) * Complex.I :=
    fun i ↦ by
      have hi := congr_fun hmv i
      simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hre := congrArg Complex.re hi
      have him := congrArg Complex.im hi
      simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im] at hre him
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          mul_zero, Complex.ofReal_im, zero_mul, sub_self, add_zero, mulVec, dotProduct]
        simpa [u, w] using hre
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          mul_one, Complex.ofReal_re, zero_mul, add_zero, zero_add, mulVec, dotProduct]
        simpa [u, w] using him.trans (add_comm _ _)
  refine ⟨u, w, hne, ?_, ?_⟩
  · rw [hM_act u]
    apply WithLp.ofLp_injective 2
    ext i
    have hre := congrArg Complex.re (heq_coord i)
    simpa using hre
  · rw [hM_act w]
    apply WithLp.ofLp_injective 2
    ext i
    have him := congrArg Complex.im (heq_coord i)
    simpa using him

/-- **Real Negative Spectrum of `sgfJacobian P` under SSOSC**: at a $C^2$ KKT point satisfying
SSOSC (`0 < β`), every complex root `z : ℂ` of the characteristic polynomial of
`sgfJacobian P β xStar μStar lamStar` satisfies `z.im = 0 ∧ z.re < 0`. -/
theorem sgfJacobian_charpoly_root_real_neg_of_ssosc
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {β : ℝ} (hβ : 0 < β)
    {xStar : EuclideanSpace ℝ ι} {μStar : ιEq → ℝ} {lamStar : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 2 P.obj xStar)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) xStar)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) xStar)
    (hssosc : P.HasSSOSC xStar μStar lamStar)
    {z : ℂ}
    (hz : Polynomial.aeval z
      ((sgfJacobian P β xStar μStar lamStar :
        EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
        EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).charpoly = 0) :
    z.im = 0 ∧ z.re < 0 := by
  classical
  let J := sgfJacobian P β xStar μStar lamStar
  let K := P.activeKernel xStar
  let projK := Submodule.starProjection K
  let projKp := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) - projK
  obtain ⟨u, w, hne, hJu, hJw⟩ := complex_eigenvector_split_sgfJacobian J hz
  by_cases hperp : projKp u ≠ 0 ∨ projKp w ≠ 0
  · have hpu : (-β - z.re) • projKp u + z.im • projKp w = 0 := by
      have h1 := congrArg projKp hJu
      rw [activeKernel_proj_invariant_sgfJacobian P β xStar μStar lamStar u, map_sub, map_smul,
        map_smul] at h1
      change (-β) • projKp u = z.re • projKp u - z.im • projKp w at h1
      apply eq_of_sub_eq_zero
      rw [sub_zero, sub_smul]
      have h1' : (-β) • projKp u + z.im • projKp w = z.re • projKp u := by
        rw [h1]; abel
      rw [← h1']
      abel
    have hpw : (-z.im) • projKp u + (-β - z.re) • projKp w = 0 := by
      have h2 := congrArg projKp hJw
      rw [activeKernel_proj_invariant_sgfJacobian P β xStar μStar lamStar w, map_add, map_smul,
        map_smul] at h2
      change (-β) • projKp w = z.im • projKp u + z.re • projKp w at h2
      apply eq_of_sub_eq_zero
      rw [sub_zero, sub_smul]
      have h2' : (-β) • projKp w - z.im • projKp u = z.re • projKp w := by
        rw [h2]; abel
      rw [← h2', neg_smul]
      abel
    have hsq : ((-β - z.re) ^ 2 + z.im ^ 2) * (‖projKp u‖ ^ 2 + ‖projKp w‖ ^ 2) = 0 := by
      have heq1 : (-β - z.re) • ((-β - z.re) • projKp u + z.im • projKp w) -
          z.im • ((-z.im) • projKp u + (-β - z.re) • projKp w) = 0 := by
        rw [hpu, hpw, smul_zero, smul_zero, sub_zero]
      have hvec1 : ((-β - z.re) ^ 2 + z.im ^ 2) • projKp u = 0 := by
        have hcalc : ((-β - z.re) ^ 2 + z.im ^ 2) • projKp u =
            (-β - z.re) • ((-β - z.re) • projKp u + z.im • projKp w) -
            z.im • ((-z.im) • projKp u + (-β - z.re) • projKp w) := by
          simp only [smul_add, smul_smul]; module
        rw [hcalc, heq1]
      have heq2 : z.im • ((-β - z.re) • projKp u + z.im • projKp w) +
          (-β - z.re) • ((-z.im) • projKp u + (-β - z.re) • projKp w) = 0 := by
        rw [hpu, hpw, smul_zero, smul_zero, add_zero]
      have hvec2 : ((-β - z.re) ^ 2 + z.im ^ 2) • projKp w = 0 := by
        have hcalc : ((-β - z.re) ^ 2 + z.im ^ 2) • projKp w =
            z.im • ((-β - z.re) • projKp u + z.im • projKp w) +
            (-β - z.re) • ((-z.im) • projKp u + (-β - z.re) • projKp w) := by
          simp only [smul_add, smul_smul]; module
        rw [hcalc, heq2]
      rcases smul_eq_zero.1 hvec1 with hs | hu0
      · rw [hs, zero_mul]
      · rcases smul_eq_zero.1 hvec2 with hs | hw0
        · rw [hs, zero_mul]
        · exact absurd ⟨hu0, hw0⟩
            (not_and_or.2 (Or.elim hperp (fun h ↦ Or.inl h) (fun h ↦ Or.inr h)))
    have hnorm_pos : 0 < ‖projKp u‖ ^ 2 + ‖projKp w‖ ^ 2 := by
      rcases hperp with hu | hw
      · exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.2 hu))
          (by linarith [sq_nonneg ‖projKp w‖])
      · exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.2 hw))
          (by linarith [sq_nonneg ‖projKp u‖])
    have hs : (-β - z.re) ^ 2 + z.im ^ 2 = 0 := (mul_eq_zero.1 hsq).resolve_right hnorm_pos.ne'
    have him : z.im = 0 := by nlinarith [sq_nonneg (-β - z.re), sq_nonneg z.im]
    have hre : -β - z.re = 0 := by nlinarith [sq_nonneg (-β - z.re), sq_nonneg z.im]
    exact ⟨him, by linarith⟩
  · push Not at hperp
    have huK : u ∈ K := by
      have hsub : u - projK u = 0 := hperp.1
      rw [sub_eq_zero.1 hsub]
      exact Submodule.starProjection_apply_mem K u
    have hwK : w ∈ K := by
      have hsub : w - projK w = 0 := hperp.2
      rw [sub_eq_zero.1 hsub]
      exact Submodule.starProjection_apply_mem K w
    have hJ_ker : ∀ a ∈ K, ∀ b ∈ K, ⟪a, J b⟫_ℝ = -P.lagrangianSecondDeriv xStar μStar lamStar a b :=
      fun a ha b hb ↦ by
        have hpa : projK a = a := Submodule.starProjection_eq_self_iff.2 ha
        have hpb : projK b = b := Submodule.starProjection_eq_self_iff.2 hb
        change ⟪a, -projK (lagrangianHessianOp P xStar μStar lamStar b) - β • (b - projK b)⟫_ℝ = _
        rw [hpb, sub_self, smul_zero, sub_zero, inner_neg_right,
          ← Submodule.inner_starProjection_left_eq_right, hpa,
          inner_lagrangianHessianOp_eq P μStar lamStar hf hEq hIneq]
    have hJ_symm : ⟪u, J w⟫_ℝ = ⟪w, J u⟫_ℝ := by
      rw [hJ_ker u huK w hwK, hJ_ker w hwK u huK,
        P.lagrangianSecondDeriv_symm μStar lamStar hf hEq hIneq]
    have h_sum_im : ⟪u, J w⟫_ℝ - ⟪w, J u⟫_ℝ = z.im * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
      rw [hJw, hJu, inner_add_right, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm w u]
      ring
    have hnorm_pos : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
      rcases hne with hu | hw
      · exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.2 hu)) (by linarith [sq_nonneg ‖w‖])
      · exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.2 hw)) (by linarith [sq_nonneg ‖u‖])
    have him : z.im = 0 := by
      have : z.im * (‖u‖ ^ 2 + ‖w‖ ^ 2) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hnorm_pos.ne'
    have h_sum_re : ⟪u, J u⟫_ℝ + ⟪w, J w⟫_ℝ = z.re * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
      rw [hJu, hJw, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm w u]
      ring
    have hneg_quad : ⟪u, J u⟫_ℝ + ⟪w, J w⟫_ℝ < 0 := by
      rw [hJ_ker u huK u huK, hJ_ker w hwK w hwK]
      rcases hne with hu | hw
      · have hpu := hssosc.pos huK hu
        have hpw : 0 ≤ P.lagrangianSecondDeriv xStar μStar lamStar w w := by
          by_cases hw0 : w = 0
          · simp [hw0]
          · exact (hssosc.pos hwK hw0).le
        linarith
      · have hpw := hssosc.pos hwK hw
        have hpu : 0 ≤ P.lagrangianSecondDeriv xStar μStar lamStar u u := by
          by_cases hu0 : u = 0
          · simp [hu0]
          · exact (hssosc.pos huK hu0).le
        linarith
    have hre : z.re < 0 := by
      have hmul : z.re * (‖u‖ ^ 2 + ‖w‖ ^ 2) < 0 := by linarith
      exact neg_of_mul_neg_left hmul hnorm_pos.le
    exact ⟨him, hre⟩

/-- **Hurwitz Stability of `sgfJacobian P` under SSOSC**: at a $C^2$ point satisfying SSOSC and
`0 < β`, `sgfJacobian P β xStar μStar lamStar` is Hurwitz stable. -/
theorem isHurwitzStable_sgfJacobian_of_ssosc
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {β : ℝ} (hβ : 0 < β)
    {xStar : EuclideanSpace ℝ ι} {μStar : ιEq → ℝ} {lamStar : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 2 P.obj xStar)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) xStar)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) xStar)
    (hssosc : P.HasSSOSC xStar μStar lamStar) :
    (sgfJacobian P β xStar μStar lamStar).IsHurwitzStable := by
  rw [ContinuousLinearMap.isHurwitzStable_iff]
  exact fun _ hz ↦ (sgfJacobian_charpoly_root_real_neg_of_ssosc P hβ hf hEq hIneq hssosc hz).2

end NonlinearProgram

end JacobianAndSpectrum

end PaperLib.Optimization
