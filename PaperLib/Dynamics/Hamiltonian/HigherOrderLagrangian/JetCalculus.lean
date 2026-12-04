module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Higher-Order Jet Prolongations, Partial Gradients, and Formal Total Time Derivatives

This module develops coordinate-free higher-order jet calculus on arbitrary real normed and Hilbert
spaces as the analytical foundation for higher-order Euler–Lagrange equations, nonlocal variational
conservation laws, and autonomous Jacobi–Ostrogradsky invariants: $N$-jet prolongations and
truncations (`PaperLib.Dynamics.jetCurve`, `PaperLib.Dynamics.jetTruncate`), Schwarz mixed-partial
commutation along smooth two-parameter families (`PaperLib.Dynamics.deriv_param_iteratedDeriv_eq`),
partial slot derivatives and Riesz partial gradients with higher-order variational chain rules
(`PaperLib.Dynamics.jetSlotFDeriv`, `PaperLib.Dynamics.jetSlotGrad`,
`PaperLib.Dynamics.deriv_lagrangian_jetCurve_family_zero`), iterated formal total time derivatives
(`PaperLib.Dynamics.formalTotalDeriv`, `PaperLib.Dynamics.iteratedFormalTotalDeriv`), and concrete
positive and non-smooth sharpness witnesses on $\mathbb{R}$.

## Main definitions

- `PaperLib.Dynamics.jetCurve`, `PaperLib.Dynamics.jetTruncate`: $N$-jet prolongation and jet
  truncation.
- `PaperLib.Dynamics.jetSlotFDeriv`, `PaperLib.Dynamics.jetSlotGrad`: partial slot Fréchet
  derivatives and Riesz partial gradients.
- `PaperLib.Dynamics.formalTotalDeriv`, `PaperLib.Dynamics.iteratedFormalTotalDeriv`: formal
  total time derivative and its iterates on jet bundles.
- `PaperLib.Dynamics.quadJetWitnessLagrangian`, `PaperLib.Dynamics.peanoMixedPartialFamily`:
  concrete quadratic and Peano mixed-partial witness families on $\mathbb{R}$.

## Main results

- `PaperLib.Dynamics.contDiff_jetCurve`, `PaperLib.Dynamics.hasDerivAt_jetCurve`,
  `PaperLib.Dynamics.deriv_jetCurve`, `PaperLib.Dynamics.jetCurve_comp_add_right`: smoothness,
  time derivative, and translation invariance of $N$-jet prolongations.
- `PaperLib.Dynamics.contDiff_uncurry_iteratedDeriv_snd`,
  `PaperLib.Dynamics.contDiff_jetCurve_family`, `PaperLib.Dynamics.contDiff_of_uncurry_zero`,
  `PaperLib.Dynamics.contDiff_paramVariation`, `PaperLib.Dynamics.deriv_param_iteratedDeriv_eq`:
  smoothness and mixed-partial commutation for two-parameter trajectory families.
- `PaperLib.Dynamics.contDiff_jetSlotFDeriv`, `PaperLib.Dynamics.contDiff_jetSlotGrad`,
  `PaperLib.Dynamics.contDiff_jetSlotGrad_along`,
  `PaperLib.Dynamics.hasDerivAt_lagrangian_jetCurve_family`,
  `PaperLib.Dynamics.deriv_lagrangian_jetCurve_family_zero`,
  `PaperLib.Dynamics.contDiff_deriv_lagrangian_jetCurve_family_zero`,
  `PaperLib.Dynamics.hasDerivAt_autonomous_lagrangian_jetCurve`: regularity of partial slot
  gradients and higher-order variational chain rules.
- `PaperLib.Dynamics.contDiff_formalTotalDeriv`,
  `PaperLib.Dynamics.contDiff_iteratedFormalTotalDeriv`,
  `PaperLib.Dynamics.formalTotalDeriv_time_indep`,
  `PaperLib.Dynamics.iteratedFormalTotalDeriv_time_indep`,
  `PaperLib.Dynamics.hasDerivAt_eval_jetCurve`, `PaperLib.Dynamics.formalTotalDeriv_jetCurve`,
  `PaperLib.Dynamics.iteratedFormalTotalDeriv_jetCurve`: regularity, time-independence, and
  iterated trajectory evaluation of formal total time derivatives.
- `PaperLib.Dynamics.quadJetWitness_summary`,
  `PaperLib.Dynamics.peanoMixedPartialFamily_mixed_deriv_ne`,
  `PaperLib.Dynamics.not_contDiff_uncurry_peanoMixedPartialFamily`: concrete positive and
  sharpness witnesses on $\mathbb{R}$.

## References

* D. J. Saunders, *The Geometry of Jet Bundles*, London Mathematical Society Lecture Note
  Series 142, Cambridge University Press, 1989, `doi:10.1017/cbo9780511526411`.
* P. J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed., Graduate Texts
  in Mathematics 107, Springer-Verlag, New York, 1993, `doi:10.1007/978-1-4612-4350-2`.
-/

public section

namespace PaperLib.Dynamics

open Function InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

/-! ### Higher-order jet truncations and jet prolongations -/

section JetTruncate

variable {E : Type*}

/-- Canonical jet truncation
$\pi_{A, B} : (\mathrm{Fin}(B + 1) \to E) \to (\mathrm{Fin}(A + 1) \to E)$ for $A \le B$,
restricting a $B$-jet tuple to its first $A + 1$ entries. -/
def jetTruncate {A B : ℕ} (h : A ≤ B) (z : Fin (B + 1) → E) : Fin (A + 1) → E :=
  fun i ↦ z ⟨i.1, by omega⟩

/-- Definitional formula for `PaperLib.Dynamics.jetTruncate`. -/
lemma jetTruncate_def {A B : ℕ} (h : A ≤ B) (z : Fin (B + 1) → E) :
    jetTruncate h z = fun i ↦ z ⟨i.1, by omega⟩ := by rfl

/-- Coordinate evaluation of `PaperLib.Dynamics.jetTruncate`. -/
@[simp, grind =]
lemma jetTruncate_apply {A B : ℕ} (h : A ≤ B) (z : Fin (B + 1) → E) (i : Fin (A + 1)) :
    jetTruncate h z i = z ⟨i.1, by omega⟩ := by rfl

/-- Jet truncation at equal order is the identity on $(\mathrm{Fin}(A + 1) \to E)$. -/
@[simp]
lemma jetTruncate_rfl {A : ℕ} (z : Fin (A + 1) → E) :
    jetTruncate (le_refl A) z = z := by
  ext i; rfl

end JetTruncate

section JetProlongation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $N$-jet prolongation $j^N q : \mathbb{R} \to (\mathrm{Fin}(N + 1) \to E)$ of a curve
$q : \mathbb{R} \to E$, mapping time $t$ to $(q^{(0)}(t), \dots, q^{(N)}(t))$. -/
noncomputable def jetCurve (N : ℕ) (q : ℝ → E) (t : ℝ) : Fin (N + 1) → E :=
  fun k ↦ iteratedDeriv k q t

/-- Definitional formula for `PaperLib.Dynamics.jetCurve`. -/
lemma jetCurve_def (N : ℕ) (q : ℝ → E) (t : ℝ) :
    jetCurve N q t = fun (k : Fin (N + 1)) ↦ iteratedDeriv k q t := by rfl

/-- Slot evaluation of the $N$-jet prolongation $j^N q(t)$ at $k \in \mathrm{Fin}(N + 1)$. -/
@[simp, grind =]
lemma jetCurve_apply (N : ℕ) (q : ℝ → E) (t : ℝ) (k : Fin (N + 1)) :
    jetCurve N q t k = iteratedDeriv k q t := by rfl

/-- The zeroth slot of the $N$-jet prolongation $j^N q(t)$ evaluates to $q(t)$. -/
lemma jetCurve_zero_apply (N : ℕ) (q : ℝ → E) (t : ℝ) :
    jetCurve N q t 0 = q t := by simp

/-- Truncating the $B$-jet prolongation $j^B q(t)$ to order $A \le B$ recovers $j^A q(t)$. -/
@[simp, grind =]
lemma jetTruncate_jetCurve {A B : ℕ} (h : A ≤ B) (q : ℝ → E) (t : ℝ) :
    jetTruncate h (jetCurve B q t) = jetCurve A q t := by
  ext i; rfl

/-- Jet truncation $\pi_{A, B}$ is $C^m$ for every smoothness order
$m \in \mathbb{N}_\infty^\omega$. -/
theorem contDiff_jetTruncate {m : ℕ∞ω} {A B : ℕ} (h : A ≤ B) :
    ContDiff ℝ m (jetTruncate h : (Fin (B + 1) → E) → Fin (A + 1) → E) :=
  contDiff_pi.mpr fun i ↦ contDiff_apply ℝ (fun _ : Fin (B + 1) ↦ E) ⟨i.1, by omega⟩

/-- Every iterated time derivative of a $C^\infty$ curve $q : \mathbb{R} \to E$ is $C^\infty$. -/
theorem contDiff_iteratedDeriv {q : ℝ → E} (hq : ContDiff ℝ ∞ q) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k q) := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).symm.contDiff.comp
    (hq.iteratedFDeriv_right (m := ∞) (by simp))

/-- If $q : \mathbb{R} \to E$ is $C^\infty$, then its $N$-jet prolongation $j^N q$ is $C^\infty$. -/
theorem contDiff_jetCurve {N : ℕ} {q : ℝ → E} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (jetCurve N q) :=
  contDiff_pi.mpr fun k ↦ contDiff_iteratedDeriv hq k

/-- Scalar homogeneity of the $N$-jet prolongation: $j^N(c \cdot q)(t) = c \cdot j^N q(t)$. -/
theorem jetCurve_const_smul (N : ℕ) (c : ℝ) (q : ℝ → E) (t : ℝ) :
    jetCurve N (c • q) t = c • jetCurve N q t := by
  ext k; simp

/-- Additivity of the $N$-jet prolongation on $C^\infty$ curves. -/
theorem jetCurve_add {N : ℕ} {q₁ q₂ : ℝ → E}
    (hq₁ : ContDiff ℝ ∞ q₁) (hq₂ : ContDiff ℝ ∞ q₂) (t : ℝ) :
    jetCurve N (q₁ + q₂) t = jetCurve N q₁ t + jetCurve N q₂ t := by
  ext k
  exact iteratedDeriv_add
    ((hq₁.of_le (by simp : (k.1 : ℕ∞ω) ≤ ∞)).contDiffAt)
    ((hq₂.of_le (by simp : (k.1 : ℕ∞ω) ≤ ∞)).contDiffAt)

/-- Time-shift invariance of the $N$-jet prolongation:
$j^N(s \mapsto q(s + c))(t) = j^N q(t + c)$. -/
theorem jetCurve_comp_add_right (N : ℕ) (q : ℝ → E) (c t : ℝ) :
    jetCurve N (fun s ↦ q (s + c)) t = jetCurve N q (t + c) := by
  ext k
  simpa only [jetCurve_apply] using congr_fun (iteratedDeriv_comp_add_const k q c) t

/-- At every $t \in \mathbb{R}$, the $N$-jet prolongation of a $C^\infty$ curve $q$ has derivative
$k \mapsto (j^{N+1} q)_{k+1}(t) = q^{(k+1)}(t)$. -/
theorem hasDerivAt_jetCurve {N : ℕ} {q : ℝ → E} (hq : ContDiff ℝ ∞ q) (t : ℝ) :
    HasDerivAt (jetCurve N q) (fun k ↦ jetCurve (N + 1) q t k.succ) t := by
  refine hasDerivAt_pi.mpr fun k ↦ ?_
  have hd : DifferentiableAt ℝ (iteratedDeriv k q) t :=
    (contDiff_iteratedDeriv hq k).differentiable (by simp) t
  simpa only [jetCurve_apply, Fin.val_succ, iteratedDeriv_succ] using hd.hasDerivAt

/-- Time derivative of the $N$-jet prolongation of a $C^\infty$ curve $q$. -/
theorem deriv_jetCurve {N : ℕ} {q : ℝ → E} (hq : ContDiff ℝ ∞ q) (t : ℝ) :
    deriv (jetCurve N q) t = fun k ↦ jetCurve (N + 1) q t k.succ :=
  (hasDerivAt_jetCurve hq t).deriv

/-- Componentwise time derivative of the $N$-jet prolongation of a $C^\infty$ curve $q$. -/
theorem deriv_jetCurve_apply {N : ℕ} {q : ℝ → E} (hq : ContDiff ℝ ∞ q) (t : ℝ)
    (k : Fin (N + 1)) :
    deriv (jetCurve N q) t k = jetCurve (N + 1) q t k.succ :=
  congr_fun (deriv_jetCurve hq t) k

end JetProlongation

/-! ### Smoothness and mixed-partial commutation for two-parameter families -/

section TwoParameterFamilies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If $(\lambda, t) \mapsto q_\lambda(t)$ is $C^\infty$ on $\mathbb{R}^2$ and $q_0(t) = q(t)$ for
all $t \in \mathbb{R}$, then the base trajectory $q$ is $C^\infty$. -/
theorem contDiff_of_uncurry_zero {qFam : ℝ → ℝ → E} {q : ℝ → E}
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) (hq0 : ∀ t, qFam 0 t = q t) :
    ContDiff ℝ ∞ q := by
  have hq : q = fun t ↦ uncurry qFam (0, t) := funext fun t ↦ (hq0 t).symm
  rw [hq]
  exact hFam.comp (contDiff_const.prodMk contDiff_id)

private lemma hasDerivAt_uncurry_fst {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) (lam t : ℝ) :
    HasDerivAt (fun s ↦ F (s, t)) (fderiv ℝ F (lam, t) (1, 0)) lam :=
  ((hF.differentiable (by simp) (lam, t)).hasFDerivAt).comp_hasDerivAt lam
    ((hasDerivAt_id lam).prodMk (hasDerivAt_const lam t))

private lemma hasDerivAt_uncurry_snd {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) (lam t : ℝ) :
    HasDerivAt (fun s ↦ F (lam, s)) (fderiv ℝ F (lam, t) (0, 1)) t :=
  ((hF.differentiable (by simp) (lam, t)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_const t lam).prodMk (hasDerivAt_id t))

/-- If $(\lambda, t) \mapsto q_\lambda(t)$ is $C^\infty$ on $\mathbb{R}^2$, then its infinitesimal
variation field $\eta(t) = \partial_\lambda q_\lambda(t)|_{\lambda = 0}$ is $C^\infty$ on
$\mathbb{R}$. -/
theorem contDiff_paramVariation {qFam : ℝ → ℝ → E}
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) :
    ContDiff ℝ ∞ (fun t ↦ deriv (fun lam ↦ qFam lam t) 0) := by
  have heq : (fun t ↦ deriv (fun lam ↦ qFam lam t) 0) =
      fun t ↦ fderiv ℝ (uncurry qFam) (0, t) (1, 0) :=
    funext fun t ↦ (hasDerivAt_uncurry_fst hFam 0 t).deriv
  rw [heq]
  exact ((hFam.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

/-- For a $C^\infty$ two-parameter family $(\lambda, t) \mapsto q_\lambda(t)$ and every
$m \in \mathbb{N}$, the map $(\lambda, t) \mapsto q_\lambda^{(m)}(t)$ is $C^\infty$ on
$\mathbb{R}^2$. -/
theorem contDiff_uncurry_iteratedDeriv_snd {qFam : ℝ → ℝ → E}
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) (m : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv m (qFam p.1) p.2) := by
  induction m with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact hFam
  | succ m ih =>
    have heq : (fun p : ℝ × ℝ ↦ iteratedDeriv (m + 1) (qFam p.1) p.2) =
        fun p ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ iteratedDeriv m (qFam r.1) r.2) p (0, 1) := by
      ext ⟨lam, t⟩
      rw [iteratedDeriv_succ]
      exact (hasDerivAt_uncurry_snd ih lam t).deriv
    rw [heq]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- For a $C^\infty$ two-parameter family $(\lambda, t) \mapsto q_\lambda(t)$, the jet prolongation
map $(\lambda, t) \mapsto j^N q_\lambda(t)$ is $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_jetCurve_family {N : ℕ} {qFam : ℝ → ℝ → E}
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ jetCurve N (qFam p.1) p.2) :=
  contDiff_pi.mpr fun k ↦ contDiff_uncurry_iteratedDeriv_snd hFam k

/-- **Mixed-partial commutation for higher-order variations**: for any $C^\infty$ two-parameter
family $(\lambda, t) \mapsto q_\lambda(t)$ into a real normed space $E$, every $m \in \mathbb{N}$,
and every $t \in \mathbb{R}$,
$\partial_\lambda(q_\lambda^{(m)}(t))|_{\lambda = 0} =
\frac{\mathrm{d}^m}{\mathrm{d}t^m}(\partial_\lambda q_\lambda(\cdot)|_{\lambda = 0})(t)$. -/
theorem deriv_param_iteratedDeriv_eq {qFam : ℝ → ℝ → E}
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) (m : ℕ) (t : ℝ) :
    deriv (fun lam ↦ iteratedDeriv m (qFam lam) t) 0 =
      iteratedDeriv m (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) t := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    let F : ℝ × ℝ → E := fun p ↦ iteratedDeriv m (qFam p.1) p.2
    have hF : ContDiff ℝ ∞ F := contDiff_uncurry_iteratedDeriv_snd hFam m
    have hDF : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) (by simp)
    have hDF_at : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (0, t)) (0, t) :=
      (hDF.differentiable (by simp) (0, t)).hasFDerivAt
    have h_lhs_fn : (fun lam ↦ iteratedDeriv (m + 1) (qFam lam) t) =
        fun lam ↦ fderiv ℝ F (lam, t) (0, 1) := by
      ext lam
      rw [iteratedDeriv_succ]
      exact (hasDerivAt_uncurry_snd hF lam t).deriv
    have h_lhs_der : HasDerivAt (fun lam ↦ fderiv ℝ F (lam, t) (0, 1))
        (fderiv ℝ (fderiv ℝ F) (0, t) (1, 0) (0, 1)) 0 := by
      have h1 : HasDerivAt (fun lam ↦ fderiv ℝ F (lam, t))
          (fderiv ℝ (fderiv ℝ F) (0, t) (1, 0)) 0 :=
        hDF_at.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
      simpa using h1.clm_apply (hasDerivAt_const (0 : ℝ) ((0, 1) : ℝ × ℝ))
    have h_rhs_fn : iteratedDeriv m (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) =
        fun s ↦ fderiv ℝ F (0, s) (1, 0) := by
      ext s
      rw [← ih s]
      exact (hasDerivAt_uncurry_fst hF 0 s).deriv
    have h_rhs_der : HasDerivAt (fun s ↦ fderiv ℝ F (0, s) (1, 0))
        (fderiv ℝ (fderiv ℝ F) (0, t) (0, 1) (1, 0)) t := by
      have h2 : HasDerivAt (fun s ↦ fderiv ℝ F (0, s))
          (fderiv ℝ (fderiv ℝ F) (0, t) (0, 1)) t :=
        hDF_at.comp_hasDerivAt t ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
      simpa using h2.clm_apply (hasDerivAt_const t ((1, 0) : ℝ × ℝ))
    have hsymm : fderiv ℝ (fderiv ℝ F) (0, t) (1, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ F) (0, t) (0, 1) (1, 0) :=
      (hF.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)
    rw [h_lhs_fn, h_lhs_der.deriv, iteratedDeriv_succ, h_rhs_fn, h_rhs_der.deriv, hsymm]

end TwoParameterFamilies

/-! ### Partial slot Fréchet derivatives on real normed spaces -/

private lemma update_eq_add_single_sub {N : ℕ} {G : Type*} [AddCommGroup G]
    (z : Fin (N + 1) → G) (k : Fin (N + 1)) (v : G) :
    update z k v = z + Pi.single k (v - z k) := by
  ext j
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

section PartialSlotFDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $k$-th partial slot Fréchet derivative $\mathrm{D}_{q^{(k)}} L(t, z) \in E \to_L \mathbb{R}$
of a Lagrangian $L : \mathbb{R} \times (\mathrm{Fin}(N + 1) \to E) \to \mathbb{R}$ at $(t, z)$. -/
noncomputable def jetSlotFDeriv {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ)
    (k : Fin (N + 1)) (t : ℝ) (z : Fin (N + 1) → E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun v ↦ L (t, update z k v)) (z k)

/-- Definitional formula for `PaperLib.Dynamics.jetSlotFDeriv`. -/
lemma jetSlotFDeriv_def {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ)
    (k : Fin (N + 1)) (t : ℝ) (z : Fin (N + 1) → E) :
    jetSlotFDeriv L k t z = fderiv ℝ (fun v ↦ L (t, update z k v)) (z k) := by rfl

/-- When $L$ is Fréchet differentiable at $(t, z)$, its $k$-th partial slot derivative equals
$\mathrm{D}L(t, z)$ evaluated along the $k$-th jet coordinate embedding
$u \mapsto (0, \iota_k u)$. -/
theorem jetSlotFDeriv_apply_of_differentiableAt {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ}
    (k : Fin (N + 1)) {t : ℝ} {z : Fin (N + 1) → E}
    (hL : DifferentiableAt ℝ L (t, z)) (u : E) :
    jetSlotFDeriv L k t z u = fderiv ℝ L (t, z) (0, Pi.single k u) := by
  let ιk : E →L[ℝ] Fin (N + 1) → E := ContinuousLinearMap.single ℝ (fun _ ↦ E) k
  have hupd : (fun v ↦ L (t, update z k v)) = fun v ↦ L (t, z + ιk (v - z k)) := by
    ext v; rw [update_eq_add_single_sub]; rfl
  have hinner : HasFDerivAt (fun v : E ↦ (t, z + ιk (v - z k)))
      (ContinuousLinearMap.prod 0 ιk) (z k) := by
    have hsub : HasFDerivAt (fun v : E ↦ v - z k) (ContinuousLinearMap.id ℝ E) (z k) := by
      simpa using (hasFDerivAt_id (z k)).sub_const (z k)
    have hadd : HasFDerivAt (fun v : E ↦ z + ιk (v - z k)) ιk (z k) := by
      simpa using (ιk.hasFDerivAt.comp (z k) hsub).const_add z
    exact (hasFDerivAt_const t (z k)).prodMk hadd
  have hbase : (t, z + ιk (z k - z k)) = (t, z) := by simp
  have hL' : HasFDerivAt L (fderiv ℝ L (t, z)) (t, z + ιk (z k - z k)) := by
    rw [hbase]; exact hL.hasFDerivAt
  have hcomp : HasFDerivAt (fun v ↦ L (t, z + ιk (v - z k)))
      ((fderiv ℝ L (t, z)).comp (ContinuousLinearMap.prod 0 ιk)) (z k) :=
    hL'.comp (z k) hinner
  rw [jetSlotFDeriv_def, hupd, hcomp.fderiv]; rfl

/-- Decomposition of the jet-space directional derivative $\mathrm{D}L(t, z)(0, w)$ into the sum of
partial slot derivatives across $k \in \mathrm{Fin}(N + 1)$. -/
theorem fderiv_snd_eq_sum_jetSlotFDeriv {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ}
    {t : ℝ} {z : Fin (N + 1) → E} (hL : DifferentiableAt ℝ L (t, z))
    (w : Fin (N + 1) → E) :
    fderiv ℝ L (t, z) (0, w) = ∑ k : Fin (N + 1), jetSlotFDeriv L k t z (w k) := by
  have hw : ((0 : ℝ), w) = ∑ k : Fin (N + 1), ((0 : ℝ), Pi.single k (w k)) := by
    ext j
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hw, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (jetSlotFDeriv_apply_of_differentiableAt k hL (w k)).symm

/-- If $L : \mathbb{R} \times (\mathrm{Fin}(N + 1) \to E) \to \mathbb{R}$ is $C^\infty$, then its
$k$-th partial slot Fréchet derivative is $C^\infty$. -/
theorem contDiff_jetSlotFDeriv {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ}
    (hL : ContDiff ℝ ∞ L) (k : Fin (N + 1)) :
    ContDiff ℝ ∞ (fun p : ℝ × (Fin (N + 1) → E) ↦ jetSlotFDeriv L k p.1 p.2) := by
  let ιk : E →L[ℝ] ℝ × (Fin (N + 1) → E) :=
    ContinuousLinearMap.prod 0 (ContinuousLinearMap.single ℝ (fun _ ↦ E) k)
  let precomp : (ℝ × (Fin (N + 1) → E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × (Fin (N + 1) → E)) ℝ).flip ιk
  have heq : (fun p : ℝ × (Fin (N + 1) → E) ↦ jetSlotFDeriv L k p.1 p.2) =
      precomp ∘ fderiv ℝ L := by
    ext ⟨t, z⟩ u
    exact jetSlotFDeriv_apply_of_differentiableAt k (hL.differentiable (by simp) (t, z)) u
  rw [heq]
  exact precomp.contDiff.comp (hL.fderiv_right (m := ∞) (by simp))

end PartialSlotFDeriv

/-! ### Riesz partial gradients and variational chain rules on real Hilbert spaces -/

section PartialSlotGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The $k$-th Riesz partial gradient $\nabla_{q^{(k)}} L(t, z) \in E$ of a Lagrangian
$L : \mathbb{R} \times (\mathrm{Fin}(N + 1) \to E) \to \mathbb{R}$ on a real Hilbert space $E$. -/
noncomputable def jetSlotGrad {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ)
    (k : Fin (N + 1)) (t : ℝ) (z : Fin (N + 1) → E) : E :=
  gradient (fun v ↦ L (t, update z k v)) (z k)

/-- Definitional formula for `PaperLib.Dynamics.jetSlotGrad`. -/
lemma jetSlotGrad_def {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ)
    (k : Fin (N + 1)) (t : ℝ) (z : Fin (N + 1) → E) :
    jetSlotGrad L k t z = gradient (fun v ↦ L (t, update z k v)) (z k) := by rfl

/-- Representation of `PaperLib.Dynamics.jetSlotGrad` as the inverse Riesz dual of
`PaperLib.Dynamics.jetSlotFDeriv`. -/
lemma jetSlotGrad_eq_toDual_symm {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ)
    (k : Fin (N + 1)) (t : ℝ) (z : Fin (N + 1) → E) :
    jetSlotGrad L k t z = (toDual ℝ E).symm (jetSlotFDeriv L k t z) := by rfl

/-- Left inner product pairing with `PaperLib.Dynamics.jetSlotGrad` recovers
`PaperLib.Dynamics.jetSlotFDeriv`. -/
@[simp, grind =]
lemma inner_jetSlotGrad_left {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ)
    (k : Fin (N + 1)) (t : ℝ) (z : Fin (N + 1) → E) (w : E) :
    ⟪jetSlotGrad L k t z, w⟫_ℝ = jetSlotFDeriv L k t z w := by
  simp [jetSlotGrad_def, jetSlotFDeriv_def]

/-- Right inner product pairing with `PaperLib.Dynamics.jetSlotGrad` recovers
`PaperLib.Dynamics.jetSlotFDeriv`. -/
@[simp, grind =]
lemma inner_jetSlotGrad_right {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ)
    (k : Fin (N + 1)) (t : ℝ) (z : Fin (N + 1) → E) (w : E) :
    ⟪w, jetSlotGrad L k t z⟫_ℝ = jetSlotFDeriv L k t z w := by
  simp [jetSlotGrad_def, jetSlotFDeriv_def]

/-- For an autonomous Lagrangian lifted via $(t, z) \mapsto L_0(z)$, the $k$-th Riesz partial
gradient is independent of time $t$. -/
theorem jetSlotGrad_comp_snd_eq {N : ℕ} (L₀ : (Fin (N + 1) → E) → ℝ)
    (k : Fin (N + 1)) (t₁ t₂ : ℝ) (z : Fin (N + 1) → E) :
    jetSlotGrad (fun p : ℝ × (Fin (N + 1) → E) ↦ L₀ p.2) k t₁ z =
      jetSlotGrad (fun p : ℝ × (Fin (N + 1) → E) ↦ L₀ p.2) k t₂ z := by rfl

/-- If $L : \mathbb{R} \times (\mathrm{Fin}(N + 1) \to E) \to \mathbb{R}$ is $C^\infty$, then its
$k$-th Riesz partial gradient is $C^\infty$. -/
theorem contDiff_jetSlotGrad {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ}
    (hL : ContDiff ℝ ∞ L) (k : Fin (N + 1)) :
    ContDiff ℝ ∞ (fun p : ℝ × (Fin (N + 1) → E) ↦ jetSlotGrad L k p.1 p.2) :=
  (toDual ℝ E).symm.contDiff.comp (contDiff_jetSlotFDeriv hL k)

/-- If $L$ and $q$ are $C^\infty$, then the $k$-th slot momentum curve
$t \mapsto \nabla_{q^{(k)}} L(t, j^N q(t))$ is $C^\infty$. -/
theorem contDiff_jetSlotGrad_along {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ} {q : ℝ → E}
    (hL : ContDiff ℝ ∞ L) (hq : ContDiff ℝ ∞ q) (k : Fin (N + 1)) :
    ContDiff ℝ ∞ (fun t ↦ jetSlotGrad L k t (jetCurve N q t)) :=
  (contDiff_jetSlotGrad hL k).comp (contDiff_id.prodMk (contDiff_jetCurve hq))

/-- **Higher-order variational chain rule (raw parameter-derivative form)**: along any $C^\infty$
family $(\lambda, t) \mapsto q_\lambda(t)$ with $q_0 = q$ and $C^\infty$ Lagrangian $L$, the curve
$\lambda \mapsto L(t, j^N q_\lambda(t))$ has derivative
$\sum_{k=0}^N \langle \nabla_{q^{(k)}} L(t, j^N q(t)),
\partial_\lambda q_\lambda^{(k)}(t)|_{\lambda = 0} \rangle$ at $\lambda = 0$. -/
theorem hasDerivAt_lagrangian_jetCurve_family_raw {N : ℕ}
    {L : ℝ × (Fin (N + 1) → E) → ℝ} {qFam : ℝ → ℝ → E} {q : ℝ → E}
    (hL : ContDiff ℝ ∞ L) (hFam : ContDiff ℝ ∞ (uncurry qFam))
    (hq0 : ∀ t, qFam 0 t = q t) (t : ℝ) :
    HasDerivAt (fun lam ↦ L (t, jetCurve N (qFam lam) t))
      (∑ k : Fin (N + 1),
        ⟪jetSlotGrad L k t (jetCurve N q t),
          deriv (fun lam ↦ iteratedDeriv k (qFam lam) t) 0⟫_ℝ) 0 := by
  have hq_eq : qFam 0 = q := funext hq0
  have hjet_der : HasDerivAt (fun lam ↦ jetCurve N (qFam lam) t)
      (fun k ↦ deriv (fun lam ↦ iteratedDeriv k (qFam lam) t) 0) 0 :=
    hasDerivAt_pi.mpr fun k ↦
      (((contDiff_uncurry_iteratedDeriv_snd hFam k).comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0).hasDerivAt
  have hpair : HasDerivAt (fun lam : ℝ ↦ (t, jetCurve N (qFam lam) t))
      (0, fun k ↦ deriv (fun lam ↦ iteratedDeriv k (qFam lam) t) 0) 0 :=
    (hasDerivAt_const (0 : ℝ) t).prodMk hjet_der
  have hL_at : HasFDerivAt L (fderiv ℝ L (t, jetCurve N q t)) (t, jetCurve N (qFam 0) t) := by
    rw [hq_eq]
    exact (hL.differentiable (by simp) (t, jetCurve N q t)).hasFDerivAt
  have hcomp : HasDerivAt (fun lam ↦ L (t, jetCurve N (qFam lam) t))
      ((fderiv ℝ L (t, jetCurve N q t))
        (0, fun k ↦ deriv (fun lam ↦ iteratedDeriv k (qFam lam) t) 0)) 0 :=
    hL_at.comp_hasDerivAt 0 hpair
  have hval : (fderiv ℝ L (t, jetCurve N q t))
        (0, fun k ↦ deriv (fun lam ↦ iteratedDeriv k (qFam lam) t) 0) =
      ∑ k : Fin (N + 1),
        ⟪jetSlotGrad L k t (jetCurve N q t),
          deriv (fun lam ↦ iteratedDeriv k (qFam lam) t) 0⟫_ℝ := by
    rw [fderiv_snd_eq_sum_jetSlotFDeriv (hL.differentiable (by simp) (t, jetCurve N q t))]; simp
  rwa [hval] at hcomp

/-- Parameter derivative at $\lambda = 0$ of $\lambda \mapsto L(t, j^N q_\lambda(t))$ in raw
component-derivative form. -/
theorem deriv_lagrangian_jetCurve_family_zero_raw {N : ℕ}
    {L : ℝ × (Fin (N + 1) → E) → ℝ} {qFam : ℝ → ℝ → E} {q : ℝ → E}
    (hL : ContDiff ℝ ∞ L) (hFam : ContDiff ℝ ∞ (uncurry qFam))
    (hq0 : ∀ t, qFam 0 t = q t) (t : ℝ) :
    deriv (fun lam ↦ L (t, jetCurve N (qFam lam) t)) 0 =
      ∑ k : Fin (N + 1),
        ⟪jetSlotGrad L k t (jetCurve N q t),
          deriv (fun lam ↦ iteratedDeriv k (qFam lam) t) 0⟫_ℝ :=
  (hasDerivAt_lagrangian_jetCurve_family_raw hL hFam hq0 t).deriv

/-- **Higher-order variational chain rule**: along any $C^\infty$ family
$(\lambda, t) \mapsto q_\lambda(t)$ with $q_0 = q$, variation field
$\eta(t) = \partial_\lambda q_\lambda(t)|_{\lambda = 0}$, and $C^\infty$ Lagrangian $L$, the curve
$\lambda \mapsto L(t, j^N q_\lambda(t))$ has derivative
$\sum_{k=0}^N \langle \nabla_{q^{(k)}} L(t, j^N q(t)), \eta^{(k)}(t) \rangle$ at $\lambda = 0$. -/
theorem hasDerivAt_lagrangian_jetCurve_family {N : ℕ}
    {L : ℝ × (Fin (N + 1) → E) → ℝ} {qFam : ℝ → ℝ → E} {q : ℝ → E}
    (hL : ContDiff ℝ ∞ L) (hFam : ContDiff ℝ ∞ (uncurry qFam))
    (hq0 : ∀ t, qFam 0 t = q t) (t : ℝ) :
    HasDerivAt (fun lam ↦ L (t, jetCurve N (qFam lam) t))
      (∑ k : Fin (N + 1),
        ⟪jetSlotGrad L k t (jetCurve N q t),
          iteratedDeriv k (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) t⟫_ℝ) 0 := by
  have hraw := hasDerivAt_lagrangian_jetCurve_family_raw hL hFam hq0 t
  have hsum : (∑ k : Fin (N + 1),
        ⟪jetSlotGrad L k t (jetCurve N q t),
          deriv (fun lam ↦ iteratedDeriv k (qFam lam) t) 0⟫_ℝ) =
      ∑ k : Fin (N + 1),
        ⟪jetSlotGrad L k t (jetCurve N q t),
          iteratedDeriv k (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) t⟫_ℝ :=
    Finset.sum_congr rfl fun k _ ↦ by rw [deriv_param_iteratedDeriv_eq hFam k t]
  rwa [hsum] at hraw

/-- Parameter derivative at $\lambda = 0$ of $\lambda \mapsto L(t, j^N q_\lambda(t))$ expressed in
terms of the iterated time derivatives of the variation field
$\eta(s) = \partial_\lambda q_\lambda(s)|_{\lambda = 0}$. -/
theorem deriv_lagrangian_jetCurve_family_zero {N : ℕ}
    {L : ℝ × (Fin (N + 1) → E) → ℝ} {qFam : ℝ → ℝ → E} {q : ℝ → E}
    (hL : ContDiff ℝ ∞ L) (hFam : ContDiff ℝ ∞ (uncurry qFam))
    (hq0 : ∀ t, qFam 0 t = q t) (t : ℝ) :
    deriv (fun lam ↦ L (t, jetCurve N (qFam lam) t)) 0 =
      ∑ k : Fin (N + 1),
        ⟪jetSlotGrad L k t (jetCurve N q t),
          iteratedDeriv k (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) t⟫_ℝ :=
  (hasDerivAt_lagrangian_jetCurve_family hL hFam hq0 t).deriv

/-- For $C^\infty$ Lagrangian $L$ and $C^\infty$ family $q_\lambda$, the pointwise Lagrangian
variation $t \mapsto \partial_\lambda L(t, j^N q_\lambda(t))|_{\lambda = 0}$ is $C^\infty$ on
$\mathbb{R}$. -/
theorem contDiff_deriv_lagrangian_jetCurve_family_zero {N : ℕ}
    {L : ℝ × (Fin (N + 1) → E) → ℝ} {qFam : ℝ → ℝ → E}
    (hL : ContDiff ℝ ∞ L) (hFam : ContDiff ℝ ∞ (uncurry qFam)) :
    ContDiff ℝ ∞ (fun t ↦ deriv (fun lam ↦ L (t, jetCurve N (qFam lam) t)) 0) := by
  have hq : ContDiff ℝ ∞ (qFam 0) := contDiff_of_uncurry_zero hFam fun _ ↦ rfl
  have hη : ContDiff ℝ ∞ (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) :=
    contDiff_paramVariation hFam
  have heq : (fun t ↦ deriv (fun lam ↦ L (t, jetCurve N (qFam lam) t)) 0) =
      fun t ↦ ∑ k : Fin (N + 1),
        ⟪jetSlotGrad L k t (jetCurve N (qFam 0) t),
          iteratedDeriv k (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) t⟫_ℝ :=
    funext fun t ↦ deriv_lagrangian_jetCurve_family_zero hL hFam (fun _ ↦ rfl) t
  rw [heq]
  exact ContDiff.sum fun k _ ↦
    (contDiff_jetSlotGrad_along hL hq k).inner ℝ (contDiff_iteratedDeriv hη k)

/-- **Autonomous trajectory chain rule**: for a $C^\infty$ autonomous Lagrangian
$L_0 : (\mathrm{Fin}(N + 1) \to E) \to \mathbb{R}$ and a $C^\infty$ curve $q : \mathbb{R} \to E$,
the composite $s \mapsto L_0(j^N q(s))$ has derivative
$\sum_{k=0}^N \langle \nabla_{q^{(k)}} L(t, j^N q(t)), q^{(k+1)}(t) \rangle$ at $t$. -/
theorem hasDerivAt_autonomous_lagrangian_jetCurve {N : ℕ}
    {L₀ : (Fin (N + 1) → E) → ℝ} {q : ℝ → E}
    (hL₀ : ContDiff ℝ ∞ L₀) (hq : ContDiff ℝ ∞ q) (t : ℝ) :
    HasDerivAt (fun s ↦ L₀ (jetCurve N q s))
      (∑ k : Fin (N + 1),
        ⟪jetSlotGrad (fun p : ℝ × (Fin (N + 1) → E) ↦ L₀ p.2) k t (jetCurve N q t),
          iteratedDeriv (k.1 + 1) q t⟫_ℝ) t := by
  let L : ℝ × (Fin (N + 1) → E) → ℝ := fun p ↦ L₀ p.2
  have hL₀_at : HasFDerivAt L₀ (fderiv ℝ L₀ (jetCurve N q t)) (jetCurve N q t) :=
    (hL₀.differentiable (by simp) (jetCurve N q t)).hasFDerivAt
  have hL_at : HasFDerivAt L
      ((fderiv ℝ L₀ (jetCurve N q t)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin (N + 1) → E)))
      (t, jetCurve N q t) :=
    hL₀_at.comp (t, jetCurve N q t) (ContinuousLinearMap.snd ℝ ℝ (Fin (N + 1) → E)).hasFDerivAt
  have hcomp : HasDerivAt (fun s ↦ L₀ (jetCurve N q s))
      (fderiv ℝ L₀ (jetCurve N q t) (fun k ↦ jetCurve (N + 1) q t k.succ)) t :=
    hL₀_at.comp_hasDerivAt t (hasDerivAt_jetCurve hq t)
  have hval : fderiv ℝ L₀ (jetCurve N q t) (fun k ↦ jetCurve (N + 1) q t k.succ) =
      ∑ k : Fin (N + 1),
        ⟪jetSlotGrad L k t (jetCurve N q t), iteratedDeriv (k.1 + 1) q t⟫_ℝ := by
    have hzero : fderiv ℝ L₀ (jetCurve N q t) (fun k ↦ jetCurve (N + 1) q t k.succ) =
        fderiv ℝ L (t, jetCurve N q t) (0, fun k ↦ iteratedDeriv (k.1 + 1) q t) := by
      rw [hL_at.fderiv]; rfl
    rw [hzero, fderiv_snd_eq_sum_jetSlotFDeriv hL_at.differentiableAt]; simp
  rwa [hval] at hcomp

/-- Time derivative of $s \mapsto L_0(j^N q(s))$ for a $C^\infty$ autonomous Lagrangian $L_0$ and
$C^\infty$ trajectory $q$. -/
theorem deriv_autonomous_lagrangian_jetCurve {N : ℕ}
    {L₀ : (Fin (N + 1) → E) → ℝ} {q : ℝ → E}
    (hL₀ : ContDiff ℝ ∞ L₀) (hq : ContDiff ℝ ∞ q) (t : ℝ) :
    deriv (fun s ↦ L₀ (jetCurve N q s)) t =
      ∑ k : Fin (N + 1),
        ⟪jetSlotGrad (fun p : ℝ × (Fin (N + 1) → E) ↦ L₀ p.2) k t (jetCurve N q t),
          iteratedDeriv (k.1 + 1) q t⟫_ℝ :=
  (hasDerivAt_autonomous_lagrangian_jetCurve hL₀ hq t).deriv

end PartialSlotGrad

/-! ### Formal total time derivatives and iterates on jet bundles -/

section FormalTotalDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The formal total time derivative $\mathrm{D}_t \Phi :
\mathbb{R} \times (\mathrm{Fin}(M + 2) \to E) \to F$ of a jet-space map
$\Phi : \mathbb{R} \times (\mathrm{Fin}(M + 1) \to E) \to F$, defined by
$(\mathrm{D}_t \Phi)(t, z_0, \dots, z_{M+1}) =
\mathrm{D}\Phi(t, z_0, \dots, z_M)(1, (z_1, \dots, z_{M+1}))$. -/
noncomputable def formalTotalDeriv {M : ℕ}
    (Φ : ℝ × (Fin (M + 1) → E) → F) : ℝ × (Fin (M + 2) → E) → F :=
  fun p ↦ fderiv ℝ Φ (p.1, fun i ↦ p.2 i.castSucc) (1, fun i ↦ p.2 i.succ)

/-- Definitional formula for `PaperLib.Dynamics.formalTotalDeriv`. -/
lemma formalTotalDeriv_def {M : ℕ} (Φ : ℝ × (Fin (M + 1) → E) → F) :
    formalTotalDeriv Φ =
      fun p ↦ fderiv ℝ Φ (p.1, fun i ↦ p.2 i.castSucc) (1, fun i ↦ p.2 i.succ) := by rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.formalTotalDeriv`. -/
@[simp, grind =]
lemma formalTotalDeriv_apply {M : ℕ} (Φ : ℝ × (Fin (M + 1) → E) → F)
    (p : ℝ × (Fin (M + 2) → E)) :
    formalTotalDeriv Φ p =
      fderiv ℝ Φ (p.1, fun i ↦ p.2 i.castSucc) (1, fun i ↦ p.2 i.succ) := by rfl

/-- The $k$-fold iterated formal total time derivative
$\mathrm{D}_t^k \Phi : \mathbb{R} \times (\mathrm{Fin}(M + k + 1) \to E) \to F$. -/
noncomputable def iteratedFormalTotalDeriv :
    ∀ (k : ℕ) {M : ℕ}, (ℝ × (Fin (M + 1) → E) → F) → ℝ × (Fin (M + k + 1) → E) → F
  | 0, _, Φ => Φ
  | k + 1, _, Φ => formalTotalDeriv (iteratedFormalTotalDeriv k Φ)

/-- Zeroth iterate of `PaperLib.Dynamics.iteratedFormalTotalDeriv` is the identity. -/
@[simp, grind =]
lemma iteratedFormalTotalDeriv_zero {M : ℕ} (Φ : ℝ × (Fin (M + 1) → E) → F) :
    iteratedFormalTotalDeriv 0 Φ = Φ := by rfl

/-- Successor recursion step for `PaperLib.Dynamics.iteratedFormalTotalDeriv`. -/
@[simp, grind =]
lemma iteratedFormalTotalDeriv_succ (k : ℕ) {M : ℕ} (Φ : ℝ × (Fin (M + 1) → E) → F) :
    iteratedFormalTotalDeriv (k + 1) Φ = formalTotalDeriv (iteratedFormalTotalDeriv k Φ) := by rfl

/-- First iterate of `PaperLib.Dynamics.iteratedFormalTotalDeriv` agrees with
`PaperLib.Dynamics.formalTotalDeriv`. -/
lemma iteratedFormalTotalDeriv_one {M : ℕ} (Φ : ℝ × (Fin (M + 1) → E) → F) :
    iteratedFormalTotalDeriv 1 Φ = formalTotalDeriv Φ := by rfl

/-- If $\Phi : \mathbb{R} \times (\mathrm{Fin}(M + 1) \to E) \to F$ is $C^\infty$, then its formal
total time derivative $\mathrm{D}_t \Phi$ is $C^\infty$. -/
theorem contDiff_formalTotalDeriv {M : ℕ} {Φ : ℝ × (Fin (M + 1) → E) → F}
    (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (formalTotalDeriv Φ) := by
  have hbase : ContDiff ℝ ∞
      (fun p : ℝ × (Fin (M + 2) → E) ↦ (p.1, fun i : Fin (M + 1) ↦ p.2 i.castSucc)) :=
    contDiff_fst.prodMk
      (contDiff_pi.mpr fun i ↦
        (contDiff_apply ℝ (fun _ : Fin (M + 2) ↦ E) i.castSucc).comp contDiff_snd)
  have hdir : ContDiff ℝ ∞
      (fun p : ℝ × (Fin (M + 2) → E) ↦ ((1 : ℝ), fun i : Fin (M + 1) ↦ p.2 i.succ)) :=
    contDiff_const.prodMk
      (contDiff_pi.mpr fun i ↦
        (contDiff_apply ℝ (fun _ : Fin (M + 2) ↦ E) i.succ).comp contDiff_snd)
  exact ((hΦ.fderiv_right (m := ∞) (by simp)).comp hbase).clm_apply hdir

/-- If $\Phi : \mathbb{R} \times (\mathrm{Fin}(M + 1) \to E) \to F$ is $C^\infty$, then every
iterated formal total time derivative $\mathrm{D}_t^k \Phi$ is $C^\infty$. -/
theorem contDiff_iteratedFormalTotalDeriv (k : ℕ) {M : ℕ}
    {Φ : ℝ × (Fin (M + 1) → E) → F} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (iteratedFormalTotalDeriv k Φ) := by
  induction k with
  | zero => exact hΦ
  | succ k ih => exact contDiff_formalTotalDeriv ih

/-- If $\Phi$ is independent of its time slot ($\Phi(t, z) = \Phi(0, z)$ for all $t, z$), then
$\mathrm{D}_t \Phi$ is also independent of its time slot. -/
theorem formalTotalDeriv_time_indep {M : ℕ} {Φ : ℝ × (Fin (M + 1) → E) → F}
    (hΦ : ∀ t z, Φ (t, z) = Φ (0, z)) (t₁ t₂ : ℝ) (w : Fin (M + 2) → E) :
    formalTotalDeriv Φ (t₁, w) = formalTotalDeriv Φ (t₂, w) := by
  let z : Fin (M + 1) → E := fun i ↦ w i.castSucc
  have hshift : Φ ∘ (fun p : ℝ × (Fin (M + 1) → E) ↦ p + (t₁ - t₂, 0)) = Φ := by
    ext ⟨s, y⟩; simp [hΦ]
  have hfderiv : fderiv ℝ Φ (t₂, z) = fderiv ℝ Φ (t₁, z) := by
    calc
      fderiv ℝ Φ (t₂, z)
        = fderiv ℝ (Φ ∘ fun p ↦ p + (t₁ - t₂, 0)) (t₂, z) := by rw [hshift]
      _ = fderiv ℝ Φ ((t₂, z) + (t₁ - t₂, 0)) := fderiv_comp_add_right (t₁ - t₂, 0)
      _ = fderiv ℝ Φ (t₁, z) := by congr 1; ext <;> simp
  simp only [formalTotalDeriv_apply, z] at hfderiv ⊢
  rw [hfderiv]

/-- If $\Phi$ is independent of its time slot, then every iterate $\mathrm{D}_t^k \Phi$ is
independent of its time slot. -/
theorem iteratedFormalTotalDeriv_time_indep (k : ℕ) {M : ℕ}
    {Φ : ℝ × (Fin (M + 1) → E) → F} (hΦ : ∀ t z, Φ (t, z) = Φ (0, z))
    (t₁ t₂ : ℝ) (w : Fin (M + k + 1) → E) :
    iteratedFormalTotalDeriv k Φ (t₁, w) = iteratedFormalTotalDeriv k Φ (t₂, w) := by
  induction k generalizing t₁ t₂ with
  | zero => rw [iteratedFormalTotalDeriv_zero, hΦ t₁ w, hΦ t₂ w]
  | succ k ih =>
    rw [iteratedFormalTotalDeriv_succ]
    exact formalTotalDeriv_time_indep (fun t z ↦ ih t 0 z) t₁ t₂ w

/-- Along any $C^\infty$ trajectory $q : \mathbb{R} \to E$, a $C^\infty$ jet observable
$s \mapsto \Phi(s, j^M q(s))$ has time derivative $(\mathrm{D}_t \Phi)(t, j^{M+1} q(t))$. -/
theorem hasDerivAt_eval_jetCurve {M : ℕ} {Φ : ℝ × (Fin (M + 1) → E) → F} {q : ℝ → E}
    (hΦ : ContDiff ℝ ∞ Φ) (hq : ContDiff ℝ ∞ q) (t : ℝ) :
    HasDerivAt (fun s ↦ Φ (s, jetCurve M q s))
      (formalTotalDeriv Φ (t, jetCurve (M + 1) q t)) t := by
  have hΦ_at : HasFDerivAt Φ (fderiv ℝ Φ (t, jetCurve M q t)) (t, jetCurve M q t) :=
    (hΦ.differentiable (by simp) (t, jetCurve M q t)).hasFDerivAt
  have hpair : HasDerivAt (fun s ↦ (s, jetCurve M q s))
      (1, fun i ↦ jetCurve (M + 1) q t i.succ) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_jetCurve hq t)
  have hcast : (fun i : Fin (M + 1) ↦ jetCurve (M + 1) q t i.castSucc) = jetCurve M q t := by
    ext i; rfl
  have hcomp : HasDerivAt (fun s ↦ Φ (s, jetCurve M q s))
      (fderiv ℝ Φ (t, jetCurve M q t) (1, fun i ↦ jetCurve (M + 1) q t i.succ)) t :=
    hΦ_at.comp_hasDerivAt t hpair
  simpa only [formalTotalDeriv_apply, hcast] using hcomp

/-- Evaluation of the formal total time derivative $\mathrm{D}_t \Phi$ along a $C^\infty$
trajectory $q$ equals the time derivative of $s \mapsto \Phi(s, j^M q(s))$. -/
theorem formalTotalDeriv_jetCurve {M : ℕ} {Φ : ℝ × (Fin (M + 1) → E) → F} {q : ℝ → E}
    (hΦ : ContDiff ℝ ∞ Φ) (hq : ContDiff ℝ ∞ q) (t : ℝ) :
    formalTotalDeriv Φ (t, jetCurve (M + 1) q t) =
      deriv (fun s ↦ Φ (s, jetCurve M q s)) t :=
  (hasDerivAt_eval_jetCurve hΦ hq t).deriv.symm

/-- **Iterated formal total time derivative theorem**: for any $C^\infty$ jet map
$\Phi : \mathbb{R} \times (\mathrm{Fin}(M + 1) \to E) \to F$, any $C^\infty$ trajectory
$q : \mathbb{R} \to E$, and all $k \in \mathbb{N}$ and $t \in \mathbb{R}$,
$(\mathrm{D}_t^k \Phi)(t, j^{M+k} q(t)) =
\frac{\mathrm{d}^k}{\mathrm{d}t^k}(s \mapsto \Phi(s, j^M q(s)))(t)$. -/
theorem iteratedFormalTotalDeriv_jetCurve (k : ℕ) {M : ℕ}
    {Φ : ℝ × (Fin (M + 1) → E) → F} {q : ℝ → E}
    (hΦ : ContDiff ℝ ∞ Φ) (hq : ContDiff ℝ ∞ q) (t : ℝ) :
    iteratedFormalTotalDeriv k Φ (t, jetCurve (M + k) q t) =
      iteratedDeriv k (fun s ↦ Φ (s, jetCurve M q s)) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have heq : iteratedDeriv k (fun s ↦ Φ (s, jetCurve M q s)) =
        fun s ↦ iteratedFormalTotalDeriv k Φ (s, jetCurve (M + k) q s) :=
      funext fun s ↦ (ih s).symm
    rw [iteratedDeriv_succ, heq, iteratedFormalTotalDeriv_succ]
    exact formalTotalDeriv_jetCurve (contDiff_iteratedFormalTotalDeriv k hΦ) hq t

end FormalTotalDeriv

/-! ### Concrete positive and sharpness witnesses on $\mathbb{R}$ -/

section Witnesses

/-- Explicit quadratic second-order Lagrangian witness
$L_{\mathrm{quad}}(t, z_0, z_1, z_2) = \frac{1}{2} z_2^2 - \frac{1}{2} z_1^2 + \frac{1}{2} z_0^2$
on $\mathbb{R} \times (\mathrm{Fin}\,3 \to \mathbb{R})$. -/
noncomputable def quadJetWitnessLagrangian (p : ℝ × (Fin 3 → ℝ)) : ℝ :=
  (1 / 2) * (p.2 2) ^ 2 - (1 / 2) * (p.2 1) ^ 2 + (1 / 2) * (p.2 0) ^ 2

/-- Definitional formula for `PaperLib.Dynamics.quadJetWitnessLagrangian`. -/
lemma quadJetWitnessLagrangian_def (p : ℝ × (Fin 3 → ℝ)) :
    quadJetWitnessLagrangian p =
      (1 / 2) * (p.2 2) ^ 2 - (1 / 2) * (p.2 1) ^ 2 + (1 / 2) * (p.2 0) ^ 2 := by rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.quadJetWitnessLagrangian`. -/
@[simp, grind =]
lemma quadJetWitnessLagrangian_apply (p : ℝ × (Fin 3 → ℝ)) :
    quadJetWitnessLagrangian p =
      (1 / 2) * (p.2 2) ^ 2 - (1 / 2) * (p.2 1) ^ 2 + (1 / 2) * (p.2 0) ^ 2 := by rfl

/-- The quadratic second-order witness Lagrangian is $C^\infty$. -/
theorem contDiff_quadJetWitnessLagrangian : ContDiff ℝ ∞ quadJetWitnessLagrangian := by
  unfold quadJetWitnessLagrangian
  have h0 : ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 0) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp contDiff_snd
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 1) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).comp contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 2) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).comp contDiff_snd
  exact ((contDiff_const.mul (h2.pow 2)).sub (contDiff_const.mul (h1.pow 2))).add
    (contDiff_const.mul (h0.pow 2))

/-- Explicit partial Riesz gradients of the quadratic second-order witness Lagrangian across slots
$0, 1, 2$. -/
theorem jetSlotGrad_quadJetWitnessLagrangian (t : ℝ) (z : Fin 3 → ℝ) :
    jetSlotGrad quadJetWitnessLagrangian 0 t z = z 0 ∧
    jetSlotGrad quadJetWitnessLagrangian 1 t z = -(z 1) ∧
    jetSlotGrad quadJetWitnessLagrangian 2 t z = z 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [jetSlotGrad_def, gradient_eq_deriv']
    have hd : HasDerivAt (fun v : ℝ ↦ (1 / 2) * (z 2) ^ 2 - (1 / 2) * (z 1) ^ 2 +
        (1 / 2) * v ^ 2) (0 + (1 / 2) * (2 * (z 0) ^ (2 - 1))) (z 0) :=
      (hasDerivAt_const (z 0) _).add ((hasDerivAt_pow 2 (z 0)).const_mul (1 / 2))
    have heq : (fun v ↦ quadJetWitnessLagrangian (t, update z 0 v)) =
        fun v ↦ (1 / 2) * (z 2) ^ 2 - (1 / 2) * (z 1) ^ 2 + (1 / 2) * v ^ 2 := by
      ext v; simp [quadJetWitnessLagrangian_apply]
    rw [heq, hd.deriv]; ring
  · rw [jetSlotGrad_def, gradient_eq_deriv']
    have hd : HasDerivAt (fun v : ℝ ↦ (1 / 2) * (z 2) ^ 2 - (1 / 2) * v ^ 2 +
        (1 / 2) * (z 0) ^ 2) ((0 - (1 / 2) * (2 * (z 1) ^ (2 - 1))) + 0) (z 1) :=
      ((hasDerivAt_const (z 1) _).sub ((hasDerivAt_pow 2 (z 1)).const_mul (1 / 2))).add
        (hasDerivAt_const (z 1) _)
    have heq : (fun v ↦ quadJetWitnessLagrangian (t, update z 1 v)) =
        fun v ↦ (1 / 2) * (z 2) ^ 2 - (1 / 2) * v ^ 2 + (1 / 2) * (z 0) ^ 2 := by
      ext v; simp [quadJetWitnessLagrangian_apply]
    rw [heq, hd.deriv]; ring
  · rw [jetSlotGrad_def, gradient_eq_deriv']
    have hd : HasDerivAt (fun v : ℝ ↦ (1 / 2) * v ^ 2 - (1 / 2) * (z 1) ^ 2 +
        (1 / 2) * (z 0) ^ 2) (((1 / 2) * (2 * (z 2) ^ (2 - 1)) - 0) + 0) (z 2) :=
      (((hasDerivAt_pow 2 (z 2)).const_mul (1 / 2)).sub (hasDerivAt_const (z 2) _)).add
        (hasDerivAt_const (z 2) _)
    have heq : (fun v ↦ quadJetWitnessLagrangian (t, update z 2 v)) =
        fun v ↦ (1 / 2) * v ^ 2 - (1 / 2) * (z 1) ^ 2 + (1 / 2) * (z 0) ^ 2 := by
      ext v; simp [quadJetWitnessLagrangian_apply]
    rw [heq, hd.deriv]; ring

/-- Nontrivial positive witness summary for second-order jet calculus on $\mathbb{R}$: along
$q(t) = t^2$ and $q_\lambda(t) = (1 + \lambda)t^2$, the $2$-jet, partial Riesz gradients, formal
total derivative, and first variation evaluate to their explicit polynomial values. -/
theorem quadJetWitness_summary :
    ContDiff ℝ ∞ quadJetWitnessLagrangian ∧
    (∀ t : ℝ, jetCurve 2 (fun s : ℝ ↦ s ^ 2) t 0 = t ^ 2 ∧
      jetCurve 2 (fun s : ℝ ↦ s ^ 2) t 1 = 2 * t ∧
      jetCurve 2 (fun s : ℝ ↦ s ^ 2) t 2 = 2) ∧
    (∀ (t : ℝ) (z : Fin 3 → ℝ),
      jetSlotGrad quadJetWitnessLagrangian 0 t z = z 0 ∧
      jetSlotGrad quadJetWitnessLagrangian 1 t z = -(z 1) ∧
      jetSlotGrad quadJetWitnessLagrangian 2 t z = z 2) ∧
    (∀ t : ℝ, formalTotalDeriv quadJetWitnessLagrangian
      (t, jetCurve 3 (fun s : ℝ ↦ s ^ 2) t) = 2 * t ^ 3 - 4 * t) ∧
    deriv (fun lam : ℝ ↦ quadJetWitnessLagrangian
      (1, jetCurve 2 (fun t : ℝ ↦ (1 + lam) * t ^ 2) 1)) 0 = 1 := by
  refine ⟨contDiff_quadJetWitnessLagrangian, ?_, jetSlotGrad_quadJetWitnessLagrangian, ?_, ?_⟩
  · intro t
    refine ⟨by simp, ?_, ?_⟩
    · simp only [jetCurve_apply, Fin.val_one, iteratedDeriv_one]
      rw [(hasDerivAt_pow 2 t).deriv]; ring
    · simp only [jetCurve_apply, Fin.val_two, iteratedDeriv_pow]
      norm_num
  · intro t
    have hq : ContDiff ℝ ∞ (fun s : ℝ ↦ s ^ 2) := contDiff_id.pow 2
    rw [formalTotalDeriv_jetCurve contDiff_quadJetWitnessLagrangian hq t]
    have heval : (fun s : ℝ ↦ quadJetWitnessLagrangian (s, jetCurve 2 (fun u : ℝ ↦ u ^ 2) s)) =
        fun s : ℝ ↦ 2 - 2 * s ^ 2 + (1 / 2) * s ^ 4 := by
      ext s
      simp only [quadJetWitnessLagrangian_apply, jetCurve_apply, iteratedDeriv_pow]
      norm_num; ring
    rw [heval]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 - 2 * s ^ 2 + (1 / 2) * s ^ 4)
        ((0 - 2 * (2 * t ^ (2 - 1))) + (1 / 2) * (4 * t ^ (4 - 1))) t :=
      ((hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul 2)).add
        ((hasDerivAt_pow 4 t).const_mul (1 / 2))
    rw [hd.deriv]; ring
  · have hFam : ContDiff ℝ ∞ (uncurry fun lam t : ℝ ↦ (1 + lam) * t ^ 2) :=
      (contDiff_const.add contDiff_fst).mul (contDiff_snd.pow 2)
    rw [deriv_lagrangian_jetCurve_family_zero contDiff_quadJetWitnessLagrangian hFam
      (q := fun t : ℝ ↦ t ^ 2) (fun t ↦ by ring) 1]
    have hη : (fun s : ℝ ↦ deriv (fun lam : ℝ ↦ (1 + lam) * s ^ 2) 0) = fun s : ℝ ↦ s ^ 2 := by
      ext s
      have hd : HasDerivAt (fun lam : ℝ ↦ (1 + lam) * s ^ 2) (((0 + 1) : ℝ) * s ^ 2) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).mul_const (s ^ 2)
      rw [hd.deriv]; ring
    obtain ⟨hg0, hg1, hg2⟩ :=
      jetSlotGrad_quadJetWitnessLagrangian 1 (jetCurve 2 (fun t : ℝ ↦ t ^ 2) 1)
    rw [hη, Fin.sum_univ_three, hg0, hg1, hg2]
    simp only [jetCurve_apply, iteratedDeriv_pow, RCLike.inner_apply, conj_trivial]
    norm_num

/-- Peano's two-parameter family $q_\lambda(t) = \frac{\lambda t(\lambda^2 - t^2)}{\lambda^2 + t^2}$
(extended by $0$ at $(0, 0)$), which is smooth in $\lambda$ for each fixed $t$ and smooth in $t$
for each fixed $\lambda$, yet fails joint $C^\infty$ regularity at $(0, 0)$. -/
noncomputable def peanoMixedPartialFamily (lam t : ℝ) : ℝ :=
  if lam = 0 ∧ t = 0 then 0 else lam * t * (lam ^ 2 - t ^ 2) / (lam ^ 2 + t ^ 2)

/-- Definitional formula for `PaperLib.Dynamics.peanoMixedPartialFamily`. -/
lemma peanoMixedPartialFamily_def (lam t : ℝ) :
    peanoMixedPartialFamily lam t =
      if lam = 0 ∧ t = 0 then 0 else lam * t * (lam ^ 2 - t ^ 2) / (lam ^ 2 + t ^ 2) := by rfl

/-- Evaluation of Peano's family at $\lambda = 0$. -/
@[simp]
lemma peanoMixedPartialFamily_zero_left (t : ℝ) : peanoMixedPartialFamily 0 t = 0 := by
  simp [peanoMixedPartialFamily]

/-- Evaluation of Peano's family at $t = 0$. -/
@[simp]
lemma peanoMixedPartialFamily_zero_right (lam : ℝ) : peanoMixedPartialFamily lam 0 = 0 := by
  simp [peanoMixedPartialFamily]

/-- For every fixed $\lambda \in \mathbb{R}$, the curve $t \mapsto q_\lambda(t)$ is genuinely
differentiable at $t = 0$ with derivative $\lambda$. -/
theorem hasDerivAt_peanoMixedPartialFamily_time_zero (lam : ℝ) :
    HasDerivAt (peanoMixedPartialFamily lam) lam 0 := by
  by_cases hlam : lam = 0
  · subst hlam
    have h0 : peanoMixedPartialFamily 0 = fun _ ↦ (0 : ℝ) :=
      funext peanoMixedPartialFamily_zero_left
    rw [h0]
    exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · let g : ℝ → ℝ := fun t ↦ lam * (lam ^ 2 - t ^ 2) / (lam ^ 2 + t ^ 2)
    have hfn : peanoMixedPartialFamily lam = fun t ↦ t * g t := by
      ext t
      simp only [peanoMixedPartialFamily, hlam, false_and, ↓reduceIte, g]
      ring
    have hdenom : lam ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by simp [pow_ne_zero 2 hlam]
    have hg0 : g 0 = lam := by
      have hsq : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
      simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_zero]
      field_simp [hsq]
    have hg_diff : DifferentiableAt ℝ g 0 := by
      unfold g
      fun_prop (disch := exact hdenom)
    have hprod : HasDerivAt (fun t ↦ t * g t) (1 * g 0 + (0 : ℝ) * deriv g 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul hg_diff.hasDerivAt
    rw [hfn]
    simpa [hg0] using hprod

/-- Time derivative at $t = 0$ of Peano's family equals $\lambda$ for arbitrary $\lambda$. -/
theorem deriv_peanoMixedPartialFamily_time_zero (lam : ℝ) :
    deriv (peanoMixedPartialFamily lam) 0 = lam :=
  (hasDerivAt_peanoMixedPartialFamily_time_zero lam).deriv

private lemma peanoMixedPartialFamily_swap (lam t : ℝ) :
    peanoMixedPartialFamily lam t = -peanoMixedPartialFamily t lam := by
  by_cases h : lam = 0 ∧ t = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬ (t = 0 ∧ lam = 0) := by tauto
    simp only [peanoMixedPartialFamily, h, h', ↓reduceIte]; ring

/-- For every fixed $t \in \mathbb{R}$, the curve $\lambda \mapsto q_\lambda(t)$ is genuinely
differentiable at $\lambda = 0$ with derivative $-t$. -/
theorem hasDerivAt_peanoMixedPartialFamily_param_zero (t : ℝ) :
    HasDerivAt (fun lam ↦ peanoMixedPartialFamily lam t) (-t) 0 := by
  have hswap : (fun lam ↦ peanoMixedPartialFamily lam t) =
      fun lam ↦ -peanoMixedPartialFamily t lam :=
    funext fun lam ↦ peanoMixedPartialFamily_swap lam t
  rw [hswap]
  exact (hasDerivAt_peanoMixedPartialFamily_time_zero t).neg

/-- Variation field $\eta(t) = \partial_\lambda q_\lambda(t)|_{\lambda = 0}$ of Peano's family
equals $-t$ for every $t \in \mathbb{R}$. -/
theorem deriv_peanoMixedPartialFamily_param_zero (t : ℝ) :
    deriv (fun lam ↦ peanoMixedPartialFamily lam t) 0 = -t :=
  (hasDerivAt_peanoMixedPartialFamily_param_zero t).deriv

/-- **Sharpness of joint $C^\infty$ regularity in mixed-partial commutation**: for Peano's family,
both mixed first derivatives exist genuinely at $(0, 0)$, yet
$\partial_\lambda(q_\lambda^{(1)}(0))|_{\lambda = 0} = 1 \ne -1 = \eta^{(1)}(0)$. -/
theorem peanoMixedPartialFamily_mixed_deriv_ne :
    deriv (fun lam ↦ iteratedDeriv 1 (peanoMixedPartialFamily lam) 0) 0 = 1 ∧
    iteratedDeriv 1 (fun s ↦ deriv (fun lam ↦ peanoMixedPartialFamily lam s) 0) 0 = -1 ∧
    deriv (fun lam ↦ iteratedDeriv 1 (peanoMixedPartialFamily lam) 0) 0 ≠
      iteratedDeriv 1 (fun s ↦ deriv (fun lam ↦ peanoMixedPartialFamily lam s) 0) 0 := by
  have h1 : deriv (fun lam ↦ iteratedDeriv 1 (peanoMixedPartialFamily lam) 0) 0 = 1 := by
    simp only [iteratedDeriv_one, deriv_peanoMixedPartialFamily_time_zero]
    exact (hasDerivAt_id (0 : ℝ)).deriv
  have h2 : iteratedDeriv 1 (fun s ↦ deriv (fun lam ↦ peanoMixedPartialFamily lam s) 0) 0 = -1 := by
    simp only [iteratedDeriv_one, deriv_peanoMixedPartialFamily_param_zero]
    exact (hasDerivAt_id (0 : ℝ)).neg.deriv
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Peano's family is not jointly $C^\infty$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem not_contDiff_uncurry_peanoMixedPartialFamily :
    ¬ ContDiff ℝ ∞ (uncurry peanoMixedPartialFamily) := by
  intro hFam
  exact peanoMixedPartialFamily_mixed_deriv_ne.2.2 (deriv_param_iteratedDeriv_eq hFam 1 0)

end Witnesses

end PaperLib.Dynamics
