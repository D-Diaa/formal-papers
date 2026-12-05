module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CompatibilityExtension
public import PaperLib.Analysis.PDE.ParabolicContinuation.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Nonlinear Parabolic Compatibility Polynomials, Jet Tube, and Small-Time Residual Bounds

Develops the fully nonlinear parabolic formal time-Taylor compatibility polynomial `nlCompatPoly`
for autonomous smooth operators `∂_t u = F(x, u, ∇u, D²u)` defined on an open 2-jet domain
`Ω_jet`, proves local smoothness, formal PDE satisfaction to time-order `K - 1`, boundary agreement
on `U_init ∩ frontier Q`, vanishing of residual derivatives at `t = 0`, and constructs the explicit
`K = 1` compact jet tube and small-time `CylHolder α` residual and 2-jet difference bounds.

## Main declarations

* `TauCeti.PDE.nlOp`, `TauCeti.PDE.nlOp_def`, `TauCeti.PDE.nlOp_apply`: autonomous fully nonlinear
  second-order spatial differential operator `F(x, u, ∇u, D²u)`.
* `TauCeti.PDE.nlCompatPoly`, `TauCeti.PDE.nlCompatPoly_zero`, `TauCeti.PDE.nlCompatPoly_at_zero`,
  `TauCeti.PDE.nlCompatPoly_one`: recursive degree-`k` formal time-Taylor compatibility polynomial.
* `TauCeti.PDE.contDiffAt_nlOp_top`, `TauCeti.PDE.contDiffAt_nlCompatPoly`,
  `TauCeti.PDE.sameTimeJet_nlCompatPoly_pde`, `TauCeti.PDE.nlCompatPoly_eq_g_on_frontier`,
  `TauCeti.PDE.nlCompatPoly_residual_deriv_zero`: local smoothness, formal time-jet PDE agreement,
  boundary preservation under infinite-order compatibility, and vanishing of `t = 0` residual
  derivatives. (The `K = 1` jet tube and `Fin 1`/`Fin 2` witnesses reside in `CompatTube`.)
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology ParabolicSpaceTime TauCeti
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev Jet4 (n : ℕ) := Euc n × ℝ × Euc n × Mat n

/-! ### Section 1: Autonomous fully nonlinear spatial operator and compatibility polynomials -/

section NonlinearOperatorAndPoly

/-- Autonomous fully nonlinear second-order spatial operator
`F(x, u(x, t), ∇_x u(x, t), D²_x u(x, t))`. -/
@[expose] def nlOp
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)

/-- Definitional unfolding of `nlOp`. -/
theorem nlOp_def
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    nlOp F u = fun x t ↦
      F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x) := rfl

/-- Pointwise evaluation formula for `nlOp`. -/
@[simp, grind =] theorem nlOp_apply
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    nlOp F u x t =
      F x (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x) := rfl

/-- Recursive degree-`k` formal time-Taylor compatibility polynomial for the autonomous fully
nonlinear parabolic PDE `∂_t u = nlOp F u` with initial datum `u₀`. -/
@[expose] def nlCompatPoly
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ
  | 0 => fun x _ ↦ u₀ x
  | k + 1 =>
    let P := nlCompatPoly F u₀ k
    fun x t ↦ P x t + (t ^ (k + 1) / ((k + 1).factorial : ℝ)) *
      qbPDeriv (List.replicate k none) (nlOp F P) x 0

/-- Zeroth compatibility polynomial equals the time-independent initial datum `u₀`. -/
@[simp] theorem nlCompatPoly_zero
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    nlCompatPoly F u₀ 0 x t = u₀ x := rfl

/-- Every compatibility polynomial agrees with `u₀` at `t = 0`. -/
@[simp] theorem nlCompatPoly_at_zero
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    nlCompatPoly F u₀ k x 0 = u₀ x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [nlCompatPoly, ih]

/-- Explicit formula for the first compatibility polynomial `nlCompatPoly F u₀ 1`. -/
theorem nlCompatPoly_one
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    nlCompatPoly F u₀ 1 x t = u₀ x + t * nlOp F (fun y _ ↦ u₀ y) x 0 := by
  simp [nlCompatPoly]

end NonlinearOperatorAndPoly

/-! ### Section 2: Space-time 2-jet calculus, smoothness, and formal compatibility -/

section FormalCompatibility

/-- Space-time 2-jet map `(x, t) ↦ (x, u(x, t), ∇_x u(x, t), D²_x u(x, t))`. -/
@[expose] def parJet2 (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ :=
  (z.1, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1, hessianMatrix (fun y ↦ u y z.2) z.1)

/-- Pointwise evaluation of `parJet2`. -/
@[simp] theorem parJet2_apply (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    parJet2 u z =
      (z.1, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1, hessianMatrix (fun y ↦ u y z.2) z.1) := rfl

private def jet4DerivX (Φ : Jet4 n → ℝ) (i : Fin n) (q : Jet4 n) : ℝ :=
  fderiv ℝ Φ q (EuclideanSpace.single i 1, 0, 0, 0)

private def jet4DerivZ (Φ : Jet4 n → ℝ) (q : Jet4 n) : ℝ :=
  fderiv ℝ Φ q (0, 1, 0, 0)

private def jet4DerivP (Φ : Jet4 n → ℝ) (k : Fin n) (q : Jet4 n) : ℝ :=
  fderiv ℝ Φ q (0, 0, EuclideanSpace.single k 1, 0)

private def jet4DerivR (Φ : Jet4 n → ℝ) (a b : Fin n) (q : Jet4 n) : ℝ :=
  fderiv ℝ Φ q (0, 0, 0, Matrix.single a b 1)

private lemma contDiffAt_jet4Deriv_dir {Φ : Jet4 n → ℝ} {q : Jet4 n}
    (hΦ : ContDiffAt ℝ ∞ Φ q) (v : Jet4 n) :
    ContDiffAt ℝ ∞ (fun p ↦ fderiv ℝ Φ p v) q :=
  (hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- First-order parabolic partial derivative `parDeriv1 d u` preserves `ContDiffAt ℝ ∞`. -/
lemma contDiffAt_parDeriv1_top {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry u) z) (d : Option (Fin n)) :
    ContDiffAt ℝ ∞ (uncurry (parDeriv1 d u)) z :=
  contDiffAt_parDeriv_top hu [d]

private lemma contDiffAt_hessian_nat {k : ℕ} {u : Euc n → ℝ → ℝ} {z : Euc n × ℝ}
    (hu : ContDiffAt ℝ (k + 2 : ℕ) (uncurry u) z) :
    ContDiffAt ℝ k (fun w : Euc n × ℝ ↦ hessianMatrix (fun y ↦ u y w.2) w.1) z := by
  have hu2 : ContDiffAt ℝ (2 : ℕ) (uncurry u) z :=
    hu.of_le (by exact_mod_cast (by omega : 2 ≤ k + 2))
  have hev : (fun w : Euc n × ℝ ↦ hessianMatrix (fun y ↦ u y w.2) w.1) =ᶠ[𝓝 z]
      fun w ↦ Matrix.of fun i j ↦ qbPDeriv [some i, some j] u w.1 w.2 :=
    (hu2.eventually (by simp)).mono fun w hw ↦ by
      ext i j; exact (parDeriv_some_some_eq_hessian hw i j).symm
  exact (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦
    contDiffAt_parDeriv_nat [some i, some j] hu).congr_of_eventuallyEq hev

private lemma contDiffAt_parJet2_nat {k : ℕ} {u : Euc n → ℝ → ℝ} {z : Euc n × ℝ}
    (hu : ContDiffAt ℝ (k + 2 : ℕ) (uncurry u) z) :
    ContDiffAt ℝ k (parJet2 u) z := by
  have h1 := contDiffAt_parJet_nat (k := k)
    (hu.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 2)))
  have h2 := contDiffAt_hessian_nat hu
  have hu0 : ContDiffAt ℝ k (uncurry u) z := hu.of_le (by exact_mod_cast (by omega : k ≤ k + 2))
  exact contDiffAt_fst.prodMk
    (hu0.prodMk ((contDiffAt_snd.comp _ (contDiffAt_snd.comp _ h1)).prodMk h2))

/-- The space-time 2-jet map `parJet2 u` is `C^∞` at points where `u` is `C^∞`. -/
lemma contDiffAt_parJet2_top {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry u) z) :
    ContDiffAt ℝ ∞ (parJet2 u) z :=
  contDiffAt_infty.mpr fun k ↦ contDiffAt_parJet2_nat (hu.of_le (by simp))

private lemma contDiffAt_comp_parJet2_top {Φ : Jet4 n → ℝ} {u : Euc n → ℝ → ℝ} {z : Euc n × ℝ}
    (hΦ : ContDiffAt ℝ ∞ Φ (parJet2 u z)) (hu : ContDiffAt ℝ ∞ (uncurry u) z) :
    ContDiffAt ℝ ∞ (uncurry (fun x t ↦ Φ (parJet2 u (x, t)))) z :=
  hΦ.comp z (contDiffAt_parJet2_top hu)

/-- Local `C^∞` smoothness of `nlOp F u` at `(x, t)` when `F` is smooth on an open set `Ω_jet`
containing the 2-jet of `u` at `(x, t)` and `u` is smooth at `(x, t)`. -/
theorem contDiffAt_nlOp_top
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hΩ : IsOpen Ω_jet)
    (hF : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry u) (x, t))
    (hmem : (x, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet) :
    ContDiffAt ℝ ∞ (uncurry (nlOp F u)) (x, t) :=
  contDiffAt_comp_parJet2_top (u := u) (z := (x, t)) (hF.contDiffAt (hΩ.mem_nhds hmem)) hu

private lemma mat_sum_single_apply (c : Fin n → Fin n → ℝ) (a b : Fin n) :
    (∑ p : Fin n, ∑ q : Fin n, c p q • Matrix.single p q (1 : ℝ)) a b = c a b := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro i _ hia; exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

private lemma clm_quad_decomp (L : Jet4 n →L[ℝ] ℝ)
    (v : Euc n) (s : ℝ) (w : Euc n) (M : Mat n) :
    L (v, s, w, M) =
      (∑ i : Fin n, v i * L (EuclideanSpace.single i 1, 0, 0, 0)) +
      s * L (0, 1, 0, 0) +
      (∑ k : Fin n, w k * L (0, 0, EuclideanSpace.single k 1, 0)) +
      (∑ a : Fin n, ∑ b : Fin n, M a b * L (0, 0, 0, Matrix.single a b 1)) := by
  have hquad : (v, s, w, M) =
      (∑ i : Fin n, v i • (EuclideanSpace.single i (1 : ℝ), (0 : ℝ), (0 : Euc n), (0 : Mat n))) +
      s • ((0 : Euc n), (1 : ℝ), (0 : Euc n), (0 : Mat n)) +
      (∑ k : Fin n, w k • ((0 : Euc n), (0 : ℝ), EuclideanSpace.single k (1 : ℝ), (0 : Mat n))) +
      (∑ a : Fin n, ∑ b : Fin n,
        M a b • ((0 : Euc n), (0 : ℝ), (0 : Euc n), Matrix.single a b (1 : ℝ))) := by
    apply Prod.ext
    · ext j; simp [Prod.fst_sum, EuclideanSpace.single, Pi.single_apply]
    · apply Prod.ext
      · simp [Prod.fst_sum, Prod.snd_sum]
      · apply Prod.ext
        · ext j; simp [Prod.fst_sum, Prod.snd_sum, EuclideanSpace.single, Pi.single_apply]
        · ext a b
          simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
            zero_add]
          exact (mat_sum_single_apply (fun p q ↦ M p q) a b).symm
  conv_lhs => rw [hquad]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

private lemma hasFDerivAt_grad_parJet2 {u : Euc n → ℝ → ℝ} {z : Euc n × ℝ}
    (hu : ContDiffAt ℝ (2 : ℕ) (uncurry u) z) :
    HasFDerivAt (fun w : Euc n × ℝ ↦ gradient (fun y ↦ u y w.2) w.1)
      (∑ k : Fin n, (fderiv ℝ (uncurry (parDeriv1 (some k) u)) z).smulRight
        (EuclideanSpace.single k (1 : ℝ))) z := by
  have hev : (fun w : Euc n × ℝ ↦ gradient (fun y ↦ u y w.2) w.1) =ᶠ[𝓝 z]
      fun w ↦ ∑ k : Fin n, parDeriv1 (some k) u w.1 w.2 • EuclideanSpace.single k 1 :=
    (hu.eventually (by decide)).mono fun w hw ↦
      gradient_eq_sum_parDeriv1 (hw.differentiableAt (by decide))
  have hu11 : ContDiffAt ℝ ((1 : WithTop ℕ∞) + 1) (uncurry u) z :=
    (by decide : ((1 : WithTop ℕ∞) + 1) = (2 : ℕ)).symm ▸ hu
  refine (HasFDerivAt.fun_sum fun k _ ↦ ?_).congr_of_eventuallyEq hev
  exact ((contDiffAt_parDeriv1 hu11 (some k)).differentiableAt one_ne_zero).hasFDerivAt.smul_const
    (EuclideanSpace.single k (1 : ℝ))

private lemma hasFDerivAt_hess_parJet2 {u : Euc n → ℝ → ℝ} {z : Euc n × ℝ}
    (hu : ContDiffAt ℝ (3 : ℕ) (uncurry u) z) :
    HasFDerivAt (fun w : Euc n × ℝ ↦ hessianMatrix (fun y ↦ u y w.2) w.1)
      (∑ a : Fin n, ∑ b : Fin n,
        (fderiv ℝ (uncurry (qbPDeriv [some a, some b] u)) z).smulRight
          (Matrix.single a b (1 : ℝ))) z := by
  have hu2 : ContDiffAt ℝ (2 : ℕ) (uncurry u) z := hu.of_le (by decide)
  have hev : (fun w : Euc n × ℝ ↦ hessianMatrix (fun y ↦ u y w.2) w.1) =ᶠ[𝓝 z]
      fun w ↦ ∑ a : Fin n, ∑ b : Fin n,
        qbPDeriv [some a, some b] u w.1 w.2 • Matrix.single a b (1 : ℝ) :=
    (hu2.eventually (by decide)).mono fun w hw ↦ by
      ext p q
      change hessianMatrix (fun y ↦ u y w.2) w.1 p q =
        (∑ a : Fin n, ∑ b : Fin n,
          qbPDeriv [some a, some b] u w.1 w.2 • Matrix.single a b (1 : ℝ)) p q
      rw [mat_sum_single_apply, parDeriv_some_some_eq_hessian hw p q]
  refine (HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦ ?_).congr_of_eventuallyEq hev
  exact ((contDiffAt_parDeriv_nat (k := 1) [some a, some b] hu).differentiableAt
    one_ne_zero).hasFDerivAt.smul_const (Matrix.single a b (1 : ℝ))

private lemma parDeriv1_comp_parJet2_dir {u : Euc n → ℝ → ℝ} {Φ : Jet4 n → ℝ}
    {z : Euc n × ℝ} (hΦ : ContDiffAt ℝ (1 : ℕ) Φ (parJet2 u z))
    (hu : ContDiffAt ℝ (3 : ℕ) (uncurry u) z) (d : Option (Fin n)) :
    parDeriv1 d (fun x t ↦ Φ (parJet2 u (x, t))) z.1 z.2 =
      (((Option.casesOn d 0 fun i ↦ jet4DerivX Φ i (parJet2 u z)) +
        jet4DerivZ Φ (parJet2 u z) * parDeriv1 d u z.1 z.2) +
      (∑ k : Fin n, jet4DerivP Φ k (parJet2 u z) * qbPDeriv [d, some k] u z.1 z.2)) +
      (∑ a : Fin n, ∑ b : Fin n,
        jet4DerivR Φ a b (parJet2 u z) * qbPDeriv [d, some a, some b] u z.1 z.2) := by
  have hjet : ContDiffAt ℝ (1 : ℕ) (parJet2 u) z := contDiffAt_parJet2_nat (k := 1) hu
  have hcomp := (hΦ.differentiableAt one_ne_zero).hasFDerivAt.comp z
    (hjet.differentiableAt one_ne_zero).hasFDerivAt
  have hprod : HasFDerivAt (parJet2 u)
      ((ContinuousLinearMap.fst ℝ (Euc n) ℝ).prod
        ((fderiv ℝ (uncurry u) z).prod
          ((∑ k : Fin n, (fderiv ℝ (uncurry (parDeriv1 (some k) u)) z).smulRight
              (EuclideanSpace.single k (1 : ℝ))).prod
            (∑ a : Fin n, ∑ b : Fin n,
              (fderiv ℝ (uncurry (qbPDeriv [some a, some b] u)) z).smulRight
                (Matrix.single a b (1 : ℝ)))))) z :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk
      ((hu.differentiableAt (by decide)).hasFDerivAt.prodMk
        ((hasFDerivAt_grad_parJet2 (hu.of_le (by decide))).prodMk (hasFDerivAt_hess_parJet2 hu)))
  have hjet_fd : fderiv ℝ (parJet2 u) z (dirVec d) =
      ((dirVec d).1, parDeriv1 d u z.1 z.2,
        ∑ k : Fin n, qbPDeriv [d, some k] u z.1 z.2 • EuclideanSpace.single k (1 : ℝ),
        ∑ a : Fin n, ∑ b : Fin n,
          qbPDeriv [d, some a, some b] u z.1 z.2 • Matrix.single a b (1 : ℝ)) := by
    rw [hprod.fderiv]
    simp [parDeriv1_def, parDeriv_cons, qbPDeriv_nil]
  have hstep : fderiv ℝ (Φ ∘ parJet2 u) z (dirVec d) =
      fderiv ℝ Φ (parJet2 u z) (fderiv ℝ (parJet2 u) z (dirVec d)) := by
    rw [hcomp.fderiv]; rfl
  change fderiv ℝ (Φ ∘ parJet2 u) z (dirVec d) = _
  rw [hstep, hjet_fd, clm_quad_decomp]
  congr 1
  · congr 1
    · congr 1
      · cases d with
        | none => simp [dirVec_none]
        | some i => simp [dirVec_some, EuclideanSpace.single, jet4DerivX]
      · simp [jet4DerivZ, mul_comm]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcoord : (∑ j : Fin n, qbPDeriv [d, some j] u z.1 z.2 •
          EuclideanSpace.single j (1 : ℝ)) k = qbPDeriv [d, some k] u z.1 z.2 := by
        simp [EuclideanSpace.single, Pi.single_apply]
      rw [hcoord, mul_comm]; rfl
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mat_sum_single_apply, mul_comm]; rfl

private lemma count_none_add_of_leibnizSplits' {L L₁ L₂ : List (Option (Fin n))}
    (hp : (L₁, L₂) ∈ leibnizSplits L) :
    L₁.count none + L₂.count none = L.count none := by
  induction L generalizing L₁ L₂ with
  | nil =>
    change (L₁, L₂) ∈ [([], [])] at hp
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩; simp
  | cons d L ih =>
    change (L₁, L₂) ∈ (leibnizSplits L).map (fun p ↦ (d :: p.1, p.2)) ++
      (leibnizSplits L).map (fun p ↦ (p.1, d :: p.2)) at hp
    simp only [List.mem_append, List.mem_map, Prod.exists, Prod.mk.injEq] at hp
    rcases hp with ⟨a, b, hmem, rfl, rfl⟩ | ⟨a, b, hmem, rfl, rfl⟩
    · have h := ih hmem; simp only [List.count_cons]; omega
    · have h := ih hmem; simp only [List.count_cons]; omega

private lemma parJet2_eq_of_sameTimeJet {k : ℕ} {f₁ f₂ : Euc n → ℝ → ℝ} {x₀ : Euc n}
    (hf₁ : ContDiffAt ℝ ∞ (uncurry f₁) (x₀, 0)) (hf₂ : ContDiffAt ℝ ∞ (uncurry f₂) (x₀, 0))
    (hjet : SameTimeJet k f₁ f₂ x₀) :
    parJet2 f₁ (x₀, 0) = parJet2 f₂ (x₀, 0) := by
  have hu : f₁ x₀ 0 = f₂ x₀ 0 := by simpa only [qbPDeriv_nil] using hjet [] (by simp)
  have hgrad : gradient (fun y ↦ f₁ y 0) x₀ = gradient (fun y ↦ f₂ y 0) x₀ := by
    rw [gradient_eq_sum_parDeriv1 (hf₁.differentiableAt (by simp)),
      gradient_eq_sum_parDeriv1 (hf₂.differentiableAt (by simp))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; simpa only [parDeriv_cons, qbPDeriv_nil] using hjet [some j] (by simp)
  have hhess : hessianMatrix (fun y ↦ f₁ y 0) x₀ = hessianMatrix (fun y ↦ f₂ y 0) x₀ := by
    ext i j
    rw [← parDeriv_some_some_eq_hessian (hf₁.of_le (by simp)) i j,
      ← parDeriv_some_some_eq_hessian (hf₂.of_le (by simp)) i j]
    exact hjet [some i, some j] (by simp)
  exact Prod.ext rfl (Prod.ext hu (Prod.ext hgrad hhess))

/-- Locally smooth composition with the 2-jet map `parJet2` preserves `SameTimeJet k` at
`(x₀, 0)`. -/
private lemma sameTimeJet_comp_parJet2 {k : ℕ} {f₁ f₂ : Euc n → ℝ → ℝ} {x₀ : Euc n}
    (hf₁ : ContDiffAt ℝ ∞ (uncurry f₁) (x₀, 0)) (hf₂ : ContDiffAt ℝ ∞ (uncurry f₂) (x₀, 0))
    (hjet : SameTimeJet k f₁ f₂ x₀)
    {Φ : Jet4 n → ℝ} (hΦ : ContDiffAt ℝ ∞ Φ (parJet2 f₁ (x₀, 0))) :
    SameTimeJet k (fun x t ↦ Φ (parJet2 f₁ (x, t))) (fun x t ↦ Φ (parJet2 f₂ (x, t))) x₀ := by
  have hpj_eq : parJet2 f₁ (x₀, 0) = parJet2 f₂ (x₀, 0) := parJet2_eq_of_sameTimeJet hf₁ hf₂ hjet
  suffices hstrong : ∀ N : ℕ, ∀ Ψ : Jet4 n → ℝ,
      ContDiffAt ℝ ∞ Ψ (parJet2 f₁ (x₀, 0)) →
      ∀ L : List (Option (Fin n)), L.length = N → L.count none ≤ k →
      qbPDeriv L (fun x t ↦ Ψ (parJet2 f₁ (x, t))) x₀ 0 =
        qbPDeriv L (fun x t ↦ Ψ (parJet2 f₂ (x, t))) x₀ 0 by
    intro L hL; exact hstrong L.length Φ hΦ L rfl hL
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro Ψ hΨ L hlen hcnt
    have hΨ2 : ContDiffAt ℝ ∞ Ψ (parJet2 f₂ (x₀, 0)) := hpj_eq ▸ hΨ
    rcases List.eq_nil_or_concat L with rfl | ⟨L', d, rfl⟩
    · simp only [qbPDeriv_nil]; exact congrArg Ψ hpj_eq
    · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hlen
      rw [List.concat_eq_append, parDeriv_append, parDeriv_append]
      have hpar1 : ∀ f : Euc n → ℝ → ℝ, qbPDeriv [d] f = parDeriv1 d f := fun f ↦ by
        funext x t; simp [parDeriv_cons, qbPDeriv_nil]
      rw [hpar1, hpar1]
      have hcnt_d : L'.count none + (if d = none then 1 else 0) ≤ k := by
        cases d <;> simpa [List.concat_eq_append, List.count_append] using hcnt
      have heq_f : ∀ f : Euc n → ℝ → ℝ, ContDiffAt ℝ ∞ (uncurry f) (x₀, 0) →
          ContDiffAt ℝ ∞ Ψ (parJet2 f (x₀, 0)) →
          qbPDeriv L' (parDeriv1 d (fun x t ↦ Ψ (parJet2 f (x, t)))) x₀ 0 =
            (((Option.casesOn d 0 fun i ↦
                qbPDeriv L' (fun x t ↦ jet4DerivX Ψ i (parJet2 f (x, t))) x₀ 0) +
              ((leibnizSplits L').map fun p ↦
                qbPDeriv p.1 (fun x t ↦ jet4DerivZ Ψ (parJet2 f (x, t))) x₀ 0 *
                qbPDeriv (p.2 ++ [d]) f x₀ 0).sum) +
            ∑ j : Fin n, ((leibnizSplits L').map fun p ↦
              qbPDeriv p.1 (fun x t ↦ jet4DerivP Ψ j (parJet2 f (x, t))) x₀ 0 *
              qbPDeriv (p.2 ++ [d, some j]) f x₀ 0).sum) +
            ∑ a : Fin n, ∑ b : Fin n, ((leibnizSplits L').map fun p ↦
              qbPDeriv p.1 (fun x t ↦ jet4DerivR Ψ a b (parJet2 f (x, t))) x₀ 0 *
              qbPDeriv (p.2 ++ [d, some a, some b]) f x₀ 0).sum := by
        intro f hf hΨf
        have hΨ1 : ContDiffAt ℝ (1 : ℕ) Ψ (parJet2 f (x₀, 0)) := hΨf.of_le (by simp)
        have hΨ_ev : ∀ᶠ w in 𝓝 (x₀, (0 : ℝ)), ContDiffAt ℝ (1 : ℕ) Ψ (parJet2 f w) :=
          (contDiffAt_parJet2_top hf).continuousAt.eventually (hΨ1.eventually (by simp))
        have hev_eq : uncurry (parDeriv1 d (fun x t ↦ Ψ (parJet2 f (x, t)))) =ᶠ[𝓝 (x₀, 0)]
            uncurry (fun x t ↦
              (((Option.casesOn d 0 fun i ↦ jet4DerivX Ψ i (parJet2 f (x, t))) +
                jet4DerivZ Ψ (parJet2 f (x, t)) * parDeriv1 d f x t) +
              ∑ j : Fin n, jet4DerivP Ψ j (parJet2 f (x, t)) * qbPDeriv [d, some j] f x t) +
              ∑ a : Fin n, ∑ b : Fin n, jet4DerivR Ψ a b (parJet2 f (x, t)) *
                qbPDeriv [d, some a, some b] f x t) := by
          filter_upwards [(hf.of_le (by simp) : ContDiffAt ℝ (3 : ℕ) _ _).eventually (by simp),
            hΨ_ev] with w hw hΨw
          exact parDeriv1_comp_parJet2_dir hΨw hw d
        have hcongr_pt : qbPDeriv L' (parDeriv1 d (fun x t ↦ Ψ (parJet2 f (x, t)))) x₀ 0 =
            qbPDeriv L' (fun x t ↦
              (((Option.casesOn d 0 fun i ↦ jet4DerivX Ψ i (parJet2 f (x, t))) +
                jet4DerivZ Ψ (parJet2 f (x, t)) * parDeriv1 d f x t) +
              ∑ j : Fin n, jet4DerivP Ψ j (parJet2 f (x, t)) * qbPDeriv [d, some j] f x t) +
              ∑ a : Fin n, ∑ b : Fin n, jet4DerivR Ψ a b (parJet2 f (x, t)) *
                qbPDeriv [d, some a, some b] f x t) x₀ 0 :=
          (parDeriv_congr_eventually hev_eq L').self_of_nhds
        rw [hcongr_pt]
        have hcdX : ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (fun (x : Euc n) (t : ℝ) ↦ Option.casesOn (motive := fun _ ↦ ℝ) d (0 : ℝ)
              fun i ↦ jet4DerivX Ψ i (parJet2 f (x, t)))) (x₀, (0 : ℝ)) := by
          cases d with
          | none => exact contDiffAt_const
          | some i =>
            exact (contDiffAt_comp_parJet2_top (contDiffAt_jet4Deriv_dir hΨf _) hf).of_le (by simp)
        have hcd_dir : ∀ v : Jet4 n, ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (fun x t ↦ fderiv ℝ Ψ (parJet2 f (x, t)) v)) (x₀, 0) := fun v ↦
          (contDiffAt_comp_parJet2_top (contDiffAt_jet4Deriv_dir hΨf v) hf).of_le (by simp)
        have hcd_dd :=
          (contDiffAt_parDeriv1_top hf d).of_le
            (by simp : (L'.length : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
        have hcd_d2 : ∀ j : Fin n, ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (qbPDeriv [d, some j] f)) (x₀, 0) := fun j ↦
          contDiffAt_parDeriv_nat [d, some j] (hf.of_le (by simp))
        have hcd_d3 : ∀ a b : Fin n, ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (qbPDeriv [d, some a, some b] f)) (x₀, 0) := fun a b ↦
          contDiffAt_parDeriv_nat [d, some a, some b] (hf.of_le (by simp))
        have hmulZ : ContDiffAt ℝ (L'.length : ℕ)
            (uncurry fun x t ↦ jet4DerivZ Ψ (parJet2 f (x, t)) * parDeriv1 d f x t)
            (x₀, 0) :=
          (hcd_dir (0, 1, 0, 0)).mul hcd_dd
        have htermP : ∀ j : Fin n, ContDiffAt ℝ (L'.length : ℕ)
            (uncurry fun x t ↦ jet4DerivP Ψ j (parJet2 f (x, t)) * qbPDeriv [d, some j] f x t)
            (x₀, 0) :=
          fun j ↦ (hcd_dir (0, 0, EuclideanSpace.single j 1, 0)).mul (hcd_d2 j)
        have hsumP : ContDiffAt ℝ (L'.length : ℕ)
            (uncurry fun x t ↦ ∑ j : Fin n,
              jet4DerivP Ψ j (parJet2 f (x, t)) * qbPDeriv [d, some j] f x t) (x₀, 0) :=
          ContDiffAt.sum (s := Finset.univ) fun j _ ↦ htermP j
        have htermR : ∀ a b : Fin n, ContDiffAt ℝ (L'.length : ℕ)
            (uncurry fun x t ↦
              jet4DerivR Ψ a b (parJet2 f (x, t)) * qbPDeriv [d, some a, some b] f x t)
            (x₀, 0) :=
          fun a b ↦ (hcd_dir (0, 0, 0, Matrix.single a b 1)).mul (hcd_d3 a b)
        have hsumRa : ∀ a : Fin n, ContDiffAt ℝ (L'.length : ℕ)
            (uncurry fun x t ↦ ∑ b : Fin n,
              jet4DerivR Ψ a b (parJet2 f (x, t)) * qbPDeriv [d, some a, some b] f x t)
            (x₀, 0) :=
          fun a ↦ ContDiffAt.sum (s := Finset.univ) fun b _ ↦ htermR a b
        have hsumRR : ContDiffAt ℝ (L'.length : ℕ)
            (uncurry fun x t ↦ ∑ a : Fin n, ∑ b : Fin n,
              jet4DerivR Ψ a b (parJet2 f (x, t)) * qbPDeriv [d, some a, some b] f x t)
            (x₀, 0) :=
          ContDiffAt.sum (s := Finset.univ) fun a _ ↦ hsumRa a
        have h12 : ContDiffAt ℝ (L'.length : ℕ)
            (uncurry fun x t ↦
              Option.casesOn d 0 (fun i ↦ jet4DerivX Ψ i (parJet2 f (x, t))) +
              jet4DerivZ Ψ (parJet2 f (x, t)) * parDeriv1 d f x t) (x₀, 0) :=
          hcdX.add hmulZ
        have h123 : ContDiffAt ℝ (L'.length : ℕ)
            (uncurry fun x t ↦
              (Option.casesOn d 0 (fun i ↦ jet4DerivX Ψ i (parJet2 f (x, t))) +
                jet4DerivZ Ψ (parJet2 f (x, t)) * parDeriv1 d f x t) +
              ∑ j : Fin n,
                jet4DerivP Ψ j (parJet2 f (x, t)) * qbPDeriv [d, some j] f x t) (x₀, 0) :=
          h12.add hsumP
        have hcdZ : ContDiffAt ℝ (L'.length : ℕ)
            (uncurry fun x t ↦ jet4DerivZ Ψ (parJet2 f (x, t))) (x₀, 0) :=
          hcd_dir (0, 1, 0, 0)
        have hcdP : ∀ j : Fin n, ContDiffAt ℝ (L'.length : ℕ)
            (uncurry fun x t ↦ jet4DerivP Ψ j (parJet2 f (x, t))) (x₀, 0) :=
          fun j ↦ hcd_dir (0, 0, EuclideanSpace.single j 1, 0)
        have hcdR : ∀ a b : Fin n, ContDiffAt ℝ (L'.length : ℕ)
            (uncurry fun x t ↦ jet4DerivR Ψ a b (parJet2 f (x, t))) (x₀, 0) :=
          fun a b ↦ hcd_dir (0, 0, 0, Matrix.single a b 1)
        rw [parDeriv_add L' h123 hsumRR, parDeriv_add L' h12 hsumP, parDeriv_add L' hcdX hmulZ,
          parDeriv_mul_eq L' hcdZ hcd_dd,
          parDeriv_finset_sum Finset.univ L' (fun j _ ↦ htermP j),
          parDeriv_finset_sum Finset.univ L' (fun a _ ↦ hsumRa a)]
        congr 1
        · congr 1
          · congr 1
            · cases d with
              | none => exact parDeriv_zero L' (x₀, 0)
              | some _ => rfl
            · congr 1; refine List.map_congr_left fun p _ ↦ ?_; rw [parDeriv_append, hpar1]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [parDeriv_mul_eq L' (hcdP j) (hcd_d2 j)]
            congr 1; refine List.map_congr_left fun p _ ↦ ?_; rw [parDeriv_append]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [parDeriv_finset_sum Finset.univ L' (fun b _ ↦ htermR a b)]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [parDeriv_mul_eq L' (hcdR a b) (hcd_d3 a b)]
          congr 1; refine List.map_congr_left fun p _ ↦ ?_; rw [parDeriv_append]
      have hterm_eq : ∀ (v : Jet4 n) (S : List (Option (Fin n))),
          S.count none = (if d = none then 1 else 0) →
          ((leibnizSplits L').map fun p ↦
            qbPDeriv p.1 (fun x t ↦ fderiv ℝ Ψ (parJet2 f₁ (x, t)) v) x₀ 0 *
            qbPDeriv (p.2 ++ S) f₁ x₀ 0).sum =
          ((leibnizSplits L').map fun p ↦
            qbPDeriv p.1 (fun x t ↦ fderiv ℝ Ψ (parJet2 f₂ (x, t)) v) x₀ 0 *
            qbPDeriv (p.2 ++ S) f₂ x₀ 0).sum := fun v S hS ↦ by
        congr 1
        refine List.map_congr_left fun p hp ↦ ?_
        have hlen_p := (leibnizSplits_mem_props hp).1
        have hcnt_p := count_none_add_of_leibnizSplits' hp
        have hd_cnt : (p.2 ++ S).count none ≤ k := by rw [List.count_append, hS]; omega
        rw [ih p.1.length (by omega) (fun q ↦ fderiv ℝ Ψ q v) (contDiffAt_jet4Deriv_dir hΨ v)
          p.1 rfl (by split_ifs at hcnt_d <;> omega), hjet (p.2 ++ S) hd_cnt]
      rw [heq_f f₁ hf₁ hΨ, heq_f f₂ hf₂ hΨ2]
      congr 1
      · congr 1
        · congr 1
          · cases d with
            | none => rfl
            | some i =>
              exact ih L'.length (by omega) (jet4DerivX Ψ i) (contDiffAt_jet4Deriv_dir hΨ _)
                L' rfl (by simp at hcnt_d; omega)
          · exact hterm_eq (0, 1, 0, 0) [d] (by cases d <;> simp)
        · exact Finset.sum_congr rfl fun j _ ↦
            hterm_eq (0, 0, EuclideanSpace.single j 1, 0) [d, some j] (by cases d <;> simp)
      · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          hterm_eq (0, 0, 0, Matrix.single a b 1) [d, some a, some b] (by cases d <;> simp)

private lemma sameTimeJet_nlOp {k : ℕ}
    {Ω_jet : Set (Jet4 n)} {F : Euc n → ℝ → Euc n → Mat n → ℝ}
    (hΩ : IsOpen Ω_jet)
    (hF : ContDiffOn ℝ ∞ (fun q : Jet4 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    {f₁ f₂ : Euc n → ℝ → ℝ} {x₀ : Euc n}
    (hf₁ : ContDiffAt ℝ ∞ (uncurry f₁) (x₀, 0)) (hf₂ : ContDiffAt ℝ ∞ (uncurry f₂) (x₀, 0))
    (hmem : parJet2 f₁ (x₀, 0) ∈ Ω_jet) (hjet : SameTimeJet k f₁ f₂ x₀) :
    SameTimeJet k (nlOp F f₁) (nlOp F f₂) x₀ :=
  sameTimeJet_comp_parJet2 hf₁ hf₂ hjet (hF.contDiffAt (hΩ.mem_nhds hmem))

private lemma parDeriv_sep_prod' {φ : ℝ → ℝ} {v : Euc n → ℝ} {x₀ : Euc n} {t₀ : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hv : ContDiffAt ℝ ∞ v x₀) (L : List (Option (Fin n))) :
    qbPDeriv L (fun x t ↦ φ t * v x) x₀ t₀ =
      iteratedDeriv (L.count none) φ t₀ *
        qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) x₀ t₀ := by
  have hphi_cd : ∀ k, ContDiff ℝ ∞ (iteratedDeriv k φ) := fun k ↦ by
    refine contDiff_of_differentiable_iteratedDeriv (n := ⊤) fun m _ ↦ ?_
    have hit : ∀ r : ℕ, iteratedDeriv r (iteratedDeriv k φ) = iteratedDeriv (r + k) φ := fun r ↦ by
      induction r with
      | zero => simp [iteratedDeriv_zero]
      | succ r ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]
    rw [hit m]; exact (hφ.of_le (by simp)).differentiable_iteratedDeriv' (m + k)
  have hindep : ∀ (M : List (Option (Fin n))) (y : Euc n) (s r : ℝ),
      qbPDeriv M (fun x _ ↦ v x) y s = qbPDeriv M (fun x _ ↦ v x) y r := by
    intro M; induction M with
    | nil => intro _ _ _; rfl
    | cons a M ihM =>
      intro y s r; simp only [parDeriv_cons]
      have hconst : uncurry (qbPDeriv M (fun x _ ↦ v x)) =
          fun w : Euc n × ℝ ↦ qbPDeriv M (fun x _ ↦ v x) w.1 0 := funext fun w ↦ ihM w.1 w.2 0
      change fderiv ℝ (uncurry (qbPDeriv M (fun x _ ↦ v x))) (y, s) (dirVec a) =
        fderiv ℝ (uncurry (qbPDeriv M (fun x _ ↦ v x))) (y, r) (dirVec a)
      rw [hconst]
      have hcomp : ∀ u : ℝ, fderiv ℝ (fun w : Euc n × ℝ ↦
          qbPDeriv M (fun x _ ↦ v x) w.1 0) (y, u) =
          (fderiv ℝ (fun x ↦ qbPDeriv M (fun z _ ↦ v z) x 0) y).comp
            (ContinuousLinearMap.fst ℝ _ ℝ) := fun u ↦ by
        by_cases hdiff : DifferentiableAt ℝ (fun x ↦ qbPDeriv M (fun z _ ↦ v z) x 0) y
        · exact (HasFDerivAt.comp (y, u) hdiff.hasFDerivAt
            (ContinuousLinearMap.fst ℝ (Euc n) ℝ).hasFDerivAt).fderiv
        · have hndiff : ¬ DifferentiableAt ℝ (fun w : Euc n × ℝ ↦
              qbPDeriv M (fun z _ ↦ v z) w.1 0) (y, u) := fun hd ↦ by
            have hcomp' : DifferentiableAt ℝ ((fun w : Euc n × ℝ ↦
                qbPDeriv M (fun z _ ↦ v z) w.1 0) ∘ fun x : Euc n ↦ (x, u)) y :=
              hd.comp y (differentiableAt_id.prodMk (differentiableAt_const u))
            exact hdiff hcomp'
          rw [fderiv_zero_of_not_differentiableAt hndiff,
            fderiv_zero_of_not_differentiableAt hdiff, ContinuousLinearMap.zero_comp]
      rw [hcomp s, hcomp r]
  suffices hnat : ∀ (L : List (Option (Fin n))) (x₀ : Euc n) (t₀ : ℝ),
      ContDiffAt ℝ (L.length : ℕ) v x₀ →
      qbPDeriv L (fun x t ↦ φ t * v x) x₀ t₀ =
        iteratedDeriv (L.count none) φ t₀ *
          qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) x₀ t₀ from
    hnat L x₀ t₀ (hv.of_le (by simp))
  intro L; induction L with
  | nil => intro x₀ t₀ _; simp [qbPDeriv_nil, iteratedDeriv_zero]
  | cons d L ih =>
    intro x₀ t₀ hv
    have hcd_L : ContDiffAt ℝ (1 : ℕ)
        (uncurry (qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x))) (x₀, t₀) :=
      contDiffAt_parDeriv_nat (k := 1) (L.filter (· ≠ none))
        ((hv.of_le (by exact_mod_cast (by
          have := List.length_filter_le (· ≠ none) L; rw [List.length_cons]; omega :
          1 + (L.filter (· ≠ none)).length ≤ (d :: L).length))).comp (x₀, t₀) contDiffAt_fst)
    have hev : uncurry (qbPDeriv L (fun x t ↦ φ t * v x)) =ᶠ[𝓝 (x₀, t₀)]
        uncurry (fun x t ↦ iteratedDeriv (L.count none) φ t *
          qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) x t) :=
      (continuous_fst.continuousAt.eventually
        ((hv.of_le (by exact_mod_cast Nat.le_succ L.length)).eventually (by simp))).mono
        fun w hw ↦ ih w.1 w.2 hw
    rw [parDeriv_cons, parDeriv1_congr_eventually hev d]
    have h1 : HasFDerivAt (fun w : Euc n × ℝ ↦ iteratedDeriv (L.count none) φ w.2)
        ((ContinuousLinearMap.toSpanSingleton ℝ
          (deriv (iteratedDeriv (L.count none) φ) t₀)).comp
          (ContinuousLinearMap.snd ℝ _ ℝ)) (x₀, t₀) :=
      (((hphi_cd (L.count none)).contDiffAt.differentiableAt (by simp)).hasDerivAt).hasFDerivAt.comp
        (x₀, t₀) (ContinuousLinearMap.snd ℝ (Euc n) ℝ).hasFDerivAt
    have h2 := (hcd_L.differentiableAt (by simp)).hasFDerivAt
    have hprod_fd : HasFDerivAt (fun w : Euc n × ℝ ↦
        iteratedDeriv (L.count none) φ w.2 *
          qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) w.1 w.2)
        (iteratedDeriv (L.count none) φ t₀ •
            fderiv ℝ (uncurry (qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x))) (x₀, t₀) +
          qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) x₀ t₀ •
            ((ContinuousLinearMap.toSpanSingleton ℝ
              (deriv (iteratedDeriv (L.count none) φ) t₀)).comp
              (ContinuousLinearMap.snd ℝ _ ℝ))) (x₀, t₀) := h1.mul h2
    change fderiv ℝ (fun w : Euc n × ℝ ↦
        iteratedDeriv (L.count none) φ w.2 *
          qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) w.1 w.2) (x₀, t₀) (dirVec d) = _
    rw [hprod_fd.fderiv]
    change iteratedDeriv (L.count none) φ t₀ *
        fderiv ℝ (uncurry (qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x))) (x₀, t₀) (dirVec d) +
      qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) x₀ t₀ *
        ContinuousLinearMap.toSpanSingleton ℝ
          (deriv (iteratedDeriv (L.count none) φ) t₀) (dirVec d).2 = _
    cases d with
    | none =>
      have hdt_zero : fderiv ℝ (uncurry (qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x)))
          (x₀, t₀) (dirVec none) = 0 := by
        change parDeriv1 none (qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x)) x₀ t₀ = 0
        rw [parDeriv1_none_eq_deriv (hcd_L.differentiableAt (by simp)),
          show qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) x₀ =
            fun _ ↦ qbPDeriv (L.filter (· ≠ none)) (fun x _ ↦ v x) x₀ t₀ from
            funext fun t ↦ hindep _ x₀ t t₀, deriv_const]
      rw [hdt_zero, mul_zero, zero_add]
      simp only [dirVec_none, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
        List.count_cons_self, iteratedDeriv_succ, List.filter_cons, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, mul_comm]
    | some j =>
      simp only [dirVec_some, ContinuousLinearMap.toSpanSingleton_apply, zero_smul, mul_zero,
        add_zero, List.count_cons, reduceCtorEq, beq_iff_eq, ↓reduceIte, List.filter_cons,
        ne_eq, not_false_eq_true, decide_true, parDeriv_cons]
      rfl

private lemma iteratedDeriv_tpow_div_fact' (r m : ℕ) :
    iteratedDeriv r (fun t : ℝ ↦ t ^ m / (m.factorial : ℝ)) 0 = if r = m then 1 else 0 := by
  have hfn : (fun t : ℝ ↦ t ^ m / (m.factorial : ℝ)) =
      fun t : ℝ ↦ ((m.factorial : ℝ)⁻¹) * t ^ m := by ext t; rw [div_eq_inv_mul]
  rw [hfn, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  rcases lt_trichotomy r m with hlt | rfl | hgt
  · simp [hlt.ne, zero_pow (show m - r ≠ 0 by omega)]
  · simp only [↓reduceIte, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero r))
  · simp [hgt.ne', Nat.descFactorial_eq_zero_iff_lt.mpr hgt]

private lemma parDeriv_spatial_at_zero' {g : Euc n → ℝ → ℝ} {x₀ : Euc n}
    (hg : ContDiffAt ℝ ∞ (uncurry g) (x₀, 0)) {L : List (Option (Fin n))} (hsp : L.count none = 0) :
    qbPDeriv L (fun x _ ↦ g x 0) x₀ 0 = qbPDeriv L g x₀ 0 := by
  suffices hnat : ∀ (L : List (Option (Fin n))) (x₀ : Euc n),
      ContDiffAt ℝ (L.length : ℕ) (uncurry g) (x₀, 0) → L.count none = 0 →
      qbPDeriv L (fun x _ ↦ g x 0) x₀ 0 = qbPDeriv L g x₀ 0 from
    hnat L x₀ (hg.of_le (by simp)) hsp
  intro L
  induction L with
  | nil => intro x₀ _ _; simp [qbPDeriv_nil]
  | cons d L ih =>
    intro x₀ hg hsp
    cases d with
    | none => simp at hsp
    | some j =>
      have hsp' : L.count none = 0 := by simpa using hsp
      have hev_x : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ (L.length : ℕ) (uncurry g) (x, 0) :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually
          ((hg.of_le (by exact_mod_cast Nat.le_succ L.length)).eventually (by simp))
      have hcongr : (fun y ↦ qbPDeriv L (fun x _ ↦ g x 0) y 0) =ᶠ[𝓝 x₀]
          (fun y ↦ qbPDeriv L g y 0) := hev_x.mono fun y hy ↦ ih y hy hsp'
      have hlen : ((1 + L.length : ℕ) : WithTop ℕ∞) =
          (((some j :: L).length : ℕ) : WithTop ℕ∞) := by
        congr 1; rw [List.length_cons]; omega
      have hg' : ContDiffAt ℝ (1 + L.length : ℕ) (uncurry g) (x₀, 0) := hlen ▸ hg
      have hcd1 : ContDiffAt ℝ (1 : ℕ) (uncurry (qbPDeriv L (fun x _ ↦ g x 0))) (x₀, 0) :=
        contDiffAt_parDeriv_nat (k := 1) L
          ((hg'.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)).comp (x₀, 0) contDiffAt_fst)
      have hcd2 : ContDiffAt ℝ (1 : ℕ) (uncurry (qbPDeriv L g)) (x₀, 0) :=
        contDiffAt_parDeriv_nat (k := 1) L hg'
      simp only [parDeriv_cons]
      rw [parDeriv1_some_eq_fderiv (hcd1.differentiableAt (by simp)),
        parDeriv1_some_eq_fderiv (hcd2.differentiableAt (by simp)), hcongr.fderiv_eq]

private lemma perm_filter_append_replicate_none' (L : List (Option (Fin n))) :
    L.Perm (L.filter (· ≠ none) ++ List.replicate (L.count none) none) := by
  induction L with
  | nil => simp
  | cons d L ih =>
    cases d with
    | none =>
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.count_cons_self, List.replicate_succ]
      exact (ih.cons none).trans List.perm_middle.symm
    | some j =>
      simp only [List.filter_cons, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte,
        List.count_cons, beq_iff_eq, add_zero, List.cons_append]
      exact ih.cons (some j)

/-- At `t = 0`, the 2-jet of `nlCompatPoly F u₀ k` agrees with the initial 2-jet of `u₀`. -/
lemma parJet2_nlCompatPoly_at_zero
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    parJet2 (nlCompatPoly F u₀ k) (x₀, 0) =
      (x₀, u₀ x₀, gradient u₀ x₀, hessianMatrix u₀ x₀) := by
  simp [parJet2]

/-- Local `C^∞` smoothness of `nlCompatPoly F u₀ k` at `(x₀, t₀)` for all `k : ℕ`, `t₀ : ℝ`,
whenever `u₀` is smooth at `x₀` and its initial 2-jet at `x₀` lies in `Ω_jet`. -/
theorem contDiffAt_nlCompatPoly
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω_jet)
    (hF : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : ContDiffAt ℝ ∞ u₀ x₀)
    (hmem : (x₀, u₀ x₀, gradient u₀ x₀, hessianMatrix u₀ x₀) ∈ Ω_jet) (k : ℕ) (t₀ : ℝ) :
    ContDiffAt ℝ ∞ (uncurry (nlCompatPoly F u₀ k)) (x₀, t₀) := by
  induction k generalizing t₀ with
  | zero => exact hu₀.comp (x₀, t₀) contDiffAt_fst
  | succ k ih =>
    have hP0 := ih 0
    have hmemk : parJet2 (nlCompatPoly F u₀ k) (x₀, 0) ∈ Ω_jet := by
      rw [parJet2_nlCompatPoly_at_zero]; exact hmem
    have hnl0 := contDiffAt_nlOp_top hΩ hF hP0 hmemk
    have hcoeff_x : ContDiffAt ℝ ∞
        (fun x ↦ qbPDeriv (List.replicate k none) (nlOp F (nlCompatPoly F u₀ k)) x 0) x₀ :=
      (contDiffAt_parDeriv_top hnl0 (List.replicate k none)).comp x₀
        (contDiffAt_id.prodMk contDiffAt_const)
    have hpoly_t : ContDiffAt ℝ ∞
        (fun w : Euc n × ℝ ↦ w.2 ^ (k + 1) / ((k + 1).factorial : ℝ)) (x₀, t₀) :=
      ((contDiff_id.pow (k + 1)).div_const ((k + 1).factorial : ℝ)).contDiffAt.comp (x₀, t₀)
        contDiffAt_snd
    exact (ih t₀).add (hpoly_t.mul (hcoeff_x.comp (x₀, t₀) contDiffAt_fst))

private lemma qbPDeriv_nlCompatPoly_succ_eq
    {Ω_jet : Set (Jet4 n)} {F : Euc n → ℝ → Euc n → Mat n → ℝ} {u₀ : Euc n → ℝ}
    (hΩ : IsOpen Ω_jet)
    (hF : ContDiffOn ℝ ∞ (fun q : Jet4 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    {x₀ : Euc n} (hu₀ : ContDiffAt ℝ ∞ u₀ x₀)
    (hmem : (x₀, u₀ x₀, gradient u₀ x₀, hessianMatrix u₀ x₀) ∈ Ω_jet)
    (k : ℕ) (L : List (Option (Fin n))) :
    qbPDeriv L (nlCompatPoly F u₀ (k + 1)) x₀ 0 =
      qbPDeriv L (nlCompatPoly F u₀ k) x₀ 0 +
      (if L.count none = k + 1 then 1 else 0) *
        qbPDeriv (L.filter (· ≠ none))
          (fun x _ ↦ qbPDeriv (List.replicate k none) (nlOp F (nlCompatPoly F u₀ k)) x 0) x₀ 0 := by
  have hP_cd := contDiffAt_nlCompatPoly hΩ hF hu₀ hmem k 0
  have hmemk : parJet2 (nlCompatPoly F u₀ k) (x₀, 0) ∈ Ω_jet := by
    rw [parJet2_nlCompatPoly_at_zero]; exact hmem
  have hcoeff_cd : ContDiffAt ℝ ∞
      (fun x ↦ qbPDeriv (List.replicate k none) (nlOp F (nlCompatPoly F u₀ k)) x 0) x₀ :=
    (contDiffAt_parDeriv_top (contDiffAt_nlOp_top hΩ hF hP_cd hmemk)
      (List.replicate k none)).comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
  have hφ_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
    (contDiff_id.pow (k + 1)).div_const _
  have hterm_cd : ContDiffAt ℝ ∞ (uncurry (fun x t ↦ (t ^ (k + 1) / ((k + 1).factorial : ℝ)) *
      qbPDeriv (List.replicate k none) (nlOp F (nlCompatPoly F u₀ k)) x 0)) (x₀, 0) :=
    (hφ_cd.contDiffAt.comp (x₀, 0) contDiffAt_snd).mul (hcoeff_cd.comp (x₀, 0) contDiffAt_fst)
  change qbPDeriv L (fun x t ↦ nlCompatPoly F u₀ k x t +
      (t ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        qbPDeriv (List.replicate k none) (nlOp F (nlCompatPoly F u₀ k)) x 0) x₀ 0 = _
  rw [parDeriv_add L (hP_cd.of_le (by simp)) (hterm_cd.of_le (by simp)),
    parDeriv_sep_prod' hφ_cd hcoeff_cd L, iteratedDeriv_tpow_div_fact']

private lemma parDeriv_nlCompatPoly_high_zero
    {Ω_jet : Set (Jet4 n)} {F : Euc n → ℝ → Euc n → Mat n → ℝ} {u₀ : Euc n → ℝ}
    (hΩ : IsOpen Ω_jet)
    (hF : ContDiffOn ℝ ∞ (fun q : Jet4 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    {x₀ : Euc n} (hu₀ : ContDiffAt ℝ ∞ u₀ x₀)
    (hmem : (x₀, u₀ x₀, gradient u₀ x₀, hessianMatrix u₀ x₀) ∈ Ω_jet) :
    ∀ k : ℕ, ∀ L : List (Option (Fin n)), k < L.count none →
      qbPDeriv L (nlCompatPoly F u₀ k) x₀ 0 = 0 := by
  intro k
  induction k with
  | zero =>
    intro L hL
    have hsep := parDeriv_sep_prod' (t₀ := 0) (φ := fun _ ↦ (1 : ℝ)) (v := u₀) contDiff_const hu₀ L
    have h1 : (fun x t ↦ (1 : ℝ) * u₀ x) = nlCompatPoly F u₀ 0 := by ext x t; simp
    rw [h1] at hsep
    rw [hsep]
    have hpow : iteratedDeriv (L.count none) (fun _ : ℝ ↦ (1 : ℝ)) 0 = 0 := by
      have : (fun _ : ℝ ↦ (1 : ℝ)) = fun t : ℝ ↦ t ^ 0 / ((0 : ℕ).factorial : ℝ) := by ext; simp
      have hne : L.count none ≠ 0 := by omega
      rw [this, iteratedDeriv_tpow_div_fact']
      simp only [hne, ↓reduceIte]
    rw [hpow, zero_mul]
  | succ k ih =>
    intro L hL
    rw [qbPDeriv_nlCompatPoly_succ_eq hΩ hF hu₀ hmem k L, ih L (by omega)]
    have hne : L.count none ≠ k + 1 := by omega
    simp only [hne, ↓reduceIte, zero_mul, add_zero]

private lemma sameTimeJet_nlCompatPoly_succ
    {Ω_jet : Set (Jet4 n)} {F : Euc n → ℝ → Euc n → Mat n → ℝ} {u₀ : Euc n → ℝ}
    (hΩ : IsOpen Ω_jet)
    (hF : ContDiffOn ℝ ∞ (fun q : Jet4 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    {x₀ : Euc n} (hu₀ : ContDiffAt ℝ ∞ u₀ x₀)
    (hmem : (x₀, u₀ x₀, gradient u₀ x₀, hessianMatrix u₀ x₀) ∈ Ω_jet) (k : ℕ) :
    SameTimeJet k (nlCompatPoly F u₀ (k + 1)) (nlCompatPoly F u₀ k) x₀ := fun L hL ↦ by
  rw [qbPDeriv_nlCompatPoly_succ_eq hΩ hF hu₀ hmem k L]
  have hne : L.count none ≠ k + 1 := by omega
  simp only [hne, ↓reduceIte, zero_mul, add_zero]

/-- `nlCompatPoly F u₀ (k + 1)` satisfies the fully nonlinear PDE `∂_t u = nlOp F u` to
time-derivative order `k` at `(x₀, 0)`. -/
theorem sameTimeJet_nlCompatPoly_pde
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω_jet)
    (hF : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : ContDiffAt ℝ ∞ u₀ x₀)
    (hmem : (x₀, u₀ x₀, gradient u₀ x₀, hessianMatrix u₀ x₀) ∈ Ω_jet) :
    ∀ k : ℕ, SameTimeJet k (parDeriv1 none (nlCompatPoly F u₀ (k + 1)))
      (nlOp F (nlCompatPoly F u₀ (k + 1))) x₀ := by
  intro k
  induction k with
  | zero =>
    intro L hL
    have hP0_cd := contDiffAt_nlCompatPoly hΩ hF hu₀ hmem 0 0
    have hP1_cd := contDiffAt_nlCompatPoly hΩ hF hu₀ hmem 1 0
    have hmem0 : parJet2 (nlCompatPoly F u₀ 0) (x₀, 0) ∈ Ω_jet := by
      rw [parJet2_nlCompatPoly_at_zero]; exact hmem
    have hnl0_cd := contDiffAt_nlOp_top hΩ hF hP0_cd hmem0
    have hcnt0 : L.count none = 0 := by omega
    have hstep1 : qbPDeriv L (parDeriv1 none (nlCompatPoly F u₀ 1)) x₀ 0 =
        qbPDeriv (L ++ [none]) (nlCompatPoly F u₀ 1) x₀ 0 := by
      rw [parDeriv_append]; simp [parDeriv_cons, qbPDeriv_nil]
    rw [hstep1, qbPDeriv_nlCompatPoly_succ_eq hΩ hF hu₀ hmem 0 (L ++ [none]),
      parDeriv_nlCompatPoly_high_zero hΩ hF hu₀ hmem 0 (L ++ [none]) (by simp), zero_add]
    have hcnt_app : (L ++ [none]).count none = 1 := by simp [hcnt0]
    have hfilt : (L ++ [none]).filter (· ≠ none) = L := by
      rw [List.filter_append]
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.filter_nil, List.append_nil]
      exact List.filter_eq_self.mpr fun a ha ↦ by
        simp only [decide_eq_true_eq]
        intro hnone; subst hnone
        have : 0 < L.count none := List.count_pos_iff.mpr ha
        omega
    rw [hcnt_app, hfilt]
    simp only [↓reduceIte, one_mul, List.replicate_zero, qbPDeriv_nil]
    rw [parDeriv_spatial_at_zero' hnl0_cd hcnt0]
    exact sameTimeJet_nlOp hΩ hF hP0_cd hP1_cd hmem0
      (sameTimeJet_nlCompatPoly_succ hΩ hF hu₀ hmem 0).symm L hL
  | succ k ih =>
    intro L hL
    have hPk1_cd := contDiffAt_nlCompatPoly hΩ hF hu₀ hmem (k + 1) 0
    have hPk2_cd := contDiffAt_nlCompatPoly hΩ hF hu₀ hmem (k + 2) 0
    have hmemk1 : parJet2 (nlCompatPoly F u₀ (k + 1)) (x₀, 0) ∈ Ω_jet := by
      rw [parJet2_nlCompatPoly_at_zero]; exact hmem
    have hjet_succ := sameTimeJet_nlCompatPoly_succ hΩ hF hu₀ hmem (k + 1)
    by_cases hlt : L.count none ≤ k
    · have h1 : qbPDeriv L (parDeriv1 none (nlCompatPoly F u₀ (k + 2))) x₀ 0 =
          qbPDeriv L (parDeriv1 none (nlCompatPoly F u₀ (k + 1))) x₀ 0 := by
        have ha : ∀ f : Euc n → ℝ → ℝ,
            qbPDeriv L (parDeriv1 none f) x₀ 0 = qbPDeriv (L ++ [none]) f x₀ 0 := fun f ↦ by
          rw [parDeriv_append]; simp [parDeriv_cons, qbPDeriv_nil]
        rw [ha, ha]
        exact hjet_succ (L ++ [none]) (by simp; omega)
      rw [h1, ih L hlt]
      exact sameTimeJet_nlOp hΩ hF hPk1_cd hPk2_cd hmemk1 hjet_succ.symm L (by omega)
    · have heq : L.count none = k + 1 := by omega
      have hnl_cd := contDiffAt_nlOp_top hΩ hF hPk1_cd hmemk1
      have hrep_cd := contDiffAt_parDeriv_top hnl_cd (List.replicate (k + 1) none)
      have hstep1 : qbPDeriv L (parDeriv1 none (nlCompatPoly F u₀ (k + 2))) x₀ 0 =
          qbPDeriv (L ++ [none]) (nlCompatPoly F u₀ (k + 2)) x₀ 0 := by
        rw [parDeriv_append]; simp [parDeriv_cons, qbPDeriv_nil]
      rw [hstep1, qbPDeriv_nlCompatPoly_succ_eq hΩ hF hu₀ hmem (k + 1) (L ++ [none]),
        parDeriv_nlCompatPoly_high_zero hΩ hF hu₀ hmem (k + 1) (L ++ [none]) (by simp; omega),
        zero_add]
      have hcnt_app : (L ++ [none]).count none = k + 2 := by simp [heq]
      have hfilt : (L ++ [none]).filter (· ≠ none) = L.filter (· ≠ none) := by
        rw [List.filter_append]; simp
      have hsp_zero : (L.filter (· ≠ none)).count none = 0 := by
        rw [List.count_eq_zero]; intro hmem'; simp at hmem'
      rw [hcnt_app, hfilt]
      simp only [↓reduceIte, one_mul]
      rw [parDeriv_spatial_at_zero' hrep_cd hsp_zero, ← parDeriv_append]
      have hperm : (L.filter (· ≠ none) ++ List.replicate (k + 1) none).Perm L := by
        rw [← heq]; exact (perm_filter_append_replicate_none' L).symm
      rw [qbPDeriv_perm hperm (hnl_cd.of_le (by simp))]
      exact sameTimeJet_nlOp hΩ hF hPk1_cd hPk2_cd hmemk1 hjet_succ.symm L hL

private lemma sameTimeJet_eq_nlCompatPoly
    {Ω_jet : Set (Jet4 n)} {F : Euc n → ℝ → Euc n → Mat n → ℝ} {u₀ : Euc n → ℝ}
    (hΩ : IsOpen Ω_jet)
    (hF : ContDiffOn ℝ ∞ (fun q : Jet4 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    {x₀ : Euc n} (hu₀ : ContDiffAt ℝ ∞ u₀ x₀)
    (hmem : (x₀, u₀ x₀, gradient u₀ x₀, hessianMatrix u₀ x₀) ∈ Ω_jet)
    {K : ℕ} {f : Euc n → ℝ → ℝ} (hf : ContDiffAt ℝ ∞ (uncurry f) (x₀, 0))
    (hinit : SameTimeJet 0 f (nlCompatPoly F u₀ K) x₀)
    (hpde : ∀ k, k < K → SameTimeJet k (parDeriv1 none f) (nlOp F f) x₀) :
    SameTimeJet K f (nlCompatPoly F u₀ K) x₀ := by
  have hPK_cd := contDiffAt_nlCompatPoly hΩ hF hu₀ hmem K 0
  have hmemf : parJet2 f (x₀, 0) ∈ Ω_jet := by
    rw [parJet2_eq_of_sameTimeJet hf hPK_cd hinit, parJet2_nlCompatPoly_at_zero]
    exact hmem
  suffices hr : ∀ r ≤ K, SameTimeJet r f (nlCompatPoly F u₀ K) x₀ from hr K le_rfl
  intro r
  induction r with
  | zero => intro _; exact hinit
  | succ r ih =>
    intro hrK L hL
    by_cases hle : L.count none ≤ r
    · exact ih (by omega) L hle
    · have heq : L.count none = r + 1 := by omega
      have hmemL : none ∈ L := List.count_pos_iff.mp (by omega)
      have hperm : L.Perm (L.erase none ++ [none]) :=
        (List.perm_cons_erase hmemL).trans (List.perm_append_singleton none (L.erase none)).symm
      have hcnt_e : (L.erase none).count none = r := by rw [List.count_erase_self]; omega
      have hK_eq : K = (K - 1) + 1 := by omega
      have hPK_pde : SameTimeJet (K - 1) (parDeriv1 none (nlCompatPoly F u₀ K))
          (nlOp F (nlCompatPoly F u₀ K)) x₀ := by
        rw [hK_eq]; exact sameTimeJet_nlCompatPoly_pde hΩ hF hu₀ hmem (K - 1)
      have hnl_eq := sameTimeJet_nlOp hΩ hF hf hPK_cd hmemf (ih (by omega))
      rw [qbPDeriv_perm hperm (hf.of_le (by simp)), qbPDeriv_perm hperm (hPK_cd.of_le (by simp)),
        parDeriv_append, parDeriv_append]
      have hpar1 : ∀ g : Euc n → ℝ → ℝ, qbPDeriv [none] g = parDeriv1 none g := fun g ↦ by
        funext x t; simp [parDeriv_cons, qbPDeriv_nil]
      rw [hpar1, hpar1, hpde r (by omega) (L.erase none) (by omega),
        hnl_eq (L.erase none) (by omega), hPK_pde (L.erase none) (by omega)]

private lemma parDeriv_spatial_eq_iteratedFDeriv' {v : Euc n → ℝ} {x₀ : Euc n}
    (hv : ContDiffAt ℝ ∞ v x₀) {L : List (Option (Fin n))} (hsp : L.count none = 0) :
    qbPDeriv L (fun x _ ↦ v x) x₀ 0 =
      iteratedFDeriv ℝ L.length v x₀
        (fun k ↦ match L[k] with | some i => EuclideanSpace.single i 1 | none => 0) := by
  have hv_st : ContDiffAt ℝ ∞ (uncurry (fun x (_ : ℝ) ↦ v x)) (x₀, 0) :=
    hv.comp (x₀, 0) contDiffAt_fst
  have h1 := iteratedFDeriv_dirVec_eq_parDeriv (hv_st.of_le (by simp))
    (fun k : Fin L.length ↦ L[k])
  have hof : List.ofFn (fun k : Fin L.length ↦ L[k]) = L := List.ofFn_getElem
  rw [hof] at h1
  rw [← h1]
  have hcomp : uncurry (fun x (_ : ℝ) ↦ v x) = v ∘ (ContinuousLinearMap.fst ℝ _ ℝ) := rfl
  rw [hcomp]
  have hf_eq : iteratedFDeriv ℝ L.length (v ∘ (ContinuousLinearMap.fst ℝ _ ℝ)) (x₀, 0) =
      (iteratedFDeriv ℝ L.length v x₀).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.fst ℝ _ ℝ) := by
    obtain ⟨s, hs_nhds, hs_cd⟩ := hv.contDiffOn (m := (L.length : ℕ)) (by simp) (by simp)
    obtain ⟨U, hUs, hUopen, hxU⟩ := _root_.mem_nhds_iff.mp hs_nhds
    have hUcd : ContDiffOn ℝ (L.length : ℕ) v U := hs_cd.mono hUs
    have hpre_open : IsOpen ((ContinuousLinearMap.fst ℝ (Euc n) ℝ) ⁻¹' U) :=
      hUopen.preimage continuous_fst
    let pFst := ContinuousLinearMap.fst ℝ (Euc n) ℝ
    have hmem : (x₀, (0 : ℝ)) ∈ pFst ⁻¹' U := hxU
    have hw := pFst.iteratedFDerivWithin_comp_right
      hUcd hUopen.uniqueDiffOn hpre_open.uniqueDiffOn (x := (x₀, (0 : ℝ))) hmem (i := L.length)
      le_rfl
    have hp : pFst (x₀, (0 : ℝ)) = x₀ := rfl
    rw [iteratedFDerivWithin_of_isOpen L.length hpre_open hmem, hp,
      iteratedFDerivWithin_of_isOpen L.length hUopen hxU] at hw
    exact hw
  rw [hf_eq, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1; funext k
  cases hLk : L[k] with
  | none =>
    exfalso
    have hmem : none ∈ L := hLk ▸ List.getElem_mem k.isLt
    have hpos : 0 < L.count none := List.count_pos_iff.mpr hmem
    omega
  | some i => simp [dirVec_some]

/-- Infinite-order nonlinear parabolic compatibility implies `nlCompatPoly F u₀ K x t = g x`
for every `x ∈ U_init ∩ frontier Q`, `K : ℕ`, and `t : ℝ`. -/
theorem nlCompatPoly_eq_g_on_frontier
    {Q U_init : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω_jet)
    (hF : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_init F g u₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U_init ∩ frontier Q)
    (hu₀ : ContDiffAt ℝ ∞ u₀ x)
    (hmem : (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet) (K : ℕ) (t : ℝ) :
    nlCompatPoly F u₀ K x t = g x := by
  obtain ⟨w, δ, hδ, hw_sm, hw_init, hw_bdy, hw_pde⟩ :=
    satisfiesNonlinearParabolicCompatibility_iff.mp hcompat
  have hw0 : ContDiffAt ℝ ∞ (uncurry w) (x, 0) := hw_sm x hx 0 ⟨by linarith, hδ⟩
  have hinit0 : ∀ k, SameTimeJet 0 w (nlCompatPoly F u₀ k) x := fun k L hL ↦ by
    have hsp : L.count none = 0 := by omega
    have hPK_cd := contDiffAt_nlCompatPoly hΩ hF hu₀ hmem k 0
    rw [← parDeriv_spatial_at_zero' hw0 hsp, ← parDeriv_spatial_at_zero' hPK_cd hsp]
    have hP0_eq : (fun y (_ : ℝ) ↦ nlCompatPoly F u₀ k y 0) = fun y _ ↦ u₀ y :=
      funext fun y ↦ funext fun _ ↦ nlCompatPoly_at_zero F u₀ k y
    have hw0_x : ContDiffAt ℝ ∞ (fun y ↦ w y 0) x :=
      hw0.comp x (contDiffAt_id.prodMk contDiffAt_const)
    rw [hP0_eq, parDeriv_spatial_eq_iteratedFDeriv' hw0_x hsp,
      parDeriv_spatial_eq_iteratedFDeriv' hu₀ hsp, (hw_init x hx).2 L.length]
  have hmem_w :
      (x, w x 0, gradient (fun y ↦ w y 0) x, hessianMatrix (fun y ↦ w y 0) x) ∈ Ω_jet := by
    have hP0_cd := contDiffAt_nlCompatPoly hΩ hF hu₀ hmem 0 0
    have hpj := parJet2_eq_of_sameTimeJet hw0 hP0_cd (hinit0 0)
    rw [parJet2_nlCompatPoly_at_zero] at hpj
    change parJet2 w (x, 0) ∈ Ω_jet
    rw [hpj]; exact hmem
  have hjet_w : ∀ k : ℕ, SameTimeJet k w (nlCompatPoly F u₀ k) x := by
    intro k
    refine sameTimeJet_eq_nlCompatPoly hΩ hF hu₀ hmem hw0 (hinit0 k) ?_
    intro j _ L _
    have hnl_w := contDiffAt_nlOp_top hΩ hF hw0 hmem_w
    have hdiff_cd : ContDiffAt ℝ ∞
        (uncurry (fun y s ↦ parDeriv1 none w y s - nlOp F w y s)) (x, 0) :=
      (contDiffAt_parDeriv1_top hw0 none).sub hnl_w
    have hev_diff : (fun z : Euc n × ℝ ↦ deriv (w z.1) z.2 -
          F z.1 (w z.1 z.2) (gradient (fun y ↦ w y z.2) z.1)
            (hessianMatrix (fun y ↦ w y z.2) z.1)) =ᶠ[𝓝 (x, 0)]
        uncurry (fun y s ↦ parDeriv1 none w y s - nlOp F w y s) :=
      ((hw0.of_le (by simp) : ContDiffAt ℝ (1 : ℕ) _ _).eventually (by simp)).mono fun z hz ↦ by
        simp only [uncurry, nlOp_apply, parDeriv1_none_eq_deriv (hz.differentiableAt (by decide))]
    have hzero : qbPDeriv L (fun y s ↦ parDeriv1 none w y s - nlOp F w y s) x 0 = 0 := by
      have h1 := iteratedFDeriv_dirVec_eq_parDeriv (hdiff_cd.of_le (by simp))
        (fun m : Fin L.length ↦ L[m])
      have hof : List.ofFn (fun m : Fin L.length ↦ L[m]) = L := List.ofFn_getElem
      rw [hof] at h1
      rw [← h1, ← (hev_diff.iteratedFDeriv ℝ L.length).eq_of_nhds, hw_pde x hx L.length]
      simp
    rw [parDeriv_sub L ((contDiffAt_parDeriv1_top hw0 none).of_le (by simp))
      (hnl_w.of_le (by simp))] at hzero
    linarith
  have hw_dt_zero : ∀ r : ℕ, qbPDeriv (List.replicate (r + 1) none) w x 0 = 0 := by
    intro r
    have hiter : ∀ m : ℕ, ∀ s ∈ Ioo (-δ) δ,
        qbPDeriv (List.replicate m none) w x s = iteratedDeriv m (w x) s := by
      intro m
      induction m with
      | zero => intro s _; simp [qbPDeriv_nil, iteratedDeriv_zero]
      | succ m ihm =>
        intro s hs
        rw [List.replicate_succ, parDeriv_cons,
          parDeriv1_none_eq_deriv
            ((contDiffAt_parDeriv_top (hw_sm x hx s hs) (List.replicate m none)).differentiableAt
              (by decide)),
          iteratedDeriv_succ]
        have hev : (fun τ ↦ qbPDeriv (List.replicate m none) w x τ) =ᶠ[𝓝 s]
            iteratedDeriv m (w x) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun τ hτ ↦ ihm τ hτ
        exact hev.deriv_eq
    rw [hiter (r + 1) 0 ⟨by linarith, hδ⟩]
    have hev0 : w x =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ g x :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-δ) δ from
        ⟨by linarith, hδ⟩)) fun s hs ↦ hw_bdy x hx s hs
    have hiter0 : iteratedDeriv (r + 1) (w x) 0 = iteratedDeriv (r + 1) (fun _ : ℝ ↦ g x) 0 := by
      simpa only [iteratedDeriv_eq_iteratedFDeriv] using
        congrArg (fun M ↦ M (fun _ ↦ (1 : ℝ))) (hev0.iteratedFDeriv ℝ (r + 1)).eq_of_nhds
    rw [hiter0, iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]
    simp
  induction K with
  | zero =>
    rw [nlCompatPoly_zero, ← (hw_init x hx).1, hw_bdy x hx 0 ⟨by linarith, hδ⟩]
  | succ k ih =>
    dsimp only [nlCompatPoly]
    rw [ih]
    have hcoeff_zero :
        qbPDeriv (List.replicate k none) (nlOp F (nlCompatPoly F u₀ k)) x 0 = 0 := by
      have hPk := contDiffAt_nlCompatPoly hΩ hF hu₀ hmem k 0
      have hPk1 := contDiffAt_nlCompatPoly hΩ hF hu₀ hmem (k + 1) 0
      have hmemk : parJet2 (nlCompatPoly F u₀ k) (x, 0) ∈ Ω_jet := by
        rw [parJet2_nlCompatPoly_at_zero]; exact hmem
      have h1 := sameTimeJet_nlOp hΩ hF hPk hPk1 hmemk
        (sameTimeJet_nlCompatPoly_succ hΩ hF hu₀ hmem k).symm (List.replicate k none) (by simp)
      have h2 := (sameTimeJet_nlCompatPoly_pde hΩ hF hu₀ hmem k
        (List.replicate k none) (by simp)).symm
      have h3 : qbPDeriv (List.replicate k none) (parDeriv1 none (nlCompatPoly F u₀ (k + 1))) x 0 =
          qbPDeriv (List.replicate (k + 1) none) (nlCompatPoly F u₀ (k + 1)) x 0 := by
        have happ : List.replicate (k + 1) (none : Option (Fin n)) =
            List.replicate k none ++ [none] := List.replicate_succ'
        rw [happ, parDeriv_append]; simp [parDeriv_cons, qbPDeriv_nil]
      rw [h1, h2, h3, ← hjet_w (k + 1) (List.replicate (k + 1) none) (by simp), hw_dt_zero k]
    rw [hcoeff_zero, mul_zero, add_zero]

/-- For `K ≥ 1`, all directional derivatives with at most `K - 1` time differentiations, all
total Fréchet derivatives of order `≤ K - 1`, and all pure time derivatives of order `< K` of the
PDE residual `r_K(x, t) = ∂_t P_K(x, t) - nlOp F P_K(x, t)` vanish at `(x₀, 0)`. -/
theorem nlCompatPoly_residual_deriv_zero
    {U_init : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω_jet)
    (hF : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    {K : ℕ} (hK : 1 ≤ K) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U_init)
    (hmem : (x₀, u₀ x₀, gradient u₀ x₀, hessianMatrix u₀ x₀) ∈ Ω_jet) :
    let r_K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun x t ↦ deriv (nlCompatPoly F u₀ K x) t - nlOp F (nlCompatPoly F u₀ K) x t
    (∀ L : List (Option (Fin n)), L.count none ≤ K - 1 → qbPDeriv L r_K x₀ 0 = 0) ∧
    (∀ m ≤ K - 1, iteratedFDeriv ℝ m (uncurry r_K) (x₀, 0) = 0) ∧
    (∀ j < K, iteratedDeriv j (r_K x₀) 0 = 0) := by
  intro r_K
  have hu₀ := hu₀_sm x₀ hx₀
  have hPK0 := contDiffAt_nlCompatPoly hΩ hF hu₀ hmem K 0
  have hmemK : parJet2 (nlCompatPoly F u₀ K) (x₀, 0) ∈ Ω_jet := by
    rw [parJet2_nlCompatPoly_at_zero]; exact hmem
  have hnlK0 := contDiffAt_nlOp_top hΩ hF hPK0 hmemK
  have hdt0 := contDiffAt_parDeriv1_top hPK0 none
  have hev_rK : uncurry r_K =ᶠ[𝓝 (x₀, (0 : ℝ))]
      uncurry (fun x t ↦ parDeriv1 none (nlCompatPoly F u₀ K) x t -
        nlOp F (nlCompatPoly F u₀ K) x t) :=
    ((hPK0.of_le (by simp) : ContDiffAt ℝ (1 : ℕ) _ _).eventually (by simp)).mono fun z hz ↦ by
      simp only [uncurry, r_K, parDeriv1_none_eq_deriv (hz.differentiableAt (by decide))]
  have hrK_cd : ContDiffAt ℝ ∞ (uncurry r_K) (x₀, 0) :=
    (hdt0.sub hnlK0).congr_of_eventuallyEq hev_rK
  have hpde : SameTimeJet (K - 1) (parDeriv1 none (nlCompatPoly F u₀ K))
      (nlOp F (nlCompatPoly F u₀ K)) x₀ := by
    have hK_eq : K = (K - 1) + 1 := by omega
    rw [hK_eq]
    exact sameTimeJet_nlCompatPoly_pde hΩ hF hu₀ hmem (K - 1)
  have hqb : ∀ L : List (Option (Fin n)), L.count none ≤ K - 1 → qbPDeriv L r_K x₀ 0 = 0 := by
    intro L hL
    have hcongr : qbPDeriv L r_K x₀ 0 =
        qbPDeriv L (fun x t ↦ parDeriv1 none (nlCompatPoly F u₀ K) x t -
          nlOp F (nlCompatPoly F u₀ K) x t) x₀ 0 :=
      (parDeriv_congr_eventually hev_rK L).self_of_nhds
    rw [hcongr, parDeriv_sub L (hdt0.of_le (by simp)) (hnlK0.of_le (by simp)), hpde L hL, sub_self]
  have hitF : ∀ m ≤ K - 1, iteratedFDeriv ℝ m (uncurry r_K) (x₀, 0) = 0 := by
    intro m hm
    ext w
    have hw : w = fun k ↦ ∑ d : Option (Fin n), dirCoeff (w k) d • dirVec d := by
      funext k; exact dirVec_sum_decomp (w k)
    rw [hw, ContinuousMultilinearMap.map_sum, zero_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul,
      iteratedFDeriv_dirVec_eq_parDeriv (hrK_cd.of_le (by simp)) σ]
    have hcnt : (List.ofFn σ).count none ≤ K - 1 :=
      (List.count_le_length).trans (by rw [List.length_ofFn]; exact hm)
    rw [hqb (List.ofFn σ) hcnt, mul_zero]
  have hitD : ∀ j < K, iteratedDeriv j (r_K x₀) 0 = 0 := by
    intro j hj
    have hiter_eq : ∀ m : ℕ, ∀ᶠ s in 𝓝 (0 : ℝ),
        qbPDeriv (List.replicate m none) r_K x₀ s = iteratedDeriv m (r_K x₀) s := by
      intro m
      induction m with
      | zero =>
        exact Filter.Eventually.of_forall fun s ↦ by simp [qbPDeriv_nil, iteratedDeriv_zero]
      | succ m ihm =>
        have hcd_m : ∀ᶠ s in 𝓝 (0 : ℝ),
            ContDiffAt ℝ (1 : ℕ) (uncurry (qbPDeriv (List.replicate m none) r_K)) (x₀, s) := by
          have h1' : ContDiffAt ℝ (1 : ℕ) (uncurry (qbPDeriv (List.replicate m none) r_K))
              (x₀, (0 : ℝ)) :=
            (contDiffAt_parDeriv_top hrK_cd (List.replicate m none)).of_le (by simp)
          exact (continuousAt_const.prodMk continuousAt_id).eventually (h1'.eventually (by simp))
        filter_upwards [ihm.eventually_nhds, hcd_m] with s hs_nhds hs_cd
        have hs_ev : (fun τ ↦ qbPDeriv (List.replicate m none) r_K x₀ τ) =ᶠ[𝓝 s]
            iteratedDeriv m (r_K x₀) := hs_nhds
        rw [List.replicate_succ, parDeriv_cons,
          parDeriv1_none_eq_deriv (hs_cd.differentiableAt one_ne_zero), iteratedDeriv_succ,
          hs_ev.deriv_eq]
    rw [← (hiter_eq j).self_of_nhds]
    exact hqb (List.replicate j none) (by simp; omega)
  exact ⟨hqb, hitF, hitD⟩

end FormalCompatibility


end TauCeti.PDE

end
