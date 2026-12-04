module

public import PaperLib.Analysis.FixedPoint.DaftardarJafari
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Ordered

/-!
# Volterra Time-Evolution DJM Convergence and Concrete Sharpness Witnesses

This module specializes the Daftardar–Jafari decomposition
(`PaperLib.Analysis.FixedPoint.DaftardarJafari`) to factored inverse-operator equations
$c = f + \mathcal{J}(A(c)) + \mathcal{J}(B(c))$ and continuous Volterra time-evolution equations on
$C([0, T], E)$, and establishes concrete positive and negative sharpness witnesses on $\mathbb{R}$.

## Main declarations

- `PaperLib.DaftardarJafari.djmInnerNonlinDiff`,
  `PaperLib.DaftardarJafari.djmNonlinTerm_comp_eq`,
  `PaperLib.DaftardarJafari.djmTerm_succ_comp_eq`,
  `PaperLib.DaftardarJafari.djmPartialSumAdd_succ_comp_eq`:
  un-integrated nonlinear increment sequence $\widetilde{G}_m$ and exact inverse-operator
  factorization $c_{m + 1} = \mathcal{J}(A(c_m) + \widetilde{G}_m)$.
- `PaperLib.DaftardarJafari.volterraTimeIntegral`,
  `PaperLib.DaftardarJafari.djmTerm_succ_volterraTimeIntegral_apply`,
  `PaperLib.DaftardarJafari.djmPartialSumAdd_succ_volterraTimeIntegral_apply`,
  `PaperLib.DaftardarJafari.existsUnique_hasSum_volterraTimeIntegral`,
  `PaperLib.DaftardarJafari.norm_djmTerm_volterraTimeIntegral_zero_apply_le`,
  `PaperLib.DaftardarJafari.existsUnique_hasSum_volterraTimeIntegral_linear`: continuous Volterra
  time-integration operator $\mathcal{J}_T$ on $C([0, T], E)$, short-horizon nonlinear contraction,
  and the global $m!$ simplex bound with unconditional convergence on arbitrary $[0, T]$ for causal
  linear Volterra evolution equations.
- `PaperLib.DaftardarJafari.not_additive_quarter_sin`,
  `PaperLib.DaftardarJafari.diverges_djm_of_two_mul`,
  `PaperLib.DaftardarJafari.diverges_djm_of_id`: concrete genuine nonlinear Banach-space witness
  (private) and sharpness counterexamples at $\kappa = 2 > 1$ and $\kappa = 1$ on $\mathbb{R}$.
-/

public section

open Filter Function MeasureTheory Set intervalIntegral
open scoped NNReal Nat Topology Interval

namespace PaperLib.DaftardarJafari

/-! ### 1. Inverse-Operator Factorization and Volterra Time-Evolution Equations -/

section InverseOperatorFactorization

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

/-- The un-integrated nonlinear increment sequence $\widetilde{G}_m \in F$ associated with a
factored equation $c = f + \mathcal{J}(A(c)) + \mathcal{J}(B(c))$, given by
$\widetilde{G}_0 = B(c_0)$ and $\widetilde{G}_{m + 1} = B(\Phi_{m + 1}) - B(\Phi_m)$. -/
def djmInnerNonlinDiff (f : E) (J : F → E) (A B : E → F) : ℕ → F
  | 0 => B (djmTerm f (J ∘ A) (J ∘ B) 0)
  | m + 1 =>
    B (djmPartialSumAdd f (J ∘ A) (J ∘ B) (m + 1)) -
      B (djmPartialSumAdd f (J ∘ A) (J ∘ B) m)

/-- Case-split definitional characterization of `PaperLib.DaftardarJafari.djmInnerNonlinDiff`. -/
theorem djmInnerNonlinDiff_def (f : E) (J : F → E) (A B : E → F) (m : ℕ) :
    djmInnerNonlinDiff f J A B m =
      match m with
      | 0 => B (djmTerm f (J ∘ A) (J ∘ B) 0)
      | k + 1 =>
        B (djmPartialSumAdd f (J ∘ A) (J ∘ B) (k + 1)) -
          B (djmPartialSumAdd f (J ∘ A) (J ∘ B) k) := by
  cases m <;> rfl

/-- Initial un-integrated nonlinear increment $\widetilde{G}_0 = B(f)$. -/
@[simp, grind =]
theorem djmInnerNonlinDiff_zero (f : E) (J : F → E) (A B : E → F) :
    djmInnerNonlinDiff f J A B 0 = B f := by
  rw [djmInnerNonlinDiff, djmTerm_zero]

/-- Higher-order un-integrated nonlinear increment
$\widetilde{G}_{m + 1} = B(\Phi_{m + 1}) - B(\Phi_m)$. -/
@[simp, grind =]
theorem djmInnerNonlinDiff_succ (f : E) (J : F → E) (A B : E → F) (m : ℕ) :
    djmInnerNonlinDiff f J A B (m + 1) =
      B (djmPartialSumAdd f (J ∘ A) (J ∘ B) (m + 1)) -
        B (djmPartialSumAdd f (J ∘ A) (J ∘ B) m) := by
  rfl

/-- When $\mathcal{J} : F \to E$ is additive, $G_m = \mathcal{J}(\widetilde{G}_m)$ for all
$m \ge 0$. -/
theorem djmNonlinTerm_comp_eq {f : E} {J : F → E} (A B : E → F)
    (hJ : ∀ x y : F, J (x + y) = J x + J y) (m : ℕ) :
    djmNonlinTerm f (J ∘ A) (J ∘ B) m = J (djmInnerNonlinDiff f J A B m) := by
  cases m with
  | zero => simp
  | succ k =>
    rw [djmNonlinTerm_succ_eq_sub_djmPartialSumAdd, djmInnerNonlinDiff_succ,
      Function.comp_apply, Function.comp_apply, ← map_sub_of_map_add hJ]

/-- When $\mathcal{J} : F \to E$ is additive, the DJM step factors inside $\mathcal{J}$:
$c_{m + 1} = \mathcal{J}(A(c_m) + \widetilde{G}_m)$ for all $m \ge 0$. -/
theorem djmTerm_succ_comp_eq {f : E} {J : F → E} (A B : E → F)
    (hJ : ∀ x y : F, J (x + y) = J x + J y) (m : ℕ) :
    djmTerm f (J ∘ A) (J ∘ B) (m + 1) =
      J (A (djmTerm f (J ∘ A) (J ∘ B) m) + djmInnerNonlinDiff f J A B m) := by
  rw [djmTerm_succ, djmNonlinTerm_comp_eq A B hJ m, Function.comp_apply, ← hJ]

/-- When both $\mathcal{J} : F \to E$ and $A : E \to F$ are additive,
$\Phi_{n + 1} = f + \mathcal{J}(A(\Phi_n) + B(\Phi_n))$ for all $n \ge 0$. -/
theorem djmPartialSumAdd_succ_comp_eq {f : E} {J : F → E} {A : E → F} (B : E → F)
    (hJ : ∀ x y : F, J (x + y) = J x + J y)
    (hA : ∀ x y : E, A (x + y) = A x + A y) (n : ℕ) :
    djmPartialSumAdd f (J ∘ A) (J ∘ B) (n + 1) =
      f + J (A (djmPartialSumAdd f (J ∘ A) (J ∘ B) n) +
        B (djmPartialSumAdd f (J ∘ A) (J ∘ B) n)) := by
  have hJA : ∀ x y : E, (J ∘ A) (x + y) = (J ∘ A) x + (J ∘ A) y := fun x y ↦ by
    simp only [Function.comp_apply, hA, hJ]
  rw [djmPartialSumAdd_succ_eq hJA n, Function.comp_apply, Function.comp_apply, add_assoc, ← hJ]

end InverseOperatorFactorization

section VolterraEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous Volterra time-integration endomorphism
$(\mathcal{J}_T g)(t) = \int_0^t g(s)\,ds$ on $C([0, T], E)$ for $T \ge 0$. -/
noncomputable def volterraTimeIntegral {T : ℝ} (hT : 0 ≤ T) :
    C(Icc (0 : ℝ) T, E) →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        { toFun := fun t ↦ ∫ s in (0 : ℝ)..t.1, Set.IccExtend hT g s
          continuous_toFun := by
            have hcont : Continuous (Set.IccExtend hT g) :=
              (ContinuousMap.IccExtend hT g).continuous
            have hprim : Continuous fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, Set.IccExtend hT g s :=
              intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0
            exact hprim.comp continuous_subtype_val }
      map_add' := fun g₁ g₂ ↦ by
        ext t
        have h₁ : Continuous (Set.IccExtend hT g₁) := (ContinuousMap.IccExtend hT g₁).continuous
        have h₂ : Continuous (Set.IccExtend hT g₂) := (ContinuousMap.IccExtend hT g₂).continuous
        have hext : Set.IccExtend hT (g₁ + g₂) = Set.IccExtend hT g₁ + Set.IccExtend hT g₂ := by
          ext s; rfl
        change (∫ s in (0 : ℝ)..t.1, Set.IccExtend hT (g₁ + g₂) s) =
          (∫ s in (0 : ℝ)..t.1, Set.IccExtend hT g₁ s) +
            (∫ s in (0 : ℝ)..t.1, Set.IccExtend hT g₂ s)
        rw [hext]
        exact intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
      map_smul' := fun r g ↦ by
        ext t
        have hext : Set.IccExtend hT (r • g) = fun s ↦ r • Set.IccExtend hT g s := by
          ext s; rfl
        change (∫ s in (0 : ℝ)..t.1, Set.IccExtend hT (r • g) s) =
          r • ∫ s in (0 : ℝ)..t.1, Set.IccExtend hT g s
        rw [hext, intervalIntegral.integral_smul] }
    T
    (fun g ↦ by
      refine (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg g))).mpr fun t ↦ ?_
      have hbound : ∀ s ∈ Ι (0 : ℝ) t.1, ‖Set.IccExtend hT g s‖ ≤ ‖g‖ := fun s _ ↦
        ContinuousMap.norm_coe_le_norm g (Set.projIcc 0 T hT s)
      calc ‖∫ s in (0 : ℝ)..t.1, Set.IccExtend hT g s‖
          ≤ ‖g‖ * |t.1 - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ hbound s hs
        _ = t.1 * ‖g‖ := by
            rw [sub_zero, abs_of_nonneg t.2.1, mul_comm]
        _ ≤ T * ‖g‖ := mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg g))

/-- Pointwise evaluation formula for `PaperLib.DaftardarJafari.volterraTimeIntegral`. -/
@[simp, grind =]
theorem volterraTimeIntegral_apply {T : ℝ} (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    volterraTimeIntegral hT g t = ∫ s in (0 : ℝ)..t.1, Set.IccExtend hT g s := by
  rfl

/-- ContinuousMap-level definitional equation for
`PaperLib.DaftardarJafari.volterraTimeIntegral`. -/
theorem volterraTimeIntegral_def {T : ℝ} (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T, E)) :
    ⇑(volterraTimeIntegral hT g) = fun t : Icc (0 : ℝ) T ↦
      ∫ s in (0 : ℝ)..t.1, Set.IccExtend hT g s := by
  rfl

/-- Rewriting `volterraTimeIntegral` against any ambient curve `g_ext : ℝ → E` extending `g` off
`[0, T]`. -/
theorem volterraTimeIntegral_apply_eq_integral {T : ℝ} (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T, E)) {g_ext : ℝ → E}
    (hg : ∀ s (hs : s ∈ Icc (0 : ℝ) T), g_ext s = g ⟨s, hs⟩)
    (t : Icc (0 : ℝ) T) :
    volterraTimeIntegral hT g t = ∫ s in (0 : ℝ)..t.1, g_ext s := by
  rw [volterraTimeIntegral_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_mem : s ∈ Icc (0 : ℝ) T := by
    rw [uIcc_of_le t.2.1] at hs
    exact ⟨hs.1, hs.2.trans t.2.2⟩
  rw [Set.IccExtend_of_mem hT g hs_mem, hg s hs_mem]

/-- Vanishing of the Volterra time integral at $t = 0$. -/
@[grind =]
theorem volterraTimeIntegral_apply_zero {T : ℝ} (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T, E)) :
    volterraTimeIntegral hT g ⟨0, left_mem_Icc.mpr hT⟩ = 0 := by
  simp [volterraTimeIntegral_apply]

/-- Pointwise norm estimate $\|(\mathcal{J}_T g)(t)\| \le t \|g\|_{C([0, T], E)}$. -/
theorem norm_volterraTimeIntegral_apply_le {T : ℝ} (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    ‖volterraTimeIntegral hT g t‖ ≤ t.1 * ‖g‖ := by
  rw [volterraTimeIntegral_apply]
  calc ‖∫ s in (0 : ℝ)..t.1, Set.IccExtend hT g s‖
      ≤ ‖g‖ * |t.1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
          ContinuousMap.norm_coe_le_norm g (Set.projIcc 0 T hT s)
    _ = t.1 * ‖g‖ := by rw [sub_zero, abs_of_nonneg t.2.1, mul_comm]

/-- Operator-norm bound $\|\mathcal{J}_T\|_{\mathcal{L}(C([0, T], E))} \le T$. -/
theorem opNorm_volterraTimeIntegral_le {T : ℝ} (hT : 0 ≤ T) :
    ‖volterraTimeIntegral (E := E) hT‖ ≤ T :=
  LinearMap.mkContinuous_norm_le _ hT _

/-- **Pointwise DJM Volterra time-integration recursion:**
$c_{m + 1}(t) = \int_0^t \bigl(A(c_m)(s) + \widetilde{G}_m(s)\bigr)\,ds$ for all $m \ge 0$ and
$t \in [0, T]$. -/
theorem djmTerm_succ_volterraTimeIntegral_apply {T : ℝ} (hT : 0 ≤ T)
    (cIn : E) (A B : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E))
    (m : ℕ) (t : Icc (0 : ℝ) T) :
    let f := ContinuousMap.const (Icc (0 : ℝ) T) cIn
    let J := volterraTimeIntegral (E := E) hT
    djmTerm f (J ∘ A) (J ∘ B) (m + 1) t =
      ∫ s in (0 : ℝ)..t.1,
        Set.IccExtend hT
          (A (djmTerm f (J ∘ A) (J ∘ B) m) + djmInnerNonlinDiff f J A B m) s := by
  intro f J
  rw [djmTerm_succ_comp_eq A B J.map_add m, volterraTimeIntegral_apply]

/-- Initial-value preservation $\Phi_n(0) = c^{\mathrm{in}}$ for all $n \ge 0$ in the Volterra DJM
sequence. -/
theorem djmPartialSumAdd_volterraTimeIntegral_apply_zero {T : ℝ} (hT : 0 ≤ T)
    (cIn : E) (A B : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)) (n : ℕ) :
    let f := ContinuousMap.const (Icc (0 : ℝ) T) cIn
    let J := volterraTimeIntegral (E := E) hT
    djmPartialSumAdd f (J ∘ A) (J ∘ B) n ⟨0, left_mem_Icc.mpr hT⟩ = cIn := by
  intro f J
  induction n with
  | zero => simp [f]
  | succ k ih =>
    rw [djmPartialSumAdd_succ, ContinuousMap.add_apply, ih,
      djmTerm_succ_comp_eq A B J.map_add k, volterraTimeIntegral_apply_zero, add_zero]

/-- **Volterra–Picard integral recursion for DJM partial sums** when $A$ is additive:
$\Phi_{n + 1}(t) = c^{\mathrm{in}} + \int_0^t \bigl(A(\Phi_n)(s) + B(\Phi_n)(s)\bigr)\,ds$. -/
theorem djmPartialSumAdd_succ_volterraTimeIntegral_apply {T : ℝ} (hT : 0 ≤ T)
    (cIn : E) {A : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)}
    (B : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E))
    (hA : ∀ u v, A (u + v) = A u + A v)
    (n : ℕ) (t : Icc (0 : ℝ) T) :
    let f := ContinuousMap.const (Icc (0 : ℝ) T) cIn
    let J := volterraTimeIntegral (E := E) hT
    djmPartialSumAdd f (J ∘ A) (J ∘ B) (n + 1) t =
      cIn + ∫ s in (0 : ℝ)..t.1,
        Set.IccExtend hT
          (A (djmPartialSumAdd f (J ∘ A) (J ∘ B) n) +
            B (djmPartialSumAdd f (J ∘ A) (J ∘ B) n)) s := by
  intro f J
  rw [djmPartialSumAdd_succ_comp_eq B J.map_add hA n, ContinuousMap.add_apply,
    ContinuousMap.const_apply, volterraTimeIntegral_apply]

/-- **Short-horizon nonlinear Volterra contraction via DJM.** When $E$ is complete, $A$ is additive
and $K_A$-Lipschitz, $B$ is $K_B$-Lipschitz, and $T (K_A + K_B) < 1$, the DJM series on
$C([0, T], E)$ converges unconditionally (hence uniformly on $[0, T]$) to the unique continuous
solution of $c^*(t) = c^{\mathrm{in}} + \int_0^t (A(c^*)(s) + B(c^*)(s))\,ds$. -/
theorem existsUnique_hasSum_volterraTimeIntegral [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) (cIn : E)
    {A B : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)} {K_A K_B : ℝ≥0}
    (hA_add : ∀ u v, A (u + v) = A u + A v)
    (hA_lip : LipschitzWith K_A A) (hB_lip : LipschitzWith K_B B)
    (hsmall : T * ((K_A : ℝ) + (K_B : ℝ)) < 1) :
    let f := ContinuousMap.const (Icc (0 : ℝ) T) cIn
    let J := volterraTimeIntegral (E := E) hT
    ∃ cStar : C(Icc (0 : ℝ) T, E),
      (∀ t : Icc (0 : ℝ) T,
        cStar t = cIn + ∫ s in (0 : ℝ)..t.1, Set.IccExtend hT (A cStar + B cStar) s) ∧
      (∀ u : C(Icc (0 : ℝ) T, E),
        (∀ t : Icc (0 : ℝ) T,
          u t = cIn + ∫ s in (0 : ℝ)..t.1, Set.IccExtend hT (A u + B u) s) → u = cStar) ∧
      HasSum (djmTerm f (J ∘ A) (J ∘ B)) cStar ∧
      ∀ n : ℕ, ‖djmPartialSumAdd f (J ∘ A) (J ∘ B) n - cStar‖ ≤
        (T * ((K_A : ℝ) + (K_B : ℝ))) ^ n / (1 - T * ((K_A : ℝ) + (K_B : ℝ))) *
          ‖J (A f + B f)‖ := by
  intro f J
  let κ : ℝ≥0 := Real.toNNReal T * (K_A + K_B)
  have hκ_coe : (κ : ℝ) = T * ((K_A : ℝ) + (K_B : ℝ)) := by
    simp [κ, Real.coe_toNNReal T hT]
  have hκ_lt : κ < 1 := by
    exact_mod_cast hκ_coe.trans_lt hsmall
  have hJA_add : ∀ u v, (J ∘ A) (u + v) = (J ∘ A) u + (J ∘ A) v := fun u v ↦ by
    simp only [Function.comp_apply, hA_add, map_add]
  have hcontr : ContractingWith κ (fun u ↦ f + (J ∘ A) u + (J ∘ B) u) := by
    refine ⟨hκ_lt, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    have hdiff : (f + (J ∘ A) u + (J ∘ B) u) - (f + (J ∘ A) v + (J ∘ B) v) =
        J ((A u - A v) + (B u - B v)) := by
      simp only [Function.comp_apply, map_add, map_sub]
      abel
    calc dist (f + (J ∘ A) u + (J ∘ B) u) (f + (J ∘ A) v + (J ∘ B) v)
        = ‖J ((A u - A v) + (B u - B v))‖ := by rw [dist_eq_norm, hdiff]
      _ ≤ ‖J‖ * ‖(A u - A v) + (B u - B v)‖ := J.le_opNorm _
      _ ≤ T * (‖A u - A v‖ + ‖B u - B v‖) := by
          refine mul_le_mul (opNorm_volterraTimeIntegral_le hT) (norm_add_le _ _)
            (norm_nonneg _) hT
      _ ≤ T * ((K_A : ℝ) * dist u v + (K_B : ℝ) * dist u v) := by
          gcongr
          · rw [← dist_eq_norm]; exact hA_lip.dist_le_mul u v
          · rw [← dist_eq_norm]; exact hB_lip.dist_le_mul u v
      _ = (κ : ℝ) * dist u v := by rw [hκ_coe]; ring
  obtain ⟨cStar, hfix, huniq, _, hsum, _, herr⟩ :=
    existsUnique_hasSum_djmTerm_of_contractingWith hJA_add hcontr
  have hpt_iff : ∀ u : C(Icc (0 : ℝ) T, E),
      (∀ t : Icc (0 : ℝ) T,
        u t = cIn + ∫ s in (0 : ℝ)..t.1, Set.IccExtend hT (A u + B u) s) ↔
      u = f + (J ∘ A) u + (J ∘ B) u := by
    intro u
    rw [ContinuousMap.ext_iff]
    refine forall_congr' fun t ↦ ?_
    simp only [Function.comp_apply, ContinuousMap.add_apply, ContinuousMap.const_apply, f, J,
      ← map_add (volterraTimeIntegral hT) (A u) (B u), add_assoc, volterraTimeIntegral_apply]
  refine ⟨cStar, (hpt_iff cStar).mpr hfix, fun u hu ↦ huniq u ((hpt_iff u).mp hu), hsum,
    fun n ↦ ?_⟩
  have hinit : ‖(J ∘ A) f + (J ∘ B) f‖ = ‖J (A f + B f)‖ := by
    rw [Function.comp_apply, Function.comp_apply, ← map_add]
  simpa only [djmPartialSumAdd_eq_djmPartialSum_succ, hκ_coe, hinit] using herr n

private lemma norm_iterate_volterraTimeIntegral_apply_le
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {A : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)}
    (hA : ∀ (u : C(Icc (0 : ℝ) T, E)) (s : Icc (0 : ℝ) T) (C : ℝ),
      (∀ τ : Icc (0 : ℝ) T, τ.1 ≤ s.1 → ‖u τ‖ ≤ C) → ‖A u s‖ ≤ M * C)
    (u₀ : C(Icc (0 : ℝ) T, E)) (m : ℕ) (t : Icc (0 : ℝ) T) :
    ‖((volterraTimeIntegral (E := E) hT ∘ A)^[m] u₀) t‖ ≤ ‖u₀‖ * (M * t.1) ^ m / m ! := by
  let J := volterraTimeIntegral (E := E) hT
  induction m generalizing t with
  | zero =>
    simpa using ContinuousMap.norm_coe_le_norm u₀ t
  | succ k ih =>
    rw [iterate_succ_apply', Function.comp_apply, volterraTimeIntegral_apply]
    set B_k : ℝ := ‖u₀‖ * M ^ (k + 1) / (k ! : ℝ)
    have hB_nonneg : 0 ≤ B_k := by positivity
    have hstep : ∀ s ∈ Ι (0 : ℝ) t.1,
        ‖Set.IccExtend hT (A ((J ∘ A)^[k] u₀)) s‖ ≤ B_k * |s - 0| ^ k := by
      intro s hs
      have hs0t : s ∈ Icc (0 : ℝ) t.1 := by
        simpa [uIcc_of_le t.2.1] using uIoc_subset_uIcc hs
      have hs0T : s ∈ Icc (0 : ℝ) T := ⟨hs0t.1, hs0t.2.trans t.2.2⟩
      let s' : Icc (0 : ℝ) T := ⟨s, hs0T⟩
      rw [Set.IccExtend_of_mem hT _ hs0T]
      have hprefix : ∀ τ : Icc (0 : ℝ) T, τ.1 ≤ s'.1 →
          ‖((J ∘ A)^[k] u₀) τ‖ ≤ ‖u₀‖ * (M * s) ^ k / k ! := by
        intro τ hτ
        refine (ih τ).trans ?_
        have hMτ : 0 ≤ M * τ.1 := mul_nonneg hM τ.2.1
        gcongr
      calc ‖A ((J ∘ A)^[k] u₀) s'‖
          ≤ M * (‖u₀‖ * (M * s) ^ k / k !) := hA _ s' _ hprefix
        _ = B_k * |s - 0| ^ k := by
            rw [sub_zero, abs_of_nonneg hs0t.1]
            simp only [B_k, mul_pow, pow_succ']
            ring
    have hcont_int : IntervalIntegrable (fun s : ℝ ↦ B_k * |s - 0| ^ k) volume 0 t.1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ B_k * |s - 0| ^ k).intervalIntegrable _ _
    refine (norm_integral_le_abs_of_norm_le
      (ae_restrict_of_forall_mem measurableSet_uIoc hstep) hcont_int).trans_eq ?_
    have hint : |∫ s in (0 : ℝ)..t.1, |s - 0| ^ k| = t.1 ^ (k + 1) / (k + 1) := by
      rw [abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc, sub_zero,
        abs_of_nonneg t.2.1, abs_of_nonneg (div_nonneg (pow_nonneg t.2.1 _) (by positivity))]
    rw [intervalIntegral.integral_const_mul, abs_mul, hint, abs_of_nonneg hB_nonneg,
      Nat.factorial_succ]
    simp only [B_k, mul_pow]
    push_cast
    field_simp

/-- **Global $m!$ simplex bound for causal linear Volterra DJM terms.** If $B = 0$ and $A$
satisfies the causal prefix bound ($\|u(\tau)\| \le C$ on $[0, s] \implies \|A(u)(s)\| \le M C$
with $M \ge 0$), then $\|c_m(t)\| \le \|c^{\mathrm{in}}\| (M t)^m / m!$ for all $m \ge 0$ and
$t \in [0, T]$. -/
theorem norm_djmTerm_volterraTimeIntegral_zero_apply_le
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {A : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)}
    (hA : ∀ (u : C(Icc (0 : ℝ) T, E)) (s : Icc (0 : ℝ) T) (C : ℝ),
      (∀ τ : Icc (0 : ℝ) T, τ.1 ≤ s.1 → ‖u τ‖ ≤ C) → ‖A u s‖ ≤ M * C)
    (cIn : E) (m : ℕ) (t : Icc (0 : ℝ) T) :
    let f := ContinuousMap.const (Icc (0 : ℝ) T) cIn
    let J := volterraTimeIntegral (E := E) hT
    ‖djmTerm f (J ∘ A) 0 m t‖ ≤ ‖cIn‖ * (M * t.1) ^ m / m ! := by
  intro f J
  rw [djmTerm_zero_right]
  have hf_norm : ‖f‖ ≤ ‖cIn‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg cIn)).mpr fun _ ↦ le_rfl
  refine (norm_iterate_volterraTimeIntegral_apply_le hT hM hA f m t).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hf_norm (pow_nonneg (mul_nonneg hM t.2.1) m))
    (Nat.cast_nonneg _)

/-- Supremum-norm $m!$ simplex bound $\|c_m\|_{C([0, T], E)} \le \|c^{\mathrm{in}}\| (M T)^m / m!$
for causal linear Volterra DJM terms. -/
theorem norm_djmTerm_volterraTimeIntegral_zero_le
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {A : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)}
    (hA : ∀ (u : C(Icc (0 : ℝ) T, E)) (s : Icc (0 : ℝ) T) (C : ℝ),
      (∀ τ : Icc (0 : ℝ) T, τ.1 ≤ s.1 → ‖u τ‖ ≤ C) → ‖A u s‖ ≤ M * C)
    (cIn : E) (m : ℕ) :
    let f := ContinuousMap.const (Icc (0 : ℝ) T) cIn
    let J := volterraTimeIntegral (E := E) hT
    ‖djmTerm f (J ∘ A) 0 m‖ ≤ ‖cIn‖ * (M * T) ^ m / m ! := by
  intro f J
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  refine (norm_djmTerm_volterraTimeIntegral_zero_apply_le hT hM hA cIn m t).trans ?_
  have hMt : 0 ≤ M * t.1 := mul_nonneg hM t.2.1
  have htT : t.1 ≤ T := t.2.2
  gcongr

/-- **Unconditional global Volterra DJM convergence on arbitrary $[0, T]$.** When $E$ is complete
and $A$ is additive and causally $M$-bounded ($M \ge 0$), for any horizon $T \ge 0$ (without
smallness assumptions on $M T$), the linear DJM series $(c_m)_{m \ge 0}$ is norm-summable and
unconditionally summable in $C([0, T], E)$ to the unique continuous solution $c^*$ of
$c^*(t) = c^{\mathrm{in}} + \int_0^t A(c^*)(s)\,ds$, with
$\|c^*(t)\| \le \|c^{\mathrm{in}}\| e^{M t}$. -/
theorem existsUnique_hasSum_volterraTimeIntegral_linear [CompleteSpace E]
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (cIn : E)
    {A : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)}
    (hA_add : ∀ u v, A (u + v) = A u + A v)
    (hA : ∀ (u : C(Icc (0 : ℝ) T, E)) (s : Icc (0 : ℝ) T) (C : ℝ),
      (∀ τ : Icc (0 : ℝ) T, τ.1 ≤ s.1 → ‖u τ‖ ≤ C) → ‖A u s‖ ≤ M * C) :
    let f := ContinuousMap.const (Icc (0 : ℝ) T) cIn
    let J := volterraTimeIntegral (E := E) hT
    Summable (fun m ↦ ‖djmTerm f (J ∘ A) 0 m‖) ∧
    ∃ cStar : C(Icc (0 : ℝ) T, E),
      (∀ t : Icc (0 : ℝ) T,
        cStar t = cIn + ∫ s in (0 : ℝ)..t.1, Set.IccExtend hT (A cStar) s) ∧
      (∀ u : C(Icc (0 : ℝ) T, E),
        (∀ t : Icc (0 : ℝ) T,
          u t = cIn + ∫ s in (0 : ℝ)..t.1, Set.IccExtend hT (A u) s) → u = cStar) ∧
      HasSum (djmTerm f (J ∘ A) 0) cStar ∧
      ∀ t : Icc (0 : ℝ) T, ‖cStar t‖ ≤ ‖cIn‖ * Real.exp (M * t.1) := by
  intro f J
  have hA_lip : LipschitzWith ⟨M, hM⟩ A := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub_of_map_add hA_add]
    refine (ContinuousMap.norm_le _ (mul_nonneg hM (norm_nonneg (u - v)))).mpr fun s ↦ ?_
    exact hA (u - v) s ‖u - v‖ fun τ _ ↦ ContinuousMap.norm_coe_le_norm (u - v) τ
  have hJA_add : ∀ u v, (J ∘ A) (u + v) = (J ∘ A) u + (J ∘ A) v := fun u v ↦ by
    simp only [Function.comp_apply, hA_add, map_add]
  have hJA_cont : Continuous (J ∘ A) := J.continuous.comp hA_lip.continuous
  have hsum_norm : Summable (fun m ↦ ‖djmTerm f (J ∘ A) 0 m‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (norm_djmTerm_volterraTimeIntegral_zero_le hT hM hA cIn) ?_
    exact ((Real.summable_pow_div_factorial (M * T)).mul_left ‖cIn‖).congr
      fun _ ↦ (mul_div_assoc _ _ _).symm
  have hsum : Summable (djmTerm f (J ∘ A) 0) := hsum_norm.of_norm
  let cStar : C(Icc (0 : ℝ) T, E) := ∑' m, djmTerm f (J ∘ A) 0 m
  have hHasSum : HasSum (djmTerm f (J ∘ A) 0) cStar := hsum.hasSum
  have hfix_op :
      cStar = f + (J ∘ A) cStar + (0 : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)) cStar :=
    eq_add_of_hasSum_djmTerm hJA_add hJA_cont continuous_const hHasSum
  have hpt_iff : ∀ u : C(Icc (0 : ℝ) T, E),
      (∀ t : Icc (0 : ℝ) T,
        u t = cIn + ∫ s in (0 : ℝ)..t.1, Set.IccExtend hT (A u) s) ↔
      u = f + (J ∘ A) u := by
    intro u
    rw [ContinuousMap.ext_iff]
    refine forall_congr' fun t ↦ ?_
    simp only [Function.comp_apply, ContinuousMap.add_apply, ContinuousMap.const_apply, f, J,
      volterraTimeIntegral_apply]
  have hcStar_eq : cStar = f + (J ∘ A) cStar := by simpa using hfix_op
  have huniq : ∀ u : C(Icc (0 : ℝ) T, E), u = f + (J ∘ A) u → u = cStar := by
    intro u hu
    have hd_fix : u - cStar = (J ∘ A) (u - cStar) := by
      have hsub : (J ∘ A) (u - cStar) = (J ∘ A) u - (J ∘ A) cStar :=
        map_sub_of_map_add hJA_add u cStar
      rw [hsub]
      calc u - cStar = (f + (J ∘ A) u) - (f + (J ∘ A) cStar) := by rw [← hu, ← hcStar_eq]
        _ = (J ∘ A) u - (J ∘ A) cStar := by abel
    have hd_iter : ∀ m : ℕ, u - cStar = (J ∘ A)^[m] (u - cStar) := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', ← ih, ← hd_fix]
    have hd_bound : ∀ m : ℕ, ‖u - cStar‖ ≤ ‖u - cStar‖ * (M * T) ^ m / m ! := by
      intro m
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
      nth_rw 1 [hd_iter m]
      refine (norm_iterate_volterraTimeIntegral_apply_le hT hM hA (u - cStar) m t).trans ?_
      have hMt : 0 ≤ M * t.1 := mul_nonneg hM t.2.1
      have htT : t.1 ≤ T := t.2.2
      gcongr
    have hzero_lim : Tendsto (fun m : ℕ ↦ ‖u - cStar‖ * (M * T) ^ m / m !) atTop (𝓝 0) := by
      have hs := ((Real.summable_pow_div_factorial (M * T)).mul_left ‖u - cStar‖).congr
        fun _ ↦ (mul_div_assoc _ _ _).symm
      exact hs.tendsto_atTop_zero
    have hle0 : ‖u - cStar‖ ≤ 0 :=
      ge_of_tendsto hzero_lim (Eventually.of_forall hd_bound)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
  have hexp_bound : ∀ t : Icc (0 : ℝ) T, ‖cStar t‖ ≤ ‖cIn‖ * Real.exp (M * t.1) := by
    intro t
    let heval : C(Icc (0 : ℝ) T, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ t
    have hHasSum_t : HasSum (fun m ↦ djmTerm f (J ∘ A) 0 m t) (cStar t) :=
      heval.hasSum hHasSum
    have hsum_t_norm : Summable (fun m ↦ ‖djmTerm f (J ∘ A) 0 m t‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ norm_djmTerm_volterraTimeIntegral_zero_apply_le hT hM hA cIn m t)
        (((Real.summable_pow_div_factorial (M * t.1)).mul_left ‖cIn‖).congr
          fun _ ↦ (mul_div_assoc _ _ _).symm)
    have hexp_sum : HasSum (fun m : ℕ ↦ ‖cIn‖ * ((M * t.1) ^ m / m !))
        (‖cIn‖ * Real.exp (M * t.1)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (M * t.1)).mul_left ‖cIn‖
    calc ‖cStar t‖
        = ‖∑' m, djmTerm f (J ∘ A) 0 m t‖ := by rw [hHasSum_t.tsum_eq]
      _ ≤ ∑' m, ‖djmTerm f (J ∘ A) 0 m t‖ := norm_tsum_le_tsum_norm hsum_t_norm
      _ ≤ ∑' m : ℕ, ‖cIn‖ * ((M * t.1) ^ m / m !) := by
          refine Summable.tsum_le_tsum (fun m ↦ ?_) hsum_t_norm hexp_sum.summable
          simpa only [mul_div_assoc] using
            norm_djmTerm_volterraTimeIntegral_zero_apply_le hT hM hA cIn m t
      _ = ‖cIn‖ * Real.exp (M * t.1) := hexp_sum.tsum_eq
  exact ⟨hsum_norm, cStar, (hpt_iff cStar).mpr hcStar_eq,
    fun u hu ↦ huniq u ((hpt_iff u).mp hu), hHasSum, hexp_bound⟩

end VolterraEvolution

/-! ### 2. Concrete Nonlinear Contraction Witness and Divergence Counterexamples -/

section Witnesses

/-- The map $N(u) = \frac{1}{4}\sin u$ on $\mathbb{R}$ is genuinely nonlinear (not additive). -/
theorem not_additive_quarter_sin :
    ¬ ∀ x y : ℝ, (1 / 4 : ℝ) * Real.sin (x + y) =
      (1 / 4 : ℝ) * Real.sin x + (1 / 4 : ℝ) * Real.sin y := by
  intro h
  have hpi := h (Real.pi / 2) (Real.pi / 2)
  rw [add_halves, Real.sin_pi, Real.sin_pi_div_two] at hpi
  norm_num at hpi

/-- **Concrete genuine nonlinear Banach-space witness on $\mathbb{R}$.** For $f = 1$,
$L(u) = \frac{1}{4} u$, and $N(u) = \frac{1}{4}\sin u$, $N$ is genuinely nonlinear, $c_1 > 0$,
and the DJM series converges unconditionally and exponentially to the unique fixed point
$c^* = 1 + \frac{1}{4} c^* + \frac{1}{4}\sin c^*$. -/
private theorem existsUnique_hasSum_nonlinear_sin_witness :
    let L : ℝ → ℝ := fun u ↦ (1 / 4 : ℝ) * u
    let N : ℝ → ℝ := fun u ↦ (1 / 4 : ℝ) * Real.sin u
    (¬ ∀ x y : ℝ, N (x + y) = N x + N y) ∧
    0 < djmTerm (1 : ℝ) L N 1 ∧
    ∃ cStar : ℝ,
      cStar = 1 + L cStar + N cStar ∧
      (∀ u : ℝ, u = 1 + L u + N u → u = cStar) ∧
      Tendsto (djmPartialSum (1 : ℝ) L N) atTop (𝓝 cStar) ∧
      HasSum (djmTerm (1 : ℝ) L N) cStar ∧
      Tendsto (djmTerm (1 : ℝ) L N) atTop (𝓝 0) ∧
      ∀ n : ℕ, |djmPartialSum (1 : ℝ) L N (n + 1) - cStar| ≤
        (1 + Real.sin 1) / (2 : ℝ) ^ (n + 1) := by
  intro L N
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hc1_pos : 0 < djmTerm (1 : ℝ) L N 1 := by
    rw [djmTerm_one]
    dsimp [L, N]
    linarith
  let L_clm : ℝ →L[ℝ] ℝ := (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hL_eq : (L_clm : ℝ → ℝ) = L := by
    ext u; simp [L_clm, L]
  have hL_norm : ‖L_clm‖ = (1 / 4 : ℝ) := by
    rw [norm_smul, ContinuousLinearMap.norm_id, Real.norm_eq_abs]
    norm_num
  have hN_lip : LipschitzWith (1 / 4 : ℝ≥0) N := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    dsimp [N]
    rw [dist_eq_norm, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), ← Real.dist_eq]
    have hsin_le := Real.lipschitzWith_sin.dist_le_mul u v
    push_cast at hsin_le ⊢
    linarith
  have hκ : ‖L_clm‖ + ((1 / 4 : ℝ≥0) : ℝ) < 1 := by
    rw [hL_norm]; push_cast; norm_num
  obtain ⟨cStar, hfix, huniq, hS, hsum, hzero, herr⟩ :=
    existsUnique_hasSum_djmTerm_of_opNorm_add_lipschitz_lt_one (1 : ℝ) L_clm hN_lip hκ
  rw [hL_eq] at hfix huniq hS hsum hzero herr
  refine ⟨not_additive_quarter_sin, hc1_pos, cStar, hfix, huniq, hS, hsum, hzero, fun n ↦ ?_⟩
  have herr_n := herr n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hL_norm] at herr_n
  push_cast at herr_n
  have hval : |L 1 + N 1| = (1 + Real.sin 1) / 4 := by
    dsimp [L, N]
    rw [abs_of_pos (by linarith)]
    ring
  refine herr_n.trans_eq ?_
  rw [hval]
  have h12 : (1 / 4 : ℝ) + 1 / 4 = 1 / 2 := by norm_num
  have hsub2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12, hsub2, one_div_pow, pow_succ]
  field_simp
  ring

/-- **Sharpness counterexample at $\kappa = 2 > 1$.** For $f = 1$, $L(u) = 2 u$, and $N = 0$ on
$\mathbb{R}$, the unique algebraic fixed point $c^* = -1$ exists, yet $c_m = 2^m$, $S_k = 2^k - 1$,
$c_m \not\to 0$, $(c_m)$ is not summable, and $S_k \to +\infty$. -/
theorem diverges_djm_of_two_mul :
    let L : ℝ → ℝ := fun u ↦ 2 * u
    (∃! cStar : ℝ, cStar = 1 + L cStar) ∧
    (∀ m : ℕ, djmTerm (1 : ℝ) L 0 m = (2 : ℝ) ^ m) ∧
    (∀ k : ℕ, djmPartialSum (1 : ℝ) L 0 k = (2 : ℝ) ^ k - 1) ∧
    ¬ Tendsto (djmTerm (1 : ℝ) L 0) atTop (𝓝 0) ∧
    ¬ Summable (djmTerm (1 : ℝ) L 0) ∧
    Tendsto (djmPartialSum (1 : ℝ) L 0) atTop atTop ∧
    ¬ ∃ c : ℝ, Tendsto (djmPartialSum (1 : ℝ) L 0) atTop (𝓝 c) := by
  intro L
  have huniq : ∃! cStar : ℝ, cStar = 1 + L cStar :=
    ⟨-1, by dsimp [L]; ring, fun u hu ↦ by dsimp [L] at hu; linarith⟩
  have hterm : ∀ m : ℕ, djmTerm (1 : ℝ) L 0 m = (2 : ℝ) ^ m := by
    intro m
    rw [djmTerm_zero_right]
    induction m with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', ih]
      dsimp [L]
      ring
  have hpart : ∀ k : ℕ, djmPartialSum (1 : ℝ) L 0 k = (2 : ℝ) ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [djmPartialSum_succ, ih, hterm n]
      ring
  have hnot_zero : ¬ Tendsto (djmTerm (1 : ℝ) L 0) atTop (𝓝 0) := by
    intro h0
    have hge1 : ∀ m : ℕ, (1 : ℝ) ≤ djmTerm (1 : ℝ) L 0 m := by
      intro m
      rw [hterm m]
      exact one_le_pow₀ (by norm_num)
    have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto' h0 hge1
    norm_num at hle0
  have hnot_sum : ¬ Summable (djmTerm (1 : ℝ) L 0) :=
    fun hs ↦ hnot_zero hs.tendsto_atTop_zero
  have hatTop : Tendsto (djmPartialSum (1 : ℝ) L 0) atTop atTop := by
    have heq : djmPartialSum (1 : ℝ) L 0 = fun k : ℕ ↦ (2 : ℝ) ^ k + (-1) :=
      funext fun k ↦ by rw [hpart k]; ring
    rw [heq]
    exact tendsto_atTop_add_const_right atTop (-1) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hnot_conv : ¬ ∃ c : ℝ, Tendsto (djmPartialSum (1 : ℝ) L 0) atTop (𝓝 c) := by
    rintro ⟨c, hc⟩
    exact not_tendsto_nhds_of_tendsto_atTop hatTop c hc
  exact ⟨huniq, hterm, hpart, hnot_zero, hnot_sum, hatTop, hnot_conv⟩

/-- **Borderline sharpness counterexample at $\kappa = 1$.** For $f = 1$, $L(u) = u$, and $N = 0$
on $\mathbb{R}$, no solution to $c = 1 + c$ exists, $c_m = 1$, $S_k = k$, and $S_k \to +\infty$. -/
theorem diverges_djm_of_id :
    (¬ ∃ c : ℝ, c = 1 + c) ∧
    (∀ m : ℕ, djmTerm (1 : ℝ) id 0 m = 1) ∧
    (∀ k : ℕ, djmPartialSum (1 : ℝ) id 0 k = (k : ℝ)) ∧
    ¬ Tendsto (djmTerm (1 : ℝ) id 0) atTop (𝓝 0) ∧
    Tendsto (djmPartialSum (1 : ℝ) id 0) atTop atTop ∧
    ¬ ∃ c : ℝ, Tendsto (djmPartialSum (1 : ℝ) id 0) atTop (𝓝 c) := by
  have hno_sol : ¬ ∃ c : ℝ, c = 1 + c := by
    rintro ⟨c, hc⟩; linarith
  have hterm : ∀ m : ℕ, djmTerm (1 : ℝ) id 0 m = 1 := by
    intro m
    rw [djmTerm_zero_right, Function.iterate_id, id_eq]
  have hpart : ∀ k : ℕ, djmPartialSum (1 : ℝ) id 0 k = (k : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [djmPartialSum_succ, ih, hterm n]
      push_cast
      ring
  have hnot_zero : ¬ Tendsto (djmTerm (1 : ℝ) id 0) atTop (𝓝 0) := by
    rw [funext hterm]
    intro h0
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    norm_num at h10
  have hatTop : Tendsto (djmPartialSum (1 : ℝ) id 0) atTop atTop := by
    rw [funext hpart]
    exact tendsto_natCast_atTop_atTop
  have hnot_conv : ¬ ∃ c : ℝ, Tendsto (djmPartialSum (1 : ℝ) id 0) atTop (𝓝 c) := by
    rintro ⟨c, hc⟩
    exact not_tendsto_nhds_of_tendsto_atTop hatTop c hc
  exact ⟨hno_sol, hterm, hpart, hnot_zero, hatTop, hnot_conv⟩

end Witnesses

end PaperLib.DaftardarJafari
