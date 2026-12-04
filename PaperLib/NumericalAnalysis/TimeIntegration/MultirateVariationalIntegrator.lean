module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Multirate Discrete Variational Integrators and Lagrange–d'Alembert Mechanics

Discrete multirate variational mechanics on real normed spaces `E_s` (slow variables) and `E_f`
(fast variables) with macro step count `n_s` and macro-to-micro step ratio `p > 0`:
1. Fast substep trajectory restriction `fastSlice` on `Fin (n_s * p + 1) → E_f`, encoding
   inter-macro-step continuity `q_k^{f,p} = q_{k+1}^{f,0}`, together with algebraic API lemmas.
2. Multirate discrete action sum `multirateActionSum`, discrete virtual work
   `multirateVirtualWork`, and fixed-endpoint variations `IsMultirateFixedEndpointVariation`.
3. Forced discrete multirate Euler–Lagrange equations `IsMultirateForcedEulerLagrange` (interior
   slow nodes, macro-boundary fast nodes, and interior micro nodes), exact first variation
   `hasDerivAt_multirateActionSum`, and the discrete multirate Lagrange–d'Alembert principle
   `isStationary_multirateLagrangeDAlembert_iff`.
4. Discrete multirate Legendre transforms (`multirateMomentumSMinus`, `multirateMomentumSPlus`,
   `multirateMomentumFZeroMinus`, `multirateMomentumFLastPlus`) and momentum matching
   `isMultirateForcedEulerLagrange_iff_momentum_matching`.
5. Discrete forced Noether's theorem (`multirate_forced_noether_step`,
   `multirate_forced_noether_telescoping`, and `multirate_forced_noether_conservation`).
6. Non-vacuity and sharpness witnesses on decoupled quadratic multirate oscillators.

## Main declarations
- Substep trajectories & variations: `fastSlice`, `fastSlice_def`, `fastSlice_zero_zero`,
  `fastSlice_last_last`, `fastSlice_last_eq_succ_zero`, `multirateActionSum`,
  `multirateActionSum_def`, `multirateActionSum_zero`, `multirateVirtualWork`,
  `multirateVirtualWork_def`, `multirateVirtualWork_zero_steps`,
  `multirateVirtualWork_zero_variation`, `IsMultirateFixedEndpointVariation`,
  `isMultirateFixedEndpointVariation_def`, `isMultirateFixedEndpointVariation_iff`,
  `isMultirateFixedEndpointVariation_zero`, `IsMultirateFixedEndpointVariation.add`,
  `IsMultirateFixedEndpointVariation.smul`, `isMultirateFixedEndpointVariation_singleSlow`,
  `isMultirateFixedEndpointVariation_singleFast`.
- Forced multirate Euler–Lagrange & Lagrange–d'Alembert principle:
  `IsMultirateForcedEulerLagrange`, `isMultirateForcedEulerLagrange_iff`,
  `multirateMomentumSMinus`, `multirateMomentumSMinus_def`, `multirateMomentumSMinus_apply`,
  `multirateMomentumSPlus`, `multirateMomentumSPlus_def`, `multirateMomentumSPlus_apply`,
  `multirateMomentumFZeroMinus`, `multirateMomentumFZeroMinus_def`,
  `multirateMomentumFZeroMinus_apply`, `multirateMomentumFLastPlus`,
  `multirateMomentumFLastPlus_def`, `multirateMomentumFLastPlus_apply`,
  `hasDerivAt_multirateActionSum`,
  `hasDerivAt_multirateActionSum_of_isMultirateFixedEndpointVariation`,
  `isStationary_multirateLagrangeDAlembert_iff`,
  `isMultirateForcedEulerLagrange_iff_momentum_matching`.
- Discrete forced Noether's theorem: `multirate_forced_noether_step`,
  `multirate_forced_noether_telescoping`, `multirate_forced_noether_conservation`.
- Witnesses: `isMultirateForcedEulerLagrange_freeDecoupled_affine`,
  `not_isStationary_multirateFreeDecoupled_spike`,
  `not_isMultirateForcedEulerLagrange_microSpike`.
-/

public section

namespace MultirateVariationalIntegrator

/-! ### Shared Algebraic & Variational Calculus Helpers -/

private lemma sum_by_parts_fin {N : ℕ} (a b : Fin (N + 1) → ℝ) :
    (∑ j : Fin (N + 1), (a j + b j)) =
      a 0 + b (Fin.last N) + ∑ k : Fin N, (b k.castSucc + a k.succ) := by
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Finset.sum_add_distrib]
  ring

private lemma hasDerivAt_linear_perturbation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (q δq : E) : HasDerivAt (fun ε : ℝ ↦ q + ε • δq) δq 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δq).const_add q

private lemma fderiv_pi_eq_sum_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (ι → E) → ℝ} {u₀ : ι → E} (hg : DifferentiableAt ℝ g u₀) (δu : ι → E) :
    fderiv ℝ g u₀ δu =
      ∑ i : ι, fderiv ℝ (fun w ↦ g (Function.update u₀ i w)) (u₀ i) (δu i) := by
  let proj (i : ι) : E →L[ℝ] (ι → E) := ContinuousLinearMap.pi fun r ↦
    if h : r = i then (by subst h; exact ContinuousLinearMap.id ℝ E) else 0
  have hterm : ∀ i : ι,
      fderiv ℝ (fun w ↦ g (Function.update u₀ i w)) (u₀ i) (δu i) =
        fderiv ℝ g u₀ (Pi.single i (δu i)) := by
    intro i
    have hupd : HasFDerivAt (Function.update u₀ i) (proj i) (u₀ i) := by
      rw [hasFDerivAt_pi]
      intro r
      by_cases h : r = i
      · subst h
        have hself : (fun w ↦ Function.update u₀ r w r) = id :=
          funext fun w ↦ Function.update_self r w u₀
        rw [hself]
        simpa [proj] using hasFDerivAt_id (𝕜 := ℝ) (u₀ r)
      · have hconst : (fun w ↦ Function.update u₀ i w r) = fun _ ↦ u₀ r :=
          funext fun w ↦ Function.update_of_ne h w u₀
        rw [hconst]
        simpa [proj, h] using hasFDerivAt_const (u₀ r) (u₀ i)
    have hupd0 : Function.update u₀ i (u₀ i) = u₀ := Function.update_eq_self i u₀
    have hg' : HasFDerivAt g (fderiv ℝ g u₀) (Function.update u₀ i (u₀ i)) :=
      hupd0.symm ▸ hg.hasFDerivAt
    have hcomp := (hg'.comp (u₀ i) hupd).fderiv
    have hpi : proj i (δu i) = Pi.single i (δu i) := by
      ext r
      by_cases h : r = i
      · subst h; simp [proj]
      · simp [proj, h]
    erw [hcomp, ContinuousLinearMap.comp_apply, hpi]
  have hsum_single : (∑ i : ι, Pi.single i (δu i)) = δu := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  simp_rw [hterm]; rw [← map_sum, hsum_single]

private lemma hasDerivAt_macro_step {E_s E_f : Type*} [NormedAddCommGroup E_s] [NormedSpace ℝ E_s]
    [NormedAddCommGroup E_f] [NormedSpace ℝ E_f] {p : ℕ}
    {Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ} {q₀ q₁ : E_s} {qfk : Fin (p + 1) → E_f}
    (δq₀ δq₁ : E_s) (δqfk : Fin (p + 1) → E_f)
    (hLd : DifferentiableAt ℝ (fun t : E_s × E_s × (Fin (p + 1) → E_f) ↦ Ld t.1 t.2.1 t.2.2)
      (q₀, q₁, qfk)) :
    HasDerivAt
      (fun ε : ℝ ↦ Ld (q₀ + ε • δq₀) (q₁ + ε • δq₁) (fun m ↦ qfk m + ε • δqfk m))
      (fderiv ℝ (fun x ↦ Ld x q₁ qfk) q₀ δq₀ +
        fderiv ℝ (fun y ↦ Ld q₀ y qfk) q₁ δq₁ +
        ∑ m : Fin (p + 1),
          fderiv ℝ (fun w ↦ Ld q₀ q₁ (Function.update qfk m w)) (qfk m) (δqfk m)) 0 := by
  let f : E_s × E_s × (Fin (p + 1) → E_f) → ℝ := fun t ↦ Ld t.1 t.2.1 t.2.2
  have hL : HasFDerivAt f (fderiv ℝ f (q₀, q₁, qfk)) (q₀, q₁, qfk) := hLd.hasFDerivAt
  have h1 := hL.comp q₀
    ((hasFDerivAt_id (𝕜 := ℝ) q₀).prodMk (hasFDerivAt_const (q₁, qfk) q₀))
  have h2 := hL.comp q₁ ((hasFDerivAt_const q₀ q₁).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) q₁).prodMk (hasFDerivAt_const qfk q₁)))
  have h3 := hL.comp qfk ((hasFDerivAt_const q₀ qfk).prodMk
    ((hasFDerivAt_const q₁ qfk).prodMk (hasFDerivAt_id (𝕜 := ℝ) qfk)))
  have hcurve := hasDerivAt_linear_perturbation (q₀, q₁, qfk) (δq₀, δq₁, δqfk)
  have hL' : HasFDerivAt f (fderiv ℝ f (q₀, q₁, qfk))
      ((fun ε : ℝ ↦ (q₀ + ε • δq₀, q₁ + ε • δq₁, qfk + ε • δqfk)) 0) := by simpa using hL
  have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hL' hcurve
  change HasDerivAt
    (fun ε : ℝ ↦ Ld (q₀ + ε • δq₀) (q₁ + ε • δq₁) (fun m ↦ qfk m + ε • δqfk m)) _ 0 at hcomp
  convert hcomp using 1
  have hf1 : fderiv ℝ (fun x ↦ Ld x q₁ qfk) q₀ = _ := h1.fderiv
  have hf2 : fderiv ℝ (fun y ↦ Ld q₀ y qfk) q₁ = _ := h2.fderiv
  have hd3 : DifferentiableAt ℝ (fun u ↦ Ld q₀ q₁ u) qfk := h3.differentiableAt
  have hf3 : fderiv ℝ (fun u ↦ Ld q₀ q₁ u) qfk = _ := h3.fderiv
  rw [← fderiv_pi_eq_sum_update hd3 δqfk, hf1, hf2, hf3]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-! ### 1. Substep Trajectory Slice, Action Sum, Virtual Work & Variations -/

section SubstepDefs

/-- Restriction of a global fast trajectory `qf : Fin (n_s * p + 1) → E_f` to the `p + 1`
substep nodes `(k, 0), ..., (k, p)` of macro step `k : Fin n_s`. -/
def fastSlice {E_f : Type*} {n_s p : ℕ} (qf : Fin (n_s * p + 1) → E_f)
    (k : Fin n_s) (m : Fin (p + 1)) : E_f :=
  qf ⟨k.1 * p + m.1, by nlinarith [k.isLt, m.isLt]⟩

/-- Definitional unfolding of `fastSlice`. -/
lemma fastSlice_def {E_f : Type*} {n_s p : ℕ} (qf : Fin (n_s * p + 1) → E_f)
    (k : Fin n_s) (m : Fin (p + 1)) :
    fastSlice qf k m = qf ⟨k.1 * p + m.1, by nlinarith [k.isLt, m.isLt]⟩ := (rfl)

/-- The initial substep node `(0, 0)` of `fastSlice` coincides with `qf 0`. -/
@[simp, grind =] lemma fastSlice_zero_zero {E_f : Type*} {n_s p : ℕ}
    (qf : Fin ((n_s + 1) * p + 1) → E_f) : fastSlice qf 0 0 = qf 0 := by
  simp [fastSlice_def]

/-- The final substep node `(Fin.last n_s, Fin.last p)` of `fastSlice` coincides with
`qf (Fin.last ((n_s + 1) * p))`. -/
@[simp, grind =] lemma fastSlice_last_last {E_f : Type*} {n_s p : ℕ}
    (qf : Fin ((n_s + 1) * p + 1) → E_f) :
    fastSlice qf (Fin.last n_s) (Fin.last p) = qf (Fin.last ((n_s + 1) * p)) := by
  simp only [fastSlice_def, Fin.val_last]; congr 1; ext; dsimp; ring

/-- Inter-macro-step fast continuity: the terminal substep node `m = p` of macro step `k` equals
the initial substep node `m = 0` of macro step `k + 1`. -/
theorem fastSlice_last_eq_succ_zero {E_f : Type*} {n_s p : ℕ}
    (qf : Fin (n_s * p + 1) → E_f) (k : Fin n_s) (hk : k.1 + 1 < n_s) :
    fastSlice qf k (Fin.last p) = fastSlice qf ⟨k.1 + 1, hk⟩ 0 := by
  simp only [fastSlice_def, Fin.val_last, Fin.val_zero]; congr 1; ext; dsimp; ring

@[simp] lemma fastSlice_zero_fun {E_f : Type*} [Zero E_f] {n_s p : ℕ}
    (k : Fin n_s) (m : Fin (p + 1)) : fastSlice (0 : Fin (n_s * p + 1) → E_f) k m = 0 := (rfl)

@[simp] lemma fastSlice_add {E_f : Type*} [Add E_f] {n_s p : ℕ}
    (qf₁ qf₂ : Fin (n_s * p + 1) → E_f) (k : Fin n_s) (m : Fin (p + 1)) :
    fastSlice (qf₁ + qf₂) k m = fastSlice qf₁ k m + fastSlice qf₂ k m := (rfl)

@[simp] lemma fastSlice_smul {R E_f : Type*} [SMul R E_f] {n_s p : ℕ} (c : R)
    (qf : Fin (n_s * p + 1) → E_f) (k : Fin n_s) (m : Fin (p + 1)) :
    fastSlice (c • qf) k m = c • fastSlice qf k m := (rfl)

/-- Multirate discrete action sum $\sum_{k=0}^{n_s - 1} L_d(q_k^s, q_{k+1}^s, q_k^f)$ across
`n_s` macro steps with macro-to-micro step ratio `p`. -/
def multirateActionSum {E_s E_f : Type*} {n_s p : ℕ}
    (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ)
    (qs : Fin (n_s + 1) → E_s) (qf : Fin (n_s * p + 1) → E_f) : ℝ :=
  ∑ k : Fin n_s, Ld (qs k.castSucc) (qs k.succ) (fastSlice qf k)

/-- Definitional unfolding of `multirateActionSum`. -/
lemma multirateActionSum_def {E_s E_f : Type*} {n_s p : ℕ}
    (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ)
    (qs : Fin (n_s + 1) → E_s) (qf : Fin (n_s * p + 1) → E_f) :
    multirateActionSum Ld qs qf =
      ∑ k : Fin n_s, Ld (qs k.castSucc) (qs k.succ) (fastSlice qf k) := (rfl)

/-- On zero macro steps, `multirateActionSum` vanishes. -/
@[simp, grind =] lemma multirateActionSum_zero {E_s E_f : Type*} {p : ℕ}
    (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ)
    (qs : Fin 1 → E_s) (qf : Fin (0 * p + 1) → E_f) : multirateActionSum Ld qs qf = 0 := by
  simp [multirateActionSum_def]

/-- Multirate discrete virtual work
$\sum_{k=0}^{n_s - 1} \bigl(f_k^{s-}(\delta q_k^s) + f_k^{s+}(\delta q_{k+1}^s) +
\sum_{m=0}^{p-1} (f_{k,m}^{f-}(\delta q_k^{f,m}) + f_{k,m}^{f+}(\delta q_k^{f,m+1}))\bigr)$. -/
def multirateVirtualWork {E_s E_f : Type*} [NormedAddCommGroup E_s] [NormedSpace ℝ E_s]
    [NormedAddCommGroup E_f] [NormedSpace ℝ E_f] {n_s p : ℕ}
    (fsMinus fsPlus : Fin n_s → StrongDual ℝ E_s)
    (ffMinus ffPlus : Fin n_s → Fin p → StrongDual ℝ E_f)
    (δqs : Fin (n_s + 1) → E_s) (δqf : Fin (n_s * p + 1) → E_f) : ℝ :=
  ∑ k : Fin n_s, (fsMinus k (δqs k.castSucc) + fsPlus k (δqs k.succ) +
    ∑ m : Fin p, (ffMinus k m (fastSlice δqf k m.castSucc) + ffPlus k m (fastSlice δqf k m.succ)))

/-- Definitional unfolding of `multirateVirtualWork`. -/
lemma multirateVirtualWork_def {E_s E_f : Type*} [NormedAddCommGroup E_s] [NormedSpace ℝ E_s]
    [NormedAddCommGroup E_f] [NormedSpace ℝ E_f] {n_s p : ℕ}
    (fsMinus fsPlus : Fin n_s → StrongDual ℝ E_s)
    (ffMinus ffPlus : Fin n_s → Fin p → StrongDual ℝ E_f)
    (δqs : Fin (n_s + 1) → E_s) (δqf : Fin (n_s * p + 1) → E_f) :
    multirateVirtualWork fsMinus fsPlus ffMinus ffPlus δqs δqf =
      ∑ k : Fin n_s, (fsMinus k (δqs k.castSucc) + fsPlus k (δqs k.succ) +
        ∑ m : Fin p,
          (ffMinus k m (fastSlice δqf k m.castSucc) + ffPlus k m (fastSlice δqf k m.succ))) := (rfl)

/-- On zero macro steps, `multirateVirtualWork` vanishes. -/
@[simp, grind =] lemma multirateVirtualWork_zero_steps {E_s E_f : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] [NormedAddCommGroup E_f] [NormedSpace ℝ E_f]
    {p : ℕ} (fsMinus fsPlus : Fin 0 → StrongDual ℝ E_s)
    (ffMinus ffPlus : Fin 0 → Fin p → StrongDual ℝ E_f)
    (δqs : Fin 1 → E_s) (δqf : Fin (0 * p + 1) → E_f) :
    multirateVirtualWork fsMinus fsPlus ffMinus ffPlus δqs δqf = 0 := by
  simp [multirateVirtualWork_def]

/-- Along the zero variation `(0, 0)`, `multirateVirtualWork` vanishes. -/
@[simp, grind =] lemma multirateVirtualWork_zero_variation {E_s E_f : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] [NormedAddCommGroup E_f] [NormedSpace ℝ E_f]
    {n_s p : ℕ} (fsMinus fsPlus : Fin n_s → StrongDual ℝ E_s)
    (ffMinus ffPlus : Fin n_s → Fin p → StrongDual ℝ E_f) :
    multirateVirtualWork fsMinus fsPlus ffMinus ffPlus 0 0 = 0 := by
  simp [multirateVirtualWork_def]

/-- Fixed-endpoint variation predicate for multirate trajectories: both slow endpoints
`δqs 0`, `δqs (Fin.last n_s)` and both fast endpoints `δqf 0`, `δqf (Fin.last (n_s * p))`
vanish. -/
def IsMultirateFixedEndpointVariation {E_s E_f : Type*} [Zero E_s] [Zero E_f]
    {n_s p : ℕ} (δqs : Fin (n_s + 1) → E_s) (δqf : Fin (n_s * p + 1) → E_f) : Prop :=
  δqs 0 = 0 ∧ δqs (Fin.last n_s) = 0 ∧ δqf 0 = 0 ∧ δqf (Fin.last (n_s * p)) = 0

/-- Definitional unfolding of `IsMultirateFixedEndpointVariation`. -/
lemma isMultirateFixedEndpointVariation_def {E_s E_f : Type*} [Zero E_s] [Zero E_f] {n_s p : ℕ}
    (δqs : Fin (n_s + 1) → E_s) (δqf : Fin (n_s * p + 1) → E_f) :
    IsMultirateFixedEndpointVariation δqs δqf =
      (δqs 0 = 0 ∧ δqs (Fin.last n_s) = 0 ∧ δqf 0 = 0 ∧ δqf (Fin.last (n_s * p)) = 0) := (rfl)

/-- Characterization of `IsMultirateFixedEndpointVariation` via endpoint vanishing. -/
@[simp, grind =] lemma isMultirateFixedEndpointVariation_iff {E_s E_f : Type*}
    [Zero E_s] [Zero E_f] {n_s p : ℕ}
    {δqs : Fin (n_s + 1) → E_s} {δqf : Fin (n_s * p + 1) → E_f} :
    IsMultirateFixedEndpointVariation δqs δqf ↔
      δqs 0 = 0 ∧ δqs (Fin.last n_s) = 0 ∧ δqf 0 = 0 ∧ δqf (Fin.last (n_s * p)) = 0 :=
  (Iff.rfl)

/-- The identically zero multirate variation fixes all endpoints. -/
theorem isMultirateFixedEndpointVariation_zero {E_s E_f : Type*} [Zero E_s] [Zero E_f]
    {n_s p : ℕ} :
    IsMultirateFixedEndpointVariation (0 : Fin (n_s + 1) → E_s) (0 : Fin (n_s * p + 1) → E_f) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Pointwise sum of two multirate fixed-endpoint variations fixes all endpoints. -/
theorem IsMultirateFixedEndpointVariation.add {E_s E_f : Type*}
    [AddZeroClass E_s] [AddZeroClass E_f] {n_s p : ℕ}
    {δqs₁ δqs₂ : Fin (n_s + 1) → E_s} {δqf₁ δqf₂ : Fin (n_s * p + 1) → E_f}
    (h₁ : IsMultirateFixedEndpointVariation δqs₁ δqf₁)
    (h₂ : IsMultirateFixedEndpointVariation δqs₂ δqf₂) :
    IsMultirateFixedEndpointVariation (δqs₁ + δqs₂) (δqf₁ + δqf₂) :=
  ⟨by simp [h₁.1, h₂.1], by simp [h₁.2.1, h₂.2.1],
   by simp [h₁.2.2.1, h₂.2.2.1], by simp [h₁.2.2.2, h₂.2.2.2]⟩

/-- Scalar multiple of a multirate fixed-endpoint variation fixes all endpoints. -/
theorem IsMultirateFixedEndpointVariation.smul {R E_s E_f : Type*}
    [Zero E_s] [Zero E_f] [SMulZeroClass R E_s] [SMulZeroClass R E_f] {n_s p : ℕ}
    {δqs : Fin (n_s + 1) → E_s} {δqf : Fin (n_s * p + 1) → E_f}
    (h : IsMultirateFixedEndpointVariation δqs δqf) (c : R) :
    IsMultirateFixedEndpointVariation (c • δqs) (c • δqf) :=
  ⟨by simp [h.1], by simp [h.2.1], by simp [h.2.2.1], by simp [h.2.2.2]⟩

/-- A single-node bump `Pi.single i vs` at an interior slow macro node `0 < i.1 < n_s` fixes all
endpoints. -/
theorem isMultirateFixedEndpointVariation_singleSlow {E_s E_f : Type*} [Zero E_s] [Zero E_f]
    {n_s p : ℕ} {i : Fin (n_s + 1)} (hi0 : 0 < i.1) (hin : i.1 < n_s) (vs : E_s) :
    IsMultirateFixedEndpointVariation
      (Pi.single i vs : Fin (n_s + 1) → E_s) (0 : Fin (n_s * p + 1) → E_f) :=
  ⟨Pi.single_eq_of_ne (M := fun _ : Fin (n_s + 1) ↦ E_s)
      (fun h ↦ hi0.ne' (congrArg Fin.val h).symm) vs,
   Pi.single_eq_of_ne (M := fun _ : Fin (n_s + 1) ↦ E_s)
      (fun h ↦ hin.ne (congrArg Fin.val h).symm) vs, rfl, rfl⟩

/-- A single-node bump `Pi.single j vf` at an interior fast substep node `0 < j.1 < n_s * p`
fixes all endpoints. -/
theorem isMultirateFixedEndpointVariation_singleFast {E_s E_f : Type*} [Zero E_s] [Zero E_f]
    {n_s p : ℕ} {j : Fin (n_s * p + 1)} (hj0 : 0 < j.1) (hjn : j.1 < n_s * p) (vf : E_f) :
    IsMultirateFixedEndpointVariation
      (0 : Fin (n_s + 1) → E_s) (Pi.single j vf : Fin (n_s * p + 1) → E_f) :=
  ⟨rfl, rfl,
   Pi.single_eq_of_ne (M := fun _ : Fin (n_s * p + 1) ↦ E_f)
      (fun h ↦ hj0.ne' (congrArg Fin.val h).symm) vf,
   Pi.single_eq_of_ne (M := fun _ : Fin (n_s * p + 1) ↦ E_f)
      (fun h ↦ hjn.ne (congrArg Fin.val h).symm) vf⟩

end SubstepDefs

/-! ### 2. Forced Discrete Multirate Euler–Lagrange Equations & Momenta -/

section MultirateEulerLagrange

/-- Forced discrete multirate Euler–Lagrange equations for a discrete Lagrangian
`Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ` with slow left/right discrete forces `fsMinus`, `fsPlus`
and fast left/right discrete forces `ffMinus`, `ffPlus`:
1. Interior slow macro nodes `k` (`k + 1 < n_s`);
2. Macro-boundary fast nodes `k` (`k + 1 < n_s`, matching `m = p` of step `k` with `m = 0` of
   step `k + 1`);
3. Interior micro nodes `(k, m)` (`m + 1 < p`). -/
def IsMultirateForcedEulerLagrange {E_s E_f : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] [NormedAddCommGroup E_f] [NormedSpace ℝ E_f]
    {n_s p : ℕ} (hp : 0 < p) (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ)
    (fsMinus fsPlus : Fin n_s → StrongDual ℝ E_s)
    (ffMinus ffPlus : Fin n_s → Fin p → StrongDual ℝ E_f)
    (qs : Fin (n_s + 1) → E_s) (qf : Fin (n_s * p + 1) → E_f) : Prop :=
  (∀ (k : Fin n_s) (hk : k.1 + 1 < n_s),
    fderiv ℝ (fun y ↦ Ld (qs k.castSucc) y (fastSlice qf k)) (qs k.succ) +
      fderiv ℝ (fun x ↦ Ld x (qs ⟨k.1 + 2, by omega⟩) (fastSlice qf ⟨k.1 + 1, hk⟩))
        (qs k.succ) + fsPlus k + fsMinus ⟨k.1 + 1, hk⟩ = 0) ∧
  (∀ (k : Fin n_s) (hk : k.1 + 1 < n_s),
    fderiv ℝ (fun w ↦ Ld (qs k.castSucc) (qs k.succ)
      (Function.update (fastSlice qf k) (Fin.last p) w)) (fastSlice qf k (Fin.last p)) +
      fderiv ℝ (fun w ↦ Ld (qs ⟨k.1 + 1, by omega⟩) (qs ⟨k.1 + 2, by omega⟩)
        (Function.update (fastSlice qf ⟨k.1 + 1, hk⟩) 0 w)) (fastSlice qf ⟨k.1 + 1, hk⟩ 0) +
      ffPlus k ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ + ffMinus ⟨k.1 + 1, hk⟩ ⟨0, hp⟩ = 0) ∧
  (∀ (k : Fin n_s) (m : Fin p) (hm : m.1 + 1 < p),
    fderiv ℝ (fun w ↦ Ld (qs k.castSucc) (qs k.succ)
      (Function.update (fastSlice qf k) m.succ w)) (fastSlice qf k m.succ) +
      ffPlus k m + ffMinus k ⟨m.1 + 1, hm⟩ = 0)

/-- Characterization of `IsMultirateForcedEulerLagrange`. -/
@[simp, grind =] lemma isMultirateForcedEulerLagrange_iff {E_s E_f : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] [NormedAddCommGroup E_f] [NormedSpace ℝ E_f]
    {n_s p : ℕ} {hp : 0 < p} {Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ}
    {fsMinus fsPlus : Fin n_s → StrongDual ℝ E_s}
    {ffMinus ffPlus : Fin n_s → Fin p → StrongDual ℝ E_f}
    {qs : Fin (n_s + 1) → E_s} {qf : Fin (n_s * p + 1) → E_f} :
    IsMultirateForcedEulerLagrange hp Ld fsMinus fsPlus ffMinus ffPlus qs qf ↔
      (∀ (k : Fin n_s) (hk : k.1 + 1 < n_s),
        fderiv ℝ (fun y ↦ Ld (qs k.castSucc) y (fastSlice qf k)) (qs k.succ) +
          fderiv ℝ (fun x ↦ Ld x (qs ⟨k.1 + 2, by omega⟩) (fastSlice qf ⟨k.1 + 1, hk⟩))
            (qs k.succ) + fsPlus k + fsMinus ⟨k.1 + 1, hk⟩ = 0) ∧
      (∀ (k : Fin n_s) (hk : k.1 + 1 < n_s),
        fderiv ℝ (fun w ↦ Ld (qs k.castSucc) (qs k.succ)
          (Function.update (fastSlice qf k) (Fin.last p) w)) (fastSlice qf k (Fin.last p)) +
          fderiv ℝ (fun w ↦ Ld (qs ⟨k.1 + 1, by omega⟩) (qs ⟨k.1 + 2, by omega⟩)
            (Function.update (fastSlice qf ⟨k.1 + 1, hk⟩) 0 w)) (fastSlice qf ⟨k.1 + 1, hk⟩ 0) +
          ffPlus k ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ + ffMinus ⟨k.1 + 1, hk⟩ ⟨0, hp⟩ = 0) ∧
      (∀ (k : Fin n_s) (m : Fin p) (hm : m.1 + 1 < p),
        fderiv ℝ (fun w ↦ Ld (qs k.castSucc) (qs k.succ)
          (Function.update (fastSlice qf k) m.succ w)) (fastSlice qf k m.succ) +
          ffPlus k m + ffMinus k ⟨m.1 + 1, hm⟩ = 0) :=
  (Iff.rfl)

/-- Left slow discrete Legendre transform
$p^{s-}(q_0^s, q_1^s, q^f) = -D_1 L_d(q_0^s, q_1^s, q^f) - f^{s-}$. -/
noncomputable def multirateMomentumSMinus {E_s E_f : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] {p : ℕ}
    (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ) (fsMinus : StrongDual ℝ E_s)
    (q0 q1 : E_s) (qfStep : Fin (p + 1) → E_f) : StrongDual ℝ E_s :=
  -fderiv ℝ (fun x ↦ Ld x q1 qfStep) q0 - fsMinus

/-- Definitional unfolding of `multirateMomentumSMinus`. -/
lemma multirateMomentumSMinus_def {E_s E_f : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] {p : ℕ}
    (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ) (fsMinus : StrongDual ℝ E_s)
    (q0 q1 : E_s) (qfStep : Fin (p + 1) → E_f) :
    multirateMomentumSMinus Ld fsMinus q0 q1 qfStep =
      -fderiv ℝ (fun x ↦ Ld x q1 qfStep) q0 - fsMinus := (rfl)

/-- Evaluation of `multirateMomentumSMinus` on a slow tangent vector `vs`. -/
@[simp, grind =] lemma multirateMomentumSMinus_apply {E_s E_f : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] {p : ℕ}
    (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ) (fsMinus : StrongDual ℝ E_s)
    (q0 q1 : E_s) (qfStep : Fin (p + 1) → E_f) (vs : E_s) :
    multirateMomentumSMinus Ld fsMinus q0 q1 qfStep vs =
      -fderiv ℝ (fun x ↦ Ld x q1 qfStep) q0 vs - fsMinus vs := (rfl)

/-- Right slow discrete Legendre transform
$p^{s+}(q_0^s, q_1^s, q^f) = D_2 L_d(q_0^s, q_1^s, q^f) + f^{s+}$. -/
noncomputable def multirateMomentumSPlus {E_s E_f : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] {p : ℕ}
    (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ) (fsPlus : StrongDual ℝ E_s)
    (q0 q1 : E_s) (qfStep : Fin (p + 1) → E_f) : StrongDual ℝ E_s :=
  fderiv ℝ (fun y ↦ Ld q0 y qfStep) q1 + fsPlus

/-- Definitional unfolding of `multirateMomentumSPlus`. -/
lemma multirateMomentumSPlus_def {E_s E_f : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] {p : ℕ}
    (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ) (fsPlus : StrongDual ℝ E_s)
    (q0 q1 : E_s) (qfStep : Fin (p + 1) → E_f) :
    multirateMomentumSPlus Ld fsPlus q0 q1 qfStep =
      fderiv ℝ (fun y ↦ Ld q0 y qfStep) q1 + fsPlus := (rfl)

/-- Evaluation of `multirateMomentumSPlus` on a slow tangent vector `vs`. -/
@[simp, grind =] lemma multirateMomentumSPlus_apply {E_s E_f : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] {p : ℕ}
    (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ) (fsPlus : StrongDual ℝ E_s)
    (q0 q1 : E_s) (qfStep : Fin (p + 1) → E_f) (vs : E_s) :
    multirateMomentumSPlus Ld fsPlus q0 q1 qfStep vs =
      fderiv ℝ (fun y ↦ Ld q0 y qfStep) q1 vs + fsPlus vs := (rfl)

/-- Left initial-substep fast discrete Legendre transform
$p^{f,0-}(q_0^s, q_1^s, q^f) = -D_{f,0} L_d(q_0^s, q_1^s, q^f) - f_0^{f-}$. -/
noncomputable def multirateMomentumFZeroMinus {E_s E_f : Type*}
    [NormedAddCommGroup E_f] [NormedSpace ℝ E_f] {p : ℕ}
    (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ) (ffMinus0 : StrongDual ℝ E_f)
    (q0 q1 : E_s) (qfStep : Fin (p + 1) → E_f) : StrongDual ℝ E_f :=
  -fderiv ℝ (fun w ↦ Ld q0 q1 (Function.update qfStep 0 w)) (qfStep 0) - ffMinus0

/-- Definitional unfolding of `multirateMomentumFZeroMinus`. -/
lemma multirateMomentumFZeroMinus_def {E_s E_f : Type*}
    [NormedAddCommGroup E_f] [NormedSpace ℝ E_f] {p : ℕ}
    (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ) (ffMinus0 : StrongDual ℝ E_f)
    (q0 q1 : E_s) (qfStep : Fin (p + 1) → E_f) :
    multirateMomentumFZeroMinus Ld ffMinus0 q0 q1 qfStep =
      -fderiv ℝ (fun w ↦ Ld q0 q1 (Function.update qfStep 0 w)) (qfStep 0) - ffMinus0 := (rfl)

/-- Evaluation of `multirateMomentumFZeroMinus` on a fast tangent vector `vf`. -/
@[simp, grind =] lemma multirateMomentumFZeroMinus_apply {E_s E_f : Type*}
    [NormedAddCommGroup E_f] [NormedSpace ℝ E_f] {p : ℕ}
    (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ) (ffMinus0 : StrongDual ℝ E_f)
    (q0 q1 : E_s) (qfStep : Fin (p + 1) → E_f) (vf : E_f) :
    multirateMomentumFZeroMinus Ld ffMinus0 q0 q1 qfStep vf =
      -fderiv ℝ (fun w ↦ Ld q0 q1 (Function.update qfStep 0 w)) (qfStep 0) vf - ffMinus0 vf := (rfl)

/-- Right terminal-substep fast discrete Legendre transform
$p^{f,p+}(q_0^s, q_1^s, q^f) = D_{f,p} L_d(q_0^s, q_1^s, q^f) + f_{p-1}^{f+}$. -/
noncomputable def multirateMomentumFLastPlus {E_s E_f : Type*}
    [NormedAddCommGroup E_f] [NormedSpace ℝ E_f] {p : ℕ}
    (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ) (ffPlusLast : StrongDual ℝ E_f)
    (q0 q1 : E_s) (qfStep : Fin (p + 1) → E_f) : StrongDual ℝ E_f :=
  fderiv ℝ (fun w ↦ Ld q0 q1 (Function.update qfStep (Fin.last p) w)) (qfStep (Fin.last p)) +
    ffPlusLast

/-- Definitional unfolding of `multirateMomentumFLastPlus`. -/
lemma multirateMomentumFLastPlus_def {E_s E_f : Type*}
    [NormedAddCommGroup E_f] [NormedSpace ℝ E_f] {p : ℕ}
    (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ) (ffPlusLast : StrongDual ℝ E_f)
    (q0 q1 : E_s) (qfStep : Fin (p + 1) → E_f) :
    multirateMomentumFLastPlus Ld ffPlusLast q0 q1 qfStep =
      fderiv ℝ (fun w ↦ Ld q0 q1 (Function.update qfStep (Fin.last p) w)) (qfStep (Fin.last p)) +
        ffPlusLast := (rfl)

/-- Evaluation of `multirateMomentumFLastPlus` on a fast tangent vector `vf`. -/
@[simp, grind =] lemma multirateMomentumFLastPlus_apply {E_s E_f : Type*}
    [NormedAddCommGroup E_f] [NormedSpace ℝ E_f] {p : ℕ}
    (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ) (ffPlusLast : StrongDual ℝ E_f)
    (q0 q1 : E_s) (qfStep : Fin (p + 1) → E_f) (vf : E_f) :
    multirateMomentumFLastPlus Ld ffPlusLast q0 q1 qfStep vf =
      fderiv ℝ (fun w ↦ Ld q0 q1 (Function.update qfStep (Fin.last p) w)) (qfStep (Fin.last p)) vf +
        ffPlusLast vf := (rfl)

private lemma step_virtualWork_by_parts {E_f : Type*} [NormedAddCommGroup E_f]
    [NormedSpace ℝ E_f] {p' : ℕ}
    (ffMinus ffPlus : Fin (p' + 1) → StrongDual ℝ E_f) (u : Fin (p' + 2) → E_f) :
    (∑ m : Fin (p' + 1), (ffMinus m (u m.castSucc) + ffPlus m (u m.succ))) =
      ffMinus 0 (u 0) + ffPlus (Fin.last p') (u (Fin.last (p' + 1))) +
        ∑ m' : Fin p', (ffPlus m'.castSucc + ffMinus m'.succ) (u m'.castSucc.succ) := by
  rw [sum_by_parts_fin]
  simp only [add_apply, Fin.succ_castSucc, Fin.castSucc_zero, Fin.succ_last]

private lemma step_fast_sum_split {p' : ℕ} (a : Fin (p' + 2) → ℝ) :
    (∑ m : Fin (p' + 2), a m) =
      a 0 + a (Fin.last (p' + 1)) + ∑ m' : Fin p', a m'.castSucc.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_last, Fin.succ_castSucc]
  ring

private lemma hasDerivAt_multirateActionSum_plus_work {E_s E_f : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] [NormedAddCommGroup E_f] [NormedSpace ℝ E_f]
    {M p' : ℕ} {Ld : E_s → E_s → (Fin (p' + 2) → E_f) → ℝ}
    (fsMinus fsPlus : Fin (M + 1) → StrongDual ℝ E_s)
    (ffMinus ffPlus : Fin (M + 1) → Fin (p' + 1) → StrongDual ℝ E_f)
    (qs δqs : Fin (M + 2) → E_s) (qf δqf : Fin ((M + 1) * (p' + 1) + 1) → E_f)
    (hLd : ∀ k : Fin (M + 1),
      DifferentiableAt ℝ (fun t : E_s × E_s × (Fin (p' + 2) → E_f) ↦ Ld t.1 t.2.1 t.2.2)
        (qs k.castSucc, qs k.succ, fastSlice qf k)) :
    HasDerivAt
      (fun ε : ℝ ↦
        multirateActionSum Ld (fun i ↦ qs i + ε • δqs i) (fun j ↦ qf j + ε • δqf j) +
          ε * multirateVirtualWork fsMinus fsPlus ffMinus ffPlus δqs δqf)
      ((-multirateMomentumSMinus Ld (fsMinus 0) (qs 0) (qs 1) (fastSlice qf 0) (δqs 0) +
        multirateMomentumSPlus Ld (fsPlus (Fin.last M)) (qs (Fin.last M).castSucc)
          (qs (Fin.last (M + 1))) (fastSlice qf (Fin.last M)) (δqs (Fin.last (M + 1))) +
        ∑ k : Fin M,
          (fderiv ℝ (fun y ↦ Ld (qs k.castSucc.castSucc) y (fastSlice qf k.castSucc))
              (qs k.castSucc.succ) +
            fderiv ℝ (fun x ↦ Ld x (qs k.succ.succ) (fastSlice qf k.succ))
              (qs k.castSucc.succ) +
            fsPlus k.castSucc + fsMinus k.succ) (δqs k.castSucc.succ)) +
       (-multirateMomentumFZeroMinus Ld (ffMinus 0 0) (qs 0) (qs 1) (fastSlice qf 0) (δqf 0) +
        multirateMomentumFLastPlus Ld (ffPlus (Fin.last M) (Fin.last p'))
          (qs (Fin.last M).castSucc) (qs (Fin.last (M + 1))) (fastSlice qf (Fin.last M))
          (δqf (Fin.last ((M + 1) * (p' + 1)))) +
        ∑ k : Fin M,
          (fderiv ℝ (fun w ↦ Ld (qs k.castSucc.castSucc) (qs k.castSucc.succ)
              (Function.update (fastSlice qf k.castSucc) (Fin.last (p' + 1)) w))
              (fastSlice qf k.castSucc (Fin.last (p' + 1))) +
            fderiv ℝ (fun w ↦ Ld (qs k.succ.castSucc) (qs k.succ.succ)
              (Function.update (fastSlice qf k.succ) 0 w))
              (fastSlice qf k.succ 0) +
            ffPlus k.castSucc (Fin.last p') + ffMinus k.succ 0)
            (fastSlice δqf k.castSucc (Fin.last (p' + 1)))) +
       ∑ k : Fin (M + 1), ∑ m' : Fin p',
         (fderiv ℝ (fun w ↦ Ld (qs k.castSucc) (qs k.succ)
             (Function.update (fastSlice qf k) m'.castSucc.succ w))
             (fastSlice qf k m'.castSucc.succ) +
           ffPlus k m'.castSucc + ffMinus k m'.succ)
           (fastSlice δqf k m'.castSucc.succ)) 0 := by
  have hact := HasDerivAt.fun_sum fun (k : Fin (M + 1)) (_ : k ∈ Finset.univ) ↦
    hasDerivAt_macro_step (δqs k.castSucc) (δqs k.succ) (fastSlice δqf k) (hLd k)
  have hwork :
      HasDerivAt (fun ε : ℝ ↦ ε * multirateVirtualWork fsMinus fsPlus ffMinus ffPlus δqs δqf)
        (multirateVirtualWork fsMinus fsPlus ffMinus ffPlus δqs δqf) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const
      (multirateVirtualWork fsMinus fsPlus ffMinus ffPlus δqs δqf)
  have hslice : ∀ (ε : ℝ) (k : Fin (M + 1)),
      fastSlice (fun j ↦ qf j + ε • δqf j) k = fun m ↦ fastSlice qf k m + ε • fastSlice δqf k m :=
    fun ε k ↦ by ext m; simp [fastSlice_def]
  have hfun :
      (fun ε : ℝ ↦
        multirateActionSum Ld (fun i ↦ qs i + ε • δqs i) (fun j ↦ qf j + ε • δqf j) +
          ε * multirateVirtualWork fsMinus fsPlus ffMinus ffPlus δqs δqf) =
      fun ε : ℝ ↦
        (∑ k : Fin (M + 1),
          Ld (qs k.castSucc + ε • δqs k.castSucc) (qs k.succ + ε • δqs k.succ)
            (fun m ↦ fastSlice qf k m + ε • fastSlice δqf k m)) +
          ε * multirateVirtualWork fsMinus fsPlus ffMinus ffPlus δqs δqf := by
    funext ε; dsimp [multirateActionSum]; simp only [hslice]
  rw [hfun]
  convert hact.fun_add hwork using 1
  simp only [multirateVirtualWork_def]
  rw [← Finset.sum_add_distrib]
  have hstep : ∀ k : Fin (M + 1),
      (fderiv ℝ (fun x ↦ Ld x (qs k.succ) (fastSlice qf k)) (qs k.castSucc) (δqs k.castSucc) +
        fderiv ℝ (fun y ↦ Ld (qs k.castSucc) y (fastSlice qf k)) (qs k.succ) (δqs k.succ) +
        ∑ m : Fin (p' + 2),
          fderiv ℝ (fun w ↦ Ld (qs k.castSucc) (qs k.succ)
            (Function.update (fastSlice qf k) m w)) (fastSlice qf k m) (fastSlice δqf k m)) +
      (fsMinus k (δqs k.castSucc) + fsPlus k (δqs k.succ) +
        ∑ m : Fin (p' + 1),
          (ffMinus k m (fastSlice δqf k m.castSucc) + ffPlus k m (fastSlice δqf k m.succ))) =
      ((fderiv ℝ (fun x ↦ Ld x (qs k.succ) (fastSlice qf k)) (qs k.castSucc) (δqs k.castSucc) +
          fsMinus k (δqs k.castSucc)) +
        (fderiv ℝ (fun y ↦ Ld (qs k.castSucc) y (fastSlice qf k)) (qs k.succ) (δqs k.succ) +
          fsPlus k (δqs k.succ))) +
      ((fderiv ℝ (fun w ↦ Ld (qs k.castSucc) (qs k.succ)
          (Function.update (fastSlice qf k) 0 w)) (fastSlice qf k 0) (fastSlice δqf k 0) +
          ffMinus k 0 (fastSlice δqf k 0)) +
        (fderiv ℝ (fun w ↦ Ld (qs k.castSucc) (qs k.succ)
          (Function.update (fastSlice qf k) (Fin.last (p' + 1)) w))
          (fastSlice qf k (Fin.last (p' + 1))) (fastSlice δqf k (Fin.last (p' + 1))) +
          ffPlus k (Fin.last p') (fastSlice δqf k (Fin.last (p' + 1))))) +
      ∑ m' : Fin p',
        (fderiv ℝ (fun w ↦ Ld (qs k.castSucc) (qs k.succ)
            (Function.update (fastSlice qf k) m'.castSucc.succ w))
            (fastSlice qf k m'.castSucc.succ) +
          ffPlus k m'.castSucc + ffMinus k m'.succ)
          (fastSlice δqf k m'.castSucc.succ) := by
    intro k
    rw [step_fast_sum_split, step_virtualWork_by_parts]
    simp only [add_apply, Finset.sum_add_distrib]
    ring
  simp_rw [hstep, Finset.sum_add_distrib]
  refine congrArg (fun x : ℝ ↦ x + _) (congrArg₂ (fun x y : ℝ ↦ x + y) ?_ ?_)
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      sum_by_parts_fin]
    refine congrArg₂ (fun x y : ℝ ↦ x + y) (congrArg₂ (fun x y : ℝ ↦ x + y) ?_ ?_) ?_
    · simp only [multirateMomentumSMinus_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one]
      ring
    · simp only [multirateMomentumSPlus_apply, Fin.succ_last]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [add_apply, Fin.succ_castSucc]
      ring
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      sum_by_parts_fin]
    refine congrArg₂ (fun x y : ℝ ↦ x + y) (congrArg₂ (fun x y : ℝ ↦ x + y) ?_ ?_) ?_
    · simp only [multirateMomentumFZeroMinus_apply, fastSlice_zero_zero,
        Fin.castSucc_zero, Fin.succ_zero_eq_one]
      ring
    · simp only [multirateMomentumFLastPlus_apply, fastSlice_last_last, Fin.succ_last]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcont : fastSlice δqf k.succ 0 = fastSlice δqf k.castSucc (Fin.last (p' + 1)) :=
        (fastSlice_last_eq_succ_zero δqf k.castSucc (Nat.succ_lt_succ k.isLt)).symm
      rw [hcont]
      simp only [add_apply]
      ring

/-- Exact first variation of `multirateActionSum` on `M + 1` macro steps with `p = p' + 1`
micro steps, displaying boundary slow and fast momenta, interior Euler–Lagrange pairings, and
the negated virtual work `-multirateVirtualWork`. -/
theorem hasDerivAt_multirateActionSum {E_s E_f : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] [NormedAddCommGroup E_f] [NormedSpace ℝ E_f]
    {M p' : ℕ} {Ld : E_s → E_s → (Fin (p' + 2) → E_f) → ℝ}
    (fsMinus fsPlus : Fin (M + 1) → StrongDual ℝ E_s)
    (ffMinus ffPlus : Fin (M + 1) → Fin (p' + 1) → StrongDual ℝ E_f)
    (qs δqs : Fin (M + 2) → E_s) (qf δqf : Fin ((M + 1) * (p' + 1) + 1) → E_f)
    (hLd : ∀ k : Fin (M + 1),
      DifferentiableAt ℝ (fun t : E_s × E_s × (Fin (p' + 2) → E_f) ↦ Ld t.1 t.2.1 t.2.2)
        (qs k.castSucc, qs k.succ, fastSlice qf k)) :
    HasDerivAt
      (fun ε : ℝ ↦
        multirateActionSum Ld (fun i ↦ qs i + ε • δqs i) (fun j ↦ qf j + ε • δqf j))
      (((-multirateMomentumSMinus Ld (fsMinus 0) (qs 0) (qs 1) (fastSlice qf 0) (δqs 0) +
        multirateMomentumSPlus Ld (fsPlus (Fin.last M)) (qs (Fin.last M).castSucc)
          (qs (Fin.last (M + 1))) (fastSlice qf (Fin.last M)) (δqs (Fin.last (M + 1))) +
        ∑ k : Fin M,
          (fderiv ℝ (fun y ↦ Ld (qs k.castSucc.castSucc) y (fastSlice qf k.castSucc))
              (qs k.castSucc.succ) +
            fderiv ℝ (fun x ↦ Ld x (qs k.succ.succ) (fastSlice qf k.succ))
              (qs k.castSucc.succ) +
            fsPlus k.castSucc + fsMinus k.succ) (δqs k.castSucc.succ)) +
       (-multirateMomentumFZeroMinus Ld (ffMinus 0 0) (qs 0) (qs 1) (fastSlice qf 0) (δqf 0) +
        multirateMomentumFLastPlus Ld (ffPlus (Fin.last M) (Fin.last p'))
          (qs (Fin.last M).castSucc) (qs (Fin.last (M + 1))) (fastSlice qf (Fin.last M))
          (δqf (Fin.last ((M + 1) * (p' + 1)))) +
        ∑ k : Fin M,
          (fderiv ℝ (fun w ↦ Ld (qs k.castSucc.castSucc) (qs k.castSucc.succ)
              (Function.update (fastSlice qf k.castSucc) (Fin.last (p' + 1)) w))
              (fastSlice qf k.castSucc (Fin.last (p' + 1))) +
            fderiv ℝ (fun w ↦ Ld (qs k.succ.castSucc) (qs k.succ.succ)
              (Function.update (fastSlice qf k.succ) 0 w))
              (fastSlice qf k.succ 0) +
            ffPlus k.castSucc (Fin.last p') + ffMinus k.succ 0)
            (fastSlice δqf k.castSucc (Fin.last (p' + 1)))) +
       ∑ k : Fin (M + 1), ∑ m' : Fin p',
         (fderiv ℝ (fun w ↦ Ld (qs k.castSucc) (qs k.succ)
             (Function.update (fastSlice qf k) m'.castSucc.succ w))
             (fastSlice qf k m'.castSucc.succ) +
           ffPlus k m'.castSucc + ffMinus k m'.succ)
           (fastSlice δqf k m'.castSucc.succ)) -
       multirateVirtualWork fsMinus fsPlus ffMinus ffPlus δqs δqf) 0 := by
  have htot :=
    hasDerivAt_multirateActionSum_plus_work fsMinus fsPlus ffMinus ffPlus qs δqs qf δqf hLd
  have hwork : HasDerivAt
      (fun ε : ℝ ↦ ε * multirateVirtualWork fsMinus fsPlus ffMinus ffPlus δqs δqf)
      (multirateVirtualWork fsMinus fsPlus ffMinus ffPlus δqs δqf) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const
      (multirateVirtualWork fsMinus fsPlus ffMinus ffPlus δqs δqf)
  simpa using htot.fun_sub hwork

/-- Under fixed-endpoint multirate variations, all boundary momentum terms drop out of the first
variation of `multirateActionSum`. -/
theorem hasDerivAt_multirateActionSum_of_isMultirateFixedEndpointVariation {E_s E_f : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] [NormedAddCommGroup E_f] [NormedSpace ℝ E_f]
    {M p' : ℕ} {Ld : E_s → E_s → (Fin (p' + 2) → E_f) → ℝ}
    (fsMinus fsPlus : Fin (M + 1) → StrongDual ℝ E_s)
    (ffMinus ffPlus : Fin (M + 1) → Fin (p' + 1) → StrongDual ℝ E_f)
    (qs δqs : Fin (M + 2) → E_s) (qf δqf : Fin ((M + 1) * (p' + 1) + 1) → E_f)
    (hLd : ∀ k : Fin (M + 1),
      DifferentiableAt ℝ (fun t : E_s × E_s × (Fin (p' + 2) → E_f) ↦ Ld t.1 t.2.1 t.2.2)
        (qs k.castSucc, qs k.succ, fastSlice qf k))
    (hfix : IsMultirateFixedEndpointVariation δqs δqf) :
    HasDerivAt
      (fun ε : ℝ ↦
        multirateActionSum Ld (fun i ↦ qs i + ε • δqs i) (fun j ↦ qf j + ε • δqf j))
      (((∑ k : Fin M,
          (fderiv ℝ (fun y ↦ Ld (qs k.castSucc.castSucc) y (fastSlice qf k.castSucc))
              (qs k.castSucc.succ) +
            fderiv ℝ (fun x ↦ Ld x (qs k.succ.succ) (fastSlice qf k.succ))
              (qs k.castSucc.succ) +
            fsPlus k.castSucc + fsMinus k.succ) (δqs k.castSucc.succ)) +
        (∑ k : Fin M,
          (fderiv ℝ (fun w ↦ Ld (qs k.castSucc.castSucc) (qs k.castSucc.succ)
              (Function.update (fastSlice qf k.castSucc) (Fin.last (p' + 1)) w))
              (fastSlice qf k.castSucc (Fin.last (p' + 1))) +
            fderiv ℝ (fun w ↦ Ld (qs k.succ.castSucc) (qs k.succ.succ)
              (Function.update (fastSlice qf k.succ) 0 w)) (fastSlice qf k.succ 0) +
            ffPlus k.castSucc (Fin.last p') + ffMinus k.succ 0)
            (fastSlice δqf k.castSucc (Fin.last (p' + 1)))) +
        ∑ k : Fin (M + 1), ∑ m' : Fin p',
          (fderiv ℝ (fun w ↦ Ld (qs k.castSucc) (qs k.succ)
              (Function.update (fastSlice qf k) m'.castSucc.succ w))
              (fastSlice qf k m'.castSucc.succ) +
            ffPlus k m'.castSucc + ffMinus k m'.succ)
            (fastSlice δqf k m'.castSucc.succ)) -
       multirateVirtualWork fsMinus fsPlus ffMinus ffPlus δqs δqf) 0 := by
  have h := hasDerivAt_multirateActionSum fsMinus fsPlus ffMinus ffPlus qs δqs qf δqf hLd
  rw [hfix.1, hfix.2.1, hfix.2.2.1, hfix.2.2.2] at h
  simpa using h

private lemma sum_fin_single_slow {E_s : Type*} [NormedAddCommGroup E_s] [NormedSpace ℝ E_s]
    {M : ℕ} (F : Fin M → StrongDual ℝ E_s)
    {k : Fin (M + 1)} (hk : k.1 + 1 < M + 1) (vs : E_s) :
    (∑ r : Fin M, F r ((Pi.single k.succ vs : Fin (M + 2) → E_s) r.castSucc.succ)) =
      F ⟨k.1, by omega⟩ vs := by
  let r₀ : Fin M := ⟨k.1, by omega⟩
  rw [Finset.sum_eq_single r₀]
  · rw [(Fin.ext rfl : r₀.castSucc.succ = k.succ), Pi.single_eq_same]
  · intro r _ hr
    have hne : r.castSucc.succ ≠ k.succ := fun h ↦
      hr (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    rw [Pi.single_eq_of_ne hne, map_zero]
  · intro hr0
    exact absurd (Finset.mem_univ r₀) hr0

private lemma sum_fin_single_fast_boundary {E_f : Type*} [NormedAddCommGroup E_f]
    [NormedSpace ℝ E_f] {M p' : ℕ} (F : Fin M → StrongDual ℝ E_f)
    {k : Fin (M + 1)} (hk : k.1 + 1 < M + 1) (vf : E_f) :
    let idx : Fin ((M + 1) * (p' + 1) + 1) := ⟨(k.1 + 1) * (p' + 1), by nlinarith [hk]⟩
    (∑ r : Fin M, F r (fastSlice (Pi.single idx vf : Fin ((M + 1) * (p' + 1) + 1) → E_f)
      r.castSucc (Fin.last (p' + 1)))) = F ⟨k.1, by omega⟩ vf := by
  intro idx
  let r₀ : Fin M := ⟨k.1, by omega⟩
  rw [Finset.sum_eq_single r₀]
  · have hidx : (⟨r₀.castSucc.1 * (p' + 1) + (Fin.last (p' + 1)).1,
        by nlinarith [r₀.castSucc.isLt, (Fin.last (p' + 1)).isLt]⟩ :
        Fin ((M + 1) * (p' + 1) + 1)) = idx := by
      ext; dsimp [r₀, idx]; ring
    simp only [fastSlice_def, hidx, Pi.single_eq_same]; rfl
  · intro r _ hr
    have hne : (⟨r.castSucc.1 * (p' + 1) + (Fin.last (p' + 1)).1,
        by nlinarith [r.castSucc.isLt, (Fin.last (p' + 1)).isLt]⟩ :
        Fin ((M + 1) * (p' + 1) + 1)) ≠ idx := by
      intro heq
      have hval : r.1 * (p' + 1) + (p' + 1) = (k.1 + 1) * (p' + 1) := congrArg Fin.val heq
      exact hr (Fin.ext (Nat.mul_right_cancel (Nat.succ_pos p') (by linarith)))
    simp only [fastSlice_def, Pi.single_eq_of_ne hne, map_zero]
  · intro hr0
    exact absurd (Finset.mem_univ r₀) hr0

private lemma sum_fin_single_fast_boundary_micro_zero {E_f : Type*} [NormedAddCommGroup E_f]
    [NormedSpace ℝ E_f] {M p' : ℕ} (G : Fin (M + 1) → Fin p' → StrongDual ℝ E_f)
    {k : Fin (M + 1)} (hk : k.1 + 1 < M + 1) (vf : E_f) :
    let idx : Fin ((M + 1) * (p' + 1) + 1) := ⟨(k.1 + 1) * (p' + 1), by nlinarith [hk]⟩
    (∑ r : Fin (M + 1), ∑ m' : Fin p',
      G r m' (fastSlice (Pi.single idx vf : Fin ((M + 1) * (p' + 1) + 1) → E_f)
        r m'.castSucc.succ)) = 0 := by
  intro idx
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun m' _ ↦ ?_
  have hne : (⟨r.1 * (p' + 1) + m'.castSucc.succ.1,
      by nlinarith [r.isLt, m'.castSucc.succ.isLt]⟩ :
      Fin ((M + 1) * (p' + 1) + 1)) ≠ idx := by
    intro heq
    have hval : r.1 * (p' + 1) + (m'.1 + 1) = (k.1 + 1) * (p' + 1) := congrArg Fin.val heq
    have hm' : m'.1 < p' := m'.isLt
    by_cases hrk : r.1 ≤ k.1
    · have : r.1 * (p' + 1) ≤ k.1 * (p' + 1) := Nat.mul_le_mul_right _ hrk
      nlinarith
    · have : (k.1 + 1) * (p' + 1) ≤ r.1 * (p' + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
  simp only [fastSlice_def, Pi.single_eq_of_ne hne, map_zero]

private lemma sum_fin_single_fast_micro {E_f : Type*} [NormedAddCommGroup E_f]
    [NormedSpace ℝ E_f] {M p' : ℕ} (G : Fin (M + 1) → Fin p' → StrongDual ℝ E_f)
    (k : Fin (M + 1)) (m' : Fin p') (vf : E_f) :
    let idx : Fin ((M + 1) * (p' + 1) + 1) :=
      ⟨k.1 * (p' + 1) + (m'.1 + 1), by nlinarith [k.isLt, m'.isLt]⟩
    (∑ r : Fin (M + 1), ∑ s' : Fin p',
      G r s' (fastSlice (Pi.single idx vf : Fin ((M + 1) * (p' + 1) + 1) → E_f)
        r s'.castSucc.succ)) = G k m' vf := by
  intro idx
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single m']
    · simp only [fastSlice_def, idx, Fin.val_succ, Fin.val_castSucc, Pi.single_eq_same]
    · intro s' _ hs'
      have hne : (⟨k.1 * (p' + 1) + s'.castSucc.succ.1,
          by nlinarith [k.isLt, s'.castSucc.succ.isLt]⟩ :
          Fin ((M + 1) * (p' + 1) + 1)) ≠ idx := by
        intro heq
        have hval : k.1 * (p' + 1) + (s'.1 + 1) = k.1 * (p' + 1) + (m'.1 + 1) :=
          congrArg Fin.val heq
        exact hs' (Fin.ext (by omega))
      simp only [fastSlice_def, Pi.single_eq_of_ne hne, map_zero]
    · intro hm0; exact absurd (Finset.mem_univ m') hm0
  · intro r _ hr
    refine Finset.sum_eq_zero fun s' _ ↦ ?_
    have hne : (⟨r.1 * (p' + 1) + s'.castSucc.succ.1,
        by nlinarith [r.isLt, s'.castSucc.succ.isLt]⟩ :
        Fin ((M + 1) * (p' + 1) + 1)) ≠ idx := by
      intro heq
      have hval : r.1 * (p' + 1) + (s'.1 + 1) = k.1 * (p' + 1) + (m'.1 + 1) :=
        congrArg Fin.val heq
      have hs' : s'.1 < p' := s'.isLt
      have hm' : m'.1 < p' := m'.isLt
      by_cases hrk : r.1 < k.1
      · have : (r.1 + 1) * (p' + 1) ≤ k.1 * (p' + 1) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      · have : (k.1 + 1) * (p' + 1) ≤ r.1 * (p' + 1) :=
          Nat.mul_le_mul_right _
            (Nat.lt_of_le_of_ne (Nat.not_lt.mp hrk) (fun h ↦ hr (Fin.ext h.symm)))
        nlinarith
    simp only [fastSlice_def, Pi.single_eq_of_ne hne, map_zero]
  · intro hk0; exact absurd (Finset.mem_univ k) hk0

/-- Discrete Multirate Lagrange–d'Alembert Principle: under Fréchet differentiability of `Ld` on
each macro step, stationarity of `multirateActionSum` plus `multirateVirtualWork` under all
multirate fixed-endpoint variations is equivalent to `IsMultirateForcedEulerLagrange`. -/
theorem isStationary_multirateLagrangeDAlembert_iff {E_s E_f : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] [NormedAddCommGroup E_f] [NormedSpace ℝ E_f]
    {n_s p : ℕ} (hp : 0 < p) {Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ}
    {fsMinus fsPlus : Fin n_s → StrongDual ℝ E_s}
    {ffMinus ffPlus : Fin n_s → Fin p → StrongDual ℝ E_f}
    {qs : Fin (n_s + 1) → E_s} {qf : Fin (n_s * p + 1) → E_f}
    (hLd : ∀ k : Fin n_s,
      DifferentiableAt ℝ (fun t : E_s × E_s × (Fin (p + 1) → E_f) ↦ Ld t.1 t.2.1 t.2.2)
        (qs k.castSucc, qs k.succ, fastSlice qf k)) :
    (∀ (δqs : Fin (n_s + 1) → E_s) (δqf : Fin (n_s * p + 1) → E_f),
      IsMultirateFixedEndpointVariation δqs δqf →
        HasDerivAt
          (fun ε : ℝ ↦
            multirateActionSum Ld (fun i ↦ qs i + ε • δqs i) (fun j ↦ qf j + ε • δqf j))
          (-multirateVirtualWork fsMinus fsPlus ffMinus ffPlus δqs δqf) 0) ↔
      IsMultirateForcedEulerLagrange hp Ld fsMinus fsPlus ffMinus ffPlus qs qf := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  cases n_s with
  | zero =>
    refine ⟨fun _ ↦ ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩,
      fun _ _ _ _ ↦ ?_⟩
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | succ M =>
    have hfixVar := fun (δqs : Fin (M + 2) → E_s) (δqf : Fin ((M + 1) * (p' + 1) + 1) → E_f)
        (hfix : IsMultirateFixedEndpointVariation δqs δqf) ↦
      hasDerivAt_multirateActionSum_of_isMultirateFixedEndpointVariation
        fsMinus fsPlus ffMinus ffPlus qs δqs qf δqf hLd hfix
    constructor
    · intro hstat
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k m hm ↦ ?_⟩
      · ext vs
        have hfix := isMultirateFixedEndpointVariation_singleSlow (E_f := E_f) (n_s := M + 1)
          (p := p' + 1) (i := k.succ) (Nat.succ_pos k.1) hk vs
        have heq := (hfixVar _ _ hfix).unique (hstat _ _ hfix)
        have hzero : _ = (0 : ℝ) := (sub_eq_iff_eq_add.mp heq).trans (neg_add_cancel _)
        rw [sum_fin_single_slow _ hk vs] at hzero
        simp only [fastSlice_zero_fun, map_zero, Finset.sum_const_zero, add_zero,
          Fin.castSucc_mk, Fin.succ_mk] at hzero
        exact hzero
      · ext vf
        let idx : Fin ((M + 1) * (p' + 1) + 1) :=
          ⟨(k.1 + 1) * (p' + 1), by nlinarith [hk]⟩
        have hfix := isMultirateFixedEndpointVariation_singleFast (E_s := E_s) (n_s := M + 1)
          (p := p' + 1) (j := idx) (Nat.mul_pos (Nat.succ_pos k.1) (Nat.succ_pos p'))
          (Nat.mul_lt_mul_of_pos_right hk (Nat.succ_pos p')) vf
        have heq := (hfixVar _ _ hfix).unique (hstat _ _ hfix)
        have hzero : _ = (0 : ℝ) := (sub_eq_iff_eq_add.mp heq).trans (neg_add_cancel _)
        rw [sum_fin_single_fast_boundary _ hk vf,
          sum_fin_single_fast_boundary_micro_zero _ hk vf] at hzero
        simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, zero_add, add_zero,
          Fin.castSucc_mk, Fin.succ_mk] at hzero
        have h4 : (⟨p' + 1 - 1, Nat.sub_lt (Nat.succ_pos p') zero_lt_one⟩ : Fin (p' + 1)) =
            Fin.last p' := Fin.ext (by simp)
        have h5 : (⟨0, hp⟩ : Fin (p' + 1)) = 0 := rfl
        rw [h4, h5]
        exact hzero
      · ext vf
        let m' : Fin p' := ⟨m.1, by omega⟩
        let idx : Fin ((M + 1) * (p' + 1) + 1) :=
          ⟨k.1 * (p' + 1) + (m'.1 + 1), by nlinarith [k.isLt, m'.isLt]⟩
        have hidxn : idx.1 < (M + 1) * (p' + 1) := by
          have : (k.1 + 1) * (p' + 1) ≤ (M + 1) * (p' + 1) := Nat.mul_le_mul_right _ k.isLt
          dsimp [idx, m']; linarith [hm]
        have hfix := isMultirateFixedEndpointVariation_singleFast (E_s := E_s) (n_s := M + 1)
          (p := p' + 1) (j := idx) (by dsimp [idx]; omega) hidxn vf
        have heq := (hfixVar _ _ hfix).unique (hstat _ _ hfix)
        have hzero : _ = (0 : ℝ) := (sub_eq_iff_eq_add.mp heq).trans (neg_add_cancel _)
        rw [sum_fin_single_fast_micro _ k m' vf] at hzero
        have hs2 : (∑ r : Fin M,
            (fderiv ℝ (fun w ↦ Ld (qs r.castSucc.castSucc) (qs r.castSucc.succ)
                (Function.update (fastSlice qf r.castSucc) (Fin.last (p' + 1)) w))
                (fastSlice qf r.castSucc (Fin.last (p' + 1))) +
              fderiv ℝ (fun w ↦ Ld (qs r.succ.castSucc) (qs r.succ.succ)
                (Function.update (fastSlice qf r.succ) 0 w)) (fastSlice qf r.succ 0) +
              ffPlus r.castSucc (Fin.last p') + ffMinus r.succ 0)
              (fastSlice (Pi.single idx vf) r.castSucc (Fin.last (p' + 1)))) = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hne : (⟨r.castSucc.1 * (p' + 1) + (Fin.last (p' + 1)).1,
              by nlinarith [r.castSucc.isLt, (Fin.last (p' + 1)).isLt]⟩ :
              Fin ((M + 1) * (p' + 1) + 1)) ≠ idx := by
            intro heq'
            have hval : r.1 * (p' + 1) + (p' + 1) = k.1 * (p' + 1) + (m'.1 + 1) :=
              congrArg Fin.val heq'
            have hm' : m'.1 < p' := m'.isLt
            by_cases hrk : r.1 < k.1
            · have : (r.1 + 1) * (p' + 1) ≤ k.1 * (p' + 1) := Nat.mul_le_mul_right _ (by omega)
              nlinarith
            · have : k.1 * (p' + 1) ≤ r.1 * (p' + 1) :=
                Nat.mul_le_mul_right _ (Nat.not_lt.mp hrk)
              nlinarith
          simp only [fastSlice_def, Pi.single_eq_of_ne hne, map_zero]
        simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, hs2, zero_add] at hzero
        have hm1 : m = m'.castSucc := Fin.ext rfl
        have hm2 : (⟨m.1 + 1, hm⟩ : Fin (p' + 1)) = m'.succ := Fin.ext rfl
        rw [hm2, hm1]
        exact hzero
    · rintro ⟨hslow, hfbnd, hfmic⟩ δqs δqf hfix
      convert hfixVar δqs δqf hfix using 1
      have hs1 : (∑ k : Fin M,
          (fderiv ℝ (fun y ↦ Ld (qs k.castSucc.castSucc) y (fastSlice qf k.castSucc))
              (qs k.castSucc.succ) +
            fderiv ℝ (fun x ↦ Ld x (qs k.succ.succ) (fastSlice qf k.succ))
              (qs k.castSucc.succ) +
            fsPlus k.castSucc + fsMinus k.succ) (δqs k.castSucc.succ)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk := hslow k.castSucc (by simp only [Fin.val_castSucc]; omega)
        have h1 : (⟨k.castSucc.1 + 1, by simp only [Fin.val_castSucc]; omega⟩ : Fin (M + 1)) =
            k.succ := Fin.ext rfl
        have h2 : (⟨k.castSucc.1 + 2, by simp only [Fin.val_castSucc]; omega⟩ : Fin (M + 2)) =
            k.succ.succ := Fin.ext rfl
        rw [h1, h2] at hk
        exact congrArg (fun L : StrongDual ℝ E_s ↦ L (δqs k.castSucc.succ)) hk
      have hs2 : (∑ k : Fin M,
          (fderiv ℝ (fun w ↦ Ld (qs k.castSucc.castSucc) (qs k.castSucc.succ)
              (Function.update (fastSlice qf k.castSucc) (Fin.last (p' + 1)) w))
              (fastSlice qf k.castSucc (Fin.last (p' + 1))) +
            fderiv ℝ (fun w ↦ Ld (qs k.succ.castSucc) (qs k.succ.succ)
              (Function.update (fastSlice qf k.succ) 0 w)) (fastSlice qf k.succ 0) +
            ffPlus k.castSucc (Fin.last p') + ffMinus k.succ 0)
            (fastSlice δqf k.castSucc (Fin.last (p' + 1)))) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk := hfbnd k.castSucc (by simp only [Fin.val_castSucc]; omega)
        have h1 : (⟨k.castSucc.1 + 1, by simp only [Fin.val_castSucc]; omega⟩ : Fin (M + 1)) =
            k.succ := Fin.ext rfl
        have h1' : (⟨k.castSucc.1 + 1, by simp only [Fin.val_castSucc]; omega⟩ : Fin (M + 2)) =
            k.succ.castSucc := Fin.ext rfl
        have h2 : (⟨k.castSucc.1 + 2, by simp only [Fin.val_castSucc]; omega⟩ : Fin (M + 2)) =
            k.succ.succ := Fin.ext rfl
        have hlast : (⟨p' + 1 - 1, Nat.sub_lt (Nat.succ_pos p') zero_lt_one⟩ : Fin (p' + 1)) =
            Fin.last p' := Fin.ext (by simp)
        rw [h1, h1', h2, hlast] at hk
        exact congrArg
          (fun L : StrongDual ℝ E_f ↦ L (fastSlice δqf k.castSucc (Fin.last (p' + 1)))) hk
      have hs3 : (∑ k : Fin (M + 1), ∑ m' : Fin p',
          (fderiv ℝ (fun w ↦ Ld (qs k.castSucc) (qs k.succ)
              (Function.update (fastSlice qf k) m'.castSucc.succ w))
              (fastSlice qf k m'.castSucc.succ) +
            ffPlus k m'.castSucc + ffMinus k m'.succ)
            (fastSlice δqf k m'.castSucc.succ)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun m' _ ↦ ?_
        have hm := hfmic k m'.castSucc (by simp only [Fin.val_castSucc]; omega)
        have h1 : (⟨m'.castSucc.1 + 1, by simp only [Fin.val_castSucc]; omega⟩ : Fin (p' + 1)) =
            m'.succ := Fin.ext rfl
        rw [h1] at hm
        exact congrArg
          (fun L : StrongDual ℝ E_f ↦ L (fastSlice δqf k m'.castSucc.succ)) hm
      rw [hs1, hs2, hs3]; ring

/-- Equivalence between `IsMultirateForcedEulerLagrange` and interior slow and macro-boundary
fast discrete momentum matching together with interior micro equations. -/
theorem isMultirateForcedEulerLagrange_iff_momentum_matching {E_s E_f : Type*}
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] [NormedAddCommGroup E_f] [NormedSpace ℝ E_f]
    {n_s p : ℕ} (hp : 0 < p) (Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ)
    (fsMinus fsPlus : Fin n_s → StrongDual ℝ E_s)
    (ffMinus ffPlus : Fin n_s → Fin p → StrongDual ℝ E_f)
    (qs : Fin (n_s + 1) → E_s) (qf : Fin (n_s * p + 1) → E_f) :
    IsMultirateForcedEulerLagrange hp Ld fsMinus fsPlus ffMinus ffPlus qs qf ↔
      (∀ (k : Fin n_s) (hk : k.1 + 1 < n_s),
        multirateMomentumSPlus Ld (fsPlus k) (qs k.castSucc) (qs k.succ) (fastSlice qf k) =
          multirateMomentumSMinus Ld (fsMinus ⟨k.1 + 1, hk⟩) (qs ⟨k.1 + 1, by omega⟩)
            (qs ⟨k.1 + 2, by omega⟩) (fastSlice qf ⟨k.1 + 1, hk⟩)) ∧
      (∀ (k : Fin n_s) (hk : k.1 + 1 < n_s),
        multirateMomentumFLastPlus Ld (ffPlus k ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩)
            (qs k.castSucc) (qs k.succ) (fastSlice qf k) =
          multirateMomentumFZeroMinus Ld (ffMinus ⟨k.1 + 1, hk⟩ ⟨0, hp⟩)
            (qs ⟨k.1 + 1, by omega⟩) (qs ⟨k.1 + 2, by omega⟩) (fastSlice qf ⟨k.1 + 1, hk⟩)) ∧
      (∀ (k : Fin n_s) (m : Fin p) (hm : m.1 + 1 < p),
        fderiv ℝ (fun w ↦ Ld (qs k.castSucc) (qs k.succ)
          (Function.update (fastSlice qf k) m.succ w)) (fastSlice qf k m.succ) +
          ffPlus k m + ffMinus k ⟨m.1 + 1, hm⟩ = 0) := by
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · refine forall₂_congr fun k hk ↦ ?_
    have hsucc : (⟨k.1 + 1, by omega⟩ : Fin (n_s + 1)) = k.succ := Fin.ext rfl
    rw [← sub_eq_zero, hsucc]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext v
    · have hv := congrArg (fun L : StrongDual ℝ E_s ↦ L v) h
      simp only [multirateMomentumSPlus_apply, multirateMomentumSMinus_apply,
        add_apply, sub_apply, zero_apply] at hv ⊢
      linarith
    · have hv := congrArg (fun L : StrongDual ℝ E_s ↦ L v) h
      simp only [multirateMomentumSPlus_apply, multirateMomentumSMinus_apply,
        add_apply, sub_apply, zero_apply] at hv ⊢
      linarith
  · refine forall₂_congr fun k hk ↦ ?_
    have hsucc : (⟨k.1 + 1, by omega⟩ : Fin (n_s + 1)) = k.succ := Fin.ext rfl
    rw [← sub_eq_zero, hsucc]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext v
    · have hv := congrArg (fun L : StrongDual ℝ E_f ↦ L v) h
      simp only [multirateMomentumFLastPlus_apply, multirateMomentumFZeroMinus_apply,
        add_apply, sub_apply, zero_apply] at hv ⊢
      linarith
    · have hv := congrArg (fun L : StrongDual ℝ E_f ↦ L v) h
      simp only [multirateMomentumFLastPlus_apply, multirateMomentumFZeroMinus_apply,
        add_apply, sub_apply, zero_apply] at hv ⊢
      linarith

end MultirateEulerLagrange

/-! ### 3. Discrete Forced Noether's Theorem -/

section MultirateNoether

variable {E_s E_f : Type*} [NormedAddCommGroup E_s] [NormedSpace ℝ E_s]
  [NormedAddCommGroup E_f] [NormedSpace ℝ E_f]

/-- One-step discrete forced Noether balance law: if `(vs, vf)` is an infinitesimal translational
symmetry of `Ld` on macro step `k` along a solution `(qs, qf)` of
`IsMultirateForcedEulerLagrange`, then the change in paired discrete momentum across macro step `k`
equals the total external virtual work along `(vs, vf)` on macro step `k`. -/
theorem multirate_forced_noether_step {n_s p : ℕ} (hp : 0 < p)
    {Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ}
    {fsMinus fsPlus : Fin n_s → StrongDual ℝ E_s}
    {ffMinus ffPlus : Fin n_s → Fin p → StrongDual ℝ E_f}
    {qs : Fin (n_s + 1) → E_s} {qf : Fin (n_s * p + 1) → E_f}
    (hel : IsMultirateForcedEulerLagrange hp Ld fsMinus fsPlus ffMinus ffPlus qs qf)
    (k : Fin n_s)
    (hLd : DifferentiableAt ℝ (fun t : E_s × E_s × (Fin (p + 1) → E_f) ↦ Ld t.1 t.2.1 t.2.2)
      (qs k.castSucc, qs k.succ, fastSlice qf k))
    (vs : E_s) (vf : E_f)
    (hsym : HasDerivAt
      (fun ε : ℝ ↦
        Ld (qs k.castSucc + ε • vs) (qs k.succ + ε • vs)
          (fun m ↦ fastSlice qf k m + ε • vf)) 0 0) :
    (multirateMomentumSPlus Ld (fsPlus k) (qs k.castSucc) (qs k.succ) (fastSlice qf k) vs +
      multirateMomentumFLastPlus Ld (ffPlus k ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩)
        (qs k.castSucc) (qs k.succ) (fastSlice qf k) vf) -
    (multirateMomentumSMinus Ld (fsMinus k) (qs k.castSucc) (qs k.succ) (fastSlice qf k) vs +
      multirateMomentumFZeroMinus Ld (ffMinus k ⟨0, hp⟩)
        (qs k.castSucc) (qs k.succ) (fastSlice qf k) vf) =
    (fsMinus k vs + fsPlus k vs) + ∑ m : Fin p, (ffMinus k m vf + ffPlus k m vf) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h0 := (hasDerivAt_macro_step vs vs (fun _ : Fin (p' + 2) ↦ vf) hLd).unique hsym
  rw [step_fast_sum_split] at h0
  have hwork := step_virtualWork_by_parts (ffMinus k) (ffPlus k) (fun _ : Fin (p' + 2) ↦ vf)
  have hmic : (∑ m' : Fin p',
      (fderiv ℝ (fun w ↦ Ld (qs k.castSucc) (qs k.succ)
          (Function.update (fastSlice qf k) m'.castSucc.succ w))
          (fastSlice qf k m'.castSucc.succ) vf +
        (ffPlus k m'.castSucc + ffMinus k m'.succ) vf)) = 0 := by
    refine Finset.sum_eq_zero fun m' _ ↦ ?_
    have hm := hel.2.2 k m'.castSucc (by simp only [Fin.val_castSucc]; omega)
    have hm'Eq : (⟨m'.castSucc.1 + 1, by simp only [Fin.val_castSucc]; omega⟩ : Fin (p' + 1)) =
        m'.succ := Fin.ext rfl
    rw [hm'Eq] at hm
    have hmv := congrArg (fun L : StrongDual ℝ E_f ↦ L vf) hm
    simp only [add_apply, zero_apply] at hmv ⊢
    linarith
  rw [Finset.sum_add_distrib] at hmic
  simp only [add_apply] at hmic hwork
  simp only [multirateMomentumSPlus_apply, multirateMomentumFLastPlus_apply,
    multirateMomentumSMinus_apply, multirateMomentumFZeroMinus_apply]
  have hp_last : (⟨p' + 1 - 1, Nat.sub_lt (Nat.succ_pos p') zero_lt_one⟩ : Fin (p' + 1)) =
      Fin.last p' := Fin.ext (by simp)
  have hlastp : (Fin.last p'.succ : Fin (p' + 2)) = Fin.last (p' + 1) := rfl
  have h0p : (⟨0, hp⟩ : Fin (p' + 1)) = 0 := rfl
  rw [hp_last, hlastp, h0p, hwork]
  linarith

/-- Telescoping discrete forced Noether balance law across macro steps `0, ..., K`: if `(vs, vf)`
is an infinitesimal translational symmetry of `Ld` on every macro step `i ≤ K` along a solution
`(qs, qf)` of `IsMultirateForcedEulerLagrange`, then the net momentum change from step `0` to
step `K` equals the accumulated external virtual work over `i : Fin (K.1 + 1)`. -/
theorem multirate_forced_noether_telescoping {n_s p : ℕ} (hp : 0 < p)
    {Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ}
    {fsMinus fsPlus : Fin n_s → StrongDual ℝ E_s}
    {ffMinus ffPlus : Fin n_s → Fin p → StrongDual ℝ E_f}
    {qs : Fin (n_s + 1) → E_s} {qf : Fin (n_s * p + 1) → E_f}
    (hel : IsMultirateForcedEulerLagrange hp Ld fsMinus fsPlus ffMinus ffPlus qs qf)
    (hLd : ∀ k : Fin n_s,
      DifferentiableAt ℝ (fun t : E_s × E_s × (Fin (p + 1) → E_f) ↦ Ld t.1 t.2.1 t.2.2)
        (qs k.castSucc, qs k.succ, fastSlice qf k))
    (vs : E_s) (vf : E_f)
    (hsym : ∀ k : Fin n_s, HasDerivAt
      (fun ε : ℝ ↦
        Ld (qs k.castSucc + ε • vs) (qs k.succ + ε • vs)
          (fun m ↦ fastSlice qf k m + ε • vf)) 0 0)
    (K : Fin n_s) :
    let k0 : Fin n_s := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) K.isLt⟩
    (multirateMomentumSPlus Ld (fsPlus K) (qs K.castSucc) (qs K.succ) (fastSlice qf K) vs +
      multirateMomentumFLastPlus Ld (ffPlus K ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩)
        (qs K.castSucc) (qs K.succ) (fastSlice qf K) vf) -
    (multirateMomentumSMinus Ld (fsMinus k0) (qs k0.castSucc) (qs k0.succ) (fastSlice qf k0) vs +
      multirateMomentumFZeroMinus Ld (ffMinus k0 ⟨0, hp⟩)
        (qs k0.castSucc) (qs k0.succ) (fastSlice qf k0) vf) =
    ∑ i : Fin (K.1 + 1),
      let ki : Fin n_s := ⟨i.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) K.isLt⟩
      (fsMinus ki vs + fsPlus ki vs) + ∑ m : Fin p, (ffMinus ki m vf + ffPlus ki m vf) := by
  intro k0
  obtain ⟨hms, hmf, _⟩ :=
    (isMultirateForcedEulerLagrange_iff_momentum_matching hp Ld fsMinus fsPlus ffMinus ffPlus
      qs qf).mp hel
  let PPlus : Fin n_s → ℝ := fun r ↦
    multirateMomentumSPlus Ld (fsPlus r) (qs r.castSucc) (qs r.succ) (fastSlice qf r) vs +
      multirateMomentumFLastPlus Ld (ffPlus r ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩)
        (qs r.castSucc) (qs r.succ) (fastSlice qf r) vf
  let PMinus : Fin n_s → ℝ := fun r ↦
    multirateMomentumSMinus Ld (fsMinus r) (qs r.castSucc) (qs r.succ) (fastSlice qf r) vs +
      multirateMomentumFZeroMinus Ld (ffMinus r ⟨0, hp⟩)
        (qs r.castSucc) (qs r.succ) (fastSlice qf r) vf
  let W : Fin n_s → ℝ := fun r ↦
    (fsMinus r vs + fsPlus r vs) + ∑ m : Fin p, (ffMinus r m vf + ffPlus r m vf)
  have hstep : ∀ r : Fin n_s, PPlus r - PMinus r = W r := fun r ↦
    multirate_forced_noether_step hp hel r (hLd r) vs vf (hsym r)
  have hmatch : ∀ (r : Fin n_s) (hr : r.1 + 1 < n_s), PPlus r = PMinus ⟨r.1 + 1, hr⟩ := by
    intro r hr
    have h1 := hms r hr
    have h2 := hmf r hr
    change multirateMomentumSPlus Ld (fsPlus r) (qs r.castSucc) (qs r.succ) (fastSlice qf r) vs +
        multirateMomentumFLastPlus Ld (ffPlus r ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩)
          (qs r.castSucc) (qs r.succ) (fastSlice qf r) vf =
      multirateMomentumSMinus Ld (fsMinus ⟨r.1 + 1, hr⟩) (qs ⟨r.1 + 1, by omega⟩)
          (qs ⟨r.1 + 2, by omega⟩) (fastSlice qf ⟨r.1 + 1, hr⟩) vs +
        multirateMomentumFZeroMinus Ld (ffMinus ⟨r.1 + 1, hr⟩ ⟨0, hp⟩)
          (qs ⟨r.1 + 1, by omega⟩) (qs ⟨r.1 + 2, by omega⟩) (fastSlice qf ⟨r.1 + 1, hr⟩) vf
    rw [h1, h2]
  suffices hmain : ∀ (m : ℕ) (hm : m < n_s),
      PPlus ⟨m, hm⟩ - PMinus k0 =
        ∑ i : Fin (m + 1), W ⟨i.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) hm⟩ from
    hmain K.1 K.isLt
  intro m
  induction m with
  | zero =>
    intro hm; rw [Fin.sum_univ_one]; exact hstep ⟨0, hm⟩
  | succ m ih =>
    intro hm
    have hm' : m < n_s := Nat.lt_of_succ_lt hm
    rw [Fin.sum_univ_castSucc]
    have hlast : (⟨(Fin.last (m + 1)).1,
        Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Fin.last (m + 1)).isLt) hm⟩ : Fin n_s) =
        ⟨m + 1, hm⟩ := Fin.ext (Fin.val_last (m + 1))
    rw [hlast]
    have hsumEq : (∑ i : Fin (m + 1),
        W ⟨i.castSucc.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.castSucc.isLt) hm⟩) =
        ∑ i : Fin (m + 1), W ⟨i.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) hm'⟩ :=
      Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hsumEq]
    have hprev := ih hm'
    have hs := hstep ⟨m + 1, hm⟩
    have hmEq := hmatch ⟨m, hm'⟩ hm
    linarith

/-- Unforced discrete Noether conservation law: when external forces have zero net pairing with
`(vs, vf)` on every macro step, the paired discrete momentum along `(vs, vf)` is invariant across
all macro steps `K : Fin n_s`. -/
theorem multirate_forced_noether_conservation {n_s p : ℕ} (hp : 0 < p)
    {Ld : E_s → E_s → (Fin (p + 1) → E_f) → ℝ}
    {fsMinus fsPlus : Fin n_s → StrongDual ℝ E_s}
    {ffMinus ffPlus : Fin n_s → Fin p → StrongDual ℝ E_f}
    {qs : Fin (n_s + 1) → E_s} {qf : Fin (n_s * p + 1) → E_f}
    (hel : IsMultirateForcedEulerLagrange hp Ld fsMinus fsPlus ffMinus ffPlus qs qf)
    (hLd : ∀ k : Fin n_s,
      DifferentiableAt ℝ (fun t : E_s × E_s × (Fin (p + 1) → E_f) ↦ Ld t.1 t.2.1 t.2.2)
        (qs k.castSucc, qs k.succ, fastSlice qf k))
    (vs : E_s) (vf : E_f)
    (hsym : ∀ k : Fin n_s, HasDerivAt
      (fun ε : ℝ ↦
        Ld (qs k.castSucc + ε • vs) (qs k.succ + ε • vs)
          (fun m ↦ fastSlice qf k m + ε • vf)) 0 0)
    (hwork0 : ∀ k : Fin n_s,
      (fsMinus k vs + fsPlus k vs) + ∑ m : Fin p, (ffMinus k m vf + ffPlus k m vf) = 0)
    (K : Fin n_s) :
    let k0 : Fin n_s := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) K.isLt⟩
    multirateMomentumSPlus Ld (fsPlus K) (qs K.castSucc) (qs K.succ) (fastSlice qf K) vs +
      multirateMomentumFLastPlus Ld (ffPlus K ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩)
        (qs K.castSucc) (qs K.succ) (fastSlice qf K) vf =
    multirateMomentumSMinus Ld (fsMinus k0) (qs k0.castSucc) (qs k0.succ) (fastSlice qf k0) vs +
      multirateMomentumFZeroMinus Ld (ffMinus k0 ⟨0, hp⟩)
        (qs k0.castSucc) (qs k0.succ) (fastSlice qf k0) vf := by
  have htel := multirate_forced_noether_telescoping hp hel hLd vs vf hsym K
  have hsum0 : (∑ i : Fin (K.1 + 1),
      let ki : Fin n_s := ⟨i.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) K.isLt⟩
      (fsMinus ki vs + fsPlus ki vs) + ∑ m : Fin p, (ffMinus ki m vf + ffPlus ki m vf)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hwork0 _
  exact sub_eq_zero.mp (htel.trans hsum0)

end MultirateNoether

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma fderiv_real_eq_smul_id (f : ℝ → ℝ) (x : ℝ) :
    fderiv ℝ f x = deriv f x • ContinuousLinearMap.id ℝ ℝ := by
  ext; simp

private noncomputable def freeDecoupledLagrangian (p : ℕ) (cs cf : ℝ)
    (x y : ℝ) (u : Fin (p + 1) → ℝ) : ℝ :=
  cs * (y - x) ^ 2 + ∑ m : Fin p, cf * (u m.succ - u m.castSucc) ^ 2

private lemma fderiv_freeDecoupled_left (p : ℕ) (cs cf : ℝ) (x y : ℝ) (u : Fin (p + 1) → ℝ) :
    fderiv ℝ (fun s ↦ freeDecoupledLagrangian p cs cf s y u) x =
      (-2 * cs * (y - x)) • ContinuousLinearMap.id ℝ ℝ := by
  rw [fderiv_real_eq_smul_id]
  have h := ((((hasDerivAt_id' x).const_sub y).fun_pow 2).const_mul cs).add_const
    (∑ m : Fin p, cf * (u m.succ - u m.castSucc) ^ 2)
  change deriv (fun s ↦ cs * (y - s) ^ 2 + _) x • _ = _
  rw [h.deriv]; congr 1; ring

private lemma fderiv_freeDecoupled_right (p : ℕ) (cs cf : ℝ) (x y : ℝ) (u : Fin (p + 1) → ℝ) :
    fderiv ℝ (fun s ↦ freeDecoupledLagrangian p cs cf x s u) y =
      (2 * cs * (y - x)) • ContinuousLinearMap.id ℝ ℝ := by
  rw [fderiv_real_eq_smul_id]
  have h := ((((hasDerivAt_id' y).sub_const x).fun_pow 2).const_mul cs).add_const
    (∑ m : Fin p, cf * (u m.succ - u m.castSucc) ^ 2)
  change deriv (fun s ↦ cs * (s - x) ^ 2 + _) y • _ = _
  rw [h.deriv]; congr 1; ring

private lemma fderiv_freeDecoupled_fast_zero {p' : ℕ} (cs cf : ℝ) (x y : ℝ)
    (u : Fin (p' + 2) → ℝ) :
    fderiv ℝ (fun w ↦ freeDecoupledLagrangian (p' + 1) cs cf x y (Function.update u 0 w)) (u 0) =
      (-2 * cf * (u 1 - u 0)) • ContinuousLinearMap.id ℝ ℝ := by
  have hfun : (fun w ↦ freeDecoupledLagrangian (p' + 1) cs cf x y (Function.update u 0 w)) =
      fun w ↦ (cs * (y - x) ^ 2 +
        ∑ m' : Fin p', cf * (u m'.succ.succ - u m'.castSucc.succ) ^ 2) +
        cf * (u 1 - w) ^ 2 := by
    funext w; dsimp [freeDecoupledLagrangian]; rw [Fin.sum_univ_succ]
    have h0 : Function.update u 0 w (0 : Fin (p' + 1)).succ = u 1 := by
      rw [Fin.succ_zero_eq_one]
      exact Function.update_of_ne (Fin.succ_ne_zero 0) w u
    have h0' : Function.update u 0 w (0 : Fin (p' + 1)).castSucc = w := Function.update_self 0 w u
    rw [h0, h0']
    have htail : (∑ m' : Fin p',
        cf * (Function.update u 0 w m'.succ.succ -
          Function.update u 0 w m'.succ.castSucc) ^ 2) =
        ∑ m' : Fin p', cf * (u m'.succ.succ - u m'.castSucc.succ) ^ 2 := by
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      have h1 : m'.succ.succ ≠ (0 : Fin (p' + 2)) := Fin.succ_ne_zero _
      have h2 : m'.succ.castSucc ≠ (0 : Fin (p' + 2)) := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [Function.update_of_ne h1, Function.update_of_ne h2, Fin.succ_castSucc]
    rw [htail]; ring
  rw [hfun, fderiv_real_eq_smul_id]
  have hd := ((((hasDerivAt_id' (u 0)).const_sub (u 1)).fun_pow 2).const_mul cf).const_add
    (cs * (y - x) ^ 2 + ∑ m' : Fin p', cf * (u m'.succ.succ - u m'.castSucc.succ) ^ 2)
  rw [hd.deriv]; congr 1; ring

private lemma fderiv_freeDecoupled_fast_last {p' : ℕ} (cs cf : ℝ) (x y : ℝ)
    (u : Fin (p' + 2) → ℝ) :
    fderiv ℝ (fun w ↦ freeDecoupledLagrangian (p' + 1) cs cf x y
        (Function.update u (Fin.last (p' + 1)) w)) (u (Fin.last (p' + 1))) =
      (2 * cf * (u (Fin.last (p' + 1)) - u (Fin.last p').castSucc)) •
        ContinuousLinearMap.id ℝ ℝ := by
  have hfun : (fun w ↦ freeDecoupledLagrangian (p' + 1) cs cf x y
        (Function.update u (Fin.last (p' + 1)) w)) =
      fun w ↦ (cs * (y - x) ^ 2 +
        ∑ m' : Fin p', cf * (u m'.castSucc.succ - u m'.castSucc.castSucc) ^ 2) +
        cf * (w - u (Fin.last p').castSucc) ^ 2 := by
    funext w; dsimp [freeDecoupledLagrangian]; rw [Fin.sum_univ_castSucc]
    have h1 : Function.update u (Fin.last (p' + 1)) w (Fin.last p').succ = w := by
      rw [Fin.succ_last]; exact Function.update_self _ w u
    have h2 : Function.update u (Fin.last (p' + 1)) w (Fin.last p').castSucc =
        u (Fin.last p').castSucc :=
      Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this) w u
    rw [h1, h2]
    have hinit : (∑ m' : Fin p',
        cf * (Function.update u (Fin.last (p' + 1)) w m'.castSucc.succ -
          Function.update u (Fin.last (p' + 1)) w m'.castSucc.castSucc) ^ 2) =
        ∑ m' : Fin p', cf * (u m'.castSucc.succ - u m'.castSucc.castSucc) ^ 2 := by
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      have hne1 : m'.castSucc.succ ≠ Fin.last (p' + 1) := by
        intro h; have := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at this; omega
      have hne2 : m'.castSucc.castSucc ≠ Fin.last (p' + 1) := by
        intro h; have := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at this; omega
      rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
    rw [hinit]; ring
  rw [hfun, fderiv_real_eq_smul_id]
  have hd := ((((hasDerivAt_id' (u (Fin.last (p' + 1)))).sub_const
    (u (Fin.last p').castSucc)).fun_pow 2).const_mul cf).const_add
    (cs * (y - x) ^ 2 +
      ∑ m' : Fin p', cf * (u m'.castSucc.succ - u m'.castSucc.castSucc) ^ 2)
  rw [hd.deriv]; congr 1; ring

private lemma fderiv_freeDecoupled_fast_interior {p' : ℕ} (cs cf : ℝ) (x y : ℝ)
    (u : Fin (p' + 2) → ℝ) (m' : Fin p') :
    fderiv ℝ (fun w ↦ freeDecoupledLagrangian (p' + 1) cs cf x y
        (Function.update u m'.castSucc.succ w)) (u m'.castSucc.succ) =
      (2 * cf * (u m'.castSucc.succ - u m'.castSucc.castSucc) +
        -2 * cf * (u m'.succ.succ - u m'.castSucc.succ)) • ContinuousLinearMap.id ℝ ℝ := by
  let idx : Fin (p' + 2) := m'.castSucc.succ
  have hfun : (fun w ↦ freeDecoupledLagrangian (p' + 1) cs cf x y (Function.update u idx w)) =
      fun w ↦ (cs * (y - x) ^ 2 +
        ∑ r ∈ (Finset.univ.erase m'.castSucc).erase m'.succ,
          cf * (u r.succ - u r.castSucc) ^ 2) +
        (cf * (w - u m'.castSucc.castSucc) ^ 2 + cf * (u m'.succ.succ - w) ^ 2) := by
    funext w; dsimp [freeDecoupledLagrangian]
    have hmem2 : m'.succ ∈ Finset.univ.erase m'.castSucc :=
      Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m'.castSucc),
      ← Finset.add_sum_erase _ _ hmem2]
    have h1b : Function.update u idx w m'.castSucc.castSucc = u m'.castSucc.castSucc :=
      Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp [idx] at this) w u
    have h2a : Function.update u idx w m'.succ.succ = u m'.succ.succ :=
      Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp [idx] at this) w u
    have h2b : Function.update u idx w m'.succ.castSucc = w := by
      have heq : m'.succ.castSucc = idx := Fin.ext (by simp [idx])
      rw [heq]; exact Function.update_self idx w u
    rw [Function.update_self idx w u, h1b, h2a, h2b]
    have hrest : (∑ r ∈ (Finset.univ.erase m'.castSucc).erase m'.succ,
        cf * (Function.update u idx w r.succ - Function.update u idx w r.castSucc) ^ 2) =
        ∑ r ∈ (Finset.univ.erase m'.castSucc).erase m'.succ,
          cf * (u r.succ - u r.castSucc) ^ 2 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hne_succ : r ≠ m'.succ := (Finset.mem_erase.mp hr).1
      have hne_cast : r ≠ m'.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hr1 : r.succ ≠ idx := fun h ↦ hne_cast (Fin.ext (by
        dsimp [idx] at h
        exact Nat.succ.inj (congrArg Fin.val h)))
      have hr2 : r.castSucc ≠ idx := fun h ↦ hne_succ (Fin.ext (by
        have hv : r.1 = m'.1 + 1 := congrArg Fin.val h
        exact hv))
      rw [Function.update_of_ne hr1, Function.update_of_ne hr2]
    rw [hrest]; ring
  rw [hfun, fderiv_real_eq_smul_id]
  have hd := (((((hasDerivAt_id' (u idx)).sub_const (u m'.castSucc.castSucc)).fun_pow 2).const_mul
    cf).fun_add
    ((((hasDerivAt_id' (u idx)).const_sub (u m'.succ.succ)).fun_pow 2).const_mul cf)).const_add
    (cs * (y - x) ^ 2 + ∑ r ∈ (Finset.univ.erase m'.castSucc).erase m'.succ,
      cf * (u r.succ - u r.castSucc) ^ 2)
  rw [hd.deriv]; congr 1; dsimp [idx]; ring

/-- Non-vacuity witness: for any `n_s`, any `p > 0`, and any coupling stiffnesses `cs, cf : ℝ`,
every joint affine slow-fast trajectory `qs i = qs₀ + i * vs`, `qf j = qf₀ + j * vf` solves
the unforced multirate Euler–Lagrange equations for the decoupled quadratic discrete Lagrangian
$L_d(x, y, u) = c_s (y - x)^2 + \sum_{m=0}^{p-1} c_f (u_{m+1} - u_m)^2$. -/
theorem isMultirateForcedEulerLagrange_freeDecoupled_affine {n_s p : ℕ} (hp : 0 < p)
    (cs cf qs₀ vs qf₀ vf : ℝ) :
    IsMultirateForcedEulerLagrange hp
      (fun x y (u : Fin (p + 1) → ℝ) ↦
        cs * (y - x) ^ 2 + ∑ m : Fin p, cf * (u m.succ - u m.castSucc) ^ 2)
      0 0 0 0
      (fun i : Fin (n_s + 1) ↦ qs₀ + (i.1 : ℝ) * vs)
      (fun j : Fin (n_s * p + 1) ↦ qf₀ + (j.1 : ℝ) * vf) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k m hm ↦ ?_⟩
  · change fderiv ℝ (fun s ↦ freeDecoupledLagrangian (p' + 1) cs cf _ s _) _ +
      fderiv ℝ (fun s ↦ freeDecoupledLagrangian (p' + 1) cs cf s _ _) _ + 0 + 0 = 0
    rw [fderiv_freeDecoupled_right, fderiv_freeDecoupled_left, add_zero, add_zero, ← add_smul]
    convert zero_smul ℝ (ContinuousLinearMap.id ℝ ℝ) using 2
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
  · change fderiv ℝ (fun w ↦ freeDecoupledLagrangian (p' + 1) cs cf _ _
        (Function.update _ (Fin.last (p' + 1)) w)) _ +
      fderiv ℝ (fun w ↦ freeDecoupledLagrangian (p' + 1) cs cf _ _
        (Function.update _ 0 w)) _ + 0 + 0 = 0
    rw [fderiv_freeDecoupled_fast_last, fderiv_freeDecoupled_fast_zero, add_zero, add_zero,
      ← add_smul]
    convert zero_smul ℝ (ContinuousLinearMap.id ℝ ℝ) using 2
    simp only [fastSlice_def, Fin.val_last, Fin.val_castSucc, Fin.val_zero,
      show (1 : Fin (p' + 2)).1 = 1 from rfl, Nat.cast_add, Nat.cast_mul, Nat.cast_one]; ring
  · let m' : Fin p' := ⟨m.1, by omega⟩
    have hmEq : m.succ = m'.castSucc.succ := Fin.ext (by simp [m'])
    change fderiv ℝ (fun w ↦ freeDecoupledLagrangian (p' + 1) cs cf _ _
        (Function.update _ m.succ w)) _ + 0 + 0 = 0
    rw [hmEq, fderiv_freeDecoupled_fast_interior, add_zero, add_zero]
    convert zero_smul ℝ (ContinuousLinearMap.id ℝ ℝ) using 2
    simp only [fastSlice_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, m']; ring

/-- Sharpness witness for macro-boundary fast momentum matching: on `n_s = 2` macro steps with
`p = 2` micro steps, perturbing only the inter-macro-step fast boundary node `j = 2` to `1`
violates both `IsMultirateForcedEulerLagrange` and fixed-endpoint stationarity of
`multirateActionSum`. -/
theorem not_isStationary_multirateFreeDecoupled_spike :
    let Ld : ℝ → ℝ → (Fin 3 → ℝ) → ℝ :=
      fun x y u ↦ (y - x) ^ 2 + ∑ m : Fin 2, (u m.succ - u m.castSucc) ^ 2
    let qs : Fin 3 → ℝ := 0
    let qf : Fin 5 → ℝ := fun j ↦ if j.1 = 2 then 1 else 0
    ¬ IsMultirateForcedEulerLagrange (by decide : 0 < 2) Ld 0 0 0 0 qs qf ∧
      ¬ (∀ (δqs : Fin 3 → ℝ) (δqf : Fin 5 → ℝ),
          @IsMultirateFixedEndpointVariation ℝ ℝ _ _ 2 2 δqs δqf →
            HasDerivAt
              (fun ε : ℝ ↦
                multirateActionSum Ld (fun i ↦ qs i + ε • δqs i) (fun j ↦ qf j + ε • δqf j))
              (-multirateVirtualWork (0 : Fin 2 → StrongDual ℝ ℝ)
                (0 : Fin 2 → StrongDual ℝ ℝ) (0 : Fin 2 → Fin 2 → StrongDual ℝ ℝ)
                (0 : Fin 2 → Fin 2 → StrongDual ℝ ℝ) δqs δqf) 0) := by
  intro Ld qs qf
  have hnotEL : ¬ IsMultirateForcedEulerLagrange (by decide : 0 < 2) Ld 0 0 0 0 qs qf := by
    intro hel
    have hb := hel.2.1 0 (by decide)
    dsimp [Ld] at hb
    simp only [add_zero] at hb
    have hLdEq : ∀ (x y : ℝ) (u : Fin 3 → ℝ),
        (y - x) ^ 2 + ∑ m : Fin 2, (u m.succ - u m.castSucc) ^ 2 =
        freeDecoupledLagrangian 2 1 1 x y u := fun x y u ↦ by
      simp [freeDecoupledLagrangian]
    simp_rw [hLdEq] at hb
    have hlast :=
      fderiv_freeDecoupled_fast_last (p' := 1) 1 1 (qs 0) (qs 1) (fastSlice qf (0 : Fin 2))
    have hzero :=
      fderiv_freeDecoupled_fast_zero (p' := 1) 1 1 (qs 1) (qs 2) (fastSlice qf (1 : Fin 2))
    erw [hlast, hzero] at hb
    have hb1 := congrArg (fun L : StrongDual ℝ ℝ ↦ L 1) hb
    simp [fastSlice_def, qf] at hb1
  have hdiff : ∀ k : Fin 2,
      DifferentiableAt ℝ (fun t : ℝ × ℝ × (Fin 3 → ℝ) ↦ Ld t.1 t.2.1 t.2.2)
        (qs k.castSucc, qs k.succ, fastSlice qf k) := by
    intro k
    have hfun : (fun t : ℝ × ℝ × (Fin 3 → ℝ) ↦ Ld t.1 t.2.1 t.2.2) =
        fun t ↦ (t.2.1 - t.1) ^ 2 + ∑ m : Fin 2, (t.2.2 m.succ - t.2.2 m.castSucc) ^ 2 := rfl
    rw [hfun]
    refine ((differentiableAt_snd.fst.fun_sub differentiableAt_fst).fun_pow 2).fun_add ?_
    refine DifferentiableAt.fun_sum fun m _ ↦ ?_
    exact ((differentiableAt_pi.mp differentiableAt_snd.snd m.succ).fun_sub
      (differentiableAt_pi.mp differentiableAt_snd.snd m.castSucc)).fun_pow 2
  exact ⟨hnotEL, fun hstat ↦ hnotEL
    ((isStationary_multirateLagrangeDAlembert_iff (by decide : 0 < 2) hdiff).mp hstat)⟩

/-- Sharpness witness for interior micro-node stationarity: on `n_s = 1` macro step with `p = 2`
micro steps, displacing the interior micro node `j = 1` to `1` violates
`IsMultirateForcedEulerLagrange`. -/
theorem not_isMultirateForcedEulerLagrange_microSpike :
    let Ld : ℝ → ℝ → (Fin 3 → ℝ) → ℝ :=
      fun x y u ↦ (y - x) ^ 2 + ∑ m : Fin 2, (u m.succ - u m.castSucc) ^ 2
    ¬ IsMultirateForcedEulerLagrange (by decide : 0 < 2) Ld 0 0 0 0
      (0 : Fin 2 → ℝ) (fun j : Fin 3 ↦ if j.1 = 1 then 1 else 0) := by
  intro Ld hel
  have hm := hel.2.2 0 0 (by decide)
  dsimp [Ld] at hm
  simp only [add_zero] at hm
  have hLdEq : ∀ (x y : ℝ) (u : Fin 3 → ℝ),
      (y - x) ^ 2 + ∑ m : Fin 2, (u m.succ - u m.castSucc) ^ 2 =
      freeDecoupledLagrangian 2 1 1 x y u := fun x y u ↦ by
    simp [freeDecoupledLagrangian]
  simp_rw [hLdEq] at hm
  have hint := fderiv_freeDecoupled_fast_interior (p' := 1) 1 1 0 0
    (fastSlice (fun j : Fin 3 ↦ if j.1 = 1 then 1 else 0) (0 : Fin 1)) 0
  erw [hint] at hm
  have hm1 := congrArg (fun L : StrongDual ℝ ℝ ↦ L 1) hm
  simp [fastSlice_def] at hm1

end Witnesses

end MultirateVariationalIntegrator
