/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Extended Supremum Metric, Input Concatenation, and Abstract Contraction

This module establishes the abstract metric-space contraction framework for families of flows
parameterized by time-varying inputs:

1. **Extended supremum distance and uniform convergence (`namespace PaperLib.UniformFun`)**:
   reusing Mathlib's `UniformFun α M` (`α →ᵤ M`, equipped with the topology of uniform
   convergence induced by the extended supremum distance), we define
   `PaperLib.UniformFun.supEdist` and prove its basic metric axioms together with
   `PaperLib.UniformFun.tendsto_uniformFun_iff_tendsto_supEdist` and
   `PaperLib.UniformFun.tendsto_of_tendsto_uniformFun`.
2. **Input concatenation and finitely concatenated families (`namespace PaperLib.ODE`)**:
   we define input concatenation `PaperLib.ODE.concatInput` at a switching time `t₀` and the
   inductive closure `PaperLib.ODE.IsFinitelyConcatenated` / `PaperLib.ODE.finitelyConcatenated`
   of a family `S` of input signals. Whenever a cocycle flow `φ` is zero-step identity,
   time-shift invariant, and uniformly exponentially contracting with rate `lam` on a set `U` of
   constant inputs, every finitely concatenated input `f ∈ PaperLib.ODE.finitelyConcatenated U`
   inherits the same exponential contraction bound on `[t₁, t₂]`
   (`PaperLib.ODE.dist_le_of_mem_finitelyConcatenated`,
   `PaperLib.ODE.lipschitzWith_of_mem_finitelyConcatenated`).
3. **Closure approximation and step-function density (`namespace PaperLib.ODE`)**:
   passing to the uniform closure in `ℝ →ᵤ E_in` under continuity of `φ (·) t₁ t₂` into
   `M →ᵤ M` yields `PaperLib.ODE.lipschitzWith_of_mem_closure_finitelyConcatenated` and strict
   contraction `PaperLib.ODE.contractingWith_of_mem_closure_finitelyConcatenated` for `t₁ < t₂`
   and `lam < 0`. On compact intervals `[a, b]`, continuous inputs taking values in `B` are
   uniformly approximated on `[a, b)` (`Set.Ico a b`) by finitely concatenated constant inputs via
   Riemann partitions (`PaperLib.ODE.mem_closure_finitelyConcatenated_of_continuousOn`), with exact
   right-endpoint boundary characterization for `[a, b]`
   (`PaperLib.ODE.mem_closure_finitelyConcatenated_Icc_of_continuousOn` and sharpness
   counterexample `PaperLib.ODE.not_mem_closure_finitelyConcatenated_Icc_of_ne`).
4. **Exponential flow example**:
   the concrete exponential scalar flow `PaperLib.ODE.expFlow` provides a closed-form scalar
   cocycle model with exponential contraction rate `lam = -1` for `t₁ < t₂`.

## Main declarations

- `PaperLib.UniformFun.supEdist`, `PaperLib.UniformFun.supEdist_def`,
  `PaperLib.UniformFun.supEdist_eq_edist_ofFun`, `PaperLib.UniformFun.supEdist_self`,
  `PaperLib.UniformFun.supEdist_comm`, `PaperLib.UniformFun.supEdist_triangle`,
  `PaperLib.UniformFun.edist_apply_le_supEdist`, `PaperLib.UniformFun.supEdist_le_iff`,
  `PaperLib.UniformFun.tendsto_uniformFun_iff_tendsto_supEdist`,
  `PaperLib.UniformFun.tendsto_of_tendsto_uniformFun`.
- `PaperLib.ODE.concatInput`, `PaperLib.ODE.concatInput_def`, `PaperLib.ODE.concatInput_of_lt`,
  `PaperLib.ODE.concatInput_of_ge`, `PaperLib.ODE.concatInput_self`,
  `PaperLib.ODE.concatInput_left_cancel_of_le`, `PaperLib.ODE.concatInput_right_cancel_of_le`.
- `PaperLib.ODE.IsFinitelyConcatenated`, `PaperLib.ODE.finitelyConcatenated`,
  `PaperLib.ODE.finitelyConcatenated_def`, `PaperLib.ODE.mem_finitelyConcatenated_iff`,
  `PaperLib.ODE.subset_finitelyConcatenated`, `PaperLib.ODE.concatInput_mem_finitelyConcatenated`.
- `PaperLib.ODE.dist_le_of_mem_finitelyConcatenated`,
  `PaperLib.ODE.lipschitzWith_of_mem_finitelyConcatenated`.
- `PaperLib.ODE.lipschitzWith_of_mem_closure_finitelyConcatenated`,
  `PaperLib.ODE.contractingWith_of_mem_closure_finitelyConcatenated`,
  `PaperLib.ODE.exists_contractingWith_of_mem_closure_finitelyConcatenated`.
- `PaperLib.ODE.mem_closure_finitelyConcatenated_of_continuousOn`,
  `PaperLib.ODE.mem_closure_finitelyConcatenated_Icc_of_continuousOn`,
  `PaperLib.ODE.not_mem_closure_finitelyConcatenated_Icc_of_ne`.
- `PaperLib.ODE.expFlow`, `PaperLib.ODE.expFlow_def`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal UniformConvergence

/-! ### 1. Extended Supremum Distance and Uniform Convergence -/

namespace PaperLib.UniformFun

section SupEdist

variable {α M : Type*} [PseudoEMetricSpace M]

/-- Extended supremum distance `⨆ x, edist (f x) (g x)` between two functions `α → M`. -/
@[expose] noncomputable def supEdist (f g : α → M) : ℝ≥0∞ :=
  ⨆ x : α, edist (f x) (g x)

/-- Definitional unfolding of `PaperLib.UniformFun.supEdist`. -/
theorem supEdist_def (f g : α → M) :
    supEdist f g = ⨆ x : α, edist (f x) (g x) :=
  rfl

/-- `PaperLib.UniformFun.supEdist f g` coincides with `edist` in `UniformFun α M`. -/
theorem supEdist_eq_edist_ofFun (f g : α → M) :
    supEdist f g = edist (UniformFun.ofFun f) (UniformFun.ofFun g) :=
  rfl

@[simp, grind =]
theorem supEdist_self (f : α → M) : supEdist f f = 0 := by
  simp [supEdist_def]

/-- Symmetry of `PaperLib.UniformFun.supEdist`. -/
theorem supEdist_comm (f g : α → M) : supEdist f g = supEdist g f := by
  simp [supEdist_def, edist_comm]

/-- Triangle inequality for `PaperLib.UniformFun.supEdist`. -/
theorem supEdist_triangle (f g h : α → M) :
    supEdist f h ≤ supEdist f g + supEdist g h := by
  simp only [supEdist_eq_edist_ofFun]
  exact edist_triangle (UniformFun.ofFun f) (UniformFun.ofFun g) (UniformFun.ofFun h)

/-- Pointwise extended distance is bounded above by `PaperLib.UniformFun.supEdist`. -/
theorem edist_apply_le_supEdist (f g : α → M) (x : α) :
    edist (f x) (g x) ≤ supEdist f g :=
  le_iSup (fun y : α ↦ edist (f y) (g y)) x

/-- Upper-bound characterization of `PaperLib.UniformFun.supEdist`. -/
theorem supEdist_le_iff {f g : α → M} {C : ℝ≥0∞} :
    supEdist f g ≤ C ↔ ∀ x : α, edist (f x) (g x) ≤ C :=
  iSup_le_iff

/-- Convergence in `UniformFun α M` is equivalent to `PaperLib.UniformFun.supEdist` tending
to `0`. -/
theorem tendsto_uniformFun_iff_tendsto_supEdist {ι : Type*} {φ : ι → α → M} {ψ : α → M}
    {p : Filter ι} :
    Tendsto (fun i ↦ UniformFun.ofFun (φ i)) p (𝓝 (UniformFun.ofFun ψ)) ↔
      Tendsto (fun i ↦ supEdist (φ i) ψ) p (𝓝 0) := by
  simpa only [supEdist_eq_edist_ofFun] using
    (tendsto_iff_edist_tendsto_0 (f := fun i ↦ UniformFun.ofFun (φ i))
      (y := UniformFun.ofFun ψ))

end SupEdist

/-- Convergence in `UniformFun α M` implies pointwise distance convergence to zero when `M` is
a pseudometric space. -/
theorem tendsto_of_tendsto_uniformFun {ι α M : Type*} [PseudoMetricSpace M]
    {φ : ι → α → M} {ψ : α → M} {p : Filter ι}
    (h : Tendsto (fun i ↦ UniformFun.ofFun (φ i)) p (𝓝 (UniformFun.ofFun ψ))) (x : α) :
    Tendsto (fun i ↦ dist (φ i x) (ψ x)) p (𝓝 0) := by
  have hpt : Tendsto (fun i ↦ φ i x) p (𝓝 (ψ x)) :=
    (UniformFun.tendsto_iff_tendstoUniformly.mp h).tendsto_at x
  exact tendsto_iff_dist_tendsto_zero.mp hpt

end PaperLib.UniformFun

/-! ### 2. Input Concatenation and Finitely Concatenated Families -/

namespace PaperLib.ODE

section Concatenation

variable {U : Type*}

/-- Concatenation of two time-varying inputs `u, v : ℝ → U` at switching time `t₀`, taking `u t`
for `t < t₀` and `v t` for `t ≥ t₀`. -/
@[expose] noncomputable def concatInput (u v : ℝ → U) (t₀ t : ℝ) : U :=
  if t < t₀ then u t else v t

/-- Definitional unfolding of `PaperLib.ODE.concatInput`. -/
theorem concatInput_def (u v : ℝ → U) (t₀ t : ℝ) :
    concatInput u v t₀ t = if t < t₀ then u t else v t :=
  rfl

@[simp, grind =]
theorem concatInput_of_lt (u v : ℝ → U) {t₀ t : ℝ} (ht : t < t₀) :
    concatInput u v t₀ t = u t := by
  simp [concatInput_def, ht]

@[simp, grind =]
theorem concatInput_of_ge (u v : ℝ → U) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    concatInput u v t₀ t = v t := by
  simp [concatInput_def, not_lt_of_ge ht]

@[simp, grind =]
theorem concatInput_self (u : ℝ → U) (t₀ : ℝ) : concatInput u u t₀ = u := by
  ext t
  simp [concatInput_def]

/-- Switching back to `u` at `t₂ ≤ t₀` after switching from `u` to `v` at `t₀` recovers `u`. -/
theorem concatInput_left_cancel_of_le (u v : ℝ → U) {t₀ t₂ : ℝ} (h : t₂ ≤ t₀) :
    concatInput (concatInput u v t₀) u t₂ = u := by
  ext t
  by_cases ht : t < t₂
  · rw [concatInput_of_lt _ _ ht, concatInput_of_lt _ _ (ht.trans_le h)]
  · rw [concatInput_of_ge _ _ (not_lt.mp ht)]

/-- Switching from `v` to `concatInput u v t₀` at `t₁ ≥ t₀` recovers `v`. -/
theorem concatInput_right_cancel_of_le (u v : ℝ → U) {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) :
    concatInput v (concatInput u v t₀) t₁ = v := by
  ext t
  by_cases ht : t < t₁
  · rw [concatInput_of_lt _ _ ht]
  · have ht₁ : t₁ ≤ t := not_lt.mp ht
    rw [concatInput_of_ge _ _ ht₁, concatInput_of_ge _ _ (h.trans ht₁)]

/-- Inductive predicate characterizing inputs obtained by finitely many `PaperLib.ODE.concatInput`
operations starting from elements of `S : Set (ℝ → U)`. -/
inductive IsFinitelyConcatenated {U : Type*} (S : Set (ℝ → U)) : (ℝ → U) → Prop where
  | base {f : ℝ → U} : f ∈ S → IsFinitelyConcatenated S f
  | concat {u v : ℝ → U} (t₀ : ℝ) :
      IsFinitelyConcatenated S u → IsFinitelyConcatenated S v →
        IsFinitelyConcatenated S (concatInput u v t₀)

/-- The set of inputs generated from `S` by finitely many `PaperLib.ODE.concatInput`
operations. -/
@[expose] def finitelyConcatenated (S : Set (ℝ → U)) : Set (ℝ → U) :=
  {f | IsFinitelyConcatenated S f}

/-- Definitional unfolding of `PaperLib.ODE.finitelyConcatenated`. -/
theorem finitelyConcatenated_def (S : Set (ℝ → U)) :
    finitelyConcatenated S = {f | IsFinitelyConcatenated S f} :=
  rfl

@[simp, grind =]
theorem mem_finitelyConcatenated_iff {S : Set (ℝ → U)} {f : ℝ → U} :
    f ∈ finitelyConcatenated S ↔ IsFinitelyConcatenated S f :=
  Iff.rfl

/-- The generating family `S` is contained in `PaperLib.ODE.finitelyConcatenated S`. -/
theorem subset_finitelyConcatenated (S : Set (ℝ → U)) :
    S ⊆ finitelyConcatenated S :=
  fun _ hf ↦ IsFinitelyConcatenated.base hf

/-- `PaperLib.ODE.finitelyConcatenated S` is closed under `PaperLib.ODE.concatInput`. -/
theorem concatInput_mem_finitelyConcatenated {S : Set (ℝ → U)} {u v : ℝ → U} (t₀ : ℝ)
    (hu : u ∈ finitelyConcatenated S) (hv : v ∈ finitelyConcatenated S) :
    concatInput u v t₀ ∈ finitelyConcatenated S :=
  IsFinitelyConcatenated.concat t₀ hu hv

end Concatenation

section FinitelyConcatenatedContraction

/-- Any input `f` in the finite-concatenation closure of a family `U` of constant mappings
propagates the uniform exponential contraction bound from `U` to arbitrary intervals `[t₁, t₂]`
for any zero-step identity, forward-cocycle, time-shift invariant flow `φ`. -/
theorem dist_le_of_mem_finitelyConcatenated {M E_in : Type*} [PseudoMetricSpace M]
    {φ : (ℝ → E_in) → ℝ → ℝ → (M → M)} {U : Set (ℝ → E_in)} {lam : ℝ}
    (hconst : ∀ f ∈ U, ∀ s t : ℝ, f (s + t) = f s)
    (hid : ∀ f s, φ f s s = id)
    (hcocycle : ∀ f g t₁ t₂ t₃, t₁ ≤ t₂ → t₂ ≤ t₃ →
      φ g t₂ t₃ ∘ φ f t₁ t₂ = φ (concatInput f g t₂) t₁ t₃)
    (hshift : ∀ f T t₁ t₂, φ f t₁ t₂ = φ (fun t ↦ f (t + T)) (t₁ - T) (t₂ - T))
    (hcontract : ∀ f ∈ U, ∀ t ≥ 0, ∀ x y : M,
      dist (φ f 0 t x) (φ f 0 t y) ≤ Real.exp (lam * t) * dist x y)
    {f : ℝ → E_in} (hf : f ∈ finitelyConcatenated U) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (x y : M) :
    dist (φ f t₁ t₂ x) (φ f t₁ t₂ y) ≤ Real.exp (lam * (t₂ - t₁)) * dist x y := by
  rw [mem_finitelyConcatenated_iff] at hf
  induction hf generalizing t₁ t₂ x y with
  | @base g hfU =>
    have hgeq : (fun t ↦ g (t + t₁)) = g := funext fun t ↦ hconst g hfU t t₁
    rw [hshift g t₁ t₁ t₂, hgeq, sub_self]
    exact hcontract g hfU (t₂ - t₁) (sub_nonneg.mpr ht) x y
  | @concat u v t₀ _ _ ihu ihv =>
    rcases le_or_gt t₂ t₀ with ht₂ | ht₂
    · have hcat : concatInput (concatInput u v t₀) u t₂ = u :=
        concatInput_left_cancel_of_le u v ht₂
      have hc := hcocycle (concatInput u v t₀) u t₁ t₂ t₂ ht le_rfl
      rw [hid u t₂, Function.id_comp, hcat] at hc
      rw [hc]
      exact ihu ht x y
    · rcases le_or_gt t₀ t₁ with ht₁ | ht₁
      · have hcat : concatInput v (concatInput u v t₀) t₁ = v :=
          concatInput_right_cancel_of_le u v ht₁
        have hc := hcocycle v (concatInput u v t₀) t₁ t₁ t₂ le_rfl ht
        rw [hid v t₁, Function.comp_id, hcat] at hc
        rw [hc]
        exact ihv ht x y
      · have hc := hcocycle u v t₁ t₀ t₂ ht₁.le ht₂.le
        rw [← hc, Function.comp_apply, Function.comp_apply]
        calc
          dist (φ v t₀ t₂ (φ u t₁ t₀ x)) (φ v t₀ t₂ (φ u t₁ t₀ y))
              ≤ Real.exp (lam * (t₂ - t₀)) * dist (φ u t₁ t₀ x) (φ u t₁ t₀ y) :=
            ihv ht₂.le (φ u t₁ t₀ x) (φ u t₁ t₀ y)
          _ ≤ Real.exp (lam * (t₂ - t₀)) * (Real.exp (lam * (t₀ - t₁)) * dist x y) :=
            mul_le_mul_of_nonneg_left (ihu ht₁.le x y) (Real.exp_pos _).le
          _ = Real.exp (lam * (t₂ - t₁)) * dist x y := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2
            ring

/-- Bundled `LipschitzWith` version of `PaperLib.ODE.dist_le_of_mem_finitelyConcatenated`. -/
theorem lipschitzWith_of_mem_finitelyConcatenated {M E_in : Type*} [PseudoMetricSpace M]
    {φ : (ℝ → E_in) → ℝ → ℝ → (M → M)} {U : Set (ℝ → E_in)} {lam : ℝ}
    (hconst : ∀ f ∈ U, ∀ s t : ℝ, f (s + t) = f s)
    (hid : ∀ f s, φ f s s = id)
    (hcocycle : ∀ f g t₁ t₂ t₃, t₁ ≤ t₂ → t₂ ≤ t₃ →
      φ g t₂ t₃ ∘ φ f t₁ t₂ = φ (concatInput f g t₂) t₁ t₃)
    (hshift : ∀ f T t₁ t₂, φ f t₁ t₂ = φ (fun t ↦ f (t + T)) (t₁ - T) (t₂ - T))
    (hcontract : ∀ f ∈ U, ∀ t ≥ 0, ∀ x y : M,
      dist (φ f 0 t x) (φ f 0 t y) ≤ Real.exp (lam * t) * dist x y)
    {f : ℝ → E_in} (hf : f ∈ finitelyConcatenated U) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    LipschitzWith ⟨Real.exp (lam * (t₂ - t₁)), (Real.exp_pos _).le⟩ (φ f t₁ t₂) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y ↦
    dist_le_of_mem_finitelyConcatenated hconst hid hcocycle hshift hcontract hf ht x y

end FinitelyConcatenatedContraction

/-! ### 3. Closure Approximation and Abstract Contraction Theorems -/

section ClosureApproximation

/-- **Abstract metric-space contraction theorem (`LipschitzWith` form).** If `f : ℝ → E_in` lies
in the `UniformFun ℝ E_in` closure of `PaperLib.ODE.finitelyConcatenated U` and `φ (·) t₁ t₂`
is continuous at `UniformFun.ofFun f` into `M →ᵤ M`, then `φ f t₁ t₂` is Lipschitz with constant
`Real.exp (lam * (t₂ - t₁))`. -/
theorem lipschitzWith_of_mem_closure_finitelyConcatenated
    {M E_in : Type*} [PseudoMetricSpace M] [UniformSpace E_in]
    {φ : (ℝ → E_in) → ℝ → ℝ → (M → M)} {U : Set (ℝ → E_in)} {lam : ℝ}
    (hconst : ∀ f ∈ U, ∀ s t : ℝ, f (s + t) = f s)
    (hid : ∀ f s, φ f s s = id)
    (hcocycle : ∀ f g t₁ t₂ t₃, t₁ ≤ t₂ → t₂ ≤ t₃ →
      φ g t₂ t₃ ∘ φ f t₁ t₂ = φ (concatInput f g t₂) t₁ t₃)
    (hshift : ∀ f T t₁ t₂, φ f t₁ t₂ = φ (fun t ↦ f (t + T)) (t₁ - T) (t₂ - T))
    (hcontract : ∀ f ∈ U, ∀ t ≥ 0, ∀ x y : M,
      dist (φ f 0 t x) (φ f 0 t y) ≤ Real.exp (lam * t) * dist x y)
    {f : ℝ → E_in} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hf_mem : UniformFun.ofFun f ∈
      closure (UniformFun.ofFun '' finitelyConcatenated U))
    (hφ_cont : ContinuousAt
      (fun u : ℝ →ᵤ E_in ↦ (UniformFun.ofFun (φ (UniformFun.toFun u) t₁ t₂) : M →ᵤ M))
      (UniformFun.ofFun f)) :
    LipschitzWith ⟨Real.exp (lam * (t₂ - t₁)), (Real.exp_pos _).le⟩ (φ f t₁ t₂) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  let S : Set (ℝ →ᵤ E_in) := UniformFun.ofFun '' finitelyConcatenated U
  let K : ℝ := Real.exp (lam * (t₂ - t₁))
  have hne : (𝓝[S] (UniformFun.ofFun f)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hf_mem
  have hlim : Tendsto
      (fun u : ℝ →ᵤ E_in ↦ (UniformFun.ofFun (φ (UniformFun.toFun u) t₁ t₂) : M →ᵤ M))
      (𝓝[S] (UniformFun.ofFun f)) (𝓝 (UniformFun.ofFun (φ f t₁ t₂))) :=
    hφ_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hx_tend : Tendsto
      (fun u : ℝ →ᵤ E_in ↦ dist (φ (UniformFun.toFun u) t₁ t₂ x) (φ f t₁ t₂ x))
      (𝓝[S] (UniformFun.ofFun f)) (𝓝 0) :=
    PaperLib.UniformFun.tendsto_of_tendsto_uniformFun hlim x
  have hy_tend : Tendsto
      (fun u : ℝ →ᵤ E_in ↦ dist (φ (UniformFun.toFun u) t₁ t₂ y) (φ f t₁ t₂ y))
      (𝓝[S] (UniformFun.ofFun f)) (𝓝 0) :=
    PaperLib.UniformFun.tendsto_of_tendsto_uniformFun hlim y
  have hrhs_tend : Tendsto
      (fun u : ℝ →ᵤ E_in ↦
        K * dist x y +
          (dist (φ (UniformFun.toFun u) t₁ t₂ x) (φ f t₁ t₂ x) +
           dist (φ (UniformFun.toFun u) t₁ t₂ y) (φ f t₁ t₂ y)))
      (𝓝[S] (UniformFun.ofFun f)) (𝓝 (K * dist x y)) := by
    simpa only [add_zero] using (hx_tend.add hy_tend).const_add (K * dist x y)
  have hev : ∀ᶠ u : ℝ →ᵤ E_in in 𝓝[S] (UniformFun.ofFun f),
      dist (φ f t₁ t₂ x) (φ f t₁ t₂ y) ≤
        K * dist x y +
          (dist (φ (UniformFun.toFun u) t₁ t₂ x) (φ f t₁ t₂ x) +
           dist (φ (UniformFun.toFun u) t₁ t₂ y) (φ f t₁ t₂ y)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rcases hu with ⟨g, hg, rfl⟩
    have hmid : dist (φ g t₁ t₂ x) (φ g t₁ t₂ y) ≤ K * dist x y :=
      dist_le_of_mem_finitelyConcatenated hconst hid hcocycle hshift hcontract hg ht x y
    have htri : dist (φ f t₁ t₂ x) (φ f t₁ t₂ y) ≤
        dist (φ f t₁ t₂ x) (φ g t₁ t₂ x) + dist (φ g t₁ t₂ x) (φ g t₁ t₂ y) +
          dist (φ g t₁ t₂ y) (φ f t₁ t₂ y) :=
      dist_triangle4 _ _ _ _
    rw [dist_comm (φ f t₁ t₂ x) (φ g t₁ t₂ x)] at htri
    simp only [UniformFun.toFun_ofFun]
    linarith
  exact ge_of_tendsto hrhs_tend hev

/-- **Abstract metric-space contraction theorem (`ContractingWith` form).** Under the hypotheses
of `PaperLib.ODE.lipschitzWith_of_mem_closure_finitelyConcatenated`, if `lam < 0` and `t₁ < t₂`
on a metric space `M`, then `φ f t₁ t₂` is strictly contracting with constant
`Real.exp (lam * (t₂ - t₁))`. -/
theorem contractingWith_of_mem_closure_finitelyConcatenated
    {M E_in : Type*} [MetricSpace M] [UniformSpace E_in]
    {φ : (ℝ → E_in) → ℝ → ℝ → (M → M)} {U : Set (ℝ → E_in)} {lam : ℝ} (hlam : lam < 0)
    (hconst : ∀ f ∈ U, ∀ s t : ℝ, f (s + t) = f s)
    (hid : ∀ f s, φ f s s = id)
    (hcocycle : ∀ f g t₁ t₂ t₃, t₁ ≤ t₂ → t₂ ≤ t₃ →
      φ g t₂ t₃ ∘ φ f t₁ t₂ = φ (concatInput f g t₂) t₁ t₃)
    (hshift : ∀ f T t₁ t₂, φ f t₁ t₂ = φ (fun t ↦ f (t + T)) (t₁ - T) (t₂ - T))
    (hcontract : ∀ f ∈ U, ∀ t ≥ 0, ∀ x y : M,
      dist (φ f 0 t x) (φ f 0 t y) ≤ Real.exp (lam * t) * dist x y)
    {f : ℝ → E_in} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hf_mem : UniformFun.ofFun f ∈
      closure (UniformFun.ofFun '' finitelyConcatenated U))
    (hφ_cont : ContinuousAt
      (fun u : ℝ →ᵤ E_in ↦ (UniformFun.ofFun (φ (UniformFun.toFun u) t₁ t₂) : M →ᵤ M))
      (UniformFun.ofFun f)) :
    ContractingWith ⟨Real.exp (lam * (t₂ - t₁)), (Real.exp_pos _).le⟩ (φ f t₁ t₂) := by
  refine ⟨?_, lipschitzWith_of_mem_closure_finitelyConcatenated
    hconst hid hcocycle hshift hcontract ht.le hf_mem hφ_cont⟩
  change Real.exp (lam * (t₂ - t₁)) < 1
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hlam (sub_pos.mpr ht))

/-- Existential-rate variant of
`PaperLib.ODE.contractingWith_of_mem_closure_finitelyConcatenated`. -/
theorem exists_contractingWith_of_mem_closure_finitelyConcatenated
    {M E_in : Type*} [MetricSpace M] [UniformSpace E_in]
    {φ : (ℝ → E_in) → ℝ → ℝ → (M → M)} {U : Set (ℝ → E_in)}
    (hconst : ∀ f ∈ U, ∀ s t : ℝ, f (s + t) = f s)
    (hid : ∀ f s, φ f s s = id)
    (hcocycle : ∀ f g t₁ t₂ t₃, t₁ ≤ t₂ → t₂ ≤ t₃ →
      φ g t₂ t₃ ∘ φ f t₁ t₂ = φ (concatInput f g t₂) t₁ t₃)
    (hshift : ∀ f T t₁ t₂, φ f t₁ t₂ = φ (fun t ↦ f (t + T)) (t₁ - T) (t₂ - T))
    (hcontract : ∃ lam < 0, ∀ f ∈ U, ∀ t ≥ 0, ∀ x y : M,
      dist (φ f 0 t x) (φ f 0 t y) ≤ Real.exp (lam * t) * dist x y)
    {f : ℝ → E_in} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hf_mem : UniformFun.ofFun f ∈
      closure (UniformFun.ofFun '' finitelyConcatenated U))
    (hφ_cont : ContinuousAt
      (fun u : ℝ →ᵤ E_in ↦ (UniformFun.ofFun (φ (UniformFun.toFun u) t₁ t₂) : M →ᵤ M))
      (UniformFun.ofFun f)) :
    ∃ K : ℝ≥0, ContractingWith K (φ f t₁ t₂) := by
  rcases hcontract with ⟨lam, hlam, hc⟩
  exact ⟨_, contractingWith_of_mem_closure_finitelyConcatenated
    hlam hconst hid hcocycle hshift hc ht hf_mem hφ_cont⟩

end ClosureApproximation

section StepApproximation

private noncomputable def stepChain {E_in : Type*}
    (val : ℕ → E_in) (node : ℕ → ℝ) (base : ℝ → E_in) : ℕ → ℝ → E_in
  | 0, t => base t
  | k + 1, t => concatInput (stepChain val node base k) (fun _ ↦ val k) (node k) t

private lemma stepChain_mem_finitelyConcatenated {E_in : Type*} {B : Set E_in}
    {val : ℕ → E_in} (node : ℕ → ℝ) {base : ℝ → E_in}
    (hbase : base ∈ Set.image (fun c _ ↦ c) B)
    (hval : ∀ k, val k ∈ B) (n : ℕ) :
    stepChain val node base n ∈ finitelyConcatenated (Set.image (fun c _ ↦ c) B) := by
  induction n with
  | zero => exact subset_finitelyConcatenated _ hbase
  | succ k ih =>
    refine concatInput_mem_finitelyConcatenated (node k) ih ?_
    exact subset_finitelyConcatenated _ ⟨val k, hval k, rfl⟩

private lemma stepChain_of_lt {E_in : Type*} (val : ℕ → E_in) {node : ℕ → ℝ}
    (hmono : StrictMono node) (base : ℝ → E_in) {t : ℝ} (ht : t < node 0) (n : ℕ) :
    stepChain val node base n t = base t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have htk : t < node k := ht.trans_le (hmono.monotone (Nat.zero_le k))
    rw [stepChain, concatInput_of_lt _ _ htk, ih]

private lemma stepChain_of_ge {E_in : Type*} (val : ℕ → E_in) (node : ℕ → ℝ)
    (base : ℝ → E_in) {t : ℝ} {n : ℕ} (ht : node n ≤ t) :
    stepChain val node base (n + 1) t = val n := by
  rw [stepChain, concatInput_of_ge _ _ ht]

private lemma stepChain_of_mem_Ico {E_in : Type*} (val : ℕ → E_in) {node : ℕ → ℝ}
    (hmono : StrictMono node) (base : ℝ → E_in) {t : ℝ} {k n : ℕ}
    (hkn : k + 1 < n) (hk₁ : node k ≤ t) (hk₂ : t < node (k + 1)) :
    stepChain val node base n t = val k := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hkn) with hkm | hkm
    · rw [← hkm, stepChain, concatInput_of_lt _ _ hk₂]
      exact stepChain_of_ge val node base hk₁
    · have htm : t < node m := hk₂.trans_le (hmono.monotone hkm.le)
      rw [stepChain, concatInput_of_lt _ _ htm, ih hkm]

/-- **Step-function uniform approximation on compact intervals.** Any function `u : ℝ → E_in`
continuous on `[a, b]` with values in `B` has its half-open truncation
`fun t ↦ if t ∈ Set.Ico a b then u t else c₀` (for `c₀ ∈ B`) in the `UniformFun ℝ E_in`
closure of finitely concatenated constant mappings from `B`. -/
theorem mem_closure_finitelyConcatenated_of_continuousOn
    {E_in : Type*} [PseudoMetricSpace E_in]
    {a b : ℝ} (hab : a ≤ b) {B : Set E_in} {c₀ : E_in} (hc₀ : c₀ ∈ B)
    {u : ℝ → E_in} (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_mem : ∀ t ∈ Set.Icc a b, u t ∈ B) :
    UniformFun.ofFun (fun t ↦ if t ∈ Set.Ico a b then u t else c₀) ∈
      closure (UniformFun.ofFun '' finitelyConcatenated (Set.image (fun c _ ↦ c) B)) := by
  let S : Set (ℝ → E_in) := Set.image (fun c _ ↦ c) B
  let f : ℝ → E_in := fun t ↦ if t ∈ Set.Ico a b then u t else c₀
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hfeq : f = fun _ ↦ c₀ := by
      ext t
      simp [f]
    refine subset_closure ⟨f, ?_, rfl⟩
    rw [hfeq]
    exact subset_finitelyConcatenated S ⟨c₀, hc₀, rfl⟩
  · rw [EMetric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, _, hr_pos_e, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp
      (by simpa only [ENNReal.ofReal_zero] using hε : (0 : ℝ≥0∞) < ε)
    have hr_pos : 0 < r := ENNReal.ofReal_pos.mp hr_pos_e
    have hr2_pos : 0 < r / 2 := half_pos hr_pos
    have hu_unif : UniformContinuousOn u (Set.Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hu_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hu_unif (r / 2) hr2_pos
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
    let N : ℕ := N₀ + 1
    have hN_pos : (0 : ℝ) < N := by positivity
    have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
    let h : ℝ := (b - a) / N
    have hh_pos : 0 < h := div_pos hba_pos hN_pos
    have hh_lt_δ : h < δ := by
      have hN_gt : (b - a) / δ < N := hN₀.trans (by exact_mod_cast Nat.lt_succ_self N₀)
      rw [div_lt_iff₀ hδ_pos] at hN_gt
      exact (div_lt_iff₀ hN_pos).mpr (mul_comm δ (N : ℝ) ▸ hN_gt)
    let node : ℕ → ℝ := fun k ↦ a + k * h
    have hmono : StrictMono node := by
      intro i j hij
      dsimp [node]
      exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh_pos) a
    have hnode0 : node 0 = a := by simp [node]
    have hnodeN : node N = b := by
      dsimp [node, h]
      field_simp [hN_pos.ne']
      ring
    let val : ℕ → E_in := fun k ↦ if k < N then u (node k) else c₀
    have hnode_mem : ∀ {k : ℕ}, k ≤ N → node k ∈ Set.Icc a b := fun {k} hk ↦ by
      refine ⟨?_, ?_⟩
      · dsimp [node]
        linarith [mul_nonneg (Nat.cast_nonneg k) hh_pos.le]
      · rw [← hnodeN]
        exact hmono.monotone hk
    have hval_mem : ∀ k, val k ∈ B := fun k ↦ by
      dsimp [val]
      split_ifs with hk
      · exact hu_mem (node k) (hnode_mem hk.le)
      · exact hc₀
    let g : ℝ → E_in := stepChain val node (fun _ ↦ c₀) (N + 1)
    have hg_mem : g ∈ finitelyConcatenated S :=
      stepChain_mem_finitelyConcatenated node ⟨c₀, hc₀, rfl⟩ hval_mem (N + 1)
    refine ⟨UniformFun.ofFun g, ⟨g, hg_mem, rfl⟩, ?_⟩
    have hed_le : edist (UniformFun.ofFun f) (UniformFun.ofFun g) ≤ ENNReal.ofReal (r / 2) := by
      rw [UniformFun.edist_le]
      intro t
      simp only [UniformFun.toFun_ofFun]
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hr2_pos.le]
      by_cases ht_lt : t < a
      · have hf_t : f t = c₀ := by simp [f, ht_lt]
        have hg_t : g t = c₀ := stepChain_of_lt val hmono (fun _ ↦ c₀) (hnode0 ▸ ht_lt) (N + 1)
        rw [hf_t, hg_t, dist_self]
        exact hr2_pos.le
      · have hta : a ≤ t := not_lt.mp ht_lt
        by_cases ht_ge : b ≤ t
        · have hf_t : f t = c₀ := by simp [f, ht_ge]
          have hg_t : g t = c₀ := by
            dsimp only [g]
            rw [stepChain_of_ge val node (fun _ ↦ c₀) (hnodeN ▸ ht_ge)]
            simp [val]
          rw [hf_t, hg_t, dist_self]
          exact hr2_pos.le
        · have htb : t < b := lt_of_not_ge ht_ge
          have hf_t : f t = u t := by simp [f, hta, htb]
          let k : ℕ := ⌊(t - a) / h⌋₊
          have hdiv_nn : 0 ≤ (t - a) / h := div_nonneg (sub_nonneg.mpr hta) hh_pos.le
          have hk_le : (k : ℝ) ≤ (t - a) / h := Nat.floor_le hdiv_nn
          have hk_lt : (t - a) / h < (k : ℝ) + 1 := Nat.lt_floor_add_one _
          have hk_lt_N : k < N := by
            have hlt_N : (t - a) / h < N := by
              rw [div_lt_iff₀ hh_pos]
              have : (N : ℝ) * h = b - a := by
                dsimp [h]
                field_simp [hN_pos.ne']
              linarith
            exact_mod_cast hk_le.trans_lt hlt_N
          have hk₁ : node k ≤ t := by
            have hmul := (le_div_iff₀ hh_pos).mp hk_le
            dsimp [node]
            linarith
          have hk₂ : t < node (k + 1) := by
            have hmul := (div_lt_iff₀ hh_pos).mp hk_lt
            dsimp [node]
            push_cast
            linarith
          have hg_t : g t = u (node k) := by
            have hstep := stepChain_of_mem_Ico val hmono (fun _ ↦ c₀)
              (Nat.succ_lt_succ hk_lt_N) hk₁ hk₂
            simpa [g, val, hk_lt_N] using hstep
          rw [hf_t, hg_t]
          refine (hδ t ⟨hta, htb.le⟩ (node k) (hnode_mem hk_lt_N.le) ?_).le
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk₁)]
          have hdiff : node (k + 1) - node k = h := by
            dsimp [node]
            push_cast
            ring
          linarith
    have hlt_r : ENNReal.ofReal (r / 2) < ENNReal.ofReal r :=
      (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (half_lt_self hr_pos)
    exact hed_le.trans_lt (hlt_r.trans hrε)

/-- Closed-interval variant of `PaperLib.ODE.mem_closure_finitelyConcatenated_of_continuousOn`
when the right-endpoint value agrees with the exterior constant (`u b = c₀`). -/
theorem mem_closure_finitelyConcatenated_Icc_of_continuousOn
    {E_in : Type*} [PseudoMetricSpace E_in]
    {a b : ℝ} (hab : a ≤ b) {B : Set E_in} {c₀ : E_in} (hc₀ : c₀ ∈ B)
    {u : ℝ → E_in} (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_mem : ∀ t ∈ Set.Icc a b, u t ∈ B) (hub : u b = c₀) :
    UniformFun.ofFun (fun t ↦ if t ∈ Set.Icc a b then u t else c₀) ∈
      closure (UniformFun.ofFun '' finitelyConcatenated (Set.image (fun c _ ↦ c) B)) := by
  have hfun : (fun t ↦ if t ∈ Set.Icc a b then u t else c₀) =
      (fun t ↦ if t ∈ Set.Ico a b then u t else c₀) := by
    ext t
    by_cases htb : t = b
    · subst htb
      simp [hab, hub]
    · by_cases ht : t ∈ Set.Ico a b
      · have htcc : t ∈ Set.Icc a b := ⟨ht.1, ht.2.le⟩
        simp [ht, htcc]
      · have htcc : t ∉ Set.Icc a b := fun h ↦ ht ⟨h.1, lt_of_le_of_ne h.2 htb⟩
        simp [ht, htcc]
  rw [hfun]
  exact mem_closure_finitelyConcatenated_of_continuousOn hab hc₀ hu_cont hu_mem

private lemma exists_const_right_of_mem_finitelyConcatenated {E_in : Type*}
    {S : Set (ℝ → E_in)} (hconst : ∀ h ∈ S, ∀ s t : ℝ, h s = h t)
    {g : ℝ → E_in} (hg : g ∈ finitelyConcatenated S) (x : ℝ) :
    ∃ δ > 0, ∀ t ∈ Set.Ico x (x + δ), g t = g x := by
  rw [mem_finitelyConcatenated_iff] at hg
  induction hg with
  | base hgS =>
    exact ⟨1, one_pos, fun t _ ↦ hconst _ hgS t x⟩
  | concat t₀ _ _ ihu ihv =>
    by_cases hx : x < t₀
    · obtain ⟨δ₁, hδ₁, hu⟩ := ihu
      refine ⟨min δ₁ (t₀ - x), lt_min hδ₁ (sub_pos.mpr hx), fun t ht ↦ ?_⟩
      have ht₀ : t < t₀ := ht.2.trans_le (by linarith [min_le_right δ₁ (t₀ - x)])
      rw [concatInput_of_lt _ _ ht₀, concatInput_of_lt _ _ hx]
      exact hu t ⟨ht.1, ht.2.trans_le (add_le_add_right (min_le_left δ₁ (t₀ - x)) x)⟩
    · obtain ⟨δ₂, hδ₂, hv⟩ := ihv
      have hx_ge : t₀ ≤ x := not_lt.mp hx
      refine ⟨δ₂, hδ₂, fun t ht ↦ ?_⟩
      rw [concatInput_of_ge _ _ (hx_ge.trans ht.1), concatInput_of_ge _ _ hx_ge]
      exact hv t ht

/-- **Sharpness of half-open truncation at the right endpoint.** If `0 < dist (u b) c₀`
(e.g. `u b ≠ c₀` in a metric space), the closed-interval truncation
`fun t ↦ if t ∈ Set.Icc a b then u t else c₀` is NOT in the uniform closure of finitely
concatenated constant inputs from `B`, because every finitely concatenated constant input is
locally constant on `[b, b + δ)` while the truncation jumps at `b`. -/
theorem not_mem_closure_finitelyConcatenated_Icc_of_ne
    {E_in : Type*} [PseudoMetricSpace E_in]
    {a b : ℝ} (hab : a ≤ b) (B : Set E_in) {c₀ : E_in}
    {u : ℝ → E_in} (hub : 0 < dist (u b) c₀) :
    UniformFun.ofFun (fun t ↦ if t ∈ Set.Icc a b then u t else c₀) ∉
      closure (UniformFun.ofFun '' finitelyConcatenated (Set.image (fun c _ ↦ c) B)) := by
  intro hmem
  let f : ℝ → E_in := fun t ↦ if t ∈ Set.Icc a b then u t else c₀
  let ε : ℝ≥0∞ := ENNReal.ofReal (dist (u b) c₀ / 2)
  have hε_pos : 0 < ε := ENNReal.ofReal_pos.mpr (half_pos hub)
  obtain ⟨g₀, ⟨g, hg, rfl⟩, hdist⟩ := EMetric.mem_closure_iff.mp hmem ε hε_pos
  have hconst : ∀ h ∈ Set.image (fun (c : E_in) (_ : ℝ) ↦ c) B, ∀ s t : ℝ, h s = h t := by
    rintro h ⟨c, _, rfl⟩ _ _
    rfl
  obtain ⟨δ, hδ_pos, hg_const⟩ := exists_const_right_of_mem_finitelyConcatenated hconst hg b
  have hpt : ∀ t : ℝ, dist (f t) (g t) < dist (u b) c₀ / 2 := fun t ↦ by
    have hed : edist (f t) (g t) < ENNReal.ofReal (dist (u b) c₀ / 2) := by
      have hed_le : edist (f t) (g t) ≤
          edist (UniformFun.ofFun f) (UniformFun.ofFun g) :=
        UniformFun.edist_eval_le (f := UniformFun.ofFun f) (g := UniformFun.ofFun g) (x := t)
      exact hed_le.trans_lt hdist
    rw [edist_dist] at hed
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hub)).mp hed
  let t' : ℝ := b + δ / 2
  have ht'_mem : t' ∈ Set.Ico b (b + δ) :=
    ⟨by dsimp only [t']; linarith, by dsimp only [t']; linarith⟩
  have hfb : f b = u b := by simp [f, hab]
  have hft' : f t' = c₀ := by
    simp only [f, t', Set.mem_Icc, ite_eq_right_iff, and_imp]
    intro _ hle
    linarith
  have hgt' : g t' = g b := hg_const t' ht'_mem
  have htri : dist (u b) c₀ ≤ dist (f b) (g b) + dist (f t') (g t') := by
    calc
      dist (u b) c₀ = dist (f b) (f t') := by rw [hfb, hft']
      _ ≤ dist (f b) (g b) + dist (g b) (f t') := dist_triangle _ _ _
      _ = dist (f b) (g b) + dist (f t') (g t') := by rw [← hgt', dist_comm (g t') (f t')]
  linarith [hpt b, hpt t']

end StepApproximation

/-! ### 4. Exponential Flow Example and Consistency Checks -/

section Witnesses

/-- Concrete exponential flow witness `expFlow u t₁ t₂ x = exp(-(t₂ - t₁)) * x`. -/
@[expose] noncomputable def expFlow (_u : ℝ → ℝ) (t₁ t₂ x : ℝ) : ℝ :=
  Real.exp (-(t₂ - t₁)) * x

/-- Definitional unfolding of `PaperLib.ODE.expFlow`. -/
theorem expFlow_def (u : ℝ → ℝ) (t₁ t₂ x : ℝ) :
    expFlow u t₁ t₂ x = Real.exp (-(t₂ - t₁)) * x :=
  rfl

private theorem expFlow_contractingWith_witness {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    ContractingWith ⟨Real.exp (-1 * (t₂ - t₁)), (Real.exp_pos _).le⟩
      (expFlow (fun t ↦ if t ∈ Set.Ico (0 : ℝ) 1 then t else 0) t₁ t₂) := by
  let B : Set ℝ := Set.Icc (-1) 1
  let U : Set (ℝ → ℝ) := Set.image (fun c _ ↦ c) B
  have hc₀ : (0 : ℝ) ∈ B := ⟨by norm_num, by norm_num⟩
  have hconst : ∀ f ∈ U, ∀ s t : ℝ, f (s + t) = f s := by
    rintro f ⟨c, _, rfl⟩ s t
    rfl
  have hid : ∀ f s, expFlow f s s = id := fun f s ↦ by
    ext x
    simp [expFlow_def]
  have hcocycle : ∀ f g s₁ s₂ s₃, s₁ ≤ s₂ → s₂ ≤ s₃ →
      expFlow g s₂ s₃ ∘ expFlow f s₁ s₂ = expFlow (concatInput f g s₂) s₁ s₃ :=
    fun f g s₁ s₂ s₃ _ _ ↦ by
    ext x
    simp only [Function.comp_apply, expFlow_def]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hshift : ∀ f T s₁ s₂,
      expFlow f s₁ s₂ = expFlow (fun t ↦ f (t + T)) (s₁ - T) (s₂ - T) := fun f T s₁ s₂ ↦ by
    ext x
    simp only [expFlow_def]
    congr 2
    ring
  have hcontract : ∀ f ∈ U, ∀ t ≥ 0, ∀ x y : ℝ,
      dist (expFlow f 0 t x) (expFlow f 0 t y) ≤ Real.exp (-1 * t) * dist x y := by
    intro f _ t _ x y
    simp only [expFlow_def, sub_zero, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (Real.exp_pos _), neg_one_mul]
    exact le_rfl
  have hf_mem :
      UniformFun.ofFun (fun t ↦ if t ∈ Set.Ico (0 : ℝ) 1 then t else 0) ∈
        closure (UniformFun.ofFun '' finitelyConcatenated U) :=
    mem_closure_finitelyConcatenated_of_continuousOn zero_le_one hc₀
      continuousOn_id fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hφ_cont : ContinuousAt
      (fun u : ℝ →ᵤ ℝ ↦ (UniformFun.ofFun (expFlow (UniformFun.toFun u) t₁ t₂) : ℝ →ᵤ ℝ))
      (UniformFun.ofFun (fun t ↦ if t ∈ Set.Ico (0 : ℝ) 1 then t else 0)) := by
    have hconst_map :
        (fun u : ℝ →ᵤ ℝ ↦
          (UniformFun.ofFun (expFlow (UniformFun.toFun u) t₁ t₂) : ℝ →ᵤ ℝ)) =
          fun _ ↦ UniformFun.ofFun (fun x ↦ Real.exp (-(t₂ - t₁)) * x) :=
      rfl
    rw [hconst_map]
    exact continuousAt_const
  exact contractingWith_of_mem_closure_finitelyConcatenated
    (by norm_num : (-1 : ℝ) < 0) hconst hid hcocycle hshift hcontract ht hf_mem hφ_cont

private theorem expFlow_not_contraction_reversed_witness (u : ℝ → ℝ) (K : ℝ≥0) :
    ¬ ContractingWith K (expFlow u 1 0) := by
  intro hK
  have hdist : dist (expFlow u 1 0 1) (expFlow u 1 0 0) ≤ (K : ℝ) * dist (1 : ℝ) 0 :=
    hK.2.dist_le_mul 1 0
  have hval : dist (expFlow u 1 0 1) (expFlow u 1 0 0) = Real.exp 1 := by
    simp [expFlow_def, abs_of_pos (Real.exp_pos _)]
  have hKlt : (K : ℝ) < 1 := hK.1
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  simp only [dist_zero_right, Real.norm_eq_abs, abs_one, mul_one] at hdist
  linarith

end Witnesses

end PaperLib.ODE
