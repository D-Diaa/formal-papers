module

public import PaperLib.Analysis.Calculus.GlobalInverse.Basic
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.LowDimTopology.FourManifold.FourManifoldClassification
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.CompactOpen

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Global Asymptotic Stability, Smooth and Morse Lyapunov Functions, and $C^r$ Vector Field Spaces

This module provides reusable foundations in `namespace ODE` for global asymptotic stability of
autonomous ordinary differential equations $\dot{x} = f(x)$ on Euclidean spaces
`EuclideanSpace ℝ (Fin n)`:

1. **Forward-complete global asymptotic stability (`ODE.IsForwardCompleteGAS`)**: forward
   completeness on $[0, \infty)$, Lyapunov stability, and global attractivity on $\mathbb{R}^n$.
2. **Smooth and Morse Lyapunov functions (`ODE.IsSmoothLyapunovFor`, `ODE.IsMorseFunction`,
   `ODE.IsMorseLyapunovFor`)**: smooth proper strict Lyapunov functions, non-degenerate critical
   point regularity, positive-definite Hessian at the equilibrium, and the global Lyapunov
   converse sufficiency theorem `ODE.IsForwardCompleteGAS.of_isSmoothLyapunovFor`.
3. **Global quadraticizable class (`ODE.quadLyapunovClass`) and diffeomorphism pushforward
   (`ODE.pushforwardVectorField`)**: smooth nonnegative functions globally conjugate via
   $C^\infty$ diffeomorphisms to $y \mapsto \inf V + \|y\|_2^2$, and invariance of smooth and
   Morse Lyapunov certificates under diffeomorphisms.
4. **Compact-open $C^r$ spaces of stable vector fields (`ODE.crCompactOpenTopology`,
   `ODE.GasVectorFieldSpace`, `ODE.HyperbolicGasVectorFieldSpace`)**: the weak (compact-open)
   $C^r$ topology induced by iterated Fréchet derivatives up to order $r \in \mathbb{N}_{\ge 1}
   \cup \{\infty\}$, and the subspace of systems with hyperbolic equilibrium at the origin.
5. **External conditional hypotheses (`ODE.BoumalCriscitielloRebjockQuadraticization`,
   `ODE.KvalheimPathConnectedGasFiveImpliesSPC4`)**: canonical `Prop` predicates capturing the
   global quadraticization of coercive Morse functions (Boumal, Criscitiello, and Rebjock, 2026)
   and the dimension-five path-connectedness implication for the smooth four-dimensional
   Poincaré conjecture (Kvalheim, 2025).

## Main declarations

- `ODE.IsForwardCompleteGAS`: forward-complete global asymptotic stability of an equilibrium.
- `ODE.IsSmoothLyapunovFor`: smooth, coercive, strict Lyapunov function certifying stability.
- `ODE.IsForwardCompleteGAS.of_isSmoothLyapunovFor`: existence of a smooth Lyapunov function
  implies forward-complete global asymptotic stability for $C^1$ vector fields.
- `ODE.IsMorseFunction`, `ODE.IsMorseLyapunovFor`: Morse functions and Lyapunov functions with
  positive-definite Hessian at the equilibrium.
- `ODE.quadLyapunovClass`: class $\mathscr{V}$ of $C^\infty$ functions globally quadraticizable
  by a $C^\infty$ diffeomorphism.
- `ODE.pushforwardVectorField`: pushforward $(\varphi_* f)(y) = D\varphi(\varphi^{-1}(y))
  (f(\varphi^{-1}(y)))$ of a vector field under a global diffeomorphism.
- `ODE.crCompactOpenTopology`, `ODE.GasVectorFieldSpace`, `ODE.HyperbolicGasVectorFieldSpace`:
  spaces $\mathcal{S}^r_0(\mathbb{R}^n)$ and $\mathcal{HS}^r_0(\mathbb{R}^n)$ equipped with the
  compact-open $C^r$ topology.
- `ODE.BoumalCriscitielloRebjockQuadraticization`, `ODE.KvalheimPathConnectedGasFiveImpliesSPC4`:
  explicit `Prop` predicates for the external global quadraticization and dimension-five SPC4
  implications.
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace Topology

namespace ODE

/-! ### 1. Forward-Complete Global Asymptotic Stability -/

section GASDefs

variable {n : ℕ}

/-- An equilibrium `x₀ : EuclideanSpace ℝ (Fin n)` of an autonomous vector field
`f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is **forward-complete globally
asymptotically stable** (`GAS`) if every initial state admits a global forward solution on
`[0, ∞)`, `x₀` is Lyapunov stable, and every global forward solution converges to `x₀` as
`t → +∞`. -/
def IsForwardCompleteGAS (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ y₀ : EuclideanSpace ℝ (Fin n),
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), IsGlobalForwardODESol f univ y₀ γ) ∧
    IsGloballyAsymptoticallyStableIn f univ x₀

/-- Definitional unfolding of `ODE.IsForwardCompleteGAS`. -/
theorem isForwardCompleteGAS_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsForwardCompleteGAS f x₀ =
      ((∀ y₀ : EuclideanSpace ℝ (Fin n),
          ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), IsGlobalForwardODESol f univ y₀ γ) ∧
        IsGloballyAsymptoticallyStableIn f univ x₀) := rfl

/-- Characterization of `ODE.IsForwardCompleteGAS`. -/
@[grind =]
theorem isForwardCompleteGAS_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} :
    IsForwardCompleteGAS f x₀ ↔
      (∀ y₀ : EuclideanSpace ℝ (Fin n),
          ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), IsGlobalForwardODESol f univ y₀ γ) ∧
        IsGloballyAsymptoticallyStableIn f univ x₀ := Iff.rfl

/-- Forward completeness extracted from `ODE.IsForwardCompleteGAS`. -/
theorem IsForwardCompleteGAS.exists_globalForwardODESol
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : IsForwardCompleteGAS f x₀) (y₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), IsGlobalForwardODESol f univ y₀ γ :=
  hf.1 y₀

/-- Global asymptotic stability in `Set.univ` extracted from `ODE.IsForwardCompleteGAS`. -/
theorem IsForwardCompleteGAS.isGloballyAsymptoticallyStableIn
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : IsForwardCompleteGAS f x₀) :
    IsGloballyAsymptoticallyStableIn f univ x₀ :=
  hf.2

/-- Lyapunov stability extracted from `ODE.IsForwardCompleteGAS`. -/
theorem IsForwardCompleteGAS.isLyapunovStable
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : IsForwardCompleteGAS f x₀) :
    IsLyapunovStable f x₀ :=
  hf.2.isLyapunovStable

/-- Equilibrium vanishing `f x₀ = 0` extracted from `ODE.IsForwardCompleteGAS`. -/
theorem IsForwardCompleteGAS.apply_eq_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : IsForwardCompleteGAS f x₀) :
    f x₀ = 0 :=
  hf.isLyapunovStable.apply_eq_zero

/-- Global attractivity extracted from `ODE.IsForwardCompleteGAS`. -/
theorem IsForwardCompleteGAS.tendsto_atTop
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : IsForwardCompleteGAS f x₀) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsGlobalForwardODESol f univ (γ 0) γ) :
    Tendsto γ atTop (𝓝 x₀) :=
  hf.2.2.2 γ hγ (mem_univ _)

end GASDefs

/-! ### 2. Smooth and Morse Lyapunov Functions -/

section LyapunovDefs

variable {n : ℕ}

/-- A function `V : EuclideanSpace ℝ (Fin n) → ℝ` is a **smooth Lyapunov function** for `f` at `x₀`
if `V` is `C^∞`, `V x₀ = 0`, `V x > 0` for `x ≠ x₀`, every sublevel set `{x | V x ≤ c}` (`c ≥ 0`)
is compact (coercivity), and `⟪gradient V x, f x⟫_ℝ < 0` for all `x ≠ x₀`. -/
def IsSmoothLyapunovFor (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ V ∧
    V x₀ = 0 ∧
    (∀ x : EuclideanSpace ℝ (Fin n), x ≠ x₀ → 0 < V x) ∧
    (∀ c : ℝ, 0 ≤ c → IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c}) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), x ≠ x₀ → ⟪gradient V x, f x⟫_ℝ < 0)

/-- Definitional unfolding of `ODE.IsSmoothLyapunovFor`. -/
theorem isSmoothLyapunovFor_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (V : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSmoothLyapunovFor f x₀ V =
      (ContDiff ℝ ∞ V ∧
        V x₀ = 0 ∧
        (∀ x : EuclideanSpace ℝ (Fin n), x ≠ x₀ → 0 < V x) ∧
        (∀ c : ℝ, 0 ≤ c → IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c}) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), x ≠ x₀ → ⟪gradient V x, f x⟫_ℝ < 0)) := rfl

/-- Characterization of `ODE.IsSmoothLyapunovFor`. -/
@[grind =]
theorem isSmoothLyapunovFor_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSmoothLyapunovFor f x₀ V ↔
      ContDiff ℝ ∞ V ∧
        V x₀ = 0 ∧
        (∀ x : EuclideanSpace ℝ (Fin n), x ≠ x₀ → 0 < V x) ∧
        (∀ c : ℝ, 0 ≤ c → IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c}) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), x ≠ x₀ → ⟪gradient V x, f x⟫_ℝ < 0) := Iff.rfl

theorem IsSmoothLyapunovFor.contDiff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsSmoothLyapunovFor f x₀ V) : ContDiff ℝ ∞ V := hV.1

theorem IsSmoothLyapunovFor.apply_zero {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsSmoothLyapunovFor f x₀ V) : V x₀ = 0 := hV.2.1

theorem IsSmoothLyapunovFor.pos_of_ne {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsSmoothLyapunovFor f x₀ V) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ x₀) :
    0 < V x := hV.2.2.1 x hx

theorem IsSmoothLyapunovFor.nonneg {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsSmoothLyapunovFor f x₀ V) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ V x := by
  rcases eq_or_ne x x₀ with rfl | hx
  · simp [hV.apply_zero]
  · exact (hV.pos_of_ne hx).le

theorem IsSmoothLyapunovFor.eq_zero_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsSmoothLyapunovFor f x₀ V) (x : EuclideanSpace ℝ (Fin n)) :
    V x = 0 ↔ x = x₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hV.apply_zero⟩
  by_contra hx
  exact (hV.pos_of_ne hx).ne' h

theorem IsSmoothLyapunovFor.isCompact_sublevel
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsSmoothLyapunovFor f x₀ V) {c : ℝ} (hc : 0 ≤ c) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c} := hV.2.2.2.1 c hc

theorem IsSmoothLyapunovFor.inner_gradient_neg
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsSmoothLyapunovFor f x₀ V)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ x₀) :
    ⟪gradient V x, f x⟫_ℝ < 0 := hV.2.2.2.2 x hx

theorem IsSmoothLyapunovFor.fderiv_apply_neg
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsSmoothLyapunovFor f x₀ V)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ x₀) :
    fderiv ℝ V x (f x) < 0 := by
  rw [← inner_gradient_left]
  exact hV.inner_gradient_neg hx

/-- The unique critical point of a smooth Lyapunov function is the equilibrium `x₀`. -/
theorem IsSmoothLyapunovFor.gradient_eq_zero_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsSmoothLyapunovFor f x₀ V)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient V x = 0 ↔ x = x₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hx
    have hneg := hV.inner_gradient_neg hx
    rw [h, inner_zero_left] at hneg
    exact lt_irrefl 0 hneg
  · subst h
    have hmin : IsLocalMin V x := Filter.Eventually.of_forall fun y ↦ by
      rw [hV.apply_zero]
      exact hV.nonneg y
    have hf0 : fderiv ℝ V x = 0 := hmin.fderiv_eq_zero
    apply ext_inner_right ℝ
    intro y
    rw [inner_gradient_left, hf0, zero_apply, inner_zero_left]

private lemma contDiff_nat_of_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    ContDiff ℝ k g :=
  hg.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma antitoneOn_lyapunov_of_localSol
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsSmoothLyapunovFor f x₀ V)
    {T : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsLocalForwardODESol f univ (γ 0) T γ) :
    AntitoneOn (fun t ↦ V (γ t)) (Icc 0 T) := by
  rcases eq_or_lt_of_le hγ.nonneg with hT0 | _hT0
  · subst hT0; intro a ha b hb _; simp [le_antisymm ha.2 ha.1, le_antisymm hb.2 hb.1]
  · have hVdiff : Differentiable ℝ V := hV.contDiff.differentiable (by simp)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t ↦ fderiv ℝ V (γ t) (f (γ t)))
      (fun t ht ↦ (hVdiff.continuous.continuousWithinAt).comp
        ((hγ.hasDerivWithinAt ht).continuousWithinAt) (mapsTo_univ _ _))
      (fun t ht ↦ ?_) (fun t _ ↦ ?_)
    · rw [interior_Icc] at ht
      have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      exact ((hVdiff (γ t)).hasFDerivAt.comp_hasDerivAt t
        ((hγ.hasDerivWithinAt ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2))).hasDerivWithinAt
    · rcases eq_or_ne (γ t) x₀ with heq | hne
      · rw [heq]
        have hmin : IsLocalMin V x₀ := Filter.Eventually.of_forall fun y ↦ by
          rw [hV.apply_zero]; exact hV.nonneg y
        rw [hmin.fderiv_eq_zero, zero_apply]
      · exact (hV.fderiv_apply_neg hne).le

/-- **Sufficiency of a smooth Lyapunov function for GAS**: if `f` is `C¹` and admits a smooth
coercive strict Lyapunov function `V` at `x₀`, then `x₀` is forward-complete globally
asymptotically stable under `f`. -/
theorem IsForwardCompleteGAS.of_isSmoothLyapunovFor
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hV : IsSmoothLyapunovFor f x₀ V) :
    IsForwardCompleteGAS f x₀ := by
  have hVdiff : Differentiable ℝ V := hV.contDiff.differentiable (by simp)
  have hglobal : ∀ y₀ : EuclideanSpace ℝ (Fin n),
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), IsGlobalForwardODESol f univ y₀ γ := by
    intro y₀
    obtain ⟨γ, hγ0, hγ, _⟩ := existsUnique_globalForward_of_lyapunov_compactSublevel
      isOpen_univ hf.contDiffOn (W := V) (W' := fderiv ℝ V)
      (fun x _ ↦ (hVdiff x).hasFDerivAt)
      (fun x _ ↦ by
        rcases eq_or_ne x x₀ with rfl | hx
        · have hmin : IsLocalMin V x := Filter.Eventually.of_forall fun y ↦ by
            rw [hV.apply_zero]; exact hV.nonneg y
          rw [hmin.fderiv_eq_zero, zero_apply]
        · exact (hV.fderiv_apply_neg hx).le)
      0 (fun _ _ ↦ rfl) (mem_univ y₀)
      (by
        convert hV.isCompact_sublevel (hV.nonneg y₀) using 1
        ext x; simp)
    exact ⟨γ, hγ0, fun _ _ ↦ mem_univ _, fun t ht ↦ (hγ t ht).2.2.2.hasDerivWithinAt⟩
  have hstab : IsLyapunovStable f x₀ := by
    refine ⟨?_, fun ε hε ↦ ?_⟩
    · by_contra hf0
      obtain ⟨γ, hγ⟩ := hglobal x₀
      have hγ0 : γ 0 = x₀ := hγ.1
      have hV0 : V (γ 0) = 0 := by rw [hγ0, hV.apply_zero]
      have hloc1 : IsLocalForwardODESol f univ (γ 0) 1 γ :=
        ⟨zero_le_one, rfl, fun _ _ ↦ mem_univ _,
          fun t ht ↦ (hγ.2.2 t ht.1).mono Icc_subset_Ici_self⟩
      have hanti1 := antitoneOn_lyapunov_of_localSol hV hloc1
      have hconst_V : ∀ t ∈ Icc (0 : ℝ) 1, γ t = x₀ := fun t ht ↦ by
        have ht0 : V (γ t) ≤ 0 := by
          calc V (γ t) ≤ V (γ 0) := hanti1 ⟨le_rfl, zero_le_one⟩ ht ht.1
            _ = 0 := hV0
        exact (hV.eq_zero_iff (γ t)).mp (le_antisymm ht0 (hV.nonneg _))
      have hd_zero : HasDerivWithinAt γ 0 (Icc 0 1) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) x₀).congr (fun t ht ↦ hconst_V t ht)
          (hconst_V 0 ⟨le_rfl, zero_le_one⟩)
      have hd_f : HasDerivWithinAt γ (f x₀) (Icc 0 1) 0 := by
        have h1 := (hγ.2.2 0 le_rfl).mono (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0)
        rwa [hγ0] at h1
      have heq1 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L 1)
        ((uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq hd_f hd_zero)
      simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at heq1
      exact hf0 heq1
    · let K₁ := {x : EuclideanSpace ℝ (Fin n) | V x ≤ 1}
      have hK₁ : IsCompact K₁ := hV.isCompact_sublevel zero_le_one
      let A := K₁ \ ball x₀ ε
      have hA : IsCompact A := hK₁.diff isOpen_ball
      have hVcont : Continuous V := hVdiff.continuous
      obtain ⟨c, hc_pos, hc_le⟩ : ∃ c > 0, ∀ x ∈ A, c ≤ V x := by
        rcases A.eq_empty_or_nonempty with hA_empty | hA_ne
        · exact ⟨1, zero_lt_one, fun x hx ↦ by simp [hA_empty] at hx⟩
        · obtain ⟨xm, hxm_mem, hxm_min⟩ := hA.exists_isMinOn hA_ne hVcont.continuousOn
          have hxm_ne : xm ≠ x₀ := fun h ↦ hxm_mem.2 (h ▸ Metric.mem_ball_self hε)
          exact ⟨V xm, hV.pos_of_ne hxm_ne, fun x hx ↦ hxm_min hx⟩
      let c₀ := min (1 / 2) (c / 2)
      have hc₀ : 0 < c₀ := lt_min (by norm_num) (half_pos hc_pos)
      have hopen : IsOpen {x : EuclideanSpace ℝ (Fin n) | V x < c₀} :=
        isOpen_lt hVcont continuous_const
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x₀ (by simp [hV.apply_zero, hc₀])
      refine ⟨δ, hδ, fun T hT γ hγ h0 t ht ↦ ?_⟩
      have hVt_lt : V (γ t) < c₀ := by
        have hanti := antitoneOn_lyapunov_of_localSol hV hγ
        calc V (γ t) ≤ V (γ 0) := hanti ⟨le_rfl, hT⟩ ht ht.1
          _ < c₀ := hball (by rwa [Metric.mem_ball, dist_eq_norm])
      have hVt_le1 : γ t ∈ K₁ := le_trans hVt_lt.le (le_trans (min_le_left _ _) (by norm_num))
      by_contra hnot
      rw [← dist_eq_norm, ← Metric.mem_ball] at hnot
      have hle_c : c ≤ V (γ t) := hc_le (γ t) ⟨hVt_le1, hnot⟩
      linarith [min_le_right (1 / 2) (c / 2)]
  refine ⟨hglobal, mem_univ x₀, hstab, fun γ hγ _ ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hstab_glob⟩ := hstab.norm_lt_of_global hε
  let K₀ := {x : EuclideanSpace ℝ (Fin n) | V x ≤ V (γ 0)}
  have hK₀ : IsCompact K₀ := hV.isCompact_sublevel (hV.nonneg (γ 0))
  let B := K₀ \ ball x₀ δ
  have hB : IsCompact B := hK₀.diff isOpen_ball
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -fderiv ℝ V x (f x)
  have hg_cont : Continuous g := by
    have hfd_cont : Continuous (fderiv ℝ V) :=
      (contDiff_nat_of_infty hV.contDiff 2).continuous_fderiv (by norm_num)
    exact (hfd_cont.clm_apply hf.continuous).neg
  obtain ⟨m, hm_pos, hm_le⟩ : ∃ m > 0, ∀ x ∈ B, m ≤ g x := by
    rcases B.eq_empty_or_nonempty with hB_empty | hB_ne
    · exact ⟨1, zero_lt_one, fun x hx ↦ by simp [hB_empty] at hx⟩
    · obtain ⟨xm, hxm_mem, hxm_min⟩ := hB.exists_isMinOn hB_ne hg_cont.continuousOn
      have hxm_ne : xm ≠ x₀ := fun h ↦ hxm_mem.2 (h ▸ Metric.mem_ball_self hδ)
      exact ⟨g xm, neg_pos.mpr (hV.fderiv_apply_neg hxm_ne), fun x hx ↦ hxm_min hx⟩
  let T := V (γ 0) / m + 1
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  have htT : T ≤ t := (le_max_left T 0).trans ht
  suffices hex : ∃ s ∈ Icc (0 : ℝ) t, ‖γ s - x₀‖ < δ by
    obtain ⟨s, hs, hs_lt⟩ := hex
    let γ_shift : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ γ (s + τ)
    have hγ_shift : IsGlobalForwardODESol f univ (γ_shift 0) γ_shift := by
      refine ⟨by simp [γ_shift], fun _ _ ↦ mem_univ _, fun τ hτ ↦ ?_⟩
      simpa only [γ_shift, add_zero, Function.comp_def, one_smul] using
        (hγ.2.2 (s + τ) (add_nonneg hs.1 hτ)).scomp τ
          ((hasDerivWithinAt_id τ (Ici 0)).const_add s)
          (fun u (hu : 0 ≤ u) ↦ add_nonneg hs.1 hu)
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    rw [dist_eq_norm]
    simpa [γ_shift, add_sub_cancel] using
      hstab_glob γ_shift hγ_shift (by simpa [γ_shift] using hs_lt) (t - s) hts
  by_contra hfar
  push Not at hfar
  have hloc_t : IsLocalForwardODESol f univ (γ 0) t γ :=
    ⟨ht0, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ (hγ.2.2 s hs.1).mono Icc_subset_Ici_self⟩
  have hanti : AntitoneOn (fun s ↦ V (γ s)) (Icc 0 t) :=
    antitoneOn_lyapunov_of_localSol hV hloc_t
  have h_in_B : ∀ s ∈ Icc (0 : ℝ) t, γ s ∈ B := fun s hs ↦ by
    refine ⟨?_, ?_⟩
    · exact hanti ⟨le_rfl, ht0⟩ hs hs.1
    · rw [Metric.mem_ball, dist_eq_norm, not_lt]
      exact hfar s hs
  have hV_bound : V (γ t) - V (γ 0) ≤ -m * t := by
    have hderiv_le : ∀ s ∈ Ioo (0 : ℝ) t,
        HasDerivWithinAt (fun u ↦ V (γ u)) (fderiv ℝ V (γ s) (f (γ s))) (Icc 0 t) s ∧
          fderiv ℝ V (γ s) (f (γ s)) ≤ -m := fun s hs ↦ by
      have hs' : s ∈ Icc (0 : ℝ) t := Ioo_subset_Icc_self hs
      refine ⟨((hVdiff (γ s)).hasFDerivAt.comp_hasDerivAt s
        ((hγ.2.2 s hs'.1).hasDerivAt (Ici_mem_nhds hs.1))).hasDerivWithinAt, ?_⟩
      have hgm := hm_le (γ s) (h_in_B s hs')
      dsimp [g] at hgm
      linarith
    have hcont_V : ContinuousOn (fun u ↦ V (γ u)) (Icc 0 t) :=
      hVdiff.continuous.comp_continuousOn ((hγ.continuousOn).mono Icc_subset_Ici_self)
    have hdiff_on : DifferentiableOn ℝ (fun u ↦ V (γ u)) (interior (Icc 0 t)) := by
      rw [interior_Icc]
      exact fun s hs ↦ ((hderiv_le s hs).1.mono Ioo_subset_Icc_self).differentiableWithinAt
    have hslope : ∀ s ∈ interior (Icc 0 t), deriv (fun u ↦ V (γ u)) s ≤ -m := by
      rw [interior_Icc]
      exact fun s hs ↦ by
        rw [((hderiv_le s hs).1.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
        exact (hderiv_le s hs).2
    have hsub_le := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 t) hcont_V hdiff_on
      hslope 0 ⟨le_rfl, ht0⟩ t ⟨ht0, le_rfl⟩ ht0
    linarith
  have hVt_nonneg : 0 ≤ V (γ t) := hV.nonneg (γ t)
  have hm_mul : V (γ 0) + m ≤ m * t := by
    calc V (γ 0) + m = m * (V (γ 0) / m + 1) := by field_simp [hm_pos.ne']
      _ = m * T := rfl
      _ ≤ m * t := mul_le_mul_of_nonneg_left htT hm_pos.le
  linarith

/-- A `C²` function `g : EuclideanSpace ℝ (Fin n) → ℝ` is a **Morse function** if every critical
point `x` (`gradient g x = 0`) is non-degenerate (`fderiv ℝ (fderiv ℝ g) x` is non-degenerate as a
bilinear form). -/
def IsMorseFunction (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 2 g ∧
    ∀ x : EuclideanSpace ℝ (Fin n), gradient g x = 0 →
      ∀ u : EuclideanSpace ℝ (Fin n),
        (∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ (fderiv ℝ g) x u v = 0) → u = 0

/-- Definitional unfolding of `ODE.IsMorseFunction`. -/
theorem isMorseFunction_def (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsMorseFunction g =
      (ContDiff ℝ 2 g ∧
        ∀ x : EuclideanSpace ℝ (Fin n), gradient g x = 0 →
          ∀ u : EuclideanSpace ℝ (Fin n),
            (∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ (fderiv ℝ g) x u v = 0) → u = 0) := rfl

/-- Characterization of `ODE.IsMorseFunction`. -/
@[grind =]
theorem isMorseFunction_iff {g : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsMorseFunction g ↔
      ContDiff ℝ 2 g ∧
        ∀ x : EuclideanSpace ℝ (Fin n), gradient g x = 0 →
          ∀ u : EuclideanSpace ℝ (Fin n),
            (∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ (fderiv ℝ g) x u v = 0) → u = 0 := Iff.rfl

/-- A function `V : EuclideanSpace ℝ (Fin n) → ℝ` is a **Morse Lyapunov function** for `f` at `x₀`
if it is a smooth Lyapunov function for `f` at `x₀` whose Hessian at `x₀` is positive definite
(`0 < fderiv ℝ (fderiv ℝ V) x₀ u u` for all `u ≠ 0`). -/
def IsMorseLyapunovFor (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsSmoothLyapunovFor f x₀ V ∧
    ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x₀ u u

/-- Definitional unfolding of `ODE.IsMorseLyapunovFor`. -/
theorem isMorseLyapunovFor_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (V : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsMorseLyapunovFor f x₀ V =
      (IsSmoothLyapunovFor f x₀ V ∧
        ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x₀ u u) := rfl

/-- Characterization of `ODE.IsMorseLyapunovFor`. -/
@[grind =]
theorem isMorseLyapunovFor_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsMorseLyapunovFor f x₀ V ↔
      IsSmoothLyapunovFor f x₀ V ∧
        ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x₀ u u := Iff.rfl

theorem IsMorseLyapunovFor.isSmoothLyapunovFor
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsMorseLyapunovFor f x₀ V) :
    IsSmoothLyapunovFor f x₀ V := hV.1

theorem IsMorseLyapunovFor.hessian_pos
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsMorseLyapunovFor f x₀ V)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ V) x₀ u u := hV.2 u hu

/-- Every Morse Lyapunov function is a Morse function (`x₀` is its sole critical point, and
positive definiteness of the Hessian at `x₀` implies non-degeneracy). -/
theorem IsMorseLyapunovFor.isMorseFunction
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsMorseLyapunovFor f x₀ V) :
    IsMorseFunction V := by
  refine ⟨contDiff_nat_of_infty hV.1.contDiff 2, fun x hx u hu ↦ ?_⟩
  have hxx₀ : x = x₀ := (hV.1.gradient_eq_zero_iff x).mp hx
  subst hxx₀
  by_contra hu0
  have hpos := hV.hessian_pos hu0
  rw [hu u] at hpos
  exact lt_irrefl 0 hpos

end LyapunovDefs

/-! ### 3. Global Quadraticizable Class and Diffeomorphism Pushforward -/

section QuadAndPushforward

/-- The class `mathscr{V}` of `C^∞` nonnegative functions `V : EuclideanSpace ℝ (Fin n) → ℝ`
that are globally quadratic up to a global `C^∞` diffeomorphism `φ`:
`V (φ.symm y) = sInf (Set.range V) + ‖y‖ ^ 2`. -/
def quadLyapunovClass (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {V | ContDiff ℝ ∞ V ∧
    (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ V x) ∧
    ∃ φ : ContDiffDiffeomorph ℝ ∞ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      ∀ y : EuclideanSpace ℝ (Fin n), V (φ.symm y) = sInf (Set.range V) + ‖y‖ ^ 2}

/-- Membership characterization for `ODE.quadLyapunovClass`. -/
@[simp, grind =]
theorem mem_quadLyapunovClass_iff {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    V ∈ quadLyapunovClass n ↔
      ContDiff ℝ ∞ V ∧
      (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ V x) ∧
      ∃ φ : ContDiffDiffeomorph ℝ ∞ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
        ∀ y : EuclideanSpace ℝ (Fin n), V (φ.symm y) = sInf (Set.range V) + ‖y‖ ^ 2 := Iff.rfl

/-- When `V 0 = 0` and `V ≥ 0`, membership in `ODE.quadLyapunovClass n` gives a global `C^∞`
diffeomorphism `φ` fixing `0` with `V (φ.symm y) = ‖y‖ ^ 2`. -/
theorem mem_quadLyapunovClass_iff_of_apply_zero {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV0 : V 0 = 0) (hVnonneg : ∀ x, 0 ≤ V x) :
    V ∈ quadLyapunovClass n ↔
      ContDiff ℝ ∞ V ∧
      ∃ φ : ContDiffDiffeomorph ℝ ∞ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
        φ 0 = 0 ∧ ∀ y : EuclideanSpace ℝ (Fin n), V (φ.symm y) = ‖y‖ ^ 2 := by
  have hinf : sInf (Set.range V) = 0 := by
    apply le_antisymm
    · calc sInf (Set.range V) ≤ V 0 := csInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact hVnonneg x⟩ ⟨0, rfl⟩
        _ = 0 := hV0
    · exact le_csInf ⟨V 0, ⟨0, rfl⟩⟩ (by rintro _ ⟨x, rfl⟩; exact hVnonneg x)
  rw [mem_quadLyapunovClass_iff]
  refine ⟨fun ⟨hcd, _, φ, hφ⟩ ↦ ⟨hcd, φ, ?_, fun y ↦ by simpa [hinf] using hφ y⟩,
    fun ⟨hcd, φ, _, hφ⟩ ↦ ⟨hcd, hVnonneg, φ, fun y ↦ by simpa [hinf] using hφ y⟩⟩
  have hsymm0 : φ.symm 0 = 0 := by
    have h0' := hφ (φ 0)
    rw [φ.symm_apply_apply, hV0, hinf, zero_add] at h0'
    have hφ0 : φ 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0'.symm)
    calc φ.symm 0 = φ.symm (φ 0) := by rw [hφ0]
      _ = 0 := φ.symm_apply_apply 0
  calc φ 0 = φ (φ.symm 0) := by rw [hsymm0]
    _ = 0 := φ.apply_symm_apply 0

/-- Pushforward `(φ_* f)(y) = Dφ(φ⁻¹(y))(f(φ⁻¹(y)))` of a vector field `f : E → E` along a
global diffeomorphism `φ : ContDiffDiffeomorph ℝ m E F`. -/
noncomputable def pushforwardVectorField {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ∞ω}
    (φ : ContDiffDiffeomorph ℝ m E F) (f : E → E) (y : F) : F :=
  fderiv ℝ φ (φ.symm y) (f (φ.symm y))

/-- Definitional unfolding of `ODE.pushforwardVectorField`. -/
theorem pushforwardVectorField_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ∞ω}
    (φ : ContDiffDiffeomorph ℝ m E F) (f : E → E) (y : F) :
    pushforwardVectorField φ f y = fderiv ℝ φ (φ.symm y) (f (φ.symm y)) := rfl

/-- Pointwise evaluation of `ODE.pushforwardVectorField`. -/
@[simp, grind =]
theorem pushforwardVectorField_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ∞ω}
    (φ : ContDiffDiffeomorph ℝ m E F) (f : E → E) (y : F) :
    pushforwardVectorField φ f y = fderiv ℝ φ (φ.symm y) (f (φ.symm y)) := rfl

/-- Pushforward along a global `C^∞` diffeomorphism preserves `C^r` regularity (`r : ℕ∞`). -/
theorem pushforwardVectorField_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ∞}
    (φ : ContDiffDiffeomorph ℝ ∞ E F) {f : E → E} (hf : ContDiff ℝ r f) :
    ContDiff ℝ r (pushforwardVectorField φ f) := by
  have hdφ : ContDiff ℝ r (fderiv ℝ (φ : E → F)) := by
    have h1 : ContDiff ℝ (r + 1) (φ : E → F) :=
      φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
    exact h1.fderiv_right le_rfl
  have hdφ_r : ContDiff ℝ r (fun y : F ↦ fderiv ℝ (φ : E → F) (φ.symm y)) :=
    hdφ.comp (φ.contDiff_symm.of_le (WithTop.coe_le_coe.mpr le_top))
  have hf_r : ContDiff ℝ r (fun y : F ↦ f (φ.symm y)) :=
    hf.comp (φ.contDiff_symm.of_le (WithTop.coe_le_coe.mpr le_top))
  exact hdφ_r.clm_apply hf_r

/-- Pushing forward a vector field by a `C^∞` diffeomorphism `φ` with `φ x₀ = y₀` transports a
smooth Lyapunov function `V` to `y ↦ V (φ.symm y)`. -/
theorem IsSmoothLyapunovFor.pushforward {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ y₀ : EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsSmoothLyapunovFor f x₀ V)
    (φ : ContDiffDiffeomorph ℝ ∞ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hφ0 : φ x₀ = y₀) :
    IsSmoothLyapunovFor (pushforwardVectorField φ f) y₀ (fun y ↦ V (φ.symm y)) := by
  have hsymm0 : φ.symm y₀ = x₀ := by rw [← hφ0, φ.symm_apply_apply]
  refine ⟨hV.contDiff.comp φ.contDiff_symm, by simp [hsymm0, hV.apply_zero],
    fun y hy ↦ hV.pos_of_ne (fun h ↦ hy (by rw [← hφ0, ← h, φ.apply_symm_apply])),
    fun c hc ↦ ?_, fun y hy ↦ ?_⟩
  · have heq : {y : EuclideanSpace ℝ (Fin n) | V (φ.symm y) ≤ c} =
        φ '' {x : EuclideanSpace ℝ (Fin n) | V x ≤ c} := by
      ext y
      simp only [mem_ofPred_eq, mem_image]
      exact ⟨fun h ↦ ⟨φ.symm y, h, φ.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, φ.symm_apply_apply]⟩
    rw [heq]
    exact (hV.isCompact_sublevel hc).image φ.continuous_toFun
  · rw [inner_gradient_left]
    have hVdiff : DifferentiableAt ℝ V (φ.symm y) :=
      (hV.contDiff.differentiable (by simp)).differentiableAt
    have hsymm_diff : DifferentiableAt ℝ φ.symm y :=
      (φ.contDiff_symm.differentiable (by simp)).differentiableAt
    have hcomp : fderiv ℝ (fun z ↦ V (φ.symm z)) y =
        (fderiv ℝ V (φ.symm y)).comp (fderiv ℝ φ.symm y) :=
      (hVdiff.hasFDerivAt.comp y hsymm_diff.hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply, pushforwardVectorField_apply]
    have hinv : fderiv ℝ φ.symm y (fderiv ℝ φ (φ.symm y) (f (φ.symm y))) = f (φ.symm y) := by
      have hid := DFunLike.congr_fun (φ.fderiv_symm_comp_fderiv (by norm_num) (φ.symm y))
        (f (φ.symm y))
      simpa only [φ.apply_symm_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply] using hid
    rw [hinv]
    exact hV.fderiv_apply_neg (fun h ↦ hy (by rw [← hφ0, ← h, φ.apply_symm_apply]))

/-- Pushing forward a vector field by a `C^∞` diffeomorphism `φ` with `φ x₀ = y₀` preserves the
Morse Lyapunov property. -/
theorem IsMorseLyapunovFor.pushforward {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ y₀ : EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsMorseLyapunovFor f x₀ V)
    (φ : ContDiffDiffeomorph ℝ ∞ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hφ0 : φ x₀ = y₀) :
    IsMorseLyapunovFor (pushforwardVectorField φ f) y₀ (fun y ↦ V (φ.symm y)) := by
  refine ⟨hV.1.pushforward φ hφ0, fun u hu ↦ ?_⟩
  have hsymm0 : φ.symm y₀ = x₀ := by rw [← hφ0, φ.symm_apply_apply]
  have hVdiff : Differentiable ℝ V := hV.1.contDiff.differentiable (by simp)
  have hsymm_diff : Differentiable ℝ φ.symm := φ.contDiff_symm.differentiable (by simp)
  have hfd1 : fderiv ℝ (fun z ↦ V (φ.symm z)) =
      fun z ↦ (fderiv ℝ V (φ.symm z)).comp (fderiv ℝ φ.symm z) := by
    ext z v
    have hc : fderiv ℝ (fun w ↦ V (φ.symm w)) z =
        (fderiv ℝ V (φ.symm z)).comp (fderiv ℝ φ.symm z) :=
      ((hVdiff (φ.symm z)).hasFDerivAt.comp z (hsymm_diff z).hasFDerivAt).fderiv
    rw [hc, ContinuousLinearMap.comp_apply]
  rw [hfd1]
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ φ.symm y₀
  have hA_inj : Injective A := (φ.symm.fderivEquiv (by norm_num) y₀).injective
  have hAu_ne : A u ≠ 0 := fun h ↦ hu (hA_inj (h.trans (map_zero A).symm))
  have hV_c2 : ContDiff ℝ 2 (fderiv ℝ V) :=
    (contDiff_nat_of_infty hV.1.contDiff 3).fderiv_right (by norm_num)
  have hsymm_c2 : ContDiff ℝ 2 (fderiv ℝ φ.symm) :=
    (contDiff_nat_of_infty φ.contDiff_symm 3).fderiv_right (by norm_num)
  have hd_left : HasFDerivAt (fun z ↦ fderiv ℝ V (φ.symm z))
      ((fderiv ℝ (fderiv ℝ V) (φ.symm y₀)).comp (fderiv ℝ φ.symm y₀)) y₀ :=
    ((hV_c2.differentiable (by norm_num) (φ.symm y₀)).hasFDerivAt).comp y₀
      (hsymm_diff y₀).hasFDerivAt
  have hd_right : HasFDerivAt (fun z ↦ fderiv ℝ φ.symm z)
      (fderiv ℝ (fderiv ℝ φ.symm) y₀) y₀ :=
    (hsymm_c2.differentiable (by norm_num) y₀).hasFDerivAt
  have hd_comp : HasFDerivAt (fun z ↦ (fderiv ℝ V (φ.symm z)).comp (fderiv ℝ φ.symm z))
      (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ
        (fderiv ℝ V (φ.symm y₀))).comp (fderiv ℝ (fderiv ℝ φ.symm) y₀)) +
        (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ).flip
          (fderiv ℝ φ.symm y₀)).comp
          ((fderiv ℝ (fderiv ℝ V) (φ.symm y₀)).comp (fderiv ℝ φ.symm y₀)))) y₀ :=
    hd_left.clm_comp hd_right
  rw [hd_comp.fderiv]
  have hmin : IsLocalMin V x₀ := Filter.Eventually.of_forall fun y ↦ by
    rw [hV.1.apply_zero]; exact hV.1.nonneg y
  have hf0 : fderiv ℝ V x₀ = 0 := hmin.fderiv_eq_zero
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, hsymm0, hf0, zero_apply, zero_add]
  exact hV.hessian_pos hAu_ne

/-- Linearization of `ODE.pushforwardVectorField φ f` at `0` when `φ 0 = 0` and `f 0 = 0`:
`D(φ_* f)(0) = Dφ(0) ∘ Df(0) ∘ Dφ(0)⁻¹`. -/
theorem fderiv_pushforwardVectorField_zero {n : ℕ} {r : ℕ∞} (hr : 1 ≤ r)
    (φ : ContDiffDiffeomorph ℝ ∞ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hφ0 : φ 0 = 0) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ r f) (hf0 : f 0 = 0) :
    fderiv ℝ (pushforwardVectorField φ f) 0 =
      ((φ.fderivEquiv (by norm_num) 0 :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
        ((fderiv ℝ f 0).comp
          ((φ.fderivEquiv (by norm_num) 0).symm :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))) := by
  have hsymm0 : φ.symm 0 = 0 := calc
    φ.symm 0 = φ.symm (φ 0) := by rw [hφ0]
    _ = 0 := φ.symm_apply_apply 0
  have hdφ_c2 : ContDiff ℝ 2 (fderiv ℝ (φ : _ → _)) :=
    (contDiff_nat_of_infty φ.contDiff 3).fderiv_right (by norm_num)
  have hdφ_diff : DifferentiableAt ℝ (fderiv ℝ (φ : _ → _)) (φ.symm 0) :=
    hdφ_c2.differentiable (by norm_num) (φ.symm 0)
  have hsymm_diff : DifferentiableAt ℝ φ.symm 0 :=
    φ.contDiff_symm.differentiable (by simp) 0
  have hf_diff : DifferentiableAt ℝ f (φ.symm 0) :=
    hf.differentiable (ENat.one_le_iff_ne_zero_withTop.mp (by exact_mod_cast hr)) (φ.symm 0)
  have hd1 : HasFDerivAt (fun y ↦ fderiv ℝ (φ : _ → _) (φ.symm y))
      ((fderiv ℝ (fderiv ℝ (φ : _ → _)) (φ.symm 0)).comp (fderiv ℝ φ.symm 0)) 0 :=
    hdφ_diff.hasFDerivAt.comp 0 hsymm_diff.hasFDerivAt
  have hd2 : HasFDerivAt (fun y ↦ f (φ.symm y))
      ((fderiv ℝ f (φ.symm 0)).comp (fderiv ℝ φ.symm 0)) 0 :=
    hf_diff.hasFDerivAt.comp 0 hsymm_diff.hasFDerivAt
  have hd := hd1.clm_apply hd2
  change fderiv ℝ (fun y ↦ fderiv ℝ (φ : _ → _) (φ.symm y) (f (φ.symm y))) 0 = _
  rw [hd.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContDiffDiffeomorph.coe_fderivEquiv,
    ContDiffDiffeomorph.coe_fderivEquiv_symm, hsymm0, hf0, map_zero, add_zero, hφ0]

end QuadAndPushforward

/-! ### 4. Compact-Open $C^r$ Spaces of Stable Vector Fields -/

section CRSpaces

/-- Coerce a map `g : E → F` to `C(E, F)` when continuous, and `0` otherwise. -/
noncomputable def toContinuousMapOrZero {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [Zero F] (g : E → F) : C(E, F) := by
  classical
  exact if hc : Continuous g then ⟨g, hc⟩ else ⟨fun _ ↦ 0, continuous_const⟩

lemma toContinuousMapOrZero_of_continuous {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [Zero F] {g : E → F} (hg : Continuous g) :
    toContinuousMapOrZero g = ⟨g, hg⟩ := by
  classical
  simp [toContinuousMapOrZero, hg]

/-- The weak (compact-open) `C^r` topology (`r : ℕ∞`) on vector fields
`EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`, induced by all jet maps
`f ↦ (x ↦ iteratedFDeriv ℝ k f x)` for `(k : ℕ∞) ≤ r` valued in the compact-open topology on
continuous maps. -/
noncomputable abbrev crCompactOpenTopology (r : ℕ∞) (n : ℕ) :
    TopologicalSpace (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  ⨅ (k : ℕ) (_ : (k : ℕ∞) ≤ r),
    TopologicalSpace.induced
      (fun f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) ↦
        toContinuousMapOrZero (fun x ↦ iteratedFDeriv ℝ k f x))
      inferInstance

/-- The space `\mathcal{S}^r_0(\mathbb{R}^n)` of `C^r` vector fields on `ℝ^n` for which the
origin `0` is forward-complete globally asymptotically stable, endowed with the compact-open
`C^r` topology. -/
abbrev GasVectorFieldSpace (r : ℕ∞) (n : ℕ) : Type :=
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) //
    ContDiff ℝ r f ∧ IsForwardCompleteGAS f 0}

/-- The subspace `\mathcal{HS}^r_0(\mathbb{R}^n) ⊆ \mathcal{S}^r_0(\mathbb{R}^n)` of `C^r`
globally asymptotically stable vector fields for which `0` is a hyperbolic equilibrium. -/
abbrev HyperbolicGasVectorFieldSpace (r : ℕ∞) (n : ℕ) : Type :=
  {f : GasVectorFieldSpace r n //
    ContinuousLinearMap.IsSpectrallyHyperbolic (fderiv ℝ f.1 0)}

noncomputable instance instTopologicalSpaceGasVectorFieldSpace (r : ℕ∞) (n : ℕ) :
    TopologicalSpace (GasVectorFieldSpace r n) :=
  @instTopologicalSpaceSubtype _ _ (crCompactOpenTopology r n)

noncomputable instance instTopologicalSpaceHyperbolicGasVectorFieldSpace (r : ℕ∞) (n : ℕ) :
    TopologicalSpace (HyperbolicGasVectorFieldSpace r n) :=
  instTopologicalSpaceSubtype

/-- Continuity criterion into `ODE.GasVectorFieldSpace r n`: a family
`γ : T → GasVectorFieldSpace r n` from a topological space `T` is continuous in the compact-open
`C^r` topology if and only if for each `k : ℕ` with `(k : ℕ∞) ≤ r`, the `k`-th Fréchet derivative
`(t, x) ↦ iteratedFDeriv ℝ k (γ t).1 x` is jointly continuous on `T × EuclideanSpace ℝ (Fin n)`. -/
theorem GasVectorFieldSpace.continuous_iff {r : ℕ∞} {n : ℕ} {T : Type*} [TopologicalSpace T]
    (γ : T → GasVectorFieldSpace r n) :
    Continuous γ ↔
      ∀ k : ℕ, (k : ℕ∞) ≤ r →
        Continuous (fun p : T × EuclideanSpace ℝ (Fin n) ↦ iteratedFDeriv ℝ k (γ p.1).1 p.2) := by
  rw [continuous_induced_rng]
  simp only [continuous_iInf_rng, Function.comp_def]
  refine forall₂_congr fun k hk ↦ ?_
  rw [continuous_induced_rng]
  have hcont_each : ∀ t : T, Continuous (fun x ↦ iteratedFDeriv ℝ k (γ t).1 x) := fun t ↦
    ((γ t).2.1.of_le (by exact_mod_cast hk)).continuous_iteratedFDeriv le_rfl
  let g : T → C(EuclideanSpace ℝ (Fin n),
      ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))) :=
    fun t ↦ ⟨fun x ↦ iteratedFDeriv ℝ k (γ t).1 x, hcont_each t⟩
  have hsimp :
      (fun t : T ↦ toContinuousMapOrZero (fun x ↦ iteratedFDeriv ℝ k (γ t).1 x)) = g := by
    ext t : 1
    exact toContinuousMapOrZero_of_continuous (hcont_each t)
  dsimp only [Function.comp_def]
  rw [hsimp]
  exact ⟨fun h ↦ ContinuousMap.continuous_uncurry_of_continuous ⟨g, h⟩,
    fun h ↦ ContinuousMap.continuous_of_continuous_uncurry g h⟩

/-- Continuity criterion into `ODE.HyperbolicGasVectorFieldSpace r n`. -/
theorem HyperbolicGasVectorFieldSpace.continuous_iff {r : ℕ∞} {n : ℕ} {T : Type*}
    [TopologicalSpace T] (γ : T → HyperbolicGasVectorFieldSpace r n) :
    Continuous γ ↔ Continuous (fun t ↦ (γ t).1) :=
  continuous_induced_rng

/-- Joint continuity of spatial `k`-th Fréchet derivatives `(t, x) ↦ iteratedFDeriv ℝ k (H t) x`
for a jointly `C^r` map `H : ℝ → E → F` (`(k : ℕ∞) ≤ r`). -/
theorem continuous_iteratedFDeriv_snd_of_contDiff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ∞}
    {H : ℝ → E → F} (hH : ContDiff ℝ r (fun p : ℝ × E ↦ H p.1 p.2))
    {k : ℕ} (hk : (k : ℕ∞) ≤ r) :
    Continuous (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (H p.1) p.2) := by
  have hjoint : Continuous (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (fun q : ℝ × E ↦ H q.1 q.2) p) :=
    (hH.of_le (by exact_mod_cast hk)).continuous_iteratedFDeriv le_rfl
  let inrCLM : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  have heq : (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (H p.1) p.2) =
      fun p : ℝ × E ↦
        (iteratedFDeriv ℝ k (fun q : ℝ × E ↦ H q.1 q.2) p).compContinuousLinearMap
          (fun _ ↦ inrCLM) := by
    ext p v
    have hcomp : H p.1 =
        (fun w : ℝ × E ↦ (fun q : ℝ × E ↦ H q.1 q.2) ((p.1, 0) + w)) ∘ inrCLM := by
      ext x
      simp [inrCLM]
    have hH_at : ContDiff ℝ k (fun q : ℝ × E ↦ H q.1 q.2) := hH.of_le (by exact_mod_cast hk)
    have h1 := inrCLM.iteratedFDeriv_comp_right (i := k)
      (f := fun w : ℝ × E ↦ (fun q : ℝ × E ↦ H q.1 q.2) ((p.1, 0) + w))
      (hH_at.comp (contDiff_const.add contDiff_id)) p.2 le_rfl
    have h2 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun q : ℝ × E ↦ H q.1 q.2)
      k (p.1, 0) (inrCLM p.2)
    rw [hcomp, h1, h2]
    simp [inrCLM]
  rw [heq]
  exact ((ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin k ↦ inrCLM)).continuous).comp hjoint

end CRSpaces

/-! ### 5. External Conditional Hypotheses -/

section ConditionalHypotheses

/-- **Global Quadraticization Hypothesis for Coercive Morse Functions** (Boumal, Criscitiello,
and Rebjock 2026, *Smooth, globally Polyak–Łojasiewicz functions are nonlinear least-squares*,
Thm. 3.3): every `C^∞` coercive function `V : EuclideanSpace ℝ (Fin n) → ℝ` with `V 0 = 0`,
`V x > 0` for `x ≠ 0`, `gradient V x ≠ 0` for `x ≠ 0`, and positive-definite Hessian
`0 < fderiv ℝ (fderiv ℝ V) 0 u u` for all `u ≠ 0` belongs to `ODE.quadLyapunovClass n`. -/
def BoumalCriscitielloRebjockQuadraticization : Prop :=
  ∀ {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ},
    ContDiff ℝ ∞ V →
      V 0 = 0 →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < V x) →
      (∀ c : ℝ, 0 ≤ c → IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c}) →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → gradient V x ≠ 0) →
      (∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) 0 u u) →
      V ∈ quadLyapunovClass n

/-- Definitional unfolding of `ODE.BoumalCriscitielloRebjockQuadraticization`. -/
theorem boumalCriscitielloRebjockQuadraticization_def :
    BoumalCriscitielloRebjockQuadraticization =
      (∀ {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ},
        ContDiff ℝ ∞ V →
          V 0 = 0 →
          (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < V x) →
          (∀ c : ℝ, 0 ≤ c → IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c}) →
          (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → gradient V x ≠ 0) →
          (∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) 0 u u) →
          V ∈ quadLyapunovClass n) := rfl

/-- Characterization of `ODE.BoumalCriscitielloRebjockQuadraticization`. -/
@[grind =]
theorem boumalCriscitielloRebjockQuadraticization_iff :
    BoumalCriscitielloRebjockQuadraticization ↔
      ∀ {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ},
        ContDiff ℝ ∞ V →
          V 0 = 0 →
          (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < V x) →
          (∀ c : ℝ, 0 ≤ c → IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c}) →
          (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → gradient V x ≠ 0) →
          (∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) 0 u u) →
          V ∈ quadLyapunovClass n := Iff.rfl

/-- Every smooth Morse Lyapunov function at `0` belongs to `ODE.quadLyapunovClass n` under
`ODE.BoumalCriscitielloRebjockQuadraticization`. -/
theorem IsMorseLyapunovFor.mem_quadLyapunovClass_of_hypothesis
    (hBCR : BoumalCriscitielloRebjockQuadraticization) {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsMorseLyapunovFor f 0 V) :
    V ∈ quadLyapunovClass n :=
  hBCR hV.1.contDiff hV.1.apply_zero
    (fun _ hx ↦ hV.1.pos_of_ne hx) (fun _ hc ↦ hV.1.isCompact_sublevel hc)
    (fun x hx hcrit ↦ hx ((hV.1.gradient_eq_zero_iff x).mp hcrit))
    (fun _ hu ↦ hV.hessian_pos hu)

/-- **Dimension-Five Stable Vector Field Path-Connectedness Implies SPC4** (Kvalheim 2025,
*Differential topology of the spaces of asymptotically stable vector fields and Lyapunov
functions*, Prop. 2): if the space `\mathcal{S}^r_0(\mathbb{R}^5)` endowed with the compact-open
`C^r` topology is path-connected, then the generalized smooth `4`-dimensional Poincaré conjecture
(`PaperLib.LowDimTopology.FourManifold.SmoothFourDimensionalPoincareConjecture`) holds. -/
def KvalheimPathConnectedGasFiveImpliesSPC4 (r : ℕ∞) : Prop :=
  PathConnectedSpace (GasVectorFieldSpace r 5) →
    PaperLib.LowDimTopology.FourManifold.SmoothFourDimensionalPoincareConjecture

/-- Definitional unfolding of `ODE.KvalheimPathConnectedGasFiveImpliesSPC4`. -/
theorem kvalheimPathConnectedGasFiveImpliesSPC4_def (r : ℕ∞) :
    KvalheimPathConnectedGasFiveImpliesSPC4 r =
      (PathConnectedSpace (GasVectorFieldSpace r 5) →
        PaperLib.LowDimTopology.FourManifold.SmoothFourDimensionalPoincareConjecture) := rfl

/-- Characterization of `ODE.KvalheimPathConnectedGasFiveImpliesSPC4`. -/
@[grind =]
theorem kvalheimPathConnectedGasFiveImpliesSPC4_iff {r : ℕ∞} :
    KvalheimPathConnectedGasFiveImpliesSPC4 r ↔
      (PathConnectedSpace (GasVectorFieldSpace r 5) →
        PaperLib.LowDimTopology.FourManifold.SmoothFourDimensionalPoincareConjecture) := Iff.rfl

end ConditionalHypotheses

end ODE
