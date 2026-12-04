module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Fixed-Point Relocators and Convergence of Relocated Fixed-Point Iterations

When a family of algorithmic operators $(T_\gamma)_{\gamma \in \Gamma}$ depends on a varying
stepsize or regularization parameter $\gamma \in \Gamma$, the fixed-point sets
$\mathrm{Fix}(T_\gamma)$ generally vary with $\gamma$ and can even be pairwise disjoint,
preventing direct application of standard common-fixed-point or Fejér-monotone convergence
analyses. Following Atenas–Bauschke–Dao–Tam (2025), a *fixed-point relocator*
$(Q_{\delta \leftarrow \gamma})_{\delta,\gamma \in \Gamma}$ coherently transports fixed points
between parameter levels so that relocated iterations
$x_{n+1} = Q_{\gamma_{n+1} \leftarrow \gamma_n}(T_{\gamma_n}(x_n))$ remain amenable to
quasi-Fejér and Opial-type convergence arguments.

This module develops reusable infrastructure for fixed-point relocators and the weak and
asymptotic convergence of relocated fixed-point iterations:

1. **Fixed-point relocators (`PaperLib.MonotoneOperator.IsFixedPointRelocator`)**: bijection of
   fixed-point sets $\mathrm{Fix}(T_\gamma) \to \mathrm{Fix}(T_\delta)$, continuity in the target
   parameter $\delta \mapsto Q_{\delta \leftarrow \gamma}(x)$ on $\Gamma$, the cocycle
   composition law on fixed points, and global Lipschitz constants $L_{\delta \leftarrow \gamma}
   \ge 1$, together with the self-relocation identity $Q_{\varepsilon \leftarrow \varepsilon}(y)
   = y$ and inverse identity on fixed points.
2. **Relocated fixed-point iterations (`PaperLib.MonotoneOperator.relocatedIter`)**: recursive
   definition $x_{n+1} = Q_{\gamma_{n+1} \leftarrow \gamma_n}(T_{\gamma_n}(x_n))$ with
   definitional, zero-step, successor-step, and fixed-point-orbit API lemmas.
3. **Varying-operator demiclosedness and Hilbert-space convergence**: weak demiclosedness of a
   pointwise-convergent sequence of $1$-Lipschitz operators
   (`isFixedPt_of_tendsto_toWeakSpace_of_varying`), square-summability and asymptotic vanishing of
   residuals $x_n - T_{\gamma_n}(x_n) \to 0$ (`summable_norm_sub_relocatedIter_sq`,
   `tendsto_relocatedIter_sub_zero`), convergence of anchor distances $\|x_n - c^*\|$ for every
   $c^* \in \mathrm{Fix}(T_{\gamma^*})$ (`exists_tendsto_norm_sub_relocatedIter`), boundedness of
   iterates (`isBounded_range_relocatedIter`), weak convergence to a unique fixed point
   $x^* \in \mathrm{Fix}(T_{\gamma^*})$ (`existsUnique_tendsto_toWeakSpace_relocatedIter`), and
   finite-dimensional strong convergence
   (`existsUnique_tendsto_relocatedIter_of_finiteDimensional`).
4. **Sharpness counterexamples on $\mathbb{R}$**: sharpness examples showing failure when
   $\sum (L_{\gamma_{n+1} \leftarrow \gamma_n} - 1)$ diverges (even with
   $L_{\gamma_{n+1} \leftarrow \gamma_n} \to 1$), when $\gamma_n$ fails to converge, or when
   $T_\gamma$ is $1$-Lipschitz but not $\alpha$-averaged.

## Main definitions

Declarations live in namespace `PaperLib.MonotoneOperator`:

- `PaperLib.MonotoneOperator.IsFixedPointRelocator`: fixed-point relocator axioms for a
  parameterized family of operators.
- `PaperLib.MonotoneOperator.relocatedIter`: recursively defined relocated fixed-point iteration
  along a parameter schedule.

## Main results

- `PaperLib.MonotoneOperator.IsFixedPointRelocator.apply_self_eq`,
  `PaperLib.MonotoneOperator.IsFixedPointRelocator.apply_symm_apply`,
  `PaperLib.MonotoneOperator.IsFixedPointRelocator.tendsto_apply`,
  `PaperLib.MonotoneOperator.relocatedIter_eq_of_mem_fixedPoints`
- `PaperLib.MonotoneOperator.isFixedPt_of_tendsto_toWeakSpace_of_varying`
- `PaperLib.MonotoneOperator.summable_norm_sub_relocatedIter_sq`,
  `PaperLib.MonotoneOperator.tendsto_relocatedIter_sub_zero`
- `PaperLib.MonotoneOperator.exists_tendsto_norm_sub_relocatedIter`,
  `PaperLib.MonotoneOperator.isBounded_range_relocatedIter`
- `PaperLib.MonotoneOperator.existsUnique_tendsto_toWeakSpace_relocatedIter`,
  `PaperLib.MonotoneOperator.existsUnique_tendsto_relocatedIter_of_finiteDimensional`
- `PaperLib.MonotoneOperator.relocatedIter_sharpness_not_summable`,
  `PaperLib.MonotoneOperator.relocatedIter_sharpness_not_tendsto_gamma`,
  `PaperLib.MonotoneOperator.relocatedIter_sharpness_not_averaged`

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017. DOI: `10.1007/978-3-319-48311-5`.
- E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms and Analyses via Monotone
  Operators*, Cambridge University Press, 2022. DOI: `10.1017/9781009160865`.
- P. L. Combettes and J.-C. Pesquet, *Stochastic Quasi-Fejér Block-Coordinate Fixed Point
  Iterations with Random Sweeping*, SIAM J. Optim. 25 (2015), 1221–1248.
  DOI: `10.1137/140971233`.
- J. Eckstein and D. P. Bertsekas, *On the Douglas–Rachford splitting method and the proximal
  point algorithm for maximal monotone operators*, Math. Program. 55 (1992), 293–318.
  DOI: `10.1007/BF01581204`.
- Y. Malitsky and M. K. Tam, *Resolvent splitting for sums of monotone operators with minimal
  lifting*, Math. Program. 201 (2023), 231–262. DOI: `10.1007/s10107-022-01906-4`.
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace

namespace PaperLib.MonotoneOperator

/-! ### Fixed-Point Relocators -/

section FixedPointRelocator

variable {H : Type*} [NormedAddCommGroup H]

/-- A family of maps `Q δ γ : H → H` with constants `L δ γ : ℝ` is a *fixed-point relocator*
for `(T γ)_{γ ∈ Γ}` if for all `γ, δ, ε ∈ Γ`:
1. `Q δ γ` restricts to a bijection from `Function.fixedPoints (T γ)` to
   `Function.fixedPoints (T δ)`;
2. `δ ↦ Q δ γ x` is continuous on `Γ` for each `x ∈ Function.fixedPoints (T γ)`;
3. `Q ε δ (Q δ γ x) = Q ε γ x` for each `x ∈ Function.fixedPoints (T γ)`;
4. `1 ≤ L δ γ` and `Q δ γ` is `L δ γ`-Lipschitz on `H`. -/
@[expose]
def IsFixedPointRelocator (Γ : Set ℝ) (T : ℝ → H → H) (Q : ℝ → ℝ → H → H) (L : ℝ → ℝ → ℝ) :
    Prop :=
  (∀ γ ∈ Γ, ∀ δ ∈ Γ,
      Set.BijOn (Q δ γ) (Function.fixedPoints (T γ)) (Function.fixedPoints (T δ))) ∧
    (∀ γ ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ), ContinuousOn (fun δ ↦ Q δ γ x) Γ) ∧
    (∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ ε ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ),
      Q ε δ (Q δ γ x) = Q ε γ x) ∧
    (∀ γ ∈ Γ, ∀ δ ∈ Γ, 1 ≤ L δ γ ∧ ∀ x y : H, ‖Q δ γ x - Q δ γ y‖ ≤ L δ γ * ‖x - y‖)

/-- Definitional equality unfolding `PaperLib.MonotoneOperator.IsFixedPointRelocator`. -/
theorem isFixedPointRelocator_def (Γ : Set ℝ) (T : ℝ → H → H) (Q : ℝ → ℝ → H → H)
    (L : ℝ → ℝ → ℝ) :
    IsFixedPointRelocator Γ T Q L =
      ((∀ γ ∈ Γ, ∀ δ ∈ Γ,
          Set.BijOn (Q δ γ) (Function.fixedPoints (T γ)) (Function.fixedPoints (T δ))) ∧
        (∀ γ ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ), ContinuousOn (fun δ ↦ Q δ γ x) Γ) ∧
        (∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ ε ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ),
          Q ε δ (Q δ γ x) = Q ε γ x) ∧
        (∀ γ ∈ Γ, ∀ δ ∈ Γ, 1 ≤ L δ γ ∧
          ∀ x y : H, ‖Q δ γ x - Q δ γ y‖ ≤ L δ γ * ‖x - y‖)) :=
  rfl

/-- Pointwise characterization of `PaperLib.MonotoneOperator.IsFixedPointRelocator`. -/
@[grind =]
theorem isFixedPointRelocator_iff {Γ : Set ℝ} {T : ℝ → H → H} {Q : ℝ → ℝ → H → H}
    {L : ℝ → ℝ → ℝ} :
    IsFixedPointRelocator Γ T Q L ↔
      ((∀ γ ∈ Γ, ∀ δ ∈ Γ,
          Set.BijOn (Q δ γ) (Function.fixedPoints (T γ)) (Function.fixedPoints (T δ))) ∧
        (∀ γ ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ), ContinuousOn (fun δ ↦ Q δ γ x) Γ) ∧
        (∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ ε ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ),
          Q ε δ (Q δ γ x) = Q ε γ x) ∧
        (∀ γ ∈ Γ, ∀ δ ∈ Γ, 1 ≤ L δ γ ∧
          ∀ x y : H, ‖Q δ γ x - Q δ γ y‖ ≤ L δ γ * ‖x - y‖)) :=
  Iff.rfl

/-- Fixed-point bijection property of a fixed-point relocator. -/
theorem IsFixedPointRelocator.bijOn {Γ : Set ℝ} {T : ℝ → H → H} {Q : ℝ → ℝ → H → H}
    {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L) {γ δ : ℝ} (hγ : γ ∈ Γ)
    (hδ : δ ∈ Γ) :
    Set.BijOn (Q δ γ) (Function.fixedPoints (T γ)) (Function.fixedPoints (T δ)) :=
  hQ.1 γ hγ δ hδ

/-- Fixed-point preservation (`Set.MapsTo`) of a fixed-point relocator. -/
theorem IsFixedPointRelocator.mapsTo {Γ : Set ℝ} {T : ℝ → H → H} {Q : ℝ → ℝ → H → H}
    {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L) {γ δ : ℝ} (hγ : γ ∈ Γ)
    (hδ : δ ∈ Γ) :
    Set.MapsTo (Q δ γ) (Function.fixedPoints (T γ)) (Function.fixedPoints (T δ)) :=
  (hQ.1 γ hγ δ hδ).mapsTo

/-- Relocating a fixed point of `T γ` produces a fixed point of `T δ`. -/
theorem IsFixedPointRelocator.apply_mem_fixedPoints {Γ : Set ℝ} {T : ℝ → H → H}
    {Q : ℝ → ℝ → H → H} {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L)
    {γ δ : ℝ} (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) {x : H} (hx : x ∈ Function.fixedPoints (T γ)) :
    Q δ γ x ∈ Function.fixedPoints (T δ) :=
  (hQ.1 γ hγ δ hδ).mapsTo hx

/-- Continuity on `Γ` of `δ ↦ Q δ γ x` at any fixed point `x ∈ Function.fixedPoints (T γ)`. -/
theorem IsFixedPointRelocator.continuousOn {Γ : Set ℝ} {T : ℝ → H → H} {Q : ℝ → ℝ → H → H}
    {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L) {γ : ℝ} (hγ : γ ∈ Γ)
    {x : H} (hx : x ∈ Function.fixedPoints (T γ)) :
    ContinuousOn (fun δ ↦ Q δ γ x) Γ :=
  hQ.2.1 γ hγ x hx

/-- Cocycle composition identity `Q ε δ (Q δ γ x) = Q ε γ x` on `Function.fixedPoints (T γ)`. -/
theorem IsFixedPointRelocator.comp_apply {Γ : Set ℝ} {T : ℝ → H → H} {Q : ℝ → ℝ → H → H}
    {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L) {γ δ ε : ℝ} (hγ : γ ∈ Γ)
    (hδ : δ ∈ Γ) (hε : ε ∈ Γ) {x : H} (hx : x ∈ Function.fixedPoints (T γ)) :
    Q ε δ (Q δ γ x) = Q ε γ x :=
  hQ.2.2.1 γ hγ δ hδ ε hε x hx

/-- Lower bound `1 ≤ L δ γ` on the relocator Lipschitz constants. -/
theorem IsFixedPointRelocator.one_le_lip {Γ : Set ℝ} {T : ℝ → H → H} {Q : ℝ → ℝ → H → H}
    {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L) {γ δ : ℝ} (hγ : γ ∈ Γ)
    (hδ : δ ∈ Γ) : 1 ≤ L δ γ :=
  (hQ.2.2.2 γ hγ δ hδ).1

/-- Global Lipschitz bound `‖Q δ γ x - Q δ γ y‖ ≤ L δ γ * ‖x - y‖` for a relocator. -/
theorem IsFixedPointRelocator.norm_sub_le {Γ : Set ℝ} {T : ℝ → H → H} {Q : ℝ → ℝ → H → H}
    {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L) {γ δ : ℝ} (hγ : γ ∈ Γ)
    (hδ : δ ∈ Γ) (x y : H) :
    ‖Q δ γ x - Q δ γ y‖ ≤ L δ γ * ‖x - y‖ :=
  (hQ.2.2.2 γ hγ δ hδ).2 x y

/-- Self-relocation identity: for `ε ∈ Γ` and `y ∈ Function.fixedPoints (T ε)`,
`Q ε ε y = y`. -/
theorem IsFixedPointRelocator.apply_self_eq {Γ : Set ℝ} {T : ℝ → H → H} {Q : ℝ → ℝ → H → H}
    {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L) {ε : ℝ} (hε : ε ∈ Γ)
    {y : H} (hy : y ∈ Function.fixedPoints (T ε)) :
    Q ε ε y = y := by
  obtain ⟨x, hx, hxy⟩ := (hQ.1 ε hε ε hε).surjOn hy
  calc Q ε ε y = Q ε ε (Q ε ε x) := by rw [hxy]
    _ = Q ε ε x := hQ.2.2.1 ε hε ε hε ε hε x hx
    _ = y := hxy

/-- Inverse relocation identity: for `γ, δ ∈ Γ` and `x ∈ Function.fixedPoints (T γ)`,
`Q γ δ (Q δ γ x) = x`. -/
theorem IsFixedPointRelocator.apply_symm_apply {Γ : Set ℝ} {T : ℝ → H → H} {Q : ℝ → ℝ → H → H}
    {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L) {γ δ : ℝ} (hγ : γ ∈ Γ)
    (hδ : δ ∈ Γ) {x : H} (hx : x ∈ Function.fixedPoints (T γ)) :
    Q γ δ (Q δ γ x) = x :=
  (hQ.comp_apply hγ hδ hγ hx).trans (hQ.apply_self_eq hγ hx)

/-- Convergence of relocated fixed points `Q (γ n) γStar cStar → cStar` whenever `γ n ∈ Γ`
converges to `γStar ∈ Γ` and `cStar ∈ Function.fixedPoints (T γStar)`. -/
theorem IsFixedPointRelocator.tendsto_apply {Γ : Set ℝ} {T : ℝ → H → H} {Q : ℝ → ℝ → H → H}
    {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L) {γ : ℕ → ℝ} {γStar : ℝ}
    (hγ_mem : ∀ n, γ n ∈ Γ) (hγStar : γStar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γStar))
    {cStar : H} (hcStar : cStar ∈ Function.fixedPoints (T γStar)) :
    Tendsto (fun n ↦ Q (γ n) γStar cStar) atTop (𝓝 cStar) := by
  have hcont : ContinuousWithinAt (fun δ ↦ Q δ γStar cStar) Γ γStar :=
    (hQ.continuousOn hγStar hcStar).continuousWithinAt hγStar
  have hwithin : Tendsto γ atTop (𝓝[Γ] γStar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hγ_lim (Eventually.of_forall hγ_mem)
  simpa only [Function.comp_def, hQ.apply_self_eq hγStar hcStar] using hcont.tendsto.comp hwithin

end FixedPointRelocator

/-! ### Relocated Fixed-Point Iterations -/

section RelocatedIterDef

variable {H : Type*}

/-- The *relocated fixed-point iteration* generated by parameterized operators `(T γ)` and
relocators `(Q δ γ)` along a parameter schedule `γ : ℕ → ℝ` from `x₀ : H`:
`x 0 = x₀` and `x (n + 1) = Q (γ (n + 1)) (γ n) (T (γ n) (x n))`. -/
@[expose]
def relocatedIter (T : ℝ → H → H) (Q : ℝ → ℝ → H → H) (γ : ℕ → ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | n + 1 => Q (γ (n + 1)) (γ n) (T (γ n) (relocatedIter T Q γ x₀ n))

/-- Stepwise definitional equation for `PaperLib.MonotoneOperator.relocatedIter`. -/
theorem relocatedIter_def (T : ℝ → H → H) (Q : ℝ → ℝ → H → H) (γ : ℕ → ℝ) (x₀ : H) :
    ∀ n : ℕ, relocatedIter T Q γ x₀ n =
      match n with
      | 0 => x₀
      | m + 1 => Q (γ (m + 1)) (γ m) (T (γ m) (relocatedIter T Q γ x₀ m))
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of `PaperLib.MonotoneOperator.relocatedIter` at index `0`. -/
@[simp, grind =]
theorem relocatedIter_zero (T : ℝ → H → H) (Q : ℝ → ℝ → H → H) (γ : ℕ → ℝ) (x₀ : H) :
    relocatedIter T Q γ x₀ 0 = x₀ :=
  rfl

/-- Recursive step of `PaperLib.MonotoneOperator.relocatedIter` at index `n + 1`. -/
@[simp, grind =]
theorem relocatedIter_succ (T : ℝ → H → H) (Q : ℝ → ℝ → H → H) (γ : ℕ → ℝ) (x₀ : H)
    (n : ℕ) :
    relocatedIter T Q γ x₀ (n + 1) =
      Q (γ (n + 1)) (γ n) (T (γ n) (relocatedIter T Q γ x₀ n)) :=
  rfl

/-- When initialized at a fixed point `x₀ ∈ Function.fixedPoints (T (γ 0))`, the relocated
iteration satisfies `relocatedIter T Q γ x₀ n = Q (γ n) (γ 0) x₀` for all `n : ℕ`. -/
theorem relocatedIter_eq_of_mem_fixedPoints [NormedAddCommGroup H]
    {Γ : Set ℝ} {T : ℝ → H → H} {Q : ℝ → ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hQ : IsFixedPointRelocator Γ T Q L) {γ : ℕ → ℝ} (hγ_mem : ∀ n, γ n ∈ Γ)
    {x₀ : H} (hx₀ : x₀ ∈ Function.fixedPoints (T (γ 0))) (n : ℕ) :
    relocatedIter T Q γ x₀ n = Q (γ n) (γ 0) x₀ := by
  induction n with
  | zero => exact (hQ.apply_self_eq (hγ_mem 0) hx₀).symm
  | succ n ih =>
    have hmem : Q (γ n) (γ 0) x₀ ∈ Function.fixedPoints (T (γ n)) :=
      hQ.apply_mem_fixedPoints (hγ_mem 0) (hγ_mem n) hx₀
    rw [relocatedIter_succ, ih, Function.mem_fixedPoints_iff.mp hmem]
    exact hQ.comp_apply (hγ_mem 0) (hγ_mem n) (hγ_mem (n + 1)) hx₀

end RelocatedIterDef

/-! ### Varying-Operator Demiclosedness and Convergence of Relocated Iterations -/

section Convergence

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Varying-operator weak demiclosedness principle: if `(S k)` are `1`-Lipschitz operators on a
real inner product space, `x k` converges weakly to `xBar`, `x k - S k (x k) → 0` strongly, and
`S k xBar → SStar xBar` strongly, then `xBar ∈ Function.fixedPoints SStar`. -/
theorem isFixedPt_of_tendsto_toWeakSpace_of_varying {S : ℕ → H → H} {SStar : H → H}
    (hS : ∀ k, LipschitzWith 1 (S k)) {x : ℕ → H} {xBar : H}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)))
    (hres : Tendsto (fun k ↦ x k - S k (x k)) atTop (𝓝 0))
    (hpt : Tendsto (fun k ↦ S k xBar) atTop (𝓝 (SStar xBar))) :
    xBar ∈ Function.fixedPoints SStar := by
  let v : H := xBar - SStar xBar
  let w : ℕ → H := fun k ↦ (S k (x k) - x k) + (xBar - S k xBar)
  have hw_lim : Tendsto w atTop (𝓝 v) := by
    have h1 : Tendsto (fun k ↦ S k (x k) - x k) atTop (𝓝 0) := by
      simpa only [neg_sub, neg_zero] using hres.neg
    have h2 : Tendsto (fun k ↦ xBar - S k xBar) atTop (𝓝 v) := tendsto_const_nhds.sub hpt
    simpa only [zero_add] using h1.add h2
  have hle : ∀ k : ℕ, 2 * ⟪x k - xBar, w k⟫_ℝ + ‖w k‖ ^ 2 ≤ 0 := fun k ↦ by
    have hlip : ‖S k (x k) - S k xBar‖ ≤ ‖x k - xBar‖ := by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using (hS k).dist_le_mul (x k) xBar
    have hsq : ‖S k (x k) - S k xBar‖ ^ 2 ≤ ‖x k - xBar‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlip 2
    have hsplit : S k (x k) - S k xBar = (x k - xBar) + w k := by
      dsimp only [w]
      abel
    rw [hsplit, norm_add_sq_real] at hsq
    linarith
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx.isBounded_range_of_toWeakSpace
  let M : ℝ := max 0 C + ‖xBar‖
  have hbound : ∀ k : ℕ, ‖x k - xBar‖ ≤ M := fun k ↦ by
    calc ‖x k - xBar‖ ≤ ‖x k‖ + ‖xBar‖ := norm_sub_le (x k) xBar
      _ ≤ C + ‖xBar‖ := add_le_add_left (hC (x k) (mem_range_self k)) _
      _ ≤ M := add_le_add_left (le_max_right 0 C) _
  have hinner_v : Tendsto (fun k ↦ ⟪x k - xBar, v⟫_ℝ) atTop (𝓝 0) := by
    let f : StrongDual ℝ H := innerSL ℝ v
    have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx) f
    have hsub : Tendsto (fun k ↦ f (x k) - f xBar) atTop (𝓝 0) := by
      simpa only [sub_self] using hf.sub (tendsto_const_nhds (x := f xBar))
    refine hsub.congr fun k ↦ ?_
    change ⟪v, x k⟫_ℝ - ⟪v, xBar⟫_ℝ = ⟪x k - xBar, v⟫_ℝ
    rw [← inner_sub_right, real_inner_comm]
  have hinner_rem : Tendsto (fun k ↦ ⟪x k - xBar, w k - v⟫_ℝ) atTop (𝓝 0) := by
    have hnorm_rem : Tendsto (fun k ↦ M * ‖w k - v‖) atTop (𝓝 0) := by
      have hwv : Tendsto (fun k ↦ ‖w k - v‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (by simpa only [sub_self] using hw_lim.sub_const v)
      simpa only [mul_zero] using hwv.const_mul M
    refine squeeze_zero_norm' (Eventually.of_forall fun k ↦ ?_) hnorm_rem
    calc ‖⟪x k - xBar, w k - v⟫_ℝ‖
        ≤ ‖x k - xBar‖ * ‖w k - v‖ := abs_real_inner_le_norm (x k - xBar) (w k - v)
      _ ≤ M * ‖w k - v‖ := mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg _)
  have hinner_w : Tendsto (fun k ↦ ⟪x k - xBar, w k⟫_ℝ) atTop (𝓝 0) := by
    have hadd : Tendsto (fun k ↦ ⟪x k - xBar, v⟫_ℝ + ⟪x k - xBar, w k - v⟫_ℝ) atTop (𝓝 0) := by
      simpa only [add_zero] using hinner_v.add hinner_rem
    refine hadd.congr fun k ↦ ?_
    rw [← inner_add_right, add_sub_cancel]
  have hlhs_lim : Tendsto (fun k ↦ 2 * ⟪x k - xBar, w k⟫_ℝ + ‖w k‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) := by
    simpa only [mul_zero, zero_add] using (hinner_w.const_mul 2).add (hw_lim.norm.pow 2)
  have hv_sq_le : ‖v‖ ^ 2 ≤ 0 := le_of_tendsto hlhs_lim (Eventually.of_forall hle)
  have hv_zero : v = 0 := norm_le_zero_iff.mp (by nlinarith [norm_nonneg v])
  exact (sub_eq_zero.mp hv_zero).symm

private lemma summable_sq_sub_one_of_summable_sub_one {l : ℕ → ℝ} (hl : ∀ n, 1 ≤ l n)
    (hsum : Summable (fun n ↦ l n - 1)) :
    Summable (fun n ↦ l n ^ 2 - 1) := by
  have hlim : Tendsto (fun n ↦ l n - 1) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 1 zero_lt_one)
  refine (summable_nat_add_iff N).mp <|
    Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
      (((summable_nat_add_iff N).mpr hsum).mul_left 3)
  · have h1 : 1 ≤ l (k + N) := hl (k + N)
    nlinarith
  · have h1 : 1 ≤ l (k + N) := hl (k + N)
    have hlt : l (k + N) - 1 < 1 := hN (k + N) (Nat.le_add_left N k)
    nlinarith

/-- Square-summability of fixed-point residuals `∑' n, ‖x n - T (γ n) (x n)‖ ^ 2 < ∞` along a
relocated fixed-point iteration whenever `T γ` are uniformly `α`-averaged with nonempty fixed-point
sets and `∑ (L (γ (n + 1)) (γ n) - 1) < ∞`. -/
theorem summable_norm_sub_relocatedIter_sq {α : ℝ} {Γ : Set ℝ} {T : ℝ → H → H}
    {Q : ℝ → ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hT_avg : ∀ γ ∈ Γ, IsAveraged α (T γ))
    (hfix : ∀ γ ∈ Γ, (Function.fixedPoints (T γ)).Nonempty)
    (hQ : IsFixedPointRelocator Γ T Q L)
    {γ : ℕ → ℝ} (hγ_mem : ∀ n, γ n ∈ Γ)
    (hL_sum : Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1)) (x₀ : H) :
    Summable (fun n ↦
      ‖relocatedIter T Q γ x₀ n - T (γ n) (relocatedIter T Q γ x₀ n)‖ ^ 2) := by
  obtain ⟨c₀, hc₀⟩ := hfix (γ 0) (hγ_mem 0)
  let c : ℕ → H := fun n ↦ Q (γ n) (γ 0) c₀
  have hc_fix : ∀ n, c n ∈ Function.fixedPoints (T (γ n)) := fun n ↦
    hQ.apply_mem_fixedPoints (hγ_mem 0) (hγ_mem n) hc₀
  have hc_step : ∀ n, Q (γ (n + 1)) (γ n) (c n) = c (n + 1) := fun n ↦
    hQ.comp_apply (hγ_mem 0) (hγ_mem n) (hγ_mem (n + 1)) hc₀
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := (hT_avg (γ 0) (hγ_mem 0)).1
  let κ : ℝ := (1 - α) / α
  have hκ_pos : 0 < κ := div_pos (sub_pos.mpr hα.2) hα.1
  let x : ℕ → H := relocatedIter T Q γ x₀
  let u : ℕ → ℝ := fun n ↦ ‖x n - c n‖ ^ 2
  let a : ℕ → ℝ := fun n ↦ L (γ (n + 1)) (γ n) ^ 2 - 1
  let b : ℕ → ℝ := fun n ↦ κ * ‖x n - T (γ n) (x n)‖ ^ 2
  have hl_ge : ∀ n, 1 ≤ L (γ (n + 1)) (γ n) := fun n ↦
    hQ.one_le_lip (hγ_mem n) (hγ_mem (n + 1))
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ by
    have h1 := hl_ge n
    dsimp only [a]
    nlinarith
  have ha_sum : Summable a := summable_sq_sub_one_of_summable_sub_one hl_ge hL_sum
  have hrec : ∀ n, u (n + 1) ≤ (1 + a n) * u n - b n + 0 := fun n ↦ by
    have hstep_norm : ‖x (n + 1) - c (n + 1)‖ ≤ L (γ (n + 1)) (γ n) * ‖T (γ n) (x n) - c n‖ := by
      calc ‖x (n + 1) - c (n + 1)‖
          = ‖Q (γ (n + 1)) (γ n) (T (γ n) (x n)) - Q (γ (n + 1)) (γ n) (c n)‖ := by
              dsimp only [x]
              rw [relocatedIter_succ, hc_step n]
        _ ≤ L (γ (n + 1)) (γ n) * ‖T (γ n) (x n) - c n‖ :=
            hQ.norm_sub_le (hγ_mem n) (hγ_mem (n + 1)) _ _
    have hstep_sq : ‖x (n + 1) - c (n + 1)‖ ^ 2 ≤
        L (γ (n + 1)) (γ n) ^ 2 * ‖T (γ n) (x n) - c n‖ ^ 2 := by
      calc ‖x (n + 1) - c (n + 1)‖ ^ 2
          ≤ (L (γ (n + 1)) (γ n) * ‖T (γ n) (x n) - c n‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hstep_norm 2
        _ = L (γ (n + 1)) (γ n) ^ 2 * ‖T (γ n) (x n) - c n‖ ^ 2 := by ring
    have havg := (hT_avg (γ n) (hγ_mem n)).norm_sub_sq_add_div_le (x n) (c n)
    rw [Function.mem_fixedPoints_iff.mp (hc_fix n), sub_self, sub_zero] at havg
    have hl_sq_ge : 1 ≤ L (γ (n + 1)) (γ n) ^ 2 := by nlinarith [hl_ge n]
    have hmul : L (γ (n + 1)) (γ n) ^ 2 *
        (‖T (γ n) (x n) - c n‖ ^ 2 + κ * ‖x n - T (γ n) (x n)‖ ^ 2) ≤
        L (γ (n + 1)) (γ n) ^ 2 * ‖x n - c n‖ ^ 2 :=
      mul_le_mul_of_nonneg_left havg (by positivity)
    have hκ_le : κ * ‖x n - T (γ n) (x n)‖ ^ 2 ≤
        L (γ (n + 1)) (γ n) ^ 2 * (κ * ‖x n - T (γ n) (x n)‖ ^ 2) :=
      le_mul_of_one_le_left (mul_nonneg hκ_pos.le (sq_nonneg _)) hl_sq_ge
    dsimp only [u, a, b]
    linarith
  have hsum_b : Summable b :=
    (robbins_siegmund_deterministic (u := u) (α := a) (b := b) (ε := fun _ ↦ 0)
      (fun _ ↦ sq_nonneg _) ha_nn
      (fun _ ↦ mul_nonneg hκ_pos.le (sq_nonneg _)) (fun _ ↦ le_rfl)
      hrec ha_sum summable_zero).2.1
  have hmul_inv := hsum_b.mul_left κ⁻¹
  refine hmul_inv.congr fun n ↦ ?_
  dsimp only [b, x]
  rw [inv_mul_cancel_left₀ hκ_pos.ne']

/-- Asymptotic regularity of relocated fixed-point iterations: under uniform `α`-averagedness,
nonempty fixed-point sets, a fixed-point relocator, and
`Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1)`, the residual sequence `x n - T (γ n) (x n)`
converges strongly to `0`. -/
theorem tendsto_relocatedIter_sub_zero {α : ℝ} {Γ : Set ℝ} {T : ℝ → H → H}
    {Q : ℝ → ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hT_avg : ∀ γ ∈ Γ, IsAveraged α (T γ))
    (hfix : ∀ γ ∈ Γ, (Function.fixedPoints (T γ)).Nonempty)
    (hQ : IsFixedPointRelocator Γ T Q L)
    {γ : ℕ → ℝ} (hγ_mem : ∀ n, γ n ∈ Γ)
    (hL_sum : Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1)) (x₀ : H) :
    Tendsto (fun n ↦ relocatedIter T Q γ x₀ n - T (γ n) (relocatedIter T Q γ x₀ n))
      atTop (𝓝 0) := by
  have hsq : Tendsto
      (fun n ↦ ‖relocatedIter T Q γ x₀ n - T (γ n) (relocatedIter T Q γ x₀ n)‖ ^ 2)
      atTop (𝓝 0) :=
    (summable_norm_sub_relocatedIter_sq hT_avg hfix hQ hγ_mem hL_sum x₀).tendsto_atTop_zero
  have hnorm : Tendsto
      (fun n ↦ ‖relocatedIter T Q γ x₀ n - T (γ n) (relocatedIter T Q γ x₀ n)‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Convergence of anchor distances along a relocated fixed-point iteration: for every fixed point
`cStar ∈ Function.fixedPoints (T γStar)`, the distance sequence `‖relocatedIter T Q γ x₀ n - cStar‖`
converges to a finite nonnegative limit. -/
theorem exists_tendsto_norm_sub_relocatedIter {α : ℝ} {Γ : Set ℝ} {T : ℝ → H → H}
    {Q : ℝ → ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hT_avg : ∀ γ ∈ Γ, IsAveraged α (T γ))
    (hQ : IsFixedPointRelocator Γ T Q L)
    {γ : ℕ → ℝ} {γStar : ℝ} (hγ_mem : ∀ n, γ n ∈ Γ) (hγStar : γStar ∈ Γ)
    (hγ_lim : Tendsto γ atTop (𝓝 γStar))
    (hL_sum : Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1)) (x₀ : H) :
    ∀ cStar ∈ Function.fixedPoints (T γStar),
      ∃ l ≥ 0, Tendsto (fun n ↦ ‖relocatedIter T Q γ x₀ n - cStar‖) atTop (𝓝 l) := by
  intro cStar hcStar
  let c : ℕ → H := fun n ↦ Q (γ n) γStar cStar
  have hc_fix : ∀ n, c n ∈ Function.fixedPoints (T (γ n)) := fun n ↦
    hQ.apply_mem_fixedPoints hγStar (hγ_mem n) hcStar
  have hc_step : ∀ n, Q (γ (n + 1)) (γ n) (c n) = c (n + 1) := fun n ↦
    hQ.comp_apply hγStar (hγ_mem n) (hγ_mem (n + 1)) hcStar
  let x : ℕ → H := relocatedIter T Q γ x₀
  let a : ℕ → ℝ := fun n ↦ L (γ (n + 1)) (γ n) - 1
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ sub_nonneg.mpr (hQ.one_le_lip (hγ_mem n) (hγ_mem (n + 1)))
  have hrec : ∀ n, ‖x (n + 1) - c (n + 1)‖ ≤ (1 + a n) * ‖x n - c n‖ - 0 + 0 := fun n ↦ by
    have hQ_lip : ‖x (n + 1) - c (n + 1)‖ ≤ L (γ (n + 1)) (γ n) * ‖T (γ n) (x n) - c n‖ := by
      calc ‖x (n + 1) - c (n + 1)‖
          = ‖Q (γ (n + 1)) (γ n) (T (γ n) (x n)) - Q (γ (n + 1)) (γ n) (c n)‖ := by
              dsimp only [x]
              rw [relocatedIter_succ, hc_step n]
        _ ≤ L (γ (n + 1)) (γ n) * ‖T (γ n) (x n) - c n‖ :=
            hQ.norm_sub_le (hγ_mem n) (hγ_mem (n + 1)) _ _
    have hT_lip : ‖T (γ n) (x n) - c n‖ ≤ ‖x n - c n‖ := by
      have hd := (hT_avg (γ n) (hγ_mem n)).lipschitzWith_one.dist_le_mul (x n) (c n)
      rw [Function.mem_fixedPoints_iff.mp (hc_fix n), NNReal.coe_one, one_mul,
        dist_eq_norm, dist_eq_norm] at hd
      exact hd
    have hl_nn : 0 ≤ L (γ (n + 1)) (γ n) :=
      zero_le_one.trans (hQ.one_le_lip (hγ_mem n) (hγ_mem (n + 1)))
    have heq : 1 + a n = L (γ (n + 1)) (γ n) := by dsimp only [a]; ring
    rw [sub_zero, add_zero, heq]
    exact hQ_lip.trans (mul_le_mul_of_nonneg_left hT_lip hl_nn)
  obtain ⟨l, hl0, hl_lim⟩ :=
    robbins_siegmund_exists_tendsto (u := fun n ↦ ‖x n - c n‖) (α := a)
      (b := fun _ ↦ 0) (ε := fun _ ↦ 0)
      (fun _ ↦ norm_nonneg _) ha_nn (fun _ ↦ le_rfl)
      (fun _ ↦ le_rfl) hrec hL_sum summable_zero
  have hc_lim : Tendsto c atTop (𝓝 cStar) :=
    hQ.tendsto_apply hγ_mem hγStar hγ_lim hcStar
  have hdiff_zero : Tendsto (fun n ↦ ‖x n - cStar‖ - ‖x n - c n‖) atTop (𝓝 0) := by
    have hc_norm : Tendsto (fun n ↦ ‖c n - cStar‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (by simpa only [sub_self] using hc_lim.sub_const cStar)
    refine squeeze_zero_norm (fun n ↦ ?_) hc_norm
    have htri : |‖x n - cStar‖ - ‖x n - c n‖| ≤ ‖(x n - cStar) - (x n - c n)‖ :=
      abs_norm_sub_norm_le _ _
    simpa only [Real.norm_eq_abs, sub_sub_sub_cancel_left, norm_sub_rev] using htri
  refine ⟨l, hl0, ?_⟩
  have hsum_lim : Tendsto (fun n ↦ (‖x n - cStar‖ - ‖x n - c n‖) + ‖x n - c n‖) atTop (𝓝 l) := by
    simpa only [zero_add] using hdiff_zero.add hl_lim
  exact hsum_lim.congr fun n ↦ sub_add_cancel _ _

/-- Boundedness of relocated fixed-point iterations in a real inner product space under
uniform `α`-averagedness, nonempty fixed-point sets, a fixed-point relocator, convergence of
`γ n → γStar ∈ Γ`, and `Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1)`. -/
theorem isBounded_range_relocatedIter {α : ℝ} {Γ : Set ℝ} {T : ℝ → H → H}
    {Q : ℝ → ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hT_avg : ∀ γ ∈ Γ, IsAveraged α (T γ))
    (hfix : ∀ γ ∈ Γ, (Function.fixedPoints (T γ)).Nonempty)
    (hQ : IsFixedPointRelocator Γ T Q L)
    {γ : ℕ → ℝ} {γStar : ℝ} (hγ_mem : ∀ n, γ n ∈ Γ) (hγStar : γStar ∈ Γ)
    (hγ_lim : Tendsto γ atTop (𝓝 γStar))
    (hL_sum : Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1)) (x₀ : H) :
    Bornology.IsBounded (Set.range (relocatedIter T Q γ x₀)) := by
  obtain ⟨cStar, hcStar⟩ := hfix γStar hγStar
  obtain ⟨l, -, hlim⟩ :=
    exists_tendsto_norm_sub_relocatedIter hT_avg hQ hγ_mem hγStar hγ_lim hL_sum x₀ cStar hcStar
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (l + 1) (by linarith))
  let M : ℝ := max (l + 1)
    ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      fun k ↦ ‖relocatedIter T Q γ x₀ k - cStar‖)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨M + ‖cStar‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hn : ‖relocatedIter T Q γ x₀ n - cStar‖ ≤ M := by
    by_cases hkn : N ≤ n
    · exact (hN n hkn).le.trans (le_max_left _ _)
    · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup' (fun k ↦ ‖relocatedIter T Q γ x₀ k - cStar‖) hmem).trans
        (le_max_right _ _)
  calc ‖relocatedIter T Q γ x₀ n‖
      = ‖(relocatedIter T Q γ x₀ n - cStar) + cStar‖ := by abel_nf
    _ ≤ ‖relocatedIter T Q γ x₀ n - cStar‖ + ‖cStar‖ := norm_add_le _ _
    _ ≤ M + ‖cStar‖ := add_le_add_left hn _

private lemma eq_of_tendsto_subseq_toWeakSpace_of_tendsto_norm {C : Set H} {x : ℕ → H}
    (hdist : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hdist z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hdist z₂ hz₂
  have hdiff : Tendsto (fun n ↦ ‖x n - z₁‖ ^ 2 - ‖x n - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid (w : H) : ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 =
      ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
    have hinner : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]
    linarith
  have hφ_in : Tendsto (fun k ↦ ⟪z₁ - z₂, x (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
  have hψ_in : Tendsto (fun k ↦ ⟪z₁ - z₂, x (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hφ_in.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm)
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hψ_in.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm)
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

end InnerProduct

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Weak convergence of relocated fixed-point iterations** (Atenas–Bauschke–Dao–Tam): in a
real Hilbert space, if `(T γ)_{γ ∈ Γ}` are uniformly `α`-averaged with nonempty fixed-point sets
and jointly continuous on `H × Γ`, `(Q δ γ)` is a fixed-point relocator with Lipschitz constants
`L δ γ`, `γ n ∈ Γ` converges to `γStar ∈ Γ`, and `∑ (L (γ (n + 1)) (γ n) - 1) < ∞`, then
`relocatedIter T Q γ x₀` converges weakly to a unique fixed point
`xStar ∈ Function.fixedPoints (T γStar)`. -/
theorem existsUnique_tendsto_toWeakSpace_relocatedIter {α : ℝ} {Γ : Set ℝ} {T : ℝ → H → H}
    {Q : ℝ → ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hT_avg : ∀ γ ∈ Γ, IsAveraged α (T γ))
    (hfix : ∀ γ ∈ Γ, (Function.fixedPoints (T γ)).Nonempty)
    (hQ : IsFixedPointRelocator Γ T Q L)
    (hT_cont : ContinuousOn (fun p : H × ℝ ↦ T p.2 p.1) (Set.univ ×ˢ Γ))
    {γ : ℕ → ℝ} {γStar : ℝ} (hγ_mem : ∀ n, γ n ∈ Γ) (hγStar : γStar ∈ Γ)
    (hγ_lim : Tendsto γ atTop (𝓝 γStar))
    (hL_sum : Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1)) (x₀ : H) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints (T γStar) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (relocatedIter T Q γ x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  let x : ℕ → H := relocatedIter T Q γ x₀
  have hbdd : Bornology.IsBounded (Set.range x) :=
    isBounded_range_relocatedIter hT_avg hfix hQ hγ_mem hγStar hγ_lim hL_sum x₀
  have hres : Tendsto (fun n ↦ x n - T (γ n) (x n)) atTop (𝓝 0) :=
    tendsto_relocatedIter_sub_zero hT_avg hfix hQ hγ_mem hL_sum x₀
  have hcluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) →
      z ∈ Function.fixedPoints (T γStar) := fun φ hφ z hz ↦ by
    have hcont : ContinuousWithinAt (fun p : H × ℝ ↦ T p.2 p.1) (Set.univ ×ˢ Γ) (z, γStar) :=
      hT_cont.continuousWithinAt ⟨mem_univ z, hγStar⟩
    have hpair : Tendsto (fun k ↦ (z, γ (φ k))) atTop (𝓝[Set.univ ×ˢ Γ] (z, γStar)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k ↦ ⟨mem_univ z, hγ_mem (φ k)⟩)
      rw [nhds_prod_eq]
      exact tendsto_const_nhds.prodMk (hγ_lim.comp hφ.tendsto_atTop)
    exact isFixedPt_of_tendsto_toWeakSpace_of_varying
      (fun k ↦ (hT_avg (γ (φ k)) (hγ_mem (φ k))).lipschitzWith_one)
      hz (hres.comp hφ.tendsto_atTop) (hcont.tendsto.comp hpair)
  have hdist : ∀ z ∈ Function.fixedPoints (T γStar),
      ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l) := fun z hz ↦ by
    obtain ⟨l, -, hl⟩ :=
      exists_tendsto_norm_sub_relocatedIter hT_avg hQ hγ_mem hγStar hγ_lim hL_sum x₀ z hz
    exact ⟨l, hl⟩
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨xStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hxStar_mem : xStar ∈ Function.fixedPoints (T γStar) := hcluster φ₀ hφ₀ xStar hlim₀
  have hfull : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_mem : z ∈ Function.fixedPoints (T γStar) := hcluster _ hψ z hlim_z
    have hz_eq : z = xStar :=
      eq_of_tendsto_subseq_toWeakSpace_of_tendsto_norm hdist hψ hφ₀ hz_mem hxStar_mem hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨xStar, ⟨hxStar_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

end Hilbert

section FiniteDim

/-- Strong convergence of relocated fixed-point iterations in a finite-dimensional real inner
product space. -/
theorem existsUnique_tendsto_relocatedIter_of_finiteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {α : ℝ} {Γ : Set ℝ} {T : ℝ → H → H}
    {Q : ℝ → ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hT_avg : ∀ γ ∈ Γ, IsAveraged α (T γ))
    (hfix : ∀ γ ∈ Γ, (Function.fixedPoints (T γ)).Nonempty)
    (hQ : IsFixedPointRelocator Γ T Q L)
    (hT_cont : ContinuousOn (fun p : H × ℝ ↦ T p.2 p.1) (Set.univ ×ˢ Γ))
    {γ : ℕ → ℝ} {γStar : ℝ} (hγ_mem : ∀ n, γ n ∈ Γ) (hγStar : γStar ∈ Γ)
    (hγ_lim : Tendsto γ atTop (𝓝 γStar))
    (hL_sum : Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1)) (x₀ : H) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints (T γStar) ∧
      Tendsto (relocatedIter T Q γ x₀) atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hx_mem, hx_weak⟩, _⟩ :=
    existsUnique_tendsto_toWeakSpace_relocatedIter hT_avg hfix hQ hT_cont
      hγ_mem hγStar hγ_lim hL_sum x₀
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_weak.isBounded_range_of_toWeakSpace
  have hx_strong : Tendsto (relocatedIter T Q γ x₀) atTop (𝓝 xStar) :=
    TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (isCompact_closedBall (0 : H) C)
      (Eventually.of_forall fun k ↦ mem_closedBall_zero_iff.mpr (hC _ (mem_range_self k)))
      hx_weak
  refine ⟨xStar, ⟨hx_mem, hx_strong⟩, fun y ⟨_, hy⟩ ↦ ?_⟩
  exact tendsto_nhds_unique hy hx_strong

end FiniteDim

end Convergence

/-! ### Positive and Negative Sharpness Witnesses on `ℝ` -/

section Witnesses

private lemma isAveraged_half_affine_real (g : ℝ) :
    IsAveraged (1 / 2 : ℝ) (fun x : ℝ ↦ g + (1 / 2 : ℝ) * (x - g)) := by
  refine ⟨by norm_num, fun _ ↦ g, LipschitzWith.const' g, fun x ↦ ?_⟩
  simp only [smul_eq_mul]
  ring

private lemma fixedPoints_half_affine_real (g : ℝ) :
    Function.fixedPoints (fun x : ℝ ↦ g + (1 / 2 : ℝ) * (x - g)) = {g} := by
  ext x
  rw [Function.mem_fixedPoints_iff, mem_singleton_iff]
  constructor <;> intro h <;> linarith

private lemma isFixedPointRelocator_const_target (Γ : Set ℝ) :
    IsFixedPointRelocator Γ (fun γ x : ℝ ↦ γ + (1 / 2 : ℝ) * (x - γ))
      (fun δ _ _ ↦ δ) (fun _ _ ↦ 1) := by
  refine ⟨fun g _ d _ ↦ ?_, fun g _ x _ ↦ continuousOn_id, fun _ _ _ _ e _ _ _ ↦ rfl,
    fun _ _ _ _ ↦ ⟨le_rfl, fun _ _ ↦ by simp⟩⟩
  rw [fixedPoints_half_affine_real g, fixedPoints_half_affine_real d]
  exact ⟨fun _ _ ↦ rfl,
    fun x hx y hy _ ↦ (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm,
    fun _ hy ↦ ⟨g, rfl, hy.symm⟩⟩

private lemma lipschitzWith_one_sub_div_one_add_abs :
    LipschitzWith 1 (fun x : ℝ ↦ x - x / (1 + |x|)) := by
  let N : ℝ → ℝ := fun x ↦ x - x / (1 + |x|)
  have hN_neg : ∀ x : ℝ, N (-x) = -N x := fun x ↦ by
    dsimp only [N]
    rw [abs_neg]
    ring
  have hN_nonneg_le : ∀ x : ℝ, 0 ≤ x → 0 ≤ N x ∧ N x ≤ x := fun x hx ↦ by
    dsimp only [N]
    rw [abs_of_nonneg hx]
    have h1 : 0 < 1 + x := by linarith
    have h2 : x / (1 + x) ≤ x := div_le_self hx (by linarith)
    exact ⟨sub_nonneg.mpr h2, sub_le_self x (div_nonneg hx h1.le)⟩
  have hN_mono_le : ∀ x y : ℝ, y ≤ x → 0 ≤ N x - N y ∧ N x - N y ≤ x - y := by
    intro x y hyx
    rcases le_total 0 y with hy0 | hy0
    · have hx0 : 0 ≤ x := hy0.trans hyx
      have hx1 : 0 < 1 + x := by linarith
      have hy1 : 0 < 1 + y := by linarith
      have hsub : N x - N y = (x - y) * (1 - 1 / ((1 + x) * (1 + y))) := by
        dsimp only [N]
        rw [abs_of_nonneg hx0, abs_of_nonneg hy0]
        field_simp [hx1.ne', hy1.ne']
        ring
      have hprod : 1 ≤ (1 + x) * (1 + y) := by nlinarith
      have hfac_nn : 0 ≤ 1 - 1 / ((1 + x) * (1 + y)) :=
        sub_nonneg.mpr (div_le_one_of_le₀ hprod (by positivity))
      have hfac_le : 1 - 1 / ((1 + x) * (1 + y)) ≤ 1 := sub_le_self 1 (by positivity)
      have hxy_nn : 0 ≤ x - y := sub_nonneg.mpr hyx
      rw [hsub]
      exact ⟨mul_nonneg hxy_nn hfac_nn, mul_le_of_le_one_right hxy_nn hfac_le⟩
    · rcases le_total 0 x with hx0 | hx0
      · have hx_b := hN_nonneg_le x hx0
        have hy_b := hN_nonneg_le (-y) (neg_nonneg.mpr hy0)
        rw [hN_neg y] at hy_b
        constructor <;> linarith
      · have hneg_le : -x ≤ -y := neg_le_neg hyx
        have hnx0 : 0 ≤ -x := neg_nonneg.mpr hx0
        have hny0 : 0 ≤ -y := neg_nonneg.mpr hy0
        have hsub : N x - N y = N (-y) - N (-x) := by
          rw [hN_neg y, hN_neg x]
          ring
        rw [hsub]
        have hpos_sub : N (-y) - N (-x) = ((-y) - (-x)) * (1 - 1 / ((1 + -y) * (1 + -x))) := by
          dsimp only [N]
          rw [abs_of_nonneg hny0, abs_of_nonneg hnx0]
          have h1 : 0 < 1 + -y := by linarith
          have h2 : 0 < 1 + -x := by linarith
          field_simp [h1.ne', h2.ne']
          ring
        have hprod : 1 ≤ (1 + -y) * (1 + -x) := by nlinarith
        have hfac_nn : 0 ≤ 1 - 1 / ((1 + -y) * (1 + -x)) :=
          sub_nonneg.mpr (div_le_one_of_le₀ hprod (by positivity))
        have hfac_le : 1 - 1 / ((1 + -y) * (1 + -x)) ≤ 1 := sub_le_self 1 (by positivity)
        have hxy_nn : 0 ≤ (-y) - (-x) := sub_nonneg.mpr hneg_le
        rw [hpos_sub]
        exact ⟨mul_nonneg hxy_nn hfac_nn,
          (mul_le_of_le_one_right hxy_nn hfac_le).trans_eq (by ring)⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total y x with hyx | hxy
  · have h := hN_mono_le x y hyx
    rw [abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h.2
  · have h := hN_mono_le y x hxy
    rw [abs_sub_comm (N x) (N y), abs_sub_comm x y,
      abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h.2

/-- **Positive witness on `ℝ`**: for `T γ x = γ + (1 / 2) * (x - γ)`, `Q δ γ _ = δ`,
`L δ γ = 1`, `Γ = Set.Ici 1`, `γ n = 1 + (1 / 2) ^ n`, and `γStar = 1`, every hypothesis of
`existsUnique_tendsto_toWeakSpace_relocatedIter` holds, `relocatedIter T Q γ x₀ n = γ n` for all
`n ≥ 1`, and `relocatedIter T Q γ x₀` converges to `1 ∈ Function.fixedPoints (T γStar)`. -/
private theorem relocatedIter_positive_witness (x₀ : ℝ) :
    let T : ℝ → ℝ → ℝ := fun γ x ↦ γ + (1 / 2 : ℝ) * (x - γ)
    let Q : ℝ → ℝ → ℝ → ℝ := fun δ _ _ ↦ δ
    let L : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let Γ : Set ℝ := Set.Ici (1 : ℝ)
    let γ : ℕ → ℝ := fun n ↦ 1 + (1 / 2 : ℝ) ^ n
    let γStar : ℝ := 1
    (∀ g ∈ Γ, IsAveraged (1 / 2 : ℝ) (T g)) ∧
      (∀ g ∈ Γ, (Function.fixedPoints (T g)).Nonempty) ∧
      IsFixedPointRelocator Γ T Q L ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ T p.2 p.1) (Set.univ ×ˢ Γ) ∧
      (∀ n, γ n ∈ Γ) ∧ γStar ∈ Γ ∧ Tendsto γ atTop (𝓝 γStar) ∧
      Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1) ∧
      (∀ n ≥ 1, relocatedIter T Q γ x₀ n = γ n) ∧
      γStar ∈ Function.fixedPoints (T γStar) ∧
      Tendsto (relocatedIter T Q γ x₀) atTop (𝓝 γStar) := by
  intro T Q L Γ γ γStar
  have hT_avg : ∀ g ∈ Γ, IsAveraged (1 / 2 : ℝ) (T g) := fun g _ ↦ isAveraged_half_affine_real g
  have hfix : ∀ g ∈ Γ, (Function.fixedPoints (T g)).Nonempty := fun g _ ↦
    ⟨g, by rw [fixedPoints_half_affine_real]; exact mem_singleton g⟩
  have hQ : IsFixedPointRelocator Γ T Q L := isFixedPointRelocator_const_target Γ
  have hT_cont : ContinuousOn (fun p : ℝ × ℝ ↦ T p.2 p.1) (Set.univ ×ˢ Γ) :=
    (continuous_snd.add (continuous_const.mul (continuous_fst.sub continuous_snd))).continuousOn
  have hγ_mem : ∀ n, γ n ∈ Γ := fun n ↦ by
    change (1 : ℝ) ≤ 1 + (1 / 2 : ℝ) ^ n
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  have hγStar : γStar ∈ Γ := le_rfl
  have hγ_lim : Tendsto γ atTop (𝓝 γStar) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [γ, γStar, add_zero] using tendsto_const_nhds.add hpow
  have hL_sum : Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1) := by
    simpa only [L, sub_self] using summable_zero
  have hiter_eq : ∀ n ≥ 1, relocatedIter T Q γ x₀ n = γ n := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rfl
  have hiter_lim : Tendsto (relocatedIter T Q γ x₀) atTop (𝓝 γStar) :=
    hγ_lim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ (hiter_eq n hn).symm)
  have hstar_fix : γStar ∈ Function.fixedPoints (T γStar) := by
    rw [fixedPoints_half_affine_real]
    exact mem_singleton γStar
  exact ⟨hT_avg, hfix, hQ, hT_cont, hγ_mem, hγStar, hγ_lim, hL_sum, hiter_eq, hstar_fix, hiter_lim⟩

/-- **Sharpness witness for summability of `L (γ (n + 1)) (γ n) - 1`**: with
`T γ x = x - (1 / 2) * (x / (1 + |x|))`, `Q δ γ x = (1 + 2 * |δ - γ|) * x`,
`L δ γ = 1 + 2 * |δ - γ|`, `Γ = Set.Ici 0`, `γ n = 1 + (-1) ^ n / (n + 1)`, and `γStar = 1`,
every hypothesis of `existsUnique_tendsto_toWeakSpace_relocatedIter` except
`Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1)` holds (in fact `L (γ (n + 1)) (γ n) → 1`),
yet `relocatedIter T Q γ 4 n ≥ n + 4` diverges to `+∞` and fails to be bounded or weakly
convergent. -/
theorem relocatedIter_sharpness_not_summable :
    let T : ℝ → ℝ → ℝ := fun _ x ↦ x - (1 / 2 : ℝ) * (x / (1 + |x|))
    let Q : ℝ → ℝ → ℝ → ℝ := fun δ γ x ↦ (1 + 2 * |δ - γ|) * x
    let L : ℝ → ℝ → ℝ := fun δ γ ↦ 1 + 2 * |δ - γ|
    let Γ : Set ℝ := Set.Ici (0 : ℝ)
    let γ : ℕ → ℝ := fun n ↦ 1 + (-1 : ℝ) ^ n / ((n : ℝ) + 1)
    let γStar : ℝ := 1
    (∀ g ∈ Γ, IsAveraged (1 / 2 : ℝ) (T g)) ∧
      (∀ g ∈ Γ, (Function.fixedPoints (T g)).Nonempty) ∧
      IsFixedPointRelocator Γ T Q L ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ T p.2 p.1) (Set.univ ×ˢ Γ) ∧
      (∀ n, γ n ∈ Γ) ∧ γStar ∈ Γ ∧ Tendsto γ atTop (𝓝 γStar) ∧
      Tendsto (fun n ↦ L (γ (n + 1)) (γ n)) atTop (𝓝 1) ∧
      ¬ Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1) ∧
      (∀ n : ℕ, (n : ℝ) + 4 ≤ relocatedIter T Q γ 4 n) ∧
      ¬ Bornology.IsBounded (Set.range (relocatedIter T Q γ 4)) ∧
      ¬ ∃ xStar : ℝ, Tendsto (fun n ↦ toWeakSpace ℝ ℝ (relocatedIter T Q γ 4 n))
          atTop (𝓝 (toWeakSpace ℝ ℝ xStar)) := by
  intro T Q L Γ γ γStar
  have hT_avg : ∀ g ∈ Γ, IsAveraged (1 / 2 : ℝ) (T g) := fun g _ ↦ by
    refine ⟨by norm_num, fun x ↦ x - x / (1 + |x|), lipschitzWith_one_sub_div_one_add_abs,
      fun x ↦ ?_⟩
    simp only [smul_eq_mul, T]
    ring
  have hT_fix : ∀ g : ℝ, Function.fixedPoints (T g) = {0} := fun g ↦ by
    ext x
    rw [Function.mem_fixedPoints_iff, mem_singleton_iff]
    dsimp only [T]
    have hden : (0 : ℝ) < 1 + |x| := by positivity
    constructor
    · intro hx
      have hdiv : x / (1 + |x|) = 0 := by linarith
      exact (div_eq_zero_iff.mp hdiv).resolve_right hden.ne'
    · rintro rfl
      simp
  have hfix : ∀ g ∈ Γ, (Function.fixedPoints (T g)).Nonempty := fun g _ ↦
    ⟨0, by rw [hT_fix g]; exact mem_singleton 0⟩
  have hQ : IsFixedPointRelocator Γ T Q L := by
    refine ⟨fun g _ d _ ↦ ?_, fun g _ x hx ↦ ?_, fun g _ d _ e _ x hx ↦ ?_,
      fun g _ d _ ↦ ⟨le_add_of_nonneg_right (by positivity), fun x y ↦ ?_⟩⟩
    · rw [hT_fix g]
      refine ⟨fun x hx ↦ by rw [mem_singleton_iff] at hx; subst hx; simp [Q],
        fun x hx y hy _ ↦ (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm,
        fun _ hy ↦ ⟨0, rfl, ?_⟩⟩
      simpa [Q] using hy.symm
    · rw [hT_fix g, mem_singleton_iff] at hx
      subst hx
      simpa [Q] using continuousOn_const
    · rw [hT_fix g, mem_singleton_iff] at hx
      subst hx
      simp [Q]
    · dsimp only [Q, L]
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
        Real.norm_eq_abs]
  have hT_cont : ContinuousOn (fun p : ℝ × ℝ ↦ T p.2 p.1) (Set.univ ×ˢ Γ) := by
    refine Continuous.continuousOn ?_
    refine continuous_fst.sub (continuous_const.mul (continuous_fst.div ?_ fun p ↦ ?_))
    · exact continuous_const.add continuous_fst.abs
    · positivity
  have hγ_mem : ∀ n, γ n ∈ Γ := fun n ↦ by
    change (0 : ℝ) ≤ 1 + (-1 : ℝ) ^ n / ((n : ℝ) + 1)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiv_le : (-1 : ℝ) ^ n / ((n : ℝ) + 1) ≥ -1 := by
      have habs : |(-1 : ℝ) ^ n / ((n : ℝ) + 1)| ≤ 1 := by
        rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hn, div_le_one hn]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [(abs_le.mp habs).1]
    linarith
  have hγStar : γStar ∈ Γ := by change (0 : ℝ) ≤ 1; norm_num
  have hγ_lim : Tendsto γ atTop (𝓝 γStar) := by
    have h0 : Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine squeeze_zero_norm (fun n ↦ ?_) hinv
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), one_div]
    simpa only [γ, γStar, add_zero] using tendsto_const_nhds.add h0
  have hL_lim : Tendsto (fun n ↦ L (γ (n + 1)) (γ n)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n ↦ γ (n + 1) - γ n) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self] using
        (hγ_lim.comp (tendsto_add_atTop_nat 1)).sub hγ_lim
    have h2 : Tendsto (fun n ↦ 2 * |γ (n + 1) - γ n|) atTop (𝓝 0) := by
      simpa only [abs_zero, mul_zero] using hsub.abs.const_mul 2
    simpa only [L, add_zero] using tendsto_const_nhds.add h2
  have hgap : ∀ n : ℕ, 2 / ((n : ℝ) + 2) ≤ |γ (n + 1) - γ n| := fun n ↦ by
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiff : γ (n + 1) - γ n =
        (-1 : ℝ) ^ (n + 1) * (1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 1)) := by
      dsimp only [γ]
      push_cast
      rw [pow_succ]
      ring
    rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity)]
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le h1 (by linarith)
    have hsum2 : (2 : ℝ) / ((n : ℝ) + 2) = 1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 2) := by ring
    linarith
  have hL_nsum : ¬ Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1) := by
    intro hsum
    have hinv_sum : Summable (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hsum.mul_left (1 / 4))
      have hge := hgap n
      have hmul2 : (1 / 4 : ℝ) * (2 * (2 / ((n : ℝ) + 2))) = ((n : ℝ) + 2)⁻¹ := by ring
      have hmul_le : (1 / 4 : ℝ) * (2 * (2 / ((n : ℝ) + 2))) ≤
          (1 / 4 : ℝ) * (2 * |γ (n + 1) - γ n|) := by gcongr
      simpa only [L, add_sub_cancel_left, hmul2] using hmul_le
    have hnat : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
      (summable_nat_add_iff 2).mp <| hinv_sum.congr fun n ↦ by push_cast; ring
    exact Real.not_summable_natCast_inv hnat
  have hiter_lb : ∀ n : ℕ, (n : ℝ) + 4 ≤ relocatedIter T Q γ 4 n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      set xn := relocatedIter T Q γ 4 n
      have hxn_pos : 0 < xn := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hT_lb : xn - 1 / 2 ≤ T (γ n) xn := by
        dsimp only [T]
        rw [abs_of_pos hxn_pos]
        have hfrac : xn / (1 + xn) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      have hQ_lb : 1 + 4 / ((n : ℝ) + 2) ≤ 1 + 2 * |γ (n + 1) - γ n| := by
        have h4 : (4 : ℝ) / ((n : ℝ) + 2) = 2 * (2 / ((n : ℝ) + 2)) := by ring
        linarith [hgap n]
      have hmul_lb : (1 + 4 / ((n : ℝ) + 2)) * ((n : ℝ) + 7 / 2) ≤
          (1 + 2 * |γ (n + 1) - γ n|) * T (γ n) xn := by
        have h1 : (n : ℝ) + 7 / 2 ≤ T (γ n) xn := by linarith
        exact mul_le_mul hQ_lb h1 (by positivity) (by positivity)
      have h2pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hnum : (n : ℝ) + 2 < (n : ℝ) + 7 / 2 := by linarith
      have hfrac_gt : 1 ≤ ((n : ℝ) + 7 / 2) / ((n : ℝ) + 2) := (one_le_div h2pos).mpr hnum.le
      have hstep_lb : ((n + 1 : ℕ) : ℝ) + 4 ≤ (1 + 4 / ((n : ℝ) + 2)) * ((n : ℝ) + 7 / 2) := by
        push_cast
        have heq : (1 + 4 / ((n : ℝ) + 2)) * ((n : ℝ) + 7 / 2) =
            ((n : ℝ) + 7 / 2) + 4 * (((n : ℝ) + 7 / 2) / ((n : ℝ) + 2)) := by
          field_simp
        rw [heq]
        linarith
      rw [relocatedIter_succ]
      change _ ≤ (1 + 2 * |γ (n + 1) - γ n|) * T (γ n) xn
      exact hstep_lb.trans hmul_lb
  have hnot_bdd : ¬ Bornology.IsBounded (Set.range (relocatedIter T Q γ 4)) := by
    intro hbdd
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨N, hN⟩ := exists_nat_gt M
    have h1 := hiter_lb N
    have h2 := hM _ (mem_range_self N)
    rw [Real.norm_eq_abs] at h2
    linarith [le_abs_self (relocatedIter T Q γ 4 N)]
  have hnot_weak : ¬ ∃ xStar : ℝ, Tendsto (fun n ↦ toWeakSpace ℝ ℝ (relocatedIter T Q γ 4 n))
      atTop (𝓝 (toWeakSpace ℝ ℝ xStar)) := by
    rintro ⟨xStar, hxStar⟩
    exact hnot_bdd hxStar.isBounded_range_of_toWeakSpace
  exact ⟨hT_avg, hfix, hQ, hT_cont, hγ_mem, hγStar, hγ_lim, hL_lim, hL_nsum, hiter_lb, hnot_bdd,
    hnot_weak⟩

/-- **Sharpness witness for convergence of the parameter sequence `γ`**: when
`T γ x = γ + (1 / 2) * (x - γ)`, `Q δ γ _ = δ`, `L δ γ = 1`, `Γ = Set.Ici 1`, and
`γ n = 2 + (-1) ^ n`, every non-limit hypothesis of `existsUnique_tendsto_toWeakSpace_relocatedIter`
holds (and `x n - T (γ n) (x n) → 0`), yet `relocatedIter T Q γ 0` oscillates between `1` and `3`
and does not converge. -/
theorem relocatedIter_sharpness_not_tendsto_gamma :
    let T : ℝ → ℝ → ℝ := fun γ x ↦ γ + (1 / 2 : ℝ) * (x - γ)
    let Q : ℝ → ℝ → ℝ → ℝ := fun δ _ _ ↦ δ
    let L : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let Γ : Set ℝ := Set.Ici (1 : ℝ)
    let γ : ℕ → ℝ := fun n ↦ 2 + (-1 : ℝ) ^ n
    (∀ g ∈ Γ, IsAveraged (1 / 2 : ℝ) (T g)) ∧
      (∀ g ∈ Γ, (Function.fixedPoints (T g)).Nonempty) ∧
      IsFixedPointRelocator Γ T Q L ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ T p.2 p.1) (Set.univ ×ˢ Γ) ∧
      (∀ n, γ n ∈ Γ) ∧
      Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1) ∧
      Tendsto (fun n ↦ relocatedIter T Q γ 0 n - T (γ n) (relocatedIter T Q γ 0 n))
        atTop (𝓝 0) ∧
      (∀ k : ℕ, relocatedIter T Q γ 0 (2 * k + 1) = 1 ∧
        relocatedIter T Q γ 0 (2 * k + 2) = 3) ∧
      ¬ ∃ xStar : ℝ, Tendsto (relocatedIter T Q γ 0) atTop (𝓝 xStar) := by
  intro T Q L Γ γ
  have hT_avg : ∀ g ∈ Γ, IsAveraged (1 / 2 : ℝ) (T g) := fun g _ ↦ isAveraged_half_affine_real g
  have hfix : ∀ g ∈ Γ, (Function.fixedPoints (T g)).Nonempty := fun g _ ↦
    ⟨g, by rw [fixedPoints_half_affine_real]; exact mem_singleton g⟩
  have hQ : IsFixedPointRelocator Γ T Q L := isFixedPointRelocator_const_target Γ
  have hT_cont : ContinuousOn (fun p : ℝ × ℝ ↦ T p.2 p.1) (Set.univ ×ˢ Γ) :=
    (continuous_snd.add (continuous_const.mul (continuous_fst.sub continuous_snd))).continuousOn
  have hγ_mem : ∀ n, γ n ∈ Γ := fun n ↦ by
    change (1 : ℝ) ≤ 2 + (-1 : ℝ) ^ n
    have habs : |(-1 : ℝ) ^ n| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    linarith [(abs_le.mp habs.le).1]
  have hL_sum : Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1) := by
    simpa only [L, sub_self] using summable_zero
  have hres : Tendsto (fun n ↦ relocatedIter T Q γ 0 n - T (γ n) (relocatedIter T Q γ 0 n))
      atTop (𝓝 0) :=
    tendsto_relocatedIter_sub_zero hT_avg hfix hQ hγ_mem hL_sum 0
  have hosc : ∀ k : ℕ, relocatedIter T Q γ 0 (2 * k + 1) = 1 ∧
      relocatedIter T Q γ 0 (2 * k + 2) = 3 := fun k ↦ by
    constructor
    · change γ (2 * k + 1) = 1
      dsimp only [γ]
      rw [pow_add, pow_mul]
      norm_num
    · change γ (2 * k + 2) = 3
      dsimp only [γ]
      rw [pow_add, pow_mul]
      norm_num
  have hnot_lim : ¬ ∃ xStar : ℝ, Tendsto (relocatedIter T Q γ 0) atTop (𝓝 xStar) := by
    rintro ⟨xStar, hxStar⟩
    have hodd : Tendsto (fun k ↦ relocatedIter T Q γ 0 (2 * k + 1)) atTop (𝓝 xStar) :=
      hxStar.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    have heven : Tendsto (fun k ↦ relocatedIter T Q γ 0 (2 * k + 2)) atTop (𝓝 xStar) :=
      hxStar.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    have hx1 : (1 : ℝ) = xStar :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hosc k).1.symm) hodd
    have hx3 : (3 : ℝ) = xStar :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hosc k).2.symm) heven
    linarith
  exact ⟨hT_avg, hfix, hQ, hT_cont, hγ_mem, hL_sum, hres, hosc, hnot_lim⟩

/-- **Sharpness witness for `α`-averagedness**: when `T γ x = -x` (which is `1`-Lipschitz but not
`α`-averaged), `Q δ γ x = x`, `L δ γ = 1`, `Γ = Set.Ici 1`, and `γ n = 1`, all remaining hypotheses
of `existsUnique_tendsto_toWeakSpace_relocatedIter` hold, yet `relocatedIter T Q γ 1 n = (-1) ^ n`
so neither the residual `x n - T (γ n) (x n)` converges to `0` nor the sequence converges. -/
theorem relocatedIter_sharpness_not_averaged :
    let T : ℝ → ℝ → ℝ := fun _ x ↦ -x
    let Q : ℝ → ℝ → ℝ → ℝ := fun _ _ x ↦ x
    let L : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let Γ : Set ℝ := Set.Ici (1 : ℝ)
    let γ : ℕ → ℝ := fun _ ↦ 1
    let γStar : ℝ := 1
    (∀ g ∈ Γ, LipschitzWith 1 (T g)) ∧
      (∀ g ∈ Γ, ¬ ∃ α : ℝ, IsAveraged α (T g)) ∧
      (∀ g ∈ Γ, (Function.fixedPoints (T g)).Nonempty) ∧
      IsFixedPointRelocator Γ T Q L ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ T p.2 p.1) (Set.univ ×ˢ Γ) ∧
      (∀ n, γ n ∈ Γ) ∧ γStar ∈ Γ ∧ Tendsto γ atTop (𝓝 γStar) ∧
      Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1) ∧
      (∀ n : ℕ, relocatedIter T Q γ 1 n = (-1 : ℝ) ^ n) ∧
      ¬ Tendsto (fun n ↦ relocatedIter T Q γ 1 n - T (γ n) (relocatedIter T Q γ 1 n))
          atTop (𝓝 0) ∧
      ¬ ∃ xStar : ℝ, Tendsto (relocatedIter T Q γ 1) atTop (𝓝 xStar) := by
  intro T Q L Γ γ γStar
  have hT_lip : ∀ g ∈ Γ, LipschitzWith 1 (T g) := fun _ _ ↦ lipschitzWith_one_neg_id
  have hT_not_avg : ∀ g ∈ Γ, ¬ ∃ α : ℝ, IsAveraged α (T g) := fun g _ ⟨α, hα⟩ ↦ by
    have hnorm := hα.norm_sub_sq_add_div_le 1 0
    have hpos : 0 < (1 - α) / α := div_pos (sub_pos.mpr hα.1.2) hα.1.1
    simp only [T, neg_zero, sub_zero, norm_neg, norm_one, one_pow, sub_neg_eq_add] at hnorm
    norm_num at hnorm
    linarith
  have hT_fix : ∀ g : ℝ, Function.fixedPoints (T g) = {0} := fun g ↦ by
    ext x
    rw [Function.mem_fixedPoints_iff, mem_singleton_iff]
    dsimp only [T]
    constructor <;> intro h <;> linarith
  have hfix : ∀ g ∈ Γ, (Function.fixedPoints (T g)).Nonempty := fun g _ ↦
    ⟨0, by rw [hT_fix g]; exact mem_singleton 0⟩
  have hQ : IsFixedPointRelocator Γ T Q L := by
    refine ⟨fun g _ d _ ↦ ?_, fun _ _ _ _ ↦ continuousOn_const, fun _ _ _ _ _ _ _ _ ↦ rfl,
      fun _ _ _ _ ↦ ⟨le_rfl, fun x y ↦ by simp [Q, L]⟩⟩
    rw [hT_fix g]
    exact ⟨fun _ hx ↦ hx, fun _ _ _ _ h ↦ h, fun x hx ↦ ⟨x, hx, rfl⟩⟩
  have hT_cont : ContinuousOn (fun p : ℝ × ℝ ↦ T p.2 p.1) (Set.univ ×ˢ Γ) :=
    continuous_fst.neg.continuousOn
  have hγ_mem : ∀ n, γ n ∈ Γ := fun _ ↦ le_rfl
  have hγStar : γStar ∈ Γ := le_rfl
  have hγ_lim : Tendsto γ atTop (𝓝 γStar) := tendsto_const_nhds
  have hL_sum : Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1) := by
    simpa only [L, sub_self] using summable_zero
  have hiter : ∀ n : ℕ, relocatedIter T Q γ 1 n = (-1 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [relocatedIter_succ]
      change -(relocatedIter T Q γ 1 n) = (-1 : ℝ) ^ (n + 1)
      rw [ih, pow_succ]
      ring
  have hnot_res : ¬ Tendsto (fun n ↦ relocatedIter T Q γ 1 n - T (γ n) (relocatedIter T Q γ 1 n))
      atTop (𝓝 0) := by
    intro hres
    have heven : Tendsto
        (fun k ↦ relocatedIter T Q γ 1 (2 * k) - T (γ (2 * k)) (relocatedIter T Q γ 1 (2 * k)))
        atTop (𝓝 0) :=
      hres.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    have hconst : (fun k : ℕ ↦
        relocatedIter T Q γ 1 (2 * k) - T (γ (2 * k)) (relocatedIter T Q γ 1 (2 * k))) =
        fun _ ↦ 2 := by
      ext k
      dsimp only [T]
      rw [hiter (2 * k), pow_mul]
      norm_num
    rw [hconst] at heven
    have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds heven
    norm_num at h20
  have hnot_lim : ¬ ∃ xStar : ℝ, Tendsto (relocatedIter T Q γ 1) atTop (𝓝 xStar) := by
    rintro ⟨xStar, hxStar⟩
    have heven : Tendsto (fun k ↦ relocatedIter T Q γ 1 (2 * k)) atTop (𝓝 xStar) :=
      hxStar.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    have hodd : Tendsto (fun k ↦ relocatedIter T Q γ 1 (2 * k + 1)) atTop (𝓝 xStar) :=
      hxStar.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    have hce : (fun k : ℕ ↦ relocatedIter T Q γ 1 (2 * k)) = fun _ ↦ 1 := by
      ext k; rw [hiter (2 * k), pow_mul]; norm_num
    have hco : (fun k : ℕ ↦ relocatedIter T Q γ 1 (2 * k + 1)) = fun _ ↦ -1 := by
      ext k; rw [hiter (2 * k + 1), pow_add, pow_mul]; norm_num
    rw [hce] at heven
    rw [hco] at hodd
    have h1 : (1 : ℝ) = xStar := tendsto_nhds_unique tendsto_const_nhds heven
    have h2 : (-1 : ℝ) = xStar := tendsto_nhds_unique tendsto_const_nhds hodd
    linarith
  exact ⟨hT_lip, hT_not_avg, hfix, hQ, hT_cont, hγ_mem, hγStar, hγ_lim, hL_sum, hiter,
    hnot_res, hnot_lim⟩

end Witnesses

end PaperLib.MonotoneOperator
