module

public import PaperLib.Analysis.Variational.Constrained.MonotonicityTrick
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Analysis.Variational.Constrained.SecondOrderMinimax
import PaperLib.Analysis.Variational.Constrained.Transport
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bounded Palais–Smale Sequences, Limit Theorem, and $\ell^2$ Witness on $S_\mu$

Applications of the quantitative second-order minimax principle (`SecondOrderMinimax`) and
Jeanjean's monotonicity trick (`MonotonicityTrick`) on the Hilbert constraint manifold
$S_\mu = \{u \in E \mid \|\iota u\|_H^2 = \mu\}$ induced by $\iota : E \to_L H$:

1. **Single-functional extraction**: given mountain-pass geometry and minimizing paths with
   bounded tops $\{\Phi \ge c - \varepsilon_n\} \subseteq \overline{B}(0, K)$, extraction of a
   bounded Palais–Smale sequence $\{u_n\} \subset S_\mu$ with $\zeta_n \to 0^+$ and
   $\tilde{m}_{\zeta_n}(u_n) \le 1$.
2. **Main constrained application theorems**: for Lebesgue-almost every $\rho \in I$, existence of
   bounded Palais–Smale sequences for $\Phi_\rho(u) = A(u) - \rho B(u)$ on $S_\mu$ with
   $\tilde{m}_{\zeta_n}(u_n) \le 1$ under $S_\mu$-restricted coercivity of $A$ or $B$ (including the
   continuous map/modulus-invariant variant and the infinite-dimensional specialization).
3. **Limit theorem**: passage to the limit along a convergent constrained Palais–Smale sequence
   with approximate Morse index $\le 1$, obtaining the Euler–Lagrange equation and Morse index
   bounds $m(u) \le 1$ and $m_f(u) \le 2$.
4. **Infinite-dimensional $\ell^2(\mathbb{N})$ witness**: concrete non-degenerate quadratic family
   establishing joint satisfiability of all hypotheses on $\ell^2(\mathbb{N})$.

## Main declarations

- `ConstrainedVariational.exists_bounded_palaisSmale_approxMorseIndex_of_boundedTop`
- `ConstrainedVariational.ae_exists_bounded_palaisSmale_approxMorseIndex_of_map`
- `ConstrainedVariational.ae_exists_bounded_palaisSmale_approxMorseIndex`
- `ConstrainedVariational.ae_exists_bounded_palaisSmale_approxMorseIndex_of_not_finiteDimensional`
- `ConstrainedVariational.tendsto_lagrange_and_morseIndex_of_tendsto_palaisSmale`
- `ConstrainedVariational.exists_infinite_dim_application_witness_setup`
- `ConstrainedVariational.exists_infinite_dim_palaisSmale_morse_witness`
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Topology

namespace ConstrainedVariational

/-! ### Single-functional Palais–Smale extraction -/

section SingleFunctionalExtension

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single-functional Palais–Smale extraction on $S_\mu$: if a $C^2$ functional $\Phi$ with
$\alpha$-Hölder first and second Fréchet derivatives on bounded balls ($\alpha \in (0, 1]$) has
mountain-pass geometry $\max\{\Phi(w_1), \Phi(w_2)\} < c(\Phi)$ and admits paths
$\gamma_n \in \Gamma$ and radii $\varepsilon_n > 0$ with $\varepsilon_n \to 0$ whose values
satisfy $\Phi(\gamma_n(t)) \le c(\Phi) + \varepsilon_n$ and
$\Phi(\gamma_n(t)) \ge c(\Phi) - \varepsilon_n \implies \|\gamma_n(t)\| \le K$, then there exist
sequences $u_n \in S_\mu$ (each lying on some $\gamma_m$) and $\zeta_n > 0$ with
$\zeta_n \to 0$, $\Phi(u_n) \to c(\Phi)$, $\|\Phi'|_{S_\mu}(u_n)\| \to 0$, $\{u_n\}$ bounded,
and $\tilde{m}_{\zeta_n}(u_n) \le 1$. -/
theorem exists_bounded_palaisSmale_approxMorseIndex_of_boundedTop
    (ι : E →L[ℝ] H) (hι_inj : Function.Injective ι) (hι_norm : ‖ι‖ ≤ 1)
    {μ α K : ℝ} (hμ : 0 < μ) (hα : α ∈ Set.Ioc 0 1) (hK : 0 < K)
    {Φ : E → ℝ} (hΦ_c2 : ContDiff ℝ 2 Φ) (hΦ_hol : IsHolderGradHessBounded Φ α)
    {w₁ w₂ : E} (hmp : max (Φ w₁) (Φ w₂) < mountainPassLevel ι μ Φ w₁ w₂)
    {ε : ℕ → ℝ} {γ : ℕ → C(Set.Icc (0 : ℝ) 1, E)}
    (hγ : ∀ n, γ n ∈ mountainPassPaths ι μ w₁ w₂)
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Filter.Tendsto ε Filter.atTop (𝓝 0))
    (htop_bdd : ∀ n t, mountainPassLevel ι μ Φ w₁ w₂ - ε n ≤ Φ (γ n t) → ‖γ n t‖ ≤ K)
    (htop_le : ∀ n t, Φ (γ n t) ≤ mountainPassLevel ι μ Φ w₁ w₂ + ε n) :
    ∃ (u : ℕ → E) (ζ : ℕ → ℝ),
      (∀ n, u n ∈ constraintManifold ι μ) ∧
      (∀ n, ∃ m t, u n = γ m t) ∧
      (∀ n, 0 < ζ n) ∧
      Filter.Tendsto ζ Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun n ↦ Φ (u n)) Filter.atTop (𝓝 (mountainPassLevel ι μ Φ w₁ w₂)) ∧
      Filter.Tendsto (fun n ↦ constrainedFDerivNorm ι Φ (u n)) Filter.atTop (𝓝 0) ∧
      Bornology.IsBounded (Set.range u) ∧
      (∀ n, approxMorseIndex ι Φ (u n) (ζ n) ≤ 1) := by
  let c : ℝ := mountainPassLevel ι μ Φ w₁ w₂
  let F : Set (Set E) := {A | ∃ γ₀ ∈ mountainPassPaths ι μ w₁ w₂, Set.range γ₀ = A}
  let α₁ : ℝ := α / (2 * (α + 2))
  have hα₁ : α₁ ∈ Set.Ioc 0 (α / (2 * (α + 2))) :=
    ⟨div_pos hα.1 (by linarith [hα.1]), le_rfl⟩
  have hR : 1 < K + 2 := by linarith
  have hF : HomotopyStableFamily ι μ 1 {w₁, w₂} F :=
    mountainPassPaths_homotopyStableFamily ι μ w₁ w₂
  have hA_ne : ∀ A ∈ F, A.Nonempty := by
    rintro A ⟨γ₀, _, rfl⟩
    exact ⟨γ₀ ⟨0, by norm_num⟩, ⟨⟨0, by norm_num⟩, rfl⟩⟩
  have hBdd : BddBelow ((fun A ↦ sSup (Φ '' A)) '' F) := by
    obtain ⟨m, hm⟩ := bddBelow_mountainPass_sup ι μ w₁ w₂ hΦ_c2.continuous.continuousOn
    refine ⟨m, ?_⟩
    rintro y ⟨A, ⟨γ₀, hγ₀, rfl⟩, rfl⟩
    have himg : Φ '' Set.range γ₀ = Set.range (Φ ∘ γ₀) := by ext z; simp [Function.comp_def]
    dsimp only; rw [himg]
    exact hm ⟨γ₀, hγ₀, rfl⟩
  have hc : c = sInf ((fun A ↦ sSup (Φ '' A)) '' F) := by
    rw [show c = mountainPassLevel ι μ Φ w₁ w₂ from rfl,
      mountainPassLevel_eq_homotopyStable_inf ι μ Φ w₁ w₂]
    congr 1; ext m; simp [F, eq_comm]
  have hB_lt : ∀ b ∈ ({w₁, w₂} : Set E), Φ b < c := by
    rintro b (rfl | rfl)
    exacts [(le_max_left _ _).trans_lt hmp, (le_max_right _ _).trans_lt hmp]
  obtain ⟨ε₀, hε₀_pos, hM_spec⟩ := exists_nearCritical_approxMorseIndex_le ι hι_inj hι_norm
    hR hμ hα hα₁ hΦ_c2 hΦ_hol hF hA_ne hBdd hc hB_lt
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hε_lim.eventually (Iio_mem_nhds hε₀_pos))
  have hex : ∀ n : ℕ, ∃ u ∈ Set.range (γ (n + N₀)) ∩ constraintManifold ι μ,
      c - ε (n + N₀) ≤ Φ u ∧ Φ u ≤ c + ε (n + N₀) ∧
      constrainedFDerivNorm ι Φ u ≤ 3 * (ε (n + N₀)) ^ α₁ ∧
      approxMorseIndex ι Φ u ((ε (n + N₀)) ^ α₁) ≤ 1 := by
    intro n
    have hε_in : ε (n + N₀) ∈ Set.Ioo 0 ε₀ :=
      ⟨hε_pos (n + N₀), hN₀ (n + N₀) (Nat.le_add_left N₀ n)⟩
    have hA_in : Set.range (γ (n + N₀)) ∈ F := ⟨γ (n + N₀), hγ (n + N₀), rfl⟩
    have hA_le : ∀ u ∈ Set.range (γ (n + N₀)), Φ u ≤ c + ε (n + N₀) := by
      rintro u ⟨t, rfl⟩; exact htop_le (n + N₀) t
    have hA_ball : {u ∈ Set.range (γ (n + N₀)) | c - ε (n + N₀) ≤ Φ u} ⊆
        Metric.ball (0 : E) (K + 2 - 1) := by
      rintro u ⟨⟨t, rfl⟩, hge⟩
      rw [Metric.mem_ball, dist_zero_right]
      linarith [htop_bdd (n + N₀) t hge]
    simpa only [Nat.cast_one] using hM_spec (ε (n + N₀)) hε_in (Set.range (γ (n + N₀)))
      hA_in hA_le hA_ball
  choose u hu_mem hu_ge hu_le hu_grad hu_morse using hex
  let ζ : ℕ → ℝ := fun n ↦ (ε (n + N₀)) ^ α₁
  have hζ_pos : ∀ n, 0 < ζ n := fun n ↦ Real.rpow_pos_of_pos (hε_pos (n + N₀)) α₁
  have hε_shift : Filter.Tendsto (fun n ↦ ε (n + N₀)) Filter.atTop (𝓝 0) :=
    hε_lim.comp (tendsto_add_atTop_nat N₀)
  have hζ_lim : Filter.Tendsto ζ Filter.atTop (𝓝 0) := by
    have hrpow : Filter.Tendsto (fun x : ℝ ↦ x ^ α₁) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ α₁)) :=
      (Real.continuous_rpow_const hα₁.1.le).continuousAt.tendsto
    rw [Real.zero_rpow hα₁.1.ne'] at hrpow
    exact hrpow.comp hε_shift
  have hΦ_lim : Filter.Tendsto (fun n ↦ Φ (u n)) Filter.atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n ↦ c - ε (n + N₀)) (h := fun n ↦ c + ε (n + N₀)) ?_ ?_ hu_ge hu_le
    · simpa using tendsto_const_nhds.sub hε_shift
    · simpa using tendsto_const_nhds.add hε_shift
  have hgrad_lim : Filter.Tendsto (fun n ↦ constrainedFDerivNorm ι Φ (u n)) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ norm_nonneg _) hu_grad (by simpa using hζ_lim.const_mul (3 : ℝ))
  have hu_bdd : Bornology.IsBounded (Set.range u) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨K, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨t, ht⟩ := (hu_mem n).1
    rw [← ht]
    exact htop_bdd (n + N₀) t (by rw [ht]; exact hu_ge n)
  exact ⟨u, ζ, fun n ↦ (hu_mem n).2,
    fun n ↦ by obtain ⟨t, ht⟩ := (hu_mem n).1; exact ⟨n + N₀, t, ht.symm⟩,
    hζ_pos, hζ_lim, hΦ_lim, hgrad_lim, hu_bdd, hu_morse⟩

end SingleFunctionalExtension

/-! ### Main constrained minimax application theorems -/

section MainApplication

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Main constrained mountain-pass application theorem with continuous map/modulus invariance:
given real Hilbert spaces $E, H$ with $\mathrm{rank}_{\mathbb{R}}(E) \ge 2$, an injective
continuous linear map $\iota : E \to_L H$ with $\|\iota\| \le 1$, $\mu > 0$, $\alpha \in (0, 1]$,
an interval $I \subseteq \mathbb{R}$, continuous functionals $A, B : E \to \mathbb{R}$ with
$B \ge 0$ and either $A$ or $B$ coercive restricted to $S_\mu$, $C^2$ regularity and bounded-ball
$\alpha$-Hölder first and second derivatives for $\Phi_\rho(u) = A(u) - \rho B(u)$ ($\rho \in I$),
mountain-pass geometry $c_\rho > \max\{\Phi_\rho(w_1), \Phi_\rho(w_2)\}$ with $w_1, w_2 \in S_\mu$,
and a continuous map `absMap` preserving $S_\mu$, fixing $w_1, w_2$, and preserving $A, B$ on
$S_\mu$, for Lebesgue-almost every $\rho \in I$ there exist a bounded Palais–Smale sequence
$\{u_n\} \subset S_\mu \cap \mathrm{range}(\mathrm{absMap})$ at level $c_\rho$ and radii
$\zeta_n \to 0^+$ with $\tilde{m}_{\zeta_n}(u_n) \le 1$. -/
theorem ae_exists_bounded_palaisSmale_approxMorseIndex_of_map
    (ι : E →L[ℝ] H) (hι_inj : Function.Injective ι) (hι_norm : ‖ι‖ ≤ 1)
    (hdim : (2 : Cardinal) ≤ Module.rank ℝ E)
    {μ α : ℝ} (hμ : 0 < μ) (hα : α ∈ Set.Ioc 0 1)
    {I : Set ℝ} (hI : I.OrdConnected)
    {A B : E → ℝ} (hA_cont : Continuous A) (hB_cont : Continuous B)
    (hB_nonneg : ∀ u, 0 ≤ B u)
    (hcoer :
      Filter.Tendsto A (Filter.comap norm Filter.atTop ⊓ Filter.principal (constraintManifold ι μ))
        Filter.atTop ∨
      Filter.Tendsto B (Filter.comap norm Filter.atTop ⊓ Filter.principal (constraintManifold ι μ))
        Filter.atTop)
    (hΦ_c2 : ∀ ρ ∈ I, ContDiff ℝ 2 (fun u ↦ A u - ρ * B u))
    (hΦ_hol : ∀ ρ ∈ I, IsHolderGradHessBounded (fun u ↦ A u - ρ * B u) α)
    {w₁ w₂ : E} (hw₁ : w₁ ∈ constraintManifold ι μ) (hw₂ : w₂ ∈ constraintManifold ι μ)
    (hmp : ∀ ρ ∈ I, max (A w₁ - ρ * B w₁) (A w₂ - ρ * B w₂) <
      mountainPassLevel ι μ (fun u ↦ A u - ρ * B u) w₁ w₂)
    {absMap : E → E} (habs_cont : Continuous absMap)
    (habs_mem : ∀ u ∈ constraintManifold ι μ, absMap u ∈ constraintManifold ι μ)
    (habs_w₁ : absMap w₁ = w₁) (habs_w₂ : absMap w₂ = w₂)
    (habs_eq : ∀ u ∈ constraintManifold ι μ, A (absMap u) = A u ∧ B (absMap u) = B u) :
    ∀ᵐ ρ ∂(MeasureTheory.volume.restrict I),
      ∃ (u : ℕ → E) (ζ : ℕ → ℝ),
        (∀ n, u n ∈ constraintManifold ι μ) ∧
        (∀ n, u n ∈ Set.range absMap) ∧
        (∀ n, 0 < ζ n) ∧
        Filter.Tendsto ζ Filter.atTop (𝓝 0) ∧
        Filter.Tendsto (fun n ↦ A (u n) - ρ * B (u n)) Filter.atTop
          (𝓝 (mountainPassLevel ι μ (fun u ↦ A u - ρ * B u) w₁ w₂)) ∧
        Filter.Tendsto (fun n ↦ constrainedFDerivNorm ι (fun u ↦ A u - ρ * B u) (u n))
          Filter.atTop (𝓝 0) ∧
        Bornology.IsBounded (Set.range u) ∧
        (∀ n, approxMorseIndex ι (fun u ↦ A u - ρ * B u) (u n) (ζ n) ≤ 1) := by
  have hΓ : (mountainPassPaths ι μ w₁ w₂).Nonempty :=
    nonempty_mountainPassPaths hdim hι_inj hμ hw₁ hw₂
  filter_upwards [ae_differentiableAt_mountainPassLevel ι μ w₁ w₂ hA_cont hB_cont hB_nonneg hΓ hI]
    with ρ ⟨hρ_int, hρ_diff⟩
  have hρ_I : ρ ∈ I := interior_subset hρ_int
  obtain ⟨_, K, hK_pos, ρ_seq, γ, _, _, _, hγ_mem, hγ_range, hε_pos, hε_lim, htop_bdd, htop_le⟩ :=
    exists_boundedTop_mountainPassPaths_of_map hA_cont hB_cont hB_nonneg hcoer hΓ
      hρ_int hρ_diff absMap habs_cont habs_mem habs_w₁ habs_w₂ habs_eq
  obtain ⟨u, ζ, hu_mem, hu_path, hζ_pos, hζ_lim, hΦ_lim, hgrad_lim, hu_bdd, hu_morse⟩ :=
    exists_bounded_palaisSmale_approxMorseIndex_of_boundedTop ι hι_inj hι_norm hμ hα hK_pos
      (hΦ_c2 ρ hρ_I) (hΦ_hol ρ hρ_I) (hmp ρ hρ_I)
      hγ_mem hε_pos hε_lim htop_bdd htop_le
  refine ⟨u, ζ, hu_mem, fun n ↦ ?_, hζ_pos, hζ_lim, hΦ_lim, hgrad_lim, hu_bdd, hu_morse⟩
  obtain ⟨m, t, hmt⟩ := hu_path n
  rw [hmt]
  exact hγ_range m t

/-- Main constrained mountain-pass application theorem on $S_\mu$: under
$\mathrm{rank}_{\mathbb{R}}(E) \ge 2$, $B \ge 0$, $S_\mu$-restricted coercivity of $A$ or $B$,
$C^2$ and bounded-ball $\alpha$-Hölder regularity ($\alpha \in (0, 1]$), and mountain-pass
geometry for $\Phi_\rho = A - \rho B$ ($\rho \in I$), for Lebesgue-almost every $\rho \in I$ there
exist a bounded Palais–Smale sequence $\{u_n\} \subset S_\mu$ at level $c_\rho$ and radii
$\zeta_n \to 0^+$ with $\tilde{m}_{\zeta_n}(u_n) \le 1$. -/
theorem ae_exists_bounded_palaisSmale_approxMorseIndex
    (ι : E →L[ℝ] H) (hι_inj : Function.Injective ι) (hι_norm : ‖ι‖ ≤ 1)
    (hdim : (2 : Cardinal) ≤ Module.rank ℝ E)
    {μ α : ℝ} (hμ : 0 < μ) (hα : α ∈ Set.Ioc 0 1)
    {I : Set ℝ} (hI : I.OrdConnected)
    {A B : E → ℝ} (hA_cont : Continuous A) (hB_cont : Continuous B)
    (hB_nonneg : ∀ u, 0 ≤ B u)
    (hcoer :
      Filter.Tendsto A (Filter.comap norm Filter.atTop ⊓ Filter.principal (constraintManifold ι μ))
        Filter.atTop ∨
      Filter.Tendsto B (Filter.comap norm Filter.atTop ⊓ Filter.principal (constraintManifold ι μ))
        Filter.atTop)
    (hΦ_c2 : ∀ ρ ∈ I, ContDiff ℝ 2 (fun u ↦ A u - ρ * B u))
    (hΦ_hol : ∀ ρ ∈ I, IsHolderGradHessBounded (fun u ↦ A u - ρ * B u) α)
    {w₁ w₂ : E} (hw₁ : w₁ ∈ constraintManifold ι μ) (hw₂ : w₂ ∈ constraintManifold ι μ)
    (hmp : ∀ ρ ∈ I, max (A w₁ - ρ * B w₁) (A w₂ - ρ * B w₂) <
      mountainPassLevel ι μ (fun u ↦ A u - ρ * B u) w₁ w₂) :
    ∀ᵐ ρ ∂(MeasureTheory.volume.restrict I),
      ∃ (u : ℕ → E) (ζ : ℕ → ℝ),
        (∀ n, u n ∈ constraintManifold ι μ) ∧
        (∀ n, 0 < ζ n) ∧
        Filter.Tendsto ζ Filter.atTop (𝓝 0) ∧
        Filter.Tendsto (fun n ↦ A (u n) - ρ * B (u n)) Filter.atTop
          (𝓝 (mountainPassLevel ι μ (fun u ↦ A u - ρ * B u) w₁ w₂)) ∧
        Filter.Tendsto (fun n ↦ constrainedFDerivNorm ι (fun u ↦ A u - ρ * B u) (u n))
          Filter.atTop (𝓝 0) ∧
        Bornology.IsBounded (Set.range u) ∧
        (∀ n, approxMorseIndex ι (fun u ↦ A u - ρ * B u) (u n) (ζ n) ≤ 1) := by
  filter_upwards [ae_exists_bounded_palaisSmale_approxMorseIndex_of_map ι hι_inj hι_norm hdim hμ
    hα hI hA_cont hB_cont hB_nonneg hcoer hΦ_c2 hΦ_hol hw₁ hw₂ hmp (absMap := id) continuous_id
    (fun _ hu ↦ hu) rfl rfl (fun _ _ ↦ ⟨rfl, rfl⟩)] with ρ hρ
  obtain ⟨u, ζ, hmem, -, hζ_pos, hζ_lim, hΦ_lim, hgrad_lim, hbdd, hmorse⟩ := hρ
  exact ⟨u, ζ, hmem, hζ_pos, hζ_lim, hΦ_lim, hgrad_lim, hbdd, hmorse⟩

/-- Specialization of `ConstrainedVariational.ae_exists_bounded_palaisSmale_approxMorseIndex` when
$E$ is an infinite-dimensional real Hilbert space (`¬ FiniteDimensional ℝ E`). -/
theorem ae_exists_bounded_palaisSmale_approxMorseIndex_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional ℝ E)
    (ι : E →L[ℝ] H) (hι_inj : Function.Injective ι) (hι_norm : ‖ι‖ ≤ 1)
    {μ α : ℝ} (hμ : 0 < μ) (hα : α ∈ Set.Ioc 0 1)
    {I : Set ℝ} (hI : I.OrdConnected)
    {A B : E → ℝ} (hA_cont : Continuous A) (hB_cont : Continuous B)
    (hB_nonneg : ∀ u, 0 ≤ B u)
    (hcoer :
      Filter.Tendsto A (Filter.comap norm Filter.atTop ⊓ Filter.principal (constraintManifold ι μ))
        Filter.atTop ∨
      Filter.Tendsto B (Filter.comap norm Filter.atTop ⊓ Filter.principal (constraintManifold ι μ))
        Filter.atTop)
    (hΦ_c2 : ∀ ρ ∈ I, ContDiff ℝ 2 (fun u ↦ A u - ρ * B u))
    (hΦ_hol : ∀ ρ ∈ I, IsHolderGradHessBounded (fun u ↦ A u - ρ * B u) α)
    {w₁ w₂ : E} (hw₁ : w₁ ∈ constraintManifold ι μ) (hw₂ : w₂ ∈ constraintManifold ι μ)
    (hmp : ∀ ρ ∈ I, max (A w₁ - ρ * B w₁) (A w₂ - ρ * B w₂) <
      mountainPassLevel ι μ (fun u ↦ A u - ρ * B u) w₁ w₂) :
    ∀ᵐ ρ ∂(MeasureTheory.volume.restrict I),
      ∃ (u : ℕ → E) (ζ : ℕ → ℝ),
        (∀ n, u n ∈ constraintManifold ι μ) ∧
        (∀ n, 0 < ζ n) ∧
        Filter.Tendsto ζ Filter.atTop (𝓝 0) ∧
        Filter.Tendsto (fun n ↦ A (u n) - ρ * B (u n)) Filter.atTop
          (𝓝 (mountainPassLevel ι μ (fun u ↦ A u - ρ * B u) w₁ w₂)) ∧
        Filter.Tendsto (fun n ↦ constrainedFDerivNorm ι (fun u ↦ A u - ρ * B u) (u n))
          Filter.atTop (𝓝 0) ∧
        Bornology.IsBounded (Set.range u) ∧
        (∀ n, approxMorseIndex ι (fun u ↦ A u - ρ * B u) (u n) (ζ n) ≤ 1) := by
  have hdim : (2 : Cardinal) ≤ Module.rank ℝ E := by
    by_contra hlt
    push Not at hlt
    have hfin : Module.rank ℝ E < Cardinal.aleph0 := lt_trans hlt (by simp)
    exact hinf (Module.rank_lt_aleph0_iff.mp hfin)
  exact ae_exists_bounded_palaisSmale_approxMorseIndex ι hι_inj hι_norm hdim hμ hα hI hA_cont
    hB_cont hB_nonneg hcoer hΦ_c2 hΦ_hol hw₁ hw₂ hmp

end MainApplication

/-! ### Limit theorem for convergent constrained Palais–Smale sequences -/

section LimitHelpers

private lemma continuousAt_covariantHessian
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ)
    {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ) {u : E} (hu : u ∈ constraintManifold ι μ) :
    ContinuousAt (covariantHessian ι Φ) u := by
  have h1 : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv two_ne_zero
  have h2 : Continuous (fderiv ℝ (fderiv ℝ Φ)) :=
    (hΦ.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero
  have hnum : Continuous (fun x : E ↦ fderiv ℝ Φ x x) := h1.clm_apply continuous_id
  have hden : Continuous (fun x : E ↦ ‖ι x‖ ^ 2) := ι.continuous.norm.pow 2
  have hden_ne : ‖ι u‖ ^ 2 ≠ 0 := by rw [(mem_constraintManifold_iff ι μ u).mp hu]; exact hμ.ne'
  have hquot : ContinuousAt (fun x : E ↦ fderiv ℝ Φ x x / ‖ι x‖ ^ 2) u :=
    hnum.continuousAt.div hden.continuousAt hden_ne
  have hfun : covariantHessian ι Φ =
      fun x ↦ fderiv ℝ (fderiv ℝ Φ) x - (fderiv ℝ Φ x x / ‖ι x‖ ^ 2) • pulledBackInner ι :=
    funext (covariantHessian_def ι Φ)
  rw [hfun]
  exact h2.continuousAt.sub (hquot.smul continuousAt_const)

private lemma clm₂_apply_le_of_bounds {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} {x y : E} {M a b r : ℝ}
    (hM : ‖B‖ ≤ M) (ha : 0 ≤ a) (hr : 0 ≤ r) (hx : ‖x‖ ≤ a * r) (hy : ‖y‖ ≤ b * r) :
    B x y ≤ M * a * b * r ^ 2 := by
  calc B x y ≤ ‖B x y‖ := le_abs_self _
    _ ≤ ‖B‖ * ‖x‖ * ‖y‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ ≤ M * (a * r) * (b * r) :=
        mul_le_mul (mul_le_mul hM hx (norm_nonneg _) ((norm_nonneg B).trans hM)) hy
          (norm_nonneg _) (mul_nonneg ((norm_nonneg B).trans hM) (mul_nonneg ha hr))
    _ = M * a * b * r ^ 2 := by ring

end LimitHelpers

section LimitTheorem

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma morseIndex_le_one_of_tendsto_palaisSmale
    {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι) {μ : ℝ} (hμ : 0 < μ)
    {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ) {u_seq : ℕ → E}
    (hu_mem : ∀ n, u_seq n ∈ constraintManifold ι μ) {u : E} (hu : u ∈ constraintManifold ι μ)
    (hu_tendsto : Filter.Tendsto u_seq Filter.atTop (𝓝 u))
    {ζ : ℕ → ℝ} (hζ_tendsto : Filter.Tendsto ζ Filter.atTop (𝓝 0))
    (hmorse : ∀ n, approxMorseIndex ι Φ (u_seq n) (ζ n) ≤ 1) :
    morseIndex ι Φ u ≤ 1 := by
  by_contra hnot
  rw [← approxMorseIndex_zero, approxMorseIndex_le_iff] at hnot
  push Not at hnot
  obtain ⟨W₀, hW₀_fd, hW₀_le, hW₀_neg, hW₀_rank⟩ := hnot
  have hW₀_rank' : 1 < Module.finrank ℝ W₀ := by exact_mod_cast hW₀_rank
  have hW₀_nontriv : Nontrivial W₀ := Module.finrank_pos_iff.mp (lt_trans zero_lt_one hW₀_rank')
  have hsphere_ne : (Metric.sphere (0 : W₀) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  let q : W₀ → ℝ := fun w ↦ covariantHessian ι Φ u (w : E) (w : E)
  have hq_cont : Continuous q :=
    (covariantHessian ι Φ u).isBoundedBilinearMap.continuous.comp
      (continuous_subtype_val.prodMk continuous_subtype_val)
  obtain ⟨w_star, hw_star_mem, hw_star_max⟩ :=
    (isCompact_sphere (0 : W₀) 1).exists_isMaxOn hsphere_ne hq_cont.continuousOn
  have hw_star_ne : (w_star : E) ≠ 0 := by
    intro h0
    have h1 : ‖w_star‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw_star_mem
    change ‖(w_star : E)‖ = 1 at h1
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hq_neg : q w_star < 0 := by simpa [q] using hW₀_neg (w_star : E) w_star.2 hw_star_ne
  let β₀ : ℝ := -q w_star / 2
  have hβ₀_pos : 0 < β₀ := by simp only [β₀]; linarith
  have hW₀_unif : ∀ w ∈ W₀, w ≠ 0 → covariantHessian ι Φ u w w < -β₀ * ‖w‖ ^ 2 := by
    intro w hw hw0
    let c : ℝ := ‖w‖⁻¹
    let w' : W₀ := c • ⟨w, hw⟩
    have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hw'_mem : w' ∈ Metric.sphere (0 : W₀) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]; change ‖c • w‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hq_le : q w' ≤ q w_star := hw_star_max hw'_mem
    have hq_scale : q w' = c ^ 2 * covariantHessian ι Φ u w w := by
      simp only [q, w', Submodule.coe_smul, smul_eq_mul, map_smul, smul_apply]; ring
    have hmul_le : covariantHessian ι Φ u w w ≤ q w_star * ‖w‖ ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_right (hq_scale ▸ hq_le) (sq_nonneg ‖w‖)
      have hcw : c ^ 2 * ‖w‖ ^ 2 = 1 := by simp only [c]; field_simp [hnorm_pos.ne']
      rwa [mul_right_comm (c ^ 2) _ (‖w‖ ^ 2), hcw, one_mul] at h2
    exact hmul_le.trans_lt (mul_lt_mul_of_pos_right (by simp only [β₀]; linarith)
      (sq_pos_of_pos hnorm_pos))
  have hu_ne_neg : u ≠ -u := by
    intro h0
    have hu0 : u = 0 := (smul_eq_zero_iff_right (two_ne_zero (α := ℝ))).mp (by
      calc (2 : ℝ) • u = u + u := two_smul ℝ u
        _ = u + (-u) := by nth_rw 2 [h0]
        _ = 0 := add_neg_cancel u)
    exact ne_zero_of_mem_constraintManifold hμ hu hu0
  have hev_ne_neg : ∀ᶠ n in Filter.atTop, u_seq n ≠ -u :=
    hu_tendsto.eventually (isClosed_singleton.isOpen_compl.mem_nhds hu_ne_neg)
  have hT_tendsto : Filter.Tendsto (fun n ↦ radialParallelTransport ι μ u (u_seq n))
      Filter.atTop (𝓝 (ContinuousLinearMap.id ℝ E)) := by
    rw [← radialParallelTransport_self hμ hu]
    exact ((continuousOn_radialParallelTransport hι_inj hμ hu).continuousWithinAt
      ⟨hu, hu_ne_neg⟩).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hu_tendsto (hev_ne_neg.mono fun n hn ↦ ⟨hu_mem n, hn⟩))
  have hD2_tendsto : Filter.Tendsto (fun n ↦ covariantHessian ι Φ (u_seq n))
      Filter.atTop (𝓝 (covariantHessian ι Φ u)) :=
    (continuousAt_covariantHessian hμ hΦ hu).tendsto.comp hu_tendsto
  let M₀ : ℝ := ‖covariantHessian ι Φ u‖ + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hev_D2_bdd : ∀ᶠ n in Filter.atTop, ‖covariantHessian ι Φ (u_seq n)‖ ≤ M₀ := by
    filter_upwards [hD2_tendsto.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
    rw [dist_eq_norm] at hn
    exact (norm_add_le (covariantHessian ι Φ u) _).trans_eq' (by rw [add_sub_cancel]) |>.trans
      (by linarith)
  have hev_D2_diff : ∀ᶠ n in Filter.atTop,
      ‖covariantHessian ι Φ (u_seq n) - covariantHessian ι Φ u‖ ≤ β₀ / 4 := by
    have hball : Metric.closedBall (covariantHessian ι Φ u) (β₀ / 4) ∈
        𝓝 (covariantHessian ι Φ u) := Metric.closedBall_mem_nhds _ (by positivity)
    filter_upwards [hD2_tendsto.eventually hball] with n hn
    simpa [Metric.mem_closedBall, dist_eq_norm] using hn
  have hev_T_diff : ∀ᶠ n in Filter.atTop,
      ‖radialParallelTransport ι μ u (u_seq n) - ContinuousLinearMap.id ℝ E‖ ≤ β₀ / (8 * M₀) := by
    have hball : Metric.closedBall (ContinuousLinearMap.id ℝ E) (β₀ / (8 * M₀)) ∈
        𝓝 (ContinuousLinearMap.id ℝ E) := Metric.closedBall_mem_nhds _ (by positivity)
    filter_upwards [hT_tendsto.eventually hball] with n hn
    simpa [Metric.mem_closedBall, dist_eq_norm] using hn
  have hev_ζ : ∀ᶠ n in Filter.atTop, ζ n ≤ β₀ / 4 :=
    hζ_tendsto.eventually (ge_mem_nhds (by positivity))
  obtain ⟨n, hn_ne, hn_D2_bdd, hn_D2_diff, hn_T_diff, hn_ζ⟩ :=
    (hev_ne_neg.and (hev_D2_bdd.and (hev_D2_diff.and (hev_T_diff.and hev_ζ)))).exists
  let Wn : Submodule ℝ E := transportedSubspace ι μ u (u_seq n) W₀
  have hWn_fd : FiniteDimensional ℝ Wn :=
    Module.Finite.map W₀ (radialParallelTransport ι μ u (u_seq n)).toLinearMap
  have hWn_le : Wn ≤ tangentSubspace ι (u_seq n) :=
    transportedSubspace_le_tangentSubspace hι_inj hμ hu (hu_mem n) hn_ne hW₀_le
  have hWn_neg : ∀ w ∈ Wn, w ≠ 0 → covariantHessian ι Φ (u_seq n) w w < -ζ n * ‖w‖ ^ 2 := by
    intro w hw hw0
    obtain ⟨w₀, hw₀_mem, rfl⟩ := (mem_transportedSubspace_iff ι μ u (u_seq n) W₀ w).mp hw
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hw0 (by simp [h0])
    set Tn : E →L[ℝ] E := radialParallelTransport ι μ u (u_seq n)
    have hnorm_eq : ‖Tn w₀‖ = ‖w₀‖ :=
      norm_radialParallelTransport hμ hu (u_seq n) (hW₀_le hw₀_mem)
    have hTn_diff : ‖Tn w₀ - w₀‖ ≤ (β₀ / (8 * M₀)) * ‖w₀‖ :=
      (ContinuousLinearMap.le_opNorm (Tn - ContinuousLinearMap.id ℝ E) w₀).trans
        (mul_le_mul_of_nonneg_right hn_T_diff (norm_nonneg w₀))
    have hsplit : covariantHessian ι Φ (u_seq n) (Tn w₀) (Tn w₀) - covariantHessian ι Φ u w₀ w₀ =
        covariantHessian ι Φ (u_seq n) (Tn w₀ - w₀) (Tn w₀) +
          covariantHessian ι Φ (u_seq n) w₀ (Tn w₀ - w₀) +
          (covariantHessian ι Φ (u_seq n) - covariantHessian ι Φ u) w₀ w₀ := by
      simp only [map_sub, sub_apply]; ring
    have hterm1 : covariantHessian ι Φ (u_seq n) (Tn w₀ - w₀) (Tn w₀) ≤ (β₀ / 8) * ‖w₀‖ ^ 2 :=
      (clm₂_apply_le_of_bounds hn_D2_bdd (by positivity) (norm_nonneg w₀) hTn_diff
        (by rw [hnorm_eq, one_mul])).trans_eq (by field_simp [hM₀_pos.ne'])
    have hterm2 : covariantHessian ι Φ (u_seq n) w₀ (Tn w₀ - w₀) ≤ (β₀ / 8) * ‖w₀‖ ^ 2 :=
      (clm₂_apply_le_of_bounds hn_D2_bdd zero_le_one (norm_nonneg w₀) (by rw [one_mul])
        hTn_diff).trans_eq (by field_simp [hM₀_pos.ne'])
    have hterm3 : (covariantHessian ι Φ (u_seq n) - covariantHessian ι Φ u) w₀ w₀ ≤
        (β₀ / 4) * ‖w₀‖ ^ 2 :=
      (clm₂_apply_le_of_bounds hn_D2_diff zero_le_one (norm_nonneg w₀) (by rw [one_mul])
        (by rw [one_mul])).trans_eq (by ring)
    have hlt_u : covariantHessian ι Φ u w₀ w₀ < -β₀ * ‖w₀‖ ^ 2 := hW₀_unif w₀ hw₀_mem hw₀_ne
    have hw_sq_pos : 0 < ‖Tn w₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
    have hlt_un : covariantHessian ι Φ (u_seq n) (Tn w₀) (Tn w₀) < -(β₀ / 2) * ‖Tn w₀‖ ^ 2 := by
      rw [hnorm_eq]; linarith
    exact hlt_un.trans (mul_lt_mul_of_pos_right (by linarith) hw_sq_pos)
  have hWn_rank_le := finrank_le_one_of_approxMorseIndex_le_one (hmorse n) hWn_le hWn_neg
  have hWn_rank_eq := finrank_transportedSubspace hι_inj hμ hu (hu_mem n) hn_ne W₀
  change Module.finrank ℝ Wn = Module.finrank ℝ W₀ at hWn_rank_eq
  omega

/-- Limit theorem for constrained Palais–Smale sequences on $S_\mu$: if a sequence
$\{u_n\} \subset S_\mu$ converges in $E$ to $u \in S_\mu$ with $\|\Phi'|_{S_\mu}(u_n)\| \to 0$
and approximate Morse index $\tilde{m}_{\zeta_n}(u_n) \le 1$ along radii $\zeta_n \to 0$, then:
1. the Lagrange multipliers $\frac{1}{\mu}\Phi'(u_n) u_n$ converge to
   $\lambda \coloneqq \frac{1}{\mu}\Phi'(u) u$;
2. $u$ solves the constrained Euler–Lagrange equation $\Phi'(u) - \lambda \langle G u, \cdot
   \rangle_E = 0$;
3. $m(u) \le 1$ and $m_f(u) \le 2$. -/
theorem tendsto_lagrange_and_morseIndex_of_tendsto_palaisSmale
    {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι) {μ : ℝ} (hμ : 0 < μ)
    {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ) {u_seq : ℕ → E}
    (hu_mem : ∀ n, u_seq n ∈ constraintManifold ι μ) {u : E} (hu : u ∈ constraintManifold ι μ)
    (hu_tendsto : Filter.Tendsto u_seq Filter.atTop (𝓝 u))
    (hgrad : Filter.Tendsto (fun n ↦ constrainedFDerivNorm ι Φ (u_seq n)) Filter.atTop (𝓝 0))
    {ζ : ℕ → ℝ} (hζ_tendsto : Filter.Tendsto ζ Filter.atTop (𝓝 0))
    (hmorse : ∀ n, approxMorseIndex ι Φ (u_seq n) (ζ n) ≤ 1) :
    let lagrange : ℝ := (1 / μ) * fderiv ℝ Φ u u
    Filter.Tendsto (fun n ↦ (1 / μ) * fderiv ℝ Φ (u_seq n) (u_seq n)) Filter.atTop (𝓝 lagrange) ∧
      fderiv ℝ Φ u - lagrange • innerSL ℝ (riemannianOperator ι u) = 0 ∧
      morseIndex ι Φ u ≤ 1 ∧
      freeMorseIndex ι Φ u ≤ 2 := by
  let lagrange : ℝ := (1 / μ) * fderiv ℝ Φ u u
  have hf1_cont : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv two_ne_zero
  have hpair_cont : Continuous (fun x : E ↦ fderiv ℝ Φ x x) := hf1_cont.clm_apply continuous_id
  have hlag_tendsto : Filter.Tendsto (fun n ↦ (1 / μ) * fderiv ℝ Φ (u_seq n) (u_seq n))
      Filter.atTop (𝓝 lagrange) :=
    tendsto_const_nhds.mul (hpair_cont.continuousAt.tendsto.comp hu_tendsto)
  have hu_bdd : Bornology.IsBounded (Set.range u_seq) :=
    Metric.isBounded_range_of_tendsto u_seq hu_tendsto
  have hres_zero :
      Filter.Tendsto (fun n ↦ freeGradientResidual ι μ Φ (u_seq n)) Filter.atTop (𝓝 0) :=
    (tendsto_constrainedFDerivNorm_iff_tendsto_freeGradientResidual hμ Φ hu_bdd hu_mem).mp hgrad
  have hres_cont : Continuous (freeGradientResidual ι μ Φ) := by
    have hfun : freeGradientResidual ι μ Φ =
        fun x ↦ fderiv ℝ Φ x - (fderiv ℝ Φ x x / μ) • innerSL ℝ (riemannianOperator ι x) :=
      funext (freeGradientResidual_def ι μ Φ)
    rw [hfun]
    exact hf1_cont.sub ((hpair_cont.div_const μ).smul
      ((innerSL ℝ).continuous.comp (riemannianOperator ι).continuous))
  have hres_u : Filter.Tendsto (fun n ↦ freeGradientResidual ι μ Φ (u_seq n))
      Filter.atTop (𝓝 (freeGradientResidual ι μ Φ u)) :=
    hres_cont.continuousAt.tendsto.comp hu_tendsto
  have hEL : fderiv ℝ Φ u - lagrange • innerSL ℝ (riemannianOperator ι u) = 0 := by
    have hEL_eq := tendsto_nhds_unique hres_u hres_zero
    rw [freeGradientResidual_def] at hEL_eq
    simpa [lagrange, one_div_mul_eq_div] using hEL_eq
  have hmorse_le : morseIndex ι Φ u ≤ 1 :=
    morseIndex_le_one_of_tendsto_palaisSmale hι_inj hμ hΦ hu_mem hu hu_tendsto hζ_tendsto hmorse
  have hfree_le : freeMorseIndex ι Φ u ≤ 2 :=
    (freeMorseIndex_le_morseIndex_add_one ι Φ u).trans (add_le_add hmorse_le le_rfl)
  exact ⟨hlag_tendsto, hEL, hmorse_le, hfree_le⟩

end LimitTheorem

/-! ### Infinite-dimensional intended-domain witness on $\ell^2(\mathbb{N})$ -/

section InfiniteDimWitness

private lemma not_finiteDimensional_l2 : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfd
  let N : ℕ := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  let v : Fin (N + 1) → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ↦ lp.single 2 (i : ℕ) (1 : ℝ)
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [v, ↓reduceIte, lp.inner_single_left, lp.single_apply_self,
        real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_one, one_pow]
    · have hij' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      simp only [v, hij, ↓reduceIte]
      rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hij', inner_zero_right]
  have hle := horth.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

private lemma quadWitness_contDiff_and_holder (e₀ : lp (fun _ : ℕ ↦ ℝ) 2) (ρ : ℝ) :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let Φ : E → ℝ := fun u ↦ 2 * ‖u‖ ^ 2 - (1 + ρ / 2) * (⟪e₀, u⟫_ℝ) ^ 2
    ContDiff ℝ 2 Φ ∧ IsHolderGradHessBounded Φ 1 := by
  intro E Φ
  let L₀ : E →L[ℝ] ℝ := innerSL ℝ e₀
  let innerLin : E →L[ℝ] (E →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ innerSL ℝ x, map_add' := fun x y ↦ map_add (innerSL ℝ) x y,
        map_smul' := fun c x ↦ by ext w; simp }
      1 fun x ↦ by change ‖innerSL ℝ x‖ ≤ 1 * ‖x‖; rw [one_mul, innerSL_apply_norm]
  let T : E →L[ℝ] (E →L[ℝ] ℝ) := (4 : ℝ) • innerLin - (2 + ρ) • (L₀.smulRight L₀)
  have hT_apply : ∀ u v : E, T u v = 4 * ⟪u, v⟫_ℝ - (2 + ρ) * (⟪e₀, u⟫_ℝ * ⟪e₀, v⟫_ℝ) := by
    intro u v
    simp only [T, innerLin, L₀, sub_apply, smul_apply, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, innerSL_apply_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul]
  have hfderiv : ∀ u : E, HasFDerivAt Φ (T u) u := fun u ↦ by
    have hnorm : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u :=
      (hasFDerivAt_id u).norm_sq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    have hterm1 : HasFDerivAt (fun x : E ↦ 2 * ‖x‖ ^ 2) ((4 : ℝ) • innerSL ℝ u) u :=
      (hnorm.const_mul (2 : ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring)
    have hsq : HasFDerivAt (fun x : E ↦ (⟪e₀, x⟫_ℝ) ^ 2) ((2 * L₀ u) • L₀) u :=
      (L₀.hasFDerivAt.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [L₀])
    have hterm2 : HasFDerivAt (fun x : E ↦ (1 + ρ / 2) * (⟪e₀, x⟫_ℝ) ^ 2)
        ((2 + ρ) • ((L₀ u) • L₀)) u :=
      (hsq.const_mul (1 + ρ / 2)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [L₀]; ring)
    exact (hterm1.sub hterm2).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by rw [hT_apply u v]; simp [L₀, smul_eq_mul])
  have hfderiv_eq : fderiv ℝ Φ = T := funext fun u ↦ (hfderiv u).fderiv
  have hcont : ContDiff ℝ 2 Φ := by
    have hfd_cont : ContDiff ℝ 1 (fderiv ℝ Φ) := by rw [hfderiv_eq]; exact T.contDiff.of_le le_top
    exact contDiff_succ_iff_fderiv.mpr ⟨fun u ↦ (hfderiv u).differentiableAt, by simp, hfd_cont⟩
  have hhol_global : IsHolderGradHessGlobal Φ 1 := by
    rw [isHolderGradHessGlobal_def, isHolderGradHessOn_def]
    refine ⟨max ‖T‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u₁ _ u₂ _ ↦ ?_⟩
    have hf2 : ∀ u : E, fderiv ℝ (fderiv ℝ Φ) u = T := fun u ↦ by rw [hfderiv_eq]; exact T.fderiv
    constructor
    · rw [hfderiv_eq, ← map_sub, Real.rpow_one]
      exact (T.le_opNorm (u₁ - u₂)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · rw [hf2 u₁, hf2 u₂, sub_self, norm_zero, Real.rpow_one]
      exact mul_nonneg (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le (norm_nonneg _)
  exact ⟨hcont, hhol_global.toBounded⟩

/-- Infinite-dimensional intended-domain witness setup on $E = H = \ell^2(\mathbb{N}, \mathbb{R})$
with $\iota = \mathrm{id}$, $\mu = 1$, $I = (1, 2)$, $w_1 = e_0$, $w_2 = -e_0$,
$A(u) = 2\|u\|^2 - \langle e_0, u \rangle^2$, and $B(u) = \frac{1}{2}\langle e_0, u \rangle^2$,
verifying all hypotheses (including $S_1$-restricted coercivity of $A$) of
`ConstrainedVariational.ae_exists_bounded_palaisSmale_approxMorseIndex_of_not_finiteDimensional`. -/
theorem exists_infinite_dim_application_witness_setup :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let ι := ContinuousLinearMap.id ℝ E
    let μ : ℝ := 1
    ¬ FiniteDimensional ℝ E ∧
      Function.Injective ι ∧ ‖ι‖ ≤ 1 ∧ 0 < μ ∧
      ∃ (I : Set ℝ) (A B : E → ℝ) (w₁ w₂ : E),
        I.OrdConnected ∧ I ⊆ Set.Ioi 0 ∧ (interior I).Nonempty ∧
          Continuous A ∧ Continuous B ∧ (∀ u, 0 ≤ B u) ∧
          Filter.Tendsto A
            (Filter.comap norm Filter.atTop ⊓ Filter.principal (constraintManifold ι μ))
            Filter.atTop ∧
          w₁ ∈ constraintManifold ι μ ∧ w₂ ∈ constraintManifold ι μ ∧
          (∀ ρ, ContDiff ℝ 2 (fun u ↦ A u - ρ * B u)) ∧
          (∀ ρ, IsHolderGradHessBounded (fun u ↦ A u - ρ * B u) 1) ∧
          (∀ ρ ∈ I,
            max (A w₁ - ρ * B w₁) (A w₂ - ρ * B w₂) <
              mountainPassLevel ι μ (fun u ↦ A u - ρ * B u) w₁ w₂) := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let ι := ContinuousLinearMap.id ℝ E
  let μ : ℝ := 1
  have hinf : ¬ FiniteDimensional ℝ E := not_finiteDimensional_l2
  have hinj : Function.Injective ι := Function.injective_id
  have hnorm_id : ‖ι‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hμ_pos : 0 < μ := zero_lt_one
  let e₀ : E := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by dsimp only [e₀]; rw [lp.norm_single (by norm_num), norm_one]
  have he₀_sq : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  let I : Set ℝ := Set.Ioo (1 : ℝ) 2
  let A : E → ℝ := fun u ↦ 2 * ‖u‖ ^ 2 - (⟪e₀, u⟫_ℝ) ^ 2
  let B : E → ℝ := fun u ↦ (1 / 2 : ℝ) * (⟪e₀, u⟫_ℝ) ^ 2
  let w₁ : E := e₀
  let w₂ : E := -e₀
  have hI_ord : I.OrdConnected := Set.ordConnected_Ioo
  have hI_pos : I ⊆ Set.Ioi 0 := fun _ hx ↦ lt_trans zero_lt_one hx.1
  have hI_int : (interior I).Nonempty := ⟨3 / 2, by rw [interior_Ioo]; norm_num⟩
  have hA_cont : Continuous A :=
    (continuous_const.mul (continuous_norm.pow 2)).sub
      ((continuous_const.inner continuous_id).pow 2)
  have hB_cont : Continuous B := continuous_const.mul ((continuous_const.inner continuous_id).pow 2)
  have hB_nn : ∀ u : E, 0 ≤ B u := fun u ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  have hA_coer :
      Filter.Tendsto A
        (Filter.comap norm Filter.atTop ⊓ Filter.principal (constraintManifold ι μ))
        Filter.atTop := by
    rw [tendsto_norm_atTop_inf_principal_iff_sublevel_bounded]
    intro M
    refine ⟨Real.sqrt (max M 0) + 1, by positivity, fun u _ hu ↦ ?_⟩
    have h1 : |⟪e₀, u⟫_ℝ| ≤ ‖u‖ := by simpa [he₀_norm] using abs_real_inner_le_norm e₀ u
    have hinner_sq : (⟪e₀, u⟫_ℝ) ^ 2 ≤ ‖u‖ ^ 2 :=
      sq_abs ⟪e₀, u⟫_ℝ ▸ pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq_le : ‖u‖ ^ 2 ≤ max M 0 :=
      (show ‖u‖ ^ 2 ≤ A u by dsimp only [A]; linarith).trans (hu.trans (le_max_left M 0))
    linarith [Real.le_sqrt_of_sq_le hsq_le]
  have hw₁_mem : w₁ ∈ constraintManifold ι μ := by simp [ι, w₁, he₀_norm, μ]
  have hw₂_mem : w₂ ∈ constraintManifold ι μ := by simp [ι, w₂, he₀_norm, μ]
  have hΦ_eq : ∀ ρ (u : E), A u - ρ * B u = 2 * ‖u‖ ^ 2 - (1 + ρ / 2) * (⟪e₀, u⟫_ℝ) ^ 2 :=
    fun ρ u ↦ by dsimp only [A, B]; ring
  have hΦ_c2 : ∀ ρ, ContDiff ℝ 2 (fun u ↦ A u - ρ * B u) := fun ρ ↦ by
    simpa only [funext (hΦ_eq ρ)] using (quadWitness_contDiff_and_holder e₀ ρ).1
  have hΦ_hol : ∀ ρ, IsHolderGradHessBounded (fun u ↦ A u - ρ * B u) 1 := fun ρ ↦ by
    simpa only [funext (hΦ_eq ρ)] using (quadWitness_contDiff_and_holder e₀ ρ).2
  have hmp : ∀ ρ ∈ I, max (A w₁ - ρ * B w₁) (A w₂ - ρ * B w₂) <
      mountainPassLevel ι μ (fun u ↦ A u - ρ * B u) w₁ w₂ := fun ρ hρ ↦ by
    have hΓ : (mountainPassPaths ι μ w₁ w₂).Nonempty :=
      nonempty_mountainPassPaths_of_not_finiteDimensional hinf hinj hμ_pos hw₁_mem hw₂_mem
    have hw₁_val : A w₁ - ρ * B w₁ = 1 - ρ / 2 := by rw [hΦ_eq]; simp [w₁, he₀_norm]; ring
    have hw₂_val : A w₂ - ρ * B w₂ = 1 - ρ / 2 := by rw [hΦ_eq]; simp [w₂, he₀_norm]; ring
    have htwo_le : (2 : ℝ) ≤ mountainPassLevel ι μ (fun u ↦ A u - ρ * B u) w₁ w₂ := by
      rw [mountainPassLevel_def]
      obtain ⟨γ₀, hγ₀⟩ := hΓ
      refine le_csInf ⟨sSup (Set.range ((fun u ↦ A u - ρ * B u) ∘ γ₀)), γ₀, hγ₀, rfl⟩ ?_
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨hγ_mem, hγ0, hγ1⟩ := (mem_mountainPassPaths_iff ι μ w₁ w₂ γ).mp hγ
      have hg_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ ⟪e₀, γ t⟫_ℝ) :=
        continuous_const.inner γ.continuous
      have h0 : ⟪e₀, γ ⟨0, by norm_num⟩⟫_ℝ = 1 := by rw [hγ0]; exact he₀_sq
      have h1 : ⟪e₀, γ ⟨1, by norm_num⟩⟫_ℝ = -1 := by
        rw [hγ1]; change ⟪e₀, -e₀⟫_ℝ = -1; rw [inner_neg_right, he₀_sq]
      have hpre : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
      have hzero_mem : (0 : ℝ) ∈ Set.Icc (⟪e₀, γ ⟨1, by norm_num⟩⟫_ℝ)
          (⟪e₀, γ ⟨0, by norm_num⟩⟫_ℝ) := by rw [h0, h1]; exact ⟨by norm_num, by norm_num⟩
      obtain ⟨t, ht0⟩ := intermediate_value_univ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ hg_cont hzero_mem
      have ht_val : A (γ t) - ρ * B (γ t) = 2 := by
        rw [hΦ_eq, show ⟪e₀, γ t⟫_ℝ = 0 from ht0]
        have hnorm : ‖γ t‖ ^ 2 = 1 := (mem_constraintManifold_iff ι μ (γ t)).mp (hγ_mem t)
        simp [hnorm]
      have hΦ_cont : Continuous (fun u ↦ A u - ρ * B u) :=
        hA_cont.sub (continuous_const.mul hB_cont)
      rw [← ht_val]
      exact le_csSup (isCompact_range (hΦ_cont.comp γ.continuous)).bddAbove ⟨t, rfl⟩
    rw [hw₁_val, hw₂_val, max_self]
    linarith [hρ.1]
  exact ⟨hinf, hinj, hnorm_id, hμ_pos, I, A, B, w₁, w₂, hI_ord, hI_pos, hI_int, hA_cont, hB_cont,
    hB_nn, hA_coer, hw₁_mem, hw₂_mem, hΦ_c2, hΦ_hol, hmp⟩

/-- Infinite-dimensional intended-domain non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{R})$
with $\iota = \mathrm{id}$ and unit sphere $S_1$: there exist an interval $I \subseteq (0, \infty)$,
functionals $A, B : E \to \mathbb{R}$, endpoints $w_1, w_2 \in S_1$, and a parameter $\rho \in I$
admitting a bounded Palais–Smale sequence $\{u_n\} \subset S_1$ at level $c_\rho$ with
$\zeta_n \to 0^+$ and $\tilde{m}_{\zeta_n}(u_n) \le 1$. -/
theorem exists_infinite_dim_palaisSmale_morse_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let ι : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let μ : ℝ := 1
    ¬ FiniteDimensional ℝ E ∧
      ∃ (I : Set ℝ) (A B : E → ℝ) (w₁ w₂ : E) (ρ : ℝ),
        I ⊆ Set.Ioi 0 ∧ ρ ∈ I ∧
        ∃ (u : ℕ → E) (ζ : ℕ → ℝ),
          (∀ n, u n ∈ constraintManifold ι μ) ∧
          (∀ n, 0 < ζ n) ∧
          Filter.Tendsto ζ Filter.atTop (𝓝 0) ∧
          Filter.Tendsto (fun n ↦ A (u n) - ρ * B (u n)) Filter.atTop
            (𝓝 (mountainPassLevel ι μ (fun u ↦ A u - ρ * B u) w₁ w₂)) ∧
          Filter.Tendsto (fun n ↦ constrainedFDerivNorm ι (fun u ↦ A u - ρ * B u) (u n))
            Filter.atTop (𝓝 0) ∧
          Bornology.IsBounded (Set.range u) ∧
          (∀ n, approxMorseIndex ι (fun u ↦ A u - ρ * B u) (u n) (ζ n) ≤ 1) := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let ι : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let μ : ℝ := 1
  obtain ⟨hinf, hinj, hnorm, hμ, I, A, B, w₁, w₂, hI_ord, hI_pos, hI_int,
    hA_cont, hB_cont, hB_nn, hA_coer, hw₁, hw₂, hΦ_c2, hΦ_hol, hmp⟩ :=
    exists_infinite_dim_application_witness_setup
  have hae := ae_exists_bounded_palaisSmale_approxMorseIndex_of_not_finiteDimensional hinf ι hinj
    hnorm hμ (α := 1) ⟨zero_lt_one, le_rfl⟩ hI_ord hA_cont hB_cont hB_nn (Or.inl hA_coer)
    (fun ρ _ ↦ hΦ_c2 ρ) (fun ρ _ ↦ hΦ_hol ρ) hw₁ hw₂ hmp
  have hI_meas : MeasureTheory.volume I ≠ 0 := by
    obtain ⟨x, hx⟩ := hI_int
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hball_pos : 0 < MeasureTheory.volume (Metric.ball x r) := by
      rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact (hball_pos.trans_le (MeasureTheory.measure_mono (hr_sub.trans interior_subset))).ne'
  have hne : NeZero (MeasureTheory.volume.restrict I) :=
    ⟨fun h0 ↦ hI_meas (MeasureTheory.Measure.restrict_eq_zero.mp h0)⟩
  obtain ⟨ρ, hρ_I, hρ_ex⟩ := ((MeasureTheory.ae_restrict_mem hI_ord.measurableSet).and hae).exists
  exact ⟨hinf, I, A, B, w₁, w₂, ρ, hI_pos, hρ_I, hρ_ex⟩

end InfiniteDimWitness

end ConstrainedVariational
