/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParadifferentialPropagation.DyadicModel
public import PaperLib.Analysis.ParadifferentialPropagation.Garding
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bicharacteristic Escape Observables and Paradifferential Propagation

This module develops Bony's limited-regularity paradifferential propagation of singularities along
backward bicharacteristic curves, Hermitian positive-commutator pairing identities, quantitative
positive-commutator propagation bounds on log-convex Sobolev energy scales, iterated wavefront
propagation up to a regularity ceiling, and one-dimensional transport Duhamel formulas together
with a sharp $C^{3/2}$ regularity ceiling example and a stationary-flow non-propagation contrast.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Microlocal.BicharReachesBackward`: backward bicharacteristic reachability of $W$ to $U$
  within a tube $E$ along a one-parameter flow $\Phi$.
* `PaperLib.Microlocal.HasParadiffBicharPropagation`: typeclass encoding limited-regularity
  paradifferential wavefront propagation for an operator $P$ along $\Phi$ on $[s_{\min}, s_{\max}]$
  with single-step gain $\delta_0 > 0$.
* `PaperLib.Microlocal.prodExtendedSobolevScale`: direct-sum extended Sobolev scale on
  `Dist₁ × Dist₂` over `Phase₁ ⊕ Phase₂`.
* `PaperLib.Microlocal.holderThreeHalvesCoeff`,
  `PaperLib.Microlocal.holderThreeHalvesComplexCoeff`,
  `PaperLib.Microlocal.holderThreeHalvesTransportSol`: $C^{3/2}$ transport coefficient
  $a(x) = |x|^{3/2}$, its complex lift, and its homogeneous transport solution.
* `PaperLib.Microlocal.stationaryFlow`, `PaperLib.Microlocal.stationaryStepFun`: stationary flow
  $\Phi_{\mathrm{stat}}(t, q) = q$ and the Heaviside step function on $\mathbb{R}$.

## Main results

* `PaperLib.Microlocal.BicharReachesBackward.trans_of_flow_add`,
  `PaperLib.Microlocal.bicharReachesBackward_chain_of_flow_add`: transitivity and nested-tube
  chaining of backward bicharacteristic reachability under additive flows.
* `PaperLib.Microlocal.re_inner_commutator_eq`,
  `PaperLib.Microlocal.re_inner_commutator_eq_of_selfAdjoint`,
  `PaperLib.Microlocal.SobolevEnergyScale.exists_pos_commutator_bound`: Hermitian commutator pairing
  identities and quantitative positive-commutator propagation bounds.
* `PaperLib.Microlocal.HasParadiffBicharPropagation.disjoint_wavefrontSet_iterated`,
  `PaperLib.Microlocal.HasParadiffBicharPropagation.disjoint_wavefrontSet_iterated_univ`,
  `PaperLib.Microlocal.HasParadiffBicharPropagation.disjoint_wavefrontSet_iterated_of_flow`,
  `PaperLib.Microlocal.hasParadiffBicharPropagation_of_isLeftParametrixMod`: iterated
  paradifferential wavefront propagation up to the ceiling $s_{\max}$ and elliptic parametrix
  propagation.
* `PaperLib.Microlocal.hasParadiffBicharPropagation_dyadicElliptic`,
  `PaperLib.Microlocal.not_hasParadiffBicharPropagation_zero_prodDyadic`: positive and negative
  dyadic propagation examples.
* `PaperLib.Microlocal.transport_duhamel_eq`, `PaperLib.Microlocal.contDiff_succ_of_transport`,
  `PaperLib.Microlocal.exists_contDiff_one_transport_not_contDiff_three`,
  `PaperLib.Microlocal.exists_stationaryFlow_nonpropagation`: 1D transport Duhamel representation,
  $C^{k+1}$ regularity propagation, sharp $C^{3/2}$ ceiling example, and stationary-flow contrast.

## References

* J.-M. Bony, *Calcul symbolique et propagation des singularités pour les équations aux dérivées
  partielles non linéaires*, Ann. Sci. École Norm. Sup. (4) **14** (1981), no. 2, 209–246.
* H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011.
* [L. Hörmander, *The analysis of linear partial differential operators. I: Distribution theory and
  Fourier analysis*][hormander2003] (2003), Springer, Berlin, Ch. VIII, ISBN 978-3-642-61497-2,
  doi:10.1007/978-3-642-61497-2.
* [M. E. Taylor, *Partial differential equations I. Basic theory*][taylorPDE1] (2011), 2nd ed.,
  Springer, New York, ISBN 978-1-4419-7054-1, doi:10.1007/978-1-4419-7055-8, MR2744150.

## Tags

paradifferential operator, propagation of singularities, bicharacteristic flow,
positive commutator, Duhamel formula, microlocal analysis
-/

public section

open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.Microlocal

open _root_.Microlocal

/-! ### Backward Bicharacteristic Reachability and Multi-Step Flow Chaining -/

section BicharReachability

variable {Phase : Type*}

/-- Backward bicharacteristic reachability: $W$ reaches $U$ within $E$ along $\Phi$ if every
$q \in W$ admits $t \ge 0$ with $\Phi(-t, q) \in U$ and $\Phi(-\tau, q) \in E$ on $[0, t]$. -/
def BicharReachesBackward (Φ : ℝ → Phase → Phase) (W U E : Set Phase) : Prop :=
  ∀ q ∈ W, ∃ t : ℝ, 0 ≤ t ∧ Φ (-t) q ∈ U ∧ ∀ τ ∈ Set.Icc (0 : ℝ) t, Φ (-τ) q ∈ E

/-- Equivalence expanding `BicharReachesBackward` into its pointwise backward-trajectory
existence condition. -/
lemma bicharReachesBackward_iff (Φ : ℝ → Phase → Phase) (W U E : Set Phase) :
    BicharReachesBackward Φ W U E ↔
      ∀ q ∈ W, ∃ t : ℝ, 0 ≤ t ∧ Φ (-t) q ∈ U ∧ ∀ τ ∈ Set.Icc (0 : ℝ) t, Φ (-τ) q ∈ E :=
  Iff.rfl

/-- Definitional unfolding of `BicharReachesBackward`. -/
lemma bicharReachesBackward_def (Φ : ℝ → Phase → Phase) (W U E : Set Phase) :
    BicharReachesBackward Φ W U E =
      (∀ q ∈ W, ∃ t : ℝ, 0 ≤ t ∧ Φ (-t) q ∈ U ∧ ∀ τ ∈ Set.Icc (0 : ℝ) t, Φ (-τ) q ∈ E) := by
  rfl

/-- The empty target set vacuously reaches every upstream set $U$ within every tube $E$. -/
@[simp]
theorem bicharReachesBackward_empty_left (Φ : ℝ → Phase → Phase) (U E : Set Phase) :
    BicharReachesBackward Φ ∅ U E := fun _ hq ↦ False.elim hq

/-- Backward reachability to the empty upstream set holds if and only if the target set is empty. -/
@[simp]
theorem bicharReachesBackward_empty_right_iff (Φ : ℝ → Phase → Phase) (W E : Set Phase) :
    BicharReachesBackward Φ W ∅ E ↔ W = ∅ :=
  ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
      rcases h q hq with ⟨_, _, hmem, _⟩; exact hmem,
    fun hW ↦ hW ▸ bicharReachesBackward_empty_left Φ ∅ E⟩

/-- Monotonicity of backward reachability under shrinking $W$ and enlarging $U$ and $E$. -/
theorem BicharReachesBackward.mono {Φ : ℝ → Phase → Phase} {W W' U U' E E' : Set Phase}
    (h : BicharReachesBackward Φ W U E) (hW : W' ⊆ W) (hU : U ⊆ U') (hE : E ⊆ E') :
    BicharReachesBackward Φ W' U' E' := fun q hq ↦ by
  rcases h q (hW hq) with ⟨t, ht, hUt, hEt⟩; exact ⟨t, ht, hU hUt, fun τ hτ ↦ hE (hEt τ hτ)⟩

/-- If $W$ reaches $U$ within $E$ along a flow fixing $q \in W$ at $t = 0$, then $q \in E$. -/
theorem BicharReachesBackward.mem_tube_of_mem {Φ : ℝ → Phase → Phase} {W U E : Set Phase}
    (h : BicharReachesBackward Φ W U E) {q : Phase} (hq : q ∈ W) (h0 : Φ 0 q = q) : q ∈ E := by
  rcases h q hq with ⟨t, ht, _, hEt⟩
  simpa only [neg_zero, h0] using hEt 0 ⟨le_rfl, ht⟩

/-- Reflexivity of backward reachability at $t = 0$ when $\Phi(0, q) = q$ on $W \subseteq U \cap
E$. -/
theorem bicharReachesBackward_self {Φ : ℝ → Phase → Phase} {W U E : Set Phase}
    (h0 : ∀ q ∈ W, Φ 0 q = q) (hU : W ⊆ U) (hE : W ⊆ E) :
    BicharReachesBackward Φ W U E := fun q hq ↦
  ⟨0, le_rfl, by rw [neg_zero, h0 q hq]; exact hU hq, fun τ hτ ↦ by
    rw [le_antisymm hτ.2 hτ.1, neg_zero, h0 q hq]; exact hE hq⟩

/-- Finite-union closure in the target set: $W_1 \cup W_2$ reaches $U$ within $E$ iff both $W_1$
and $W_2$ reach $U$ within $E$. -/
theorem bicharReachesBackward_union_left {Φ : ℝ → Phase → Phase} {W₁ W₂ U E : Set Phase} :
    BicharReachesBackward Φ (W₁ ∪ W₂) U E ↔
      BicharReachesBackward Φ W₁ U E ∧ BicharReachesBackward Φ W₂ U E :=
  ⟨fun h ↦ ⟨h.mono Set.subset_union_left Set.Subset.rfl Set.Subset.rfl,
      h.mono Set.subset_union_right Set.Subset.rfl Set.Subset.rfl⟩,
    fun ⟨h₁, h₂⟩ q hq ↦ hq.elim (h₁ q) (h₂ q)⟩

/-- Transitivity of backward reachability under $\Phi(t_1 + t_2, q) = \Phi(t_1, \Phi(t_2, q))$: if
$W$ reaches $V$ within $E_1$ and $V$ reaches $U$ within $E_2$, then $W$ reaches $U$ within
$E_1 \cup E_2$. -/
theorem BicharReachesBackward.trans_of_flow_add {Φ : ℝ → Phase → Phase}
    {W V U E₁ E₂ : Set Phase}
    (hflow : ∀ (t₁ t₂ : ℝ) (q : Phase), Φ (t₁ + t₂) q = Φ t₁ (Φ t₂ q))
    (h₁ : BicharReachesBackward Φ W V E₁) (h₂ : BicharReachesBackward Φ V U E₂) :
    BicharReachesBackward Φ W U (E₁ ∪ E₂) := fun q hq ↦ by
  rcases h₁ q hq with ⟨t₁, ht₁, hq₁, hE₁⟩
  rcases h₂ (Φ (-t₁) q) hq₁ with ⟨t₂, ht₂, hq₂, hE₂⟩
  refine ⟨t₁ + t₂, add_nonneg ht₁ ht₂, ?_, fun τ hτ ↦ ?_⟩
  · rwa [show -(t₁ + t₂) = -t₂ + -t₁ by ring, hflow]
  · by_cases hle : τ ≤ t₁
    · exact Or.inl (hE₁ τ ⟨hτ.1, hle⟩)
    · rw [show -τ = -(τ - t₁) + -t₁ by ring, hflow]
      exact Or.inr (hE₂ (τ - t₁) ⟨sub_nonneg.mpr (le_of_not_ge hle), by linarith [hτ.2]⟩)

/-- Multi-step backward reachability chaining along nested tubes $E_{j+1} \subseteq E_j$
($0 \le j < k$, $k \ge 1$) under an additive flow law. -/
theorem bicharReachesBackward_chain_of_flow_add {Φ : ℝ → Phase → Phase}
    (hflow : ∀ (t₁ t₂ : ℝ) (q : Phase), Φ (t₁ + t₂) q = Φ t₁ (Φ t₂ q))
    {Eseq : ℕ → Set Phase} {k : ℕ} (hk : 1 ≤ k)
    (hnest : ∀ j < k, Eseq (j + 1) ⊆ Eseq j)
    (hstep : ∀ j < k, BicharReachesBackward Φ (Eseq (j + 1)) (Eseq j) (Eseq j)) :
    BicharReachesBackward Φ (Eseq k) (Eseq 0) (Eseq 0) := by
  have hsub0 : ∀ j ≤ k, Eseq j ⊆ Eseq 0 := fun j ↦ by
    induction j with
    | zero => exact fun _ ↦ Set.Subset.rfl
    | succ j ih =>
      exact fun hjk ↦ (hnest j (Nat.lt_of_succ_le hjk)).trans (ih (Nat.le_of_succ_le hjk))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hind : ∀ n ≤ m, BicharReachesBackward Φ (Eseq (n + 1)) (Eseq 0) (Eseq 0) := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ hstep 0 (Nat.succ_pos m)
    | succ n ih =>
      intro hnm
      have hlt : n + 1 < m + 1 := Nat.succ_lt_succ (Nat.lt_of_succ_le hnm)
      have h1 := (hstep (n + 1) hlt).mono Set.Subset.rfl Set.Subset.rfl (hsub0 (n + 1) hlt.le)
      simpa only [Set.union_self] using h1.trans_of_flow_add hflow (ih (Nat.le_of_succ_le hnm))
  exact hind m le_rfl

private def bicharBackwardTube (Φ : ℝ → Phase → Phase) (W U : Set Phase) : Set Phase :=
  {p : Phase | ∃ q ∈ W, ∃ t : ℝ, 0 ≤ t ∧ Φ (-t) q ∈ U ∧ ∃ τ ∈ Set.Icc (0 : ℝ) t, Φ (-τ) q = p}

private lemma subset_bicharBackwardTube {Φ : ℝ → Phase → Phase}
    (h0 : ∀ q : Phase, Φ 0 q = q) {W U : Set Phase}
    (hreach : BicharReachesBackward Φ W U Set.univ) : W ⊆ bicharBackwardTube Φ W U := fun q hq ↦ by
  rcases hreach q hq with ⟨t, ht, hUt, _⟩
  exact ⟨q, hq, t, ht, hUt, 0, ⟨le_rfl, ht⟩, by rw [neg_zero, h0 q]⟩

private lemma bicharReachesBackward_bicharBackwardTube {Φ : ℝ → Phase → Phase}
    (hflow : ∀ (t₁ t₂ : ℝ) (q : Phase), Φ (t₁ + t₂) q = Φ t₁ (Φ t₂ q)) (W U : Set Phase) :
    BicharReachesBackward Φ (bicharBackwardTube Φ W U) U (bicharBackwardTube Φ W U) := by
  rintro p ⟨q, hq, t, ht, hUt, τ, hτ, rfl⟩
  refine ⟨t - τ, sub_nonneg.mpr hτ.2, ?_, fun σ hσ ↦ ⟨q, hq, t, ht, hUt, τ + σ,
    ⟨add_nonneg hτ.1 hσ.1, by linarith [hσ.2]⟩, ?_⟩⟩
  · rwa [← hflow, show -(t - τ) + -τ = -t by ring]
  · rw [← hflow, show -(τ + σ) = -σ + -τ by ring]

/-- Active nontrivial positive example for `BicharReachesBackward` along unit-speed translation on
$\mathbb{R}$: $\{0\}$ reaches $\{-1\}$ within $[-1, 0]$. -/
theorem exists_nontrivial_bicharReachesBackward :
    BicharReachesBackward (fun t x : ℝ ↦ x + t) {0} {-1} (Set.Icc (-1 : ℝ) 0) := fun q hq ↦ by
  rw [Set.mem_singleton_iff.mp hq]
  exact ⟨1, zero_le_one, by simp, fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩⟩

end BicharReachability

/-! ### Limited-Regularity Paradifferential Wavefront Propagation and Ceiling Iteration -/

section ParadiffPropagation

variable {Phase Dist : Type*} [AddCommGroup Dist] [Module ℂ Dist]
  {S : ExtendedSobolevScale Phase Dist} {Φ : ℝ → Phase → Phase}

/-- Limited-regularity paradifferential propagation of singularities for $P$ of order $m$ along
$\Phi$ on $[s_{\min}, s_{\max}]$ with single-step gain $\delta_0 > 0$. -/
class HasParadiffBicharPropagation (S : ExtendedSobolevScale Phase Dist)
    (Φ : ℝ → Phase → Phase) (m sMin sMax δ₀ : ℝ) (P : Dist →ₗ[ℂ] Dist) : Prop where
  /-- Strict positivity $\delta_0 > 0$ of the single-step regularity gain. -/
  δ₀_pos : 0 < δ₀
  /-- Non-emptiness $s_{\min} \le s_{\max}$ of the admissible regularity window. -/
  sMin_le_sMax : sMin ≤ sMax
  /-- Single-step backward bicharacteristic wavefront propagation inside $[s_{\min}, s_{\max}]$. -/
  disjoint_wavefrontSet_step :
    ∀ ⦃W U E : Set Phase⦄, BicharReachesBackward Φ W U E →
      ∀ ⦃r : ℝ⦄, sMin ≤ r → r + δ₀ ≤ sMax → ∀ u : Dist,
        Disjoint (S.wavefrontSet (r + δ₀ - m + 1) (P u)) E →
        Disjoint (S.wavefrontSet (r + δ₀) u) U →
        Disjoint (S.wavefrontSet r u) E →
        Disjoint (S.wavefrontSet (r + δ₀) u) W

/-- Equivalence expanding `HasParadiffBicharPropagation` into its gain positivity, window
non-emptiness, and single-step wavefront-propagation axioms. -/
lemma hasParadiffBicharPropagation_iff (S : ExtendedSobolevScale Phase Dist)
    (Φ : ℝ → Phase → Phase) (m sMin sMax δ₀ : ℝ) (P : Dist →ₗ[ℂ] Dist) :
    HasParadiffBicharPropagation S Φ m sMin sMax δ₀ P ↔ 0 < δ₀ ∧ sMin ≤ sMax ∧
      ∀ ⦃W U E : Set Phase⦄, BicharReachesBackward Φ W U E →
        ∀ ⦃r : ℝ⦄, sMin ≤ r → r + δ₀ ≤ sMax → ∀ u : Dist,
          Disjoint (S.wavefrontSet (r + δ₀ - m + 1) (P u)) E →
          Disjoint (S.wavefrontSet (r + δ₀) u) U → Disjoint (S.wavefrontSet r u) E →
          Disjoint (S.wavefrontSet (r + δ₀) u) W :=
  ⟨fun h ↦ ⟨h.δ₀_pos, h.sMin_le_sMax, h.disjoint_wavefrontSet_step⟩,
    fun ⟨hδ, hs, hstep⟩ ↦ ⟨hδ, hs, hstep⟩⟩

/-- Propositional equality unfolding `HasParadiffBicharPropagation`. -/
lemma hasParadiffBicharPropagation_def (S : ExtendedSobolevScale Phase Dist)
    (Φ : ℝ → Phase → Phase) (m sMin sMax δ₀ : ℝ) (P : Dist →ₗ[ℂ] Dist) :
    HasParadiffBicharPropagation S Φ m sMin sMax δ₀ P = (0 < δ₀ ∧ sMin ≤ sMax ∧
      ∀ ⦃W U E : Set Phase⦄, BicharReachesBackward Φ W U E →
        ∀ ⦃r : ℝ⦄, sMin ≤ r → r + δ₀ ≤ sMax → ∀ u : Dist,
          Disjoint (S.wavefrontSet (r + δ₀ - m + 1) (P u)) E →
          Disjoint (S.wavefrontSet (r + δ₀) u) U → Disjoint (S.wavefrontSet r u) E →
          Disjoint (S.wavefrontSet (r + δ₀) u) W) :=
  propext (hasParadiffBicharPropagation_iff S Φ m sMin sMax δ₀ P)

/-- Window restriction of `HasParadiffBicharPropagation` to $[s'_{\min}, s'_{\max}] \subseteq
[s_{\min}, s_{\max}]$. -/
theorem HasParadiffBicharPropagation.mono_window {m sMin sMax sMin' sMax' δ₀ : ℝ}
    {P : Dist →ₗ[ℂ] Dist} (hP : HasParadiffBicharPropagation S Φ m sMin sMax δ₀ P)
    (hlo : sMin ≤ sMin') (hmid : sMin' ≤ sMax') (hhi : sMax' ≤ sMax) :
    HasParadiffBicharPropagation S Φ m sMin' sMax' δ₀ P where
  δ₀_pos := hP.δ₀_pos
  sMin_le_sMax := hmid
  disjoint_wavefrontSet_step {_ _ _} hreach {_} hr₁ hr₂ u hPu huU hu₀ :=
    hP.disjoint_wavefrontSet_step hreach (hlo.trans hr₁) (hr₂.trans hhi) u hPu huU hu₀

/-- **Iterated paradifferential wavefront propagation up to the ceiling $s_{\max}$** along nested
backward escape tubes $W \subseteq E_k \subseteq \dots \subseteq E_0 = E$. -/
theorem HasParadiffBicharPropagation.disjoint_wavefrontSet_iterated
    {m sMin sMax δ₀ : ℝ} {P : Dist →ₗ[ℂ] Dist}
    (hP : HasParadiffBicharPropagation S Φ m sMin sMax δ₀ P)
    {k : ℕ} (hk : 1 ≤ k) {s₀ : ℝ} (hs₀ : sMin ≤ s₀) (hsMax : s₀ + (k : ℝ) * δ₀ ≤ sMax)
    {W U E : Set Phase} {Eseq : ℕ → Set Phase}
    (hW : W ⊆ Eseq k) (hnest : ∀ j < k, Eseq (j + 1) ⊆ Eseq j) (hE₀ : Eseq 0 = E)
    (hreach : ∀ j < k, BicharReachesBackward Φ (Eseq (j + 1)) U (Eseq j)) {u : Dist}
    (hPu : Disjoint (S.wavefrontSet (s₀ + (k : ℝ) * δ₀ - m + 1) (P u)) E)
    (huU : Disjoint (S.wavefrontSet (s₀ + (k : ℝ) * δ₀) u) U)
    (hu₀ : Disjoint (S.wavefrontSet s₀ u) E) :
    Disjoint (S.wavefrontSet (s₀ + (k : ℝ) * δ₀) u) W := by
  have hδ : 0 < δ₀ := hP.δ₀_pos
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  -- Step 1: Every intermediate tube `Eseq j` (`j ≤ k' + 1`) is contained in `E = Eseq 0`.
  have hsubE : ∀ j ≤ k' + 1, Eseq j ⊆ E := fun j ↦ by
    induction j with
    | zero => exact fun _ ↦ hE₀.subset
    | succ j ih =>
      exact fun hjk ↦ (hnest j (Nat.lt_of_succ_le hjk)).trans (ih (Nat.le_of_succ_le hjk))
  -- Step 2: Propagate wavefront disjointness inductively across `j = 0, ..., k' + 1` steps.
  have hind : ∀ j ≤ k' + 1, Disjoint (S.wavefrontSet (s₀ + (j : ℝ) * δ₀) u) (Eseq j) :=
    fun j ↦ by
      induction j with
      | zero => exact fun _ ↦ by simpa only [Nat.cast_zero, zero_mul, add_zero, hE₀] using hu₀
      | succ j ih =>
        intro hjk
        have hj_lt : j < k' + 1 := Nat.lt_of_succ_le hjk
        let r : ℝ := s₀ + (j : ℝ) * δ₀
        have hr_min : sMin ≤ r := by
          have hj_nn : (0 : ℝ) ≤ (j : ℝ) * δ₀ := by positivity
          linarith
        have hr_eq : r + δ₀ = s₀ + ((j + 1 : ℕ) : ℝ) * δ₀ := by dsimp [r]; push_cast; ring
        have hr_top : r + δ₀ ≤ s₀ + ((k' + 1 : ℕ) : ℝ) * δ₀ := by
          rw [hr_eq]
          have hjk_r : ((j + 1 : ℕ) : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast hjk
          linarith [mul_le_mul_of_nonneg_right hjk_r hδ.le]
        have hPu_j : Disjoint (S.wavefrontSet (r + δ₀ - m + 1) (P u)) (Eseq j) :=
          hPu.mono (S.wavefrontSet_mono (by linarith) (P u)) (hsubE j hj_lt.le)
        have hstep := hP.disjoint_wavefrontSet_step (hreach j hj_lt) hr_min (hr_top.trans hsMax) u
          hPu_j (huU.mono_left (S.wavefrontSet_mono hr_top u)) (ih hj_lt.le)
        rwa [hr_eq] at hstep
  exact (hind (k' + 1) le_rfl).mono_right hW

/-- Global Sobolev corollary of iterated paradifferential propagation along a self-invariant tube
$W$ ($W$ reaches $U$ within $W$). -/
theorem HasParadiffBicharPropagation.disjoint_wavefrontSet_iterated_univ
    {m sMin sMax δ₀ : ℝ} {P : Dist →ₗ[ℂ] Dist}
    (hP : HasParadiffBicharPropagation S Φ m sMin sMax δ₀ P)
    {k : ℕ} (hk : 1 ≤ k) {s₀ : ℝ} (hs₀ : sMin ≤ s₀) (hsMax : s₀ + (k : ℝ) * δ₀ ≤ sMax)
    {W U : Set Phase} (hreach : BicharReachesBackward Φ W U W) {u : Dist}
    (hPu : S.MemExtendedSobolev (s₀ + (k : ℝ) * δ₀ - m + 1) (P u))
    (huU : Disjoint (S.wavefrontSet (s₀ + (k : ℝ) * δ₀) u) U)
    (hu₀ : S.MemExtendedSobolev s₀ u) :
    Disjoint (S.wavefrontSet (s₀ + (k : ℝ) * δ₀) u) W := by
  have hPu_d : Disjoint (S.wavefrontSet (s₀ + (k : ℝ) * δ₀ - m + 1) (P u)) W := by
    rw [(S.wavefrontSet_eq_empty_iff_memExtendedSobolev _ _).mpr hPu]; exact Set.empty_disjoint _
  have hu₀_d : Disjoint (S.wavefrontSet s₀ u) W := by
    rw [(S.wavefrontSet_eq_empty_iff_memExtendedSobolev _ _).mpr hu₀]; exact Set.empty_disjoint _
  exact hP.disjoint_wavefrontSet_iterated hk hs₀ hsMax (E := W) (Eseq := fun _ ↦ W)
    Set.Subset.rfl (fun _ _ ↦ Set.Subset.rfl) rfl (fun _ _ ↦ hreach) hPu_d huU hu₀_d

/-- Global $E = \mathrm{univ}$ corollary of iterated paradifferential propagation for any additive
flow $\Phi$: if $W$ reaches $U$ within $\mathrm{univ}$, $u \in H^{s_0}$,
$P u \in H^{s_0 + k \delta_0 - m + 1}$, and $\mathrm{WF}^{s_0 + k \delta_0}(u) \cap U = \emptyset$
inside $[s_{\min}, s_{\max}]$, then $\mathrm{WF}^{s_0 + k \delta_0}(u) \cap W = \emptyset$. -/
theorem HasParadiffBicharPropagation.disjoint_wavefrontSet_iterated_of_flow
    (h0 : ∀ q : Phase, Φ 0 q = q)
    (hflow : ∀ (t₁ t₂ : ℝ) (q : Phase), Φ (t₁ + t₂) q = Φ t₁ (Φ t₂ q))
    {m sMin sMax δ₀ : ℝ} {P : Dist →ₗ[ℂ] Dist}
    (hP : HasParadiffBicharPropagation S Φ m sMin sMax δ₀ P)
    {k : ℕ} (hk : 1 ≤ k) {s₀ : ℝ} (hs₀ : sMin ≤ s₀) (hsMax : s₀ + (k : ℝ) * δ₀ ≤ sMax)
    {W U : Set Phase} (hreach : BicharReachesBackward Φ W U Set.univ) {u : Dist}
    (hPu : S.MemExtendedSobolev (s₀ + (k : ℝ) * δ₀ - m + 1) (P u))
    (huU : Disjoint (S.wavefrontSet (s₀ + (k : ℝ) * δ₀) u) U)
    (hu₀ : S.MemExtendedSobolev s₀ u) :
    Disjoint (S.wavefrontSet (s₀ + (k : ℝ) * δ₀) u) W :=
  (hP.disjoint_wavefrontSet_iterated_univ hk hs₀ hsMax
    (bicharReachesBackward_bicharBackwardTube hflow W U) hPu huU hu₀).mono_right
    (subset_bicharBackwardTube h0 hreach)

/-- Every paradifferentially elliptic operator admitting a left parametrix $Q$ modulo $-\sigma$
($\sigma > 0$) satisfies `HasParadiffBicharPropagation` for every $\delta_0 > 0$, window
$[s_{\min}, s_{\max}]$ ($s_{\min} \le s_{\max}$), and flow $\Phi$ fixing points at $t = 0$. -/
theorem hasParadiffBicharPropagation_of_isLeftParametrixMod
    (hΦ₀ : ∀ q : Phase, Φ 0 q = q) {m σ sMin sMax δ₀ : ℝ} {P Q : Dist →ₗ[ℂ] Dist}
    (hPQ : IsLeftParametrixMod S m σ P Q) (hσ : 0 < σ) (hδ₀ : 0 < δ₀) (hs : sMin ≤ sMax) :
    HasParadiffBicharPropagation S Φ m sMin sMax δ₀ P where
  δ₀_pos := hδ₀
  sMin_le_sMax := hs
  disjoint_wavefrontSet_step {_ _ E} hreach {r} _ _ u hPu _ hu₀ := by
    have hsub : S.wavefrontSet (r + δ₀) u ⊆
        S.wavefrontSet (r + δ₀ - m + 1) (P u) ∪ S.wavefrontSet r u :=
      ((hPQ.elliptic_bootstrap hσ r hδ₀.le).2 u).trans (Set.union_subset
        ((S.wavefrontSet_mono (by linarith) (P u)).trans Set.subset_union_left)
        Set.subset_union_right)
    have hWE : _ ⊆ E := fun q hq ↦ hreach.mem_tube_of_mem hq (hΦ₀ q)
    exact ((hPu.sup_left hu₀).mono_left hsub).mono_right hWE

end ParadiffPropagation

/-! ### Hermitian Commutator Identity and Quantitative Positive-Commutator Bound -/

section PositiveCommutator

variable {Core H : Type*} [AddCommGroup Core] [Module ℂ Core]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Hermitian commutator pairing identity**: when $P^*$ is the $\iota$-formal adjoint of $P$ and
$A$ is $\iota$-formally self-adjoint,
$\mathrm{Re}\,\langle \iota(u), i \, \iota((P \circ A - A \circ P) u)\rangle_H =
2\,\mathrm{Im}\,\langle \iota(A u), \iota(P u)\rangle_H +
\mathrm{Re}\,\langle \iota(u), i \, \iota((P - P^*)(A u))\rangle_H$. -/
theorem re_inner_commutator_eq (ι : Core →ₗ[ℂ] H) (P Pstar A : Core →ₗ[ℂ] Core)
    (hPstar : ∀ x y : Core, inner ℂ (ι x) (ι (P y)) = inner ℂ (ι (Pstar x)) (ι y))
    (hA : ∀ x y : Core, inner ℂ (ι x) (ι (A y)) = inner ℂ (ι (A x)) (ι y)) (u : Core) :
    (inner ℂ (ι u) (Complex.I • ι ((P.comp A - A.comp P) u))).re =
      2 * (inner ℂ (ι (A u)) (ι (P u))).im +
        (inner ℂ (ι u) (Complex.I • ι ((P - Pstar) (A u)))).re := by
  have h2 : inner ℂ (ι u) (ι (Pstar (A u))) = starRingEnd ℂ (inner ℂ (ι (A u)) (ι (P u))) := by
    rw [← inner_conj_symm, ← hPstar (A u) u]
  have hdecomp : ι ((P.comp A - A.comp P) u) =
      ι ((P - Pstar) (A u)) + (ι (Pstar (A u)) - ι (A (P u))) := by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]; abel
  rw [hdecomp, smul_add, inner_add_right, Complex.add_re]
  have him : (inner ℂ (ι u) (Complex.I • (ι (Pstar (A u)) - ι (A (P u))))).re =
      2 * (inner ℂ (ι (A u)) (ι (P u))).im := by
    rw [inner_smul_right, inner_sub_right, hA u (P u), h2, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_sub, Complex.sub_im, Complex.conj_im]
    ring
  linarith

/-- Symmetric Hermitian commutator pairing identity when $P$ is $\iota$-formally self-adjoint. -/
theorem re_inner_commutator_eq_of_selfAdjoint (ι : Core →ₗ[ℂ] H) (P A : Core →ₗ[ℂ] Core)
    (hP : ∀ x y : Core, inner ℂ (ι x) (ι (P y)) = inner ℂ (ι (P x)) (ι y))
    (hA : ∀ x y : Core, inner ℂ (ι x) (ι (A y)) = inner ℂ (ι (A x)) (ι y)) (u : Core) :
    (inner ℂ (ι u) (Complex.I • ι ((P.comp A - A.comp P) u))).re =
      2 * (inner ℂ (ι (A u)) (ι (P u))).im := by
  simpa using re_inner_commutator_eq ι P P A hP hA u

private lemma real_pos_commutator_absorption
    {c₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ b e g r comm src skw : ℝ}
    (hc₀ : 0 < c₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆) (hC₇ : 0 ≤ C₇) (hC₈ : 0 ≤ C₈)
    (he : 0 ≤ e) (hg : 0 ≤ g) (hr : 0 ≤ r)
    (hgarding : c₀ * b ^ 2 - C₁ * e ^ 2 - C₂ * g ^ 2 - C₃ * r ^ 2 ≤ comm)
    (hupper : comm ≤ 2 * src + skw)
    (hsrc : src ≤ C₄ * b * g + C₅ * g * r + C₆ * r ^ 2)
    (hskw : skw ≤ (c₀ / 2) * b ^ 2 + C₇ * e ^ 2 + C₈ * r ^ 2) :
    b ≤ Real.sqrt (4 * ((C₂ + 4 * C₄ ^ 2 / c₀ + C₅) + (C₁ + C₇) +
        (C₃ + C₅ + 2 * C₆ + C₈)) / c₀ + 1) * (g + e + r) := by
  let KG : ℝ := C₂ + 4 * C₄ ^ 2 / c₀ + C₅
  let KE : ℝ := C₁ + C₇
  let KR : ℝ := C₃ + C₅ + 2 * C₆ + C₈
  let K₀ : ℝ := KG + KE + KR
  have hKG : 0 ≤ KG := by positivity
  have hKE : 0 ≤ KE := by positivity
  have hKR : 0 ≤ KR := by positivity
  have hK₀ : 0 ≤ K₀ := add_nonneg (add_nonneg hKG hKE) hKR
  let K : ℝ := Real.sqrt (4 * K₀ / c₀ + 1)
  have hyoung₁ : 2 * (C₄ * b * g) ≤ (c₀ / 4) * b ^ 2 + (4 * C₄ ^ 2 / c₀) * g ^ 2 := by
    have hid : c₀ * ((c₀ / 4) * b ^ 2 + (4 * C₄ ^ 2 / c₀) * g ^ 2 - 2 * (C₄ * b * g)) =
        ((c₀ / 2) * b - 2 * C₄ * g) ^ 2 := by field_simp [hc₀.ne']; ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hid ▸ sq_nonneg _) hc₀)
  have hyoung₂ : 2 * (C₅ * g * r) ≤ C₅ * g ^ 2 + C₅ * r ^ 2 := by
    linarith [mul_nonneg hC₅ (sq_nonneg (g - r))]
  have hcoer : (c₀ / 4) * b ^ 2 ≤ KG * g ^ 2 + KE * e ^ 2 + KR * r ^ 2 := by
    dsimp only [KG, KE, KR]; linarith
  set S : ℝ := g + e + r
  have hgS : g ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hg (by dsimp [S]; linarith) 2
  have heS : e ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ he (by dsimp [S]; linarith) 2
  have hrS : r ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hr (by dsimp [S]; linarith) 2
  have hB_sq_c : (c₀ / 4) * b ^ 2 ≤ K₀ * S ^ 2 :=
    (hcoer.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgS hKG)
      (mul_le_mul_of_nonneg_left heS hKE)) (mul_le_mul_of_nonneg_left hrS hKR))).trans_eq
      (by dsimp [K₀]; ring)
  have h4K_nn : 0 ≤ 4 * K₀ / c₀ := div_nonneg (mul_nonneg zero_le_four hK₀) hc₀.le
  have hB_sq : b ^ 2 ≤ (K * S) ^ 2 := by
    have hdiv : b ^ 2 ≤ (4 * K₀ / c₀) * S ^ 2 :=
      calc b ^ 2 ≤ K₀ * S ^ 2 / (c₀ / 4) := (le_div_iff₀' (by positivity)).mpr hB_sq_c
        _ = (4 * K₀ / c₀) * S ^ 2 := by field_simp [hc₀.ne']
    rw [mul_pow, Real.sq_sqrt (by linarith), add_mul, one_mul]
    exact hdiv.trans (le_add_of_nonneg_right (sq_nonneg S))
  exact le_of_sq_le_sq hB_sq (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (add_nonneg hg he) hr))

/-- **Quantitative positive-commutator paradifferential propagation estimate** on a
`SobolevEnergyScale`: absorbs sharp Gårding, localized source-pairing, and skew-adjoint subprincipal
terms into an explicit bound $\|B u\|_H \le K (\|G u\|_H + \|E_0 u\|_H + \|u\|_{r_{\mathrm{low}}})$
with $K > 0$. -/
theorem SobolevEnergyScale.exists_pos_commutator_bound
    (E : SobolevEnergyScale Core H) {P Pstar A : Core →ₗ[ℂ] Core}
    {B E₀ G : Core →ₗ[ℂ] H} {rLow c₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ : ℝ}
    (hPstar : ∀ x y : Core, inner ℂ (E.embed x) (E.embed (P y)) =
      inner ℂ (E.embed (Pstar x)) (E.embed y))
    (hA : ∀ x y : Core, inner ℂ (E.embed x) (E.embed (A y)) =
      inner ℂ (E.embed (A x)) (E.embed y))
    (hc₀ : 0 < c₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆) (hC₇ : 0 ≤ C₇) (hC₈ : 0 ≤ C₈)
    (hgarding : ∀ u : Core,
      c₀ * ‖B u‖ ^ 2 - C₁ * ‖E₀ u‖ ^ 2 - C₂ * ‖G u‖ ^ 2 - C₃ * E.sobolevNorm rLow u ^ 2 ≤
        -(inner ℂ (E.embed u) (Complex.I • E.embed ((P.comp A - A.comp P) u))).re)
    (hsource : ∀ u : Core,
      ‖inner ℂ (E.embed (A u)) (E.embed (P u))‖ ≤
        C₄ * ‖B u‖ * ‖G u‖ + C₅ * ‖G u‖ * E.sobolevNorm rLow u + C₆ * E.sobolevNorm rLow u ^ 2)
    (hskew : ∀ u : Core,
      |(inner ℂ (E.embed u) (Complex.I • E.embed ((P - Pstar) (A u)))).re| ≤
        (c₀ / 2) * ‖B u‖ ^ 2 + C₇ * ‖E₀ u‖ ^ 2 + C₈ * E.sobolevNorm rLow u ^ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : Core,
      ‖B u‖ ≤ K * (‖G u‖ + ‖E₀ u‖ + E.sobolevNorm rLow u) := by
  let K₀ : ℝ := (C₂ + 4 * C₄ ^ 2 / c₀ + C₅) + (C₁ + C₇) + (C₃ + C₅ + 2 * C₆ + C₈)
  have hK₀_nn : 0 ≤ K₀ := add_nonneg (add_nonneg
    (add_nonneg (add_nonneg hC₂
      (div_nonneg (mul_nonneg zero_le_four (pow_nonneg hC₄ 2)) hc₀.le)) hC₅)
    (add_nonneg hC₁ hC₇)) (by positivity)
  have hrad : 0 < 4 * K₀ / c₀ + 1 := by
    have hdiv : 0 ≤ 4 * K₀ / c₀ := div_nonneg (mul_nonneg zero_le_four hK₀_nn) hc₀.le
    linarith
  refine ⟨Real.sqrt (4 * K₀ / c₀ + 1), Real.sqrt_pos.mpr hrad, fun u ↦ ?_⟩
  have hcomm := re_inner_commutator_eq E.embed P Pstar A hPstar hA u
  have him_le : -(inner ℂ (E.embed (A u)) (E.embed (P u))).im ≤
      ‖inner ℂ (E.embed (A u)) (E.embed (P u))‖ :=
    (neg_le_abs _).trans (Complex.abs_im_le_norm _)
  have hskew_le := neg_le_abs (inner ℂ (E.embed u) (Complex.I • E.embed ((P - Pstar) (A u)))).re
  exact real_pos_commutator_absorption hc₀ hC₁ hC₂ hC₃ hC₅ hC₆ hC₇ hC₈
    (norm_nonneg _) (norm_nonneg _) (E.sobolevNorm_nonneg rLow u)
    (hgarding u) (by linarith) (hsource u) (hskew u)

end PositiveCommutator

/-! ### Direct-Sum Sobolev Scales and Active Dyadic Witnesses -/

section ProdScale

variable {Phase₁ Phase₂ Dist₁ Dist₂ : Type*} [AddCommGroup Dist₁] [Module ℂ Dist₁]
  [AddCommGroup Dist₂] [Module ℂ Dist₂]
  (S₁ : ExtendedSobolevScale Phase₁ Dist₁) (S₂ : ExtendedSobolevScale Phase₂ Dist₂)

/-- Direct-sum extended Sobolev scale on `Dist₁ × Dist₂` over `Phase₁ ⊕ Phase₂`, with
$\|u\|_{H^s} = \|u_1\|_{H^s} + \|u_2\|_{H^s}$ and $\mathrm{WF}^s(u) = \mathrm{inl}(\mathrm{WF}^s
(u_1)) \cup \mathrm{inr}(\mathrm{WF}^s(u_2))$. -/
noncomputable def prodExtendedSobolevScale :
    ExtendedSobolevScale (Phase₁ ⊕ Phase₂) (Dist₁ × Dist₂) where
  eSobolevNorm s u := S₁.eSobolevNorm s u.1 + S₂.eSobolevNorm s u.2
  wavefrontSet s u := (Sum.inl '' S₁.wavefrontSet s u.1) ∪ (Sum.inr '' S₂.wavefrontSet s u.2)
  eSobolevNorm_zero s := by simp
  eSobolevNorm_add_le s u v :=
    (add_le_add (S₁.eSobolevNorm_add_le s u.1 v.1) (S₂.eSobolevNorm_add_le s u.2 v.2)).trans_eq
      (by ac_rfl)
  eSobolevNorm_smul s c u := by
    rw [Prod.smul_fst, Prod.smul_snd, S₁.eSobolevNorm_smul, S₂.eSobolevNorm_smul, mul_add]
  eSobolevNorm_mono _ _ hs u :=
    add_le_add (S₁.eSobolevNorm_mono hs u.1) (S₂.eSobolevNorm_mono hs u.2)
  wavefrontSet_mono _ _ hs u :=
    Set.union_subset_union (Set.image_mono (S₁.wavefrontSet_mono hs u.1))
      (Set.image_mono (S₂.wavefrontSet_mono hs u.2))
  wavefrontSet_zero s := by simp
  wavefrontSet_add_subset s u v := by
    refine (Set.union_subset_union (Set.image_mono (S₁.wavefrontSet_add_subset s u.1 v.1))
      (Set.image_mono (S₂.wavefrontSet_add_subset s u.2 v.2))).trans ?_
    rw [Set.image_union, Set.image_union]; grind
  wavefrontSet_smul_subset s c u :=
    Set.union_subset_union (Set.image_mono (S₁.wavefrontSet_smul_subset s c u.1))
      (Set.image_mono (S₂.wavefrontSet_smul_subset s c u.2))
  wavefrontSet_eq_empty_iff s u := by
    simp only [Set.union_empty_iff, Set.image_eq_empty, S₁.wavefrontSet_eq_empty_iff,
      S₂.wavefrontSet_eq_empty_iff, ne_eq, ENNReal.add_eq_top, not_or]

/-- Extended Sobolev norm of a product pair `(u.1, u.2)` on `prodExtendedSobolevScale`. -/
@[simp, grind =]
lemma prodExtendedSobolevScale_eSobolevNorm_apply (s : ℝ) (u : Dist₁ × Dist₂) :
    (prodExtendedSobolevScale S₁ S₂).eSobolevNorm s u =
      S₁.eSobolevNorm s u.1 + S₂.eSobolevNorm s u.2 := by rfl

/-- Wavefront set of a product pair `(u.1, u.2)` in `Phase₁ ⊕ Phase₂` on
`prodExtendedSobolevScale`. -/
@[simp, grind =]
lemma prodExtendedSobolevScale_wavefrontSet_apply (s : ℝ) (u : Dist₁ × Dist₂) :
    (prodExtendedSobolevScale S₁ S₂).wavefrontSet s u =
      (Sum.inl '' S₁.wavefrontSet s u.1) ∪ (Sum.inr '' S₂.wavefrontSet s u.2) := by rfl

/-- Definitional identification of `eSobolevNorm` and `wavefrontSet` on
`prodExtendedSobolevScale`. -/
lemma prodExtendedSobolevScale_def :
    (prodExtendedSobolevScale S₁ S₂).eSobolevNorm =
        (fun s u ↦ S₁.eSobolevNorm s u.1 + S₂.eSobolevNorm s u.2) ∧
      (prodExtendedSobolevScale S₁ S₂).wavefrontSet =
        fun s u ↦ (Sum.inl '' S₁.wavefrontSet s u.1) ∪ (Sum.inr '' S₂.wavefrontSet s u.2) :=
  ⟨rfl, rfl⟩

/-- Global Sobolev membership of a pair `(u.1, u.2)` on `prodExtendedSobolevScale`. -/
theorem prodExtendedSobolevScale_memExtendedSobolev_iff (s : ℝ) (u : Dist₁ × Dist₂) :
    (prodExtendedSobolevScale S₁ S₂).MemExtendedSobolev s u ↔
      S₁.MemExtendedSobolev s u.1 ∧ S₂.MemExtendedSobolev s u.2 := by
  simp [ExtendedSobolevScale.memExtendedSobolev_iff, ne_eq, ENNReal.add_eq_top, not_or]

end ProdScale

section DyadicWitnesses

/-- Positive dyadic example for `HasParadiffBicharPropagation`: on `dyadicSeqScale`, the quantized
elliptic multiplier $T^{(m)}(p)$ ($p_j = 2^{m j}$) satisfies paradifferential propagation. -/
theorem hasParadiffBicharPropagation_dyadicElliptic {Φ : ℝ → ℕ → ℕ} (hΦ₀ : ∀ q : ℕ, Φ 0 q = q)
    {m sMin sMax δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hs : sMin ≤ sMax) :
    HasParadiffBicharPropagation dyadicSeqScale Φ m sMin sMax δ₀
      (dyadicMulOp (dyadicEllipticSymbol m)) := by
  have hsym := (dyadicParadiffCalculus_def 1 zero_lt_one).1
  have hPQ := (dyadicParadiffCalculus 1 zero_lt_one).isLeftParametrixMod_quantize
    (hsym ▸ dyadicEllipticSymbol_mem m) (hsym ▸ dyadicEllipticSymbol_mem (-m))
    (dyadicEllipticSymbol_neg_mul m)
  have hquant : (dyadicParadiffCalculus 1 zero_lt_one).quantize m (dyadicEllipticSymbol m) =
      dyadicMulOp (dyadicEllipticSymbol m) := by ext u j; simp
  rw [← hquant]
  exact hasParadiffBicharPropagation_of_isLeftParametrixMod hΦ₀ hPQ (by simp) hδ₀ hs

/-- Negative non-tautology counterexample for `HasParadiffBicharPropagation`: on
`prodExtendedSobolevScale dyadicSeqScale dyadicSeqScale`, the zero operator violates
paradifferential propagation along a switching flow whenever $0 < \delta_0$ and
$s_{\min} + \delta_0 \le s_{\max}$. -/
theorem not_hasParadiffBicharPropagation_zero_prodDyadic
    {m sMin sMax δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hgap : sMin + δ₀ ≤ sMax) :
    ¬ HasParadiffBicharPropagation
        (prodExtendedSobolevScale dyadicSeqScale dyadicSeqScale)
        (fun t q ↦ if t = 0 then q else Sum.inl 0) m sMin sMax δ₀ 0 := by
  intro hprop
  let S2 := prodExtendedSobolevScale dyadicSeqScale dyadicSeqScale
  let v : ℕ → ℂ := dyadicCeilingSolution (δ₀ / 2) sMin
  have hv_mem : dyadicSeqScale.MemExtendedSobolev sMin v :=
    dyadicSeqScale.memExtendedSobolev_mono (by linarith) (dyadicCeilingSolution_mem_ceiling _ _)
  have hv_wf_ne : dyadicSeqScale.wavefrontSet (sMin + δ₀) v ≠ ∅ := fun hemp ↦
    dyadicCeilingSolution_not_mem_above (δ₀ / 2) sMin (θ := δ₀) (by linarith) <| by
      rw [add_comm]; exact (dyadicSeqScale.wavefrontSet_eq_empty_iff_memExtendedSobolev _ _).mp hemp
  obtain ⟨q₁, hq₁⟩ := Set.nonempty_iff_ne_empty.mpr hv_wf_ne
  have hreach : BicharReachesBackward (fun t q ↦ if t = 0 then q else Sum.inl 0)
      ({Sum.inr q₁} : Set (ℕ ⊕ ℕ)) (Set.range Sum.inl) Set.univ := fun q hq ↦ by
    rw [Set.mem_singleton_iff.mp hq]
    refine ⟨1, zero_le_one, ?_, fun _ _ ↦ trivial⟩
    have hne : (-1 : ℝ) ≠ 0 := by norm_num
    change (if (-1 : ℝ) = 0 then Sum.inr q₁ else Sum.inl 0) ∈ Set.range Sum.inl
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]; exact ⟨0, rfl⟩
  let u : (ℕ → ℂ) × (ℕ → ℂ) := (0, v)
  have huU : Disjoint (S2.wavefrontSet (sMin + δ₀) u) (Set.range Sum.inl) := by
    rw [Set.disjoint_iff]; rintro _ ⟨hx_wf, ⟨k, rfl⟩⟩; simp [S2, u] at hx_wf
  have hu₀ : Disjoint (S2.wavefrontSet sMin u) Set.univ := by
    simp [S2, u, (dyadicSeqScale.wavefrontSet_eq_empty_iff_memExtendedSobolev _ _).mpr hv_mem]
  have hdisjW := hprop.disjoint_wavefrontSet_step hreach le_rfl hgap u (by simp) huU hu₀
  exact Set.disjoint_left.mp hdisjW (by simp [u, hq₁]) (Set.mem_singleton _)

private noncomputable def dyadicModeZeroProj : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) :=
  (Finsupp.lsingle (R := ℂ) 0).comp (Finsupp.lapply 0)

private noncomputable def dyadicModeCoupledEscape : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) :=
  (Finsupp.lsingle (R := ℂ) 0).comp (Finsupp.lapply 0 + Complex.I • Finsupp.lapply 1) +
    (Finsupp.lsingle (R := ℂ) 1).comp ((-Complex.I) • Finsupp.lapply 0)

private lemma inner_dyadic_single_left (k : ℕ) (c : ℂ) (y : ℕ →₀ ℂ) :
    inner ℂ (dyadicEnergyScale.embed (Finsupp.single k c)) (dyadicEnergyScale.embed y) =
      starRingEnd ℂ c * y k := by
  rw [dyadicEnergyScale_embed, lp.inner_eq_tsum, tsum_eq_single k]
  · simp [RCLike.inner_apply, mul_comm]
  · intro j hjk
    change inner ℂ ((Finsupp.single k c : ℕ →₀ ℂ) j) (y j) = 0
    rw [Finsupp.single_eq_of_ne hjk, inner_zero_left]

private lemma inner_dyadic_single_right (x : ℕ →₀ ℂ) (k : ℕ) (c : ℂ) :
    inner ℂ (dyadicEnergyScale.embed x) (dyadicEnergyScale.embed (Finsupp.single k c)) =
      starRingEnd ℂ (x k) * c := by
  rw [← inner_conj_symm, inner_dyadic_single_left]; simp [mul_comm]

-- Non-vacuity witness on `dyadicEnergyScale`: exhibits non-commuting self-adjoint operators
-- `P, A` on `ℕ →₀ ℂ` (`[P, A] u₀ ≠ 0`) and `B` with `B u₀ ≠ 0` satisfying all hypotheses of
-- `SobolevEnergyScale.exists_pos_commutator_bound`.
private theorem exists_nontrivial_pos_commutator_witness :
    ∃ (P Pstar A : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ))
      (B E₀ G : (ℕ →₀ ℂ) →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (u₀ : ℕ →₀ ℂ),
      B u₀ ≠ 0 ∧ (P.comp A - A.comp P) u₀ ≠ 0 ∧
      (∀ x y, inner ℂ (dyadicEnergyScale.embed x) (dyadicEnergyScale.embed (P y)) =
        inner ℂ (dyadicEnergyScale.embed (Pstar x)) (dyadicEnergyScale.embed y)) ∧
      (∀ x y, inner ℂ (dyadicEnergyScale.embed x) (dyadicEnergyScale.embed (A y)) =
        inner ℂ (dyadicEnergyScale.embed (A x)) (dyadicEnergyScale.embed y)) ∧
      (∀ u, (1 : ℝ) * ‖B u‖ ^ 2 - 0 * ‖E₀ u‖ ^ 2 - 1 * ‖G u‖ ^ 2 -
          1 * dyadicEnergyScale.sobolevNorm 0 u ^ 2 ≤
        -(inner ℂ (dyadicEnergyScale.embed u)
          (Complex.I • dyadicEnergyScale.embed ((P.comp A - A.comp P) u))).re) ∧
      (∀ u, ‖inner ℂ (dyadicEnergyScale.embed (A u)) (dyadicEnergyScale.embed (P u))‖ ≤
        1 * ‖B u‖ * ‖G u‖ + 1 * ‖G u‖ * dyadicEnergyScale.sobolevNorm 0 u +
          0 * dyadicEnergyScale.sobolevNorm 0 u ^ 2) ∧
      (∀ u, |(inner ℂ (dyadicEnergyScale.embed u)
          (Complex.I • dyadicEnergyScale.embed ((P - Pstar) (A u)))).re| ≤
        ((1 : ℝ) / 2) * ‖B u‖ ^ 2 + 0 * ‖E₀ u‖ ^ 2 +
          0 * dyadicEnergyScale.sobolevNorm 0 u ^ 2) := by
  let P := dyadicModeZeroProj
  let A := dyadicModeCoupledEscape
  let B := dyadicEnergyScale.embed.comp P
  let u₀ : ℕ →₀ ℂ := Finsupp.single 0 1
  have hP : ∀ u : ℕ →₀ ℂ, P u = Finsupp.single 0 (u 0) := fun _ ↦ rfl
  have hA : ∀ u : ℕ →₀ ℂ, A u =
      Finsupp.single 0 (u 0 + Complex.I * u 1) + Finsupp.single 1 (-Complex.I * u 0) :=
    fun u ↦ by simp [A, dyadicModeCoupledEscape]
  have hB : ∀ u : ℕ →₀ ℂ, ‖B u‖ = ‖u 0‖ := fun u ↦ by
    change ‖dyadicEnergyScale.embed (Finsupp.single 0 (u 0))‖ = ‖u 0‖
    rw [← dyadicEnergyScale.sobolevNorm_zero_apply, dyadicEnergyScale_sobolevNorm,
      dyadicSobolevSeminorm_single]; simp
  have hu1 : ∀ u : ℕ →₀ ℂ, ‖u 1‖ ≤ dyadicEnergyScale.sobolevNorm 0 u := fun u ↦ by
    rw [dyadicEnergyScale.sobolevNorm_zero_apply, dyadicEnergyScale_embed]
    by_cases h1 : (1 : ℕ) ∈ u.support
    · exact le_of_sq_le_sq ((Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) h1).trans_eq
        (norm_sq_dyadicEmbed u).symm) (norm_nonneg _)
    · rw [Finsupp.notMem_support_iff.mp h1, norm_zero]; exact norm_nonneg _
  refine ⟨P, P, A, B, 0, B, u₀, fun h0 ↦ ?_, fun h0 ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_,
    fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · have hn : ‖B u₀‖ = 0 := by rw [h0, norm_zero]
    rw [hB u₀] at hn; simp [u₀] at hn
  · have heval : ((P.comp A - A.comp P) u₀) 1 = 0 := by rw [h0]; rfl
    simp [LinearMap.sub_apply, LinearMap.comp_apply, hP, hA, u₀] at heval
  · rw [hP, hP, inner_dyadic_single_right, inner_dyadic_single_left]
  · rw [hA, hA, map_add, map_add, inner_add_right, inner_add_left, inner_dyadic_single_right,
      inner_dyadic_single_right, inner_dyadic_single_left, inner_dyadic_single_left]
    simp only [map_add, map_mul, map_neg, Complex.conj_I]; ring
  · have hcomm_u : (P.comp A - A.comp P) u =
        Finsupp.single 0 (Complex.I * u 1) + Finsupp.single 1 (Complex.I * u 0) := by
      have hPA : P (A u) = Finsupp.single 0 (u 0 + Complex.I * u 1) := by rw [hP, hA]; simp
      have hAP : A (P u) = Finsupp.single 0 (u 0) + Finsupp.single 1 (-Complex.I * u 0) := by
        rw [hP, hA]; simp
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, hPA, hAP]; ext j
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hj1 : j = 1
        · subst hj1; simp
        · simp [Finsupp.single_eq_of_ne hj0, Finsupp.single_eq_of_ne hj1]
    rw [hcomm_u, map_add, smul_add, inner_add_right, ← map_smul, ← map_smul, Finsupp.smul_single,
      Finsupp.smul_single, smul_eq_mul, smul_eq_mul, inner_dyadic_single_right,
      inner_dyadic_single_right]
    have hI2 : ∀ z : ℂ, Complex.I * (Complex.I * z) = -z := fun z ↦ by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rw [hI2, hI2, Complex.add_re]
    have hre : ((starRingEnd ℂ (u 0) * -u 1).re + (starRingEnd ℂ (u 1) * -u 0).re) =
        -2 * (starRingEnd ℂ (u 0) * u 1).re := by
      have hc : starRingEnd ℂ (u 1) * u 0 = starRingEnd ℂ (starRingEnd ℂ (u 0) * u 1) := by
        simp [mul_comm]
      rw [mul_neg, mul_neg, hc, Complex.neg_re, Complex.neg_re, Complex.conj_re]; ring
    have hcs : -(starRingEnd ℂ (u 0) * u 1).re ≤ ‖u 0‖ * ‖u 1‖ :=
      ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans_eq
        (by rw [norm_mul, RCLike.norm_conj])
    have hsum_sq : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 ≤ dyadicEnergyScale.sobolevNorm 0 u ^ 2 := by
      rw [dyadicEnergyScale.sobolevNorm_zero_apply, dyadicEnergyScale_embed, norm_sq_dyadicEmbed]
      classical
      rw [show ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = ∑ j ∈ ({0, 1} : Finset ℕ), ‖u j‖ ^ 2 by simp]
      exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun _ _ _ ↦ sq_nonneg _).trans_eq (Finset.sum_subset Finset.subset_union_right
        fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.mp hj]).symm
    nlinarith [sq_nonneg (‖u 0‖ - ‖u 1‖), hB u, hre]
  · rw [hP, inner_dyadic_single_right, hA]
    have hAu0 : (Finsupp.single 0 (u 0 + Complex.I * u 1) +
        Finsupp.single 1 (-Complex.I * u 0) : ℕ →₀ ℂ) 0 = u 0 + Complex.I * u 1 := by simp
    rw [hAu0, map_add, add_mul]
    calc ‖starRingEnd ℂ (u 0) * u 0 + starRingEnd ℂ (Complex.I * u 1) * u 0‖
        ≤ ‖starRingEnd ℂ (u 0) * u 0‖ + ‖starRingEnd ℂ (Complex.I * u 1) * u 0‖ := norm_add_le _ _
      _ = ‖u 0‖ * ‖u 0‖ + ‖u 0‖ * ‖u 1‖ := by
          rw [norm_mul, RCLike.norm_conj, norm_mul, RCLike.norm_conj, norm_mul,
            Complex.norm_I, one_mul, mul_comm ‖u 1‖ ‖u 0‖]
      _ ≤ 1 * ‖B u‖ * ‖B u‖ + 1 * ‖B u‖ * dyadicEnergyScale.sobolevNorm 0 u +
            0 * dyadicEnergyScale.sobolevNorm 0 u ^ 2 := by
          rw [hB u]; nlinarith [hu1 u, norm_nonneg (u 0)]
  · rw [show (P - P) (A u) = 0 by rw [LinearMap.sub_apply, sub_self], map_zero, smul_zero,
      inner_zero_right, Complex.zero_re, abs_zero]
    positivity

end DyadicWitnesses

/-! ### 1D Transport Duhamel Formula, $C^{3/2}$ Ceiling Example, and Stationary Non-Propagation -/

section TransportAndCeiling

/-- **Exact one-dimensional transport Duhamel formula**: if $a, f : \mathbb{R} \to \mathbb{C}$ are
continuous and $u : \mathbb{R} \to \mathbb{C}$ satisfies $u'(x) + a(x) u(x) = f(x)$ for all
$x \in \mathbb{R}$, then
$u(x) = \exp(-\int_{x_0}^x a(\tau)\,d\tau) u(x_0) + \int_{x_0}^x \exp(-\int_y^x a(\tau)\,d\tau)
f(y)\,dy$. -/
theorem transport_duhamel_eq {a f u : ℝ → ℂ} (ha : Continuous a) (hf : Continuous f)
    (hu : ∀ x : ℝ, HasDerivAt u (f x - a x * u x) x) (x₀ x : ℝ) :
    u x = Complex.exp (-∫ τ in x₀..x, a τ) * u x₀ +
      ∫ y in x₀..x, Complex.exp (-∫ τ in y..x, a τ) * f y := by
  let A : ℝ → ℂ := fun y ↦ ∫ τ in x₀..y, a τ
  have hA_deriv : ∀ y : ℝ, HasDerivAt A (a y) y :=
    fun y ↦ (ha.integral_hasStrictDerivAt x₀ y).hasDerivAt
  have hA_cont : Continuous A := Differentiable.continuous fun y ↦ (hA_deriv y).differentiableAt
  let g : ℝ → ℂ := fun y ↦ Complex.exp (A y) * u y
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (Complex.exp (A y) * f y) y := fun y ↦ by
    convert ((hA_deriv y).cexp).mul (hu y) using 1; ring
  have hg'_cont : Continuous (fun y ↦ Complex.exp (A y) * f y) :=
    (Complex.continuous_exp.comp hA_cont).mul hf
  have hftc : ∫ y in x₀..x, Complex.exp (A y) * f y = g x - g x₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hg_deriv y)
      (hg'_cont.intervalIntegrable x₀ x)
  have hmul : Complex.exp (-A x) * (g x - g x₀) = u x - Complex.exp (-A x) * u x₀ := by
    have hg0 : g x₀ = u x₀ := by simp [g, A]
    have hexp0 : Complex.exp (-A x) * g x = u x := by
      dsimp only [g]; rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [hg0, mul_sub, hexp0]
  have hint : Complex.exp (-A x) * ∫ y in x₀..x, Complex.exp (A y) * f y =
      ∫ y in x₀..x, Complex.exp (-∫ τ in y..x, a τ) * f y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hadj : A y + ∫ τ in y..x, a τ = A x :=
      intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable x₀ y)
        (ha.intervalIntegrable y x)
    rw [← mul_assoc, ← Complex.exp_add, show -A x + A y = -∫ τ in y..x, a τ by rw [← hadj]; ring]
  rw [← hftc, hint] at hmul
  calc u x = Complex.exp (-A x) * u x₀ + (u x - Complex.exp (-A x) * u x₀) := by ring
    _ = Complex.exp (-∫ τ in x₀..x, a τ) * u x₀ +
          ∫ y in x₀..x, Complex.exp (-∫ τ in y..x, a τ) * f y := by rw [← hmul]

/-- **$C^{k+1}$ regularity propagation for 1D transport equations**: if $a, f \in C^k(\mathbb{R})$
($k \in \mathbb{N}$) and $u' + a u = f$ on $\mathbb{R}$, then $u \in C^{k+1}(\mathbb{R})$. -/
theorem contDiff_succ_of_transport {a f u : ℝ → ℂ} {k : ℕ}
    (ha : ContDiff ℝ k a) (hf : ContDiff ℝ k f)
    (hu : ∀ x : ℝ, HasDerivAt u (f x - a x * u x) x) :
    ContDiff ℝ (k + 1 : ℕ) u := by
  have hu_diff : Differentiable ℝ u := fun x ↦ (hu x).differentiableAt
  have hderiv_eq : deriv u = fun x ↦ f x - a x * u x := funext fun x ↦ (hu x).deriv
  induction k with
  | zero =>
    rw [Nat.zero_add, Nat.cast_one, contDiff_one_iff_deriv, hderiv_eq]
    exact ⟨hu_diff, hf.continuous.sub (ha.continuous.mul hu_diff.continuous)⟩
  | succ n ih =>
    have hn_le : ((n : ℕ) : ℕ∞ω) ≤ ((n + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_succ n
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv, hderiv_eq]
    exact ⟨hu_diff, by simp, hf.sub (ha.mul (ih (ha.of_le hn_le) (hf.of_le hn_le)))⟩

/-- Limited-regularity $C^{3/2}$ transport coefficient $a(x) = |x|^{3/2}$ on $\mathbb{R}$. -/
noncomputable def holderThreeHalvesCoeff (x : ℝ) : ℝ := |x| ^ (3 / 2 : ℝ)

/-- Pointwise evaluation `holderThreeHalvesCoeff x = |x| ^ (3 / 2)`. -/
lemma holderThreeHalvesCoeff_apply (x : ℝ) :
    holderThreeHalvesCoeff x = |x| ^ (3 / 2 : ℝ) := by rfl

/-- Functional definition of `holderThreeHalvesCoeff`. -/
lemma holderThreeHalvesCoeff_def :
    holderThreeHalvesCoeff = fun x : ℝ ↦ |x| ^ (3 / 2 : ℝ) := by rfl

/-- Value $a(0) = 0$ of `holderThreeHalvesCoeff` at the origin. -/
@[simp]
lemma holderThreeHalvesCoeff_zero : holderThreeHalvesCoeff 0 = 0 := by
  rw [holderThreeHalvesCoeff_apply, abs_zero, Real.zero_rpow (by norm_num)]

/-- Nonnegativity $0 \le a(x)$ of `holderThreeHalvesCoeff`. -/
lemma holderThreeHalvesCoeff_nonneg (x : ℝ) : 0 ≤ holderThreeHalvesCoeff x := by
  rw [holderThreeHalvesCoeff_apply]; positivity

/-- Evenness $a(-x) = a(x)$ of `holderThreeHalvesCoeff`. -/
@[simp]
lemma holderThreeHalvesCoeff_neg (x : ℝ) :
    holderThreeHalvesCoeff (-x) = holderThreeHalvesCoeff x := by
  rw [holderThreeHalvesCoeff_apply, holderThreeHalvesCoeff_apply, abs_neg]

/-- Continuity of `holderThreeHalvesCoeff` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_holderThreeHalvesCoeff : Continuous holderThreeHalvesCoeff := by
  rw [holderThreeHalvesCoeff_def]
  exact continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)

/-- Complex-valued lift $x \mapsto (|x|^{3/2} : \mathbb{C})$ of `holderThreeHalvesCoeff`. -/
noncomputable def holderThreeHalvesComplexCoeff (x : ℝ) : ℂ := (holderThreeHalvesCoeff x : ℂ)

/-- Pointwise evaluation `holderThreeHalvesComplexCoeff x = (holderThreeHalvesCoeff x : ℂ)`. -/
lemma holderThreeHalvesComplexCoeff_apply (x : ℝ) :
    holderThreeHalvesComplexCoeff x = (holderThreeHalvesCoeff x : ℂ) := by rfl

/-- Functional definition of `holderThreeHalvesComplexCoeff`. -/
lemma holderThreeHalvesComplexCoeff_def :
    holderThreeHalvesComplexCoeff = fun x : ℝ ↦ (holderThreeHalvesCoeff x : ℂ) := by rfl

/-- Value $a(0) = 0$ of `holderThreeHalvesComplexCoeff` at the origin. -/
@[simp]
lemma holderThreeHalvesComplexCoeff_zero : holderThreeHalvesComplexCoeff 0 = 0 := by
  rw [holderThreeHalvesComplexCoeff_apply, holderThreeHalvesCoeff_zero, Complex.ofReal_zero]

/-- Continuity of `holderThreeHalvesComplexCoeff` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_holderThreeHalvesComplexCoeff : Continuous holderThreeHalvesComplexCoeff := by
  rw [holderThreeHalvesComplexCoeff_def]
  exact Complex.continuous_ofReal.comp continuous_holderThreeHalvesCoeff

/-- Homogeneous transport solution $u(x) = \exp(-\frac{2}{5} x |x|^{3/2}) =
\exp(-\int_0^x |\tau|^{3/2}\,d\tau)$ associated to `holderThreeHalvesCoeff`. -/
noncomputable def holderThreeHalvesTransportSol (x : ℝ) : ℝ :=
  Real.exp (-(2 / 5 : ℝ) * x * |x| ^ (3 / 2 : ℝ))

/-- Pointwise evaluation of `holderThreeHalvesTransportSol`. -/
lemma holderThreeHalvesTransportSol_apply (x : ℝ) :
    holderThreeHalvesTransportSol x = Real.exp (-(2 / 5 : ℝ) * x * |x| ^ (3 / 2 : ℝ)) := by rfl

/-- Functional definition of `holderThreeHalvesTransportSol`. -/
lemma holderThreeHalvesTransportSol_def :
    holderThreeHalvesTransportSol =
      fun x : ℝ ↦ Real.exp (-(2 / 5 : ℝ) * x * |x| ^ (3 / 2 : ℝ)) := by rfl

/-- Initial value $u(0) = 1$ of `holderThreeHalvesTransportSol` at the origin. -/
@[simp]
lemma holderThreeHalvesTransportSol_zero : holderThreeHalvesTransportSol 0 = 1 := by
  rw [holderThreeHalvesTransportSol_apply]; simp

/-- Strict positivity $0 < u(x)$ of `holderThreeHalvesTransportSol`. -/
lemma holderThreeHalvesTransportSol_pos (x : ℝ) : 0 < holderThreeHalvesTransportSol x := by
  rw [holderThreeHalvesTransportSol_apply]; exact Real.exp_pos _

/-- Continuity of `holderThreeHalvesTransportSol` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_holderThreeHalvesTransportSol : Continuous holderThreeHalvesTransportSol := by
  rw [holderThreeHalvesTransportSol_def]
  exact Real.continuous_exp.comp
    ((continuous_const.mul continuous_id).mul
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)))

private lemma abs_rpow_three_halves_eq_mul_sqrt (x : ℝ) :
    |x| ^ (3 / 2 : ℝ) = |x| * Real.sqrt |x| := by
  by_cases hx : x = 0
  · subst hx; norm_num
  · rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (abs_pos.mpr hx), Real.rpow_one]

private lemma hasDerivAt_holderThreeHalvesCoeff (x : ℝ) :
    HasDerivAt holderThreeHalvesCoeff
      ((3 / 2 : ℝ) * (Real.sqrt (max 0 x) - Real.sqrt (max 0 (-x)))) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hneg_id : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id' x).neg
    have h1 := hneg_id.rpow_const (p := (3 / 2 : ℝ)) (Or.inl (by linarith))
    have heq : (fun y : ℝ ↦ (-y) ^ (3 / 2 : ℝ)) =ᶠ[𝓝 x] holderThreeHalvesCoeff := by
      filter_upwards [Iio_mem_nhds hx] with y hy; rw [holderThreeHalvesCoeff_apply, abs_of_neg hy]
    refine (h1.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    rw [max_eq_left hx.le, max_eq_right (by linarith : (0 : ℝ) ≤ -x), Real.sqrt_zero, zero_sub,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero, holderThreeHalvesCoeff_zero]
    rw [show (3 / 2 : ℝ) * (Real.sqrt (max 0 (0 : ℝ)) - Real.sqrt (max 0 (-(0 : ℝ)))) = 0 by simp]
    have h1 : Continuous (fun t : ℝ ↦ Real.sqrt (max 0 t) - Real.sqrt (max 0 (-t))) := by fun_prop
    have ht0 : Filter.Tendsto (fun t : ℝ ↦ Real.sqrt (max 0 t) - Real.sqrt (max 0 (-t)))
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using (h1.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine ht0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := ht
    change Real.sqrt (max 0 t) - Real.sqrt (max 0 (-t)) = t⁻¹ • (holderThreeHalvesCoeff (0 + t) - 0)
    rw [zero_add, sub_zero, holderThreeHalvesCoeff_apply, abs_rpow_three_halves_eq_mul_sqrt,
      smul_eq_mul]
    rcases lt_or_gt_of_ne ht_ne with hneg | hpos
    · rw [max_eq_left hneg.le, max_eq_right (by linarith : (0 : ℝ) ≤ -t), abs_of_neg hneg,
        Real.sqrt_zero, zero_sub]; field_simp [ht_ne]
    · rw [max_eq_right hpos.le, max_eq_left (by linarith : -t ≤ 0), abs_of_pos hpos,
        Real.sqrt_zero, sub_zero]; field_simp [ht_ne]
  · have h1 := (hasDerivAt_id' x).rpow_const (p := (3 / 2 : ℝ)) (Or.inl hx.ne')
    have heq : (fun y : ℝ ↦ y ^ (3 / 2 : ℝ)) =ᶠ[𝓝 x] holderThreeHalvesCoeff := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; rw [holderThreeHalvesCoeff_apply, abs_of_pos hy]
    refine (h1.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    rw [max_eq_right hx.le, max_eq_left (by linarith : -x ≤ 0), Real.sqrt_zero, sub_zero,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring

private lemma hasDerivAt_holderThreeHalvesPrimitive (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (2 / 5 : ℝ) * y * |y| ^ (3 / 2 : ℝ))
      (holderThreeHalvesCoeff x) x := by
  have hprod := ((hasDerivAt_id' x).const_mul (2 / 5 : ℝ)).mul (hasDerivAt_holderThreeHalvesCoeff x)
  have hfn : ((fun y : ℝ ↦ (2 / 5 : ℝ) * y) * holderThreeHalvesCoeff) =
      fun y : ℝ ↦ (2 / 5 : ℝ) * y * |y| ^ (3 / 2 : ℝ) := by ext y; rfl
  rw [hfn] at hprod
  refine hprod.congr_deriv ?_
  rw [holderThreeHalvesCoeff_apply, abs_rpow_three_halves_eq_mul_sqrt]
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_right hx, max_eq_left (by linarith : -x ≤ 0), abs_of_nonneg hx, Real.sqrt_zero,
      sub_zero]; ring
  · rw [max_eq_left hx.le, max_eq_right (by linarith : (0 : ℝ) ≤ -x), abs_of_neg hx,
      Real.sqrt_zero, zero_sub]; ring

/-- Closed-form primitive $\int_0^x |\tau|^{3/2}\,d\tau = \frac{2}{5} x |x|^{3/2}$. -/
theorem integral_holderThreeHalvesCoeff (x : ℝ) :
    ∫ τ in (0 : ℝ)..x, holderThreeHalvesCoeff τ = (2 / 5 : ℝ) * x * |x| ^ (3 / 2 : ℝ) := by
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := x) (fun y _ ↦ hasDerivAt_holderThreeHalvesPrimitive y)
    (continuous_holderThreeHalvesCoeff.intervalIntegrable 0 x)

/-- Exact homogeneous 1D transport equation $u'(x) = -|x|^{3/2} u(x)$ satisfied everywhere on
$\mathbb{R}$ by `holderThreeHalvesTransportSol`. -/
theorem hasDerivAt_holderThreeHalvesTransportSol (x : ℝ) :
    HasDerivAt holderThreeHalvesTransportSol
      (-holderThreeHalvesCoeff x * holderThreeHalvesTransportSol x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -((2 / 5 : ℝ) * y * |y| ^ (3 / 2 : ℝ)))
      (-holderThreeHalvesCoeff x) x := (hasDerivAt_holderThreeHalvesPrimitive x).neg
  have h2 := h1.exp
  have hfn : (fun y : ℝ ↦ Real.exp (-((2 / 5 : ℝ) * y * |y| ^ (3 / 2 : ℝ)))) =
      holderThreeHalvesTransportSol := by ext y; rw [holderThreeHalvesTransportSol_apply]; ring_nf
  rw [hfn] at h2
  exact h2.congr_deriv (by rw [holderThreeHalvesTransportSol_apply]; ring_nf)

/-- Complex-valued homogeneous transport equation $u'(x) = 0 - a(x) u(x)$ satisfied everywhere on
$\mathbb{R}$ by $x \mapsto (\mathrm{holderThreeHalvesTransportSol}(x) : \mathbb{C})$. -/
theorem hasDerivAt_holderThreeHalvesComplexSol (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (holderThreeHalvesTransportSol y : ℂ))
      (0 - holderThreeHalvesComplexCoeff x * (holderThreeHalvesTransportSol x : ℂ)) x := by
  refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_holderThreeHalvesTransportSol x)).congr_deriv ?_
  change (((-holderThreeHalvesCoeff x * holderThreeHalvesTransportSol x : ℝ) : ℂ)) =
    0 - holderThreeHalvesComplexCoeff x * (holderThreeHalvesTransportSol x : ℂ)
  push_cast [holderThreeHalvesComplexCoeff_apply]; ring

/-- Global $C^1(\mathbb{R})$ regularity of $a(x) = |x|^{3/2}$. -/
@[fun_prop]
theorem contDiff_one_holderThreeHalvesCoeff : ContDiff ℝ 1 holderThreeHalvesCoeff := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_holderThreeHalvesCoeff x).differentiableAt, ?_⟩
  rw [show deriv holderThreeHalvesCoeff =
      fun x ↦ (3 / 2 : ℝ) * (Real.sqrt (max 0 x) - Real.sqrt (max 0 (-x))) from
      funext fun x ↦ (hasDerivAt_holderThreeHalvesCoeff x).deriv]
  fun_prop

/-- Upstream $C^\infty$ smoothness of `holderThreeHalvesTransportSol` on $(-\infty, 0)$. -/
theorem contDiffOn_holderThreeHalvesTransportSol_Iio :
    ContDiffOn ℝ ∞ holderThreeHalvesTransportSol (Set.Iio 0) := by
  have h2 : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (-x) ^ (3 / 2 : ℝ)) (Set.Iio 0) :=
    contDiffOn_id.neg.rpow_const_of_ne fun x hx ↦ by dsimp; linarith [Set.mem_Iio.mp hx]
  have h3 : ContDiffOn ℝ ∞ (fun x : ℝ ↦ Real.exp (-(2 / 5 : ℝ) * x * (-x) ^ (3 / 2 : ℝ)))
      (Set.Iio 0) := ((contDiffOn_const.mul contDiffOn_id).mul h2).exp
  exact h3.congr fun x hx ↦ by rw [holderThreeHalvesTransportSol_apply, abs_of_neg hx]

/-- Global $C^2(\mathbb{R})$ regularity of `holderThreeHalvesTransportSol` on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_two_holderThreeHalvesTransportSol :
    ContDiff ℝ 2 holderThreeHalvesTransportSol := by
  have hdiff : Differentiable ℝ holderThreeHalvesTransportSol :=
    fun x ↦ (hasDerivAt_holderThreeHalvesTransportSol x).differentiableAt
  have hderiv_eq : deriv holderThreeHalvesTransportSol =
      fun x ↦ -holderThreeHalvesCoeff x * holderThreeHalvesTransportSol x :=
    funext fun x ↦ (hasDerivAt_holderThreeHalvesTransportSol x).deriv
  have hc1 : ContDiff ℝ 1 holderThreeHalvesTransportSol := by
    rw [contDiff_one_iff_deriv, hderiv_eq]
    exact ⟨hdiff, contDiff_one_holderThreeHalvesCoeff.continuous.neg.mul hdiff.continuous⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, hderiv_eq]
  exact ⟨hdiff, by simp, contDiff_one_holderThreeHalvesCoeff.neg.mul hc1⟩

private lemma iteratedDeriv_two_holderThreeHalvesTransportSol_eq :
    iteratedDeriv 2 holderThreeHalvesTransportSol = fun x : ℝ ↦
      (-((3 / 2 : ℝ) * (Real.sqrt (max 0 x) - Real.sqrt (max 0 (-x)))) +
        holderThreeHalvesCoeff x ^ 2) * holderThreeHalvesTransportSol x := by
  have hd1 : deriv holderThreeHalvesTransportSol =
      fun x ↦ -holderThreeHalvesCoeff x * holderThreeHalvesTransportSol x :=
    funext fun x ↦ (hasDerivAt_holderThreeHalvesTransportSol x).deriv
  have hd2_at : ∀ x : ℝ, HasDerivAt (deriv holderThreeHalvesTransportSol)
      ((-((3 / 2 : ℝ) * (Real.sqrt (max 0 x) - Real.sqrt (max 0 (-x)))) +
        holderThreeHalvesCoeff x ^ 2) * holderThreeHalvesTransportSol x) x := fun x ↦ by
    have hneg_c : HasDerivAt (fun y ↦ -holderThreeHalvesCoeff y)
        (-((3 / 2 : ℝ) * (Real.sqrt (max 0 x) - Real.sqrt (max 0 (-x))))) x :=
      (hasDerivAt_holderThreeHalvesCoeff x).neg
    have hprod := hneg_c.mul (hasDerivAt_holderThreeHalvesTransportSol x)
    have hfn : ((fun y ↦ -holderThreeHalvesCoeff y) * holderThreeHalvesTransportSol) =
        deriv holderThreeHalvesTransportSol := hd1.symm
    rw [hfn] at hprod; exact hprod.congr_deriv (by ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact funext fun x ↦ (hd2_at x).deriv

/-- Non-differentiability of $u''$ at $x = 0$ for `holderThreeHalvesTransportSol`, witnessing the
limited-regularity propagation ceiling under $a(x) = |x|^{3/2}$. -/
theorem not_differentiableAt_iteratedDeriv_two_holderThreeHalvesTransportSol :
    ¬ DifferentiableAt ℝ (iteratedDeriv 2 holderThreeHalvesTransportSol) 0 := by
  let f2 : ℝ → ℝ := fun x ↦
    (-((3 / 2 : ℝ) * (Real.sqrt (max 0 x) - Real.sqrt (max 0 (-x)))) +
      holderThreeHalvesCoeff x ^ 2) * holderThreeHalvesTransportSol x
  -- Step 1: Identify `iteratedDeriv 2` with `f2` and assume differentiability at `0`.
  intro hdiff; rw [iteratedDeriv_two_holderThreeHalvesTransportSol_eq] at hdiff
  have hL := hdiff.hasDerivAt
  set L := deriv f2 0
  rw [hasDerivAt_iff_tendsto_slope_zero] at hL
  -- Step 2: Bound difference quotients along `x_n = (n + 1)^{-2} → 0⁺`.
  let xseq : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1) ^ 2)⁻¹
  have hx_pos : ∀ n : ℕ, 0 < xseq n := fun n ↦ by dsimp [xseq]; positivity
  have hx_tendsto : Filter.Tendsto xseq Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
      ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)),
      Filter.Eventually.of_forall fun n ↦ (hx_pos n).ne'⟩
  have hcomp := hL.comp hx_tendsto
  have hbound : ∀ n : ℕ, 2 ≤ n →
      (xseq n)⁻¹ • (f2 (0 + xseq n) - f2 0) ≤ -((n : ℝ) * Real.exp (-1)) := by
    intro n hn
    have hxp : 0 < xseq n := hx_pos n
    have hx_le_one : xseq n ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hsqrt_x : Real.sqrt (xseq n) = ((n : ℝ) + 1)⁻¹ := by
      dsimp [xseq]; rw [Real.sqrt_inv, Real.sqrt_sq (by positivity)]
    have hcoeff_sq : holderThreeHalvesCoeff (xseq n) ^ 2 = (xseq n) ^ 3 := by
      rw [holderThreeHalvesCoeff_apply, abs_of_pos hxp, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hxp.le, show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hsol_ge : Real.exp (-1) ≤ holderThreeHalvesTransportSol (xseq n) := by
      rw [holderThreeHalvesTransportSol_apply, abs_of_pos hxp]; refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_le_mul_of_nonneg_left
        (Real.rpow_le_one hxp.le hx_le_one (by norm_num : (0 : ℝ) ≤ 3 / 2)) hxp.le]
    have hf2_0 : f2 0 = 0 := by simp [f2]
    rw [hf2_0, sub_zero, zero_add, smul_eq_mul]
    dsimp only [f2]
    rw [max_eq_right hxp.le, max_eq_left (by linarith : -xseq n ≤ 0), Real.sqrt_zero, sub_zero,
      hsqrt_x, hcoeff_sq]
    have hpre : (xseq n)⁻¹ * (-((3 / 2 : ℝ) * ((n : ℝ) + 1)⁻¹) + xseq n ^ 3) =
        -(3 / 2 : ℝ) * ((n : ℝ) + 1) + (xseq n) ^ 2 := by
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp [xseq]; field_simp [hne]
    rw [← mul_assoc, hpre]
    have hx2_le : xseq n ^ 2 ≤ 1 := by nlinarith [hxp]
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    calc (-(3 / 2 : ℝ) * ((n : ℝ) + 1) + xseq n ^ 2) * holderThreeHalvesTransportSol (xseq n)
        ≤ (-(3 / 2 : ℝ) * ((n : ℝ) + 1) + xseq n ^ 2) * Real.exp (-1) :=
          mul_le_mul_of_nonpos_left hsol_ge (by linarith)
      _ ≤ (-(n : ℝ)) * Real.exp (-1) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _ = -((n : ℝ) * Real.exp (-1)) := by ring
  -- Step 3: Derive a contradiction between convergence to `L` and the `-n * exp (-1)` upper bound.
  have hev_gt := hcomp.eventually (Ioi_mem_nhds (by linarith : L - 1 < L))
  have hev_n : ∀ᶠ n : ℕ in Filter.atTop, (-(L - 1) + 1) / Real.exp (-1) < (n : ℝ) :=
    (Filter.tendsto_atTop.mp tendsto_natCast_atTop_atTop
      (((-(L - 1) + 1) / Real.exp (-1)) + 1)).mono fun _ hn ↦ by linarith
  rcases (hev_gt.and (hev_n.and (Filter.eventually_ge_atTop 2))).exists with ⟨n, hgt, hn_big, hn2⟩
  have hle := hbound n hn2
  have hlt := (div_lt_iff₀ (Real.exp_pos (-1))).mp hn_big
  change L - 1 < (xseq n)⁻¹ • (f2 (0 + xseq n) - f2 0) at hgt
  linarith

/-- Sharp limited-regularity propagation ceiling: `holderThreeHalvesTransportSol` does not belong to
$C^3(\mathbb{R})$. -/
theorem not_contDiff_three_holderThreeHalvesTransportSol :
    ¬ ContDiff ℝ 3 holderThreeHalvesTransportSol := fun h ↦
  not_differentiableAt_iteratedDeriv_two_holderThreeHalvesTransportSol
    ((h.differentiable_iteratedDeriv 2 (by norm_num)) 0)

/-- Packaged $C^{3/2}$ transport ceiling theorem: exhibits $a \in C^1(\mathbb{R})$ and
$u : \mathbb{R} \to \mathbb{R}$ solving $u' + a u = 0$ such that $u$ is $C^\infty$ on $(-\infty, 0)$
and globally $C^2(\mathbb{R})$, yet $u''$ is not differentiable at $0$ and $u \notin
C^3(\mathbb{R})$. -/
theorem exists_contDiff_one_transport_not_contDiff_three :
    ∃ a u : ℝ → ℝ,
      ContDiff ℝ 1 a ∧ (∀ x : ℝ, HasDerivAt u (-a x * u x) x) ∧
      ContDiffOn ℝ ∞ u (Set.Iio 0) ∧ ContDiff ℝ 2 u ∧
      ¬ DifferentiableAt ℝ (iteratedDeriv 2 u) 0 ∧ ¬ ContDiff ℝ 3 u :=
  ⟨holderThreeHalvesCoeff, holderThreeHalvesTransportSol,
    contDiff_one_holderThreeHalvesCoeff, hasDerivAt_holderThreeHalvesTransportSol,
    contDiffOn_holderThreeHalvesTransportSol_Iio, contDiff_two_holderThreeHalvesTransportSol,
    not_differentiableAt_iteratedDeriv_two_holderThreeHalvesTransportSol,
    not_contDiff_three_holderThreeHalvesTransportSol⟩

/-- Stationary phase-space flow $\Phi_{\mathrm{stat}}(t, x) = x$. -/
def stationaryFlow {Phase : Type*} (_t : ℝ) (q : Phase) : Phase := q

/-- Pointwise evaluation `stationaryFlow t q = q`. -/
lemma stationaryFlow_apply {Phase : Type*} (t : ℝ) (q : Phase) :
    stationaryFlow t q = q := by rfl

/-- Functional definition of `stationaryFlow`. -/
lemma stationaryFlow_def {Phase : Type*} :
    stationaryFlow (Phase := Phase) = fun _ q ↦ q := by rfl

/-- Failure of backward reachability from $\{0\}$ to $\{-1\}$ along `stationaryFlow` on
$\mathbb{R}$. -/
theorem not_bicharReachesBackward_stationaryFlow_zero_neg_one :
    ¬ BicharReachesBackward stationaryFlow ({0} : Set ℝ) {-1} Set.univ := by
  intro hreach
  rcases hreach 0 (Set.mem_singleton 0) with ⟨t, _, hU, _⟩
  rw [stationaryFlow_apply, Set.mem_singleton_iff] at hU; norm_num at hU

/-- Heaviside step function $u(x) = \mathbf{1}_{[0, \infty)}(x) \in \mathbb{C}$ witnessing failure
of smoothness propagation under a stationary vector field. -/
noncomputable def stationaryStepFun (x : ℝ) : ℂ := if 0 ≤ x then 1 else 0

/-- Evaluation of `stationaryStepFun` on nonnegative inputs `0 ≤ x`. -/
@[simp, grind =]
lemma stationaryStepFun_of_nonneg {x : ℝ} (hx : 0 ≤ x) : stationaryStepFun x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)

/-- Evaluation of `stationaryStepFun` on strictly negative inputs `x < 0`. -/
@[simp, grind =]
lemma stationaryStepFun_of_neg {x : ℝ} (hx : x < 0) : stationaryStepFun x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)

/-- Piecewise functional definition of `stationaryStepFun`. -/
lemma stationaryStepFun_def :
    stationaryStepFun = fun x : ℝ ↦ if 0 ≤ x then (1 : ℂ) else 0 := by rfl

/-- Upstream $C^\infty$ smoothness of `stationaryStepFun` on $(-\infty, 0)$. -/
theorem contDiffOn_stationaryStepFun_Iio : ContDiffOn ℝ ∞ stationaryStepFun (Set.Iio 0) :=
  (contDiffOn_const (c := (0 : ℂ))).congr fun _ hx ↦ stationaryStepFun_of_neg hx

/-- Discontinuity of `stationaryStepFun` at $x = 0$. -/
theorem not_continuousAt_stationaryStepFun_zero : ¬ ContinuousAt stationaryStepFun 0 := by
  intro hcont
  let xseq : ℕ → ℝ := fun n ↦ -(((n : ℝ) + 1)⁻¹)
  have hx_tendsto : Filter.Tendsto xseq Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using h1.neg
  have hf_eq : stationaryStepFun ∘ xseq = fun _ : ℕ ↦ (0 : ℂ) :=
    funext fun _ ↦ stationaryStepFun_of_neg (neg_neg_of_pos (by positivity))
  have ht1 := hcont.tendsto.comp hx_tendsto
  rw [hf_eq, stationaryStepFun_of_nonneg le_rfl] at ht1
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht1)

/-- Packaged stationary-flow non-propagation contrast: $\{0\}$ does not reach $\{-1\}$ along
`stationaryFlow`, and `stationaryStepFun` satisfies $0 \cdot u = 0$ and is $C^\infty$ on
$(-\infty, 0)$ while failing continuity at $x_1 = 0$. -/
theorem exists_stationaryFlow_nonpropagation :
    ¬ BicharReachesBackward stationaryFlow ({0} : Set ℝ) {-1} Set.univ ∧
      ∃ u : ℝ → ℂ, (0 : ℂ) • u = 0 ∧ ContDiffOn ℝ ∞ u (Set.Iio 0) ∧ ¬ ContinuousAt u 0 :=
  ⟨not_bicharReachesBackward_stationaryFlow_zero_neg_one,
    ⟨stationaryStepFun, zero_smul ℂ stationaryStepFun,
      contDiffOn_stationaryStepFun_Iio, not_continuousAt_stationaryStepFun_zero⟩⟩

end TransportAndCeiling

end PaperLib.Microlocal
