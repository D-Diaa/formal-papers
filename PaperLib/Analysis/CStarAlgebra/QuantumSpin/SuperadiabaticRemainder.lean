/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.StretchedLiebRobinson
public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.SuperadiabaticRecursion
public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.SwitchingPoly
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction

import PaperLib.Analysis.CStarAlgebra.QuantumSpin.MatrixExpDuhamel
import PaperLib.Analysis.CStarAlgebra.QuantumSpin.QuasiLocalDecomposition
import PaperLib.Analysis.CStarAlgebra.QuantumSpin.SltAlgebra
import PaperLib.Analysis.CStarAlgebra.QuantumSpin.SuperadiabaticSltBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Superadiabatic Remainder Decomposition, Commutation, and SLT Bounds

Decomposition of the superadiabatic remainder `R_rem(u)` into high-order switching remainders
(`d_ε ≥ N + 1` and `d_η ≥ K`) and unit-interval conjugation averages of the `N`-th order Duhamel
tails, continuity and local Hamiltonian reconstruction of `R_rem`, ground-state commutation of
`R_exact(u) - R_rem(u)`, and uniform volume-independent `(1, p' / 2)`-SLT norm bounds under
standard Lean axioms.

## Main definitions

* `PaperLib.QuantumSpin.superadiabaticWRemEps`, `PaperLib.QuantumSpin.superadiabaticWRemEta`,
  `PaperLib.QuantumSpin.superadiabaticTailH0Poly`, `PaperLib.QuantumSpin.superadiabaticTailVPoly`,
  `PaperLib.QuantumSpin.superadiabaticTailIPoly`: remainder and Duhamel-tail switching polynomials.
* `PaperLib.QuantumSpin.superadiabaticRRemInteraction`, `PaperLib.QuantumSpin.superadiabaticRRem`:
  quasi-local interaction and full-lattice matrix representation of the superadiabatic remainder.

## Main results

* `PaperLib.QuantumSpin.mem_superadiabaticWAll`, `PaperLib.QuantumSpin.mem_superadiabaticWRemEps`,
  `PaperLib.QuantumSpin.mem_superadiabaticWRemEta`,
  `PaperLib.QuantumSpin.evalInterPoly_superadiabaticWRemEta_eq_zero`,
  `PaperLib.QuantumSpin.mem_superadiabaticTailH0Poly`,
  `PaperLib.QuantumSpin.mem_superadiabaticTailVPoly`,
  `PaperLib.QuantumSpin.mem_superadiabaticTailIPoly`: membership, degree, and boundary vanishing
  invariants for the remainder and tail polynomials.
* `PaperLib.QuantumSpin.continuous_superadiabaticRRem`,
  `PaperLib.QuantumSpin.superadiabaticRRem_eq_localHamiltonian`: continuity and local Hamiltonian
  reconstruction of `superadiabaticRRem`.
* `PaperLib.QuantumSpin.commute_R_exact_sub_superadiabaticRRem`: exact cancellation and ground-state
  commutation of `R_exact - R_rem`.
* `PaperLib.QuantumSpin.sltInteractionNorm_superadiabaticRRemInteraction_le`: uniform
  volume-independent `(1, p' / 2)`-SLT norm bounds on `superadiabaticRRemInteraction`.

## References

* J. Henheik and T. Wessel, *Response Theory for Locally Gapped Systems*,
  J. Stat. Phys. 193 (2026), no. 10, Article 151.
* S. Teufel, *Non-equilibrium almost-stationary states and linear response for gapped quantum
  systems*, Comm. Math. Phys. 373 (2020), 621–653.
* S. Bachmann, W. De Roeck, and M. Fraas, *The Adiabatic Theorem and Linear Response Theory for
  Extended Quantum Systems*, Comm. Math. Phys. 361 (2018), 997–1027.
-/

public section

noncomputable section

open Complex Finset Matrix MeasureTheory NormedSpace SimpleGraph QuantumSpin TauCeti.QuantumSpin
open scoped Matrix Matrix.Norms.L2Operator

namespace PaperLib.QuantumSpin

/-! ### 1. Remainder Polynomials and Membership Invariants -/

section RemainderPolys

/-- `ε`-degree remainder terms of `W_all` with `N + 1 ≤ t.epsDeg`. -/
@[expose] def superadiabaticWRemEps {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) : SwitchingPoly L S K :=
  (superadiabaticWAll G Φ₀ ΦV w N K).filter fun t => decide (N + 1 ≤ t.epsDeg)

/-- `η`-degree remainder terms of `W_all` with `t.epsDeg ≤ N` and `K ≤ t.etaDeg`. -/
@[expose] def superadiabaticWRemEta {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) : SwitchingPoly L S K :=
  (superadiabaticWAll G Φ₀ ΦV w N K).filter fun t => decide (t.epsDeg ≤ N ∧ K ≤ t.etaDeg)

/-- Taylor-remainder `H₀`-commutator polynomial `(-i)^N ad_{S_all}^N(i [Φ₀, S_all])`. -/
@[expose] def superadiabaticTailH0Poly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) : SwitchingPoly L S K :=
  let S_all := superadiabaticSAll G Φ₀ ΦV w N K
  iterNegICommPoly (fun _ : Fin N => S_all) (iCommPhi0Poly Φ₀ S_all)

/-- Taylor-remainder perturbation polynomial `(-i)^N ad_{S_all}^N(ε f V)`. -/
@[expose] def superadiabaticTailVPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) : SwitchingPoly L S K :=
  iterNegICommPoly (fun _ : Fin N => superadiabaticSAll G Φ₀ ΦV w N K) [baseVTerm ΦV]

/-- Taylor-remainder derivative polynomial `(-i)^N ad_{S_all}^N(η S_all')`. -/
@[expose] def superadiabaticTailIPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) : SwitchingPoly L S K :=
  let S_all := superadiabaticSAll G Φ₀ ΦV w N K
  iterNegICommPoly (fun _ : Fin N => S_all) (cleanZeroCoeff (shiftEtaPoly (derivPoly S_all)))

private def RemGoodTerm {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K) : Prop :=
  t.IsAdmissible ∧ t.HasDerivLeEta ∧ ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg

private lemma remGoodTerm_SAll {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ) (N K : ℕ) :
    ∀ s ∈ superadiabaticSAll G Φ₀ ΦV w N K, RemGoodTerm s := fun s hs =>
  let h := mem_superadiabaticSAll G Φ₀ ΦV w N K s hs
  ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

private lemma remGoodTerm_scalePoly {L S : Type*} {K : ℕ} (c : ℝ) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, RemGoodTerm t) : ∀ t ∈ scalePoly c P, RemGoodTerm t := fun _ ht =>
  let ⟨s, hs, h⟩ := mem_scalePoly_iff.mp ht
  h ▸ ⟨⟨(hP s hs).1.posEps, (hP s hs).1.posDeriv, (hP s hs).1.strictDerivOfEtaPos,
    (hP s hs).1.zeroDerivAtEtaZero⟩, (hP s hs).2⟩

private lemma remGoodTerm_iCommPhi0Poly {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (Φ₀ : Interaction ℂ L S) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, RemGoodTerm t) : ∀ t ∈ iCommPhi0Poly Φ₀ P, RemGoodTerm t := fun _ ht =>
  let ⟨s, hs, h⟩ := mem_iCommPhi0Poly_iff.mp ht
  h ▸ ⟨⟨(hP s hs).1.posEps, (hP s hs).1.posDeriv, (hP s hs).1.strictDerivOfEtaPos,
    (hP s hs).1.zeroDerivAtEtaZero⟩, (hP s hs).2⟩

private lemma remGoodTerm_iterNegICommPoly {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {K k : ℕ} {P : Fin k → SwitchingPoly L S K} {Q : SwitchingPoly L S K}
    (hP : ∀ j, ∀ p ∈ P j, RemGoodTerm p) (hQ : ∀ q ∈ Q, RemGoodTerm q) :
    ∀ t ∈ iterNegICommPoly P Q, RemGoodTerm t := fun t ht =>
  ⟨isAdmissible_iterNegICommPoly (fun j p hp => (hP j p hp).1) (fun q hq => (hQ q hq).1) t ht,
    hasDerivLeEta_iterNegICommPoly (fun j p hp => (hP j p hp).2.1)
      (fun q hq => (hQ q hq).2.1) t ht,
    sum_derivDeg_le_epsDeg_iterNegICommPoly (fun j p hp => (hP j p hp).2.2)
      (fun q hq => (hQ q hq).2.2) t ht⟩

private lemma remGoodTerm_cleanDeriv {L S : Type*} {K : ℕ} {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, RemGoodTerm t) :
    ∀ t ∈ cleanZeroCoeff (shiftEtaPoly (derivPoly P)), RemGoodTerm t := fun t ht =>
  ⟨isAdmissible_shiftEtaPoly_derivPoly (fun s hs => (hP s hs).1) t
      (mem_cleanZeroCoeff_iff.mp ht).1,
    hasDerivLeEta_cleanZeroCoeff_shiftEtaPoly_derivPoly (fun s hs => (hP s hs).2.1) t ht,
    sum_derivDeg_le_epsDeg_cleanZeroCoeff_shiftEtaPoly_derivPoly (fun s hs => (hP s hs).2.2) t ht⟩

private lemma remGoodTerm_flatten_map {L S : Type*} {K : ℕ} {α : Type*} (l : List α)
    (g : α → SwitchingPoly L S K) (hg : ∀ a ∈ l, ∀ t ∈ g a, RemGoodTerm t) :
    ∀ t ∈ (l.map g).flatten, RemGoodTerm t := fun t ht => by
  obtain ⟨_, hl, htl⟩ := List.mem_flatten.mp ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
  exact hg a ha t htl

private lemma remGoodTerm_WH0Builder {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (Φ₀ : Interaction ℂ L S) (N : ℕ) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, RemGoodTerm t) :
    ∀ t ∈ superadiabaticWH0Builder Φ₀ N P, RemGoodTerm t := by
  rw [superadiabaticWH0Builder_eq]
  exact remGoodTerm_flatten_map _ _ fun _ _ =>
    remGoodTerm_scalePoly _
      (remGoodTerm_iterNegICommPoly (fun _ => hP) (remGoodTerm_iCommPhi0Poly Φ₀ hP))

private lemma remGoodTerm_WVBuilder {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (ΦV : Interaction ℂ L S) (N : ℕ) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, RemGoodTerm t) :
    ∀ t ∈ superadiabaticWVBuilder ΦV N P, RemGoodTerm t := by
  rw [superadiabaticWVBuilder_eq]
  exact remGoodTerm_flatten_map _ _ fun _ _ =>
    remGoodTerm_scalePoly _ (remGoodTerm_iterNegICommPoly (fun _ => hP) fun q hq => by
      rw [List.mem_singleton.mp hq]
      exact ⟨isAdmissible_baseVTerm ΦV, hasDerivLeEta_baseVTerm ΦV,
        sum_derivDeg_le_epsDeg_baseVTerm ΦV⟩)

private lemma remGoodTerm_WIBuilder {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (N : ℕ) {P_S P_D : SwitchingPoly L S K}
    (hS : ∀ t ∈ P_S, RemGoodTerm t) (hD : ∀ t ∈ P_D, RemGoodTerm t) :
    ∀ t ∈ superadiabaticWIBuilder N P_S P_D, RemGoodTerm t := by
  rw [superadiabaticWIBuilder_eq]
  exact remGoodTerm_flatten_map _ _ fun _ _ =>
    remGoodTerm_scalePoly _ (remGoodTerm_iterNegICommPoly (fun _ => hS) hD)

theorem mem_superadiabaticWAll {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) :
    ∀ t ∈ superadiabaticWAll G Φ₀ ΦV w N K,
      1 ≤ t.epsDeg ∧ t.IsAdmissible ∧ t.HasDerivLeEta ∧
        ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg := fun t ht => by
  have hS := remGoodTerm_SAll G Φ₀ ΦV w N K
  have hg : RemGoodTerm t := by
    rw [superadiabaticWAll_eq] at ht
    rcases List.mem_append.mp ht with h1 | hWI
    · rcases List.mem_append.mp h1 with hH0 | hV
      · exact remGoodTerm_WH0Builder Φ₀ N hS t hH0
      · exact remGoodTerm_WVBuilder ΦV N hS t hV
    · exact remGoodTerm_WIBuilder N hS (remGoodTerm_cleanDeriv hS) t hWI
  exact ⟨hg.1.posEps, hg⟩

theorem mem_superadiabaticWRemEps {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) :
    ∀ t ∈ superadiabaticWRemEps G Φ₀ ΦV w N K,
      N + 1 ≤ t.epsDeg ∧ t.IsAdmissible ∧ t.HasDerivLeEta ∧
        ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg := fun t ht => by
  rw [superadiabaticWRemEps, List.mem_filter] at ht
  exact ⟨of_decide_eq_true ht.2, (mem_superadiabaticWAll G Φ₀ ΦV w N K t ht.1).2⟩

theorem mem_superadiabaticWRemEta {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) :
    ∀ t ∈ superadiabaticWRemEta G Φ₀ ΦV w N K,
      1 ≤ t.epsDeg ∧ t.epsDeg ≤ N ∧ K ≤ t.etaDeg ∧ t.IsAdmissible ∧ t.HasDerivLeEta ∧
        ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg := fun t ht => by
  rw [superadiabaticWRemEta, List.mem_filter] at ht
  have hd : t.epsDeg ≤ N ∧ K ≤ t.etaDeg := of_decide_eq_true ht.2
  exact ⟨(mem_superadiabaticWAll G Φ₀ ΦV w N K t ht.1).1, hd.1, hd.2,
    (mem_superadiabaticWAll G Φ₀ ΦV w N K t ht.1).2⟩

theorem evalInterPoly_superadiabaticWRemEta_eq_zero {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S)
    (w : ℝ → ℝ) (N : ℕ) {K : ℕ} (hK : 1 ≤ K) {f : ℝ → ℝ}
    (hf1 : ∀ r : ℝ, 0 ≤ r → f r = 1) (ε η : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    evalInterPoly (superadiabaticWRemEta G Φ₀ ΦV w N K) f ε η u = zeroInteraction :=
  evalInterPoly_eq_zero_of_nonneg_of_posEta _ hf1 (fun t ht =>
    let h := mem_superadiabaticWRemEta G Φ₀ ΦV w N K t ht
    h.2.2.2.1.strictDerivOfEtaPos (hK.trans h.2.2.1)) ε η hu

private lemma epsDeg_add_ge_of_mem_iterNegICommPoly {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} :
    ∀ {k : ℕ} {P : Fin k → SwitchingPoly L S K} {Q : SwitchingPoly L S K},
      (∀ j, ∀ p ∈ P j, 1 ≤ p.epsDeg) → (∀ q ∈ Q, 1 ≤ q.epsDeg) →
      ∀ t ∈ iterNegICommPoly P Q, k + 1 ≤ t.epsDeg
  | 0, _, _, _, hQ, t, ht => by rw [iterNegICommPoly_zero] at ht; exact hQ t ht
  | m + 1, _, _, hP, hQ, t, ht => by
      rw [iterNegICommPoly_succ] at ht
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_negICommPoly_iff.mp ht
      have hp1 := hP (Fin.last m) p hp
      have hq1 := epsDeg_add_ge_of_mem_iterNegICommPoly (fun j => hP j.castSucc) hQ q hq
      rw [SwitchingTerm.negIComm_epsDeg]
      omega

private lemma etaDeg_pos_of_mem_iterNegICommPoly {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} :
    ∀ {k : ℕ} {P : Fin k → SwitchingPoly L S K} {Q : SwitchingPoly L S K},
      (∀ q ∈ Q, 1 ≤ q.etaDeg) → ∀ t ∈ iterNegICommPoly P Q, 1 ≤ t.etaDeg
  | 0, _, _, hQ, t, ht => by rw [iterNegICommPoly_zero] at ht; exact hQ t ht
  | _ + 1, _, _, hQ, t, ht => by
      rw [iterNegICommPoly_succ] at ht
      obtain ⟨p, _, q, hq, rfl⟩ := mem_negICommPoly_iff.mp ht
      have hq1 := etaDeg_pos_of_mem_iterNegICommPoly hQ q hq
      rw [SwitchingTerm.negIComm_etaDeg]
      omega

theorem mem_superadiabaticTailH0Poly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) :
    ∀ t ∈ superadiabaticTailH0Poly G Φ₀ ΦV w N K,
      N + 1 ≤ t.epsDeg ∧ t.IsAdmissible ∧ t.HasDerivLeEta ∧
        ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg := fun t ht => by
  have hS := remGoodTerm_SAll G Φ₀ ΦV w N K
  have hS1 : ∀ s ∈ superadiabaticSAll G Φ₀ ΦV w N K, 1 ≤ s.epsDeg := fun s hs => (hS s hs).1.posEps
  have hQ1 : ∀ q ∈ iCommPhi0Poly Φ₀ (superadiabaticSAll G Φ₀ ΦV w N K), 1 ≤ q.epsDeg :=
    fun q hq => let ⟨s, hs, h⟩ := mem_iCommPhi0Poly_iff.mp hq; h ▸ hS1 s hs
  exact ⟨epsDeg_add_ge_of_mem_iterNegICommPoly (fun _ => hS1) hQ1 t ht,
    remGoodTerm_iterNegICommPoly (fun _ => hS) (remGoodTerm_iCommPhi0Poly Φ₀ hS) t ht⟩

theorem mem_superadiabaticTailVPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) :
    ∀ t ∈ superadiabaticTailVPoly G Φ₀ ΦV w N K,
      N + 1 ≤ t.epsDeg ∧ t.IsAdmissible ∧ t.HasDerivLeEta ∧
        ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg := fun t ht => by
  have hS := remGoodTerm_SAll G Φ₀ ΦV w N K
  have hS1 : ∀ s ∈ superadiabaticSAll G Φ₀ ΦV w N K, 1 ≤ s.epsDeg := fun s hs => (hS s hs).1.posEps
  have hV : ∀ q ∈ ([baseVTerm (K := K) ΦV] : SwitchingPoly L S K), RemGoodTerm q := fun q hq => by
    rw [List.mem_singleton.mp hq]
    exact ⟨isAdmissible_baseVTerm ΦV, hasDerivLeEta_baseVTerm ΦV,
      sum_derivDeg_le_epsDeg_baseVTerm ΦV⟩
  exact ⟨epsDeg_add_ge_of_mem_iterNegICommPoly (fun _ => hS1) (fun q hq => (hV q hq).1.posEps) t ht,
    remGoodTerm_iterNegICommPoly (fun _ => hS) hV t ht⟩

theorem mem_superadiabaticTailIPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) :
    ∀ t ∈ superadiabaticTailIPoly G Φ₀ ΦV w N K,
      N + 1 ≤ t.epsDeg ∧ 1 ≤ t.etaDeg ∧ t.IsAdmissible ∧ t.HasDerivLeEta ∧
        ∑ j : Fin (K + 1), t.derivDeg j ≤ t.epsDeg := fun t ht => by
  have hS := remGoodTerm_SAll G Φ₀ ΦV w N K
  have hS1 : ∀ s ∈ superadiabaticSAll G Φ₀ ΦV w N K, 1 ≤ s.epsDeg := fun s hs => (hS s hs).1.posEps
  have hD := remGoodTerm_cleanDeriv hS
  have hD_eta : ∀ q ∈ cleanZeroCoeff (shiftEtaPoly (derivPoly (superadiabaticSAll G Φ₀ ΦV w N K))),
      1 ≤ q.etaDeg := fun q hq => etaDeg_pos_of_mem_shiftEtaPoly (mem_cleanZeroCoeff_iff.mp hq).1
  exact ⟨epsDeg_add_ge_of_mem_iterNegICommPoly (fun _ => hS1) (fun q hq => (hD q hq).1.posEps) t ht,
    etaDeg_pos_of_mem_iterNegICommPoly hD_eta t ht,
      remGoodTerm_iterNegICommPoly (fun _ => hS) hD t ht⟩

end RemainderPolys

/-! ### 2. Superadiabatic Remainder, Continuity, and Ground-State Commutation -/

section RemainderAndCommutation

/-- Quasi-local interaction decomposition of the superadiabatic remainder `R_rem`. -/
@[expose] def superadiabaticRRemInteraction {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S)
    (w : ℝ → ℝ) (N K : ℕ) (f : ℝ → ℝ) (ε η u : ℝ) : Interaction ℂ L S :=
  let S_all := superadiabaticSAll G Φ₀ ΦV w N K
  let S_op := evalHamPoly S_all f ε η u
  let hS_herm := isHermitian_evalHamPoly S_all f ε η u
  let φ_H0 : ℝ → ℝ := fun τ => (1 - τ) ^ N / (N.factorial : ℝ)
  let φ_V : ℝ → ℝ := fun τ => (1 - τ) ^ (N - 1) / ((N - 1).factorial : ℝ)
  let I_w := addInteraction
    (evalInterPoly (superadiabaticWRemEps G Φ₀ ΦV w N K) f ε η u)
    (evalInterPoly (superadiabaticWRemEta G Φ₀ ΦV w N K) f ε η u)
  let I_H0I := conjAvgInteraction G S_op hS_herm φ_H0
    (addInteraction
      (evalInterPoly (superadiabaticTailH0Poly G Φ₀ ΦV w N K) f ε η u)
      (evalInterPoly (superadiabaticTailIPoly G Φ₀ ΦV w N K) f ε η u))
  let I_V := conjAvgInteraction G S_op hS_herm φ_V
    (evalInterPoly (superadiabaticTailVPoly G Φ₀ ΦV w N K) f ε η u)
  addInteraction I_w (addInteraction I_H0I I_V)

/-- Matrix evaluation of the superadiabatic remainder `R_rem(u)`. -/
@[expose] def superadiabaticRRem {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) (f : ℝ → ℝ) (ε η u : ℝ) :
    Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ :=
  let S_op := evalHamPoly (superadiabaticSAll G Φ₀ ΦV w N K) f ε η u
  let φ_H0 : ℝ → ℝ := fun τ => (1 - τ) ^ N / (N.factorial : ℝ)
  let φ_V : ℝ → ℝ := fun τ => (1 - τ) ^ (N - 1) / ((N - 1).factorial : ℝ)
  (evalHamPoly (superadiabaticWRemEps G Φ₀ ΦV w N K) f ε η u +
    evalHamPoly (superadiabaticWRemEta G Φ₀ ΦV w N K) f ε η u) +
    (conjAvgMat S_op φ_H0
      (evalHamPoly (superadiabaticTailH0Poly G Φ₀ ΦV w N K) f ε η u +
        evalHamPoly (superadiabaticTailIPoly G Φ₀ ΦV w N K) f ε η u) +
      conjAvgMat S_op φ_V
        (evalHamPoly (superadiabaticTailVPoly G Φ₀ ΦV w N K) f ε η u))

private lemma continuous_remainder_weight (m : ℕ) :
    Continuous fun τ : ℝ => (1 - τ) ^ m / (m.factorial : ℝ) :=
  ((continuous_const.sub continuous_id).pow m).div_const _

@[fun_prop]
theorem continuous_superadiabaticRRem {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    (N K : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ K f) (ε η : ℝ) :
    Continuous fun u : ℝ => superadiabaticRRem G Φ₀ ΦV w N K f ε η u :=
  ((continuous_evalHamPoly _ hf ε η).add (continuous_evalHamPoly _ hf ε η)).add
    ((continuous_conjAvgMat_comp (continuous_evalHamPoly _ hf ε η)
      ((continuous_evalHamPoly _ hf ε η).add (continuous_evalHamPoly _ hf ε η))
      (continuous_remainder_weight N)).add
      (continuous_conjAvgMat_comp (continuous_evalHamPoly _ hf ε η)
        (continuous_evalHamPoly _ hf ε η) (continuous_remainder_weight (N - 1))))

theorem superadiabaticRRem_eq_localHamiltonian {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L) (hG : G.Connected)
    (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ) (N K : ℕ) (f : ℝ → ℝ) (ε η u : ℝ) :
    superadiabaticRRem G Φ₀ ΦV w N K f ε η u =
      (superadiabaticRRemInteraction G Φ₀ ΦV w N K f ε η u).localHamiltonian Finset.univ := by
  dsimp only [superadiabaticRRem, superadiabaticRRemInteraction]
  rw [localHamiltonian_addInteraction, localHamiltonian_addInteraction,
    localHamiltonian_addInteraction,
    localHamiltonian_conjAvgInteraction G hG _ _ (continuous_remainder_weight N),
    localHamiltonian_addInteraction,
    localHamiltonian_conjAvgInteraction G hG _ _ (continuous_remainder_weight (N - 1))]
  rfl

private lemma iComm_eq_neg_i_adMat {ι : Type*} [Fintype ι] (S H : Matrix ι ι ℂ) :
    Complex.I • (H * S - S * H) = (-Complex.I) • adMat S 1 H := by
  rw [adMat_succ, adMat_zero, neg_smul, ← smul_neg, neg_sub]

private lemma iterCommMat_adMat {ι : Type*} [Fintype ι] (S H : Matrix ι ι ℂ) :
    ∀ m n : ℕ, iterCommMat (fun _ : Fin m => S) (adMat S n H) = adMat S (m + n) H
  | 0, n => by simp [iterCommMat_zero]
  | m + 1, n => by rw [iterCommMat_succ, iterCommMat_adMat S H m n, Nat.succ_add, adMat_succ]

private lemma iterCommMat_const_eq_adMat {ι : Type*} [Fintype ι] (S H : Matrix ι ι ℂ) (m : ℕ) :
    iterCommMat (fun _ : Fin m => S) H = adMat S m H := by
  simpa [adMat_zero] using iterCommMat_adMat S H m 0

private lemma adMat_smul_right {ι : Type*} [Fintype ι] (S : Matrix ι ι ℂ)
    (c : ℂ) (O : Matrix ι ι ℂ) : ∀ r : ℕ, adMat S r (c • O) = c • adMat S r O
  | 0 => by simp [adMat_zero]
  | r + 1 => by
      rw [adMat_succ, adMat_succ, adMat_smul_right S c O r, Matrix.mul_smul, Matrix.smul_mul,
        smul_sub]

private lemma evalHamPoly_range_flatten {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (g : ℕ → SwitchingPoly L S K) (f : ℝ → ℝ) (ε η u : ℝ) :
    ∀ m : ℕ, evalHamPoly (((List.range m).map g).flatten) f ε η u =
      ∑ k ∈ Finset.range m, evalHamPoly (g k) f ε η u
  | 0 => by simp [evalHamPoly_nil]
  | m + 1 => by
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, evalHamPoly_append, evalHamPoly_range_flatten g f ε η u m,
        Finset.sum_range_succ]

private lemma evalHamPoly_WH0Builder {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (Φ₀ : Interaction ℂ L S) (N : ℕ) (P_S : SwitchingPoly L S K)
    (f : ℝ → ℝ) (ε η u : ℝ) :
    evalHamPoly (superadiabaticWH0Builder Φ₀ N P_S) f ε η u =
      ∑ k0 ∈ Finset.range (N - 1),
        ((-Complex.I) ^ (k0 + 2) / ((k0 + 2).factorial : ℂ)) •
          adMat (evalHamPoly P_S f ε η u) (k0 + 2) (Φ₀.localHamiltonian Finset.univ) := by
  rw [superadiabaticWH0Builder_eq, evalHamPoly_range_flatten]
  refine Finset.sum_congr rfl fun k0 _ => ?_
  rw [evalHamPoly_scalePoly, evalHamPoly_iterNegICommPoly, evalHamPoly_iCommPhi0Poly,
    iComm_eq_neg_i_adMat, iterCommMat_smul_right, iterCommMat_adMat, smul_smul, smul_smul,
    pow_succ, pow_succ]
  congr 1
  push_cast
  ring

private lemma evalHamPoly_WVBuilder {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (ΦV : Interaction ℂ L S) (N : ℕ) (P_S : SwitchingPoly L S K)
    (f : ℝ → ℝ) (ε η u : ℝ) :
    evalHamPoly (superadiabaticWVBuilder ΦV N P_S) f ε η u =
      ∑ r ∈ Finset.range N, ((-Complex.I) ^ r / (r.factorial : ℂ)) •
        adMat (evalHamPoly P_S f ε η u) r ((ε * f u) • ΦV.localHamiltonian Finset.univ) := by
  rw [superadiabaticWVBuilder_eq, evalHamPoly_range_flatten]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [evalHamPoly_scalePoly, evalHamPoly_iterNegICommPoly, evalHamPoly_baseVTerm,
    iterCommMat_const_eq_adMat, smul_smul, Complex.coe_smul]
  congr 1
  push_cast
  ring

private lemma evalHamPoly_WIBuilder {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (N : ℕ) (P_S P_D : SwitchingPoly L S K)
    (f : ℝ → ℝ) (ε η u : ℝ) :
    evalHamPoly (superadiabaticWIBuilder N P_S P_D) f ε η u =
      ∑ r ∈ Finset.range N, ((-Complex.I) ^ r / ((r + 1).factorial : ℂ)) •
        adMat (evalHamPoly P_S f ε η u) r (evalHamPoly P_D f ε η u) := by
  rw [superadiabaticWIBuilder_eq, evalHamPoly_range_flatten]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [evalHamPoly_scalePoly, evalHamPoly_iterNegICommPoly, iterCommMat_const_eq_adMat, smul_smul]
  congr 1
  push_cast
  ring

private lemma evalHamPoly_double_sum_of_deg {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K N : ℕ} (P : SwitchingPoly L S K) (f : ℝ → ℝ) (ε η u : ℝ)
    (hP : ∀ t ∈ P, 1 ≤ t.epsDeg ∧ t.epsDeg ≤ N ∧ t.etaDeg < K) :
    evalHamPoly P f ε η u =
      ∑ a ∈ Finset.Ico 1 (N + 1), ∑ b ∈ Finset.range K,
        evalHamPoly (P.filter fun t => decide (t.epsDeg = a ∧ t.etaDeg = b)) f ε η u := by
  induction P with
  | nil => simp [evalHamPoly_nil]
  | cons t ts ih =>
      have ht := hP t List.mem_cons_self
      rw [evalHamPoly_cons, ih fun s hs => hP s (List.mem_cons_of_mem t hs)]
      have hsplit : ∀ a b,
          evalHamPoly ((t :: ts).filter fun s => decide (s.epsDeg = a ∧ s.etaDeg = b))
            f ε η u =
          (if a = t.epsDeg ∧ b = t.etaDeg then
            t.scalarVal f ε η u • t.interaction.localHamiltonian Finset.univ else 0) +
          evalHamPoly (ts.filter fun s => decide (s.epsDeg = a ∧ s.etaDeg = b)) f ε η u := by
        intro a b
        rw [List.filter_cons]
        by_cases h : t.epsDeg = a ∧ t.etaDeg = b
        · have h' : a = t.epsDeg ∧ b = t.etaDeg := ⟨h.1.symm, h.2.symm⟩
          rw [ite_eq_left_iff.mpr fun hn => absurd (decide_eq_true h) hn, evalHamPoly_cons,
            ite_eq_left_iff.mpr fun hn => absurd h' hn]
        · have h' : ¬(a = t.epsDeg ∧ b = t.etaDeg) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
          rw [ite_eq_right_iff.mpr fun hn => absurd (of_decide_eq_true hn) h,
            ite_eq_right_iff.mpr fun hn => absurd hn h', zero_add]
      simp only [hsplit, Finset.sum_add_distrib]
      have ha_mem : t.epsDeg ∈ Finset.Ico 1 (N + 1) := Finset.mem_Ico.mpr ⟨ht.1, by omega⟩
      have hb_mem : t.etaDeg ∈ Finset.range K := Finset.mem_range.mpr ht.2.2
      congr 1
      symm
      rw [Finset.sum_eq_single t.epsDeg
          (fun a _ ha => Finset.sum_eq_zero fun b _ => ite_eq_right_iff.mpr fun h => absurd h.1 ha)
          (fun h => absurd ha_mem h),
        Finset.sum_eq_single t.etaDeg
          (fun b _ hb => ite_eq_right_iff.mpr fun h => absurd h.2 hb)
          (fun h => absurd hb_mem h),
        ite_eq_left_iff.mpr fun h => absurd ⟨rfl, rfl⟩ h]

private lemma integral_tail_eq_conjAvgMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_op O : Matrix ι ι ℂ) (m : ℕ) :
    (∫ τ in (0 : ℝ)..1, (((1 - τ) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) •
        (NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_op) * O *
          NormedSpace.exp (((τ : ℂ) * Complex.I) • S_op))) =
      conjAvgMat S_op (fun τ => (1 - τ) ^ m / (m.factorial : ℝ)) O := rfl

theorem commute_R_exact_sub_superadiabaticRRem {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L) (hG : G.Connected)
    (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ) {N K : ℕ} (hN : 1 ≤ N) (_hK : 1 ≤ K)
    (f : ℝ → ℝ) (ε η u : ℝ) {g p₀ : ℝ} (hg : 0 < g) (hcard : 2 ≤ Fintype.card (L → S))
    (hgap : g ≤
      (Φ₀.isHermitian_localHamiltonian Finset.univ).eigenvalues₀
        ⟨Fintype.card (↥(Finset.univ : Finset L) → S) - 2, by
          rw [Fintype.card_fun, Fintype.card_coe, Finset.card_univ]
          have hc := hcard; rw [Fintype.card_fun] at hc; omega⟩ -
      (Φ₀.isHermitian_localHamiltonian Finset.univ).eigenvalues₀
        ⟨Fintype.card (↥(Finset.univ : Finset L) → S) - 1, by
          rw [Fintype.card_fun, Fintype.card_coe, Finset.card_univ]
          have hc := hcard; rw [Fintype.card_fun] at hc; omega⟩)
    (hw_int : MeasureTheory.Integrable w) (hw_mass : (∫ t : ℝ, w t) = 1)
    (hw_supp : ∀ p : ℝ, g < |p| →
      ∫ t : ℝ, Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) * (w t : ℂ) = 0)
    (hp₀ : 0 < p₀) (hdecay : ∃ C > 0, ∀ t : ℝ, |w t| ≤ C * Real.exp (-|t| ^ p₀)) :
    let H₀ := Φ₀.localHamiltonian Finset.univ
    let V := ΦV.localHamiltonian Finset.univ
    let ρ₀ := spectralGroundProj (Φ₀.isHermitian_localHamiltonian Finset.univ)
    let S_all := superadiabaticSAll G Φ₀ ΦV w N K
    let S_u := evalHamPoly S_all f ε η u
    let S'_u := evalHamPoly (derivPoly S_all) f ε η u
    let I_S := ∫ τ in (0 : ℝ)..1,
      NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_u) * S'_u *
        NormedSpace.exp (((τ : ℂ) * Complex.I) • S_u)
    let R_exact :=
      NormedSpace.exp (-Complex.I • S_u) * (H₀ + (ε * f u) • V) *
        NormedSpace.exp (Complex.I • S_u) + (η : ℂ) • I_S
    (R_exact - superadiabaticRRem G Φ₀ ΦV w N K f ε η u) * ρ₀ =
      ρ₀ * (R_exact - superadiabaticRRem G Φ₀ ΦV w N K f ε η u) := by
  intro H₀ V ρ₀ S_all S_u S'_u I_S R_exact
  let hH₀ := Φ₀.isHermitian_localHamiltonian Finset.univ
  let D_all := cleanZeroCoeff (shiftEtaPoly (derivPoly S_all))
  let W_all := superadiabaticWAll G Φ₀ ΦV w N K
  let W_main := W_all.filter fun t => decide (t.epsDeg ≤ N ∧ t.etaDeg < K)
  let φ_H0 : ℝ → ℝ := fun τ => (1 - τ) ^ N / (N.factorial : ℝ)
  let φ_V : ℝ → ℝ := fun τ => (1 - τ) ^ (N - 1) / ((N - 1).factorial : ℝ)
  have hH0_sum :
      (∑ r ∈ Finset.range (N + 1), ((-Complex.I) ^ r / (r.factorial : ℂ)) • adMat S_u r H₀) =
        H₀ + Complex.I • (H₀ * S_u - S_u * H₀) +
          evalHamPoly (superadiabaticWH0Builder Φ₀ N S_all) f ε η u := by
    rw [show N + 1 = (N - 1) + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : ((-Complex.I) ^ 0 / ((0 : ℕ).factorial : ℂ)) • adMat S_u 0 H₀ = H₀ := by
      simp [adMat_zero]
    have h1 : ((-Complex.I) ^ (0 + 1) / ((0 + 1 : ℕ).factorial : ℂ)) • adMat S_u (0 + 1) H₀ =
        Complex.I • (H₀ * S_u - S_u * H₀) := by simp [adMat_succ, adMat_zero, ← smul_neg]
    rw [h0, h1, evalHamPoly_WH0Builder]
    abel
  have hD_eval : evalHamPoly D_all f ε η u = (η : ℂ) • S'_u := by
    dsimp only [D_all, S'_u]
    rw [evalHamPoly_cleanZeroCoeff, evalHamPoly_shiftEtaPoly]
  have hTailH0 : (-Complex.I) ^ (N + 1) • adMat S_u (N + 1) H₀ =
      evalHamPoly (superadiabaticTailH0Poly G Φ₀ ΦV w N K) f ε η u := by
    rw [superadiabaticTailH0Poly, evalHamPoly_iterNegICommPoly, evalHamPoly_iCommPhi0Poly,
      iComm_eq_neg_i_adMat, iterCommMat_smul_right, iterCommMat_adMat, smul_smul, pow_succ]
  have hTailV : (-Complex.I) ^ N • adMat S_u N ((ε * f u) • V) =
      evalHamPoly (superadiabaticTailVPoly G Φ₀ ΦV w N K) f ε η u := by
    rw [superadiabaticTailVPoly, evalHamPoly_iterNegICommPoly, evalHamPoly_baseVTerm,
      iterCommMat_const_eq_adMat, Complex.coe_smul]
  have hTailI : (η : ℂ) • conjAvgMat S_u φ_H0 ((-Complex.I) ^ N • adMat S_u N S'_u) =
      conjAvgMat S_u φ_H0 (evalHamPoly (superadiabaticTailIPoly G Φ₀ ΦV w N K) f ε η u) := by
    rw [← conjAvgMat_smul_right, smul_comm, ← adMat_smul_right, ← hD_eval,
      superadiabaticTailIPoly, evalHamPoly_iterNegICommPoly, iterCommMat_const_eq_adMat]
  have hV_taylor := exp_conj_taylor_integral_remainder S_u ((ε * f u) • V) (N - 1)
  rw [Nat.sub_add_cancel hN] at hV_taylor
  have hI_sum : (η : ℂ) • (∑ r ∈ Finset.range N, ((-Complex.I) ^ r / ((r + 1).factorial : ℂ)) •
        adMat S_u r S'_u) = evalHamPoly (superadiabaticWIBuilder N S_all D_all) f ε η u := by
    rw [Finset.smul_sum, evalHamPoly_WIBuilder]
    exact Finset.sum_congr rfl fun r _ => by rw [smul_comm, ← adMat_smul_right, hD_eval]
  have hR_exp : R_exact =
      H₀ + Complex.I • (H₀ * S_u - S_u * H₀) + evalHamPoly W_all f ε η u +
        (conjAvgMat S_u φ_H0
          (evalHamPoly (superadiabaticTailH0Poly G Φ₀ ΦV w N K) f ε η u +
            evalHamPoly (superadiabaticTailIPoly G Φ₀ ΦV w N K) f ε η u) +
        conjAvgMat S_u φ_V
          (evalHamPoly (superadiabaticTailVPoly G Φ₀ ΦV w N K) f ε η u)) := by
    dsimp only [R_exact, I_S]
    rw [Matrix.mul_add, Matrix.add_mul, exp_conj_taylor_integral_remainder S_u H₀ N, hV_taylor,
      hH0_sum, ← evalHamPoly_WVBuilder ΦV N S_all f ε η u,
      integral_exp_conj_taylor_remainder S_u S'_u N, smul_add, hI_sum,
      integral_tail_eq_conjAvgMat, integral_tail_eq_conjAvgMat, integral_tail_eq_conjAvgMat,
      hTailH0, hTailV, hTailI, conjAvgMat_add_right S_u (continuous_remainder_weight N)]
    dsimp only [W_all]
    rw [superadiabaticWAll_eq, evalHamPoly_append, evalHamPoly_append]
    abel
  have hW_part : evalHamPoly W_all f ε η u =
      evalHamPoly W_main f ε η u +
        (evalHamPoly (superadiabaticWRemEps G Φ₀ ΦV w N K) f ε η u +
          evalHamPoly (superadiabaticWRemEta G Φ₀ ΦV w N K) f ε η u) := by
    rw [← evalHamPoly_filter_add_filter_not W_all (fun t => decide (N + 1 ≤ t.epsDeg)) f ε η u,
      show (W_all.filter fun t => !(decide (N + 1 ≤ t.epsDeg))) =
        W_all.filter fun t => decide (t.epsDeg ≤ N) from by
          congr 1; funext t; by_cases h : t.epsDeg ≤ N <;> simp [h]; omega,
      ← evalHamPoly_filter_add_filter_not (W_all.filter fun t => decide (t.epsDeg ≤ N))
        (fun t => decide (K ≤ t.etaDeg)) f ε η u,
      show ((W_all.filter fun t => decide (t.epsDeg ≤ N)).filter
          fun t => decide (K ≤ t.etaDeg)) = superadiabaticWRemEta G Φ₀ ΦV w N K from by
        rw [superadiabaticWRemEta, List.filter_filter]; congr 1; funext t
        by_cases h1 : t.epsDeg ≤ N <;> by_cases h2 : K ≤ t.etaDeg <;> simp [h1, h2],
      show ((W_all.filter fun t => decide (t.epsDeg ≤ N)).filter
          fun t => !(decide (K ≤ t.etaDeg))) = W_main from by
        dsimp only [W_main]; rw [List.filter_filter]; congr 1; funext t
        by_cases h1 : t.epsDeg ≤ N <;> by_cases h2 : t.etaDeg < K <;> simp [h1, h2]; omega]
    dsimp only [superadiabaticWRemEps]
    abel
  have hW_main_deg : ∀ t ∈ W_main, 1 ≤ t.epsDeg ∧ t.epsDeg ≤ N ∧ t.etaDeg < K := fun t ht => by
    rw [List.mem_filter] at ht
    have hd : t.epsDeg ≤ N ∧ t.etaDeg < K := of_decide_eq_true ht.2
    exact ⟨(mem_superadiabaticWAll G Φ₀ ΦV w N K t ht.1).1, hd.1, hd.2⟩
  have hS_inv_eq : S_u = evalHamPoly (invLiouvillianPoly G H₀ hH₀ w W_main) f ε η u := by
    rw [show S_u = evalHamPoly S_all f ε η u from rfl,
      evalHamPoly_double_sum_of_deg S_all f ε η u (fun t ht =>
        let h := mem_superadiabaticSAll G Φ₀ ΦV w N K t ht; ⟨h.1, h.2.1, h.2.2.1⟩),
      evalHamPoly_double_sum_of_deg (invLiouvillianPoly G H₀ hH₀ w W_main) f ε η u
        (fun t ht => by
          obtain ⟨s, hs, rfl⟩ := mem_invLiouvillianPoly_iff.mp ht
          exact hW_main_deg s hs)]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
    have haN : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp ha).2
    have hbK : b < K := Finset.mem_range.mp hb
    have hS_flt : S_all.filter (fun t => decide (t.epsDeg = a ∧ t.etaDeg = b)) =
        superadiabaticSTable G Φ₀ ΦV w N K a b := by
      dsimp only [S_all]
      rw [superadiabaticSAll_eq, superadiabaticSPrefix_filter_eq]
      simp [ha1, Nat.lt_succ_of_le haN, hbK]
    have hW_flt : W_main.filter (fun t => decide (t.epsDeg = a ∧ t.etaDeg = b)) =
        superadiabaticWTable G Φ₀ ΦV w N K a b := by
      rw [← superadiabaticWAll_filter_eq_superadiabaticWTable G Φ₀ ΦV w hN ha1 haN hbK]
      dsimp only [W_main]
      rw [List.filter_filter]
      congr 1
      funext t
      by_cases h1 : t.epsDeg = a <;> by_cases h2 : t.etaDeg = b <;>
        by_cases h3 : t.epsDeg ≤ N ∧ t.etaDeg < K <;> simp [h1, h2, h3] <;> omega
    rw [invLiouvillianPoly_filter, hS_flt, hW_flt, superadiabaticSTable_eq_invLiouvillianPoly]
  have hcard' : 2 ≤ Fintype.card (↥(Finset.univ : Finset L) → S) := by
    rw [Fintype.card_fun, Fintype.card_coe, Finset.card_univ]
    have hc := hcard
    rw [Fintype.card_fun] at hc
    omega
  rw [show R_exact - superadiabaticRRem G Φ₀ ΦV w N K f ε η u =
      H₀ + (evalHamPoly W_main f ε η u + Complex.I • (H₀ * S_u - S_u * H₀)) from by
        rw [hR_exp, hW_part]; dsimp only [superadiabaticRRem]; abel,
    Matrix.add_mul, Matrix.mul_add, commute_spectralGroundProj_self hH₀]
  congr 1
  rw [hS_inv_eq, evalHamPoly_invLiouvillianPoly G hG H₀ hH₀ hw_int hp₀ hdecay]
  exact commute_add_iComm_invLiouvillian_spectralGroundProj hH₀ (evalHamPoly W_main f ε η u)
    hg hcard' hgap hw_int hw_mass hw_supp hp₀ hdecay

end RemainderAndCommutation

/-! ### 3. Uniform Stretched-Exponential SLT Bounds for `R_rem` -/

section RemainderSltBounds

private lemma abs_remainder_weight_le_one (m : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |(1 - τ) ^ m / (m.factorial : ℝ)| ≤ 1 := by
  have h1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  have h2 : 1 - τ ≤ 1 := sub_le_self 1 hτ.1
  have hpow : (1 - τ) ^ m ≤ 1 := pow_le_one₀ h1 h2
  have hfac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
  have hdiv : (1 - τ) ^ m / (m.factorial : ℝ) ≤ 1 :=
    (div_le_one (zero_lt_one.trans_le hfac)).mpr (hpow.trans hfac)
  rw [abs_of_nonneg (div_nonneg (pow_nonneg h1 m) (zero_le_one.trans hfac))]
  exact hdiv

private lemma epsDeg_le_tailH0 {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ) (N K : ℕ) :
    ∀ t ∈ superadiabaticTailH0Poly G Φ₀ ΦV w N K, t.epsDeg ≤ (N + 1) * N := by
  have hS := mem_superadiabaticSAll G Φ₀ ΦV w N K
  have hS_eps : ∀ s ∈ superadiabaticSAll G Φ₀ ΦV w N K, s.epsDeg ≤ N := fun s hs => (hS s hs).2.1
  have hiC_eps : ∀ s ∈ iCommPhi0Poly Φ₀ (superadiabaticSAll G Φ₀ ΦV w N K), s.epsDeg ≤ N :=
    fun _ hs => let ⟨t, ht, h⟩ := mem_iCommPhi0Poly_iff.mp hs; h ▸ hS_eps t ht
  exact epsDeg_le_of_mem_iterNegICommPoly (fun _ => hS_eps) hiC_eps

private lemma epsDeg_le_tailV {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ)
    {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    ∀ t ∈ superadiabaticTailVPoly G Φ₀ ΦV w N K, t.epsDeg ≤ (N + 1) * N := by
  have hS := mem_superadiabaticSAll G Φ₀ ΦV w N K
  have hS_eps : ∀ s ∈ superadiabaticSAll G Φ₀ ΦV w N K, s.epsDeg ≤ N := fun s hs => (hS s hs).2.1
  have hV_eps : ∀ q ∈ ([baseVTerm (K := K) ΦV] : SwitchingPoly L S K), q.epsDeg ≤ N :=
    fun q hq => by rw [List.mem_singleton.mp hq, baseVTerm_epsDeg]; exact hN
  exact epsDeg_le_of_mem_iterNegICommPoly (fun _ => hS_eps) hV_eps

private lemma epsDeg_le_tailI {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L) (Φ₀ ΦV : Interaction ℂ L S) (w : ℝ → ℝ) (N K : ℕ) :
    ∀ t ∈ superadiabaticTailIPoly G Φ₀ ΦV w N K, t.epsDeg ≤ (N + 1) * N := by
  have hS := mem_superadiabaticSAll G Φ₀ ΦV w N K
  have hS_eps : ∀ s ∈ superadiabaticSAll G Φ₀ ΦV w N K, s.epsDeg ≤ N := fun s hs => (hS s hs).2.1
  have hD_eps : ∀ q ∈ cleanZeroCoeff (shiftEtaPoly
      (derivPoly (superadiabaticSAll G Φ₀ ΦV w N K))), q.epsDeg ≤ N := fun q hq => by
    obtain ⟨s', hs', rfl⟩ := mem_shiftEtaPoly_iff.mp (mem_cleanZeroCoeff_iff.mp hq).1
    obtain ⟨s, hs, _, rfl⟩ := mem_derivPoly_iff.mp hs'
    exact hS_eps s hs
  exact epsDeg_le_of_mem_iterNegICommPoly (fun _ => hS_eps) hD_eps

theorem sltInteractionNorm_superadiabaticRRemInteraction_le.{u, v}
    {D N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) {Cvol b p' p Cint Cswitch : ℝ}
    (hCvol : 0 ≤ Cvol) (hb : 0 < b) (hCint : 0 < Cint)
    (hp'0 : 0 < p') (hp'p : p' < p) (hp1 : p ≤ 1) (hCswitch : 0 ≤ Cswitch)
    {w : ℝ → ℝ} (hw_int : MeasureTheory.Integrable w)
    (hw_decay : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∃ Cw > 0, ∀ t : ℝ, |w t| ≤ Cw * Real.exp (-|t| ^ q)) :
    ∃ C_R > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ₀ ΦV : Interaction ℂ L S) (f : ℝ → ℝ) (ε η : ℝ),
        sltInteractionNorm G b p Φ₀ ≤ Cint →
        sltInteractionNorm G b p ΦV ≤ Cint →
        (∀ r : ℝ, 0 ≤ r → f r = 1) →
        (∀ j : ℕ, j ≤ K → ∀ u : ℝ, ‖iteratedDeriv j f u‖ ≤ Cswitch) →
        ε ∈ Set.Icc (0 : ℝ) 1 →
        η ∈ Set.Icc (0 : ℝ) 1 →
        (∀ u ∈ Set.Icc (-1 : ℝ) 0,
          sltInteractionNorm G 1 (p' / 2)
            (superadiabaticRRemInteraction G Φ₀ ΦV w N K f ε η u) ≤
            C_R * (ε ^ (N + 1) + η ^ K)) ∧
        (∀ u : ℝ, 0 ≤ u →
          sltInteractionNorm G 1 (p' / 2)
            (superadiabaticRRemInteraction G Φ₀ ΦV w N K f ε η u) ≤
            C_R * ε ^ (N + 1)) := by
  let p_mid : ℝ := (p' + p) / 2
  let p_mid2 : ℝ := (p_mid + p) / 2
  have hpmid0 : 0 < p_mid := by dsimp [p_mid]; linarith
  have hp'mid : p' < p_mid := by dsimp [p_mid]; linarith
  have hpmid2_0 : 0 < p_mid2 := by dsimp [p_mid2, p_mid]; linarith
  have hpmid_mid2 : p_mid < p_mid2 := by dsimp [p_mid2, p_mid]; linarith
  have hpmid2_p : p_mid2 < p := by dsimp [p_mid2, p_mid]; linarith
  have hpmid_p : p_mid < p := hpmid_mid2.trans hpmid2_p
  obtain ⟨C_S, hCS_pos, hCS⟩ := sltInteractionNorm_evalInterPoly_superadiabaticSAll_le.{u, v}
    (D := D) (N := N) (K := K) hCvol hb hCint hp'0 hp'p hp1 hCswitch hw_int hw_decay
  obtain ⟨C_Spoly, hCSpoly_pos, hCSpoly⟩ := polySltNorm_superadiabaticSAll_le.{u, v}
    (D := D) (N := N) (K := K) hCvol hb hCint hpmid2_0 hpmid2_p hp1 hw_int hw_decay
  obtain ⟨C_Wpoly, hCWpoly_pos, hCWpoly⟩ := polySltNorm_superadiabaticWAll_le.{u, v}
    (D := D) (N := N) (K := K) hCvol hb hCint hp'0 hp'p hp1 hw_int hw_decay
  obtain ⟨C_iC, hCiC_pos, hCiC⟩ := polySltNorm_iCommPhi0Poly_le.{u, v} (D := D) hCvol hb
    zero_lt_one zero_lt_one hpmid0 hpmid_mid2 (hpmid2_p.le.trans hp1)
  obtain ⟨C_it, hCit_pos, hCit⟩ := polySltNorm_iterNegICommPoly_le.{u, v} (D := D) (k := N)
    hCvol zero_lt_one zero_lt_one hp'0 hp'mid (hpmid_p.le.trans hp1)
  obtain ⟨M_V, hMV_ge, hMV⟩ := sltInteractionNorm_le_of_lt_rpow.{u, v}
    hpmid0 hpmid_p hb zero_le_one
  obtain ⟨C_conj, hCconj_pos, hCconj⟩ := sltInteractionNorm_conjAvgInteraction_le.{u, v}
    (D := D) hCvol zero_lt_one hp'0 (hp'p.le.trans hp1) hCS_pos zero_lt_one hp'0
    (hp'p.le.trans hp1) zero_lt_one (half_pos hp'0) (half_lt_self hp'0) (half_lt_self hp'0)
    zero_lt_one
  let Mf : ℝ := 1 + Cswitch
  have hMf_ge : 1 ≤ Mf := le_add_of_nonneg_right hCswitch
  have hCswitch_le : Cswitch ≤ Mf := le_add_of_nonneg_left zero_le_one
  have hMf_pos : 0 < Mf := zero_lt_one.trans_le hMf_ge
  let D_max : ℕ := (N + 1) * N
  let C_TH0 : ℝ := C_it * C_Spoly ^ N * (C_iC * Cint * C_Spoly)
  let C_TV : ℝ := C_it * C_Spoly ^ N * (M_V * Cint)
  let C_TI : ℝ := C_it * C_Spoly ^ N * ((N : ℝ) * C_Spoly)
  let C_R : ℝ := Mf ^ D_max * (2 * C_Wpoly + C_conj * (C_TH0 + C_TI + C_TV))
  have hMV_pos : 0 < M_V := zero_lt_one.trans_le hMV_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hCR_pos : 0 < C_R := by dsimp [C_R, C_TH0, C_TV, C_TI]; positivity
  refine ⟨C_R, hCR_pos, fun {L S} _ _ _ _ _ _ G hG hvol Φ₀ ΦV f ε η hΦ₀ hΦV hf1 hf_bd
      hε hη => ?_⟩
  let S_all := superadiabaticSAll G Φ₀ ΦV w N K
  have hS_mid2 : polySltNorm G 1 p_mid2 S_all ≤ C_Spoly := hCSpoly G hG hvol Φ₀ ΦV hΦ₀ hΦV
  have hS_mid : polySltNorm G 1 p_mid S_all ≤ C_Spoly :=
    (polySltNorm_mono zero_le_one le_rfl hpmid0 hpmid_mid2.le G S_all).trans hS_mid2
  have hS_prod : (∏ _ : Fin N, polySltNorm G 1 p_mid S_all) ≤ C_Spoly ^ N := by
    calc (∏ _ : Fin N, polySltNorm G 1 p_mid S_all)
        ≤ ∏ _ : Fin N, C_Spoly :=
          Finset.prod_le_prod₀ (fun _ _ => polySltNorm_nonneg G _ _ _) fun _ _ => hS_mid
      _ = C_Spoly ^ N := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hTH0_poly : polySltNorm G 1 p' (superadiabaticTailH0Poly G Φ₀ ΦV w N K) ≤ C_TH0 := by
    have hΦ₀_mid2 : sltInteractionNorm G b p_mid2 Φ₀ ≤ Cint :=
      (sltInteractionNorm_mono hb.le le_rfl hpmid2_0 hpmid2_p.le G Φ₀).trans hΦ₀
    have hiC_bd : polySltNorm G 1 p_mid (iCommPhi0Poly Φ₀ S_all) ≤ C_iC * Cint * C_Spoly :=
      (hCiC G hG hvol Φ₀ S_all).trans (mul_le_mul (mul_le_mul_of_nonneg_left hΦ₀_mid2 hCiC_pos.le)
        hS_mid2 (polySltNorm_nonneg G _ _ _) (mul_nonneg hCiC_pos.le hCint.le))
    exact (hCit G hG hvol (fun _ : Fin N => S_all) (iCommPhi0Poly Φ₀ S_all)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hS_prod hCit_pos.le) hiC_bd
        (polySltNorm_nonneg G _ _ _) (mul_nonneg hCit_pos.le (pow_nonneg hCSpoly_pos.le N)))
  have hTV_poly : polySltNorm G 1 p' (superadiabaticTailVPoly G Φ₀ ΦV w N K) ≤ C_TV := by
    have hV_bd : polySltNorm G 1 p_mid [baseVTerm (K := K) ΦV] ≤ M_V * Cint := by
      rw [polySltNorm_cons, polySltNorm_nil, add_zero, baseVTerm_coeff, baseVTerm_interaction,
        abs_one, one_mul]
      exact (hMV G ΦV).trans (mul_le_mul_of_nonneg_left hΦV hMV_pos.le)
    exact (hCit G hG hvol (fun _ : Fin N => S_all) [baseVTerm (K := K) ΦV]).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hS_prod hCit_pos.le) hV_bd
        (polySltNorm_nonneg G _ _ _) (mul_nonneg hCit_pos.le (pow_nonneg hCSpoly_pos.le N)))
  have hTI_poly : polySltNorm G 1 p' (superadiabaticTailIPoly G Φ₀ ΦV w N K) ≤ C_TI := by
    have hS_deg : ∀ t ∈ S_all, ∑ j : Fin (K + 1), t.derivDeg j ≤ N := fun t ht =>
      (mem_superadiabaticSAll G Φ₀ ΦV w N K t ht).2.2.2.2.2.2.trans
        (mem_superadiabaticSAll G Φ₀ ΦV w N K t ht).2.1
    have hD_bd : polySltNorm G 1 p_mid (cleanZeroCoeff (shiftEtaPoly (derivPoly S_all))) ≤
        (N : ℝ) * C_Spoly := by
      refine (polySltNorm_cleanZeroCoeff_le G 1 p_mid _).trans ?_
      rw [polySltNorm_shiftEtaPoly]
      exact (polySltNorm_derivPoly_le G 1 p_mid hS_deg).trans
        (mul_le_mul_of_nonneg_left hS_mid hN_pos.le)
    exact (hCit G hG hvol (fun _ : Fin N => S_all) _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hS_prod hCit_pos.le) hD_bd
        (polySltNorm_nonneg G _ _ _) (mul_nonneg hCit_pos.le (pow_nonneg hCSpoly_pos.le N)))
  have hW_bd : polySltNorm G 1 p' (superadiabaticWAll G Φ₀ ΦV w N K) ≤ C_Wpoly :=
    hCWpoly G hG hvol Φ₀ ΦV hΦ₀ hΦV
  have hWEps_poly : polySltNorm G 1 p' (superadiabaticWRemEps G Φ₀ ΦV w N K) ≤ C_Wpoly :=
    (polySltNorm_filter_le G 1 p' _ _).trans hW_bd
  have hWEta_poly : polySltNorm G 1 p' (superadiabaticWRemEta G Φ₀ ΦV w N K) ≤ C_Wpoly :=
    (polySltNorm_filter_le G 1 p' _ _).trans hW_bd
  have hε0 : 0 ≤ ε := hε.1
  have hη0 : 0 ≤ η := hη.1
  have hTail_eval : ∀ u : ℝ,
      sltInteractionNorm G 1 p'
        (evalInterPoly (superadiabaticTailH0Poly G Φ₀ ΦV w N K) f ε η u) ≤
          ε ^ (N + 1) * Mf ^ D_max * C_TH0 ∧
      sltInteractionNorm G 1 p'
        (evalInterPoly (superadiabaticTailIPoly G Φ₀ ΦV w N K) f ε η u) ≤
          ε ^ (N + 1) * Mf ^ D_max * C_TI ∧
      sltInteractionNorm G 1 p'
        (evalInterPoly (superadiabaticTailVPoly G Φ₀ ΦV w N K) f ε η u) ≤
          ε ^ (N + 1) * Mf ^ D_max * C_TV ∧
      sltInteractionNorm G 1 p'
        (evalInterPoly (superadiabaticWRemEps G Φ₀ ΦV w N K) f ε η u) ≤
          ε ^ (N + 1) * Mf ^ D_max * C_Wpoly := fun u => by
    have hf_u : ∀ {P : SwitchingPoly L S K}, ∀ t ∈ P, ∀ j : Fin (K + 1),
        ‖iteratedDeriv (j : ℕ) f u‖ ≤ Mf :=
      fun _ _ j => (hf_bd j (Nat.le_of_lt_succ j.isLt) u).trans hCswitch_le
    have hH0 := (sltInteractionNorm_evalInterPoly_deg_le G 1 p'
      (P := superadiabaticTailH0Poly G Φ₀ ΦV w N K) (f := f) (ε := ε) (η := η) (u := u)
      (Mf := Mf) (d_min := N + 1) (e_min := 0) (D_max := D_max)
      (fun t ht => (mem_superadiabaticTailH0Poly G Φ₀ ΦV w N K t ht).1)
      (fun _ _ => Nat.zero_le _)
      (fun t ht => (mem_superadiabaticTailH0Poly G Φ₀ ΦV w N K t ht).2.2.2.trans
        (epsDeg_le_tailH0 G Φ₀ ΦV w N K t ht))
      hε hη hMf_ge hf_u).trans (by
        simp only [pow_zero, mul_one]
        exact mul_le_mul_of_nonneg_left hTH0_poly (by positivity))
    have hI := (sltInteractionNorm_evalInterPoly_deg_le G 1 p'
      (P := superadiabaticTailIPoly G Φ₀ ΦV w N K) (f := f) (ε := ε) (η := η) (u := u)
      (Mf := Mf) (d_min := N + 1) (e_min := 0) (D_max := D_max)
      (fun t ht => (mem_superadiabaticTailIPoly G Φ₀ ΦV w N K t ht).1)
      (fun _ _ => Nat.zero_le _)
      (fun t ht => (mem_superadiabaticTailIPoly G Φ₀ ΦV w N K t ht).2.2.2.2.trans
        (epsDeg_le_tailI G Φ₀ ΦV w N K t ht))
      hε hη hMf_ge hf_u).trans (by
        simp only [pow_zero, mul_one]
        exact mul_le_mul_of_nonneg_left hTI_poly (by positivity))
    have hV := (sltInteractionNorm_evalInterPoly_deg_le G 1 p'
      (P := superadiabaticTailVPoly G Φ₀ ΦV w N K) (f := f) (ε := ε) (η := η) (u := u)
      (Mf := Mf) (d_min := N + 1) (e_min := 0) (D_max := D_max)
      (fun t ht => (mem_superadiabaticTailVPoly G Φ₀ ΦV w N K t ht).1)
      (fun _ _ => Nat.zero_le _)
      (fun t ht => (mem_superadiabaticTailVPoly G Φ₀ ΦV w N K t ht).2.2.2.trans
        (epsDeg_le_tailV G Φ₀ ΦV w hN K t ht))
      hε hη hMf_ge hf_u).trans (by
        simp only [pow_zero, mul_one]
        exact mul_le_mul_of_nonneg_left hTV_poly (by positivity))
    have hWE := (sltInteractionNorm_evalInterPoly_deg_le G 1 p'
      (P := superadiabaticWRemEps G Φ₀ ΦV w N K) (f := f) (ε := ε) (η := η) (u := u)
      (Mf := Mf) (d_min := N + 1) (e_min := 0) (D_max := D_max)
      (fun t ht => (mem_superadiabaticWRemEps G Φ₀ ΦV w N K t ht).1)
      (fun _ _ => Nat.zero_le _)
      (fun t ht => by
        rw [superadiabaticWRemEps, List.mem_filter] at ht
        exact (epsDeg_le_of_mem_superadiabaticWAll G Φ₀ ΦV w N K t ht.1).2)
      hε hη hMf_ge hf_u).trans (by
        simp only [pow_zero, mul_one]
        exact mul_le_mul_of_nonneg_left hWEps_poly (by positivity))
    exact ⟨hH0, hI, hV, hWE⟩
  have hCommon : ∀ u : ℝ,
      sltInteractionNorm G 1 (p' / 2)
        (superadiabaticRRemInteraction G Φ₀ ΦV w N K f ε η u) ≤
      ε ^ (N + 1) * Mf ^ D_max * (C_Wpoly + C_conj * (C_TH0 + C_TI + C_TV)) +
        sltInteractionNorm G 1 (p' / 2)
          (evalInterPoly (superadiabaticWRemEta G Φ₀ ΦV w N K) f ε η u) := fun u => by
    obtain ⟨hH0, hI, hV, hWE⟩ := hTail_eval u
    let Φ_S := evalInterPoly S_all f ε η u
    have hΦ_S : sltInteractionNorm G 1 p' Φ_S ≤ C_S :=
      hCS G hG hvol Φ₀ ΦV f ε η u hΦ₀ hΦV (fun j hj => hf_bd j hj u) hε hη
    have hS_eq : evalHamPoly S_all f ε η u = Φ_S.localHamiltonian Finset.univ :=
      (localHamiltonian_evalInterPoly S_all f ε η u).symm
    have hConjH0I :
        sltInteractionNorm G 1 (p' / 2)
          (conjAvgInteraction G (evalHamPoly S_all f ε η u) (isHermitian_evalHamPoly S_all f ε η u)
            (fun τ => (1 - τ) ^ N / (N.factorial : ℝ))
            (addInteraction (evalInterPoly (superadiabaticTailH0Poly G Φ₀ ΦV w N K) f ε η u)
              (evalInterPoly (superadiabaticTailIPoly G Φ₀ ΦV w N K) f ε η u))) ≤
          C_conj * (ε ^ (N + 1) * Mf ^ D_max * (C_TH0 + C_TI)) := by
      simp_rw [hS_eq]
      refine (hCconj G hG hvol Φ_S _ (fun τ => (1 - τ) ^ N / (N.factorial : ℝ))
        hΦ_S (continuous_remainder_weight N) (fun τ hτ => abs_remainder_weight_le_one N hτ)).trans
        ?_
      refine mul_le_mul_of_nonneg_left ?_ hCconj_pos.le
      exact (sltInteractionNorm_add_le G 1 p' _ _).trans ((add_le_add hH0 hI).trans_eq (by ring))
    have hConjV :
        sltInteractionNorm G 1 (p' / 2)
          (conjAvgInteraction G (evalHamPoly S_all f ε η u) (isHermitian_evalHamPoly S_all f ε η u)
            (fun τ => (1 - τ) ^ (N - 1) / ((N - 1).factorial : ℝ))
            (evalInterPoly (superadiabaticTailVPoly G Φ₀ ΦV w N K) f ε η u)) ≤
          C_conj * (ε ^ (N + 1) * Mf ^ D_max * C_TV) := by
      simp_rw [hS_eq]
      refine (hCconj G hG hvol Φ_S _ (fun τ => (1 - τ) ^ (N - 1) / ((N - 1).factorial : ℝ))
        hΦ_S (continuous_remainder_weight (N - 1))
        (fun τ hτ => abs_remainder_weight_le_one (N - 1) hτ)).trans ?_
      exact mul_le_mul_of_nonneg_left hV hCconj_pos.le
    have hWE_half : sltInteractionNorm G 1 (p' / 2)
        (evalInterPoly (superadiabaticWRemEps G Φ₀ ΦV w N K) f ε η u) ≤
        ε ^ (N + 1) * Mf ^ D_max * C_Wpoly :=
      (sltInteractionNorm_mono zero_le_one le_rfl (half_pos hp'0) (half_lt_self hp'0).le G _).trans
        hWE
    dsimp only [superadiabaticRRemInteraction]
    refine (sltInteractionNorm_add_le G 1 (p' / 2) _ _).trans ?_
    refine (add_le_add (sltInteractionNorm_add_le G 1 (p' / 2) _ _)
      (sltInteractionNorm_add_le G 1 (p' / 2) _ _)).trans ?_
    exact (add_le_add (add_le_add hWE_half le_rfl) (add_le_add hConjH0I hConjV)).trans_eq (by ring)
  refine ⟨fun u _ => ?_, fun u hu => ?_⟩
  · have hWEta_eval : sltInteractionNorm G 1 (p' / 2)
        (evalInterPoly (superadiabaticWRemEta G Φ₀ ΦV w N K) f ε η u) ≤
        η ^ K * Mf ^ D_max * C_Wpoly := by
      refine (sltInteractionNorm_mono zero_le_one le_rfl (half_pos hp'0)
        (half_lt_self hp'0).le G _).trans ?_
      refine (sltInteractionNorm_evalInterPoly_deg_le G 1 p'
        (P := superadiabaticWRemEta G Φ₀ ΦV w N K) (f := f) (ε := ε) (η := η) (u := u)
        (Mf := Mf) (d_min := 0) (e_min := K) (D_max := D_max)
        (fun _ _ => Nat.zero_le _)
        (fun t ht => (mem_superadiabaticWRemEta G Φ₀ ΦV w N K t ht).2.2.1)
        (fun t ht => by
          rw [superadiabaticWRemEta, List.mem_filter] at ht
          exact (epsDeg_le_of_mem_superadiabaticWAll G Φ₀ ΦV w N K t ht.1).2)
        hε hη hMf_ge (fun _ _ j => (hf_bd j (Nat.le_of_lt_succ j.isLt) u).trans hCswitch_le)).trans
        ?_
      simp only [pow_zero, one_mul]
      exact mul_le_mul_of_nonneg_left hWEta_poly (by positivity)
    have h_eps_le : ε ^ (N + 1) ≤ ε ^ (N + 1) + η ^ K :=
      le_add_of_nonneg_right (pow_nonneg hη.1 K)
    have h_eta_le : η ^ K ≤ ε ^ (N + 1) + η ^ K :=
      le_add_of_nonneg_left (pow_nonneg hε.1 (N + 1))
    refine (hCommon u).trans ?_
    calc ε ^ (N + 1) * Mf ^ D_max * (C_Wpoly + C_conj * (C_TH0 + C_TI + C_TV)) +
          sltInteractionNorm G 1 (p' / 2)
            (evalInterPoly (superadiabaticWRemEta G Φ₀ ΦV w N K) f ε η u)
        ≤ (ε ^ (N + 1) + η ^ K) * Mf ^ D_max * (C_Wpoly + C_conj * (C_TH0 + C_TI + C_TV)) +
            (ε ^ (N + 1) + η ^ K) * Mf ^ D_max * C_Wpoly := by
          refine add_le_add ?_ (hWEta_eval.trans ?_)
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h_eps_le (by positivity)) (by positivity)
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h_eta_le (by positivity)) hCWpoly_pos.le
      _ = C_R * (ε ^ (N + 1) + η ^ K) := by dsimp [C_R]; ring
  · have hWEta_zero : sltInteractionNorm G 1 (p' / 2)
        (evalInterPoly (superadiabaticWRemEta G Φ₀ ΦV w N K) f ε η u) = 0 := by
      rw [evalInterPoly_superadiabaticWRemEta_eq_zero G Φ₀ ΦV w N hK hf1 ε η hu,
        sltInteractionNorm_zero]
    refine (hCommon u).trans ?_
    rw [hWEta_zero, add_zero]
    calc ε ^ (N + 1) * Mf ^ D_max * (C_Wpoly + C_conj * (C_TH0 + C_TI + C_TV))
        ≤ ε ^ (N + 1) * Mf ^ D_max * (2 * C_Wpoly + C_conj * (C_TH0 + C_TI + C_TV)) := by
          gcongr; linarith
      _ = C_R * ε ^ (N + 1) := by dsimp [C_R]; ring

end RemainderSltBounds

end PaperLib.QuantumSpin

end
