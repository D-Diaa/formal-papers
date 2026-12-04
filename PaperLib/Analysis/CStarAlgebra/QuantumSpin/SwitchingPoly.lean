/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.MatrixExpDuhamel
public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.QuasiLocalDecomposition
public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.SltAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction

import PaperLib.Analysis.CStarAlgebra.QuantumSpin.AdiabaticSwitchingCalculus
import PaperLib.Analysis.CStarAlgebra.QuantumSpin.StretchedLiebRobinson
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Iterated Negative-i Interaction Commutators and Adiabatic Switching Polynomials

Iterated negative-$i$ interaction commutators with volume-independent stretched-exponential SLT
norm bounds, together with formal switching polynomial expansions in $(\varepsilon, \eta)$ and
iterated derivatives of a switching function $f$, their admissibility and derivative-order
invariants, differentiation, commutator, and inverse-Liouvillian closure under standard Lean axioms.

## Main definitions

* `PaperLib.QuantumSpin.negICommInteraction`, `PaperLib.QuantumSpin.iterNegICommInteraction`:
  negative-$i$ commutator `-i [Φ, Ψ]` and its iterated nested form on quantum spin interactions.
* `PaperLib.QuantumSpin.SwitchingTerm`, `PaperLib.QuantumSpin.SwitchingPoly`: formal monomial terms
  and polynomial sums combining powers of `ε`, `η`, iterated derivatives of `f`, and an
  interaction.
* `PaperLib.QuantumSpin.SwitchingTerm.derivMonomial`,
  `PaperLib.QuantumSpin.SwitchingTerm.scalarVal`, `PaperLib.QuantumSpin.SwitchingTerm.evalInter`,
  `PaperLib.QuantumSpin.evalInterPoly`, `PaperLib.QuantumSpin.evalHamPoly`: interaction and
  full-lattice local Hamiltonian evaluations.
* `PaperLib.QuantumSpin.SwitchingTerm.IsAdmissible`,
  `PaperLib.QuantumSpin.SwitchingTerm.HasOrderLt`, `PaperLib.QuantumSpin.evalConstEtaZero`:
  admissibility and order invariants for switching terms and constant `η = 0` evaluation.
* `PaperLib.QuantumSpin.scalePoly`, `PaperLib.QuantumSpin.shiftEtaPoly`,
  `PaperLib.QuantumSpin.SwitchingTerm.derivTerm`, `PaperLib.QuantumSpin.derivPoly`,
  `PaperLib.QuantumSpin.SwitchingTerm.negIComm`, `PaperLib.QuantumSpin.negICommPoly`,
  `PaperLib.QuantumSpin.iterNegICommPoly`, `PaperLib.QuantumSpin.invLiouvillianPoly`: algebraic,
  differential, commutator, and inverse-Liouvillian operations on `SwitchingPoly`.

## Main results

* `PaperLib.QuantumSpin.localHamiltonian_negICommInteraction`,
  `PaperLib.QuantumSpin.sltInteractionNorm_negICommInteraction_le`,
  `PaperLib.QuantumSpin.localHamiltonian_iterNegICommInteraction`,
  `PaperLib.QuantumSpin.sltInteractionNorm_iterNegICommInteraction_le`: local Hamiltonian
  identities and uniform volume-independent SLT norm bounds for iterated negative-$i$ commutators.
* `PaperLib.QuantumSpin.isHermitian_evalHamPoly`, `PaperLib.QuantumSpin.continuous_evalHamPoly`,
  `PaperLib.QuantumSpin.evalHamPoly_eq_zero_of_le_neg_one`,
  `PaperLib.QuantumSpin.evalHamPoly_eq_zero_of_nonneg_of_posEta`,
  `PaperLib.QuantumSpin.evalHamPoly_eq_const_of_nonneg_of_zeroEta`,
  `PaperLib.QuantumSpin.evalConstEtaZero_localHamiltonian_eq_smul`: Hermiticity, continuity, and
  adiabatic boundary evaluation identities.
* `PaperLib.QuantumSpin.hasDerivAt_evalHamPoly`, `PaperLib.QuantumSpin.evalHamPoly_negICommPoly`,
  `PaperLib.QuantumSpin.evalHamPoly_iterNegICommPoly`,
  `PaperLib.QuantumSpin.evalHamPoly_invLiouvillianPoly`: exact derivative, nested commutator, and
  inverse-Liouvillian compatibility, together with preservation of admissibility and order bounds.
* `PaperLib.QuantumSpin.sltInteractionNorm_evalInterPoly_le`,
  `PaperLib.QuantumSpin.sltInteractionNorm_evalConstEtaZero_le`: stretched-exponential SLT norm
  bounds for `evalInterPoly` and `evalConstEtaZero`.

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

/-! ### 1. Iterated Negative-i Interaction Commutators -/

section IterNegIComm

/-- Negative-`i` interaction commutator `-i [Φ, Ψ]`. -/
@[expose] def negICommInteraction {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    (Φ Ψ : Interaction ℂ L S) : Interaction ℂ L S :=
  realSmulInteraction (-1) (iCommInteraction Φ Ψ)

/-- Evaluation of `negICommInteraction` on a finite subset `X`. -/
theorem negICommInteraction_apply {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    (Φ Ψ : Interaction ℂ L S) (X : Finset L) :
    negICommInteraction Φ Ψ X = -iCommInteraction Φ Ψ X := by
  rw [negICommInteraction, realSmulInteraction_apply, neg_one_smul]

/-- The full-lattice Hamiltonian of `negICommInteraction Φ Ψ` equals `-i [H_Φ, H_Ψ]`. -/
theorem localHamiltonian_negICommInteraction {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (Φ Ψ : Interaction ℂ L S) :
    (negICommInteraction Φ Ψ).localHamiltonian Finset.univ =
      (-Complex.I) • (Φ.localHamiltonian Finset.univ * Ψ.localHamiltonian Finset.univ -
        Ψ.localHamiltonian Finset.univ * Φ.localHamiltonian Finset.univ) := by
  rw [negICommInteraction, localHamiltonian_realSmulInteraction,
    localHamiltonian_iCommInteraction, ← Complex.coe_smul (-1 : ℝ), smul_smul]
  simp

/-- SLT norm bound for `negICommInteraction`: for `0 < b' < b` and `0 < p ≤ 1`,
`‖-i [Φ, Ψ]‖_{b', p} ≤ C * ‖Φ‖_{b, p} * ‖Ψ‖_{b, p}` uniformly on graphs in `G(D, Cvol)`. -/
theorem sltInteractionNorm_negICommInteraction_le.{u, v} {D : ℕ} {Cvol b b' p : ℝ}
    (hCvol : 0 ≤ Cvol) (hb' : 0 < b') (hbb' : b' < b) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol → ∀ Φ Ψ : Interaction ℂ L S,
      sltInteractionNorm G b' p (negICommInteraction Φ Ψ) ≤
        C * sltInteractionNorm G b p Φ * sltInteractionNorm G b p Ψ := by
  obtain ⟨C, hC_pos, hC⟩ := sltInteractionNorm_iCommInteraction_le.{u, v} hCvol hb' hbb' hp0 hp1
  refine ⟨C, hC_pos, fun G hG hvol Φ Ψ => ?_⟩
  rw [negICommInteraction, sltInteractionNorm_realSmul, abs_neg, abs_one, one_mul]
  exact hC G hG hvol Φ Ψ

/-- Iterated negative-`i` interaction commutator `(-i)^k ad_{(Φ_0, ..., Φ_{k-1})}(Ψ)`,
returning `Ψ` when `k = 0`. -/
@[expose] def iterNegICommInteraction {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] :
    ∀ {k : ℕ}, (Fin k → Interaction ℂ L S) → Interaction ℂ L S → Interaction ℂ L S
  | 0, _, Ψ => Ψ
  | k + 1, Φ, Ψ =>
      negICommInteraction (Φ (Fin.last k))
        (iterNegICommInteraction (fun j => Φ j.castSucc) Ψ)

@[simp]
theorem iterNegICommInteraction_zero {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    (Φ : Fin 0 → Interaction ℂ L S) (Ψ : Interaction ℂ L S) :
    iterNegICommInteraction Φ Ψ = Ψ := by
  rw [iterNegICommInteraction.eq_1]

@[simp]
theorem iterNegICommInteraction_succ {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {k : ℕ} (Φ : Fin (k + 1) → Interaction ℂ L S) (Ψ : Interaction ℂ L S) :
    iterNegICommInteraction Φ Ψ =
      negICommInteraction (Φ (Fin.last k))
        (iterNegICommInteraction (fun j => Φ j.castSucc) Ψ) := by
  rw [iterNegICommInteraction.eq_2]

/-- The full-lattice Hamiltonian of `iterNegICommInteraction Φ Ψ` equals
`(-i)^k • iterCommMat (fun j => H_{Φ j}) H_Ψ`. -/
theorem localHamiltonian_iterNegICommInteraction {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] :
    ∀ {k : ℕ} (Φ : Fin k → Interaction ℂ L S) (Ψ : Interaction ℂ L S),
      (iterNegICommInteraction Φ Ψ).localHamiltonian Finset.univ =
        (-Complex.I) ^ k •
          iterCommMat (fun j => (Φ j).localHamiltonian Finset.univ)
            (Ψ.localHamiltonian Finset.univ)
  | 0, Φ, Ψ => by simp
  | k + 1, Φ, Ψ => by
      rw [iterNegICommInteraction_succ, localHamiltonian_negICommInteraction,
        localHamiltonian_iterNegICommInteraction (fun j => Φ j.castSucc) Ψ, iterCommMat_succ,
        pow_succ']
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul]

private theorem sltInteractionNorm_iterNegICommInteraction_same_rpow.{u, v}
    {D : ℕ} {Cvol p : ℝ} (hCvol : 0 ≤ Cvol) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ (m : ℕ) {b₀ : ℝ}, 0 < b₀ →
      ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
        [Fintype S] [DecidableEq S] (G : SimpleGraph L),
        G.Connected → IsVolumeGrowthGraph G D Cvol →
        ∀ (Φ : Fin m → Interaction ℂ L S) (Ψ : Interaction ℂ L S),
        sltInteractionNorm G b₀ p (iterNegICommInteraction Φ Ψ) ≤
          C * (∏ j : Fin m, sltInteractionNorm G (2 ^ m * b₀) p (Φ j)) *
            sltInteractionNorm G (2 ^ m * b₀) p Ψ
  | 0, b₀, _ => by
      refine ⟨1, zero_lt_one, fun G _ _ Φ Ψ => ?_⟩
      simp
  | m + 1, b₀, hb₀ => by
      obtain ⟨C₁, hC₁_pos, hC₁⟩ := sltInteractionNorm_negICommInteraction_le.{u, v}
        (D := D) hCvol hb₀ (by linarith : b₀ < 2 * b₀) hp0 hp1
      obtain ⟨C_m, hCm_pos, hCm⟩ := sltInteractionNorm_iterNegICommInteraction_same_rpow
        hCvol hp0 hp1 m (by positivity : 0 < 2 * b₀)
      refine ⟨C₁ * C_m, mul_pos hC₁_pos hCm_pos, fun G hG hvol Φ Ψ => ?_⟩
      have hpow_le : 2 * b₀ ≤ 2 ^ (m + 1) * b₀ := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
        rw [pow_succ']
        nlinarith
      have hmono : sltInteractionNorm G (2 * b₀) p (Φ (Fin.last m)) ≤
          sltInteractionNorm G (2 ^ (m + 1) * b₀) p (Φ (Fin.last m)) :=
        sltInteractionNorm_mono (by positivity) hpow_le hp0 le_rfl G _
      have hrec := hCm G hG hvol (fun j : Fin m => Φ j.castSucc) Ψ
      have h2eq : (2 : ℝ) ^ m * (2 * b₀) = (2 : ℝ) ^ (m + 1) * b₀ := by
        rw [pow_succ']
        ring
      rw [h2eq] at hrec
      have hstep := hC₁ G hG hvol (Φ (Fin.last m))
        (iterNegICommInteraction (fun j => Φ j.castSucc) Ψ)
      have hprod_nn : 0 ≤ ∏ j : Fin m, sltInteractionNorm G (2 ^ (m + 1) * b₀) p (Φ j.castSucc) :=
        Finset.prod_nonneg fun _ _ => sltInteractionNorm_nonneg G _ p _
      have hΨ_nn : 0 ≤ sltInteractionNorm G (2 ^ (m + 1) * b₀) p Ψ :=
        sltInteractionNorm_nonneg G _ p _
      rw [iterNegICommInteraction_succ]
      calc sltInteractionNorm G b₀ p
            (negICommInteraction (Φ (Fin.last m))
              (iterNegICommInteraction (fun j => Φ j.castSucc) Ψ))
          ≤ C₁ * sltInteractionNorm G (2 * b₀) p (Φ (Fin.last m)) *
              sltInteractionNorm G (2 * b₀) p
                (iterNegICommInteraction (fun j => Φ j.castSucc) Ψ) := hstep
        _ ≤ C₁ * sltInteractionNorm G (2 ^ (m + 1) * b₀) p (Φ (Fin.last m)) *
              (C_m * (∏ j : Fin m, sltInteractionNorm G (2 ^ (m + 1) * b₀) p (Φ j.castSucc)) *
                sltInteractionNorm G (2 ^ (m + 1) * b₀) p Ψ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmono hC₁_pos.le) hrec
              (sltInteractionNorm_nonneg G _ p _)
              (mul_nonneg hC₁_pos.le (sltInteractionNorm_nonneg G _ p _))
        _ = (C₁ * C_m) *
              (∏ j : Fin (m + 1), sltInteractionNorm G (2 ^ (m + 1) * b₀) p (Φ j)) *
              sltInteractionNorm G (2 ^ (m + 1) * b₀) p Ψ := by
            rw [Fin.prod_univ_castSucc]
            ring

/-- Volume-independent SLT norm bound for `iterNegICommInteraction` across exponents
`0 < p_out < p_in ≤ 1`. -/
theorem sltInteractionNorm_iterNegICommInteraction_le.{u, v} {D k : ℕ}
    {Cvol b_in b_out p_out p_in : ℝ} (hCvol : 0 ≤ Cvol) (hbin : 0 < b_in) (hbout : 0 < b_out)
    (hpout0 : 0 < p_out) (hpout_in : p_out < p_in) (hpin1 : p_in ≤ 1) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ : Fin k → Interaction ℂ L S) (Ψ : Interaction ℂ L S),
      sltInteractionNorm G b_out p_out (iterNegICommInteraction Φ Ψ) ≤
        C * (∏ j : Fin k, sltInteractionNorm G b_in p_in (Φ j)) *
          sltInteractionNorm G b_in p_in Ψ := by
  have hpout1 : p_out ≤ 1 := hpout_in.le.trans hpin1
  obtain ⟨C_iter, hCiter_pos, hCiter⟩ :=
    sltInteractionNorm_iterNegICommInteraction_same_rpow.{u, v}
      (D := D) hCvol hpout0 hpout1 k hbout
  obtain ⟨M, hM_ge, hM⟩ := sltInteractionNorm_le_of_lt_rpow.{u, v}
    hpout0 hpout_in hbin (by positivity : 0 ≤ (2 : ℝ) ^ k * b_out)
  refine ⟨C_iter * M ^ (k + 1), by positivity, fun G hG hvol Φ Ψ => ?_⟩
  have hbase := hCiter G hG hvol Φ Ψ
  have hprod : (∏ j : Fin k, sltInteractionNorm G ((2 : ℝ) ^ k * b_out) p_out (Φ j)) ≤
      M ^ k * ∏ j : Fin k, sltInteractionNorm G b_in p_in (Φ j) := by
    calc (∏ j : Fin k, sltInteractionNorm G ((2 : ℝ) ^ k * b_out) p_out (Φ j))
        ≤ ∏ j : Fin k, (M * sltInteractionNorm G b_in p_in (Φ j)) :=
          Finset.prod_le_prod₀ (fun _ _ => sltInteractionNorm_nonneg G _ p_out _)
            fun j _ => hM G (Φ j)
      _ = M ^ k * ∏ j : Fin k, sltInteractionNorm G b_in p_in (Φ j) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hΨ : sltInteractionNorm G ((2 : ℝ) ^ k * b_out) p_out Ψ ≤
      M * sltInteractionNorm G b_in p_in Ψ := hM G Ψ
  have hM_nn : 0 ≤ M := zero_le_one.trans hM_ge
  have hprod_nn : 0 ≤ ∏ j : Fin k, sltInteractionNorm G b_in p_in (Φ j) :=
    Finset.prod_nonneg fun _ _ => sltInteractionNorm_nonneg G _ p_in _
  calc sltInteractionNorm G b_out p_out (iterNegICommInteraction Φ Ψ)
      ≤ C_iter * (∏ j : Fin k, sltInteractionNorm G ((2 : ℝ) ^ k * b_out) p_out (Φ j)) *
          sltInteractionNorm G ((2 : ℝ) ^ k * b_out) p_out Ψ := hbase
    _ ≤ C_iter * (M ^ k * ∏ j : Fin k, sltInteractionNorm G b_in p_in (Φ j)) *
          (M * sltInteractionNorm G b_in p_in Ψ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod hCiter_pos.le) hΨ
          (sltInteractionNorm_nonneg G _ p_out _)
          (mul_nonneg hCiter_pos.le (mul_nonneg (pow_nonneg hM_nn k) hprod_nn))
    _ = (C_iter * M ^ (k + 1)) * (∏ j : Fin k, sltInteractionNorm G b_in p_in (Φ j)) *
          sltInteractionNorm G b_in p_in Ψ := by
        rw [pow_succ']
        ring

end IterNegIComm

/-! ### 2. Switching Polynomial Terms, Evaluation, and Boundary Identities -/

section SwitchingPolyDef

/-- A single term in a formal adiabatic switching polynomial expansion, carrying degrees in `ε`,
`η`, and iterated derivatives `iteratedDeriv j f` (`0 ≤ j ≤ K`), a real coefficient, and an
interaction. -/
@[ext]
structure SwitchingTerm (L S : Type*) (K : ℕ) where
  /-- Degree in the perturbation parameter `ε`. -/
  epsDeg : ℕ
  /-- Degree in the adiabatic rate parameter `η`. -/
  etaDeg : ℕ
  /-- Real scalar coefficient. -/
  coeff : ℝ
  /-- Multi-index of exponents for `iteratedDeriv j f` (`j : Fin (K + 1)`). -/
  derivDeg : Fin (K + 1) → ℕ
  /-- Underlying quantum spin interaction. -/
  interaction : TauCeti.QuantumSpin.Interaction ℂ L S

/-- Formal switching polynomial represented as a list of `SwitchingTerm`s. -/
abbrev SwitchingPoly (L S : Type*) (K : ℕ) := List (SwitchingTerm L S K)

/-- Derivative monomial `∏ j, (iteratedDeriv j f u) ^ t.derivDeg j` associated to a term `t`. -/
@[expose] def SwitchingTerm.derivMonomial {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∏ j : Fin (K + 1), iteratedDeriv (j : ℕ) f u ^ t.derivDeg j

/-- Full scalar factor `t.coeff * ε ^ t.epsDeg * η ^ t.etaDeg * t.derivMonomial f u`. -/
@[expose] def SwitchingTerm.scalarVal {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K) (f : ℝ → ℝ)
    (ε η u : ℝ) : ℝ :=
  t.coeff * ε ^ t.epsDeg * η ^ t.etaDeg * t.derivMonomial f u

/-- Interaction evaluation `t.scalarVal f ε η u • t.interaction` of a single term `t`. -/
@[expose] def SwitchingTerm.evalInter {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K) (f : ℝ → ℝ)
    (ε η u : ℝ) : Interaction ℂ L S :=
  realSmulInteraction (t.scalarVal f ε η u) t.interaction

/-- Interaction evaluation of a `SwitchingPoly` by summing its terms recursively. -/
@[expose] def evalInterPoly {L S : Type*} {K : ℕ} :
    SwitchingPoly L S K → (ℝ → ℝ) → ℝ → ℝ → ℝ → Interaction ℂ L S
  | [], _, _, _, _ => zeroInteraction
  | t :: ts, f, ε, η, u => addInteraction (t.evalInter f ε η u) (evalInterPoly ts f ε η u)

theorem evalInterPoly_nil {L S : Type*} {K : ℕ} (f : ℝ → ℝ) (ε η u : ℝ) :
    evalInterPoly ([] : SwitchingPoly L S K) f ε η u = zeroInteraction := by
  rw [evalInterPoly.eq_1]

theorem evalInterPoly_cons {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    (ts : SwitchingPoly L S K) (f : ℝ → ℝ) (ε η u : ℝ) :
    evalInterPoly (t :: ts) f ε η u =
      addInteraction (t.evalInter f ε η u) (evalInterPoly ts f ε η u) := by
  rw [evalInterPoly.eq_2]

theorem evalInterPoly_append {L S : Type*} {K : ℕ} (P Q : SwitchingPoly L S K) (f : ℝ → ℝ)
    (ε η u : ℝ) :
    evalInterPoly (P ++ Q) f ε η u =
      addInteraction (evalInterPoly P f ε η u) (evalInterPoly Q f ε η u) := by
  induction P with
  | nil =>
      ext X
      simp [evalInterPoly_nil, addInteraction_apply, zeroInteraction_apply]
  | cons t ts ih =>
      ext X
      simp [evalInterPoly_cons, ih, addInteraction_apply, add_assoc]

/-- Full-lattice local Hamiltonian evaluation of a `SwitchingPoly`. -/
@[expose] def evalHamPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (P : SwitchingPoly L S K) (f : ℝ → ℝ) (ε η u : ℝ) :
    Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ :=
  (evalInterPoly P f ε η u).localHamiltonian Finset.univ

theorem evalHamPoly_nil {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (f : ℝ → ℝ) (ε η u : ℝ) :
    evalHamPoly ([] : SwitchingPoly L S K) f ε η u = 0 := by
  rw [evalHamPoly, evalInterPoly_nil, localHamiltonian_zeroInteraction]

theorem evalHamPoly_cons {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (t : SwitchingTerm L S K) (ts : SwitchingPoly L S K) (f : ℝ → ℝ) (ε η u : ℝ) :
    evalHamPoly (t :: ts) f ε η u =
      t.scalarVal f ε η u • t.interaction.localHamiltonian Finset.univ +
        evalHamPoly ts f ε η u := by
  rw [evalHamPoly, evalInterPoly_cons, localHamiltonian_addInteraction, SwitchingTerm.evalInter,
    localHamiltonian_realSmulInteraction]
  rfl

theorem evalHamPoly_singleton {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (t : SwitchingTerm L S K) (f : ℝ → ℝ) (ε η u : ℝ) :
    evalHamPoly [t] f ε η u =
      t.scalarVal f ε η u • t.interaction.localHamiltonian Finset.univ := by
  rw [evalHamPoly_cons, evalHamPoly_nil, add_zero]

theorem evalHamPoly_append {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (P Q : SwitchingPoly L S K) (f : ℝ → ℝ) (ε η u : ℝ) :
    evalHamPoly (P ++ Q) f ε η u = evalHamPoly P f ε η u + evalHamPoly Q f ε η u := by
  rw [evalHamPoly, evalInterPoly_append, localHamiltonian_addInteraction]
  rfl

theorem evalHamPoly_filter_add_filter_not {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (P : SwitchingPoly L S K) (p : SwitchingTerm L S K → Bool)
    (f : ℝ → ℝ) (ε η u : ℝ) :
    evalHamPoly (P.filter p) f ε η u + evalHamPoly (P.filter fun t => !p t) f ε η u =
      evalHamPoly P f ε η u := by
  induction P with
  | nil => simp [evalHamPoly_nil]
  | cons t ts ih =>
      by_cases hp : p t
      · simp [hp, evalHamPoly_cons, ← ih, add_assoc]
      · simp [hp, evalHamPoly_cons, ← ih, add_left_comm]

/-- Every evaluation `evalHamPoly P f ε η u` is Hermitian. -/
theorem isHermitian_evalHamPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (P : SwitchingPoly L S K) (f : ℝ → ℝ) (ε η u : ℝ) :
    (evalHamPoly P f ε η u).IsHermitian :=
  (evalInterPoly P f ε η u).isHermitian_localHamiltonian Finset.univ

private lemma continuous_derivMonomial {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    {f : ℝ → ℝ} (hf : ContDiff ℝ K f) : Continuous (t.derivMonomial f) := by
  unfold SwitchingTerm.derivMonomial
  refine continuous_finsetProd Finset.univ fun j _ => ?_
  exact (hf.continuous_iteratedDeriv (j : ℕ) (by exact_mod_cast Nat.le_of_lt_succ j.isLt)).pow
    (t.derivDeg j)

private lemma continuous_scalarVal {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    {f : ℝ → ℝ} (hf : ContDiff ℝ K f) (ε η : ℝ) : Continuous (t.scalarVal f ε η) :=
  continuous_const.mul (continuous_derivMonomial t hf)

/-- Continuity of `u ↦ evalHamPoly P f ε η u` when `f` is `C^K`. -/
theorem continuous_evalHamPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (P : SwitchingPoly L S K) {f : ℝ → ℝ} (hf : ContDiff ℝ K f) (ε η : ℝ) :
    Continuous fun u => evalHamPoly P f ε η u := by
  let _ : NormedAlgebra ℝ (Matrix (↥(Finset.univ : Finset L) → S)
      (↥(Finset.univ : Finset L) → S) ℂ) := Matrix.l2OpNormedAlgebraReal
  induction P with
  | nil =>
      simp_rw [evalHamPoly_nil]
      exact continuous_const
  | cons t ts ih =>
      simp_rw [evalHamPoly_cons]
      exact ((continuous_scalarVal t hf ε η).smul continuous_const).add ih

/-- The full-lattice local Hamiltonian of `evalInterPoly P f ε η u` equals `evalHamPoly`. -/
theorem localHamiltonian_evalInterPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (P : SwitchingPoly L S K) (f : ℝ → ℝ) (ε η u : ℝ) :
    (evalInterPoly P f ε η u).localHamiltonian Finset.univ = evalHamPoly P f ε η u :=
  rfl

/-- Interaction evaluation vanishes when `t.coeff = 0`. -/
theorem SwitchingTerm.evalInter_eq_zero_of_coeff_eq_zero {L S : Type*} {K : ℕ}
    {t : SwitchingTerm L S K} (hc : t.coeff = 0) (f : ℝ → ℝ) (ε η u : ℝ) :
    t.evalInter f ε η u = zeroInteraction := by
  ext X
  simp [SwitchingTerm.evalInter, SwitchingTerm.scalarVal, hc, realSmulInteraction_apply,
    zeroInteraction_apply]

/-- Scalar value formula when all higher derivative exponents `j.succ` vanish. -/
theorem SwitchingTerm.scalarVal_eq_of_higher_zero {L S : Type*} {K : ℕ}
    {t : SwitchingTerm L S K} (hderiv : ∀ j : Fin K, t.derivDeg j.succ = 0) (f : ℝ → ℝ)
    (ε η u : ℝ) :
    t.scalarVal f ε η u = t.coeff * ε ^ t.epsDeg * η ^ t.etaDeg * f u ^ t.derivDeg 0 := by
  have hdm : t.derivMonomial f u = f u ^ t.derivDeg 0 := by
    unfold SwitchingTerm.derivMonomial
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, iteratedDeriv_zero]
    rw [Finset.prod_eq_one fun j _ => by simp [hderiv j], mul_one]
  simp [SwitchingTerm.scalarVal, hdm]

/-- Specialization of `SwitchingTerm.scalarVal_eq_of_higher_zero` when `f u = 1` and
`t.etaDeg = 0`. -/
theorem SwitchingTerm.scalarVal_eq_of_nonneg_of_zero_deriv {L S : Type*} {K : ℕ}
    {t : SwitchingTerm L S K} (hη : t.etaDeg = 0)
    (hderiv : ∀ j : Fin K, t.derivDeg j.succ = 0) {f : ℝ → ℝ} {u : ℝ} (hf : f u = 1)
    (ε η : ℝ) :
    t.scalarVal f ε η u = t.coeff * ε ^ t.epsDeg := by
  rw [t.scalarVal_eq_of_higher_zero hderiv, hf, one_pow, hη, pow_zero, mul_one, mul_one]

private lemma deriv_eq_zero_of_const_nonneg {g : ℝ → ℝ} {c : ℝ}
    (hg : ∀ r : ℝ, 0 ≤ r → g r = c) {u : ℝ} (hu : 0 ≤ u) : deriv g u = 0 := by
  by_cases hd : DifferentiableAt ℝ g u
  · exact UniqueDiffWithinAt.eq_deriv (Set.Ici u) (uniqueDiffWithinAt_Ici u)
      hd.hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_const u (Set.Ici u) c).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr => hg r (hu.trans hr)) (hg u hu))
  · exact deriv_zero_of_not_differentiableAt hd

private lemma iteratedDeriv_eq_zero_of_const_one_nonneg {f : ℝ → ℝ}
    (hf1 : ∀ r : ℝ, 0 ≤ r → f r = 1) :
    ∀ {j : ℕ}, 1 ≤ j → ∀ {u : ℝ}, 0 ≤ u → iteratedDeriv j f u = 0
  | 0, hj, _, _ => by omega
  | 1, _, u, hu => by
      rw [iteratedDeriv_succ, iteratedDeriv_zero]
      exact deriv_eq_zero_of_const_nonneg hf1 hu
  | j + 2, _, u, hu => by
      rw [iteratedDeriv_succ]
      exact deriv_eq_zero_of_const_nonneg
        (fun r hr => iteratedDeriv_eq_zero_of_const_one_nonneg hf1 (Nat.le_add_left 1 j) hr) hu

/-- If `f` equals `1` on `[0, ∞)` and every term of `P` has positive higher-derivative degree,
then `evalInterPoly P f ε η u = zeroInteraction` for all `0 ≤ u`. -/
theorem evalInterPoly_eq_zero_of_nonneg_of_posEta {L S : Type*} {K : ℕ}
    (P : SwitchingPoly L S K) {f : ℝ → ℝ} (hf1 : ∀ r : ℝ, 0 ≤ r → f r = 1)
    (hderiv : ∀ t ∈ P, 1 ≤ ∑ j : Fin K, t.derivDeg j.succ)
    (ε η : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    evalInterPoly P f ε η u = zeroInteraction := by
  induction P with
  | nil => exact evalInterPoly_nil f ε η u
  | cons t ts ih =>
      have ht := hderiv t List.mem_cons_self
      obtain ⟨j, hdj⟩ : ∃ j : Fin K, t.derivDeg j.succ ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) => hall j
        omega
      have hjd : iteratedDeriv (j.succ : ℕ) f u = 0 :=
        iteratedDeriv_eq_zero_of_const_one_nonneg hf1 (Nat.succ_pos j) hu
      have hdm : t.derivMonomial f u = 0 := by
        unfold SwitchingTerm.derivMonomial
        exact Finset.prod_eq_zero (Finset.mem_univ j.succ) (by rw [hjd, zero_pow hdj])
      have hsv : t.scalarVal f ε η u = 0 := by simp [SwitchingTerm.scalarVal, hdm]
      rw [evalInterPoly_cons, ih fun s hs => hderiv s (List.mem_cons_of_mem t hs)]
      ext X
      simp [SwitchingTerm.evalInter, hsv, addInteraction_apply, realSmulInteraction_apply,
        zeroInteraction_apply]

end SwitchingPolyDef

/-! ### 3. Structural Invariants and Boundary Evaluation Identities -/

section InvariantsAndBoundary

/-- Admissibility conditions for a switching polynomial term: positive `ε`-degree, positive total
derivative degree, strictly positive higher-derivative degree when `1 ≤ etaDeg`, and no higher
derivatives when `etaDeg = 0`. -/
structure SwitchingTerm.IsAdmissible {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K) : Prop where
  /-- Positive degree in `ε`. -/
  posEps : 1 ≤ t.epsDeg
  /-- Positive total derivative degree. -/
  posDeriv : 1 ≤ ∑ j : Fin (K + 1), t.derivDeg j
  /-- Positive higher-derivative degree whenever `1 ≤ t.etaDeg`. -/
  strictDerivOfEtaPos : 1 ≤ t.etaDeg → 1 ≤ ∑ j : Fin K, t.derivDeg j.succ
  /-- Vanishing higher-derivative degrees when `t.etaDeg = 0`. -/
  zeroDerivAtEtaZero : t.etaDeg = 0 → ∀ j : Fin K, t.derivDeg j.succ = 0

/-- Order invariant stating that the top derivative order `K` has exponent zero. -/
@[expose] def SwitchingTerm.HasOrderLt {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K) : Prop :=
  t.derivDeg (Fin.last K) = 0

/-- Constant evaluation at `η = 0` on `[0, ∞)` summing `t.coeff * ε ^ t.epsDeg • t.interaction`.
-/
@[expose] def evalConstEtaZero {L S : Type*} {K : ℕ} :
    SwitchingPoly L S K → ℝ → Interaction ℂ L S
  | [], _ => zeroInteraction
  | t :: ts, ε =>
      addInteraction (realSmulInteraction (t.coeff * ε ^ t.epsDeg) t.interaction)
        (evalConstEtaZero ts ε)

theorem evalConstEtaZero_nil {L S : Type*} {K : ℕ} (ε : ℝ) :
    evalConstEtaZero ([] : SwitchingPoly L S K) ε = zeroInteraction := by
  rw [evalConstEtaZero.eq_1]

theorem evalConstEtaZero_cons {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    (ts : SwitchingPoly L S K) (ε : ℝ) :
    evalConstEtaZero (t :: ts) ε =
      addInteraction (realSmulInteraction (t.coeff * ε ^ t.epsDeg) t.interaction)
        (evalConstEtaZero ts ε) := by
  rw [evalConstEtaZero.eq_2]

theorem evalConstEtaZero_append {L S : Type*} {K : ℕ} (P Q : SwitchingPoly L S K) (ε : ℝ) :
    evalConstEtaZero (P ++ Q) ε =
      addInteraction (evalConstEtaZero P ε) (evalConstEtaZero Q ε) := by
  induction P with
  | nil =>
      ext X
      simp [evalConstEtaZero_nil, addInteraction_apply, zeroInteraction_apply]
  | cons t ts ih =>
      ext X
      simp [evalConstEtaZero_cons, ih, addInteraction_apply, add_assoc]

theorem evalConstEtaZero_localHamiltonian_eq_smul {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] {K a : ℕ} (P : SwitchingPoly L S K)
    (hP : ∀ t ∈ P, t.epsDeg = a) (ε : ℝ) :
    (evalConstEtaZero P ε).localHamiltonian Finset.univ =
      (ε ^ a : ℂ) • (evalConstEtaZero P 1).localHamiltonian Finset.univ := by
  induction P with
  | nil =>
      simp [evalConstEtaZero_nil]
  | cons t ts ih =>
      have ht : t.epsDeg = a := hP t List.mem_cons_self
      have hts := ih fun s hs => hP s (List.mem_cons_of_mem t hs)
      rw [evalConstEtaZero_cons, evalConstEtaZero_cons, localHamiltonian_addInteraction,
        localHamiltonian_addInteraction, localHamiltonian_realSmulInteraction,
        localHamiltonian_realSmulInteraction, hts, ht, one_pow, mul_one,
        ← Complex.coe_smul (t.coeff * ε ^ a), ← Complex.coe_smul t.coeff]
      push_cast
      simp only [smul_add, smul_smul, mul_comm]

private lemma exists_ne_zero_of_one_le_sum {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (h : 1 ≤ ∑ j ∈ s, d j) : ∃ j ∈ s, d j ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : ∑ j ∈ s, d j = 0 := Finset.sum_eq_zero hall
  omega

/-- If `f` is `C^K` and vanishes on `(-∞, -1]`, and every term of `P` has positive total
derivative degree, then `evalHamPoly P f ε η u = 0` for all `u ≤ -1`. -/
theorem evalHamPoly_eq_zero_of_le_neg_one {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (P : SwitchingPoly L S K) {f : ℝ → ℝ} (hf : ContDiff ℝ K f)
    (hf0 : ∀ r : ℝ, r ≤ -1 → f r = 0)
    (hderiv : ∀ t ∈ P, 1 ≤ ∑ j : Fin (K + 1), t.derivDeg j)
    (ε η : ℝ) {u : ℝ} (hu : u ≤ -1) :
    evalHamPoly P f ε η u = 0 := by
  induction P with
  | nil => exact evalHamPoly_nil f ε η u
  | cons t ts ih =>
      have ht := hderiv t List.mem_cons_self
      obtain ⟨j, hj, hdj⟩ := exists_ne_zero_of_one_le_sum Finset.univ t.derivDeg ht
      have hjd : iteratedDeriv (j : ℕ) f u = 0 :=
        iteratedDeriv_eq_zero_of_le_neg_one hf (Nat.le_of_lt_succ j.isLt) hf0 hu
      have hdm : t.derivMonomial f u = 0 := by
        unfold SwitchingTerm.derivMonomial
        exact Finset.prod_eq_zero hj (by rw [hjd, zero_pow hdj])
      have hsv : t.scalarVal f ε η u = 0 := by simp [SwitchingTerm.scalarVal, hdm]
      rw [evalHamPoly_cons, hsv, zero_smul, zero_add]
      exact ih fun s hs => hderiv s (List.mem_cons_of_mem t hs)

/-- If `f` is `C^K` and equals `1` on `[0, ∞)`, and every term of `P` has positive higher
derivative degree, then `evalHamPoly P f ε η u = 0` for all `0 ≤ u`. -/
theorem evalHamPoly_eq_zero_of_nonneg_of_posEta {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] {K : ℕ} (P : SwitchingPoly L S K) {f : ℝ → ℝ}
    (hf : ContDiff ℝ K f) (hf1 : ∀ r : ℝ, 0 ≤ r → f r = 1)
    (hderiv : ∀ t ∈ P, 1 ≤ ∑ j : Fin K, t.derivDeg j.succ)
    (ε η : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    evalHamPoly P f ε η u = 0 := by
  induction P with
  | nil => exact evalHamPoly_nil f ε η u
  | cons t ts ih =>
      have ht := hderiv t List.mem_cons_self
      obtain ⟨j, _, hdj⟩ :=
        exists_ne_zero_of_one_le_sum Finset.univ (fun j : Fin K => t.derivDeg j.succ) ht
      have hj1 : 1 ≤ (j.succ : ℕ) := Nat.succ_pos j
      have hjk : (j.succ : ℕ) ≤ K := Nat.le_of_lt_succ j.succ.isLt
      have hjd : iteratedDeriv (j.succ : ℕ) f u = 0 :=
        iteratedDeriv_eq_zero_of_nonneg hf hj1 hjk hf1 hu
      have hdm : t.derivMonomial f u = 0 := by
        unfold SwitchingTerm.derivMonomial
        exact Finset.prod_eq_zero (Finset.mem_univ j.succ) (by rw [hjd, zero_pow hdj])
      have hsv : t.scalarVal f ε η u = 0 := by simp [SwitchingTerm.scalarVal, hdm]
      rw [evalHamPoly_cons, hsv, zero_smul, zero_add]
      exact ih fun s hs => hderiv s (List.mem_cons_of_mem t hs)

/-- If `f` equals `1` on `[0, ∞)` and every term of `P` has `etaDeg = 0` and vanishing higher
derivative degrees, then for `0 ≤ u`, `evalHamPoly P f ε η u` equals the local Hamiltonian of
`evalConstEtaZero P ε`. -/
theorem evalHamPoly_eq_const_of_nonneg_of_zeroEta {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] {K : ℕ} (P : SwitchingPoly L S K) {f : ℝ → ℝ}
    (hf1 : ∀ r : ℝ, 0 ≤ r → f r = 1) (hη0 : ∀ t ∈ P, t.etaDeg = 0)
    (hderiv0 : ∀ t ∈ P, ∀ j : Fin K, t.derivDeg j.succ = 0)
    (ε η : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    evalHamPoly P f ε η u = (evalConstEtaZero P ε).localHamiltonian Finset.univ := by
  induction P with
  | nil =>
      rw [evalHamPoly_nil, evalConstEtaZero_nil, localHamiltonian_zeroInteraction]
  | cons t ts ih =>
      have htη : t.etaDeg = 0 := hη0 t List.mem_cons_self
      have htd : ∀ j : Fin K, t.derivDeg j.succ = 0 := hderiv0 t List.mem_cons_self
      have hdm : t.derivMonomial f u = 1 := by
        unfold SwitchingTerm.derivMonomial
        rw [Fin.prod_univ_succ]
        have h0 : iteratedDeriv 0 f u ^ t.derivDeg 0 = 1 := by
          rw [iteratedDeriv_zero, hf1 u hu, one_pow]
        have hsucc : (∏ j : Fin K, iteratedDeriv (j.succ : ℕ) f u ^ t.derivDeg j.succ) = 1 :=
          Finset.prod_eq_one fun j _ => by rw [htd j, pow_zero]
        simp only [Fin.val_zero, h0, one_mul]
        exact hsucc
      have hsv : t.scalarVal f ε η u = t.coeff * ε ^ t.epsDeg := by
        simp [SwitchingTerm.scalarVal, htη, hdm]
      rw [evalHamPoly_cons, evalConstEtaZero_cons, localHamiltonian_addInteraction,
        localHamiltonian_realSmulInteraction, hsv,
        ih (fun s hs => hη0 s (List.mem_cons_of_mem t hs))
          (fun s hs => hderiv0 s (List.mem_cons_of_mem t hs))]

end InvariantsAndBoundary

/-! ### 4. Polynomial Operations: Scaling, `η`-Shifting, and Differentiation -/

section BasicPolyOps

/-- Multiply every coefficient of `P` by a real scalar `c`. -/
@[expose] def scalePoly {L S : Type*} {K : ℕ} (c : ℝ) (P : SwitchingPoly L S K) :
    SwitchingPoly L S K :=
  P.map fun t => { t with coeff := c * t.coeff }

theorem mem_scalePoly_iff {L S : Type*} {K : ℕ} {c : ℝ} {P : SwitchingPoly L S K}
    {t' : SwitchingTerm L S K} :
    t' ∈ scalePoly c P ↔ ∃ t ∈ P, t' = { t with coeff := c * t.coeff } := by
  simp [scalePoly, eq_comm]

@[simp]
theorem scalePoly_nil {L S : Type*} {K : ℕ} (c : ℝ) :
    scalePoly c ([] : SwitchingPoly L S K) = [] :=
  rfl

@[simp]
theorem scalePoly_cons {L S : Type*} {K : ℕ} (c : ℝ) (t : SwitchingTerm L S K)
    (ts : SwitchingPoly L S K) :
    scalePoly c (t :: ts) = { t with coeff := c * t.coeff } :: scalePoly c ts :=
  rfl

@[simp]
theorem scalePoly_one {L S : Type*} {K : ℕ} (P : SwitchingPoly L S K) :
    scalePoly 1 P = P := by
  simp [scalePoly]

theorem scalePoly_filter {L S : Type*} {K : ℕ} (c : ℝ) (P : SwitchingPoly L S K)
    (q : SwitchingTerm L S K → Bool) :
    (scalePoly c P).filter q =
      scalePoly c (P.filter fun t => q { t with coeff := c * t.coeff }) := by
  simp [scalePoly, List.filter_map, Function.comp_def]

theorem evalInterPoly_scalePoly {L S : Type*} {K : ℕ} (c : ℝ) (P : SwitchingPoly L S K)
    (f : ℝ → ℝ) (ε η u : ℝ) :
    evalInterPoly (scalePoly c P) f ε η u =
      realSmulInteraction c (evalInterPoly P f ε η u) := by
  induction P with
  | nil =>
      ext X
      simp [scalePoly, evalInterPoly_nil, realSmulInteraction_apply, zeroInteraction_apply]
  | cons t ts ih =>
      refine Interaction.ext fun X => ?_
      change evalInterPoly ({ t with coeff := c * t.coeff } :: scalePoly c ts) f ε η u X =
        realSmulInteraction c (evalInterPoly (t :: ts) f ε η u) X
      rw [evalInterPoly_cons, evalInterPoly_cons, addInteraction_apply, realSmulInteraction_apply,
        addInteraction_apply, ih, realSmulInteraction_apply, smul_add]
      congr 1
      simp only [SwitchingTerm.evalInter, realSmulInteraction_apply, SwitchingTerm.scalarVal,
        SwitchingTerm.derivMonomial, smul_smul]
      congr 1
      ring

theorem evalHamPoly_scalePoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (c : ℝ) (P : SwitchingPoly L S K) (f : ℝ → ℝ) (ε η u : ℝ) :
    evalHamPoly (scalePoly c P) f ε η u = (c : ℂ) • evalHamPoly P f ε η u := by
  rw [evalHamPoly, evalInterPoly_scalePoly, localHamiltonian_realSmulInteraction,
    ← Complex.coe_smul]
  rfl

theorem isAdmissible_scalePoly {L S : Type*} {K : ℕ} (c : ℝ) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, t.IsAdmissible) :
    ∀ t' ∈ scalePoly c P, t'.IsAdmissible := by
  intro t' ht'
  rw [scalePoly, List.mem_map] at ht'
  obtain ⟨t, htP, rfl⟩ := ht'
  have h := hP t htP
  exact ⟨h.posEps, h.posDeriv, h.strictDerivOfEtaPos, h.zeroDerivAtEtaZero⟩

theorem hasOrderLt_scalePoly {L S : Type*} {K : ℕ} (c : ℝ) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, t.HasOrderLt) :
    ∀ t' ∈ scalePoly c P, t'.HasOrderLt := by
  intro t' ht'
  rw [scalePoly, List.mem_map] at ht'
  obtain ⟨t, htP, rfl⟩ := ht'
  exact hP t htP

/-- Increment the `η`-degree of every term in `P` by `1`. -/
@[expose] def shiftEtaPoly {L S : Type*} {K : ℕ} (P : SwitchingPoly L S K) :
    SwitchingPoly L S K :=
  P.map fun t => { t with etaDeg := t.etaDeg + 1 }

theorem mem_shiftEtaPoly_iff {L S : Type*} {K : ℕ} {P : SwitchingPoly L S K}
    {t' : SwitchingTerm L S K} :
    t' ∈ shiftEtaPoly P ↔ ∃ t ∈ P, t' = { t with etaDeg := t.etaDeg + 1 } := by
  simp [shiftEtaPoly, eq_comm]

@[simp]
theorem shiftEtaPoly_nil {L S : Type*} {K : ℕ} :
    shiftEtaPoly ([] : SwitchingPoly L S K) = [] :=
  rfl

@[simp]
theorem shiftEtaPoly_cons {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    (ts : SwitchingPoly L S K) :
    shiftEtaPoly (t :: ts) = { t with etaDeg := t.etaDeg + 1 } :: shiftEtaPoly ts :=
  rfl

theorem shiftEtaPoly_filter {L S : Type*} {K : ℕ} (P : SwitchingPoly L S K)
    (q : SwitchingTerm L S K → Bool) :
    (shiftEtaPoly P).filter q =
      shiftEtaPoly (P.filter fun t => q { t with etaDeg := t.etaDeg + 1 }) := by
  simp [shiftEtaPoly, List.filter_map, Function.comp_def]

theorem evalInterPoly_shiftEtaPoly {L S : Type*} {K : ℕ} (P : SwitchingPoly L S K) (f : ℝ → ℝ)
    (ε η u : ℝ) :
    evalInterPoly (shiftEtaPoly P) f ε η u =
      realSmulInteraction η (evalInterPoly P f ε η u) := by
  induction P with
  | nil =>
      ext X
      simp [shiftEtaPoly, evalInterPoly_nil, realSmulInteraction_apply, zeroInteraction_apply]
  | cons t ts ih =>
      refine Interaction.ext fun X => ?_
      change evalInterPoly ({ t with etaDeg := t.etaDeg + 1 } :: shiftEtaPoly ts) f ε η u X =
        realSmulInteraction η (evalInterPoly (t :: ts) f ε η u) X
      rw [evalInterPoly_cons, evalInterPoly_cons, addInteraction_apply, realSmulInteraction_apply,
        addInteraction_apply, ih, realSmulInteraction_apply, smul_add]
      congr 1
      simp only [SwitchingTerm.evalInter, realSmulInteraction_apply, SwitchingTerm.scalarVal,
        SwitchingTerm.derivMonomial, pow_succ, smul_smul]
      congr 1
      ring

theorem evalHamPoly_shiftEtaPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (P : SwitchingPoly L S K) (f : ℝ → ℝ) (ε η u : ℝ) :
    evalHamPoly (shiftEtaPoly P) f ε η u = (η : ℂ) • evalHamPoly P f ε η u := by
  rw [evalHamPoly, evalInterPoly_shiftEtaPoly, localHamiltonian_realSmulInteraction,
    ← Complex.coe_smul]
  rfl

theorem etaDeg_pos_of_mem_shiftEtaPoly {L S : Type*} {K : ℕ} {P : SwitchingPoly L S K}
    {t' : SwitchingTerm L S K} (ht' : t' ∈ shiftEtaPoly P) :
    1 ≤ t'.etaDeg := by
  rw [shiftEtaPoly, List.mem_map] at ht'
  obtain ⟨t, _, rfl⟩ := ht'
  exact Nat.le_add_left 1 t.etaDeg

theorem epsDeg_pos_of_mem_shiftEtaPoly {L S : Type*} {K : ℕ} {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, 1 ≤ t.epsDeg) {t' : SwitchingTerm L S K} (ht' : t' ∈ shiftEtaPoly P) :
    1 ≤ t'.epsDeg := by
  rw [shiftEtaPoly, List.mem_map] at ht'
  obtain ⟨t, htP, rfl⟩ := ht'
  exact hP t htP

theorem derivDeg_pos_of_mem_shiftEtaPoly {L S : Type*} {K : ℕ} {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, 1 ≤ ∑ j : Fin (K + 1), t.derivDeg j)
    {t' : SwitchingTerm L S K} (ht' : t' ∈ shiftEtaPoly P) :
    1 ≤ ∑ j : Fin (K + 1), t'.derivDeg j := by
  rw [shiftEtaPoly, List.mem_map] at ht'
  obtain ⟨t, htP, rfl⟩ := ht'
  exact hP t htP

theorem hasOrderLt_shiftEtaPoly {L S : Type*} {K : ℕ} {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, t.HasOrderLt) :
    ∀ t' ∈ shiftEtaPoly P, t'.HasOrderLt := by
  intro t' ht'
  rw [shiftEtaPoly, List.mem_map] at ht'
  obtain ⟨t, htP, rfl⟩ := ht'
  exact hP t htP

/-- Single product-rule derivative summand of a switching term `t` along derivative order `j`. -/
@[expose] def SwitchingTerm.derivTerm {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    (j : Fin K) : SwitchingTerm L S K where
  epsDeg := t.epsDeg
  etaDeg := t.etaDeg
  coeff := t.coeff * (t.derivDeg j.castSucc : ℝ)
  derivDeg := fun l =>
    if l = j.castSucc then t.derivDeg j.castSucc - 1
    else if l = j.succ then t.derivDeg j.succ + 1
    else t.derivDeg l
  interaction := t.interaction

@[simp]
theorem SwitchingTerm.derivTerm_epsDeg {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    (j : Fin K) : (t.derivTerm j).epsDeg = t.epsDeg :=
  rfl

@[simp]
theorem SwitchingTerm.derivTerm_etaDeg {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    (j : Fin K) : (t.derivTerm j).etaDeg = t.etaDeg :=
  rfl

@[simp]
theorem SwitchingTerm.derivTerm_coeff {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    (j : Fin K) : (t.derivTerm j).coeff = t.coeff * (t.derivDeg j.castSucc : ℝ) :=
  rfl

@[simp]
theorem SwitchingTerm.derivTerm_interaction {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    (j : Fin K) : (t.derivTerm j).interaction = t.interaction :=
  rfl

@[simp]
theorem SwitchingTerm.derivTerm_derivDeg_castSucc {L S : Type*} {K : ℕ}
    (t : SwitchingTerm L S K) (j : Fin K) :
    (t.derivTerm j).derivDeg j.castSucc = t.derivDeg j.castSucc - 1 := by
  simp [SwitchingTerm.derivTerm]

@[simp]
theorem SwitchingTerm.derivTerm_derivDeg_succ {L S : Type*} {K : ℕ}
    (t : SwitchingTerm L S K) (j : Fin K) :
    (t.derivTerm j).derivDeg j.succ = t.derivDeg j.succ + 1 := by
  have hne : j.succ ≠ j.castSucc :=
    Fin.ne_of_gt (by simp [Fin.lt_def])
  simp [SwitchingTerm.derivTerm, hne]

theorem SwitchingTerm.derivTerm_derivDeg_of_ne {L S : Type*} {K : ℕ}
    (t : SwitchingTerm L S K) {j : Fin K} {l : Fin (K + 1)} (hl1 : l ≠ j.castSucc)
    (hl2 : l ≠ j.succ) : (t.derivTerm j).derivDeg l = t.derivDeg l := by
  simp [SwitchingTerm.derivTerm, hl1, hl2]

/-- Formal `u`-derivative of a `SwitchingPoly`: applies the product rule across the derivative
exponents `j : Fin K` for each term. -/
@[expose] def derivPoly {L S : Type*} {K : ℕ} (P : SwitchingPoly L S K) : SwitchingPoly L S K :=
  P.flatMap fun t => List.ofFn t.derivTerm

@[simp]
theorem derivPoly_nil {L S : Type*} {K : ℕ} :
    derivPoly ([] : SwitchingPoly L S K) = [] :=
  rfl

@[simp]
theorem derivPoly_cons {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    (ts : SwitchingPoly L S K) :
    derivPoly (t :: ts) = List.ofFn t.derivTerm ++ derivPoly ts :=
  rfl

theorem mem_derivPoly_iff {L S : Type*} {K : ℕ} {P : SwitchingPoly L S K}
    {t' : SwitchingTerm L S K} :
    t' ∈ derivPoly P ↔ ∃ t ∈ P, ∃ j : Fin K, t' = t.derivTerm j := by
  simp [derivPoly, List.mem_flatMap, List.mem_ofFn, eq_comm]

private lemma evalHamPoly_ofFn {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] :
    ∀ {K m : ℕ} (g : Fin m → SwitchingTerm L S K) (f : ℝ → ℝ) (ε η u : ℝ),
      evalHamPoly (List.ofFn g) f ε η u =
        ∑ j : Fin m, (g j).scalarVal f ε η u • (g j).interaction.localHamiltonian Finset.univ
  | _, 0, _, f, ε, η, u => by
      simp [List.ofFn_zero, evalHamPoly_nil]
  | K, m + 1, g, f, ε, η, u => by
      rw [List.ofFn_succ, evalHamPoly_cons, evalHamPoly_ofFn (fun j => g j.succ) f ε η u,
        Fin.sum_univ_succ]

private lemma castSucc_ne_succ {K : ℕ} (j : Fin K) : j.castSucc ≠ j.succ := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_succ] at this
  omega

private lemma derivMonomial_derivTerm_eq {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    (j : Fin K) (f : ℝ → ℝ) (u : ℝ) :
    (t.derivTerm j).derivMonomial f u =
      (∏ i ∈ Finset.univ.erase j.castSucc, iteratedDeriv (i : ℕ) f u ^ t.derivDeg i) *
        (iteratedDeriv (j : ℕ) f u ^ (t.derivDeg j.castSucc - 1) *
          iteratedDeriv ((j : ℕ) + 1) f u) := by
  have hne : j.succ ≠ j.castSucc := (castSucc_ne_succ j).symm
  have hmem_succ : j.succ ∈ Finset.univ.erase j.castSucc :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  unfold SwitchingTerm.derivMonomial
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j.castSucc),
    ← Finset.mul_prod_erase (Finset.univ.erase j.castSucc) _ hmem_succ]
  symm
  rw [← Finset.mul_prod_erase (Finset.univ.erase j.castSucc) _ hmem_succ]
  have hrest :
      (∏ i ∈ (Finset.univ.erase j.castSucc).erase j.succ,
        iteratedDeriv (i : ℕ) f u ^ t.derivDeg i) =
      (∏ i ∈ (Finset.univ.erase j.castSucc).erase j.succ,
        iteratedDeriv (i : ℕ) f u ^ (t.derivTerm j).derivDeg i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi1 : i ≠ j.succ := (Finset.mem_erase.mp hi).1
    have hi2 : i ≠ j.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [SwitchingTerm.derivTerm, hi1, hi2]
  rw [hrest]
  simp only [SwitchingTerm.derivTerm, Fin.val_castSucc, Fin.val_succ, ↓reduceIte, hne, pow_succ]
  ring

private lemma hasDerivAt_derivMonomial {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    {f : ℝ → ℝ} (hf : ContDiff ℝ K f) (ht : t.HasOrderLt) (u : ℝ) :
    HasDerivAt (t.derivMonomial f)
      (∑ j : Fin K, (t.derivDeg j.castSucc : ℝ) * (t.derivTerm j).derivMonomial f u) u := by
  let g : Fin (K + 1) → ℝ → ℝ := fun l r => iteratedDeriv (l : ℕ) f r ^ t.derivDeg l
  let g' : Fin (K + 1) → ℝ := fun l =>
    (t.derivDeg l : ℝ) * iteratedDeriv (l : ℕ) f u ^ (t.derivDeg l - 1) *
      iteratedDeriv ((l : ℕ) + 1) f u
  have hg : ∀ l ∈ (Finset.univ : Finset (Fin (K + 1))), HasDerivAt (g l) (g' l) u := by
    intro l _
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ l.isLt) with hK | hlK
    · have hl_last : l = Fin.last K := Fin.ext hK
      have hd0 : t.derivDeg l = 0 := hl_last ▸ ht
      have hconst : g l = fun _ => 1 := funext fun r => by simp [g, hd0]
      have hg'0 : g' l = 0 := by simp [g', hd0]
      rw [hconst, hg'0]
      exact hasDerivAt_const u 1
    · exact (hasDerivAt_iteratedDeriv_of_lt hf hlK u).pow (t.derivDeg l)
  have hprod := HasDerivAt.fun_finsetProd hg
  have hfun : (fun r => ∏ l ∈ (Finset.univ : Finset (Fin (K + 1))), g l r) = t.derivMonomial f :=
    rfl
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  rw [Fin.sum_univ_castSucc]
  have hlast : (∏ i ∈ Finset.univ.erase (Fin.last K), g i u) • g' (Fin.last K) = 0 := by
    have hd0 : t.derivDeg (Fin.last K) = 0 := ht
    simp [g', hd0]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, derivMonomial_derivTerm_eq t j f u]
  simp only [g, g', Fin.val_castSucc]
  ring

private lemma hasDerivAt_scalarVal {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    {f : ℝ → ℝ} (hf : ContDiff ℝ K f) (ht : t.HasOrderLt) (ε η u : ℝ) :
    HasDerivAt (t.scalarVal f ε η)
      (∑ j : Fin K, (t.derivTerm j).scalarVal f ε η u) u := by
  have h := (hasDerivAt_derivMonomial t hf ht u).const_mul (t.coeff * ε ^ t.epsDeg * η ^ t.etaDeg)
  refine h.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [SwitchingTerm.scalarVal, SwitchingTerm.derivTerm]
  ring

/-- Exact `u`-derivative of `evalHamPoly P f ε η u` when `f` is `C^K` and every term of `P` has
`HasOrderLt`. -/
theorem hasDerivAt_evalHamPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (P : SwitchingPoly L S K) {f : ℝ → ℝ} (hf : ContDiff ℝ K f) (ε η u : ℝ)
    (hord : ∀ t ∈ P, t.HasOrderLt) :
    HasDerivAt (fun r => evalHamPoly P f ε η r) (evalHamPoly (derivPoly P) f ε η u) u := by
  let _ : NormedAlgebra ℝ (Matrix (↥(Finset.univ : Finset L) → S)
      (↥(Finset.univ : Finset L) → S) ℂ) := Matrix.l2OpNormedAlgebraReal
  induction P with
  | nil =>
      simp_rw [evalHamPoly_nil]
      have h0 : derivPoly ([] : SwitchingPoly L S K) = [] := rfl
      rw [h0, evalHamPoly_nil]
      exact hasDerivAt_const u 0
  | cons t ts ih =>
      have ht_ord : t.HasOrderLt := hord t List.mem_cons_self
      have hts_ord : ∀ s ∈ ts, s.HasOrderLt := fun s hs => hord s (List.mem_cons_of_mem t hs)
      have hdp : derivPoly (t :: ts) = List.ofFn t.derivTerm ++ derivPoly ts := rfl
      simp_rw [evalHamPoly_cons]
      rw [hdp, evalHamPoly_append]
      have ht_deriv : HasDerivAt
          (fun r => t.scalarVal f ε η r • t.interaction.localHamiltonian Finset.univ)
          (evalHamPoly (List.ofFn t.derivTerm) f ε η u) u := by
        have hsm := (hasDerivAt_scalarVal t hf ht_ord ε η u).smul_const
          (t.interaction.localHamiltonian Finset.univ)
        refine hsm.congr_deriv ?_
        rw [evalHamPoly_ofFn, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rfl
      exact ht_deriv.add (ih hts_ord)

theorem epsDeg_pos_of_mem_derivPoly {L S : Type*} {K : ℕ} {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, 1 ≤ t.epsDeg) {t' : SwitchingTerm L S K} (ht' : t' ∈ derivPoly P) :
    1 ≤ t'.epsDeg := by
  rw [derivPoly, List.mem_flatMap] at ht'
  obtain ⟨t, htP, hmem⟩ := ht'
  rw [List.mem_ofFn] at hmem
  obtain ⟨j, rfl⟩ := hmem
  exact hP t htP

theorem derivDeg_pos_of_mem_derivPoly {L S : Type*} {K : ℕ} {P : SwitchingPoly L S K}
    {t' : SwitchingTerm L S K} (ht' : t' ∈ derivPoly P) :
    1 ≤ ∑ l : Fin (K + 1), t'.derivDeg l := by
  rw [derivPoly, List.mem_flatMap] at ht'
  obtain ⟨t, _, hmem⟩ := ht'
  rw [List.mem_ofFn] at hmem
  obtain ⟨j, rfl⟩ := hmem
  have h1 : 1 ≤ (t.derivTerm j).derivDeg j.succ := by
    have hne : j.succ ≠ j.castSucc := (castSucc_ne_succ j).symm
    simp [SwitchingTerm.derivTerm, hne]
  exact h1.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j.succ))

theorem strictDeriv_of_mem_derivPoly {L S : Type*} {K : ℕ} {P : SwitchingPoly L S K}
    {t' : SwitchingTerm L S K} (ht' : t' ∈ derivPoly P) :
    1 ≤ ∑ j : Fin K, t'.derivDeg j.succ := by
  rw [derivPoly, List.mem_flatMap] at ht'
  obtain ⟨t, _, hmem⟩ := ht'
  rw [List.mem_ofFn] at hmem
  obtain ⟨j, rfl⟩ := hmem
  have h1 : 1 ≤ (t.derivTerm j).derivDeg j.succ := by
    have hne : j.succ ≠ j.castSucc := (castSucc_ne_succ j).symm
    simp [SwitchingTerm.derivTerm, hne]
  exact h1.trans (Finset.single_le_sum (f := fun m : Fin K => (t.derivTerm j).derivDeg m.succ)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

theorem isAdmissible_shiftEtaPoly_derivPoly {L S : Type*} {K : ℕ} {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, t.IsAdmissible) :
    ∀ t' ∈ shiftEtaPoly (derivPoly P), t'.IsAdmissible := by
  intro t' ht'
  rw [shiftEtaPoly, List.mem_map] at ht'
  obtain ⟨s, hs, rfl⟩ := ht'
  refine
    { posEps := epsDeg_pos_of_mem_derivPoly (fun t ht => (hP t ht).posEps) (t' := s) hs
      posDeriv := derivDeg_pos_of_mem_derivPoly (t' := s) hs
      strictDerivOfEtaPos := fun _ => strictDeriv_of_mem_derivPoly (t' := s) hs
      zeroDerivAtEtaZero := fun h0 => by simp at h0 }

end BasicPolyOps

/-! ### 5. Commutator and Inverse-Liouvillian Polynomial Operations -/

section CommAndInvLiouvillianOps

/-- Term-level negative-`i` commutator product combining `p` and `q`. -/
@[expose] def SwitchingTerm.negIComm {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (p q : SwitchingTerm L S K) : SwitchingTerm L S K where
  epsDeg := p.epsDeg + q.epsDeg
  etaDeg := p.etaDeg + q.etaDeg
  coeff := p.coeff * q.coeff
  derivDeg := fun j => p.derivDeg j + q.derivDeg j
  interaction := negICommInteraction p.interaction q.interaction

section NegICommProj
variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {K : ℕ}
variable (p q : SwitchingTerm L S K)

@[simp] theorem SwitchingTerm.negIComm_epsDeg : (p.negIComm q).epsDeg = p.epsDeg + q.epsDeg := rfl
@[simp] theorem SwitchingTerm.negIComm_etaDeg : (p.negIComm q).etaDeg = p.etaDeg + q.etaDeg := rfl
@[simp] theorem SwitchingTerm.negIComm_coeff : (p.negIComm q).coeff = p.coeff * q.coeff := rfl
@[simp] theorem SwitchingTerm.negIComm_derivDeg (j : Fin (K + 1)) :
    (p.negIComm q).derivDeg j = p.derivDeg j + q.derivDeg j := rfl
@[simp] theorem SwitchingTerm.negIComm_interaction :
    (p.negIComm q).interaction = negICommInteraction p.interaction q.interaction := rfl

end NegICommProj

/-- Bilinear negative-`i` commutator of two switching polynomials. -/
@[expose] def negICommPoly {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {K : ℕ}
    (P Q : SwitchingPoly L S K) : SwitchingPoly L S K :=
  P.flatMap fun p => Q.map fun q => p.negIComm q

@[simp]
theorem negICommPoly_nil_left {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (Q : SwitchingPoly L S K) :
    negICommPoly ([] : SwitchingPoly L S K) Q = [] :=
  rfl

@[simp]
theorem negICommPoly_cons_left {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (p : SwitchingTerm L S K) (P Q : SwitchingPoly L S K) :
    negICommPoly (p :: P) Q = Q.map (p.negIComm ·) ++ negICommPoly P Q :=
  rfl

theorem mem_negICommPoly_iff {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {K : ℕ}
    {P Q : SwitchingPoly L S K} {t : SwitchingTerm L S K} :
    t ∈ negICommPoly P Q ↔ ∃ p ∈ P, ∃ q ∈ Q, t = p.negIComm q := by
  simp [negICommPoly, List.mem_flatMap, List.mem_map, eq_comm]

/-- Iterated negative-`i` commutator of switching polynomials. -/
@[expose] def iterNegICommPoly {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} :
    ∀ {k : ℕ}, (Fin k → SwitchingPoly L S K) → SwitchingPoly L S K → SwitchingPoly L S K
  | 0, _, Q => Q
  | k + 1, P, Q =>
      negICommPoly (P (Fin.last k)) (iterNegICommPoly (fun j => P j.castSucc) Q)

@[simp]
theorem iterNegICommPoly_zero {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {K : ℕ}
    (P : Fin 0 → SwitchingPoly L S K) (Q : SwitchingPoly L S K) :
    iterNegICommPoly P Q = Q := by
  rw [iterNegICommPoly.eq_1]

@[simp]
theorem iterNegICommPoly_succ {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {K : ℕ}
    {k : ℕ} (P : Fin (k + 1) → SwitchingPoly L S K) (Q : SwitchingPoly L S K) :
    iterNegICommPoly P Q =
      negICommPoly (P (Fin.last k)) (iterNegICommPoly (fun j => P j.castSucc) Q) := by
  rw [iterNegICommPoly.eq_2]

private lemma scalarVal_negIComm {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} (p q : SwitchingTerm L S K) (f : ℝ → ℝ) (ε η u : ℝ) :
    (p.negIComm q).scalarVal f ε η u = p.scalarVal f ε η u * q.scalarVal f ε η u := by
  unfold SwitchingTerm.scalarVal SwitchingTerm.derivMonomial SwitchingTerm.negIComm
  simp only [pow_add, Finset.prod_mul_distrib]
  ring

private lemma evalHamPoly_map_negIComm_left {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (p : SwitchingTerm L S K) (Q : SwitchingPoly L S K)
    (f : ℝ → ℝ) (ε η u : ℝ) :
    evalHamPoly (Q.map fun q => p.negIComm q) f ε η u =
      (-Complex.I) • ((p.scalarVal f ε η u • p.interaction.localHamiltonian Finset.univ) *
          evalHamPoly Q f ε η u -
        evalHamPoly Q f ε η u *
          (p.scalarVal f ε η u • p.interaction.localHamiltonian Finset.univ)) := by
  let Hp := p.interaction.localHamiltonian Finset.univ
  induction Q with
  | nil =>
      simp [evalHamPoly_nil]
  | cons q qs ih =>
      rw [List.map_cons, evalHamPoly_cons, evalHamPoly_cons, ih, scalarVal_negIComm]
      have hterm : (p.scalarVal f ε η u * q.scalarVal f ε η u) •
            (p.negIComm q).interaction.localHamiltonian Finset.univ =
          (-Complex.I) • ((p.scalarVal f ε η u • Hp) *
              (q.scalarVal f ε η u • q.interaction.localHamiltonian Finset.univ) -
            (q.scalarVal f ε η u • q.interaction.localHamiltonian Finset.univ) *
              (p.scalarVal f ε η u • Hp)) := by
        change (p.scalarVal f ε η u * q.scalarVal f ε η u) •
            (negICommInteraction p.interaction q.interaction).localHamiltonian Finset.univ = _
        rw [localHamiltonian_negICommInteraction, ← Complex.coe_smul, ← Complex.coe_smul,
          ← Complex.coe_smul, Complex.ofReal_mul]
        simp only [Hp, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul]
        congr 1
        · congr 1; ring
        · congr 1; ring
      rw [hterm, mul_add, add_mul, ← smul_add]
      congr 1
      abel

theorem evalHamPoly_negICommPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (P Q : SwitchingPoly L S K) (f : ℝ → ℝ) (ε η u : ℝ) :
    evalHamPoly (negICommPoly P Q) f ε η u =
      (-Complex.I) • (evalHamPoly P f ε η u * evalHamPoly Q f ε η u -
        evalHamPoly Q f ε η u * evalHamPoly P f ε η u) := by
  induction P with
  | nil =>
      simp [negICommPoly, evalHamPoly_nil]
  | cons p ps ih =>
      have hflat : negICommPoly (p :: ps) Q =
          (Q.map fun q => p.negIComm q) ++ negICommPoly ps Q := rfl
      rw [hflat, evalHamPoly_append, evalHamPoly_map_negIComm_left, ih, evalHamPoly_cons,
        add_mul, mul_add, ← smul_add]
      congr 1
      abel

theorem evalHamPoly_iterNegICommPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} :
    ∀ {k : ℕ} (P : Fin k → SwitchingPoly L S K) (Q : SwitchingPoly L S K)
      (f : ℝ → ℝ) (ε η u : ℝ),
      evalHamPoly (iterNegICommPoly P Q) f ε η u =
        (-Complex.I) ^ k •
          iterCommMat (fun j => evalHamPoly (P j) f ε η u) (evalHamPoly Q f ε η u)
  | 0, P, Q, f, ε, η, u => by
      simp
  | k + 1, P, Q, f, ε, η, u => by
      rw [iterNegICommPoly_succ, evalHamPoly_negICommPoly,
        evalHamPoly_iterNegICommPoly (fun j => P j.castSucc) Q f ε η u, iterCommMat_succ,
        pow_succ']
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul]

theorem isAdmissible_negICommPoly {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} {P Q : SwitchingPoly L S K} (hP : ∀ p ∈ P, p.IsAdmissible)
    (hQ : ∀ q ∈ Q, q.IsAdmissible) :
    ∀ t ∈ negICommPoly P Q, t.IsAdmissible := by
  intro t ht
  rw [negICommPoly, List.mem_flatMap] at ht
  obtain ⟨p, hpP, hmem⟩ := ht
  rw [List.mem_map] at hmem
  obtain ⟨q, hqQ, rfl⟩ := hmem
  have hp := hP p hpP
  have hq := hQ q hqQ
  refine
    { posEps := hp.posEps.trans (Nat.le_add_right _ _)
      posDeriv := by
        change 1 ≤ ∑ j : Fin (K + 1), (p.derivDeg j + q.derivDeg j)
        rw [Finset.sum_add_distrib]
        exact hp.posDeriv.trans (Nat.le_add_right _ _)
      strictDerivOfEtaPos := fun hη => by
        change 1 ≤ ∑ j : Fin K, (p.derivDeg j.succ + q.derivDeg j.succ)
        rw [Finset.sum_add_distrib]
        rcases Nat.eq_zero_or_pos p.etaDeg with hp0 | hp1
        · have hq1 : 1 ≤ q.etaDeg := by
            change 1 ≤ p.etaDeg + q.etaDeg at hη
            omega
          exact (hq.strictDerivOfEtaPos hq1).trans (Nat.le_add_left _ _)
        · exact (hp.strictDerivOfEtaPos hp1).trans (Nat.le_add_right _ _)
      zeroDerivAtEtaZero := fun hη0 j => by
        change p.etaDeg + q.etaDeg = 0 at hη0
        have hp0 : p.etaDeg = 0 := by omega
        have hq0 : q.etaDeg = 0 := by omega
        change p.derivDeg j.succ + q.derivDeg j.succ = 0
        rw [hp.zeroDerivAtEtaZero hp0 j, hq.zeroDerivAtEtaZero hq0 j] }

theorem hasOrderLt_negICommPoly {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} {P Q : SwitchingPoly L S K} (hP : ∀ p ∈ P, p.HasOrderLt)
    (hQ : ∀ q ∈ Q, q.HasOrderLt) :
    ∀ t ∈ negICommPoly P Q, t.HasOrderLt := by
  intro t ht
  rw [negICommPoly, List.mem_flatMap] at ht
  obtain ⟨p, hpP, hmem⟩ := ht
  rw [List.mem_map] at hmem
  obtain ⟨q, hqQ, rfl⟩ := hmem
  change p.derivDeg (Fin.last K) + q.derivDeg (Fin.last K) = 0
  rw [hP p hpP, hQ q hqQ]

theorem isAdmissible_iterNegICommPoly {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} :
    ∀ {k : ℕ} {P : Fin k → SwitchingPoly L S K} {Q : SwitchingPoly L S K},
      (∀ j, ∀ p ∈ P j, p.IsAdmissible) → (∀ q ∈ Q, q.IsAdmissible) →
      ∀ t ∈ iterNegICommPoly P Q, t.IsAdmissible
  | 0, _, _, _, hQ, t, ht => hQ t ht
  | _ + 1, _, _, hP, hQ, t, ht =>
      isAdmissible_negICommPoly (hP (Fin.last _))
        (isAdmissible_iterNegICommPoly (fun j => hP j.castSucc) hQ) t ht

theorem hasOrderLt_iterNegICommPoly {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {K : ℕ} :
    ∀ {k : ℕ} {P : Fin k → SwitchingPoly L S K} {Q : SwitchingPoly L S K},
      (∀ j, ∀ p ∈ P j, p.HasOrderLt) → (∀ q ∈ Q, q.HasOrderLt) →
      ∀ t ∈ iterNegICommPoly P Q, t.HasOrderLt
  | 0, _, _, _, hQ, t, ht => hQ t ht
  | _ + 1, _, _, hP, hQ, t, ht =>
      hasOrderLt_negICommPoly (hP (Fin.last _))
        (hasOrderLt_iterNegICommPoly (fun j => hP j.castSucc) hQ) t ht

/-- Apply the inverse-Liouvillian interaction map `invLiouvillianInteraction G H₀ hH₀ w` to
every term of a switching polynomial `P`. -/
@[expose] def invLiouvillianPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) (P : SwitchingPoly L S K) : SwitchingPoly L S K :=
  P.map fun t => { t with interaction := invLiouvillianInteraction G H₀ hH₀ w t.interaction }

@[simp]
theorem invLiouvillianPoly_nil {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) :
    invLiouvillianPoly G H₀ hH₀ w ([] : SwitchingPoly L S K) = [] :=
  rfl

@[simp]
theorem invLiouvillianPoly_cons {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) (t : SwitchingTerm L S K)
    (ts : SwitchingPoly L S K) :
    invLiouvillianPoly G H₀ hH₀ w (t :: ts) =
      { t with interaction := invLiouvillianInteraction G H₀ hH₀ w t.interaction } ::
        invLiouvillianPoly G H₀ hH₀ w ts :=
  rfl

theorem invLiouvillianPoly_singleton {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) (t : SwitchingTerm L S K) :
    invLiouvillianPoly G H₀ hH₀ w [t] =
      [{ t with interaction := invLiouvillianInteraction G H₀ hH₀ w t.interaction }] :=
  rfl

theorem invLiouvillianPoly_filter {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) (P : SwitchingPoly L S K)
    (q : SwitchingTerm L S K → Bool) :
    (invLiouvillianPoly G H₀ hH₀ w P).filter q =
      invLiouvillianPoly G H₀ hH₀ w (P.filter fun t =>
        q { t with interaction := invLiouvillianInteraction G H₀ hH₀ w t.interaction }) := by
  simp [invLiouvillianPoly, List.filter_map, Function.comp_def]

theorem mem_invLiouvillianPoly_iff {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} {G : SimpleGraph L}
    {H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ}
    {hH₀ : H₀.IsHermitian} {w : ℝ → ℝ} {P : SwitchingPoly L S K} {t' : SwitchingTerm L S K} :
    t' ∈ invLiouvillianPoly G H₀ hH₀ w P ↔
      ∃ t ∈ P,
        t' = { t with interaction := invLiouvillianInteraction G H₀ hH₀ w t.interaction } := by
  simp [invLiouvillianPoly, eq_comm]

private lemma continuous_exp_conj_mat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ M : Matrix ι ι ℂ) :
    Continuous fun s : ℝ =>
      NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀) * M *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  have hL : Differentiable ℝ fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀) := by
    intro s
    have hA : HasDerivAt (fun r : ℝ => (Complex.I * (r : ℂ)) • H₀) (Complex.I • H₀) s := by
      have hc : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
      simpa [Complex.coe_smul] using hc.smul_const H₀
    exact (hasDerivAt_exp_comp hA).differentiableAt
  have hR : Differentiable ℝ fun s : ℝ => NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀) := by
    intro s
    have hA : HasDerivAt (fun r : ℝ => -(Complex.I * (r : ℂ)) • H₀) (-(Complex.I • H₀)) s := by
      have hc : HasDerivAt (fun r : ℝ => (-Complex.I) * (r : ℂ)) (-Complex.I) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-Complex.I)
      have hc' : HasDerivAt (fun r : ℝ => -(Complex.I * (r : ℂ))) (-Complex.I) s := by
        simpa [neg_mul] using hc
      simpa [neg_smul] using hc'.smul_const H₀
    exact (hasDerivAt_exp_comp hA).differentiableAt
  exact (hL.continuous.mul continuous_const).mul hR.continuous

theorem evalHamPoly_invLiouvillianPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L) (hG : G.Connected)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) {w : ℝ → ℝ} (hw_int : MeasureTheory.Integrable w)
    {p_w : ℝ} (hpw : 0 < p_w)
    (hdecay : ∃ C > 0, ∀ t : ℝ, |w t| ≤ C * Real.exp (-|t| ^ p_w))
    (P : SwitchingPoly L S K) (f : ℝ → ℝ) (ε η u : ℝ) :
    evalHamPoly (invLiouvillianPoly G H₀ hH₀ w P) f ε η u =
      ∫ t : ℝ, (w t : ℂ) • ∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀) * evalHamPoly P f ε η u *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀) := by
  induction P with
  | nil =>
      simp [invLiouvillianPoly, evalHamPoly_nil]
  | cons p ps ih =>
      rw [invLiouvillianPoly, List.map_cons, evalHamPoly_cons, evalHamPoly_cons]
      change p.scalarVal f ε η u •
          (invLiouvillianInteraction G H₀ hH₀ w p.interaction).localHamiltonian Finset.univ +
          evalHamPoly (invLiouvillianPoly G H₀ hH₀ w ps) f ε η u = _
      rw [localHamiltonian_invLiouvillianInteraction G hG H₀ hH₀ hw_int hpw hdecay p.interaction,
        ih]
      set c : ℂ := (p.scalarVal f ε η u : ℂ)
      set Hp := p.interaction.localHamiltonian Finset.univ
      set Hps := evalHamPoly ps f ε η u
      have hsmul : (p.scalarVal f ε η u : ℝ) •
            (∫ t : ℝ, (w t : ℂ) • ∫ s in (0 : ℝ)..t,
              NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀) * Hp *
                NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀)) =
          ∫ t : ℝ, (w t : ℂ) • ∫ s in (0 : ℝ)..t,
            NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀) * (c • Hp) *
              NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀) := by
        rw [← Complex.coe_smul, ← MeasureTheory.integral_smul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        change c • (w t : ℂ) • _ = _
        rw [smul_comm c (w t : ℂ), ← intervalIntegral.integral_smul]
        congr 1
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      have hInt1 : MeasureTheory.Integrable fun t : ℝ => (w t : ℂ) • ∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀) * (c • Hp) *
            NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀) :=
        integrable_invLiouvillian_integrand hH₀ (c • Hp) hw_int hpw hdecay
      have hInt2 : MeasureTheory.Integrable fun t : ℝ => (w t : ℂ) • ∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀) * Hps *
            NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀) :=
        integrable_invLiouvillian_integrand hH₀ Hps hw_int hpw hdecay
      rw [hsmul, ← MeasureTheory.integral_add hInt1 hInt2]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      have hi1 := (continuous_exp_conj_mat H₀ (c • Hp)).intervalIntegrable (μ := volume) 0 t
      have hi2 := (continuous_exp_conj_mat H₀ Hps).intervalIntegrable (μ := volume) 0 t
      rw [← smul_add, ← intervalIntegral.integral_add hi1 hi2]
      congr 1
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← Complex.coe_smul]
      simp only [mul_add, add_mul, c]

theorem isAdmissible_invLiouvillianPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, t.IsAdmissible) :
    ∀ t' ∈ invLiouvillianPoly G H₀ hH₀ w P, t'.IsAdmissible := by
  intro t' ht'
  rw [invLiouvillianPoly, List.mem_map] at ht'
  obtain ⟨t, htP, rfl⟩ := ht'
  have h := hP t htP
  exact ⟨h.posEps, h.posDeriv, h.strictDerivOfEtaPos, h.zeroDerivAtEtaZero⟩

theorem hasOrderLt_invLiouvillianPoly {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] {K : ℕ} (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ) {P : SwitchingPoly L S K}
    (hP : ∀ t ∈ P, t.HasOrderLt) :
    ∀ t' ∈ invLiouvillianPoly G H₀ hH₀ w P, t'.HasOrderLt := by
  intro t' ht'
  rw [invLiouvillianPoly, List.mem_map] at ht'
  obtain ⟨t, htP, rfl⟩ := ht'
  exact hP t htP

end CommAndInvLiouvillianOps

/-! ### 6. Scalar and SLT Norm Bounds -/

section NormBounds

/-- Uniform bound on `|t.derivMonomial f u|` in terms of a bound `Mf` on `‖iteratedDeriv j f u‖`.
-/
theorem SwitchingTerm.abs_derivMonomial_le {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    (f : ℝ → ℝ) (u Mf : ℝ)
    (hf_bd : ∀ j : Fin (K + 1), ‖iteratedDeriv (j : ℕ) f u‖ ≤ Mf) :
    |t.derivMonomial f u| ≤ Mf ^ (∑ j : Fin (K + 1), t.derivDeg j) := by
  unfold SwitchingTerm.derivMonomial
  rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
  rw [abs_pow]
  have hj := hf_bd j
  rw [Real.norm_eq_abs] at hj
  exact pow_le_pow_left₀ (abs_nonneg _) hj _

/-- Scalar bound `|t.scalarVal f ε η u| ≤ |t.coeff| * |ε|^t.epsDeg * |η|^t.etaDeg * Mf^deg`. -/
theorem SwitchingTerm.abs_scalarVal_le {L S : Type*} {K : ℕ} (t : SwitchingTerm L S K)
    (f : ℝ → ℝ) (ε η u Mf : ℝ)
    (hf_bd : ∀ j : Fin (K + 1), ‖iteratedDeriv (j : ℕ) f u‖ ≤ Mf) :
    |t.scalarVal f ε η u| ≤
      |t.coeff| * |ε| ^ t.epsDeg * |η| ^ t.etaDeg * Mf ^ (∑ j : Fin (K + 1), t.derivDeg j) := by
  unfold SwitchingTerm.scalarVal
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
  exact mul_le_mul_of_nonneg_left (t.abs_derivMonomial_le f u Mf hf_bd) (by positivity)

/-- Term-by-term SLT interaction norm bound for `evalInterPoly P f ε η u`. -/
theorem sltInteractionNorm_evalInterPoly_le {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L) (b p : ℝ)
    (P : SwitchingPoly L S K) (f : ℝ → ℝ) (ε η u Mf : ℝ)
    (hf_bd : ∀ t ∈ P, ∀ j : Fin (K + 1), ‖iteratedDeriv (j : ℕ) f u‖ ≤ Mf) :
    sltInteractionNorm G b p (evalInterPoly P f ε η u) ≤
      (P.map fun t => |t.coeff| * |ε| ^ t.epsDeg * |η| ^ t.etaDeg *
        Mf ^ (∑ j : Fin (K + 1), t.derivDeg j) *
        sltInteractionNorm G b p t.interaction).sum := by
  induction P with
  | nil =>
      simp [evalInterPoly_nil]
  | cons t ts ih =>
      rw [evalInterPoly_cons, List.map_cons, List.sum_cons]
      have hterm : sltInteractionNorm G b p (t.evalInter f ε η u) ≤
          |t.coeff| * |ε| ^ t.epsDeg * |η| ^ t.etaDeg *
            Mf ^ (∑ j : Fin (K + 1), t.derivDeg j) *
            sltInteractionNorm G b p t.interaction := by
        rw [SwitchingTerm.evalInter, sltInteractionNorm_realSmul]
        exact mul_le_mul_of_nonneg_right
          (t.abs_scalarVal_le f ε η u Mf (hf_bd t List.mem_cons_self))
          (sltInteractionNorm_nonneg G b p t.interaction)
      have htail := ih fun s hs => hf_bd s (List.mem_cons_of_mem t hs)
      exact (sltInteractionNorm_add_le G b p _ _).trans (add_le_add hterm htail)

/-- Term-by-term SLT interaction norm bound for `evalConstEtaZero P ε`. -/
theorem sltInteractionNorm_evalConstEtaZero_le {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] {K : ℕ} (G : SimpleGraph L) (b p : ℝ)
    (P : SwitchingPoly L S K) (ε : ℝ) :
    sltInteractionNorm G b p (evalConstEtaZero P ε) ≤
      (P.map fun t => |t.coeff| * |ε| ^ t.epsDeg *
        sltInteractionNorm G b p t.interaction).sum := by
  induction P with
  | nil =>
      simp [evalConstEtaZero_nil]
  | cons t ts ih =>
      rw [evalConstEtaZero_cons, List.map_cons, List.sum_cons]
      have hterm : sltInteractionNorm G b p
            (realSmulInteraction (t.coeff * ε ^ t.epsDeg) t.interaction) ≤
          |t.coeff| * |ε| ^ t.epsDeg * sltInteractionNorm G b p t.interaction := by
        rw [sltInteractionNorm_realSmul, abs_mul, abs_pow]
      exact (sltInteractionNorm_add_le G b p _ _).trans (add_le_add hterm ih)

end NormBounds

end PaperLib.QuantumSpin

end
