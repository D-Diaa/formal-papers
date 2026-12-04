module

public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations

import PaperLib.Analysis.OperatorAlgebraClassification.ConnesFactorReduction
import PaperLib.Analysis.OperatorAlgebraClassification.ConnesQwep
import PaperLib.Analysis.OperatorAlgebraClassification.QwepTsirelson
import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonConnes
import Mathlib.Tactic.TFAE

/-!
# Kirchberg–Ozawa–Fritz–Junge Equivalence of CEP, QWEP, and Tsirelson's Problem

Pure-formalization under standard Lean axioms of the
Kirchberg–Ozawa–Fritz–Junge–Navascués–Palazuelos–Pérez-García–
Scholz–Werner equivalence among Connes's Embedding Problem, its Type $\mathrm{II}_1$ factor
specialization, Kirchberg's QWEP Conjecture, and Tsirelson's Problem, together with base cases in
standard Lean axioms, Bell-hyperplane correlation separation, and refutation-transfer
consequences.

## Main declarations

- Base-case (under standard Lean axioms) and separation witnesses:
  `CStarAlgebra.quantum_correlation_wep_cep_base_cases`,
  `CStarAlgebra.not_tsirelsonProblem_of_exists_correlation_separation`.
- Main equivalence theorem:
  `CStarAlgebra.kirchberg_ozawa_fritz_junge_tfae`.
- Refutation and Bell-separation transfer consequences:
  `CStarAlgebra.kirchberg_connes_tsirelson_refutation_transfers`.
-/

@[expose] public section

open scoped ComplexOrder ENNReal
open TopologicalSpace

namespace CStarAlgebra

/-! ### Base Cases (under standard Lean axioms) and Conditional Correlation-Separation Witnesses -/

section StandardAxiomsWitnesses

/-- **Base cases (under standard Lean axioms) across all four regimes:** singleton-outcome bipartite
correlation sets
collapse ($C_q = C_{qa} = C_{qc}$), $\mathbb{C}$ satisfies Lance's WEP and Kirchberg's QWEP, and
both $\mathbb{C} \cdot 1$ and $\mathcal{B}(\mathbb{C}^k)$ ($k \ge 1$) are Connes-embeddable. -/
theorem quantum_correlation_wep_cep_base_cases (k : ℕ) (hk : 1 ≤ k) :
    (FiniteTensorCorrelations (Fin k) (Fin k) Unit Unit = {fun _ _ _ _ ↦ 1} ∧
      ApproxTensorCorrelations (Fin k) (Fin k) Unit Unit = {fun _ _ _ _ ↦ 1} ∧
      CommutingOperatorCorrelations (Fin k) (Fin k) Unit Unit = {fun _ _ _ _ ↦ 1}) ∧
    HasLanceWEP ℂ ∧ HasKirchbergQWEP ℂ ∧
    (∃ τ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin k))) →ₚ[ℂ] ℂ,
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin k))).IsConnesEmbeddable τ) :=
  ⟨approxTensorCorrelations_eq_commutingOperatorCorrelations_of_unique (Fin k) (Fin k) Unit Unit,
    hasLanceWEP_complex, hasKirchbergQWEP_complex,
    VonNeumannAlgebra.exists_isConnesEmbeddable_top_euclideanSpace hk⟩

/-- **Under standard Lean axioms, correlation separation refutes Tsirelson's problem and yields a
strict Bell
hyperplane:** any finite-alphabet commuting-operator correlation $p \in C_{qc} \setminus C_{qa}$
refutes `TsirelsonProblem` and is strictly separated from $C_{qa}$ by an explicit Bell inequality
weight table `W`. -/
theorem not_tsirelsonProblem_of_exists_correlation_separation
    {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {p : BipartiteCorrelation X Y A B}
    (hp_qc : p ∈ CommutingOperatorCorrelations X Y A B)
    (hp_not_qa : p ∉ ApproxTensorCorrelations X Y A B) :
    ¬ TsirelsonProblem ∧
      ∃ (W : X → Y → A → B → ℝ) (c : ℝ),
        (∀ q ∈ ApproxTensorCorrelations X Y A B,
          ∑ x, ∑ y, ∑ a, ∑ b, W x y a b * q x y a b < c) ∧
        c < ∑ x, ∑ y, ∑ a, ∑ b, W x y a b * p x y a b :=
  ⟨fun hTsir ↦ hp_not_qa ((hTsir X Y A B).symm ▸ hp_qc),
    exists_bellHyperplane_of_not_mem_approxTensorCorrelations hp_not_qa⟩

end StandardAxiomsWitnesses

/-! ### Kirchberg–Ozawa–Fritz–Junge Equivalence Theorem -/

section KirchbergConnesEquivalence

/-- **Kirchberg–Ozawa–Fritz–Junge equivalence theorem** (Kirchberg 1993, *Invent. Math.* 112,
449–489; Junge–Navascués–Palazuelos–Pérez-García–Scholz–Werner 2011, *J. Math. Phys.* 52, 012102;
Fritz 2012, *Rev. Math. Phys.* 24, 1250012; Ozawa 2013, *J. Math. Phys.* 54, 032202): Connes's
Embedding Problem for separable tracial von Neumann algebras, its restriction to separable Type
$\mathrm{II}_1$ factors, Kirchberg's QWEP Conjecture, and Tsirelson's Problem ($C_{qa} = C_{qc}$)
are all logically equivalent. -/
theorem kirchberg_ozawa_fritz_junge_tfae :
    List.TFAE
      [VonNeumannAlgebra.ConnesEmbeddingProblem,
       VonNeumannAlgebra.ConnesEmbeddingII1FactorProblem,
       KirchbergQWEPConjecture,
       TsirelsonProblem] := by
  tfae_have 1 → 2 := VonNeumannAlgebra.connesEmbeddingII1FactorProblem_of_connesEmbeddingProblem
  tfae_have 2 → 1 := VonNeumannAlgebra.connesEmbeddingProblem_of_connesEmbeddingII1FactorProblem
  tfae_have 1 → 3 := kirchbergQWEPConjecture_of_connesEmbeddingProblem
  tfae_have 3 → 4 := tsirelsonProblem_of_kirchbergQWEPConjecture
  tfae_have 4 → 1 := VonNeumannAlgebra.connesEmbeddingProblem_of_tsirelsonProblem
  tfae_finish

end KirchbergConnesEquivalence

/-! ### Refutation and Bell-Separation Transfer Consequences -/

section KirchbergConnesCorollaries

/-- **Conditional refutation, counterexample, and Bell-separation transfer:**
1. Any refutation of Tsirelson's Problem simultaneously refutes Connes's Embedding Problem, its
   Type $\mathrm{II}_1$ factor specialization, and Kirchberg's QWEP Conjecture, and produces both
   a separable unital $C^*$-algebra failing QWEP and WEP and a separable Type $\mathrm{II}_1$
   factor failing Connes embeddability.
2. Any finite-alphabet correlation $p \in C_{qc} \setminus C_{qa}$ simultaneously refutes all four
   global problems and yields a strict Bell inequality weight table separating $p$ from $C_{qa}$. -/
theorem kirchberg_connes_tsirelson_refutation_transfers :
    (¬ TsirelsonProblem →
      ¬ VonNeumannAlgebra.ConnesEmbeddingProblem ∧
      ¬ VonNeumannAlgebra.ConnesEmbeddingII1FactorProblem ∧
      ¬ KirchbergQWEPConjecture ∧
      (∃ (A : Type) (_ : CStarAlgebra A) (_ : SeparableSpace A),
        ¬ HasKirchbergQWEP A ∧ ¬ HasLanceWEP A) ∧
      (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (_ : SeparableSpace H) (M : VonNeumannAlgebra H) (D : M → ℝ≥0∞) (τ : M →ₚ[ℂ] ℂ),
        M.IsFactor ∧ StarProjection.IsTypeII1Factor M D ∧
          τ.IsTracialState ∧ τ.IsFaithful ∧ ¬ M.IsConnesEmbeddable τ)) ∧
    (∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        {p : BipartiteCorrelation X Y A B},
      p ∈ CommutingOperatorCorrelations X Y A B →
      p ∉ ApproxTensorCorrelations X Y A B →
      ¬ TsirelsonProblem ∧ ¬ KirchbergQWEPConjecture ∧
      ¬ VonNeumannAlgebra.ConnesEmbeddingProblem ∧
      ¬ VonNeumannAlgebra.ConnesEmbeddingII1FactorProblem ∧
      ∃ (W : X → Y → A → B → ℝ) (c : ℝ),
        (∀ q ∈ ApproxTensorCorrelations X Y A B,
          ∑ x, ∑ y, ∑ a, ∑ b, W x y a b * q x y a b < c) ∧
        c < ∑ x, ∑ y, ∑ a, ∑ b, W x y a b * p x y a b) := by
  have h1 : ¬ TsirelsonProblem →
      ¬ VonNeumannAlgebra.ConnesEmbeddingProblem ∧
      ¬ VonNeumannAlgebra.ConnesEmbeddingII1FactorProblem ∧
      ¬ KirchbergQWEPConjecture ∧
      (∃ (A : Type) (_ : CStarAlgebra A) (_ : SeparableSpace A),
        ¬ HasKirchbergQWEP A ∧ ¬ HasLanceWEP A) ∧
      (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (_ : SeparableSpace H) (M : VonNeumannAlgebra H) (D : M → ℝ≥0∞) (τ : M →ₚ[ℂ] ℂ),
        M.IsFactor ∧ StarProjection.IsTypeII1Factor M D ∧
          τ.IsTracialState ∧ τ.IsFaithful ∧ ¬ M.IsConnesEmbeddable τ) := fun h ↦ by
    have hnotCEP : ¬ VonNeumannAlgebra.ConnesEmbeddingProblem :=
      fun hCEP ↦ h ((kirchberg_ozawa_fritz_junge_tfae.out 1 4).mp hCEP)
    have hnotII1 : ¬ VonNeumannAlgebra.ConnesEmbeddingII1FactorProblem :=
      fun hII1 ↦ h ((kirchberg_ozawa_fritz_junge_tfae.out 2 4).mp hII1)
    have hnotQWEP : ¬ KirchbergQWEPConjecture :=
      fun hQWEP ↦ h ((kirchberg_ozawa_fritz_junge_tfae.out 3 4).mp hQWEP)
    have hA : ∃ (A : Type) (_ : CStarAlgebra A) (_ : SeparableSpace A),
        ¬ HasKirchbergQWEP A ∧ ¬ HasLanceWEP A := by
      have hq := hnotQWEP
      rw [kirchbergQWEPConjecture_iff] at hq
      push Not at hq
      obtain ⟨A, iA, hsep, hnoQWEP⟩ := hq
      exact ⟨A, iA, hsep, hnoQWEP, fun hWEP ↦ hnoQWEP (hasKirchbergQWEP_of_hasLanceWEP hWEP)⟩
    have hM : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (_ : SeparableSpace H) (M : VonNeumannAlgebra H) (D : M → ℝ≥0∞)
        (τ : M →ₚ[ℂ] ℂ), M.IsFactor ∧ StarProjection.IsTypeII1Factor M D ∧
          τ.IsTracialState ∧ τ.IsFaithful ∧ ¬ M.IsConnesEmbeddable τ := by
      have hii1 := hnotII1
      rw [VonNeumannAlgebra.connesEmbeddingII1FactorProblem_iff] at hii1
      push Not at hii1
      obtain ⟨H, i1, i2, i3, i4, M, D, τ, hfac, hII1, htr, hfaith, hne⟩ := hii1
      exact ⟨H, i1, i2, i3, i4, M, D, τ, hfac, hII1, htr, hfaith, hne⟩
    exact ⟨hnotCEP, hnotII1, hnotQWEP, hA, hM⟩
  refine ⟨h1, fun hp_qc hp_not_qa ↦ ?_⟩
  obtain ⟨hnotT, hsep⟩ := not_tsirelsonProblem_of_exists_correlation_separation hp_qc hp_not_qa
  obtain ⟨hnotCEP, hnotII1, hnotQWEP, _, _⟩ := h1 hnotT
  exact ⟨hnotT, hnotQWEP, hnotCEP, hnotII1, hsep⟩

end KirchbergConnesCorollaries

end CStarAlgebra
