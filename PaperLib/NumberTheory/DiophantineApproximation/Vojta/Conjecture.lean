module

public import PaperLib.NumberTheory.DiophantineApproximation.Vojta.Basic

import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.Rat

/-!
# Vojta's Conjecture for Bounded-Degree Algebraic Numbers on $\mathbb{P}^1$

This module formalizes the three canonical open-conjecture `Prop` predicates for Vojta's conjecture
for algebraic numbers of bounded degree over a number field on $\mathbb{P}^1$:

- `PaperLib.NumberField.VojtaBoundedDegreeConjecture`: the proximity-function form
  (`\ref{vojta0}`),
  $\sum_{i=1}^q m_S(b_i, \alpha) \le (2 + \varepsilon) h(\alpha) + d_k(\alpha) + c$ outside
  finitely many exceptions $\alpha \in \overline{k}$ with $[k(\alpha) : k] \le d$.
- `PaperLib.NumberField.VojtaCountingConjecture`: the non-truncated counting-function form
  (`\ref{Vojta1}`),
  $(q - 2 - \varepsilon) h(\alpha) \le d_k(\alpha) + \sum_{i=1}^q N_S(b_i, \alpha) + c$.
- `PaperLib.NumberField.VojtaTruncatedBoundedDegreeConjecture`: the truncated counting-function form
  (`\ref{Vojta2}`), replacing $N_S(b_i, \alpha)$ with $N_S^{(1)}(b_i, \alpha)$.

All three predicates are universe-polymorphic (`.{u}`) over `(k : Type u)`.
We prove under standard Lean axioms:
- the equivalence `PaperLib.NumberField.vojtaBoundedDegreeConjecture_iff_counting`;
- the implications `PaperLib.NumberField.VojtaTruncatedBoundedDegreeConjecture.to_counting` and
  `PaperLib.NumberField.VojtaTruncatedBoundedDegreeConjecture.to_boundedDegree`;
- the unconditional base case for `q ≤ 2` (`PaperLib.NumberField.vojtaBoundedDegree_of_le_two`);
- the sharpness witness showing that dropping the finite exceptional set `E` makes the proximity
  inequality false over `ℚ` with `q = 3`
  (`PaperLib.NumberField.not_vojtaBoundedDegree_without_exception`).

## Main declarations

* `PaperLib.NumberField.VojtaBoundedDegreeConjecture`,
  `PaperLib.NumberField.vojtaBoundedDegreeConjecture_def`,
  `PaperLib.NumberField.vojtaBoundedDegreeConjecture_iff`.
* `PaperLib.NumberField.VojtaCountingConjecture`,
  `PaperLib.NumberField.vojtaCountingConjecture_def`,
  `PaperLib.NumberField.vojtaCountingConjecture_iff`.
* `PaperLib.NumberField.VojtaTruncatedBoundedDegreeConjecture`,
  `PaperLib.NumberField.vojtaTruncatedBoundedDegreeConjecture_def`,
  `PaperLib.NumberField.vojtaTruncatedBoundedDegreeConjecture_iff`.
* `PaperLib.NumberField.vojtaBoundedDegreeConjecture_iff_counting`,
  `PaperLib.NumberField.VojtaTruncatedBoundedDegreeConjecture.to_counting`,
  `PaperLib.NumberField.VojtaTruncatedBoundedDegreeConjecture.to_boundedDegree`,
  `PaperLib.NumberField.vojtaBoundedDegree_of_le_two`,
  `PaperLib.NumberField.not_vojtaBoundedDegree_without_exception`.

## References

* P. Vojta, *Diophantine Approximation and Value Distribution Theory*, Lecture Notes in
  Mathematics 1239, Springer-Verlag, 1987.
* P. Vojta, *A more general ABC conjecture*, Internat. Math. Res. Notices 21 (1998), 1103–1116.
* P. Vojta, *Diophantine Approximation and Nevanlinna Theory*, Arithmetic Geometry, Lecture Notes
  in Mathematics 2009 (2011), 111–224.
-/

public section

open scoped IntermediateField NumberField
open Height Module NumberField Real

namespace PaperLib.NumberField

private instance {k : Type*} [Field k] (α : AlgebraicClosure k) :
    FiniteDimensional k k⟮α⟯ :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)

/-- **Vojta's bounded-degree conjecture on $\mathbb{P}^1$ (proximity form)**: for every number
field `k`, finite set of finite places `S`, `q` pairwise distinct points `b : Fin q ↪ k`, degree
bound `d ≥ 2`, `ε > 0`, and `c : ℝ`, the proximity inequality
`∑ i, m_S(b i, α) ≤ (2 + ε) h(α) + d_k(α) + c` holds for all but finitely many
`α : AlgebraicClosure k` with `[k(α) : k] ≤ d` and `α ≠ b i`.

Ref: P. Vojta, *Diophantine Approximation and Value Distribution Theory*, LNM 1239 (1987);
P. Vojta, *Diophantine Approximation and Nevanlinna Theory*, LNM 2009 (2011), 111–224. -/
def VojtaBoundedDegreeConjecture.{u} : Prop :=
  ∀ (k : Type u) [Field k] [NumberField k] (S : Finset (FinitePlace k)) (q : ℕ)
    (b : Fin q ↪ k) (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ∀ (c : ℝ),
    ∃ E : Finset (AlgebraicClosure k),
      ∀ α : AlgebraicClosure k,
        α ∉ E →
        (∀ i : Fin q, α ≠ algebraMap k (AlgebraicClosure k) (b i)) →
        Module.finrank k k⟮α⟯ ≤ d →
        ∑ i : Fin q, absProximityFunc k S (b i) α ≤
          (2 + ε) * absLogHeight₁ α + relLogDiscr k α + c

/-- Unfolding definition of `PaperLib.NumberField.VojtaBoundedDegreeConjecture`. -/
theorem vojtaBoundedDegreeConjecture_def.{u} :
    VojtaBoundedDegreeConjecture.{u} =
      (∀ (k : Type u) [Field k] [NumberField k] (S : Finset (FinitePlace k)) (q : ℕ)
        (b : Fin q ↪ k) (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ∀ (c : ℝ),
        ∃ E : Finset (AlgebraicClosure k),
          ∀ α : AlgebraicClosure k,
            α ∉ E →
            (∀ i : Fin q, α ≠ algebraMap k (AlgebraicClosure k) (b i)) →
            Module.finrank k k⟮α⟯ ≤ d →
            ∑ i : Fin q, absProximityFunc k S (b i) α ≤
              (2 + ε) * absLogHeight₁ α + relLogDiscr k α + c) := by
  rw [VojtaBoundedDegreeConjecture]

/-- Characterization of `PaperLib.NumberField.VojtaBoundedDegreeConjecture`. -/
theorem vojtaBoundedDegreeConjecture_iff.{u} :
    VojtaBoundedDegreeConjecture.{u} ↔
      ∀ (k : Type u) [Field k] [NumberField k] (S : Finset (FinitePlace k)) (q : ℕ)
        (b : Fin q ↪ k) (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ∀ (c : ℝ),
        ∃ E : Finset (AlgebraicClosure k),
          ∀ α : AlgebraicClosure k,
            α ∉ E →
            (∀ i : Fin q, α ≠ algebraMap k (AlgebraicClosure k) (b i)) →
            Module.finrank k k⟮α⟯ ≤ d →
            ∑ i : Fin q, absProximityFunc k S (b i) α ≤
              (2 + ε) * absLogHeight₁ α + relLogDiscr k α + c := by
  rw [vojtaBoundedDegreeConjecture_def]

/-- **Vojta's bounded-degree conjecture on $\mathbb{P}^1$ (counting form)**: for every number
field `k`, finite set of finite places `S`, `q` pairwise distinct points `b : Fin q ↪ k`, degree
bound `d ≥ 2`, `ε > 0`, and `c : ℝ`, the counting inequality
`(q - 2 - ε) h(α) ≤ d_k(α) + ∑ i, N_S(b i, α) + c` holds for all but finitely many
`α : AlgebraicClosure k` with `[k(α) : k] ≤ d` and `α ≠ b i`.

Ref: P. Vojta, *A more general ABC conjecture*, IMRN 21 (1998), 1103–1116;
P. Vojta, *Diophantine Approximation and Nevanlinna Theory*, LNM 2009 (2011), 111–224. -/
def VojtaCountingConjecture.{u} : Prop :=
  ∀ (k : Type u) [Field k] [NumberField k] (S : Finset (FinitePlace k)) (q : ℕ)
    (b : Fin q ↪ k) (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ∀ (c : ℝ),
    ∃ E : Finset (AlgebraicClosure k),
      ∀ α : AlgebraicClosure k,
        α ∉ E →
        (∀ i : Fin q, α ≠ algebraMap k (AlgebraicClosure k) (b i)) →
        Module.finrank k k⟮α⟯ ≤ d →
        ((q : ℝ) - 2 - ε) * absLogHeight₁ α ≤
          relLogDiscr k α + ∑ i : Fin q, absCountingFunc k S (b i) α + c

/-- Unfolding definition of `PaperLib.NumberField.VojtaCountingConjecture`. -/
theorem vojtaCountingConjecture_def.{u} :
    VojtaCountingConjecture.{u} =
      (∀ (k : Type u) [Field k] [NumberField k] (S : Finset (FinitePlace k)) (q : ℕ)
        (b : Fin q ↪ k) (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ∀ (c : ℝ),
        ∃ E : Finset (AlgebraicClosure k),
          ∀ α : AlgebraicClosure k,
            α ∉ E →
            (∀ i : Fin q, α ≠ algebraMap k (AlgebraicClosure k) (b i)) →
            Module.finrank k k⟮α⟯ ≤ d →
            ((q : ℝ) - 2 - ε) * absLogHeight₁ α ≤
              relLogDiscr k α + ∑ i : Fin q, absCountingFunc k S (b i) α + c) := by
  rw [VojtaCountingConjecture]

/-- Characterization of `PaperLib.NumberField.VojtaCountingConjecture`. -/
theorem vojtaCountingConjecture_iff.{u} :
    VojtaCountingConjecture.{u} ↔
      ∀ (k : Type u) [Field k] [NumberField k] (S : Finset (FinitePlace k)) (q : ℕ)
        (b : Fin q ↪ k) (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ∀ (c : ℝ),
        ∃ E : Finset (AlgebraicClosure k),
          ∀ α : AlgebraicClosure k,
            α ∉ E →
            (∀ i : Fin q, α ≠ algebraMap k (AlgebraicClosure k) (b i)) →
            Module.finrank k k⟮α⟯ ≤ d →
            ((q : ℝ) - 2 - ε) * absLogHeight₁ α ≤
              relLogDiscr k α + ∑ i : Fin q, absCountingFunc k S (b i) α + c := by
  rw [vojtaCountingConjecture_def]

/-- **Truncated Vojta bounded-degree conjecture on $\mathbb{P}^1$**: for every number field `k`,
finite set of finite places `S`, `q` pairwise distinct points `b : Fin q ↪ k`, degree bound
`d ≥ 2`, `ε > 0`, and `c : ℝ`, the truncated counting inequality
`(q - 2 - ε) h(α) ≤ d_k(α) + ∑ i, N_S^{(1)}(b i, α) + c` holds for all but finitely many
`α : AlgebraicClosure k` with `[k(α) : k] ≤ d` and `α ≠ b i`.

Ref: P. Vojta, *A more general ABC conjecture*, IMRN 21 (1998), 1103–1116, Conjecture 25.1. -/
def VojtaTruncatedBoundedDegreeConjecture.{u} : Prop :=
  ∀ (k : Type u) [Field k] [NumberField k] (S : Finset (FinitePlace k)) (q : ℕ)
    (b : Fin q ↪ k) (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ∀ (c : ℝ),
    ∃ E : Finset (AlgebraicClosure k),
      ∀ α : AlgebraicClosure k,
        α ∉ E →
        (∀ i : Fin q, α ≠ algebraMap k (AlgebraicClosure k) (b i)) →
        Module.finrank k k⟮α⟯ ≤ d →
        ((q : ℝ) - 2 - ε) * absLogHeight₁ α ≤
          relLogDiscr k α + ∑ i : Fin q, absTruncatedCountingFunc k S (b i) α + c

/-- Unfolding definition of `PaperLib.NumberField.VojtaTruncatedBoundedDegreeConjecture`. -/
theorem vojtaTruncatedBoundedDegreeConjecture_def.{u} :
    VojtaTruncatedBoundedDegreeConjecture.{u} =
      (∀ (k : Type u) [Field k] [NumberField k] (S : Finset (FinitePlace k)) (q : ℕ)
        (b : Fin q ↪ k) (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ∀ (c : ℝ),
        ∃ E : Finset (AlgebraicClosure k),
          ∀ α : AlgebraicClosure k,
            α ∉ E →
            (∀ i : Fin q, α ≠ algebraMap k (AlgebraicClosure k) (b i)) →
            Module.finrank k k⟮α⟯ ≤ d →
            ((q : ℝ) - 2 - ε) * absLogHeight₁ α ≤
              relLogDiscr k α + ∑ i : Fin q, absTruncatedCountingFunc k S (b i) α + c) := by
  rw [VojtaTruncatedBoundedDegreeConjecture]

/-- Characterization of `PaperLib.NumberField.VojtaTruncatedBoundedDegreeConjecture`. -/
theorem vojtaTruncatedBoundedDegreeConjecture_iff.{u} :
    VojtaTruncatedBoundedDegreeConjecture.{u} ↔
      ∀ (k : Type u) [Field k] [NumberField k] (S : Finset (FinitePlace k)) (q : ℕ)
        (b : Fin q ↪ k) (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ∀ (c : ℝ),
        ∃ E : Finset (AlgebraicClosure k),
          ∀ α : AlgebraicClosure k,
            α ∉ E →
            (∀ i : Fin q, α ≠ algebraMap k (AlgebraicClosure k) (b i)) →
            Module.finrank k k⟮α⟯ ≤ d →
            ((q : ℝ) - 2 - ε) * absLogHeight₁ α ≤
              relLogDiscr k α + ∑ i : Fin q, absTruncatedCountingFunc k S (b i) α + c := by
  rw [vojtaTruncatedBoundedDegreeConjecture_def]

/-- **Equivalence of proximity and counting forms** of Vojta's bounded-degree conjecture. -/
@[simp]
theorem vojtaBoundedDegreeConjecture_iff_counting.{u} :
    VojtaBoundedDegreeConjecture.{u} ↔ VojtaCountingConjecture.{u} := by
  rw [vojtaBoundedDegreeConjecture_iff, vojtaCountingConjecture_iff]
  constructor
  · intro hV k _ _ S q b d hd ε hε c
    let C₀ : ℝ := ∑ i : Fin q, (absLogHeight₁ (b i) + Real.log 2)
    obtain ⟨E, hE⟩ := hV k S q b d hd ε hε (c - C₀)
    refine ⟨E, fun α hαE hαb hdeg ↦ ?_⟩
    have hVα := hE α hαE hαb hdeg
    set S_m : ℝ := ∑ i : Fin q, absProximityFunc k S (b i) α
    set S_N : ℝ := ∑ i : Fin q, absCountingFunc k S (b i) α
    have htri : (q : ℝ) * absLogHeight₁ α ≤ S_m + S_N + C₀ := by
      have hsum : (q : ℝ) * absLogHeight₁ α = ∑ _i : Fin q, absLogHeight₁ α := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hle : ∑ _i : Fin q, absLogHeight₁ α ≤
          ∑ i : Fin q, ((absProximityFunc k S (b i) α + absCountingFunc k S (b i) α) +
            (absLogHeight₁ (b i) + Real.log 2)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        linarith [absLogHeight₁_le_absProximityFunc_add_absCountingFunc k S (b i) α]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle
      change ∑ _i : Fin q, absLogHeight₁ α ≤ (S_m + S_N) + C₀ at hle
      rw [hsum]
      linarith
    change S_m ≤ (2 + ε) * absLogHeight₁ α + relLogDiscr k α + (c - C₀) at hVα
    change ((q : ℝ) - 2 - ε) * absLogHeight₁ α ≤ relLogDiscr k α + S_N + c
    have hexp : ((q : ℝ) - 2 - ε) * absLogHeight₁ α =
        (q : ℝ) * absLogHeight₁ α - (2 + ε) * absLogHeight₁ α := by ring
    rw [hexp]
    linarith
  · intro hC k _ _ S q b d hd ε hε c
    let C₀ : ℝ := ∑ i : Fin q, (absLogHeight₁ (b i) + Real.log 2)
    obtain ⟨E, hE⟩ := hC k S q b d hd ε hε (c - C₀)
    refine ⟨E, fun α hαE hαb hdeg ↦ ?_⟩
    have hCα := hE α hαE hαb hdeg
    set S_m : ℝ := ∑ i : Fin q, absProximityFunc k S (b i) α
    set S_N : ℝ := ∑ i : Fin q, absCountingFunc k S (b i) α
    have htri : S_m + S_N ≤ (q : ℝ) * absLogHeight₁ α + C₀ := by
      have hsum : (q : ℝ) * absLogHeight₁ α = ∑ _i : Fin q, absLogHeight₁ α := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hle : ∑ i : Fin q, (absProximityFunc k S (b i) α + absCountingFunc k S (b i) α) ≤
          ∑ i : Fin q, (absLogHeight₁ α + (absLogHeight₁ (b i) + Real.log 2)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        linarith [absProximityFunc_add_absCountingFunc_le k S (b i) α]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle
      change S_m + S_N ≤ (∑ _i : Fin q, absLogHeight₁ α) + C₀ at hle
      rw [hsum]
      exact hle
    change ((q : ℝ) - 2 - ε) * absLogHeight₁ α ≤ relLogDiscr k α + S_N + (c - C₀) at hCα
    change S_m ≤ (2 + ε) * absLogHeight₁ α + relLogDiscr k α + c
    have hexp : ((q : ℝ) - 2 - ε) * absLogHeight₁ α =
        (q : ℝ) * absLogHeight₁ α - (2 + ε) * absLogHeight₁ α := by ring
    rw [hexp] at hCα
    linarith

/-- The truncated Vojta conjecture implies the non-truncated counting form. -/
theorem VojtaTruncatedBoundedDegreeConjecture.to_counting.{u}
    (hT : VojtaTruncatedBoundedDegreeConjecture.{u}) : VojtaCountingConjecture.{u} := by
  rw [vojtaTruncatedBoundedDegreeConjecture_iff] at hT
  rw [vojtaCountingConjecture_iff]
  intro k _ _ S q b d hd ε hε c
  obtain ⟨E, hE⟩ := hT k S q b d hd ε hε c
  refine ⟨E, fun α hαE hαb hdeg ↦ ?_⟩
  have h1 := hE α hαE hαb hdeg
  have h2 : ∑ i : Fin q, absTruncatedCountingFunc k S (b i) α ≤
      ∑ i : Fin q, absCountingFunc k S (b i) α :=
    Finset.sum_le_sum fun i _ ↦ absTruncatedCountingFunc_le_absCountingFunc k S (b i) α
  linarith

/-- The truncated Vojta conjecture implies the proximity form. -/
theorem VojtaTruncatedBoundedDegreeConjecture.to_boundedDegree.{u}
    (hT : VojtaTruncatedBoundedDegreeConjecture.{u}) : VojtaBoundedDegreeConjecture.{u} :=
  vojtaBoundedDegreeConjecture_iff_counting.mpr hT.to_counting

/-! ### Unconditional base case (`q ≤ 2`) and sharpness without exceptional set -/

/-- **Unconditional base case (`q ≤ 2`)**: the proximity inequality of Vojta's bounded-degree
conjecture holds unconditionally for all `q ≤ 2`. -/
theorem vojtaBoundedDegree_of_le_two (k : Type*) [Field k] [NumberField k]
    (S : Finset (FinitePlace k)) {q : ℕ} (hq : q ≤ 2) (b : Fin q ↪ k)
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) (c : ℝ) :
    ∃ E : Finset (AlgebraicClosure k),
      ∀ α : AlgebraicClosure k,
        α ∉ E →
        (∀ i : Fin q, α ≠ algebraMap k (AlgebraicClosure k) (b i)) →
        Module.finrank k k⟮α⟯ ≤ d →
        ∑ i : Fin q, absProximityFunc k S (b i) α ≤
          (2 + ε) * absLogHeight₁ α + relLogDiscr k α + c := by
  classical
  let C₀ : ℝ := ∑ i : Fin q, (absLogHeight₁ (b i) + Real.log 2)
  let B : ℝ := Real.exp (max 0 ((C₀ - c) / ε))
  let D : ℕ := Module.finrank ℚ k * d
  have hfin : {α : AlgebraicClosure k |
      IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ D ∧ absMulHeight₁ α ≤ B}.Finite :=
    TauCeti.finite_setOf_absMulHeight₁_le D B
  refine ⟨hfin.toFinset, fun α hαE _ hdeg ↦ ?_⟩
  have hα_alg : IsAlgebraic ℚ α := by
    have : Algebra.IsAlgebraic ℚ k := Algebra.IsAlgebraic.of_finite ℚ k
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure k) :=
      Algebra.IsAlgebraic.trans ℚ k (AlgebraicClosure k)
    exact Algebra.IsAlgebraic.isAlgebraic α
  have hα_int : IsIntegral ℚ α := hα_alg.isIntegral
  have hdeg_rat : (minpoly ℚ α).natDegree ≤ D := by
    have : FiniteDimensional ℚ k⟮α⟯ := Module.Finite.trans (R := ℚ) k k⟮α⟯
    have hqdeg : (minpoly ℚ α).natDegree = Module.finrank ℚ (ℚ⟮α⟯) :=
      (IntermediateField.adjoin.finrank hα_int).symm
    have hsub : Module.finrank ℚ (ℚ⟮α⟯) ≤ Module.finrank ℚ k⟮α⟯ := by
      let f : ℚ⟮α⟯ →ₐ[ℚ] k⟮α⟯ :=
        { toFun := fun x ↦ ⟨x.1, by
            have hx := x.2
            rw [IntermediateField.mem_adjoin_simple_iff] at hx ⊢
            obtain ⟨p, s, hp⟩ := hx
            refine ⟨p.map (algebraMap ℚ k), s.map (algebraMap ℚ k), ?_⟩
            simpa [Polynomial.aeval_map_algebraMap] using hp⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun r ↦ by ext; simp }
      exact LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) f.injective
    have hmul : Module.finrank ℚ k⟮α⟯ = Module.finrank ℚ k * Module.finrank k k⟮α⟯ :=
      (Module.finrank_mul_finrank ℚ k k⟮α⟯).symm
    have hmul_le : Module.finrank ℚ k * Module.finrank k k⟮α⟯ ≤ D :=
      Nat.mul_le_mul_left (Module.finrank ℚ k) hdeg
    omega
  have hnot : ¬ absMulHeight₁ α ≤ B := fun hle ↦
    hαE (hfin.mem_toFinset.mpr ⟨hα_alg, hdeg_rat, hle⟩)
  push Not at hnot
  have hlog : max 0 ((C₀ - c) / ε) < absLogHeight₁ α := by
    rw [absLogHeight₁]
    exact (Real.log_exp _).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hnot)
  have hC₀ : (C₀ - c) / ε < absLogHeight₁ α := (le_max_right _ _).trans_lt hlog
  have hεh : C₀ - c < absLogHeight₁ α * ε := (div_lt_iff₀ hε).mp hC₀
  have hht_nonneg : 0 ≤ absLogHeight₁ α := (le_max_left _ _).trans hlog.le
  have hsum_prox : ∑ i : Fin q, absProximityFunc k S (b i) α ≤
      (q : ℝ) * absLogHeight₁ α + C₀ := by
    have hq_mul : (q : ℝ) * absLogHeight₁ α = ∑ _i : Fin q, absLogHeight₁ α := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hle : ∑ i : Fin q, absProximityFunc k S (b i) α ≤
        ∑ i : Fin q, (absLogHeight₁ α + (absLogHeight₁ (b i) + Real.log 2)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcnt := absCountingFunc_nonneg k S (b i) α
      have hbd := absProximityFunc_add_absCountingFunc_le k S (b i) α
      linarith
    rw [Finset.sum_add_distrib] at hle
    rw [hq_mul]
    linarith
  have hq2 : (q : ℝ) ≤ 2 := by exact_mod_cast hq
  have hdisc := relLogDiscr_nonneg k α
  have hexp : (2 + ε) * absLogHeight₁ α = 2 * absLogHeight₁ α + absLogHeight₁ α * ε := by ring
  rw [hexp]
  nlinarith

/-- **Sharpness witness**: dropping the finite exceptional set `E` makes the proximity inequality
false already for `k = ℚ`, `q = 3`, `b = ![0, 1, -1]`, `d = 2`, `ε = 1/2`, and `c = -3 * log 2`. -/
theorem not_vojtaBoundedDegree_without_exception :
    ¬ (∀ α : AlgebraicClosure ℚ,
        (∀ i : Fin 3, α ≠ algebraMap ℚ (AlgebraicClosure ℚ) (![0, 1, -1] i)) →
        Module.finrank ℚ ℚ⟮α⟯ ≤ 2 →
        ∑ i : Fin 3, absProximityFunc ℚ ∅ (![0, 1, -1] i) α ≤
          (2 + (1 / 2 : ℝ)) * absLogHeight₁ α + relLogDiscr ℚ α + (-3 * Real.log 2)) := by
  intro h
  let α : AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ) 2
  have hαb : ∀ i : Fin 3, α ≠ algebraMap ℚ (AlgebraicClosure ℚ) (![0, 1, -1] i) := by
    intro i heq
    have hinj := (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    have heq' : (2 : ℚ) = ![0, 1, -1] i := hinj heq
    fin_cases i <;> norm_num at heq'
  have hdeg : Module.finrank ℚ ℚ⟮α⟯ ≤ 2 := by
    have hbot : ℚ⟮α⟯ = ⊥ := by
      rw [IntermediateField.adjoin_simple_eq_bot_iff]
      exact ⟨2, rfl⟩
    rw [hbot, IntermediateField.finrank_bot]
    norm_num
  have hspec := h α hαb hdeg
  have hsum_nonneg : 0 ≤ ∑ i : Fin 3, absProximityFunc ℚ ∅ (![0, 1, -1] i) α :=
    Finset.sum_nonneg fun i _ ↦ absProximityFunc_nonneg ℚ ∅ _ α
  have hdisc : relLogDiscr ℚ α = 0 := relLogDiscr_algebraMap ℚ 2
  have hht : absLogHeight₁ α = Real.log 2 := by
    dsimp only [α]
    rw [absLogHeight₁_map]
    simpa using absLogHeight₁_natCast (F := ℚ) 2
  rw [hdisc, hht] at hspec
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

end PaperLib.NumberField

end
