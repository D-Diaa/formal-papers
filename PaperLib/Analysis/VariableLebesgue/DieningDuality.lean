/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VariableLebesgue.Basic

import PaperLib.Analysis.VariableLebesgue.RubioReverseHolder
import PaperLib.Analysis.VariableLebesgue.SparseDuality

/-!
# Diening's Maximal Duality and Left-Openness Theorem and Corollaries

Establishes Diening's maximal-duality and left-openness theorem on variable exponent Lebesgue spaces
$L^{p(\cdot)}(\mathbb{R}^n)$ under standard Lean axioms (Diening, *Maximal function on
Musielak–Orlicz spaces and generalized Lebesgue spaces*, Bull. Sci. Math. **129** (2005), 657–700,
Theorem 8.1; Diening–Harjulehto–Hästö–Růžička, *Lebesgue and Sobolev Spaces with Variable
Exponents*, Lecture Notes in Mathematics **2017**, Springer, 2011, Theorem 5.7.2) and derives its
suite of duality and rescaling equivalences:

- **Diening's maximal-duality and left-openness theorem (`thm:vl-diening-duality-left-open`)**:
  - `MeasureTheory.VariableLebesgue.diening_memClassB_conjExponent_and_leftOpen`: for every
    $p \in \mathscr{B}(\mathbb{R}^n)$, the pointwise Hölder conjugate $p'$ belongs to
    $\mathscr{B}(\mathbb{R}^n)$ and there exists $p_0 \in (1, p_-)$ such that
    $p / p_0 \in \mathscr{B}(\mathbb{R}^n)$.
- **Duality and rescaling equivalences (`cor:vl-diening-tfae`)**:
  - Conjugate invariance and involution equivalence: `MemClassB.conjExponent`,
    `memClassB_conjExponent_iff`.
  - Left-openness witnesses and simultaneous primal-dual rescaling on $(1, p_0]$:
    `MemClassB.exists_div_memClassB`, `MemClassB.exists_conjExponent_div_memClassB`,
    `MemClassB.exists_div_and_conjExponent_memClassB`, `MemClassB.exists_Ioc_div_memClassB`.
  - Bidirectional characterizations and four-way `List.TFAE` for $p \in \mathscr{P}(\mathbb{R}^n)$:
    `memClassB_iff_exists_div_memClassB`, `memClassB_iff_exists_conjExponent_div_memClassB`,
    `memClassB_tfae`.

## Main declarations

- `MeasureTheory.VariableLebesgue.diening_memClassB_conjExponent_and_leftOpen`
- `MeasureTheory.VariableLebesgue.MemClassB.conjExponent`
- `MeasureTheory.VariableLebesgue.memClassB_conjExponent_iff`
- `MeasureTheory.VariableLebesgue.MemClassB.exists_div_memClassB`
- `MeasureTheory.VariableLebesgue.MemClassB.exists_conjExponent_div_memClassB`
- `MeasureTheory.VariableLebesgue.MemClassB.exists_div_and_conjExponent_memClassB`
- `MeasureTheory.VariableLebesgue.MemClassB.exists_Ioc_div_memClassB`
- `MeasureTheory.VariableLebesgue.memClassB_iff_exists_div_memClassB`
- `MeasureTheory.VariableLebesgue.memClassB_iff_exists_conjExponent_div_memClassB`
- `MeasureTheory.VariableLebesgue.memClassB_tfae`
-/

@[expose] public section

namespace MeasureTheory.VariableLebesgue

/-! ### Diening's maximal-duality and left-openness theorem -/

/-- Diening's maximal-duality and left-openness theorem: if a variable exponent
$p \in \mathscr{P}(\mathbb{R}^n)$ satisfies $p \in \mathscr{B}(\mathbb{R}^n)$, then its pointwise
Hölder conjugate $p'$ satisfies $p' \in \mathscr{B}(\mathbb{R}^n)$ and there exists
$p_0 \in (1, p_-)$ such that the rescaled exponent $p / p_0$ satisfies
$p / p_0 \in \mathscr{B}(\mathbb{R}^n)$. -/
theorem diening_memClassB_conjExponent_and_leftOpen {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : MemClassB p) :
    MemClassB (conjExponent p) ∧
      ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < expInfUniv p ∧ MemClassB (fun x ↦ p x / p₀) :=
  ⟨memClassB_conjExponent_of_memClassB hp, exists_div_memClassB_of_memClassB hp⟩

/-! ### Corollaries and four-way equivalence -/

section Corollaries

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Diening's conjugate maximal-boundedness theorem: if $p \in \mathscr{B}(\mathbb{R}^n)$, then
$p' \in \mathscr{B}(\mathbb{R}^n)$. -/
theorem MemClassB.conjExponent (hp : MemClassB p) : MemClassB (VariableLebesgue.conjExponent p) :=
  (diening_memClassB_conjExponent_and_leftOpen hp).1

/-- For every $p \in \mathscr{P}(\mathbb{R}^n)$, the conjugate exponent $p'$ belongs to
$\mathscr{B}(\mathbb{R}^n)$ if and only if $p$ belongs to $\mathscr{B}(\mathbb{R}^n)$. -/
theorem memClassB_conjExponent_iff (hp : MemP p) :
    MemClassB (conjExponent p) ↔ MemClassB p :=
  ⟨fun hq' ↦ hp.conjExponent_conjExponent ▸ hq'.conjExponent, MemClassB.conjExponent⟩

/-- Diening's left-openness theorem: if $p \in \mathscr{B}(\mathbb{R}^n)$, then there exists
$p_0 \in (1, p_-)$ such that $p / p_0 \in \mathscr{B}(\mathbb{R}^n)$. -/
theorem MemClassB.exists_div_memClassB (hp : MemClassB p) :
    ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < expInfUniv p ∧ MemClassB (fun x ↦ p x / p₀) :=
  (diening_memClassB_conjExponent_and_leftOpen hp).2

/-- If $p \in \mathscr{B}(\mathbb{R}^n)$, then there exists $p_0 \in (1, p_-)$ such that the
conjugate of the rescaled exponent satisfies $(p / p_0)' \in \mathscr{B}(\mathbb{R}^n)$. -/
theorem MemClassB.exists_conjExponent_div_memClassB (hp : MemClassB p) :
    ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < expInfUniv p ∧
      MemClassB (VariableLebesgue.conjExponent (fun x ↦ p x / p₀)) := by
  obtain ⟨p₀, hp₀, hlt, hdiv⟩ := hp.exists_div_memClassB
  exact ⟨p₀, hp₀, hlt, hdiv.conjExponent⟩

/-- Simultaneous left-openness and dual boundedness: if $p \in \mathscr{B}(\mathbb{R}^n)$, then
there exists $p_0 \in (1, p_-)$ such that both $p / p_0 \in \mathscr{B}(\mathbb{R}^n)$ and
$(p / p_0)' \in \mathscr{B}(\mathbb{R}^n)$. -/
theorem MemClassB.exists_div_and_conjExponent_memClassB (hp : MemClassB p) :
    ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < expInfUniv p ∧ MemClassB (fun x ↦ p x / p₀) ∧
      MemClassB (VariableLebesgue.conjExponent (fun x ↦ p x / p₀)) := by
  obtain ⟨p₀, hp₀, hlt, hdiv⟩ := hp.exists_div_memClassB
  exact ⟨p₀, hp₀, hlt, hdiv, hdiv.conjExponent⟩

/-- Interval left-openness: if $p \in \mathscr{B}(\mathbb{R}^n)$, then there exists
$p_0 \in (1, p_-)$ such that for every $r \in (1, p_0]$, both $p / r$ and $(p / r)'$ belong to
$\mathscr{B}(\mathbb{R}^n)$. -/
theorem MemClassB.exists_Ioc_div_memClassB (hp : MemClassB p) :
    ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < expInfUniv p ∧
      ∀ r ∈ Set.Ioc 1 p₀,
        MemClassB (fun x ↦ p x / r) ∧
          MemClassB (VariableLebesgue.conjExponent (fun x ↦ p x / r)) := by
  obtain ⟨p₀, hp₀, hlt, hdiv⟩ := hp.exists_div_memClassB
  refine ⟨p₀, hp₀, hlt, fun r hr ↦ ?_⟩
  have hrB : MemClassB (fun x ↦ p x / r) :=
    memClassB_div_of_le (zero_lt_one.trans hr.1) hr.2 hdiv
  exact ⟨hrB, hrB.conjExponent⟩

/-- Rescaling characterization of $\mathscr{B}(\mathbb{R}^n)$: an exponent $p$ belongs to
$\mathscr{B}(\mathbb{R}^n)$ if and only if $p / p_0 \in \mathscr{B}(\mathbb{R}^n)$ for some
$p_0 \in (1, p_-)$. -/
theorem memClassB_iff_exists_div_memClassB :
    MemClassB p ↔ ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < expInfUniv p ∧ MemClassB (fun x ↦ p x / p₀) :=
  ⟨MemClassB.exists_div_memClassB, fun ⟨_, hp₀, _, hdiv⟩ ↦
    memClassB_of_div_memClassB (MemP.of_div_const hp₀.le hdiv.memP) hp₀ hdiv⟩

/-- Dual rescaling characterization of $\mathscr{B}(\mathbb{R}^n)$: for
$p \in \mathscr{P}(\mathbb{R}^n)$, $p \in \mathscr{B}(\mathbb{R}^n)$ if and only if
$(p / p_0)' \in \mathscr{B}(\mathbb{R}^n)$ for some $p_0 \in (1, p_-)$. -/
theorem memClassB_iff_exists_conjExponent_div_memClassB (hp : MemP p) :
    MemClassB p ↔
      ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < expInfUniv p ∧ MemClassB (conjExponent (fun x ↦ p x / p₀)) := by
  refine ⟨MemClassB.exists_conjExponent_div_memClassB, ?_⟩
  rintro ⟨p₀, hp₀, hp₀_lt, hconj⟩
  have hdivP : MemP (fun x ↦ p x / p₀) := hp.div_const (zero_lt_one.trans hp₀) hp₀_lt
  exact memClassB_of_div_memClassB hp hp₀ ((memClassB_conjExponent_iff hdivP).mp hconj)

/-- Diening's four-way maximal-duality equivalence for $p \in \mathscr{P}(\mathbb{R}^n)$:
(i) $p \in \mathscr{B}(\mathbb{R}^n)$;
(ii) $p' \in \mathscr{B}(\mathbb{R}^n)$;
(iii) $p / p_0 \in \mathscr{B}(\mathbb{R}^n)$ for some $1 < p_0 < p_-$;
(iv) $(p / p_0)' \in \mathscr{B}(\mathbb{R}^n)$ for some $1 < p_0 < p_-$. -/
theorem memClassB_tfae (hp : MemP p) :
    [MemClassB p,
     MemClassB (conjExponent p),
     ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < expInfUniv p ∧ MemClassB (fun x ↦ p x / p₀),
     ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < expInfUniv p ∧
       MemClassB (conjExponent (fun x ↦ p x / p₀))].TFAE := by
  tfae_have 1 → 2 := MemClassB.conjExponent
  tfae_have 2 → 3 := fun h2 ↦ ((memClassB_conjExponent_iff hp).mp h2).exists_div_memClassB
  tfae_have 3 → 4 := fun ⟨p₀, hp₀, hlt, hdiv⟩ ↦ ⟨p₀, hp₀, hlt, hdiv.conjExponent⟩
  tfae_have 4 → 1 := (memClassB_iff_exists_conjExponent_div_memClassB hp).mpr
  tfae_finish

end Corollaries

end MeasureTheory.VariableLebesgue
