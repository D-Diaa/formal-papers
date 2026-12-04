/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Igusa Weighted Graded Ring and Hilbert–Poincaré Series

Formalizes the weighted degree-$k$ monomial index sets and exact dimensions for Igusa's even-weight
graded polynomial ring $\mathbb{C}[\psi_4, \psi_6, \chi_{10}, \chi_{12}]$, its cuspidal ideal
$(\chi_{10}, \chi_{12}) = \ker(\Phi_1)$, the Eisenstein boundary ring $\mathbb{C}[E_4, E_6]$, the
odd-weight cusp form generator $\chi_{35}$ of weight $35$, exact low-weight dimension tables and
parity vanishing, the unconditional cubic polynomial upper bound $\mathrm{igusaDim}(k) \le
(k + 1)^3$ with asymptotic cubic sharpness $n^3 \le \mathrm{igusaDim}(60n)$, explicit weighted
homogeneous `MvPolynomial` bases and ranks over arbitrary commutative rings, and the exact rational
Hilbert–Poincaré generating identities in $\mathbb{Z}\llbracket X \rrbracket$.

## Main definitions

* `igusaMonomials`, `igusaCuspMonomials`, `igusaDim`, `igusaCuspDim`: weighted degree-$k$ monomial
  sets and dimensions for $\mathbb{C}[\psi_4, \psi_6, \chi_{10}, \chi_{12}]$ and its cuspidal ideal
  $(\chi_{10}, \chi_{12})$.
* `igusaRingEisensteinMonomials`, `igusaRingEisensteinDim`, `igusaRingPhi0KerDim`: Siegel
  $\Phi$-operator boundary ring $\mathbb{C}[E_4, E_6]$ and zero-dimensional cusp kernel
  $\ker(\Phi_0)$.
* `igusaRingFullMonomials`, `igusaRingFullDim`, `igusaRingFullCuspMonomials`,
  `igusaRingFullCuspDim`: full Igusa ring monomials incorporating the odd-weight cusp form
  $\chi_{35}$ of weight $35$.
* `igusaRingWeights`, `igusaRingGradedPiece`, `igusaRingCuspSubmodule`,
  `igusaRingGradedBasis`, `igusaRingCuspBasis`: weighted homogeneous `MvPolynomial` graded pieces
  and explicit $R$-bases.
* `igusaRingHilbertSeries`, `igusaRingCuspHilbertSeries`, `igusaRingFullHilbertSeries`: formal
  Hilbert–Poincaré generating series in $\mathbb{Z}\llbracket X \rrbracket$.

## Main results

* `igusaRing_dim_eq_cusp_add_eisenstein`: exact decomposition $\mathrm{igusaDim}(k) =
  \mathrm{igusaCuspDim}(k) + \dim M_k(\mathrm{SL}_2(\mathbb{Z}))$.
* `igusaRing_dim_low_weights`, `igusaRing_cuspDim_low_weights`, `igusaRing_phi0KerDim_low_weights`,
  `igusaRing_low_weight_sharpness`: exact low-weight tables at $k = 0, 2, 4, 6, 8, 10, 12, 14, 16$
  and weight-$2$ / odd-weight $< 35$ vanishing sharpness.
* `igusaRing_dim_le_tight_cube`, `igusaRing_dim_le_cube`, `igusaRing_fullDim_le_cube`,
  `igusaRing_cube_lower_bound`: unconditional cubic polynomial upper bound
  $\mathrm{igusaDim}(k) \le (k + 1)^3$ and asymptotic sharpness $n^3 \le \mathrm{igusaDim}(60n)$.
* `igusaRing_finrank_gradedPiece`, `igusaRing_finrank_cuspSubmodule`,
  `igusaRing_gradedPiece_finite_free`: exact module ranks and freeness over any nontrivial
  commutative ring.
* `igusaRing_hilbertSeries_identity`, `igusaRing_cuspHilbertSeries_identity`,
  `igusaRing_fullHilbertSeries_identity`: exact rational Hilbert–Poincaré identities.

## References

* J.-i. Igusa, *On Siegel modular forms of genus two*, Amer. J. Math. **84** (1962), 175–200.
* J.-i. Igusa, *On Siegel modular forms of genus two (II)*, Amer. J. Math. **86** (1964), 392–412.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren Math. Wiss. **254**, Springer, Berlin
  (1983).
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Igusa Weighted Monomials, Odd-Weight $\chi_{35}$, and Low-Weight Tables -/

section IgusaMonomials

/-- Weighted degree-$k$ monomial index set
`{(a, b, c, d) : ℕ × ℕ × ℕ × ℕ | 4*a + 6*b + 10*c + 12*d = k}` for Igusa's even-weight graded
polynomial ring $\mathbb{C}[\psi_4, \psi_6, \chi_{10}, \chi_{12}]$. -/
@[expose]
def igusaMonomials (k : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.range (k / 4 + 1)) ×ˢ (Finset.range (k / 6 + 1)) ×ˢ
    (Finset.range (k / 10 + 1)) ×ˢ (Finset.range (k / 12 + 1))).filter
    (fun t ↦ 4 * t.1 + 6 * t.2.1 + 10 * t.2.2.1 + 12 * t.2.2.2 = k)

/-- Membership characterization for `igusaMonomials k`. -/
@[simp]
theorem igusaRing_mem_monomials {k : ℕ} {t : ℕ × ℕ × ℕ × ℕ} :
    t ∈ igusaMonomials k ↔ 4 * t.1 + 6 * t.2.1 + 10 * t.2.2.1 + 12 * t.2.2.2 = k := by
  unfold igusaMonomials
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  omega

/-- Cuspidal monomial index set inside `igusaMonomials k`, corresponding to the cuspidal ideal
$(\chi_{10}, \chi_{12})$ (`c ≥ 1 ∨ d ≥ 1`). -/
@[expose]
def igusaCuspMonomials (k : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (igusaMonomials k).filter (fun t ↦ 1 ≤ t.2.2.1 ∨ 1 ≤ t.2.2.2)

/-- Membership characterization for `igusaCuspMonomials k`. -/
@[simp]
theorem igusaRing_mem_cuspMonomials {k : ℕ} {t : ℕ × ℕ × ℕ × ℕ} :
    t ∈ igusaCuspMonomials k ↔
      4 * t.1 + 6 * t.2.1 + 10 * t.2.2.1 + 12 * t.2.2.2 = k ∧
        (1 ≤ t.2.2.1 ∨ 1 ≤ t.2.2.2) := by
  unfold igusaCuspMonomials
  simp only [Finset.mem_filter, igusaRing_mem_monomials]

/-- Dimension $\dim M_k(\mathrm{Sp}_4(\mathbb{Z}))$ of the weight-$k$ graded piece of the
even-weight Igusa ring $\mathbb{C}[\psi_4, \psi_6, \chi_{10}, \chi_{12}]$. -/
@[expose]
def igusaDim (k : ℕ) : ℕ :=
  (igusaMonomials k).card

/-- Dimension $\dim S_k(\mathrm{Sp}_4(\mathbb{Z}))$ of the weight-$k$ even-weight cuspidal
subspace $(\chi_{10}, \chi_{12})_k = \ker(\Phi_1)$. -/
@[expose]
def igusaCuspDim (k : ℕ) : ℕ :=
  (igusaCuspMonomials k).card

/-- Eisenstein boundary monomial index set `{(a, b) | 4*a + 6*b = k}`, corresponding to
$M_k(\mathrm{SL}_2(\mathbb{Z})) = \mathbb{C}[E_4, E_6]$. -/
@[expose]
def igusaRingEisensteinMonomials (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (k / 4 + 1)) ×ˢ (Finset.range (k / 6 + 1))).filter
    (fun t ↦ 4 * t.1 + 6 * t.2 = k)

/-- Membership characterization for `igusaRingEisensteinMonomials k`. -/
@[simp]
theorem igusaRing_mem_eisensteinMonomials {k : ℕ} {t : ℕ × ℕ} :
    t ∈ igusaRingEisensteinMonomials k ↔ 4 * t.1 + 6 * t.2 = k := by
  unfold igusaRingEisensteinMonomials
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  omega

/-- Dimension $\dim M_k(\mathrm{SL}_2(\mathbb{Z}))$ of the Siegel $\Phi$-operator image. -/
@[expose]
def igusaRingEisensteinDim (k : ℕ) : ℕ :=
  (igusaRingEisensteinMonomials k).card

/-- Exact decomposition `igusaDim k = igusaCuspDim k + igusaRingEisensteinDim k`, mirroring the
exact sequence $0 \to S_k(\mathrm{Sp}_4(\mathbb{Z})) \to M_k(\mathrm{Sp}_4(\mathbb{Z}))
\xrightarrow{\Phi} M_k(\mathrm{SL}_2(\mathbb{Z})) \to 0$. -/
theorem igusaRing_dim_eq_cusp_add_eisenstein (k : ℕ) :
    igusaDim k = igusaCuspDim k + igusaRingEisensteinDim k := by
  unfold igusaDim igusaCuspDim igusaCuspMonomials igusaRingEisensteinDim
  have hpart :
      (igusaMonomials k).card =
        ((igusaMonomials k).filter (fun t ↦ 1 ≤ t.2.2.1 ∨ 1 ≤ t.2.2.2)).card +
        ((igusaMonomials k).filter (fun t ↦ ¬ (1 ≤ t.2.2.1 ∨ 1 ≤ t.2.2.2))).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h)]
    congr 1
    ext t
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : 1 ≤ t.2.2.1 ∨ 1 ≤ t.2.2.2 <;> simp [h]
  rw [hpart]
  congr 1
  refine Finset.card_bij (fun t _ ↦ (t.1, t.2.1)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, igusaRing_mem_monomials, not_or, not_le] at ht
    rw [igusaRing_mem_eisensteinMonomials]
    omega
  · intro t₁ ht₁ t₂ ht₂ h
    rcases t₁ with ⟨a₁, b₁, c₁, d₁⟩
    rcases t₂ with ⟨a₂, b₂, c₂, d₂⟩
    simp only [Finset.mem_filter, igusaRing_mem_monomials, not_or, not_le] at ht₁ ht₂
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hc1 : c₁ = 0 := by omega
    have hd1 : d₁ = 0 := by omega
    have hc2 : c₂ = 0 := by omega
    have hd2 : d₂ = 0 := by omega
    subst hc1; subst hd1; subst hc2; subst hd2; rfl
  · intro p hp
    rw [igusaRing_mem_eisensteinMonomials] at hp
    refine ⟨(p.1, p.2, 0, 0), ?_, rfl⟩
    simp only [Finset.mem_filter, igusaRing_mem_monomials, not_or, not_le]
    omega

/-- Dimension of the zero-dimensional cusp vanishing subspace $\ker(\Phi_0) =
S_k(\mathrm{Sp}_4(\mathbb{Z})) \oplus E_k^{\mathrm{Kling}}(S_k(\mathrm{SL}_2(\mathbb{Z})))$,
obtained by removing the single Siegel Eisenstein line when $k = 0$ or $k \ge 4$ is even. -/
@[expose]
def igusaRingPhi0KerDim (k : ℕ) : ℕ :=
  igusaDim k - if k = 0 ∨ (k % 2 = 0 ∧ 4 ≤ k) then 1 else 0

/-- Full Igusa monomial index set of weight $k$, including the odd-weight generator $\chi_{35}$ of
weight $35$ (`e ∈ {0, 1}`, since $\chi_{35}^2 \in \mathbb{C}[\psi_4, \psi_6, \chi_{10},
\chi_{12}]$). -/
@[expose]
def igusaRingFullMonomials (k : ℕ) : Finset ((ℕ × ℕ × ℕ × ℕ) × Bool) :=
  (igusaMonomials k).map ⟨fun t ↦ (t, false), fun _ _ h ↦ (Prod.mk.inj h).1⟩ ∪
    if 35 ≤ k then
      (igusaMonomials (k - 35)).map ⟨fun t ↦ (t, true), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    else ∅

/-- Membership characterization for `igusaRingFullMonomials k`. -/
@[simp]
theorem igusaRing_mem_fullMonomials {k : ℕ} {x : (ℕ × ℕ × ℕ × ℕ) × Bool} :
    x ∈ igusaRingFullMonomials k ↔
      4 * x.1.1 + 6 * x.1.2.1 + 10 * x.1.2.2.1 + 12 * x.1.2.2.2 +
        (if x.2 then 35 else 0) = k := by
  rcases x with ⟨t, b⟩
  unfold igusaRingFullMonomials
  cases b
  · simp only [Finset.mem_union, Finset.mem_map, Bool.false_eq_true, ↓reduceIte, add_zero]
    constructor
    · rintro (⟨u, hu, hEq⟩ | h2)
      · have hut : u = t := (Prod.mk.inj hEq).1
        subst hut
        exact igusaRing_mem_monomials.mp hu
      · split_ifs at h2 with hk
        · rw [Finset.mem_map] at h2
          rcases h2 with ⟨_, -, hEq⟩
          exact False.elim (Bool.noConfusion (Prod.mk.inj hEq).2)
        · exact False.elim (Finset.notMem_empty _ h2)
    · intro ht
      exact Or.inl ⟨t, igusaRing_mem_monomials.mpr ht, rfl⟩
  · simp only [Finset.mem_union, Finset.mem_map, ↓reduceIte]
    split_ifs with hk
    · constructor
      · rintro (⟨_, -, hEq⟩ | h2)
        · exact False.elim (Bool.false_ne_true (Prod.mk.inj hEq).2)
        · rw [Finset.mem_map] at h2
          rcases h2 with ⟨u, hu, hEq⟩
          have hut : u = t := (Prod.mk.inj hEq).1
          subst hut
          have h := igusaRing_mem_monomials.mp hu
          omega
      · intro ht
        right
        rw [Finset.mem_map]
        exact ⟨t, igusaRing_mem_monomials.mpr (by omega), rfl⟩
    · constructor
      · rintro (⟨_, -, hEq⟩ | h2)
        · exact False.elim (Bool.false_ne_true (Prod.mk.inj hEq).2)
        · exact False.elim (Finset.notMem_empty _ h2)
      · intro ht
        omega

/-- Dimension of the full Igusa graded ring $M_k(\mathrm{Sp}_4(\mathbb{Z})) =
\mathbb{C}[\psi_4, \psi_6, \chi_{10}, \chi_{12}]_k \oplus
(\chi_{35} \cdot \mathbb{C}[\psi_4, \psi_6, \chi_{10}, \chi_{12}])_k$. -/
@[expose]
def igusaRingFullDim (k : ℕ) : ℕ :=
  (igusaRingFullMonomials k).card

/-- Cuspidal monomials in the full Igusa ring (`c ≥ 1 ∨ d ≥ 1 ∨ has_chi35`), since $\chi_{35}$ is
itself a cusp form. -/
@[expose]
def igusaRingFullCuspMonomials (k : ℕ) : Finset ((ℕ × ℕ × ℕ × ℕ) × Bool) :=
  (igusaRingFullMonomials k).filter (fun x ↦ 1 ≤ x.1.2.2.1 ∨ 1 ≤ x.1.2.2.2 ∨ x.2 = true)

/-- Dimension of the full cuspidal space $S_k(\mathrm{Sp}_4(\mathbb{Z}))$ for arbitrary parity
weight $k$. -/
@[expose]
def igusaRingFullCuspDim (k : ℕ) : ℕ :=
  (igusaRingFullCuspMonomials k).card

/-- Exact formula for `igusaRingFullDim k` in terms of `igusaDim`. -/
theorem igusaRing_fullDim_eq (k : ℕ) :
    igusaRingFullDim k = igusaDim k + if 35 ≤ k then igusaDim (k - 35) else 0 := by
  unfold igusaRingFullDim igusaRingFullMonomials igusaDim
  have hdisj :
      Disjoint
        ((igusaMonomials k).map ⟨fun t ↦ (t, false), fun _ _ h ↦ (Prod.mk.inj h).1⟩)
        (if 35 ≤ k then
          (igusaMonomials (k - 35)).map ⟨fun t ↦ (t, true), fun _ _ h ↦ (Prod.mk.inj h).1⟩
        else ∅) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_map] at hx1
    rcases hx1 with ⟨_, -, rfl⟩
    split_ifs at hx2 with hk
    · rw [Finset.mem_map] at hx2
      rcases hx2 with ⟨_, -, hEq⟩
      exact Bool.noConfusion (Prod.mk.inj hEq).2
    · exact Finset.notMem_empty _ hx2
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
  split_ifs with hk
  · rw [Finset.card_map]
  · simp

/-- Parity vanishing: every odd weight $k$ has zero even-weight Igusa monomials. -/
theorem igusaRing_monomials_eq_empty_of_odd {k : ℕ} (hk : k % 2 = 1) :
    igusaMonomials k = ∅ := by
  ext t
  simp only [igusaRing_mem_monomials, Finset.notMem_empty, iff_false]
  omega

/-- Parity vanishing: `igusaDim k = 0` for every odd weight $k$. -/
theorem igusaRing_dim_eq_zero_of_odd {k : ℕ} (hk : k % 2 = 1) :
    igusaDim k = 0 := by
  unfold igusaDim
  rw [igusaRing_monomials_eq_empty_of_odd hk, Finset.card_empty]

/-- Parity vanishing: `igusaCuspDim k = 0` for every odd weight $k$. -/
theorem igusaRing_cuspDim_eq_zero_of_odd {k : ℕ} (hk : k % 2 = 1) :
    igusaCuspDim k = 0 := by
  unfold igusaCuspDim igusaCuspMonomials
  rw [igusaRing_monomials_eq_empty_of_odd hk]
  simp

/-- At even weights $k$, $\chi_{35}$ cannot appear, so `igusaRingFullDim k = igusaDim k`. -/
theorem igusaRing_fullDim_of_even {k : ℕ} (hk : k % 2 = 0) :
    igusaRingFullDim k = igusaDim k := by
  rw [igusaRing_fullDim_eq]
  split_ifs with h35
  · rw [igusaRing_dim_eq_zero_of_odd (k := k - 35) (by omega), add_zero]
  · rw [add_zero]

/-- At odd weights $k < 35$, the full Igusa ring has dimension $0$. -/
theorem igusaRing_fullDim_eq_zero_of_odd_lt_35 {k : ℕ} (hk : k % 2 = 1) (hlt : k < 35) :
    igusaRingFullDim k = 0 := by
  rw [igusaRing_fullDim_eq, igusaRing_dim_eq_zero_of_odd hk]
  have hnot : ¬ 35 ≤ k := by omega
  simp [hnot]

/-- At odd weights $k \ge 35$, `igusaRingFullDim k = igusaDim (k - 35)`. -/
theorem igusaRing_fullDim_of_odd_ge_35 {k : ℕ} (hk : k % 2 = 1) (hge : 35 ≤ k) :
    igusaRingFullDim k = igusaDim (k - 35) := by
  rw [igusaRing_fullDim_eq, igusaRing_dim_eq_zero_of_odd hk, zero_add, ite_eq_left hge]

/-- At odd weights $k \ge 35$, every full Igusa monomial is cuspidal (divisible by $\chi_{35}$),
so `igusaRingFullCuspDim k = igusaDim (k - 35)`. -/
theorem igusaRing_fullCuspDim_of_odd_ge_35 {k : ℕ} (hk : k % 2 = 1) (hge : 35 ≤ k) :
    igusaRingFullCuspDim k = igusaDim (k - 35) := by
  rw [← igusaRing_fullDim_of_odd_ge_35 hk hge]
  unfold igusaRingFullCuspDim igusaRingFullCuspMonomials igusaRingFullDim
  congr 1
  rw [Finset.filter_eq_self]
  intro x hx
  rw [igusaRing_mem_fullMonomials] at hx
  rcases x with ⟨_, b⟩
  cases b
  · exfalso
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hx
    omega
  · right; right; rfl

private theorem igusaMonomials_0 : igusaMonomials 0 = {(0, 0, 0, 0)} := by
  ext ⟨a, b, c, d⟩; simp only [igusaRing_mem_monomials, Finset.mem_singleton, Prod.mk.injEq]; omega

private theorem igusaMonomials_2 : igusaMonomials 2 = ∅ := by
  ext ⟨a, b, c, d⟩; simp only [igusaRing_mem_monomials, Finset.notMem_empty, iff_false]; omega

private theorem igusaMonomials_4 : igusaMonomials 4 = {(1, 0, 0, 0)} := by
  ext ⟨a, b, c, d⟩; simp only [igusaRing_mem_monomials, Finset.mem_singleton, Prod.mk.injEq]; omega

private theorem igusaMonomials_6 : igusaMonomials 6 = {(0, 1, 0, 0)} := by
  ext ⟨a, b, c, d⟩; simp only [igusaRing_mem_monomials, Finset.mem_singleton, Prod.mk.injEq]; omega

private theorem igusaMonomials_8 : igusaMonomials 8 = {(2, 0, 0, 0)} := by
  ext ⟨a, b, c, d⟩; simp only [igusaRing_mem_monomials, Finset.mem_singleton, Prod.mk.injEq]; omega

private theorem igusaMonomials_10 : igusaMonomials 10 = {(1, 1, 0, 0), (0, 0, 1, 0)} := by
  ext ⟨a, b, c, d⟩
  simp only [igusaRing_mem_monomials, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private theorem igusaMonomials_12 :
    igusaMonomials 12 = {(3, 0, 0, 0), (0, 2, 0, 0), (0, 0, 0, 1)} := by
  ext ⟨a, b, c, d⟩
  simp only [igusaRing_mem_monomials, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private theorem igusaMonomials_14 : igusaMonomials 14 = {(2, 1, 0, 0), (1, 0, 1, 0)} := by
  ext ⟨a, b, c, d⟩
  simp only [igusaRing_mem_monomials, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private theorem igusaMonomials_16 :
    igusaMonomials 16 = {(4, 0, 0, 0), (1, 2, 0, 0), (0, 1, 1, 0), (1, 0, 0, 1)} := by
  ext ⟨a, b, c, d⟩
  simp only [igusaRing_mem_monomials, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro h
    have hd : d ≤ 1 := by omega
    have hc : c ≤ 1 := by omega
    interval_cases d <;> interval_cases c <;> omega
  · intro h
    omega

/-- Exact low-weight dimension table for `igusaDim` at $k = 0, 2, 4, 6, 8, 10, 12, 14, 16$. -/
theorem igusaRing_dim_low_weights :
    igusaDim 0 = 1 ∧ igusaDim 2 = 0 ∧ igusaDim 4 = 1 ∧ igusaDim 6 = 1 ∧
      igusaDim 8 = 1 ∧ igusaDim 10 = 2 ∧ igusaDim 12 = 3 ∧
      igusaDim 14 = 2 ∧ igusaDim 16 = 4 := by
  simp only [igusaDim, igusaMonomials_0, igusaMonomials_2, igusaMonomials_4, igusaMonomials_6,
    igusaMonomials_8, igusaMonomials_10, igusaMonomials_12, igusaMonomials_14, igusaMonomials_16]
  decide

/-- Exact low-weight cuspidal dimension table `igusaCuspDim` ($\ker \Phi_1$, ideal
$(\chi_{10}, \chi_{12})$) at $k = 0, 2, 4, 6, 8, 10, 12, 14, 16$, together with the unique
weight-$35$ odd cusp form $\chi_{35}$. -/
theorem igusaRing_cuspDim_low_weights :
    igusaCuspDim 0 = 0 ∧ igusaCuspDim 2 = 0 ∧ igusaCuspDim 4 = 0 ∧ igusaCuspDim 6 = 0 ∧
      igusaCuspDim 8 = 0 ∧ igusaCuspDim 10 = 1 ∧ igusaCuspDim 12 = 1 ∧
      igusaCuspDim 14 = 1 ∧ igusaCuspDim 16 = 2 ∧ igusaRingFullCuspDim 35 = 1 := by
  rw [igusaRing_fullCuspDim_of_odd_ge_35 (by omega) (by omega)]
  simp only [igusaCuspDim, igusaCuspMonomials, igusaDim, igusaMonomials_0, igusaMonomials_2,
    igusaMonomials_4, igusaMonomials_6, igusaMonomials_8, igusaMonomials_10, igusaMonomials_12,
    igusaMonomials_14, igusaMonomials_16]
  decide

/-- Exact low-weight table for the zero-dimensional cusp kernel $\ker(\Phi_0)$
(Siegel cusp forms plus Klingen Eisenstein lifts of $\mathrm{SL}_2(\mathbb{Z})$ cusp forms),
showing $\dim \ker(\Phi_0)_{10} = 1$ ($\chi_{10}$) and $\dim \ker(\Phi_0)_{12} = 2$
($\chi_{12}$ and the Klingen lift of Ramanujan's $\Delta_{12}$). -/
theorem igusaRing_phi0KerDim_low_weights :
    igusaRingPhi0KerDim 0 = 0 ∧ igusaRingPhi0KerDim 2 = 0 ∧ igusaRingPhi0KerDim 4 = 0 ∧
      igusaRingPhi0KerDim 6 = 0 ∧ igusaRingPhi0KerDim 8 = 0 ∧
      igusaRingPhi0KerDim 10 = 1 ∧ igusaRingPhi0KerDim 12 = 2 ∧
      igusaRingPhi0KerDim 14 = 1 ∧ igusaRingPhi0KerDim 16 = 3 := by
  have hd := igusaRing_dim_low_weights
  unfold igusaRingPhi0KerDim
  simp only [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2]
  decide

/-- Exact explicit enumeration of the cuspidal monomials at weights $10$ ($\chi_{10}$) and
$12$ ($\chi_{12}$). -/
theorem igusaRing_cuspMonomials_10_12 :
    igusaCuspMonomials 10 = {(0, 0, 1, 0)} ∧ igusaCuspMonomials 12 = {(0, 0, 0, 1)} := by
  simp only [igusaCuspMonomials, igusaMonomials_10, igusaMonomials_12]
  decide

/-- Sharpness of weight-$2$ and odd-weight vanishing: `igusaDim 2 = 0`, `igusaRingFullDim 2 = 0`,
and every odd weight $k < 35$ has `igusaDim k = 0` and `igusaRingFullDim k = 0`, whereas
`igusaRingFullDim 35 = 1`. -/
theorem igusaRing_low_weight_sharpness :
    igusaDim 2 = 0 ∧ igusaRingFullDim 2 = 0 ∧
      (∀ k : ℕ, k % 2 = 1 → k < 35 → igusaDim k = 0 ∧ igusaRingFullDim k = 0) ∧
      igusaRingFullDim 35 = 1 := by
  have hd := igusaRing_dim_low_weights
  refine ⟨hd.2.1, by rw [igusaRing_fullDim_of_even (by omega), hd.2.1], ?_, ?_⟩
  · intro k hk hlt
    exact ⟨igusaRing_dim_eq_zero_of_odd hk, igusaRing_fullDim_eq_zero_of_odd_lt_35 hk hlt⟩
  · rw [igusaRing_fullDim_of_odd_ge_35 (by omega) (by omega), hd.1]

end IgusaMonomials

/-! ### 2. Cubic Polynomial Bounds, Weighted Graded Ring, and Hilbert–Poincaré Series -/

section CubicBoundAndHilbertSeries

/-- Tight cubic upper bound `igusaDim k ≤ (k / 6 + 1) * (k / 10 + 1) * (k / 12 + 1)` via
injective projection `(a, b, c, d) ↦ (b, c, d)`. -/
theorem igusaRing_dim_le_tight_cube (k : ℕ) :
    igusaDim k ≤ (k / 6 + 1) * (k / 10 + 1) * (k / 12 + 1) := by
  unfold igusaDim
  have hcard :
      ((Finset.range (k / 6 + 1)) ×ˢ (Finset.range (k / 10 + 1)) ×ˢ
        (Finset.range (k / 12 + 1))).card =
      (k / 6 + 1) * (k / 10 + 1) * (k / 12 + 1) := by
    simp only [Finset.card_product, Finset.card_range, mul_assoc]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun t ↦ (t.2.1, t.2.2.1, t.2.2.2)) ?_ ?_
  · intro t ht
    rw [Finset.mem_coe, igusaRing_mem_monomials] at ht
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    omega
  · intro t₁ ht₁ t₂ ht₂ h
    rcases t₁ with ⟨a₁, b₁, c₁, d₁⟩
    rcases t₂ with ⟨a₂, b₂, c₂, d₂⟩
    simp only [Finset.mem_coe, igusaRing_mem_monomials] at ht₁ ht₂
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    have ha : a₁ = a₂ := by omega
    subst ha; rfl

/-- **Exact Cubic Polynomial Dimension Bound**: `igusaDim k ≤ (k + 1) ^ 3` for ALL `k : ℕ`. -/
theorem igusaRing_dim_le_cube (k : ℕ) : igusaDim k ≤ (k + 1) ^ 3 := by
  have h := igusaRing_dim_le_tight_cube k
  have h6 : k / 6 + 1 ≤ k + 1 := by omega
  have h10 : k / 10 + 1 ≤ k + 1 := by omega
  have h12 : k / 12 + 1 ≤ k + 1 := by omega
  calc igusaDim k
      ≤ (k / 6 + 1) * (k / 10 + 1) * (k / 12 + 1) := h
    _ ≤ (k + 1) * (k + 1) * (k + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul h6 h10) h12
    _ = (k + 1) ^ 3 := by ring

/-- Cuspidal dimension is bounded by `igusaDim k` and hence by `(k + 1) ^ 3`. -/
theorem igusaRing_cuspDim_le_cube (k : ℕ) : igusaCuspDim k ≤ (k + 1) ^ 3 :=
  le_trans (Finset.card_filter_le _ _) (igusaRing_dim_le_cube k)

/-- Full Igusa dimension (including $\chi_{35}$) also satisfies `igusaRingFullDim k ≤ (k + 1) ^ 3`
for ALL `k : ℕ`. -/
theorem igusaRing_fullDim_le_cube (k : ℕ) : igusaRingFullDim k ≤ (k + 1) ^ 3 := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [igusaRing_fullDim_of_even (by omega)]
    exact igusaRing_dim_le_cube (2 * m)
  · by_cases h35 : 35 ≤ 2 * m + 1
    · rw [igusaRing_fullDim_of_odd_ge_35 (by omega) h35]
      have hle : 2 * m + 1 - 35 + 1 ≤ 2 * m + 1 + 1 := by omega
      exact le_trans (igusaRing_dim_le_cube _) (Nat.pow_le_pow_left hle 3)
    · rw [igusaRing_fullDim_eq_zero_of_odd_lt_35 (by omega) (by omega)]
      exact Nat.zero_le _

/-- Asymptotic cubic sharpness: `n ^ 3 ≤ igusaDim (60 * n)` for all `n : ℕ`, certifying that the
cubic exponent `3` in `igusaRing_dim_le_cube` is optimal. -/
theorem igusaRing_cube_lower_bound (n : ℕ) : n ^ 3 ≤ igusaDim (60 * n) := by
  unfold igusaDim
  have hcard : ((Finset.range n) ×ˢ (Finset.range n) ×ˢ (Finset.range n)).card = n ^ 3 := by
    simp only [Finset.card_product, Finset.card_range]
    ring
  rw [← hcard]
  refine Finset.card_le_card_of_injOn
    (fun q ↦ (15 * n - 3 * q.1 - 5 * q.2.1 - 3 * q.2.2, 2 * q.1, 2 * q.2.1, q.2.2)) ?_ ?_
  · intro q hq
    rcases q with ⟨b, c, d⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hq
    simp only [Finset.mem_coe, igusaRing_mem_monomials]
    omega
  · intro q₁ _ q₂ _ h
    rcases q₁ with ⟨b₁, c₁, d₁⟩
    rcases q₂ with ⟨b₂, c₂, d₂⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨_, hb, hc, rfl⟩
    have hb' : b₁ = b₂ := by omega
    have hc' : c₁ = c₂ := by omega
    subst hb'; subst hc'; rfl

/-- Generator weight vector `(4, 6, 10, 12)` on `Fin 4` for $\psi_4, \psi_6, \chi_{10}, \chi_{12}$.
-/
@[expose]
def igusaRingWeights : Fin 4 → ℕ :=
  ![4, 6, 10, 12]

/-- Exponent-tuple equivalence `(ℕ × ℕ × ℕ × ℕ) ≃ (Fin 4 →₀ ℕ)`. -/
@[expose]
noncomputable def igusaRingTupleToFinsupp : (ℕ × ℕ × ℕ × ℕ) ≃ (Fin 4 →₀ ℕ) :=
  { toFun := fun t ↦ Finsupp.equivFunOnFinite.symm ![t.1, t.2.1, t.2.2.1, t.2.2.2]
    invFun := fun f ↦ (f 0, f 1, f 2, f 3)
    left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
    right_inv := fun f ↦ by
      ext i
      fin_cases i <;> rfl }

/-- Weight formula `Finsupp.weight igusaRingWeights (igusaRingTupleToFinsupp t)`. -/
theorem igusaRing_weight_tupleToFinsupp (t : ℕ × ℕ × ℕ × ℕ) :
    Finsupp.weight igusaRingWeights (igusaRingTupleToFinsupp t) =
      4 * t.1 + 6 * t.2.1 + 10 * t.2.2.1 + 12 * t.2.2.2 := by
  change (igusaRingTupleToFinsupp t).sum (fun i c ↦ c * igusaRingWeights i) = _
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  rw [Fin.sum_univ_four]
  change t.1 * 4 + t.2.1 * 6 + t.2.2.1 * 10 + t.2.2.2 * 12 = _
  ring

/-- Weight-$k$ graded piece $R[\psi_4, \psi_6, \chi_{10}, \chi_{12}]_k$ inside
`MvPolynomial (Fin 4) R`. -/
@[expose]
def igusaRingGradedPiece (R : Type*) [CommSemiring R] (k : ℕ) :
    Submodule R (MvPolynomial (Fin 4) R) :=
  MvPolynomial.weightedHomogeneousSubmodule R igusaRingWeights k

/-- Cuspidal weight-$k$ submodule $(\chi_{10}, \chi_{12})_k \le R[\psi_4, \psi_6, \chi_{10},
\chi_{12}]_k$, spanned by monomials of weight $k$ with positive exponent on $\chi_{10}$ or
$\chi_{12}$. -/
@[expose]
noncomputable def igusaRingCuspSubmodule (R : Type*) [CommSemiring R] (k : ℕ) :
    Submodule R (MvPolynomial (Fin 4) R) :=
  MvPolynomial.restrictSupport R
    {d : Fin 4 →₀ ℕ | Finsupp.weight igusaRingWeights d = k ∧ (1 ≤ d 2 ∨ 1 ≤ d 3)}

/-- Explicit `R`-basis of `igusaRingGradedPiece R k` indexed by `igusaMonomials k`. -/
@[expose]
noncomputable def igusaRingGradedBasis (R : Type*) [CommSemiring R] (k : ℕ) :
    Module.Basis (igusaMonomials k) R (igusaRingGradedPiece R k) := by
  classical
  have heq : igusaRingGradedPiece R k =
      MvPolynomial.restrictSupport R
        {d : Fin 4 →₀ ℕ | Finsupp.weight igusaRingWeights d = k} :=
    MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported R igusaRingWeights k
  let e : (igusaMonomials k) ≃ {d : Fin 4 →₀ ℕ | Finsupp.weight igusaRingWeights d = k} :=
    { toFun := fun t ↦ ⟨igusaRingTupleToFinsupp t.1, by
        change Finsupp.weight igusaRingWeights (igusaRingTupleToFinsupp t.1) = k
        rw [igusaRing_weight_tupleToFinsupp]
        exact igusaRing_mem_monomials.mp t.2⟩
      invFun := fun d ↦ ⟨igusaRingTupleToFinsupp.symm d.1, by
        rw [igusaRing_mem_monomials]
        have h : Finsupp.weight igusaRingWeights d.1 = k := d.2
        rw [← igusaRingTupleToFinsupp.apply_symm_apply d.1,
          igusaRing_weight_tupleToFinsupp] at h
        exact h⟩
      left_inv := fun t ↦ Subtype.ext (igusaRingTupleToFinsupp.symm_apply_apply t.1)
      right_inv := fun d ↦ Subtype.ext (igusaRingTupleToFinsupp.apply_symm_apply d.1) }
  exact ((MvPolynomial.basisRestrictSupport R
      {d : Fin 4 →₀ ℕ | Finsupp.weight igusaRingWeights d = k}).reindex e.symm).map
    (LinearEquiv.ofEq _ _ heq.symm)

/-- Explicit `R`-basis of `igusaRingCuspSubmodule R k` indexed by `igusaCuspMonomials k`. -/
@[expose]
noncomputable def igusaRingCuspBasis (R : Type*) [CommSemiring R] (k : ℕ) :
    Module.Basis (igusaCuspMonomials k) R (igusaRingCuspSubmodule R k) := by
  classical
  let s : Set (Fin 4 →₀ ℕ) :=
    {d : Fin 4 →₀ ℕ | Finsupp.weight igusaRingWeights d = k ∧ (1 ≤ d 2 ∨ 1 ≤ d 3)}
  let e : (igusaCuspMonomials k) ≃ s :=
    { toFun := fun t ↦ ⟨igusaRingTupleToFinsupp t.1, by
        have ht := igusaRing_mem_cuspMonomials.mp t.2
        refine ⟨?_, ?_⟩
        · rw [igusaRing_weight_tupleToFinsupp]; exact ht.1
        · exact ht.2⟩
      invFun := fun d ↦ ⟨igusaRingTupleToFinsupp.symm d.1, by
        rw [igusaRing_mem_cuspMonomials]
        have h := d.2
        have hw : Finsupp.weight igusaRingWeights
            (igusaRingTupleToFinsupp (igusaRingTupleToFinsupp.symm d.1)) = k := by
          rw [igusaRingTupleToFinsupp.apply_symm_apply]; exact h.1
        rw [igusaRing_weight_tupleToFinsupp] at hw
        exact ⟨hw, h.2⟩⟩
      left_inv := fun t ↦ Subtype.ext (igusaRingTupleToFinsupp.symm_apply_apply t.1)
      right_inv := fun d ↦ Subtype.ext (igusaRingTupleToFinsupp.apply_symm_apply d.1) }
  exact (MvPolynomial.basisRestrictSupport R s).reindex e.symm

/-- Exact module rank `Module.finrank R (igusaRingGradedPiece R k) = igusaDim k` over any
nontrivial commutative ring `R`. -/
theorem igusaRing_finrank_gradedPiece (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    Module.finrank R (igusaRingGradedPiece R k) = igusaDim k := by
  rw [Module.finrank_eq_card_basis (igusaRingGradedBasis R k), Fintype.card_coe]
  rfl

/-- Exact module rank `Module.finrank R (igusaRingCuspSubmodule R k) = igusaCuspDim k` over any
nontrivial commutative ring `R`. -/
theorem igusaRing_finrank_cuspSubmodule (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    Module.finrank R (igusaRingCuspSubmodule R k) = igusaCuspDim k := by
  rw [Module.finrank_eq_card_basis (igusaRingCuspBasis R k), Fintype.card_coe]
  rfl

/-- `igusaRingGradedPiece R k` is a finitely generated free `R`-module for every commutative ring
`R` and weight `k`. -/
theorem igusaRing_gradedPiece_finite_free (R : Type*) [CommRing R] (k : ℕ) :
    Module.Finite R (igusaRingGradedPiece R k) ∧ Module.Free R (igusaRingGradedPiece R k) :=
  ⟨Module.Finite.of_basis (igusaRingGradedBasis R k),
    Module.Free.of_basis (igusaRingGradedBasis R k)⟩

/-- Geometric formal power series $\sum_{m \ge 0} X^{w m} \in \mathbb{Z}\llbracket X \rrbracket$
for a positive weight $w \ge 1$. -/
@[expose]
noncomputable def igusaRingGeomSeries (w : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if w ∣ n then 1 else 0

/-- Exact inversion identity `(1 - X ^ w) * igusaRingGeomSeries w = 1` in `PowerSeries ℤ` for
every `w ≥ 1`. -/
theorem igusaRing_one_sub_X_pow_mul_geomSeries {w : ℕ} (hw : 1 ≤ w) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ w) * igusaRingGeomSeries w = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  unfold igusaRingGeomSeries
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst hn0
    have hnot : ¬ w ≤ 0 := by omega
    simp [hnot]
  · simp only [hn0, ↓reduceIte]
    by_cases hle : w ≤ n
    · simp only [hle, ↓reduceIte]
      have hiff : w ∣ n ↔ w ∣ (n - w) := by
        constructor
        · rintro ⟨q, hq⟩
          refine ⟨q - 1, ?_⟩
          have : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with rfl | hpos
            · omega
            · exact hpos
          have : w * (q - 1) + w = w * q := by
            rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (by nlinarith)]
          omega
        · rintro ⟨q, hq⟩
          exact ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
      by_cases hd : w ∣ n
      · rw [ite_eq_left hd, ite_eq_left (hiff.mp hd), sub_self]
      · rw [ite_eq_right hd, ite_eq_right (mt hiff.mpr hd), sub_self]
    · simp only [hle, ↓reduceIte, sub_zero]
      have hnd : ¬ w ∣ n := fun ⟨q, hq⟩ ↦ by
        rcases Nat.eq_zero_or_pos q with rfl | hpos
        · omega
        · nlinarith
      rw [ite_eq_right hnd]

/-- Hilbert–Poincaré generating series $\sum_{k \ge 0} \mathrm{igusaDim}(k) X^k \in
\mathbb{Z}\llbracket X \rrbracket$. -/
@[expose]
noncomputable def igusaRingHilbertSeries : PowerSeries ℤ :=
  PowerSeries.mk fun k ↦ (igusaDim k : ℤ)

/-- Cuspidal Hilbert–Poincaré generating series $\sum_{k \ge 0} \mathrm{igusaCuspDim}(k) X^k$. -/
@[expose]
noncomputable def igusaRingCuspHilbertSeries : PowerSeries ℤ :=
  PowerSeries.mk fun k ↦ (igusaCuspDim k : ℤ)

/-- Full Igusa Hilbert–Poincaré generating series $\sum_{k \ge 0} \mathrm{igusaRing\_fullDim}(k)
X^k$ incorporating $\chi_{35}$. -/
@[expose]
noncomputable def igusaRingFullHilbertSeries : PowerSeries ℤ :=
  PowerSeries.mk fun k ↦ (igusaRingFullDim k : ℤ)

/-- Eisenstein boundary Hilbert–Poincaré series $\sum_{k \ge 0} \mathrm{igusaRing\_eisensteinDim}
(k) X^k = \frac{1}{(1 - X^4)(1 - X^6)}$. -/
@[expose]
noncomputable def igusaRingEisensteinHilbertSeries : PowerSeries ℤ :=
  PowerSeries.mk fun k ↦ (igusaRingEisensteinDim k : ℤ)

private theorem igusaRing_eisensteinSeries_eq_prod :
    igusaRingEisensteinHilbertSeries =
      igusaRingGeomSeries 4 * igusaRingGeomSeries 6 := by
  ext k
  rw [PowerSeries.coeff_mul]
  unfold igusaRingEisensteinHilbertSeries igusaRingGeomSeries igusaRingEisensteinDim
  simp only [PowerSeries.coeff_mk]
  have hsum :
      (∑ p ∈ Finset.antidiagonal k,
          (if 4 ∣ p.1 then (1 : ℤ) else 0) * (if 6 ∣ p.2 then (1 : ℤ) else 0)) =
      (((Finset.antidiagonal k).filter (fun p ↦ 4 ∣ p.1 ∧ 6 ∣ p.2)).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h4 : 4 ∣ p.1 <;> by_cases h6 : 6 ∣ p.2 <;> simp [h4, h6]
  rw [hsum]
  congr 1
  refine Finset.card_bij (fun t _ ↦ (4 * t.1, 6 * t.2)) ?_ ?_ ?_
  · intro t ht
    rw [igusaRing_mem_eisensteinMonomials] at ht
    simp only [Finset.mem_filter, Finset.mem_antidiagonal]
    exact ⟨ht, dvd_mul_right 4 t.1, dvd_mul_right 6 t.2⟩
  · intro t₁ _ t₂ _ h
    rcases t₁ with ⟨a₁, b₁⟩
    rcases t₂ with ⟨a₂, b₂⟩
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    rcases hp with ⟨hsum_p, ⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨(a, b), ?_, ?_⟩
    · rw [igusaRing_mem_eisensteinMonomials]; omega
    · ext <;> omega

private theorem igusaRing_hilbertSeries_eq_prod :
    igusaRingHilbertSeries =
      igusaRingGeomSeries 4 * igusaRingGeomSeries 6 *
        igusaRingGeomSeries 10 * igusaRingGeomSeries 12 := by
  rw [← igusaRing_eisensteinSeries_eq_prod, mul_assoc igusaRingEisensteinHilbertSeries]
  have h1012 :
      igusaRingGeomSeries 10 * igusaRingGeomSeries 12 =
        PowerSeries.mk fun k ↦
          (((Finset.range (k / 10 + 1) ×ˢ Finset.range (k / 12 + 1)).filter
            (fun t ↦ 10 * t.1 + 12 * t.2 = k)).card : ℤ) := by
    ext k
    rw [PowerSeries.coeff_mul]
    unfold igusaRingGeomSeries
    simp only [PowerSeries.coeff_mk]
    have hsum :
        (∑ p ∈ Finset.antidiagonal k,
            (if 10 ∣ p.1 then (1 : ℤ) else 0) * (if 12 ∣ p.2 then (1 : ℤ) else 0)) =
        (((Finset.antidiagonal k).filter (fun p ↦ 10 ∣ p.1 ∧ 12 ∣ p.2)).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h10 : 10 ∣ p.1 <;> by_cases h12 : 12 ∣ p.2 <;> simp [h10, h12]
    rw [hsum]
    congr 1
    refine Finset.card_bij (fun p _ ↦ (p.1 / 10, p.2 / 12)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      rcases hp with ⟨hsum_p, ⟨c, hc⟩, ⟨d, hd⟩⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp₁ hp₂
      rcases hp₁ with ⟨_, ⟨c₁, hc₁⟩, ⟨d₁, hd₁⟩⟩
      rcases hp₂ with ⟨_, ⟨c₂, hc₂⟩, ⟨d₂, hd₂⟩⟩
      simp only [Prod.mk.injEq] at h
      ext <;> omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      refine ⟨(10 * t.1, 12 * t.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_antidiagonal]
        exact ⟨ht.2, dvd_mul_right 10 t.1, dvd_mul_right 12 t.2⟩
      · ext <;> omega
  rw [h1012]
  ext k
  rw [PowerSeries.coeff_mul]
  unfold igusaRingHilbertSeries igusaRingEisensteinHilbertSeries igusaDim igusaRingEisensteinDim
  simp only [PowerSeries.coeff_mk]
  simp_rw [← Nat.cast_mul]
  rw [← Nat.cast_sum]
  congr 1
  let B (k₂ : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.range (k₂ / 10 + 1) ×ˢ Finset.range (k₂ / 12 + 1)).filter
      (fun t ↦ 10 * t.1 + 12 * t.2 = k₂)
  have hsigma :
      (∑ p ∈ Finset.antidiagonal k, (igusaRingEisensteinMonomials p.1).card * (B p.2).card) =
        ((Finset.antidiagonal k).sigma
          (fun p ↦ igusaRingEisensteinMonomials p.1 ×ˢ B p.2)).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_product]
  rw [hsigma]
  refine Finset.card_bij
    (fun t _ ↦ ⟨(4 * t.1 + 6 * t.2.1, 10 * t.2.2.1 + 12 * t.2.2.2),
      ((t.1, t.2.1), (t.2.2.1, t.2.2.2))⟩) ?_ ?_ ?_
  · intro t ht
    rcases t with ⟨a, b, c, d⟩
    rw [igusaRing_mem_monomials] at ht
    dsimp only at ht
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      igusaRing_mem_eisensteinMonomials, B, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, trivial, ⟨by omega, by omega⟩, trivial⟩
  · intro t₁ _ t₂ _ h
    rcases t₁ with ⟨a₁, b₁, c₁, d₁⟩
    rcases t₂ with ⟨a₂, b₂, c₂, d₂⟩
    simp only [Sigma.mk.inj_iff] at h
    have h2 : ((a₁, b₁), (c₁, d₁)) = ((a₂, b₂), (c₂, d₂)) := eq_of_heq h.2
    simp only [Prod.mk.injEq] at h2
    rcases h2 with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  · intro s hs
    rcases s with ⟨⟨k₁, k₂⟩, ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      igusaRing_mem_eisensteinMonomials, B, Finset.mem_filter, Finset.mem_range] at hs
    rcases hs with ⟨hk, hab, _, hcd⟩
    refine ⟨(a, b, c, d), ?_, ?_⟩
    · rw [igusaRing_mem_monomials]; dsimp only; omega
    · refine Sigma.ext ?_ (heq_of_eq rfl)
      ext <;> dsimp only <;> omega

/-- **Igusa Hilbert–Poincaré Rational Generating Identity**:
$(1 - X^4)(1 - X^6)(1 - X^{10})(1 - X^{12}) \sum_{k \ge 0} \mathrm{igusaDim}(k) X^k = 1$
in $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem igusaRing_hilbertSeries_identity :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ 4) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ 6) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ 10) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ 12) *
      igusaRingHilbertSeries = 1 := by
  rw [igusaRing_hilbertSeries_eq_prod]
  have h4 := igusaRing_one_sub_X_pow_mul_geomSeries (w := 4) (by omega)
  have h6 := igusaRing_one_sub_X_pow_mul_geomSeries (w := 6) (by omega)
  have h10 := igusaRing_one_sub_X_pow_mul_geomSeries (w := 10) (by omega)
  have h12 := igusaRing_one_sub_X_pow_mul_geomSeries (w := 12) (by omega)
  calc
    (1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ 6) * (1 - PowerSeries.X ^ 10) *
        (1 - PowerSeries.X ^ 12) *
        (igusaRingGeomSeries 4 * igusaRingGeomSeries 6 * igusaRingGeomSeries 10 *
          igusaRingGeomSeries 12)
      = ((1 - PowerSeries.X ^ 4) * igusaRingGeomSeries 4) *
          ((1 - PowerSeries.X ^ 6) * igusaRingGeomSeries 6) *
          ((1 - PowerSeries.X ^ 10) * igusaRingGeomSeries 10) *
          ((1 - PowerSeries.X ^ 12) * igusaRingGeomSeries 12) := by ring
    _ = 1 * 1 * 1 * 1 := by rw [h4, h6, h10, h12]
    _ = 1 := by ring

/-- **Cuspidal Igusa Hilbert–Poincaré Generating Identity**:
$(1 - X^4)(1 - X^6)(1 - X^{10})(1 - X^{12}) \sum_{k \ge 0} \mathrm{igusaCuspDim}(k) X^k =
X^{10} + X^{12} - X^{22}$. -/
theorem igusaRing_cuspHilbertSeries_identity :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ 4) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ 6) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ 10) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ 12) *
      igusaRingCuspHilbertSeries =
    (PowerSeries.X : PowerSeries ℤ) ^ 10 + (PowerSeries.X : PowerSeries ℤ) ^ 12 -
      (PowerSeries.X : PowerSeries ℤ) ^ 22 := by
  have hdiff : igusaRingCuspHilbertSeries =
      igusaRingHilbertSeries - igusaRingEisensteinHilbertSeries := by
    ext k
    unfold igusaRingCuspHilbertSeries igusaRingHilbertSeries igusaRingEisensteinHilbertSeries
    simp only [map_sub, PowerSeries.coeff_mk]
    have h := igusaRing_dim_eq_cusp_add_eisenstein k
    omega
  have heis : (1 - (PowerSeries.X : PowerSeries ℤ) ^ 4) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ 6) * igusaRingEisensteinHilbertSeries = 1 := by
    rw [igusaRing_eisensteinSeries_eq_prod]
    have h4 := igusaRing_one_sub_X_pow_mul_geomSeries (w := 4) (by omega)
    have h6 := igusaRing_one_sub_X_pow_mul_geomSeries (w := 6) (by omega)
    calc
      (1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ 6) *
          (igusaRingGeomSeries 4 * igusaRingGeomSeries 6)
        = ((1 - PowerSeries.X ^ 4) * igusaRingGeomSeries 4) *
            ((1 - PowerSeries.X ^ 6) * igusaRingGeomSeries 6) := by ring
      _ = 1 * 1 := by rw [h4, h6]
      _ = 1 := one_mul 1
  rw [hdiff, mul_sub, igusaRing_hilbertSeries_identity]
  have hrhs :
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ 4) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ 6) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ 10) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ 12) *
        igusaRingEisensteinHilbertSeries =
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ 10) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ 12) := by
    calc
      (1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ 6) * (1 - PowerSeries.X ^ 10) *
          (1 - PowerSeries.X ^ 12) * igusaRingEisensteinHilbertSeries
        = ((1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ 6) *
            igusaRingEisensteinHilbertSeries) *
            ((1 - PowerSeries.X ^ 10) * (1 - PowerSeries.X ^ 12)) := by ring
      _ = (1 - PowerSeries.X ^ 10) * (1 - PowerSeries.X ^ 12) := by rw [heis, one_mul]
  rw [hrhs]
  ring

/-- **Full Igusa Hilbert–Poincaré Generating Identity** (with $\chi_{35}$):
$(1 - X^4)(1 - X^6)(1 - X^{10})(1 - X^{12}) \sum_{k \ge 0} \mathrm{igusaRing\_fullDim}(k) X^k =
1 + X^{35}$. -/
theorem igusaRing_fullHilbertSeries_identity :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ 4) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ 6) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ 10) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ 12) *
      igusaRingFullHilbertSeries =
    1 + (PowerSeries.X : PowerSeries ℤ) ^ 35 := by
  have hfull : igusaRingFullHilbertSeries =
      (1 + (PowerSeries.X : PowerSeries ℤ) ^ 35) * igusaRingHilbertSeries := by
    ext k
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul']
    unfold igusaRingFullHilbertSeries igusaRingHilbertSeries
    simp only [PowerSeries.coeff_mk, igusaRing_fullDim_eq, Nat.cast_add]
    split_ifs <;> simp
  rw [hfull]
  calc
    (1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ 6) * (1 - PowerSeries.X ^ 10) *
        (1 - PowerSeries.X ^ 12) * ((1 + PowerSeries.X ^ 35) * igusaRingHilbertSeries)
      = (1 + PowerSeries.X ^ 35) *
          ((1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ 6) * (1 - PowerSeries.X ^ 10) *
            (1 - PowerSeries.X ^ 12) * igusaRingHilbertSeries) := by ring
    _ = 1 + PowerSeries.X ^ 35 := by rw [igusaRing_hilbertSeries_identity, mul_one]

end CubicBoundAndHilbertSeries

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
