/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Building.UnitaryTree
public import PaperLib.RepresentationTheory.ConjugateSelfDualBaseChange.TwistedTraceComparison
public import PaperLib.RepresentationTheory.EndoscopicOrbitalStabilization.KottwitzTamagawaRatio
public import PaperLib.RepresentationTheory.EndoscopicOrbitalStabilization.UnitaryDualCenter
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elliptic Endoscopic Identity, Spectral Bipartitions, and Free Outer Actions

This module formalizes the combinatorial and group-theoretic core of Kottwitz's elliptic
endoscopic stabilization identity (Kottwitz Lemma 9.7) for quasi-split unitary groups
$U_{E/F}(n)$ and twisted general linear groups $(\mathrm{Res}_{E/F}\mathrm{GL}_n, \theta)$:

1. **Dual torus character quotient $\mathfrak{K}(T_0/F)$**: defines `diagSignSubgroup r` as the
   diagonal image of $\{\pm 1\}$ inside $(\{\pm 1\})^r$, forms the quotient
   `UnitaryKappaGroup r := (Fin r → ℤˣ) ⧸ diagSignSubgroup r`, and proves
   $|\mathfrak{K}(T_0/F)| = 2^{r-1}$ for every $r \ge 1$.
2. **Spectral bipartitions and Kottwitz Lemma 9.7**: for `deg : Fin r → ℕ` with $d_i \ge 1$ and
   $\sum_i d_i = n$, constructs `twistedKappaEquivOrderedSplit`, defines `outPartitionSetoid`,
   constructs `unitaryKappaEquivUnorderedQuotient`, proves `ellipticEndoscopicIdentity_sum`, and
   derives the Tamagawa-weighted cancellation corollary with `unitaryTamagawa`,
   `prodUnitaryTamagawa`, and `unitaryEndoscopicCoeff`.
3. **Free $\mathrm{Out}_G(H)$-action on strongly regular matrices**: proves
   `disjointEigenvalues_not_conj` for coprime characteristic polynomials over any field $K$
   (hence in `BruhatTits.unitaryGroup` and stably over any field extension) and deduces the free
   action of `EndoscopicOutGroup m m` on strongly regular conjugacy classes.
4. **Explicit $U(2), U(3), U(4)$ cardinality and matrix witnesses**: checks exact sums for
   `![1, 1]`, `![1, 1, 1]`, `![1, 1, 1, 1]`, and `![2, 2]`, provides concrete unitary
   $2 \times 2$ strongly regular witnesses, and gives negative sharpness witnesses when strong
   regularity fails.

All results in this module are proved unconditionally under standard Lean axioms.
-/

public section

open scoped BigOperators Matrix MatrixGroups

namespace AutomorphicForm

/-! ### 1. Dual Torus Character Quotient `𝔎(T₀/F)` -/

section KappaQuotient

/-- Diagonal embedding $\mathbb{Z}^\times \to (\mathrm{Fin}\,r \to \mathbb{Z}^\times)$ sending
$\varepsilon \mapsto (\varepsilon, \dots, \varepsilon)$. -/
@[expose]
def diagSignHom (r : ℕ) : ℤˣ →* (Fin r → ℤˣ) where
  toFun := Function.const (Fin r)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem diagSignHom_apply (r : ℕ) (ε : ℤˣ) (i : Fin r) : diagSignHom r ε i = ε := (rfl)

/-- Diagonal sign subgroup $\{\pm (1, \dots, 1)\} \le (\mathrm{Fin}\,r \to \mathbb{Z}^\times)$.
-/
def diagSignSubgroup (r : ℕ) : Subgroup (Fin r → ℤˣ) := (diagSignHom r).range

theorem diagSignSubgroup_def (r : ℕ) : diagSignSubgroup r = (diagSignHom r).range := (rfl)

@[simp, grind =]
theorem mem_diagSignSubgroup_iff {r : ℕ} {s : Fin r → ℤˣ} :
    s ∈ diagSignSubgroup r ↔ ∃ ε : ℤˣ, Function.const (Fin r) ε = s := Iff.rfl

theorem mem_diagSignSubgroup_iff_const {r : ℕ} {s : Fin r → ℤˣ} :
    s ∈ diagSignSubgroup r ↔ ∃ ε : ℤˣ, s = Function.const (Fin r) ε := by
  simp only [mem_diagSignSubgroup_iff, eq_comm]

instance instDecidableMemDiagSignSubgroup (r : ℕ) : DecidablePred (· ∈ diagSignSubgroup r) :=
  fun s ↦ decidable_of_iff' (∃ ε : ℤˣ, Function.const (Fin r) ε = s) mem_diagSignSubgroup_iff

/-- Dual torus character quotient
$\mathfrak{K}(T_0/F) = (\mathrm{Fin}\,r \to \mathbb{Z}^\times) / \{\pm 1\}_{\mathrm{diag}}$. -/
abbrev UnitaryKappaGroup (r : ℕ) : Type := (Fin r → ℤˣ) ⧸ diagSignSubgroup r

private def kappaDropFirstHom {r : ℕ} (hr : 1 ≤ r) : (Fin r → ℤˣ) →* (Fin (r - 1) → ℤˣ) where
  toFun s j := (s ⟨0, hr⟩)⁻¹ * s ⟨j.1 + 1, by omega⟩
  map_one' := by ext j; simp
  map_mul' s t := by ext j; simp only [Pi.mul_apply, mul_inv_rev]; ac_rfl

private lemma ker_kappaDropFirstHom {r : ℕ} (hr : 1 ≤ r) :
    (kappaDropFirstHom hr).ker = diagSignSubgroup r := by
  ext s; simp only [MonoidHom.mem_ker, mem_diagSignSubgroup_iff_const]
  constructor
  · intro hs; refine ⟨s ⟨0, hr⟩, funext fun i ↦ ?_⟩
    by_cases hi : i.1 = 0
    · rw [show i = ⟨0, hr⟩ from Fin.ext hi]; rfl
    · let j : Fin (r - 1) := ⟨i.1 - 1, by omega⟩
      have hj := congrFun hs j
      change (s ⟨0, hr⟩)⁻¹ * s ⟨j.1 + 1, by omega⟩ = 1 at hj
      rw [show (⟨j.1 + 1, by omega⟩ : Fin r) = i from Fin.ext (by dsimp [j]; omega)] at hj
      exact (eq_of_inv_mul_eq_one hj).symm
  · rintro ⟨ε, rfl⟩; ext j; simp [kappaDropFirstHom]

private lemma surjective_kappaDropFirstHom {r : ℕ} (hr : 1 ≤ r) :
    Function.Surjective (kappaDropFirstHom hr) := fun t ↦
  ⟨fun i ↦ if h : i.1 = 0 then 1 else t ⟨i.1 - 1, by omega⟩, by ext j; simp [kappaDropFirstHom]⟩

/-- Explicit group isomorphism $\mathfrak{K}(T_0/F) \simeq^* (\mathrm{Fin}\,(r - 1) \to
\mathbb{Z}^\times)$ for $r \ge 1$. -/
noncomputable def unitaryKappaMulEquivFin {r : ℕ} (hr : 1 ≤ r) :
    UnitaryKappaGroup r ≃* (Fin (r - 1) → ℤˣ) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_kappaDropFirstHom hr).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (kappaDropFirstHom hr)
      (surjective_kappaDropFirstHom hr))

private lemma natCard_units_int : Nat.card ℤˣ = 2 := by
  have e : ℤˣ ≃ Bool :=
    { toFun := fun ε ↦ decide (ε = 1)
      invFun := fun b ↦ if b then 1 else -1
      left_inv := fun ε ↦ by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      right_inv := fun b ↦ by cases b <;> simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Exact cardinality $|\mathfrak{K}(T_0/F)| = 2^{r - 1}$ for every $r \ge 1$. -/
theorem natCard_unitaryKappaGroup {r : ℕ} (hr : 1 ≤ r) :
    Nat.card (UnitaryKappaGroup r) = 2 ^ (r - 1) := by
  rw [Nat.card_congr (unitaryKappaMulEquivFin hr).toEquiv, Nat.card_fun, natCard_units_int,
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem fintypeCard_unitaryKappaGroup {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card (UnitaryKappaGroup r) = 2 ^ (r - 1) := by
  rw [← Nat.card_eq_fintype_card, natCard_unitaryKappaGroup hr]

end KappaQuotient

/-! ### 2. Spectral Bipartitions and Kottwitz Lemma 9.7 -/

section KottwitzLemma97

/-- Rank sum $\sum_{i \in I} d_i$ of a subset $I \subseteq \mathrm{Fin}\,r$. -/
def subsetRankSum {r : ℕ} (deg : Fin r → ℕ) (I : Finset (Fin r)) : ℕ := ∑ i ∈ I, deg i

theorem subsetRankSum_def {r : ℕ} (deg : Fin r → ℕ) (I : Finset (Fin r)) :
    subsetRankSum deg I = ∑ i ∈ I, deg i := (rfl)

@[simp, grind =]
theorem subsetRankSum_empty {r : ℕ} (deg : Fin r → ℕ) : subsetRankSum deg ∅ = 0 := by
  simp [subsetRankSum_def]

@[simp, grind =]
theorem subsetRankSum_univ {r : ℕ} (deg : Fin r → ℕ) :
    subsetRankSum deg Finset.univ = ∑ i : Fin r, deg i := (rfl)

theorem subsetRankSum_add_compl {r : ℕ} (deg : Fin r → ℕ) (I : Finset (Fin r)) :
    subsetRankSum deg I + subsetRankSum deg Iᶜ = ∑ i : Fin r, deg i :=
  Finset.sum_add_sum_compl I deg

theorem subsetRankSum_pos_of_nonempty {r : ℕ} {deg : Fin r → ℕ}
    (hdeg : ∀ i, 1 ≤ deg i) {I : Finset (Fin r)} (hI : I.Nonempty) :
    1 ≤ subsetRankSum deg I := by
  rcases hI with ⟨i, hi⟩
  exact le_trans (hdeg i) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)

/-- Subsets $I \subseteq \mathrm{Fin}\,r$ whose degree sum equals $n_1$. -/
@[expose]
def EndoscopicPartitionOver {r : ℕ} (deg : Fin r → ℕ) (n₁ : ℕ) : Type :=
  {I : Finset (Fin r) // subsetRankSum deg I = n₁}

@[ext]
theorem EndoscopicPartitionOver.ext {r : ℕ} {deg : Fin r → ℕ} {n₁ : ℕ}
    {I J : EndoscopicPartitionOver deg n₁} (h : I.1 = J.1) : I = J := Subtype.ext h

instance instDecidableEqEndoscopicPartitionOver {r : ℕ} (deg : Fin r → ℕ) (n₁ : ℕ) :
    DecidableEq (EndoscopicPartitionOver deg n₁) :=
  inferInstanceAs (DecidableEq {I : Finset (Fin r) // subsetRankSum deg I = n₁})

instance instFintypeEndoscopicPartitionOver {r : ℕ} (deg : Fin r → ℕ) (n₁ : ℕ) :
    Fintype (EndoscopicPartitionOver deg n₁) :=
  inferInstanceAs (Fintype {I : Finset (Fin r) // subsetRankSum deg I = n₁})

/-- Positive-sign coordinate subset $\{i \in \mathrm{Fin}\,r \mid s_i = 1\}$. -/
def posSignSet {r : ℕ} (s : Fin r → ℤˣ) : Finset (Fin r) := Finset.univ.filter fun i ↦ s i = 1

theorem posSignSet_def {r : ℕ} (s : Fin r → ℤˣ) :
    posSignSet s = Finset.univ.filter fun i ↦ s i = 1 := (rfl)

@[simp, grind =]
theorem mem_posSignSet_iff {r : ℕ} {s : Fin r → ℤˣ} {i : Fin r} :
    i ∈ posSignSet s ↔ s i = 1 := by simp [posSignSet_def]

@[simp]
theorem posSignSet_one (r : ℕ) : posSignSet (1 : Fin r → ℤˣ) = Finset.univ := by ext i; simp

@[simp]
theorem posSignSet_neg_one (r : ℕ) :
    posSignSet (Function.const (Fin r) (-1 : ℤˣ)) = ∅ := by ext i; simp

@[simp]
theorem posSignSet_neg {r : ℕ} (s : Fin r → ℤˣ) : posSignSet (-s) = (posSignSet s)ᶜ := by
  ext i; rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]

private lemma compl_nonempty_of_ne_univ {r : ℕ} {I : Finset (Fin r)} (h : I ≠ Finset.univ) :
    Iᶜ.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun hc ↦ h (by rwa [Finset.compl_eq_empty_iff] at hc)

private lemma eq_one_of_posSignSet_eq_univ {r : ℕ} {s : Fin r → ℤˣ}
    (h : posSignSet s = Finset.univ) : s = 1 := by
  ext i; simpa using mem_posSignSet_iff.mp (h ▸ Finset.mem_univ i)

private lemma eq_neg_one_of_posSignSet_eq_empty {r : ℕ} {s : Fin r → ℤˣ}
    (h : posSignSet s = ∅) : s = Function.const (Fin r) (-1) := by
  ext i
  have hi : s i ≠ 1 := mem_posSignSet_iff.not.mp (h ▸ Finset.notMem_empty i)
  rcases Int.units_eq_one_or (s i) with h1 | hm1
  · exact absurd h1 hi
  · simpa using hm1

private def indicatorSign {r : ℕ} (I : Finset (Fin r)) : Fin r → ℤˣ :=
  fun i ↦ if i ∈ I then 1 else -1

@[simp]
private lemma posSignSet_indicatorSign {r : ℕ} (I : Finset (Fin r)) :
    posSignSet (indicatorSign I) = I := by ext i; by_cases hi : i ∈ I <;> simp [indicatorSign, hi]

private lemma indicatorSign_posSignSet {r : ℕ} (s : Fin r → ℤˣ) :
    indicatorSign (posSignSet s) = s := by
  ext i; rcases Int.units_eq_one_or (s i) with h | h <;> simp [indicatorSign, h]

private lemma indicatorSign_compl {r : ℕ} (I : Finset (Fin r)) :
    indicatorSign Iᶜ = -indicatorSign I := by
  ext i; by_cases hi : i ∈ I <;> simp [indicatorSign, hi]

private lemma eq_or_eq_neg_of_leftRel {r : ℕ} {s₁ s₂ : Fin r → ℤˣ}
    (h : (QuotientGroup.leftRel (diagSignSubgroup r)).r s₁ s₂) : s₂ = s₁ ∨ s₂ = -s₁ := by
  rw [QuotientGroup.leftRel_apply, mem_diagSignSubgroup_iff] at h
  rcases h with ⟨ε, hε⟩
  have hs : s₂ = s₁ * Function.const (Fin r) ε := by rw [hε]; group
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact Or.inl (by simpa [Function.const] using hs)
  · exact Or.inr (funext fun i ↦ by simpa [Function.const] using congrFun hs i)

private lemma proper_pair_ext {r n : ℕ} {deg : Fin r → ℕ}
    {p₁ p₂ : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n} (hp : p₁ = p₂)
    {I₁ : EndoscopicPartitionOver deg p₁.1.1} {I₂ : EndoscopicPartitionOver deg p₂.1.1}
    (hI : I₁.1 = I₂.1) :
    (⟨p₁, I₁⟩ : Σ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
      EndoscopicPartitionOver deg p.1.1) = ⟨p₂, I₂⟩ := by
  subst hp; congr 1; exact EndoscopicPartitionOver.ext hI

/-- Explicit bijection between $(\mathrm{Fin}\,r \to \mathbb{Z}^\times)$ and the principal
$(n, 0)$ term, the twisted principal $(0, n)$ term, and ordered proper splits
$\bigsqcup_{(n_1, n_2)} \mathcal{P}_{\deg}(n_1)$. -/
def twistedKappaEquivOrderedSplit {r n : ℕ} {deg : Fin r → ℕ} (hr : 1 ≤ r)
    (hdeg : ∀ i, 1 ≤ deg i) (hsum : ∑ i, deg i = n) :
    (Fin r → ℤˣ) ≃
      Unit ⊕ Unit ⊕
        Σ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
          EndoscopicPartitionOver deg p.1.1 where
  toFun s :=
    if h1 : posSignSet s = Finset.univ then Sum.inl ()
    else if h2 : posSignSet s = ∅ then Sum.inr (Sum.inl ())
    else
      let I := posSignSet s
      let p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n :=
        ⟨(subsetRankSum deg I, subsetRankSum deg Iᶜ),
          subsetRankSum_pos_of_nonempty hdeg (Finset.nonempty_iff_ne_empty.mpr h2),
          subsetRankSum_pos_of_nonempty hdeg (compl_nonempty_of_ne_univ h1),
          (subsetRankSum_add_compl deg I).trans hsum⟩
      Sum.inr (Sum.inr ⟨p, ⟨I, rfl⟩⟩)
  invFun
    | Sum.inl () => 1
    | Sum.inr (Sum.inl ()) => Function.const (Fin r) (-1)
    | Sum.inr (Sum.inr ⟨_, I⟩) => indicatorSign I.1
  left_inv s := by
    dsimp only
    by_cases h1 : posSignSet s = Finset.univ
    · rw [dite_eq_left_of_eq_true (eq_true h1)]; exact (eq_one_of_posSignSet_eq_univ h1).symm
    · by_cases h2 : posSignSet s = ∅
      · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
        exact (eq_neg_one_of_posSignSet_eq_empty h2).symm
      · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
        exact indicatorSign_posSignSet s
  right_inv
    | Sum.inl () => by simp
    | Sum.inr (Sum.inl ()) => by
      have hne : (∅ : Finset (Fin r)) ≠ Finset.univ := fun h ↦
        Finset.notMem_empty ⟨0, hr⟩ (h.symm ▸ Finset.mem_univ _)
      simp [hne]
    | Sum.inr (Sum.inr ⟨⟨⟨p₁, p₂⟩, hp₁, hp₂, hpadd⟩, I⟩) => by
      dsimp only
      have hne_u : posSignSet (indicatorSign I.1) ≠ Finset.univ := by
        rw [posSignSet_indicatorSign]
        intro h; have h1 := I.2; rw [h, subsetRankSum_univ, hsum] at h1; dsimp at h1; omega
      have hne_e : posSignSet (indicatorSign I.1) ≠ ∅ := by
        rw [posSignSet_indicatorSign]
        intro h; have h1 := I.2; rw [h, subsetRankSum_empty] at h1; dsimp at h1; omega
      rw [dite_eq_right_of_eq_false (eq_false hne_u), dite_eq_right_of_eq_false (eq_false hne_e)]
      refine congrArg (Sum.inr ∘ Sum.inr) (proper_pair_ext ?_ (posSignSet_indicatorSign I.1))
      apply Subtype.ext; apply Prod.ext
      · simp [posSignSet_indicatorSign, I.2]
      · have hadd := (subsetRankSum_add_compl deg (posSignSet (indicatorSign I.1))).trans hsum
        have hI1 : subsetRankSum deg (posSignSet (indicatorSign I.1)) = p₁ := by
          simp [posSignSet_indicatorSign, I.2]
        dsimp; omega

@[simp]
theorem twistedKappaEquivOrderedSplit_one {r n : ℕ} {deg : Fin r → ℕ} (hr : 1 ≤ r)
    (hdeg : ∀ i, 1 ≤ deg i) (hsum : ∑ i, deg i = n) :
    twistedKappaEquivOrderedSplit hr hdeg hsum 1 = Sum.inl () := by
  simp [twistedKappaEquivOrderedSplit]

@[simp]
theorem twistedKappaEquivOrderedSplit_neg_one {r n : ℕ} {deg : Fin r → ℕ} (hr : 1 ≤ r)
    (hdeg : ∀ i, 1 ≤ deg i) (hsum : ∑ i, deg i = n) :
    twistedKappaEquivOrderedSplit hr hdeg hsum (Function.const (Fin r) (-1)) =
      Sum.inr (Sum.inl ()) := by
  have hne : (∅ : Finset (Fin r)) ≠ Finset.univ := fun h ↦
    Finset.notMem_empty ⟨0, hr⟩ (h.symm ▸ Finset.mem_univ _)
  simp [twistedKappaEquivOrderedSplit, hne]

@[simp]
theorem twistedKappaEquivOrderedSplit_symm_inr_inr {r n : ℕ} {deg : Fin r → ℕ} (hr : 1 ≤ r)
    (hdeg : ∀ i, 1 ≤ deg i) (hsum : ∑ i, deg i = n)
    (p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n)
    (I : EndoscopicPartitionOver deg p.1.1) :
    (twistedKappaEquivOrderedSplit hr hdeg hsum).symm (Sum.inr (Sum.inr ⟨p, I⟩)) =
      fun i ↦ if i ∈ I.1 then (1 : ℤˣ) else -1 := by rfl

/-- Outer-automorphism setoid on `EndoscopicPartitionOver deg q.1.1` equating $I$ and $I'$
if and only if $I = I'$ or ($q_1 = q_2$ and $I' = I^c$). -/
def outPartitionSetoid {r n : ℕ} (deg : Fin r → ℕ)
    (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n) :
    Setoid (EndoscopicPartitionOver deg q.1.1) where
  r I I' := I.1 = I'.1 ∨ (q.1.1 = q.1.2 ∧ I'.1 = I.1ᶜ)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro I I' (h | ⟨hq, hcompl⟩)
        · exact Or.inl h.symm
        · exact Or.inr ⟨hq, by rw [hcompl, compl_compl]⟩
      trans := by
        rintro I₁ I₂ I₃ (h₁₂ | ⟨hq, h₁₂⟩) (h₂₃ | ⟨hq', h₂₃⟩)
        · exact Or.inl (h₁₂.trans h₂₃)
        · exact Or.inr ⟨hq', by rw [h₂₃, ← h₁₂]⟩
        · exact Or.inr ⟨hq, by rw [← h₂₃, h₁₂]⟩
        · exact Or.inl (by rw [h₂₃, h₁₂, compl_compl]) }

theorem outPartitionSetoid_iff {r n : ℕ} (deg : Fin r → ℕ)
    (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n)
    (I I' : EndoscopicPartitionOver deg q.1.1) :
    (outPartitionSetoid deg q).r I I' ↔ I.1 = I'.1 ∨ (q.1.1 = q.1.2 ∧ I'.1 = I.1ᶜ) := Iff.rfl

instance instDecidableRelOutPartitionSetoid {r n : ℕ} (deg : Fin r → ℕ)
    (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n) :
    DecidableRel (outPartitionSetoid deg q).r :=
  fun I I' ↦ decidable_of_iff' _ (outPartitionSetoid_iff deg q I I')

instance instDecidableEqQuotientOutPartitionSetoid {r n : ℕ} (deg : Fin r → ℕ)
    (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n) :
    DecidableEq (Quotient (outPartitionSetoid deg q)) := inferInstance

instance instFintypeQuotientOutPartitionSetoid {r n : ℕ} (deg : Fin r → ℕ)
    (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n) :
    Fintype (Quotient (outPartitionSetoid deg q)) := Quotient.fintype (outPartitionSetoid deg q)

/-- Complement involution $I \mapsto I^c$ on `EndoscopicPartitionOver deg q.1.1` when
$q_1 = q_2$ and $\sum_i d_i = n$. -/
def EndoscopicPartitionOver.compl {r n : ℕ} {deg : Fin r → ℕ} (hsum : ∑ i, deg i = n)
    {q : ConjugateSelfDualBaseChange.UnorderedProperSplit n} (hq : q.1.1 = q.1.2)
    (I : EndoscopicPartitionOver deg q.1.1) : EndoscopicPartitionOver deg q.1.1 :=
  ⟨I.1ᶜ, by have hadd := (subsetRankSum_add_compl deg I.1).trans hsum
            have := q.2.2.2; have := I.2; omega⟩

@[simp, grind =]
theorem EndoscopicPartitionOver.compl_coe {r n : ℕ} {deg : Fin r → ℕ}
    (hsum : ∑ i, deg i = n) {q : ConjugateSelfDualBaseChange.UnorderedProperSplit n}
    (hq : q.1.1 = q.1.2) (I : EndoscopicPartitionOver deg q.1.1) :
    (I.compl hsum hq).1 = I.1ᶜ := (rfl)

@[simp]
theorem EndoscopicPartitionOver.compl_compl {r n : ℕ} {deg : Fin r → ℕ}
    (hsum : ∑ i, deg i = n) {q : ConjugateSelfDualBaseChange.UnorderedProperSplit n}
    (hq : q.1.1 = q.1.2) (I : EndoscopicPartitionOver deg q.1.1) :
    (I.compl hsum hq).compl hsum hq = I := by ext1; simp

theorem EndoscopicPartitionOver.compl_ne {r n : ℕ} {deg : Fin r → ℕ} (hr : 1 ≤ r)
    (hsum : ∑ i, deg i = n) {q : ConjugateSelfDualBaseChange.UnorderedProperSplit n}
    (hq : q.1.1 = q.1.2) (I : EndoscopicPartitionOver deg q.1.1) :
    I.compl hsum hq ≠ I := by
  intro h
  have hmem : (⟨0, hr⟩ : Fin r) ∈ I.1ᶜ ↔ (⟨0, hr⟩ : Fin r) ∈ I.1 := by
    rw [← EndoscopicPartitionOver.compl_coe hsum hq, congrArg Subtype.val h]
  rw [Finset.mem_compl] at hmem
  by_cases h0 : (⟨0, hr⟩ : Fin r) ∈ I.1
  · exact (hmem.mpr h0) h0
  · exact h0 (hmem.mp h0)

theorem natCard_fiber_outPartitionSetoid_lt {r n : ℕ} (deg : Fin r → ℕ)
    {q : ConjugateSelfDualBaseChange.UnorderedProperSplit n} (hlt : q.1.2 < q.1.1)
    (c : Quotient (outPartitionSetoid deg q)) :
    Nat.card {I : EndoscopicPartitionOver deg q.1.1 //
      Quotient.mk (outPartitionSetoid deg q) I = c} = 1 := by
  obtain ⟨I₀, rfl⟩ := Quotient.exists_rep c
  have hne : q.1.1 ≠ q.1.2 := Nat.ne_of_gt hlt
  have hsub : Subsingleton {I : EndoscopicPartitionOver deg q.1.1 //
      Quotient.mk (outPartitionSetoid deg q) I = Quotient.mk (outPartitionSetoid deg q) I₀} := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    rcases Quotient.exact a.2 with ha | ⟨hq, _⟩
    · rcases Quotient.exact b.2 with hb | ⟨hq, _⟩
      · exact EndoscopicPartitionOver.ext (ha.trans hb.symm)
      · exact absurd hq hne
    · exact absurd hq hne
  have : Nonempty {I : EndoscopicPartitionOver deg q.1.1 //
      Quotient.mk (outPartitionSetoid deg q) I = Quotient.mk (outPartitionSetoid deg q) I₀} :=
    ⟨⟨I₀, rfl⟩⟩
  exact Nat.card_unique

theorem natCard_fiber_outPartitionSetoid_eq {r n : ℕ} (deg : Fin r → ℕ) (hr : 1 ≤ r)
    (hsum : ∑ i, deg i = n) {q : ConjugateSelfDualBaseChange.UnorderedProperSplit n}
    (heq : q.1.1 = q.1.2) (c : Quotient (outPartitionSetoid deg q)) :
    Nat.card {I : EndoscopicPartitionOver deg q.1.1 //
      Quotient.mk (outPartitionSetoid deg q) I = c} = 2 := by
  obtain ⟨I₀, rfl⟩ := Quotient.exists_rep c
  let I₁ := I₀.compl hsum heq
  have hne : I₁ ≠ I₀ := I₀.compl_ne hr hsum heq
  have hI₁ : Quotient.mk (outPartitionSetoid deg q) I₁ =
      Quotient.mk (outPartitionSetoid deg q) I₀ := Quotient.sound (Or.inr ⟨heq, by simp [I₁]⟩)
  let e : {I : EndoscopicPartitionOver deg q.1.1 //
      Quotient.mk (outPartitionSetoid deg q) I = Quotient.mk (outPartitionSetoid deg q) I₀} ≃
      Bool :=
    { toFun := fun I ↦ decide (I.1 = I₀)
      invFun := fun b ↦ if b then ⟨I₀, rfl⟩ else ⟨I₁, hI₁⟩
      left_inv := fun I ↦ by
        rcases Quotient.exact I.2 with h | ⟨_, hc⟩
        · have heqI : I.1 = I₀ := EndoscopicPartitionOver.ext h
          simp only [heqI, decide_true, ↓reduceIte]; exact Subtype.ext heqI.symm
        · have heqI : I.1 = I₁ := EndoscopicPartitionOver.ext (by
            simpa [I₁] using (congrArg Compl.compl hc).symm)
          simp only [heqI, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact Subtype.ext heqI.symm
      right_inv := fun b ↦ by cases b <;> simp [hne] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

theorem natCard_fiber_outPartitionSetoid_eq_outGroup {r n : ℕ} (deg : Fin r → ℕ) (hr : 1 ≤ r)
    (hsum : ∑ i, deg i = n) (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n)
    (c : Quotient (outPartitionSetoid deg q)) :
    Nat.card {I : EndoscopicPartitionOver deg q.1.1 //
      Quotient.mk (outPartitionSetoid deg q) I = c} =
      Nat.card (EndoscopicOutGroup q.1.1 q.1.2) := by
  rcases eq_or_lt_of_le q.2.2.1 with hlt | hlt
  · rw [natCard_fiber_outPartitionSetoid_eq deg hr hsum hlt.symm c, ← hlt,
      natCard_endoscopicOutGroup_eq_two q.2.1]
  · have hq1 : 1 ≤ q.1.1 := by have := q.2.1; omega
    rw [natCard_fiber_outPartitionSetoid_lt deg hlt c,
      natCard_endoscopicOutGroup_of_ne hq1 q.2.1 (Nat.ne_of_gt hlt)]

private lemma unorderedPair_eq_of_eq {r n : ℕ} {deg : Fin r → ℕ}
    {q₁ q₂ : ConjugateSelfDualBaseChange.UnorderedProperSplit n} (hq : q₁ = q₂)
    {I₁ : EndoscopicPartitionOver deg q₁.1.1} {I₂ : EndoscopicPartitionOver deg q₂.1.1}
    (hI : I₁.1 = I₂.1 ∨ (q₁.1.1 = q₁.1.2 ∧ I₂.1 = I₁.1ᶜ)) :
    (⟨q₁, Quotient.mk (outPartitionSetoid deg q₁) I₁⟩ :
      Σ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
        Quotient (outPartitionSetoid deg q)) =
      ⟨q₂, Quotient.mk (outPartitionSetoid deg q₂) I₂⟩ := by
  subst hq; congr 1; exact Quotient.sound hI

private def unorderedOfSplit {r n : ℕ} {deg : Fin r → ℕ} (hsum : ∑ i, deg i = n)
    (I : Finset (Fin r)) (h1 : 1 ≤ subsetRankSum deg I) (h2 : 1 ≤ subsetRankSum deg Iᶜ) :
    Σ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
      Quotient (outPartitionSetoid deg q) :=
  if hle : subsetRankSum deg Iᶜ ≤ subsetRankSum deg I then
    let q : ConjugateSelfDualBaseChange.UnorderedProperSplit n :=
      ⟨(subsetRankSum deg I, subsetRankSum deg Iᶜ), h2, hle,
        (subsetRankSum_add_compl deg I).trans hsum⟩
    ⟨q, Quotient.mk (outPartitionSetoid deg q) ⟨I, rfl⟩⟩
  else
    let q : ConjugateSelfDualBaseChange.UnorderedProperSplit n :=
      ⟨(subsetRankSum deg Iᶜ, subsetRankSum deg I), h1, by omega,
        by have := (subsetRankSum_add_compl deg I).trans hsum; omega⟩
    ⟨q, Quotient.mk (outPartitionSetoid deg q) ⟨Iᶜ, rfl⟩⟩

private lemma unorderedOfSplit_of_le {r n : ℕ} {deg : Fin r → ℕ} (hsum : ∑ i, deg i = n)
    (I : Finset (Fin r)) (h1 : 1 ≤ subsetRankSum deg I) (h2 : 1 ≤ subsetRankSum deg Iᶜ)
    (hle : subsetRankSum deg Iᶜ ≤ subsetRankSum deg I) :
    unorderedOfSplit hsum I h1 h2 =
      ⟨⟨(subsetRankSum deg I, subsetRankSum deg Iᶜ), h2, hle,
          (subsetRankSum_add_compl deg I).trans hsum⟩,
        Quotient.mk _ ⟨I, rfl⟩⟩ := by
  unfold unorderedOfSplit
  exact dite_eq_left_of_eq_true (eq_true hle)

private lemma unorderedOfSplit_of_lt {r n : ℕ} {deg : Fin r → ℕ} (hsum : ∑ i, deg i = n)
    (I : Finset (Fin r)) (h1 : 1 ≤ subsetRankSum deg I) (h2 : 1 ≤ subsetRankSum deg Iᶜ)
    (hlt : subsetRankSum deg I < subsetRankSum deg Iᶜ) :
    unorderedOfSplit hsum I h1 h2 =
      ⟨⟨(subsetRankSum deg Iᶜ, subsetRankSum deg I), h1, Nat.le_of_lt hlt,
          by have := (subsetRankSum_add_compl deg I).trans hsum; omega⟩,
        Quotient.mk _ ⟨Iᶜ, rfl⟩⟩ := by
  unfold unorderedOfSplit
  exact dite_eq_right_of_eq_false (eq_false (Nat.not_le_of_gt hlt))

private lemma unorderedOfSplit_compl {r n : ℕ} {deg : Fin r → ℕ} (hsum : ∑ i, deg i = n)
    (I : Finset (Fin r)) (h1 : 1 ≤ subsetRankSum deg I) (h2 : 1 ≤ subsetRankSum deg Iᶜ)
    (h1' : 1 ≤ subsetRankSum deg Iᶜ) (h2' : 1 ≤ subsetRankSum deg Iᶜᶜ) :
    unorderedOfSplit hsum Iᶜ h1' h2' = unorderedOfSplit hsum I h1 h2 := by
  have hc1 : subsetRankSum deg Iᶜᶜ = subsetRankSum deg I := by rw [compl_compl]
  rcases lt_trichotomy (subsetRankSum deg Iᶜ) (subsetRankSum deg I) with hlt | heq | hgt
  · rw [unorderedOfSplit_of_lt hsum Iᶜ h1' h2' (hc1 ▸ hlt),
      unorderedOfSplit_of_le hsum I h1 h2 hlt.le]
    refine unorderedPair_eq_of_eq (Subtype.ext (Prod.ext ?_ ?_)) ?_
    exacts [hc1, rfl, Or.inl (compl_compl I)]
  · rw [unorderedOfSplit_of_le hsum Iᶜ h1' h2' (hc1 ▸ heq.symm.le),
      unorderedOfSplit_of_le hsum I h1 h2 heq.le]
    refine unorderedPair_eq_of_eq (Subtype.ext (Prod.ext ?_ ?_)) ?_
    exacts [heq, hc1.trans heq.symm, Or.inr ⟨heq.trans hc1.symm, (compl_compl I).symm⟩]
  · rw [unorderedOfSplit_of_le hsum Iᶜ h1' h2' (hc1 ▸ hgt.le),
      unorderedOfSplit_of_lt hsum I h1 h2 hgt]
    refine unorderedPair_eq_of_eq (Subtype.ext (Prod.ext ?_ ?_)) ?_
    exacts [rfl, hc1, Or.inl rfl]

private def kappaToUnorderedAux {r n : ℕ} {deg : Fin r → ℕ}
    (hdeg : ∀ i, 1 ≤ deg i) (hsum : ∑ i, deg i = n) (s : Fin r → ℤˣ) :
    Unit ⊕ Σ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
      Quotient (outPartitionSetoid deg q) :=
  if h1 : posSignSet s = Finset.univ ∨ posSignSet s = ∅ then Sum.inl ()
  else
    Sum.inr (unorderedOfSplit hsum (posSignSet s)
      (subsetRankSum_pos_of_nonempty hdeg (Finset.nonempty_iff_ne_empty.mpr fun h ↦ h1 (Or.inr h)))
      (subsetRankSum_pos_of_nonempty hdeg (compl_nonempty_of_ne_univ fun h ↦ h1 (Or.inl h))))

private lemma kappaToUnorderedAux_neg {r n : ℕ} {deg : Fin r → ℕ}
    (hdeg : ∀ i, 1 ≤ deg i) (hsum : ∑ i, deg i = n) (s : Fin r → ℤˣ) :
    kappaToUnorderedAux hdeg hsum (-s) = kappaToUnorderedAux hdeg hsum s := by
  have hc : posSignSet (-s) = (posSignSet s)ᶜ := posSignSet_neg s
  by_cases h1 : posSignSet s = Finset.univ ∨ posSignSet s = ∅
  · have h1' : posSignSet (-s) = Finset.univ ∨ posSignSet (-s) = ∅ := by
      rcases h1 with hu | he
      · exact Or.inr (by simp [hc, hu])
      · exact Or.inl (by simp [hc, he])
    simp only [kappaToUnorderedAux]
    rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_left_of_eq_true (eq_true h1)]
  · have h1' : ¬ (posSignSet (-s) = Finset.univ ∨ posSignSet (-s) = ∅) := by
      rintro (hu | he)
      · exact h1 (Or.inr (by simpa [hc, Finset.compl_eq_univ_iff] using hu))
      · exact h1 (Or.inl (by simpa [hc, Finset.compl_eq_empty_iff] using he))
    simp only [kappaToUnorderedAux]
    rw [dite_eq_right_of_eq_false (eq_false h1'), dite_eq_right_of_eq_false (eq_false h1)]
    congr 1; simp_rw [hc]; exact unorderedOfSplit_compl hsum (posSignSet s) _ _ _ _

private def unorderedToKappaAux {r n : ℕ} {deg : Fin r → ℕ}
    (x : Unit ⊕ Σ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
      Quotient (outPartitionSetoid deg q)) : UnitaryKappaGroup r :=
  match x with
  | Sum.inl () => 1
  | Sum.inr ⟨_, c⟩ =>
    Quotient.liftOn c (fun I ↦ (QuotientGroup.mk (indicatorSign I.1) : UnitaryKappaGroup r))
      (fun I I' h ↦ by
        rcases h with hI | ⟨_, hIc⟩
        · rw [EndoscopicPartitionOver.ext hI]
        · rw [QuotientGroup.eq]
          change (indicatorSign I.1)⁻¹ * indicatorSign I'.1 ∈ diagSignSubgroup r
          rw [mem_diagSignSubgroup_iff_const]
          refine ⟨-1, funext fun i ↦ ?_⟩
          have hci : i ∈ I'.1 ↔ i ∉ I.1 := by rw [hIc, Finset.mem_compl]
          by_cases hi : i ∈ I.1
          · simp [indicatorSign, hi, mt hci.mp (not_not.mpr hi)]
          · simp [indicatorSign, hi, hci.mpr hi])

/-- **Kottwitz Lemma 9.7**: explicit equivalence between the dual torus character quotient
$\mathfrak{K}(T_0/F)$ and the principal term plus unordered proper splits modulo
outer-automorphism involution $I \sim I^c$ (when $n_1 = n_2$). -/
def unitaryKappaEquivUnorderedQuotient {r n : ℕ} {deg : Fin r → ℕ}
    (hdeg : ∀ i, 1 ≤ deg i) (hsum : ∑ i, deg i = n) :
    UnitaryKappaGroup r ≃
      Unit ⊕ Σ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
        Quotient (outPartitionSetoid deg q) where
  toFun κ :=
    Quotient.liftOn κ (kappaToUnorderedAux hdeg hsum) fun s₁ s₂ h ↦ by
      rcases eq_or_eq_neg_of_leftRel h with rfl | rfl
      · rfl
      · exact (kappaToUnorderedAux_neg hdeg hsum s₁).symm
  invFun := unorderedToKappaAux
  left_inv κ := by
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective κ
    change unorderedToKappaAux (kappaToUnorderedAux hdeg hsum s) = QuotientGroup.mk s
    by_cases h1 : posSignSet s = Finset.univ ∨ posSignSet s = ∅
    · simp only [kappaToUnorderedAux]; rw [dite_eq_left_of_eq_true (eq_true h1)]
      change 1 = QuotientGroup.mk s
      rcases h1 with hu | he
      · rw [eq_one_of_posSignSet_eq_univ hu]; rfl
      · rw [eq_neg_one_of_posSignSet_eq_empty he, eq_comm, QuotientGroup.eq_one_iff,
          mem_diagSignSubgroup_iff_const]
        exact ⟨-1, rfl⟩
    · simp only [kappaToUnorderedAux]; rw [dite_eq_right_of_eq_false (eq_false h1)]
      rcases le_or_gt (subsetRankSum deg (posSignSet s)ᶜ) (subsetRankSum deg (posSignSet s)) with
        hle | hlt
      · rw [unorderedOfSplit_of_le hsum _ _ _ hle]
        change QuotientGroup.mk (indicatorSign (posSignSet s)) = QuotientGroup.mk s
        rw [indicatorSign_posSignSet s]
      · rw [unorderedOfSplit_of_lt hsum _ _ _ hlt]
        change QuotientGroup.mk (indicatorSign (posSignSet s)ᶜ) = QuotientGroup.mk s
        rw [indicatorSign_compl, indicatorSign_posSignSet, eq_comm,
          QuotientGroup.eq, mem_diagSignSubgroup_iff_const]
        refine ⟨-1, funext fun i ↦ ?_⟩
        rcases Int.units_eq_one_or (s i) with hs | hs <;> simp [hs]
  right_inv
    | Sum.inl () => by
      change kappaToUnorderedAux hdeg hsum 1 = Sum.inl ()
      simp [kappaToUnorderedAux]
    | Sum.inr ⟨⟨⟨q₁, q₂⟩, _, hqle, _⟩, c⟩ => by
      obtain ⟨I, rfl⟩ := Quotient.exists_rep c
      change kappaToUnorderedAux hdeg hsum (indicatorSign I.1) = Sum.inr ⟨_, Quotient.mk _ I⟩
      have hne_u : posSignSet (indicatorSign I.1) ≠ Finset.univ := by
        rw [posSignSet_indicatorSign]
        intro h; have h1 := I.2; rw [h, subsetRankSum_univ, hsum] at h1; dsimp at h1; omega
      have hne_e : posSignSet (indicatorSign I.1) ≠ ∅ := by
        rw [posSignSet_indicatorSign]
        intro h; have h1 := I.2; rw [h, subsetRankSum_empty] at h1; dsimp at h1; omega
      have hnot : ¬ (posSignSet (indicatorSign I.1) = Finset.univ ∨
          posSignSet (indicatorSign I.1) = ∅) := not_or.mpr ⟨hne_u, hne_e⟩
      have hn1 : subsetRankSum deg (posSignSet (indicatorSign I.1)) = q₁ := by
        rw [posSignSet_indicatorSign]; exact I.2
      have hn2 : subsetRankSum deg (posSignSet (indicatorSign I.1))ᶜ = q₂ := by
        have hadd := (subsetRankSum_add_compl deg (posSignSet (indicatorSign I.1))).trans hsum
        omega
      have hle' : subsetRankSum deg (posSignSet (indicatorSign I.1))ᶜ ≤
          subsetRankSum deg (posSignSet (indicatorSign I.1)) := by dsimp at hqle; omega
      simp only [kappaToUnorderedAux]; rw [dite_eq_right_of_eq_false (eq_false hnot)]
      rw [unorderedOfSplit_of_le hsum _ _ _ hle']
      exact congrArg Sum.inr (unorderedPair_eq_of_eq (Subtype.ext (Prod.ext hn1 hn2))
        (Or.inl (posSignSet_indicatorSign I.1)))

@[simp]
theorem unitaryKappaEquivUnorderedQuotient_one {r n : ℕ} {deg : Fin r → ℕ}
    (hdeg : ∀ i, 1 ≤ deg i) (hsum : ∑ i, deg i = n) :
    unitaryKappaEquivUnorderedQuotient hdeg hsum 1 = Sum.inl () := by
  change kappaToUnorderedAux hdeg hsum 1 = Sum.inl (); simp [kappaToUnorderedAux]

@[simp]
theorem unitaryKappaEquivUnorderedQuotient_symm_inl {r n : ℕ} {deg : Fin r → ℕ}
    (hdeg : ∀ i, 1 ≤ deg i) (hsum : ∑ i, deg i = n) :
    (unitaryKappaEquivUnorderedQuotient hdeg hsum).symm (Sum.inl ()) = 1 := (rfl)

theorem unitaryKappaEquivUnorderedQuotient_symm_inr_mk {r n : ℕ} {deg : Fin r → ℕ}
    (hdeg : ∀ i, 1 ≤ deg i) (hsum : ∑ i, deg i = n)
    (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n)
    (I : EndoscopicPartitionOver deg q.1.1) :
    (unitaryKappaEquivUnorderedQuotient hdeg hsum).symm
        (Sum.inr ⟨q, Quotient.mk (outPartitionSetoid deg q) I⟩) =
      QuotientGroup.mk (fun i ↦ if i ∈ I.1 then (1 : ℤˣ) else -1) := by rfl

/-- Evaluation of a swap-complement symmetric endoscopic function
`Φ : ℕ → ℕ → Finset (Fin r) → M` on a sign vector `s : Fin r → ℤˣ`. -/
def signPartitionEval {r : ℕ} {M : Type*} (deg : Fin r → ℕ)
    (Φ : ℕ → ℕ → Finset (Fin r) → M) (s : Fin r → ℤˣ) : M :=
  Φ (subsetRankSum deg (posSignSet s)) (subsetRankSum deg (posSignSet s)ᶜ) (posSignSet s)

theorem signPartitionEval_def {r : ℕ} {M : Type*} (deg : Fin r → ℕ)
    (Φ : ℕ → ℕ → Finset (Fin r) → M) (s : Fin r → ℤˣ) :
    signPartitionEval deg Φ s =
      Φ (subsetRankSum deg (posSignSet s)) (subsetRankSum deg (posSignSet s)ᶜ) (posSignSet s) :=
  (rfl)

/-- Descent of a swap-complement symmetric endoscopic function
`Φ : ℕ → ℕ → Finset (Fin r) → M` to $\mathfrak{K}(T_0/F) = \mathrm{UnitaryKappaGroup}\,r$. -/
def kappaPartitionEval {r : ℕ} {M : Type*} (deg : Fin r → ℕ)
    (Φ : ℕ → ℕ → Finset (Fin r) → M) (hΦ : ∀ a b I, Φ a b I = Φ b a Iᶜ)
    (κ : UnitaryKappaGroup r) : M :=
  Quotient.liftOn κ (signPartitionEval deg Φ) fun s₁ s₂ h ↦ by
    rcases eq_or_eq_neg_of_leftRel h with rfl | rfl
    · rfl
    · simp only [signPartitionEval_def, posSignSet_neg, compl_compl]
      exact hΦ (subsetRankSum deg (posSignSet s₁)) (subsetRankSum deg (posSignSet s₁)ᶜ)
        (posSignSet s₁)

@[simp, grind =]
theorem kappaPartitionEval_mk {r : ℕ} {M : Type*} (deg : Fin r → ℕ)
    (Φ : ℕ → ℕ → Finset (Fin r) → M) (hΦ : ∀ a b I, Φ a b I = Φ b a Iᶜ) (s : Fin r → ℤˣ) :
    kappaPartitionEval deg Φ hΦ (QuotientGroup.mk s) = signPartitionEval deg Φ s := (rfl)

theorem kappaPartitionEval_one {r n : ℕ} {M : Type*} {deg : Fin r → ℕ}
    (hsum : ∑ i, deg i = n) (Φ : ℕ → ℕ → Finset (Fin r) → M)
    (hΦ : ∀ a b I, Φ a b I = Φ b a Iᶜ) :
    kappaPartitionEval deg Φ hΦ 1 = Φ n 0 Finset.univ := by
  change signPartitionEval deg Φ 1 = Φ n 0 Finset.univ
  simp [signPartitionEval_def, hsum]

private lemma sum_outPartitionQuotient_eq {r n : ℕ} {M : Type*} [AddCommMonoid M] [Module ℚ M]
    {deg : Fin r → ℕ} (hr : 1 ≤ r) (hsum : ∑ i, deg i = n)
    (q : ConjugateSelfDualBaseChange.UnorderedProperSplit n)
    (f : EndoscopicPartitionOver deg q.1.1 → M)
    (hf : ∀ (hq : q.1.1 = q.1.2) (I : EndoscopicPartitionOver deg q.1.1),
      f I = f (I.compl hsum hq)) :
    ∑ c : Quotient (outPartitionSetoid deg q),
        Quotient.liftOn c f (fun I I' h ↦ by
          rcases h with hI | ⟨hq, hIc⟩
          · rw [EndoscopicPartitionOver.ext hI]
          · rw [show I' = I.compl hsum hq from EndoscopicPartitionOver.ext hIc]; exact hf hq I) =
      (Nat.card (EndoscopicOutGroup q.1.1 q.1.2) : ℚ)⁻¹ •
        ∑ I : EndoscopicPartitionOver deg q.1.1, f I := by
  let g : Quotient (outPartitionSetoid deg q) → M := fun c ↦
    Quotient.liftOn c f (fun I I' h ↦ by
      rcases h with hI | ⟨hq, hIc⟩
      · rw [EndoscopicPartitionOver.ext hI]
      · rw [show I' = I.compl hsum hq from EndoscopicPartitionOver.ext hIc]; exact hf hq I)
  have hfib :
      ∑ I : EndoscopicPartitionOver deg q.1.1, f I =
        ∑ c : Quotient (outPartitionSetoid deg q),
          ∑ I ∈ Finset.univ.filter (fun I ↦ Quotient.mk (outPartitionSetoid deg q) I = c), f I :=
    (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (EndoscopicPartitionOver deg q.1.1)))
      (t := (Finset.univ : Finset (Quotient (outPartitionSetoid deg q))))
      (g := Quotient.mk (outPartitionSetoid deg q)) (fun _ _ ↦ Finset.mem_univ _) f).symm
  have hinner : ∀ c : Quotient (outPartitionSetoid deg q),
      ∑ I ∈ Finset.univ.filter (fun I ↦ Quotient.mk (outPartitionSetoid deg q) I = c), f I =
        Nat.card (EndoscopicOutGroup q.1.1 q.1.2) • g c := fun c ↦ by
    have hconst : ∀ I ∈ Finset.univ.filter
        (fun I ↦ Quotient.mk (outPartitionSetoid deg q) I = c), f I = g c := fun I hI ↦ by
      rw [← (Finset.mem_filter.mp hI).2]; rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card, natCard_fiber_outPartitionSetoid_eq_outGroup deg hr hsum q c]
  have hsum_eq :
      ∑ I : EndoscopicPartitionOver deg q.1.1, f I =
        (Nat.card (EndoscopicOutGroup q.1.1 q.1.2) : ℚ) •
          ∑ c : Quotient (outPartitionSetoid deg q), g c := by
    rw [hfib]; simp_rw [hinner, ← Finset.smul_sum, Nat.cast_smul_eq_nsmul]
  have hne0 : (Nat.card (EndoscopicOutGroup q.1.1 q.1.2) : ℚ) ≠ 0 := by
    rcases eq_or_lt_of_le q.2.2.1 with heq | hlt
    · rw [← heq, natCard_endoscopicOutGroup_eq_two q.2.1]; norm_num
    · have hq1 : 1 ≤ q.1.1 := by have := q.2.1; omega
      rw [natCard_endoscopicOutGroup_of_ne hq1 q.2.1 (Nat.ne_of_gt hlt)]; norm_num
  rw [hsum_eq, smul_smul, inv_mul_cancel₀ hne0, one_smul]

/-- **Elliptic endoscopic identity (Kottwitz Lemma 9.7)**: for any swap-complement symmetric
function `Φ : ℕ → ℕ → Finset (Fin r) → M`, the sum over nontrivial characters `κ ≠ 1` in
$\mathfrak{K}(T_0/F)$ equals the sum over unordered proper splits $q = (n_1, n_2)$ weighted by
$|\mathrm{Out}_{U(n)}(U(n_1) \times U(n_2))|^{-1}$. -/
theorem ellipticEndoscopicIdentity_sum {r n : ℕ} {M : Type*} [AddCommMonoid M] [Module ℚ M]
    {deg : Fin r → ℕ} (hr : 1 ≤ r) (hdeg : ∀ i, 1 ≤ deg i) (hsum : ∑ i, deg i = n)
    (Φ : ℕ → ℕ → Finset (Fin r) → M) (hΦ : ∀ a b I, Φ a b I = Φ b a Iᶜ) :
    ∑ κ ∈ (Finset.univ : Finset (UnitaryKappaGroup r)).erase 1,
        kappaPartitionEval deg Φ hΦ κ =
      ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
        (Nat.card (EndoscopicOutGroup q.1.1 q.1.2) : ℚ)⁻¹ •
          ∑ I : EndoscopicPartitionOver deg q.1.1, Φ q.1.1 q.1.2 I.1 := by
  let e := unitaryKappaEquivUnorderedQuotient hdeg hsum
  have hbij :
      ∑ κ ∈ (Finset.univ : Finset (UnitaryKappaGroup r)).erase 1,
          kappaPartitionEval deg Φ hΦ κ =
        ∑ x : Σ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
            Quotient (outPartitionSetoid deg q),
          kappaPartitionEval deg Φ hΦ (e.symm (Sum.inr x)) := by
    symm
    refine Finset.sum_bij (fun x _ ↦ e.symm (Sum.inr x))
      (fun x _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
        have h' := congrArg e h
        simp [e, unitaryKappaEquivUnorderedQuotient_one] at h', Finset.mem_univ _⟩)
      (fun _ _ _ _ hEq ↦ Sum.inr.inj (e.symm.injective hEq))
      (fun κ hκ ↦ by
        cases h : e κ with
        | inl u =>
          cases u
          exact absurd (e.injective
            (h.trans (unitaryKappaEquivUnorderedQuotient_one hdeg hsum).symm))
            (Finset.mem_erase.mp hκ).1
        | inr x => exact ⟨x, Finset.mem_univ _, by rw [← h, e.symm_apply_apply]⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hquot :
      ∑ c : Quotient (outPartitionSetoid deg q),
          kappaPartitionEval deg Φ hΦ (e.symm (Sum.inr ⟨q, c⟩)) =
        ∑ c : Quotient (outPartitionSetoid deg q),
          Quotient.liftOn c (fun I ↦ Φ q.1.1 q.1.2 I.1) (fun I I' h ↦ by
            rcases h with hI | ⟨hq, hIc⟩
            · rw [EndoscopicPartitionOver.ext hI]
            · rw [hIc, ← hq]; exact hΦ q.1.1 q.1.1 I.1) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    obtain ⟨I, rfl⟩ := Quotient.exists_rep c
    rw [unitaryKappaEquivUnorderedQuotient_symm_inr_mk, kappaPartitionEval_mk,
      signPartitionEval_def]
    have hpos : posSignSet (fun i ↦ if i ∈ I.1 then (1 : ℤˣ) else -1) = I.1 :=
      posSignSet_indicatorSign I.1
    have hadd := (subsetRankSum_add_compl deg I.1).trans hsum
    have hIc : subsetRankSum deg I.1ᶜ = q.1.2 := by have := I.2; have := q.2.2.2; omega
    rw [hpos, I.2, hIc]; rfl
  rw [hquot]
  exact sum_outPartitionQuotient_eq hr hsum q (fun I ↦ Φ q.1.1 q.1.2 I.1)
    fun hq I ↦ by rw [EndoscopicPartitionOver.compl_coe, ← hq]; exact hΦ q.1.1 q.1.1 I.1

/-- Full sum over all $\kappa \in \mathfrak{K}(T_0/F)$ separating the principal term
`Φ n 0 univ` ($\kappa = 1$) from the proper unordered endoscopic splits. -/
theorem ellipticEndoscopicIdentity_full_sum {r n : ℕ} {M : Type*} [AddCommMonoid M]
    [Module ℚ M] {deg : Fin r → ℕ} (hr : 1 ≤ r) (hdeg : ∀ i, 1 ≤ deg i)
    (hsum : ∑ i, deg i = n) (Φ : ℕ → ℕ → Finset (Fin r) → M)
    (hΦ : ∀ a b I, Φ a b I = Φ b a Iᶜ) :
    ∑ κ : UnitaryKappaGroup r, kappaPartitionEval deg Φ hΦ κ =
      Φ n 0 Finset.univ +
        ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
          (Nat.card (EndoscopicOutGroup q.1.1 q.1.2) : ℚ)⁻¹ •
            ∑ I : EndoscopicPartitionOver deg q.1.1, Φ q.1.1 q.1.2 I.1 := by
  rw [← Finset.add_sum_erase Finset.univ (kappaPartitionEval deg Φ hΦ) (Finset.mem_univ 1),
    kappaPartitionEval_one hsum Φ hΦ, ellipticEndoscopicIdentity_sum hr hdeg hsum Φ hΦ]

private lemma unitaryEndoscopicCoeff_mul_tamagawaRatio (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {n n₁ n₂ : ℕ} (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂)
    (hadd : n₁ + n₂ = n) :
    unitaryEndoscopicCoeff F E hdegEF ιE n₁ n₂ *
        (prodUnitaryTamagawa F E hdegEF ιE n₁ n₂ / unitaryTamagawa F E hdegEF ιE n) =
      (Nat.card (EndoscopicOutGroup n₁ n₂) : ℚ)⁻¹ := by
  have hn : 1 ≤ n := by omega
  rw [unitaryTamagawa_eq_two F E hdegEF ιE hn, prodUnitaryTamagawa_eq_four F E hdegEF ιE h₁ h₂]
  rcases eq_or_ne n₁ n₂ with rfl | hne
  · rw [unitaryEndoscopicCoeff_proper_eq F E hdegEF ιE h₁, natCard_endoscopicOutGroup_eq_two h₁]
    norm_num
  · rw [unitaryEndoscopicCoeff_proper_ne F E hdegEF ιE h₁ h₂ hne,
      natCard_endoscopicOutGroup_of_ne h₁ h₂ hne]; norm_num

/-- **Tamagawa-weighted cancellation corollary**: multiplying $\iota(U(n), U(n_1) \times U(n_2))$
by $\tau(U(n_1) \times U(n_2)) / \tau(U(n))$ cancels $\tau(U(n)) = 2$ and
$\tau(U(n_1) \times U(n_2)) = 4$ to leave $|\mathrm{Out}_{U(n)}(U(n_1) \times U(n_2))|^{-1}$. -/
theorem ellipticEndoscopicIdentity_tamagawa_cancel (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {r n : ℕ} {M : Type*} [AddCommMonoid M]
    [Module ℚ M] {deg : Fin r → ℕ} (hr : 1 ≤ r) (hdeg : ∀ i, 1 ≤ deg i)
    (hsum : ∑ i, deg i = n) (Φ : ℕ → ℕ → Finset (Fin r) → M)
    (hΦ : ∀ a b I, Φ a b I = Φ b a Iᶜ) :
    (∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
        (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 *
          (prodUnitaryTamagawa F E hdegEF ιE q.1.1 q.1.2 /
            unitaryTamagawa F E hdegEF ιE n)) •
          ∑ I : EndoscopicPartitionOver deg q.1.1, Φ q.1.1 q.1.2 I.1 =
      ∑ κ ∈ (Finset.univ : Finset (UnitaryKappaGroup r)).erase 1,
        kappaPartitionEval deg Φ hΦ κ) ∧
    (unitaryEndoscopicCoeff F E hdegEF ιE n 0 • Φ n 0 Finset.univ +
      ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
        (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 *
          (prodUnitaryTamagawa F E hdegEF ιE q.1.1 q.1.2 /
            unitaryTamagawa F E hdegEF ιE n)) •
          ∑ I : EndoscopicPartitionOver deg q.1.1, Φ q.1.1 q.1.2 I.1 =
      ∑ κ : UnitaryKappaGroup r, kappaPartitionEval deg Φ hΦ κ) := by
  have hn : 1 ≤ n := by
    have hle := Finset.single_le_sum (f := deg) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨0, hr⟩ : Fin r))
    exact le_trans (hdeg ⟨0, hr⟩) (hle.trans_eq hsum)
  have hproper :
      ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
          (unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 *
            (prodUnitaryTamagawa F E hdegEF ιE q.1.1 q.1.2 /
              unitaryTamagawa F E hdegEF ιE n)) •
            ∑ I : EndoscopicPartitionOver deg q.1.1, Φ q.1.1 q.1.2 I.1 =
        ∑ κ ∈ (Finset.univ : Finset (UnitaryKappaGroup r)).erase 1,
          kappaPartitionEval deg Φ hΦ κ := by
    rw [ellipticEndoscopicIdentity_sum hr hdeg hsum Φ hΦ]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq1 : 1 ≤ q.1.1 := by have := q.2.1; have := q.2.2.1; omega
    rw [unitaryEndoscopicCoeff_mul_tamagawaRatio F E hdegEF ιE hq1 q.2.1 q.2.2.2]
  refine ⟨hproper, ?_⟩
  rw [unitaryEndoscopicCoeff_principal F E hdegEF ιE hn, one_smul, hproper,
    ← kappaPartitionEval_one hsum Φ hΦ,
    Finset.add_sum_erase Finset.univ (kappaPartitionEval deg Φ hΦ) (Finset.mem_univ 1)]

/-- Stabilized $\iota(U(n), H)$-weighted proper endoscopic sum equals $\frac{1}{2}$ of the
nontrivial $\kappa$-sum, and matches the ordered $\frac{1}{4}$-weighted sum over
`ProperEndoscopicSplit n`. -/
theorem ellipticEndoscopicIdentity_unitaryEndoscopicCoeff (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (hdegEF : Module.finrank F E = 2)
    (ιE : E →ₐ[F] SeparableClosure F) {r n : ℕ} {M : Type*} [AddCommMonoid M]
    [Module ℚ M] {deg : Fin r → ℕ} (hr : 1 ≤ r) (hdeg : ∀ i, 1 ≤ deg i)
    (hsum : ∑ i, deg i = n) (Φ : ℕ → ℕ → Finset (Fin r) → M)
    (hΦ : ∀ a b I, Φ a b I = Φ b a Iᶜ) :
    (∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
        unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 •
          ∑ I : EndoscopicPartitionOver deg q.1.1, Φ q.1.1 q.1.2 I.1 =
      (1 / 2 : ℚ) •
        ∑ κ ∈ (Finset.univ : Finset (UnitaryKappaGroup r)).erase 1,
          kappaPartitionEval deg Φ hΦ κ) ∧
    (∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
        unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 •
          ∑ I : EndoscopicPartitionOver deg q.1.1, Φ q.1.1 q.1.2 I.1 =
      ∑ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
        (1 / 4 : ℚ) • ∑ I : EndoscopicPartitionOver deg p.1.1, Φ p.1.1 p.1.2 I.1) := by
  have hhalf :
      ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
          unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 •
            ∑ I : EndoscopicPartitionOver deg q.1.1, Φ q.1.1 q.1.2 I.1 =
        (1 / 2 : ℚ) •
          ∑ κ ∈ (Finset.univ : Finset (UnitaryKappaGroup r)).erase 1,
            kappaPartitionEval deg Φ hΦ κ := by
    rw [ellipticEndoscopicIdentity_sum hr hdeg hsum Φ hΦ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [smul_smul]; congr 1
    have hq1 : 1 ≤ q.1.1 := by have := q.2.1; have := q.2.2.1; omega
    rcases eq_or_lt_of_le q.2.2.1 with heq | hlt
    · rw [← heq, unitaryEndoscopicCoeff_proper_eq F E hdegEF ιE q.2.1,
        natCard_endoscopicOutGroup_eq_two q.2.1]; norm_num
    · rw [unitaryEndoscopicCoeff_proper_ne F E hdegEF ιE hq1 q.2.1 (Nat.ne_of_gt hlt),
        natCard_endoscopicOutGroup_of_ne hq1 q.2.1 (Nat.ne_of_gt hlt)]; norm_num
  refine ⟨hhalf, ?_⟩
  let G : ℕ → ℕ → M := fun a b ↦
    if h : 1 ≤ a ∧ 1 ≤ b ∧ a + b = n then ∑ I : EndoscopicPartitionOver deg a, Φ a b I.1 else 0
  have hG_pos : ∀ {a b : ℕ} (h : 1 ≤ a ∧ 1 ≤ b ∧ a + b = n),
      G a b = ∑ I : EndoscopicPartitionOver deg a, Φ a b I.1 :=
    fun h ↦ dite_eq_left_of_eq_true (eq_true h)
  have hG_sym : ∀ a b, G a b = G b a := fun a b ↦ by
    by_cases h : 1 ≤ a ∧ 1 ≤ b ∧ a + b = n
    · have h' : 1 ≤ b ∧ 1 ≤ a ∧ b + a = n := ⟨h.2.1, h.1, by omega⟩
      rw [hG_pos h, hG_pos h']
      let eI : EndoscopicPartitionOver deg a ≃ EndoscopicPartitionOver deg b :=
        { toFun := fun I ↦ ⟨I.1ᶜ, by
            have := (subsetRankSum_add_compl deg I.1).trans hsum; have := I.2; omega⟩
          invFun := fun J ↦ ⟨J.1ᶜ, by
            have := (subsetRankSum_add_compl deg J.1).trans hsum; have := J.2; omega⟩
          left_inv := fun _ ↦ by ext1; simp
          right_inv := fun _ ↦ by ext1; simp }
      rw [← Equiv.sum_comp eI.symm]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      change Φ a b J.1ᶜ = Φ b a J.1; rw [hΦ a b J.1ᶜ, compl_compl]
    · have h' : ¬ (1 ≤ b ∧ 1 ≤ a ∧ b + a = n) := fun hb ↦ h ⟨hb.2.1, hb.1, by omega⟩
      dsimp only [G]
      rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
  have hsym := ConjugateSelfDualBaseChange.sum_properEndoscopicSplit_eq_sum_unorderedProperSplit
    n G hG_sym
  have hL :
      ∑ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n,
          (1 / 4 : ℚ) • ∑ I : EndoscopicPartitionOver deg p.1.1, Φ p.1.1 p.1.2 I.1 =
        ∑ p : ConjugateSelfDualBaseChange.ProperEndoscopicSplit n, (1 / 4 : ℚ) • G p.1.1 p.1.2 :=
    Finset.sum_congr rfl fun p _ ↦ by rw [hG_pos p.2]
  have hR :
      ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
          ConjugateSelfDualBaseChange.unitaryEndoscopicCoeff n q.1.1 q.1.2 • G q.1.1 q.1.2 =
        ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
          unitaryEndoscopicCoeff F E hdegEF ιE q.1.1 q.1.2 •
            ∑ I : EndoscopicPartitionOver deg q.1.1, Φ q.1.1 q.1.2 I.1 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq1 : 1 ≤ q.1.1 := by have := q.2.1; have := q.2.2.1; omega
    rw [hG_pos ⟨hq1, q.2.1, q.2.2.2⟩]; congr 1
    rcases eq_or_lt_of_le q.2.2.1 with heq | hlt
    · rw [ConjugateSelfDualBaseChange.unitaryEndoscopicCoeff_eq q.2.2.2 q.2.1 heq.symm, ← heq,
        unitaryEndoscopicCoeff_proper_eq F E hdegEF ιE q.2.1]
    · rw [ConjugateSelfDualBaseChange.unitaryEndoscopicCoeff_lt q.2.2.2 q.2.1 hlt,
        unitaryEndoscopicCoeff_proper_ne F E hdegEF ιE hq1 q.2.1 (Nat.ne_of_gt hlt)]
  rw [hL, hsym, hR]

/-- Specialization of `ellipticEndoscopicIdentity_full_sum` to the constant function `1 : ℚ`,
yielding $1 + \sum_q |\mathrm{Out}_{U(n)}(H_q)|^{-1} |\mathcal{P}_{\deg}(q_1)| = 2^{r-1}$. -/
theorem ellipticEndoscopicIdentity_card_partition {r n : ℕ} {deg : Fin r → ℕ} (hr : 1 ≤ r)
    (hdeg : ∀ i, 1 ≤ deg i) (hsum : ∑ i, deg i = n) :
    (1 : ℚ) +
        ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit n,
          (Nat.card (EndoscopicOutGroup q.1.1 q.1.2) : ℚ)⁻¹ *
            (Fintype.card (EndoscopicPartitionOver deg q.1.1) : ℚ) =
      (2 : ℚ) ^ (r - 1) := by
  have h := (ellipticEndoscopicIdentity_full_sum hr hdeg hsum (fun _ _ _ ↦ (1 : ℚ))
    (fun _ _ _ ↦ rfl)).symm
  have hL : ∑ κ : UnitaryKappaGroup r, kappaPartitionEval deg (fun _ _ _ ↦ (1 : ℚ))
      (fun _ _ _ ↦ rfl) κ = (2 : ℚ) ^ (r - 1) := by
    have hconst : ∀ κ : UnitaryKappaGroup r,
        kappaPartitionEval deg (fun _ _ _ ↦ (1 : ℚ)) (fun _ _ _ ↦ rfl) κ = 1 := fun κ ↦ by
      obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective κ; rfl
    rw [Finset.sum_congr rfl fun κ _ ↦ hconst κ, Finset.sum_const, Finset.card_univ,
      fintypeCard_unitaryKappaGroup hr, nsmul_eq_mul, mul_one]
    push_cast; rfl
  rw [hL] at h
  simpa [smul_eq_mul] using h

end KottwitzLemma97

/-! ### 3. Free `Out_G(H)`-Action on Strongly Regular Matrices in `U(m) × U(m)` -/

section FreeOutAction

open Polynomial

/-- If `(g₁, g₂) : GL (Fin m) K × GL (Fin m) K` ($m \ge 1$) has coprime characteristic
polynomials, then `(g₂, g₁)` is not conjugate to `(g₁, g₂)` in `GL (Fin m) K × GL (Fin m) K`. -/
theorem disjointEigenvalues_not_conj {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    {g₁ g₂ : GL (Fin m) K}
    (hcop : IsCoprime (g₁ : Matrix (Fin m) (Fin m) K).charpoly
      (g₂ : Matrix (Fin m) (Fin m) K).charpoly) :
    ¬ IsConj (g₂, g₁) (g₁, g₂) := by
  intro hconj
  rw [isConj_iff] at hconj
  rcases hconj with ⟨⟨h₁, _⟩, hEq⟩
  have h1 : (h₁ : Matrix (Fin m) (Fin m) K) * (g₂ : Matrix (Fin m) (Fin m) K) *
      ((h₁⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      (g₁ : Matrix (Fin m) (Fin m) K) := by
    have hfst := congrArg
      (fun p : GL (Fin m) K × GL (Fin m) K ↦ (p.1 : Matrix (Fin m) (Fin m) K)) hEq
    simpa [Matrix.GeneralLinearGroup.coe_mul] using hfst
  have hchar : (g₁ : Matrix (Fin m) (Fin m) K).charpoly =
      (g₂ : Matrix (Fin m) (Fin m) K).charpoly := by
    rw [← h1, Matrix.charpoly_mul_comm, ← mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
  rw [hchar, isCoprime_self] at hcop
  have hdeg0 : (g₂ : Matrix (Fin m) (Fin m) K).charpoly.natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit hcop
  have hdegm : (g₂ : Matrix (Fin m) (Fin m) K).charpoly.natDegree = m := by
    simp [Matrix.charpoly_natDegree_eq_dim]
  omega

/-- Coprimality of characteristic polynomials for diagonal matrices with disjoint diagonal
entries over any field $K$. -/
theorem isCoprime_charpoly_diagonal_of_ne {K : Type*} [Field K] {m : ℕ}
    {a b : Fin m → K} (hab : ∀ i j, a i ≠ b j) :
    IsCoprime (Matrix.diagonal a).charpoly (Matrix.diagonal b).charpoly := by
  rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal]
  refine IsCoprime.prod_left fun i _ ↦ IsCoprime.prod_right fun j _ ↦ ?_
  have hne : b j - a i ≠ 0 := sub_ne_zero.mpr (hab i j).symm
  refine ⟨C (b j - a i)⁻¹, -C (b j - a i)⁻¹, ?_⟩
  calc
    C (b j - a i)⁻¹ * (X - C (a i)) + (-C (b j - a i)⁻¹) * (X - C (b j))
        = C (b j - a i)⁻¹ * C (b j - a i) := by rw [map_sub]; ring
    _ = C ((b j - a i)⁻¹ * (b j - a i)) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

-- Diagonal pairs `(TauCeti.diagGL a, TauCeti.diagGL b)` with disjoint eigenvalues

/-- Diagonal pairs `(diag(a), diag(b))` with disjoint eigenvalues `∀ i j, a i ≠ b j` are
never swap-conjugate in `GL (Fin m) K × GL (Fin m) K` when $m \ge 1$. -/
theorem diagonal_disjointEigenvalues_not_conj {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    {a b : Fin m → Kˣ} (hab : ∀ i j, (a i : K) ≠ b j) :
    ¬ IsConj (TauCeti.diagGL b, TauCeti.diagGL a) (TauCeti.diagGL a, TauCeti.diagGL b) :=
  disjointEigenvalues_not_conj hm
    (by simpa [TauCeti.diagGL_coe] using isCoprime_charpoly_diagonal_of_ne hab)

/-- Non-conjugacy in any unitary group product `BruhatTits.unitaryGroup σ₁ H₁ ×
BruhatTits.unitaryGroup σ₂ H₂` when characteristic polynomials are coprime. -/
theorem disjointEigenvalues_not_conj_unitaryGroup_prod {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    {σ₁ σ₂ : K →+* K} {H₁ H₂ : Matrix (Fin m) (Fin m) K} {g₁ g₂ : GL (Fin m) K}
    (hcop : IsCoprime (g₁ : Matrix (Fin m) (Fin m) K).charpoly
      (g₂ : Matrix (Fin m) (Fin m) K).charpoly) :
    ¬ ∃ h : BruhatTits.unitaryGroup σ₁ H₁ × BruhatTits.unitaryGroup σ₂ H₂,
      ((h.1 : GL (Fin m) K), (h.2 : GL (Fin m) K)) * (g₂, g₁) *
        ((h.1 : GL (Fin m) K), (h.2 : GL (Fin m) K))⁻¹ = (g₁, g₂) := by
  rintro ⟨⟨h₁, h₂⟩, hEq⟩
  exact disjointEigenvalues_not_conj hm hcop
    (isConj_iff.mpr ⟨((h₁ : GL (Fin m) K), (h₂ : GL (Fin m) K)), hEq⟩)

/-- Strongly regular pairs `(g₁, g₂) : BruhatTits.unitaryGroup σ H × BruhatTits.unitaryGroup σ H`
with coprime characteristic polynomials are never conjugate to `(g₂, g₁)` inside
`BruhatTits.unitaryGroup σ H × BruhatTits.unitaryGroup σ H`. -/
theorem disjointEigenvalues_not_conj_unitaryGroup {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    {σ : K →+* K} {H : Matrix (Fin m) (Fin m) K} {g₁ g₂ : BruhatTits.unitaryGroup σ H}
    (hcop : IsCoprime ((g₁ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).charpoly
      ((g₂ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).charpoly) :
    ¬ IsConj (g₂, g₁) (g₁, g₂) := by
  intro hconj; rw [isConj_iff] at hconj; rcases hconj with ⟨⟨h₁, h₂⟩, hEq⟩
  refine disjointEigenvalues_not_conj_unitaryGroup_prod hm hcop ⟨⟨h₁, h₂⟩, ?_⟩
  ext1
  · exact congrArg (fun p : BruhatTits.unitaryGroup σ H × BruhatTits.unitaryGroup σ H ↦
      (p.1 : GL (Fin m) K)) hEq
  · exact congrArg (fun p : BruhatTits.unitaryGroup σ H × BruhatTits.unitaryGroup σ H ↦
      (p.2 : GL (Fin m) K)) hEq

/-- Strong regularity (`IsCoprime` of characteristic polynomials) forbids **stable conjugacy**
over any field extension `φ : K →+* L` (`[Field L]`). -/
theorem disjointEigenvalues_not_stablyConj {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {m : ℕ} (hm : 1 ≤ m) {g₁ g₂ : GL (Fin m) K}
    (hcop : IsCoprime (g₁ : Matrix (Fin m) (Fin m) K).charpoly
      (g₂ : Matrix (Fin m) (Fin m) K).charpoly) :
    ¬ IsConj (Matrix.GeneralLinearGroup.map φ g₂, Matrix.GeneralLinearGroup.map φ g₁)
      (Matrix.GeneralLinearGroup.map φ g₁, Matrix.GeneralLinearGroup.map φ g₂) := by
  refine disjointEigenvalues_not_conj hm ?_
  rw [show (Matrix.GeneralLinearGroup.map φ g₁ : Matrix (Fin m) (Fin m) L).charpoly =
      (g₁ : Matrix (Fin m) (Fin m) K).charpoly.map φ from
    Matrix.charpoly_map (g₁ : Matrix (Fin m) (Fin m) K) φ]
  rw [show (Matrix.GeneralLinearGroup.map φ g₂ : Matrix (Fin m) (Fin m) L).charpoly =
      (g₂ : Matrix (Fin m) (Fin m) K).charpoly.map φ from
    Matrix.charpoly_map (g₂ : Matrix (Fin m) (Fin m) K) φ]
  exact hcop.map (Polynomial.mapRingHom φ)

private lemma eq_one_or_eq_of_card_two {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 2) {a : G} (ha : a ≠ 1) (x : G) : x = 1 ∨ x = a := by
  classical
  by_contra h
  push Not at h
  have h3 : ({1, a, x} : Finset G).card ≤ Fintype.card G := Finset.card_le_univ _
  have hc3 : ({1, a, x} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h.2.symm]
    simp [Ne.symm ha, Ne.symm h.1]
  omega

private noncomputable def mulEquivUnitsOfNatCardEqTwo {G : Type*} [Group G]
    (hcard : Nat.card G = 2) : G ≃* ℤˣ := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype G := Fintype.ofFinite G
  have hfcard : Fintype.card G = 2 := by simpa [Nat.card_eq_fintype_card] using hcard
  have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let a : G := Classical.choose (exists_ne (1 : G))
  have ha : a ≠ 1 := Classical.choose_spec (exists_ne (1 : G))
  have haa : a * a = 1 := by
    rcases eq_one_or_eq_of_card_two hfcard ha (a * a) with h1 | ha2
    · exact h1
    · exact absurd (mul_right_cancel (ha2.trans (one_mul a).symm)) ha
  refine
    { toFun := fun x ↦ if x = 1 then 1 else -1
      invFun := fun ε ↦ if ε = 1 then 1 else a
      left_inv := fun x ↦ by
        rcases eq_one_or_eq_of_card_two hfcard ha x with rfl | rfl <;> simp [ha]
      right_inv := fun ε ↦ by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [ha]
      map_mul' := fun x y ↦ by
        rcases eq_one_or_eq_of_card_two hfcard ha x with rfl | rfl <;>
          rcases eq_one_or_eq_of_card_two hfcard ha y with rfl | rfl <;> simp [ha, haa] }

/-- Canonical group isomorphism $\mathrm{Out}_{U(2m)}(U(m) \times U(m)) \simeq^* \{\pm 1\}$ for
every $m \ge 1$. -/
noncomputable def outGroupMulEquivUnits {m : ℕ} (hm : 1 ≤ m) :
    EndoscopicOutGroup m m ≃* ℤˣ :=
  mulEquivUnitsOfNatCardEqTwo (natCard_endoscopicOutGroup_eq_two hm)

theorem outGroupMulEquivUnits_eq_one_iff {m : ℕ} (hm : 1 ≤ m) (x : EndoscopicOutGroup m m) :
    outGroupMulEquivUnits hm x = 1 ↔ x = 1 := (outGroupMulEquivUnits hm).map_eq_one_iff

theorem outGroupMulEquivUnits_eq_neg_one_iff {m : ℕ} (hm : 1 ≤ m)
    (x : EndoscopicOutGroup m m) : outGroupMulEquivUnits hm x = -1 ↔ x ≠ 1 := by
  rcases Int.units_eq_one_or (outGroupMulEquivUnits hm x) with h1 | hm1
  · rw [h1, (outGroupMulEquivUnits_eq_one_iff hm x).mp h1]; simp
  · rw [hm1]; simp only [true_iff, ne_eq]
    intro hx; rw [hx, map_one] at hm1; norm_num at hm1

private def conjSwapPerm (A : Type*) [Group A] : Equiv.Perm (ConjClasses (A × A)) where
  toFun := ConjClasses.map MulEquiv.prodComm.toMonoidHom
  invFun := ConjClasses.map MulEquiv.prodComm.toMonoidHom
  left_inv c := by obtain ⟨⟨a, b⟩, rfl⟩ := ConjClasses.mk_surjective c; rfl
  right_inv c := by obtain ⟨⟨a, b⟩, rfl⟩ := ConjClasses.mk_surjective c; rfl

private lemma conjSwapPerm_sq (A : Type*) [Group A] :
    conjSwapPerm A * conjSwapPerm A = 1 := by
  ext c; obtain ⟨⟨a, b⟩, rfl⟩ := ConjClasses.mk_surjective c; rfl

private def unitsPermHom {α : Type*} (σ : Equiv.Perm α) (hσ : σ * σ = 1) :
    ℤˣ →* Equiv.Perm α where
  toFun ε := if ε = 1 then 1 else σ
  map_one' := by simp
  map_mul' ε₁ ε₂ := by
    rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or ε₂ with rfl | rfl <;> simp [hσ]

private lemma unitsPermHom_neg_one {α : Type*} (σ : Equiv.Perm α) (hσ : σ * σ = 1) :
    unitsPermHom σ hσ (-1) = σ := by
  have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
  change (if (-1 : ℤˣ) = 1 then 1 else σ) = σ
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne1

/-- Group homomorphism $\mathrm{Out}_{U(2m)}(U(m) \times U(m)) \to
\mathrm{Sym}(\mathrm{Conj}(A \times A))$ sending the nontrivial outer automorphism to factor
swap `[(a, b)] ↦ [(b, a)]` for $m \ge 1$ (and acting trivially when $m = 0$). -/
noncomputable def outConjPermHom (m : ℕ) (A : Type*) [Group A] :
    EndoscopicOutGroup m m →* Equiv.Perm (ConjClasses (A × A)) :=
  if hm : 1 ≤ m then
    (unitsPermHom (conjSwapPerm A) (conjSwapPerm_sq A)).comp
      (outGroupMulEquivUnits hm).toMonoidHom
  else 1

/-- Scoped `MulAction` of `EndoscopicOutGroup m m` on `ConjClasses (A × A)`, swapping the two
factors when $m \ge 1$ via `outConjPermHom`. -/
noncomputable scoped instance instMulActionEndoscopicOutGroupConjClasses (m : ℕ) (A : Type*)
    [Group A] : MulAction (EndoscopicOutGroup m m) (ConjClasses (A × A)) :=
  MulAction.compHom (ConjClasses (A × A)) (outConjPermHom m A)

theorem outGroup_smul_conjClasses_one {A : Type*} [Group A] {m : ℕ}
    (c : ConjClasses (A × A)) : (1 : EndoscopicOutGroup m m) • c = c :=
  one_smul (EndoscopicOutGroup m m) c

theorem outGroup_smul_conjClasses_of_ne_one {A : Type*} [Group A] {m : ℕ} (hm : 1 ≤ m)
    {w : EndoscopicOutGroup m m} (hw : w ≠ 1) (a b : A) :
    w • ConjClasses.mk (a, b) = ConjClasses.mk (b, a) := by
  change outConjPermHom m A w (ConjClasses.mk (a, b)) = ConjClasses.mk (b, a)
  rw [outConjPermHom, dite_eq_left_of_eq_true (eq_true hm), MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, (outGroupMulEquivUnits_eq_neg_one_iff hm w).mpr hw,
    unitsPermHom_neg_one]
  rfl

/-- Any nontrivial element of `EndoscopicOutGroup m m` moves the conjugacy class of a strongly
regular pair `(g₁, g₂) : BruhatTits.unitaryGroup σ H × BruhatTits.unitaryGroup σ H`. -/
theorem outGroup_smul_ne_of_ne_one_stronglyRegular {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    {σ : K →+* K} {H : Matrix (Fin m) (Fin m) K} {g₁ g₂ : BruhatTits.unitaryGroup σ H}
    (hcop : IsCoprime ((g₁ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).charpoly
      ((g₂ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).charpoly)
    {w : EndoscopicOutGroup m m} (hw : w ≠ 1) :
    w • ConjClasses.mk (g₁, g₂) ≠ ConjClasses.mk (g₁, g₂) := by
  rw [outGroup_smul_conjClasses_of_ne_one hm hw, ne_eq, ConjClasses.mk_eq_mk_iff_isConj]
  exact disjointEigenvalues_not_conj_unitaryGroup hm hcop

/-- **Free `Out_G(H)` action on strongly regular pairs**: `EndoscopicOutGroup m m` acts freely
on `ConjClasses.mk (g₁, g₂)` in `BruhatTits.unitaryGroup σ H` whenever `charpoly(g₁)` and
`charpoly(g₂)` are coprime. -/
theorem outGroup_free_on_stronglyRegular_unitaryGroup {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    {σ : K →+* K} {H : Matrix (Fin m) (Fin m) K} {g₁ g₂ : BruhatTits.unitaryGroup σ H}
    (hcop : IsCoprime ((g₁ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).charpoly
      ((g₂ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).charpoly) :
    ∀ x y : EndoscopicOutGroup m m,
      x • ConjClasses.mk (g₁, g₂) = y • ConjClasses.mk (g₁, g₂) → x = y := by
  intro x y hxy
  have hinv : (y⁻¹ * x) • ConjClasses.mk (g₁, g₂) = ConjClasses.mk (g₁, g₂) := by
    rw [mul_smul, hxy, inv_smul_smul]
  by_contra hne
  exact outGroup_smul_ne_of_ne_one_stronglyRegular hm hcop
    (fun h ↦ hne (eq_of_inv_mul_eq_one h).symm) hinv

theorem stabilizer_outGroup_stronglyRegular_unitaryGroup_eq_bot {K : Type*} [Field K] {m : ℕ}
    (hm : 1 ≤ m) {σ : K →+* K} {H : Matrix (Fin m) (Fin m) K}
    {g₁ g₂ : BruhatTits.unitaryGroup σ H}
    (hcop : IsCoprime ((g₁ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).charpoly
      ((g₂ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).charpoly) :
    MulAction.stabilizer (EndoscopicOutGroup m m) (ConjClasses.mk (g₁, g₂)) = ⊥ := by
  ext x; rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  exact ⟨fun hx ↦ outGroup_free_on_stronglyRegular_unitaryGroup hm hcop x 1
      (hx.trans (one_smul _ _).symm),
    fun hx ↦ hx ▸ one_smul _ _⟩

theorem natCard_orbit_outGroup_stronglyRegular_unitaryGroup {K : Type*} [Field K] {m : ℕ}
    (hm : 1 ≤ m) {σ : K →+* K} {H : Matrix (Fin m) (Fin m) K}
    {g₁ g₂ : BruhatTits.unitaryGroup σ H}
    (hcop : IsCoprime ((g₁ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).charpoly
      ((g₂ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).charpoly) :
    Nat.card (MulAction.orbit (EndoscopicOutGroup m m) (ConjClasses.mk (g₁, g₂))) = 2 := by
  have heq := MulAction.orbitEquivQuotientStabilizer (EndoscopicOutGroup m m)
    (ConjClasses.mk (g₁, g₂))
  rw [Nat.card_congr heq, stabilizer_outGroup_stronglyRegular_unitaryGroup_eq_bot hm hcop]
  exact (Nat.card_congr QuotientGroup.quotientBot.toEquiv).trans
    (natCard_endoscopicOutGroup_eq_two hm)

end FreeOutAction

/-! ### 4. Explicit `U(2)`, `U(3)`, `U(4)` Cardinality and Matrix Witnesses -/

section Witnesses

private lemma card_endoscopicPartitionOver_const {r : ℕ} (c k : ℕ) (hc : 1 ≤ c) :
    Fintype.card (EndoscopicPartitionOver (fun _ : Fin r ↦ c) (c * k)) = Nat.choose r k := by
  let e : EndoscopicPartitionOver (fun _ : Fin r ↦ c) (c * k) ≃
      (Finset.powersetCard k (Finset.univ : Finset (Fin r))) :=
    { toFun := fun I ↦ ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        have hI := I.2; simp only [subsetRankSum_def, Finset.sum_const, smul_eq_mul] at hI
        exact mul_left_cancel₀ (by omega : c ≠ 0) (by rw [mul_comm]; exact hI)⟩⟩
      invFun := fun I ↦ ⟨I.1, by
        have hI := (Finset.mem_powersetCard.mp I.2).2
        simp [subsetRankSum_def, Finset.sum_const, smul_eq_mul, hI, mul_comm]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma card_partition_of_deg_eq {r : ℕ} {deg : Fin r → ℕ} {c n₁ : ℕ} (k : ℕ)
    (hc : 1 ≤ c) (hdeg : deg = fun _ : Fin r ↦ c) (hn : n₁ = c * k) :
    Fintype.card (EndoscopicPartitionOver deg n₁) = Nat.choose r k := by
  subst hdeg hn; exact card_endoscopicPartitionOver_const c k hc

/-- Positive cardinality witness for $U(2)$ ($r = 2$, $\deg = ![1, 1]$):
$1 + \frac{2}{2} = 1 + 1 = 2^1$. -/
theorem ellipticEndoscopic_u2_card_witness :
    let deg : Fin 2 → ℕ := ![1, 1]
    (Nat.card (UnitaryKappaGroup 2) = 2 ^ 1) ∧
    (Fintype.card (EndoscopicPartitionOver deg 1) = 2) ∧
    ((1 : ℚ) + (Nat.card (EndoscopicOutGroup 1 1) : ℚ)⁻¹ *
      (Fintype.card (EndoscopicPartitionOver deg 1) : ℚ) = (2 : ℚ) ^ 1) ∧
    ((1 : ℚ) + ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit 2,
      (Nat.card (EndoscopicOutGroup q.1.1 q.1.2) : ℚ)⁻¹ *
        (Fintype.card (EndoscopicPartitionOver deg q.1.1) : ℚ) = (2 : ℚ) ^ 1) := by
  intro deg
  have hdeg_eq : deg = fun _ : Fin 2 ↦ 1 := funext fun i ↦ by fin_cases i <;> rfl
  have hc : Fintype.card (EndoscopicPartitionOver deg 1) = 2 :=
    (card_partition_of_deg_eq 1 (by norm_num) hdeg_eq (by norm_num)).trans (by decide)
  refine ⟨natCard_unitaryKappaGroup (by norm_num), hc, ?_,
    ellipticEndoscopicIdentity_card_partition (by norm_num)
      (fun i ↦ by fin_cases i <;> decide) (by decide)⟩
  rw [natCard_endoscopicOutGroup_eq_two (by norm_num), hc]; norm_num

/-- Positive cardinality witness for $U(3)$ ($r = 3$, $\deg = ![1, 1, 1]$):
$1 + \frac{3}{1} = 1 + 3 = 2^2$. -/
theorem ellipticEndoscopic_u3_card_witness :
    let deg : Fin 3 → ℕ := ![1, 1, 1]
    (Nat.card (UnitaryKappaGroup 3) = 2 ^ 2) ∧
    (Fintype.card (EndoscopicPartitionOver deg 2) = 3) ∧
    ((1 : ℚ) + (Nat.card (EndoscopicOutGroup 2 1) : ℚ)⁻¹ *
      (Fintype.card (EndoscopicPartitionOver deg 2) : ℚ) = (2 : ℚ) ^ 2) ∧
    ((1 : ℚ) + ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit 3,
      (Nat.card (EndoscopicOutGroup q.1.1 q.1.2) : ℚ)⁻¹ *
        (Fintype.card (EndoscopicPartitionOver deg q.1.1) : ℚ) = (2 : ℚ) ^ 2) := by
  intro deg
  have hdeg_eq : deg = fun _ : Fin 3 ↦ 1 := funext fun i ↦ by fin_cases i <;> rfl
  have hc : Fintype.card (EndoscopicPartitionOver deg 2) = 3 :=
    (card_partition_of_deg_eq 2 (by norm_num) hdeg_eq (by norm_num)).trans (by decide)
  refine ⟨natCard_unitaryKappaGroup (by norm_num), hc, ?_,
    ellipticEndoscopicIdentity_card_partition (by norm_num)
      (fun i ↦ by fin_cases i <;> decide) (by decide)⟩
  rw [natCard_endoscopicOutGroup_of_ne (by norm_num) (by norm_num) (by norm_num), hc]; norm_num

/-- Positive cardinality witness for split $U(4)$ ($r = 4$, $\deg = ![1, 1, 1, 1]$):
$1 + \frac{4}{1} + \frac{6}{2} = 1 + 4 + 3 = 2^3$. -/
theorem ellipticEndoscopic_u4_split_card_witness :
    let deg : Fin 4 → ℕ := ![1, 1, 1, 1]
    (Nat.card (UnitaryKappaGroup 4) = 2 ^ 3) ∧
    (Fintype.card (EndoscopicPartitionOver deg 3) = 4) ∧
    (Fintype.card (EndoscopicPartitionOver deg 2) = 6) ∧
    ((1 : ℚ) +
      (Nat.card (EndoscopicOutGroup 3 1) : ℚ)⁻¹ *
        (Fintype.card (EndoscopicPartitionOver deg 3) : ℚ) +
      (Nat.card (EndoscopicOutGroup 2 2) : ℚ)⁻¹ *
        (Fintype.card (EndoscopicPartitionOver deg 2) : ℚ) = (2 : ℚ) ^ 3) ∧
    ((1 : ℚ) + ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit 4,
      (Nat.card (EndoscopicOutGroup q.1.1 q.1.2) : ℚ)⁻¹ *
        (Fintype.card (EndoscopicPartitionOver deg q.1.1) : ℚ) = (2 : ℚ) ^ 3) := by
  intro deg
  have hdeg_eq : deg = fun _ : Fin 4 ↦ 1 := funext fun i ↦ by fin_cases i <;> rfl
  have hc3 : Fintype.card (EndoscopicPartitionOver deg 3) = 4 :=
    (card_partition_of_deg_eq 3 (by norm_num) hdeg_eq (by norm_num)).trans (by decide)
  have hc2 : Fintype.card (EndoscopicPartitionOver deg 2) = 6 :=
    (card_partition_of_deg_eq 2 (by norm_num) hdeg_eq (by norm_num)).trans (by decide)
  refine ⟨natCard_unitaryKappaGroup (by norm_num), hc3, hc2, ?_,
    ellipticEndoscopicIdentity_card_partition (by norm_num)
      (fun i ↦ by fin_cases i <;> decide) (by decide)⟩
  rw [natCard_endoscopicOutGroup_of_ne (by norm_num) (by norm_num) (by norm_num),
    natCard_endoscopicOutGroup_eq_two (by norm_num), hc3, hc2]; norm_num

/-- Positive cardinality witness for ramified $U(4)$ ($r = 2$, $\deg = ![2, 2]$):
$1 + 0 + \frac{2}{2} = 1 + 0 + 1 = 2^1$. -/
theorem ellipticEndoscopic_u4_ramified_card_witness :
    let deg : Fin 2 → ℕ := ![2, 2]
    (Nat.card (UnitaryKappaGroup 2) = 2 ^ 1) ∧
    (Fintype.card (EndoscopicPartitionOver deg 3) = 0) ∧
    (Fintype.card (EndoscopicPartitionOver deg 2) = 2) ∧
    ((1 : ℚ) +
      (Nat.card (EndoscopicOutGroup 3 1) : ℚ)⁻¹ *
        (Fintype.card (EndoscopicPartitionOver deg 3) : ℚ) +
      (Nat.card (EndoscopicOutGroup 2 2) : ℚ)⁻¹ *
        (Fintype.card (EndoscopicPartitionOver deg 2) : ℚ) = (2 : ℚ) ^ 1) ∧
    ((1 : ℚ) + ∑ q : ConjugateSelfDualBaseChange.UnorderedProperSplit 4,
      (Nat.card (EndoscopicOutGroup q.1.1 q.1.2) : ℚ)⁻¹ *
        (Fintype.card (EndoscopicPartitionOver deg q.1.1) : ℚ) = (2 : ℚ) ^ 1) := by
  intro deg
  have hdeg_eq : deg = fun _ : Fin 2 ↦ 2 := funext fun i ↦ by fin_cases i <;> rfl
  have hempty : IsEmpty (EndoscopicPartitionOver deg 3) := ⟨fun I ↦ by
    have hI : ∑ _ ∈ I.1, (2 : ℕ) = 3 := by simpa [subsetRankSum_def, hdeg_eq] using I.2
    simp only [Finset.sum_const, smul_eq_mul] at hI; omega⟩
  have hc3 : Fintype.card (EndoscopicPartitionOver deg 3) = 0 := Fintype.card_eq_zero
  have hc2 : Fintype.card (EndoscopicPartitionOver deg 2) = 2 :=
    (card_partition_of_deg_eq 1 (by norm_num) hdeg_eq (by norm_num)).trans (by decide)
  refine ⟨natCard_unitaryKappaGroup (by norm_num), hc3, hc2, ?_,
    ellipticEndoscopicIdentity_card_partition (by norm_num)
      (fun i ↦ by fin_cases i <;> decide) (by decide)⟩
  rw [natCard_endoscopicOutGroup_of_ne (by norm_num) (by norm_num) (by norm_num),
    natCard_endoscopicOutGroup_eq_two (by norm_num), hc3, hc2]; norm_num

private noncomputable def diagUnitaryTwo (d : Fin 2 → ℂˣ)
    (hd : ∀ i, star (d i : ℂ) * (d i : ℂ) = 1) :
    BruhatTits.unitaryGroup (starRingEnd ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨TauCeti.diagGL d, by
    rw [BruhatTits.mem_unitaryGroup_iff, TauCeti.diagGL_coe, Matrix.diagonal_map (map_zero _),
      Matrix.diagonal_transpose, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simpa [Function.comp_apply] using hd i
    · simp [hij]⟩

private noncomputable def swapMatrixTwo :
    BruhatTits.unitaryGroup (starRingEnd ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨⟨Matrix.of ![![(0 : ℂ), 1], ![1, 0]], Matrix.of ![![(0 : ℂ), 1], ![1, 0]], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩, by
    rw [BruhatTits.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Positive $2 \times 2$ unitary matrix witness over $\mathbb{C}$:
`diag(1, -1)` and `diag(i, -i)` lie in `BruhatTits.unitaryGroup (starRingEnd ℂ) 1`, have
coprime characteristic polynomials, are not conjugate to their factor swap in $U(2) \times U(2)$
or $\mathrm{GL}_2(\mathbb{C}) \times \mathrm{GL}_2(\mathbb{C})$, and have trivial stabilizer
(orbit size $2$) under `EndoscopicOutGroup 2 2`. -/
theorem twoByTwoUnitary_stronglyRegular_witness :
    let uI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    ∃ g₁ g₂ : BruhatTits.unitaryGroup (starRingEnd ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ),
      (g₁ : GL (Fin 2) ℂ) = TauCeti.diagGL ![(1 : ℂˣ), (-1 : ℂˣ)] ∧
      (g₂ : GL (Fin 2) ℂ) = TauCeti.diagGL ![uI, -uI] ∧
      IsCoprime ((g₁ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly
          ((g₂ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly ∧
      ¬ IsConj ((g₂ : GL (Fin 2) ℂ), (g₁ : GL (Fin 2) ℂ))
          ((g₁ : GL (Fin 2) ℂ), (g₂ : GL (Fin 2) ℂ)) ∧
      ¬ IsConj (g₂, g₁) (g₁, g₂) ∧
      MulAction.stabilizer (EndoscopicOutGroup 2 2) (ConjClasses.mk (g₁, g₂)) = ⊥ ∧
      Nat.card (MulAction.orbit (EndoscopicOutGroup 2 2) (ConjClasses.mk (g₁, g₂))) = 2 := by
  intro uI
  let g₁ := diagUnitaryTwo ![(1 : ℂˣ), (-1 : ℂˣ)] fun i ↦ by fin_cases i <;> simp
  let g₂ := diagUnitaryTwo ![uI, -uI] fun i ↦ by fin_cases i <;> simp [uI]
  have hab : ∀ i j : Fin 2,
      ((![(1 : ℂˣ), (-1 : ℂˣ)] i : ℂˣ) : ℂ) ≠ ((![uI, -uI] j : ℂˣ) : ℂ) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [uI, Complex.ext_iff]
  have hcop : IsCoprime ((g₁ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly
      ((g₂ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly := by
    simpa [g₁, g₂, diagUnitaryTwo, TauCeti.diagGL_coe] using isCoprime_charpoly_diagonal_of_ne hab
  exact ⟨g₁, g₂, rfl, rfl, hcop, disjointEigenvalues_not_conj (by norm_num) hcop,
    disjointEigenvalues_not_conj_unitaryGroup (by norm_num) hcop,
    stabilizer_outGroup_stronglyRegular_unitaryGroup_eq_bot (by norm_num) hcop,
    natCard_orbit_outGroup_stronglyRegular_unitaryGroup (by norm_num) hcop⟩

/-- Negative sharpness witness: when strong regularity fails, `EndoscopicOutGroup 2 2` need NOT
act freely:
1. Any scalar-diagonal pair `(diag(t, t), diag(t, t))` with unitary scalar $t$ (`star t * t = 1`)
   is literally swap-invariant, so every element of `EndoscopicOutGroup 2 2` fixes it.
2. Even for distinct matrices `diag(1, -1) ≠ diag(-1, 1)` in $U(2)$, equal eigenvalues cause
   `ConjClasses.mk (g₁, g₂)` to be fixed by every element of `EndoscopicOutGroup 2 2`. -/
theorem equalEigenvalue_swap_fixed_witness :
    (∀ t : ℂˣ, star (t : ℂ) * (t : ℂ) = 1 →
      ∃ gScalar : BruhatTits.unitaryGroup (starRingEnd ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ),
        (gScalar : GL (Fin 2) ℂ) = TauCeti.diagGL ![t, t] ∧
        ∀ w : EndoscopicOutGroup 2 2, w • ConjClasses.mk (gScalar, gScalar) =
          ConjClasses.mk (gScalar, gScalar)) ∧
    (∃ g₁ g₂ : BruhatTits.unitaryGroup (starRingEnd ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ),
      g₁ ≠ g₂ ∧
      ((g₁ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
        ((g₂ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly ∧
      IsConj (g₂, g₁) (g₁, g₂) ∧
      ∀ w : EndoscopicOutGroup 2 2,
        w • ConjClasses.mk (g₁, g₂) = ConjClasses.mk (g₁, g₂)) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    refine ⟨diagUnitaryTwo ![t, t] (fun i ↦ by fin_cases i <;> exact ht), rfl, fun w ↦ ?_⟩
    by_cases hw : w = 1
    · subst hw; exact one_smul _ _
    · rw [outGroup_smul_conjClasses_of_ne_one (by norm_num) hw]
  · let g₁ := diagUnitaryTwo ![(1 : ℂˣ), (-1 : ℂˣ)] fun i ↦ by fin_cases i <;> simp
    let g₂ := diagUnitaryTwo ![(-1 : ℂˣ), (1 : ℂˣ)] fun i ↦ by fin_cases i <;> simp
    have hconj : IsConj (g₂, g₁) (g₁, g₂) := by
      rw [isConj_iff]; refine ⟨(swapMatrixTwo, swapMatrixTwo), ?_⟩
      rw [Prod.ext_iff]; constructor <;>
      · apply Subtype.ext; apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [swapMatrixTwo, g₁, g₂, diagUnitaryTwo, TauCeti.diagGL_coe, Matrix.mul_apply,
            Matrix.vecMul_diagonal, Fin.sum_univ_two]
    refine ⟨g₁, g₂, ?_, ?_, hconj, fun w ↦ ?_⟩
    · intro h
      have h0 := congrArg (fun x : BruhatTits.unitaryGroup (starRingEnd ℂ) 1 ↦
        ((x : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
      norm_num [g₁, g₂, diagUnitaryTwo, TauCeti.diagGL_coe] at h0
    · simp only [g₁, g₂, diagUnitaryTwo, TauCeti.diagGL_coe, Matrix.charpoly_diagonal,
        Fin.prod_univ_two]
      norm_num [mul_comm]
    · by_cases hw : w = 1
      · subst hw; exact one_smul _ _
      · rw [outGroup_smul_conjClasses_of_ne_one (by norm_num) hw, ConjClasses.mk_eq_mk_iff_isConj]
        exact hconj

end Witnesses

end AutomorphicForm
