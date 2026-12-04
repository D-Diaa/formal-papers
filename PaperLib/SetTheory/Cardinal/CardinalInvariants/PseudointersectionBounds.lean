/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.Character.Uniform
public import PaperLib.Topology.SelectionPrinciples.BaireCardinals
public import PaperLib.SetTheory.Cardinal.CardinalInvariants.Basic

import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# van Douwen's Inequality $\mathfrak{p} \le \mathfrak{b}$ and Dominating Number Equivalences

This module connects the filter-character invariants on $\mathbb{N}$
(`PaperLib.Cardinal.pseudointersectionNumber`, `PaperLib.Cardinal.ultrafilterNumber`) with the
Baire-space cardinal invariants (`_root_.Cardinal.boundingNumber`,
`_root_.Cardinal.dominatingNumber`, `PaperLib.Cardinal.Baire.dominatingNumber`,
`PaperLib.Cardinal.Baire.compactPartitionNumber`) under standard Lean axioms:

1. **Equivalence of dominating-number definitions**: proves
   `_root_.Cardinal.dominatingNumber = PaperLib.Cardinal.Baire.dominatingNumber`, establishes that
   any eventually dominating family $\mathcal{D} \subseteq (\mathbb{N} \to \mathbb{N})$ induces an
   everywhere dominating family $\mathcal{D}' = \{f + k \mid f \in \mathcal{D},\, k \in
   \mathbb{N}\}$ of cardinality at most $\#\mathcal{D}$, and characterizes
   `PaperLib.Cardinal.Baire.dominatingNumber` as the least cardinality of an everywhere dominating
   family (`∀ g, ∃ f ∈ D, ∀ n, g n ≤ f n`).
2. **Equivalence invariance of $\mathfrak{p}$**: characterizes
   `PaperLib.Cardinal.pseudointersectionNumber` on arbitrary countably infinite carriers
   $\alpha \simeq \mathbb{N}$ via strong finite intersection families without infinite
   pseudointersections.
3. **van Douwen's inequality $\mathfrak{p} \le \mathfrak{b}$**: proves
   `PaperLib.Cardinal.pseudointersectionNumber ≤ _root_.Cardinal.boundingNumber` by passing to
   monotone envelopes $f^+(n) = \max_{k \le n} f(k)$ of an unbounded family of size $\mathfrak{b}$
   and constructing an SFIP family on $\mathbb{N} \times \mathbb{N}$ without an infinite
   pseudointersection, yielding the full ZFC chain
   $\aleph_1 \le \mathfrak{p} \le \mathfrak{b} \le \mathfrak{d} = \mathfrak{d}_{\mathrm{Baire}}
   \le \mathfrak{a}_T \le \mathfrak{c}$, together with $\aleph_1 \le \mathfrak{u}$, CH collapses,
   MA consequences, and concrete witnesses.

## Main results

- `PaperLib.Cardinal.dominatingNumber_eq_baire`,
  `PaperLib.Cardinal.exists_forall_le_seq_card_le_of_isDominatingSeq`,
  `PaperLib.Cardinal.exists_forall_le_seq_card_eq_dominatingNumber`,
  `PaperLib.Cardinal.Baire.dominatingNumber_eq_sInf_forall_le`: equivalence of eventual, strict,
  and everywhere-dominating characterizations of $\mathfrak{d}$.
- `PaperLib.Cardinal.pseudointersectionNumber_le_of_equiv`,
  `PaperLib.Cardinal.pseudointersectionNumber_eq_sInf_of_equiv`: transport and invariance of
  $\mathfrak{p}$ along equivalences $\alpha \simeq \mathbb{N}$.
- `PaperLib.Cardinal.pseudointersectionNumber_le_boundingNumber`,
  `PaperLib.Cardinal.pseudointersectionNumber_le_dominatingNumber`,
  `PaperLib.Cardinal.pseudointersectionNumber_le_baire_dominatingNumber`,
  `PaperLib.Cardinal.pseudointersectionNumber_le_compactPartitionNumber`,
  `PaperLib.Cardinal.aleph_one_le_ultrafilterNumber`: van Douwen's inequality $\mathfrak{p} \le
  \mathfrak{b}$ and downstream ZFC bounds.
- `PaperLib.Cardinal.ContinuumHypothesis.pseudointersectionNumber_eq_aleph_one`,
  `PaperLib.Cardinal.ContinuumHypothesis.ultrafilterNumber_eq_aleph_one`,
  `PaperLib.Cardinal.ContinuumHypothesis.baire_dominatingNumber_eq_aleph_one`,
  `PaperLib.Cardinal.ContinuumHypothesis.compactPartitionNumber_eq_aleph_one`,
  `PaperLib.Cardinal.MartinsAxiom.lt_baire_dominatingNumber`,
  `PaperLib.Cardinal.MartinsAxiomFull.baire_dominatingNumber_eq_continuum`: CH and MA consequences.
- `PaperLib.Cardinal.hasStrongFiniteIntersection_cofinite_nat`,
  `PaperLib.Cardinal.exists_pseudointersection_cofinite`,
  `PaperLib.Cardinal.not_isDominatingSeq_range_const`,
  `PaperLib.Cardinal.not_forall_le_range_const`,
  `PaperLib.Cardinal.not_isPseudointersection_univ_even`: positive and negative witnesses on
  $\mathbb{N}$.

## References

- T. Bartoszyński and H. Judah, *Set Theory: On the Structure of the Real Line*, A K Peters, 1995,
  DOI `10.1201/9781439863466`, ISBN `1-56881-044-X`.
- K. Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland, 1980,
  ISBN `978-0-444-85401-8`.
- E. K. van Douwen, *The Integers and Topology*, in *Handbook of Set-Theoretic Topology*,
  North-Holland, 1984, DOI `10.1016/b978-0-444-86580-9.50006-9`.
- A. Blass, *Combinatorial Cardinal Characteristics of the Continuum*, in *Handbook of Set Theory*,
  Springer, 2010, DOI `10.1007/978-1-4020-5764-9_7`.
-/

public section

open Filter _root_.Set
open scoped Cardinal

universe u v

namespace PaperLib.Cardinal

open _root_.Cardinal

/-! ### Equivalence of Dominating-Number Definitions -/

section DominatingEquivalences

private lemma dominatingSeqCards_eq_baireSet :
    dominatingSeqCards =
      {κ : _root_.Cardinal.{0} |
        ∃ 𝒟 : _root_.Set (ℕ → ℕ), #𝒟 = κ ∧ ∀ g : ℕ → ℕ, ∃ f ∈ 𝒟, g ≤ᶠ[Filter.atTop] f} := by
  ext κ
  simp only [mem_dominatingSeqCards_iff, mem_ofPred_eq, Topology.isDominatingSeq_iff_le]
  exact ⟨fun ⟨D, hD, hcard⟩ ↦ ⟨D, hcard, hD⟩, fun ⟨D, hcard, hD⟩ ↦ ⟨D, hD, hcard⟩⟩

/-- Equality of the two dominating-number definitions in `PaperLib`:
`_root_.Cardinal.dominatingNumber = PaperLib.Cardinal.Baire.dominatingNumber`. -/
theorem dominatingNumber_eq_baire : dominatingNumber = Baire.dominatingNumber := by
  rw [dominatingNumber_def, Baire.dominatingNumber_def, dominatingSeqCards_eq_baireSet]

/-- Passing from an eventually dominating family `D ⊆ (ℕ → ℕ)` to its additive integer-shift
closure `{fun n ↦ f n + k | f ∈ D, k : ℕ}` produces an everywhere dominating family of
cardinality at most `#D`. -/
theorem exists_forall_le_seq_card_le_of_isDominatingSeq {D : _root_.Set (ℕ → ℕ)}
    (hD : Topology.IsDominatingSeq D) :
    ∃ D' : _root_.Set (ℕ → ℕ), (∀ g : ℕ → ℕ, ∃ f ∈ D', ∀ n : ℕ, g n ≤ f n) ∧ #D' ≤ #D := by
  have hD_ge : ℵ₀ ≤ #D :=
    (aleph0_lt_boundingNumber.trans_le boundingNumber_le_dominatingNumber).le.trans
      (dominatingNumber_le_of_isDominatingSeq hD)
  let shift : ↥D × ℕ → (ℕ → ℕ) := fun p n ↦ p.1.1 n + p.2
  let D' : _root_.Set (ℕ → ℕ) := _root_.Set.range shift
  refine ⟨D', fun g ↦ ?_, ?_⟩
  · obtain ⟨f, hfD, hfg⟩ := Topology.isDominatingSeq_iff_le.mp hD g
    obtain ⟨N, hN⟩ := eventually_atTop.mp hfg
    let k : ℕ := (Finset.range N).sup g
    refine ⟨shift (⟨f, hfD⟩, k), _root_.Set.mem_range_self _, fun n ↦ ?_⟩
    dsimp only [shift]
    by_cases hn : n < N
    · exact (Finset.le_sup (f := g) (Finset.mem_range.mpr hn)).trans (Nat.le_add_left k (f n))
    · exact (hN n (not_lt.mp hn)).trans (Nat.le_add_right (f n) k)
  · calc
      #D' ≤ #(↥D × ℕ) := _root_.Cardinal.mk_range_le
      _ = #D * ℵ₀ := by simp [_root_.Cardinal.mk_prod]
      _ = #D := _root_.Cardinal.mul_eq_left hD_ge hD_ge _root_.Cardinal.aleph0_ne_zero

/-- Existence of an everywhere dominating family `D ⊆ (ℕ → ℕ)` attaining exact cardinality
`#D = _root_.Cardinal.dominatingNumber`. -/
theorem exists_forall_le_seq_card_eq_dominatingNumber :
    ∃ D : _root_.Set (ℕ → ℕ),
      #D = dominatingNumber ∧ ∀ g : ℕ → ℕ, ∃ f ∈ D, ∀ n : ℕ, g n ≤ f n := by
  obtain ⟨D₀, hD₀, hcard₀⟩ := exists_isDominatingSeq_card_eq_dominatingNumber
  obtain ⟨D, hD_all, hD_le⟩ := exists_forall_le_seq_card_le_of_isDominatingSeq hD₀
  have hdom : Topology.IsDominatingSeq D :=
    Topology.isDominatingSeq_iff_le.mpr fun g ↦
      let ⟨f, hf, hfg⟩ := hD_all g
      ⟨f, hf, Eventually.of_forall hfg⟩
  exact ⟨D, le_antisymm (hD_le.trans_eq hcard₀) (dominatingNumber_le_of_isDominatingSeq hdom),
    hD_all⟩

/-- Everywhere-dominating (`∀ n, g n ≤ f n`) and eventually-dominating (`g ≤ᶠ[Filter.atTop] f`)
families in `ℕ → ℕ` define the exact same cardinal
`PaperLib.Cardinal.Baire.dominatingNumber`. -/
theorem Baire.dominatingNumber_eq_sInf_forall_le :
    Baire.dominatingNumber =
      sInf {κ : _root_.Cardinal.{0} |
        ∃ D : _root_.Set (ℕ → ℕ), #D = κ ∧ ∀ g : ℕ → ℕ, ∃ f ∈ D, ∀ n : ℕ, g n ≤ f n} := by
  let S : _root_.Set _root_.Cardinal.{0} :=
    {κ : _root_.Cardinal.{0} |
      ∃ D : _root_.Set (ℕ → ℕ), #D = κ ∧ ∀ g : ℕ → ℕ, ∃ f ∈ D, ∀ n : ℕ, g n ≤ f n}
  have hSne : S.Nonempty :=
    ⟨#(_root_.Set.univ : _root_.Set (ℕ → ℕ)), _root_.Set.univ, rfl,
      fun g ↦ ⟨g, _root_.Set.mem_univ g, fun _ ↦ le_rfl⟩⟩
  refine le_antisymm (le_csInf hSne ?_) ?_
  · rintro _ ⟨D, rfl, hD⟩
    exact Baire.dominatingNumber_le_of_dominating fun g ↦
      let ⟨f, hf, hfg⟩ := hD g
      ⟨f, hf, Eventually.of_forall hfg⟩
  · obtain ⟨D, hcard, hD⟩ := exists_forall_le_seq_card_eq_dominatingNumber
    rw [← dominatingNumber_eq_baire]
    exact (csInf_le (OrderBot.bddBelow S) ⟨D, hcard, hD⟩)

end DominatingEquivalences

/-! ### Equivalence Invariance of SFIP and $\mathfrak{p}$ -/

section EquivInvariance

private lemma sfip_image_equiv_iff {β : Type u} {γ : Type v} (e : β ≃ γ)
    (ℱ : _root_.Set (_root_.Set β)) :
    (∀ S : Finset (_root_.Set γ),
        (S : _root_.Set (_root_.Set γ)) ⊆ (_root_.Set.image e) '' ℱ → (⋂ B ∈ S, B).Infinite) ↔
      (∀ S : Finset (_root_.Set β),
        (S : _root_.Set (_root_.Set β)) ⊆ ℱ → (⋂ A ∈ S, A).Infinite) := by
  classical
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · let S' : Finset (_root_.Set γ) := S.image (_root_.Set.image e)
    have hS'_sub : (S' : _root_.Set (_root_.Set γ)) ⊆ (_root_.Set.image e) '' ℱ := by
      intro B hB
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨A, hAS, rfl⟩
      exact ⟨A, hS hAS, rfl⟩
    have hinter : (⋂ B ∈ S', B) = e '' (⋂ A ∈ S, A) := by
      ext y
      simp only [S', mem_iInter, Finset.mem_image, mem_image, forall_exists_index, and_imp]
      refine ⟨fun hy ↦ ⟨e.symm y, fun A hAS ↦ ?_, e.apply_symm_apply y⟩, ?_⟩
      · obtain ⟨x, hxA, hxe⟩ := hy (e '' A) A hAS rfl
        have : x = e.symm y := by rw [← hxe, e.symm_apply_apply]
        exact this ▸ hxA
      · rintro ⟨x, hx, rfl⟩ B A hAS rfl
        exact ⟨x, hx A hAS, rfl⟩
    have hinf : (e '' (⋂ A ∈ S, A)).Infinite := hinter ▸ h S' hS'_sub
    exact hinf.of_image e
  · let S₀ : Finset (_root_.Set β) := S.image (_root_.Set.image e.symm)
    have hS₀_sub : (S₀ : _root_.Set (_root_.Set β)) ⊆ ℱ := by
      intro A hA
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨B, hBS, rfl⟩
      rcases hS hBS with ⟨A₀, hA₀, rfl⟩
      have hEq : e.symm '' (e '' A₀) = A₀ := by
        ext x
        simp
      rw [hEq]
      exact hA₀
    have hinter : (⋂ B ∈ S, B) = e '' (⋂ A ∈ S₀, A) := by
      ext y
      simp only [S₀, mem_iInter, Finset.mem_image, mem_image]
      refine ⟨fun hy ↦ ⟨e.symm y, fun A hA ↦ ?_, e.apply_symm_apply y⟩, ?_⟩
      · rcases hA with ⟨B, hBS, rfl⟩
        exact ⟨y, hy B hBS, rfl⟩
      · rintro ⟨x, hx, rfl⟩ B hBS
        have hx' := hx (e.symm '' B) ⟨B, hBS, rfl⟩
        rcases hx' with ⟨y, hyB, hyx⟩
        have hxy : e x = y := by rw [← hyx, e.apply_symm_apply]
        exact hxy ▸ hyB
    rw [hinter]
    exact (h S₀ hS₀_sub).image e.injective.injOn

private lemma exists_pseudointersection_image_equiv_iff {β : Type u} {γ : Type v} (e : β ≃ γ)
    (ℱ : _root_.Set (_root_.Set β)) :
    (∃ Q : _root_.Set γ, Q.Infinite ∧ ∀ B ∈ (_root_.Set.image e) '' ℱ, (Q \ B).Finite) ↔
      (∃ P : _root_.Set β, P.Infinite ∧ ∀ A ∈ ℱ, (P \ A).Finite) := by
  refine ⟨fun ⟨Q, hQ_inf, hQ_pi⟩ ↦ ⟨e.symm '' Q, hQ_inf.image e.symm.injective.injOn, ?_⟩,
    fun ⟨P, hP_inf, hP_pi⟩ ↦ ⟨e '' P, hP_inf.image e.injective.injOn, ?_⟩⟩
  · intro A hA
    have hdiff : (e.symm '' Q) \ A = e.symm '' (Q \ (e '' A)) := by
      ext x
      simp only [_root_.Set.mem_sdiff, mem_image]
      refine ⟨fun ⟨⟨y, hyQ, hyx⟩, hxA⟩ ↦ ⟨y, ⟨hyQ, fun hy ↦ ?_⟩, hyx⟩, ?_⟩
      · rcases hy with ⟨x', hx'A, hx'y⟩
        have hx' : x' = x := by rw [← hyx, ← hx'y, e.symm_apply_apply]
        exact hxA (hx' ▸ hx'A)
      · rintro ⟨y, ⟨hyQ, hy⟩, rfl⟩
        exact ⟨⟨y, hyQ, rfl⟩, fun hmem ↦ hy ⟨e.symm y, hmem, e.apply_symm_apply y⟩⟩
    rw [hdiff]
    exact (hQ_pi (e '' A) ⟨A, hA, rfl⟩).image e.symm
  · rintro _ ⟨A, hA, rfl⟩
    rw [← _root_.Set.image_sdiff e.injective]
    exact (hP_pi A hA).image e

/-- Upper bound on `PaperLib.Cardinal.pseudointersectionNumber` from any SFIP family on a
countably infinite type `α ≃ ℕ` that admits no infinite pseudointersection. -/
theorem pseudointersectionNumber_le_of_equiv {α : Type u} (e : α ≃ ℕ)
    {ℱ : _root_.Set (_root_.Set α)}
    (hsfip : ∀ S : Finset (_root_.Set α),
      (S : _root_.Set (_root_.Set α)) ⊆ ℱ → (⋂ A ∈ S, A).Infinite)
    (hno : ¬ ∃ P : _root_.Set α, P.Infinite ∧ ∀ A ∈ ℱ, (P \ A).Finite) :
    _root_.Cardinal.lift.{u, 0} PaperLib.Cardinal.pseudointersectionNumber ≤ #ℱ := by
  let ℱ' : _root_.Set (_root_.Set ℕ) := (_root_.Set.image e) '' ℱ
  have hsfip' : PaperLib.Set.HasStrongFiniteIntersection ℱ' := by
    rw [PaperLib.Set.hasStrongFiniteIntersection_iff]
    exact (sfip_image_equiv_iff e ℱ).mpr hsfip
  have hno' : ¬ ∃ Q : _root_.Set ℕ, Q.Infinite ∧ PaperLib.Set.IsPseudointersection Q ℱ' := by
    simpa [PaperLib.Set.isPseudointersection_iff, ℱ'] using
      fun h ↦ hno ((exists_pseudointersection_image_equiv_iff e ℱ).mp h)
  have hle : PaperLib.Cardinal.pseudointersectionNumber ≤ #ℱ' :=
    csInf_le PaperLib.Cardinal.bddBelow_pseudointersectionNumber_set ⟨ℱ', ⟨hsfip', hno'⟩, rfl⟩
  have hmk : _root_.Cardinal.lift.{u, 0} #ℱ' ≤ #ℱ := by
    simpa only [_root_.Cardinal.lift_uzero] using
      (_root_.Cardinal.mk_image_le_lift (f := _root_.Set.image e) (s := ℱ))
  exact (_root_.Cardinal.lift_le.mpr hle).trans hmk

/-- Characterization of `PaperLib.Cardinal.pseudointersectionNumber` on any type `α` equipped with
an equivalence `e : α ≃ ℕ`. -/
theorem pseudointersectionNumber_eq_sInf_of_equiv {α : Type u} (e : α ≃ ℕ) :
    _root_.Cardinal.lift.{u, 0} PaperLib.Cardinal.pseudointersectionNumber =
      sInf {#ℱ | (ℱ : _root_.Set (_root_.Set α))
        (_ : (∀ S : Finset (_root_.Set α),
            (S : _root_.Set (_root_.Set α)) ⊆ ℱ → (⋂ A ∈ S, A).Infinite) ∧
          ¬ ∃ P : _root_.Set α, P.Infinite ∧ ∀ A ∈ ℱ, (P \ A).Finite)} := by
  let S : _root_.Set _root_.Cardinal.{u} :=
    {#ℱ | (ℱ : _root_.Set (_root_.Set α))
      (_ : (∀ S : Finset (_root_.Set α),
          (S : _root_.Set (_root_.Set α)) ⊆ ℱ → (⋂ A ∈ S, A).Infinite) ∧
        ¬ ∃ P : _root_.Set α, P.Infinite ∧ ∀ A ∈ ℱ, (P \ A).Finite)}
  obtain ⟨ℱ₀, ⟨hsfip₀, hno₀⟩, hcard₀⟩ :=
    csInf_mem PaperLib.Cardinal.nonempty_pseudointersectionNumber_set
  let ℱ : _root_.Set (_root_.Set α) := (_root_.Set.image e.symm) '' ℱ₀
  have hsfip :
      ∀ T : Finset (_root_.Set α), (T : _root_.Set (_root_.Set α)) ⊆ ℱ → (⋂ A ∈ T, A).Infinite :=
    (sfip_image_equiv_iff e.symm ℱ₀).mpr (PaperLib.Set.hasStrongFiniteIntersection_iff.mp hsfip₀)
  have hno : ¬ ∃ P : _root_.Set α, P.Infinite ∧ ∀ A ∈ ℱ, (P \ A).Finite := by
    intro h
    exact hno₀ (by simpa [PaperLib.Set.isPseudointersection_iff] using
      (exists_pseudointersection_image_equiv_iff e.symm ℱ₀).mp h)
  have hcard : #ℱ = _root_.Cardinal.lift.{u, 0} PaperLib.Cardinal.pseudointersectionNumber := by
    have hinj : Function.Injective (_root_.Set.image e.symm) :=
      _root_.Set.image_injective.mpr e.symm.injective
    simpa only [_root_.Cardinal.lift_uzero,
      ← PaperLib.Cardinal.pseudointersectionNumber_def, hcard₀]
      using _root_.Cardinal.mk_image_eq_lift (_root_.Set.image e.symm) ℱ₀ hinj
  have hSne : S.Nonempty := ⟨#ℱ, ℱ, ⟨hsfip, hno⟩, rfl⟩
  refine le_antisymm (le_csInf hSne ?_) ?_
  · rintro _ ⟨ℱ₁, ⟨hsfip₁, hno₁⟩, rfl⟩
    exact pseudointersectionNumber_le_of_equiv e hsfip₁ hno₁
  · exact (csInf_le (OrderBot.bddBelow S) ⟨ℱ, ⟨hsfip, hno⟩, rfl⟩).trans_eq hcard

end EquivInvariance

/-! ### van Douwen's Inequality $\mathfrak{p} \le \mathfrak{b}$ and ZFC Consequences -/

section VanDouwenInequality

private def monoEnvelope (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup f

private lemma monotone_monoEnvelope (f : ℕ → ℕ) : Monotone (monoEnvelope f) :=
  fun _ _ hmn ↦ Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hmn))

private lemma le_monoEnvelope (f : ℕ → ℕ) (n : ℕ) : f n ≤ monoEnvelope f n :=
  Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_self n))

/-- **van Douwen's Inequality ($\mathfrak{p} \le \mathfrak{b}$)**: every family with the strong
finite intersection property of minimal size without an infinite pseudointersection is bounded above
by the bounding number. -/
theorem pseudointersectionNumber_le_boundingNumber :
    PaperLib.Cardinal.pseudointersectionNumber ≤ boundingNumber := by
  classical
  obtain ⟨B, hB_unb, hB_card⟩ := exists_not_isEventuallyBoundedSeq_card_eq_boundingNumber
  let upper : (ℕ → ℕ) → _root_.Set (ℕ × ℕ) := fun f ↦ {p | monoEnvelope f p.1 ≤ p.2}
  let tail : ℕ → _root_.Set (ℕ × ℕ) := fun N ↦ {p | N ≤ p.1}
  let ℱ : _root_.Set (_root_.Set (ℕ × ℕ)) := (upper '' B) ∪ _root_.Set.range tail
  have hℱ_card : #ℱ ≤ boundingNumber := by
    calc
      #ℱ ≤ #(upper '' B) + #(_root_.Set.range tail) := _root_.Cardinal.mk_union_le _ _
      _ ≤ #B + #ℕ := add_le_add _root_.Cardinal.mk_image_le _root_.Cardinal.mk_range_le
      _ = boundingNumber + ℵ₀ := by rw [hB_card, _root_.Cardinal.mk_nat]
      _ = boundingNumber :=
        _root_.Cardinal.add_eq_left aleph0_lt_boundingNumber.le aleph0_lt_boundingNumber.le
  have hℱ_sfip : ∀ S : Finset (_root_.Set (ℕ × ℕ)),
      (S : _root_.Set (_root_.Set (ℕ × ℕ))) ⊆ ℱ → (⋂ A ∈ S, A).Infinite := by
    have hbox : ∀ S : Finset (_root_.Set (ℕ × ℕ)), (S : _root_.Set (_root_.Set (ℕ × ℕ))) ⊆ ℱ →
        ∃ (b : ℕ → ℕ) (N₀ : ℕ), ∀ A ∈ S, ∀ n ≥ N₀, ∀ m ≥ b n, (n, m) ∈ A := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨fun _ ↦ 0, 0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
      | @insert A T _ ih =>
        intro hsub
        have hT_sub : (T : _root_.Set (_root_.Set (ℕ × ℕ))) ⊆ ℱ :=
          (Finset.coe_subset.mpr (Finset.subset_insert A T)).trans hsub
        obtain ⟨b, N₀, hb⟩ := ih hT_sub
        have hA_mem : A ∈ ℱ := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self A T))
        rcases hA_mem with ⟨f, -, rfl⟩ | ⟨N, rfl⟩
        · refine ⟨fun n ↦ max (b n) (monoEnvelope f n), N₀, fun X hX n hn m hm ↦ ?_⟩
          rcases Finset.mem_insert.mp hX with rfl | hXT
          · exact (le_max_right (b n) (monoEnvelope f n)).trans hm
          · exact hb X hXT n hn m ((le_max_left (b n) (monoEnvelope f n)).trans hm)
        · refine ⟨b, max N₀ N, fun X hX n hn m hm ↦ ?_⟩
          rcases Finset.mem_insert.mp hX with rfl | hXT
          · exact (le_max_right N₀ N).trans hn
          · exact hb X hXT n ((le_max_left N₀ N).trans hn) m hm
    intro S hS
    obtain ⟨b, N₀, hb⟩ := hbox S hS
    have hinj : Function.Injective (fun n : ℕ ↦ (n, b n)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hinf : ((fun n : ℕ ↦ (n, b n)) '' _root_.Set.Ici N₀).Infinite :=
      (_root_.Set.Ici_infinite N₀).image hinj.injOn
    refine hinf.mono ?_
    rintro _ ⟨n, hn, rfl⟩
    exact _root_.Set.mem_iInter₂.mpr fun A hAS ↦ hb A hAS n hn (b n) le_rfl
  have hℱ_no : ¬ ∃ P : _root_.Set (ℕ × ℕ), P.Infinite ∧ ∀ A ∈ ℱ, (P \ A).Finite := by
    rintro ⟨P, hP_inf, hP_pi⟩
    let slice : ℕ → _root_.Set ℕ := fun n ↦ {m | (n, m) ∈ P}
    have hslice_fin : ∀ n : ℕ, (slice n).Finite := fun n ↦ by
      have htail : (P \ tail (n + 1)).Finite := hP_pi (tail (n + 1)) (Or.inr ⟨n + 1, rfl⟩)
      have hinj : Function.Injective (Prod.mk n : ℕ → ℕ × ℕ) :=
        fun _ _ h ↦ (Prod.ext_iff.mp h).2
      refine (htail.preimage hinj.injOn).subset fun m hm ↦ ⟨hm, fun hle ↦ ?_⟩
      exact Nat.not_succ_le_self n hle
    have hex_ge : ∀ n : ℕ, ∃ p ∈ P, n ≤ p.1 := fun n ↦ by
      let prefixSet : _root_.Set (ℕ × ℕ) := ⋃ k ∈ Finset.range n, (Prod.mk k) '' slice k
      have hprefix_fin : prefixSet.Finite :=
        (Finset.range n).finite_toSet.biUnion fun k _ ↦ (hslice_fin k).image (Prod.mk k)
      obtain ⟨p, hpP, hp_not⟩ := (hP_inf.sdiff hprefix_fin).nonempty
      refine ⟨p, hpP, ?_⟩
      by_contra! hlt
      exact hp_not (_root_.Set.mem_iUnion₂.mpr ⟨p.1, Finset.mem_range.mpr hlt, p.2, hpP, rfl⟩)
    choose next hnext_mem hnext_ge using hex_ge
    let g : ℕ → ℕ := fun k ↦ (hslice_fin k).toFinset.sup id
    let h : ℕ → ℕ := fun n ↦ g (next n).1
    apply hB_unb
    rw [Topology.isEventuallyBoundedSeq_iff]
    refine ⟨h, fun f hfB ↦ ?_⟩
    have hbad_fin : (P \ upper f).Finite := hP_pi (upper f) (Or.inl ⟨f, hfB, rfl⟩)
    let N : ℕ := (hbad_fin.toFinset.image Prod.fst).sup (· + 1)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    let p : ℕ × ℕ := next n
    have hpP : p ∈ P := hnext_mem n
    have hnp : n ≤ p.1 := hnext_ge n
    have hp_good : p ∈ upper f := by
      by_contra hp_bad
      have hp_mem : p ∈ hbad_fin.toFinset := hbad_fin.mem_toFinset.mpr ⟨hpP, hp_bad⟩
      have hp_lt : p.1 + 1 ≤ N :=
        Finset.le_sup (f := (· + 1)) (Finset.mem_image_of_mem Prod.fst hp_mem)
      omega
    have hpm : p.2 ∈ (hslice_fin p.1).toFinset := (hslice_fin p.1).mem_toFinset.mpr hpP
    have hmg : p.2 ≤ g p.1 := Finset.le_sup (f := id) hpm
    calc
      f n ≤ monoEnvelope f n := le_monoEnvelope f n
      _ ≤ monoEnvelope f p.1 := monotone_monoEnvelope f hnp
      _ ≤ p.2 := hp_good
      _ ≤ h n := hmg
  have hle := pseudointersectionNumber_le_of_equiv Nat.pairEquiv hℱ_sfip hℱ_no
  simpa only [_root_.Cardinal.lift_id] using hle.trans hℱ_card

/-- Unconditional ZFC inequality $\mathfrak{p} \le \mathfrak{d}$. -/
theorem pseudointersectionNumber_le_dominatingNumber :
    PaperLib.Cardinal.pseudointersectionNumber ≤ dominatingNumber :=
  pseudointersectionNumber_le_boundingNumber.trans boundingNumber_le_dominatingNumber

/-- Unconditional ZFC inequality $\mathfrak{p} \le \mathfrak{d}_{\mathrm{Baire}}$. -/
theorem pseudointersectionNumber_le_baire_dominatingNumber :
    PaperLib.Cardinal.pseudointersectionNumber ≤ Baire.dominatingNumber :=
  dominatingNumber_eq_baire ▸ pseudointersectionNumber_le_dominatingNumber

/-- Unconditional ZFC inequality $\mathfrak{p} \le \mathfrak{a}_T$. -/
theorem pseudointersectionNumber_le_compactPartitionNumber :
    PaperLib.Cardinal.pseudointersectionNumber ≤ Baire.compactPartitionNumber :=
  pseudointersectionNumber_le_baire_dominatingNumber.trans
    Baire.dominatingNumber_le_compactPartitionNumber

/-- Unconditional ZFC lower bound $\aleph_1 \le \mathfrak{u}$ deduced via
$\aleph_1 \le \mathfrak{p} \le \mathfrak{u}$. -/
theorem aleph_one_le_ultrafilterNumber : ℵ₁ ≤ PaperLib.Cardinal.ultrafilterNumber :=
  PaperLib.Cardinal.aleph_one_le_pseudointersectionNumber.trans
    PaperLib.Cardinal.pseudointersectionNumber_le_ultrafilterNumber

/-! ### Continuum Hypothesis and Martin's Axiom Consequences -/

/-- Under the Continuum Hypothesis ($\mathfrak{c} = \aleph_1$), $\mathfrak{p} = \aleph_1$. -/
theorem ContinuumHypothesis.pseudointersectionNumber_eq_aleph_one
    (hCH : _root_.Cardinal.ContinuumHypothesis) :
    PaperLib.Cardinal.pseudointersectionNumber = _root_.Cardinal.aleph 1 :=
  le_antisymm
    (PaperLib.Cardinal.pseudointersectionNumber_le_continuum.trans
      (_root_.Cardinal.continuumHypothesis_iff.mp hCH).le)
    PaperLib.Cardinal.aleph_one_le_pseudointersectionNumber

/-- Under the Continuum Hypothesis ($\mathfrak{c} = \aleph_1$), $\mathfrak{u} = \aleph_1$. -/
theorem ContinuumHypothesis.ultrafilterNumber_eq_aleph_one
    (hCH : _root_.Cardinal.ContinuumHypothesis) :
    PaperLib.Cardinal.ultrafilterNumber = _root_.Cardinal.aleph 1 :=
  le_antisymm
    (PaperLib.Cardinal.ultrafilterNumber_le_continuum.trans
      (_root_.Cardinal.continuumHypothesis_iff.mp hCH).le)
    aleph_one_le_ultrafilterNumber

/-- Under the Continuum Hypothesis ($\mathfrak{c} = \aleph_1$),
`PaperLib.Cardinal.Baire.dominatingNumber = ℵ₁`. -/
theorem ContinuumHypothesis.baire_dominatingNumber_eq_aleph_one
    (hCH : _root_.Cardinal.ContinuumHypothesis) :
    Baire.dominatingNumber = _root_.Cardinal.aleph 1 :=
  dominatingNumber_eq_baire ▸ hCH.dominatingNumber_eq_aleph_one

/-- Under the Continuum Hypothesis ($\mathfrak{c} = \aleph_1$),
`PaperLib.Cardinal.Baire.compactPartitionNumber = ℵ₁`. -/
theorem ContinuumHypothesis.compactPartitionNumber_eq_aleph_one
    (hCH : _root_.Cardinal.ContinuumHypothesis) :
    Baire.compactPartitionNumber = _root_.Cardinal.aleph 1 :=
  le_antisymm
    (Baire.compactPartitionNumber_le_continuum.trans
      (_root_.Cardinal.continuumHypothesis_iff.mp hCH).le)
    Baire.aleph_one_le_compactPartitionNumber

/-- Under `MA(lift.{u} κ)`, `κ < PaperLib.Cardinal.Baire.dominatingNumber`. -/
theorem MartinsAxiom.lt_baire_dominatingNumber {κ : _root_.Cardinal.{0}}
    (hMA : _root_.Cardinal.MartinsAxiom (_root_.Cardinal.lift.{u} κ)) :
    κ < Baire.dominatingNumber :=
  dominatingNumber_eq_baire ▸ hMA.lt_dominatingNumber

/-- Under full Martin's Axiom (`MA`), `PaperLib.Cardinal.Baire.dominatingNumber = 𝔠`. -/
theorem MartinsAxiomFull.baire_dominatingNumber_eq_continuum
    (hMA : _root_.Cardinal.MartinsAxiomFull.{u}) :
    Baire.dominatingNumber = _root_.Cardinal.continuum :=
  dominatingNumber_eq_baire ▸ hMA.dominatingNumber_eq_continuum

end VanDouwenInequality

/-! ### Positive and Negative Witnesses on $\mathbb{N}$ -/

section Witnesses

/-- Positive witness: the cofinite filter family `{A : Set ℕ | Aᶜ.Finite}` has the strong finite
intersection property. -/
theorem hasStrongFiniteIntersection_cofinite_nat :
    PaperLib.Set.HasStrongFiniteIntersection
      ({A : _root_.Set ℕ | Aᶜ.Finite} : _root_.Set (_root_.Set ℕ)) := by
  intro S hS
  have hcompl_fin : (⋂ A ∈ S, A)ᶜ.Finite := by
    rw [_root_.Set.compl_iInter₂]
    exact S.finite_toSet.biUnion fun A hA ↦ hS hA
  exact compl_compl (⋂ A ∈ S, A) ▸ hcompl_fin.infinite_compl

/-- Positive witness: the cofinite family `{A : Set ℕ | Aᶜ.Finite}` admits `Set.univ` as an
infinite pseudointersection. -/
theorem exists_pseudointersection_cofinite :
    ∃ P : _root_.Set ℕ,
      P.Infinite ∧ PaperLib.Set.IsPseudointersection P {A : _root_.Set ℕ | Aᶜ.Finite} :=
  ⟨_root_.Set.univ, _root_.Set.infinite_univ, fun A hA ↦ by simpa [_root_.Set.sdiff_eq] using hA⟩

/-- Negative witness: the countable family of constant sequences `n ↦ c` ($c \in \mathbb{N}$) is
not eventually dominating in `ℕ → ℕ`. -/
theorem not_isDominatingSeq_range_const :
    ¬ Topology.IsDominatingSeq (_root_.Set.range fun c : ℕ ↦ fun _ : ℕ ↦ c) := by
  rw [Topology.not_isDominatingSeq_iff]
  refine ⟨id, ?_⟩
  rintro _ ⟨c, rfl⟩
  exact (Filter.eventually_atTop.mpr ⟨c, fun _ hn ↦ hn⟩).frequently

/-- Negative witness: the countable family of constant sequences fails to everywhere dominate
`id : ℕ → ℕ`. -/
theorem not_forall_le_range_const :
    ¬ (∀ g : ℕ → ℕ,
      ∃ f ∈ _root_.Set.range (fun c : ℕ ↦ fun _ : ℕ ↦ c), ∀ n : ℕ, g n ≤ f n) := by
  intro h
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := h id
  have hle : c + 1 ≤ c := hc (c + 1)
  omega

/-- Negative witness: `Set.univ` is not a pseudointersection of `{{n : ℕ | Even n}}` even though
`{{n : ℕ | Even n}}` has the strong finite intersection property. -/
theorem not_isPseudointersection_univ_even :
    ¬ PaperLib.Set.IsPseudointersection _root_.Set.univ
      ({{n : ℕ | Even n}} : _root_.Set (_root_.Set ℕ)) := by
  intro h
  have hfin : (_root_.Set.univ \ {n : ℕ | Even n}).Finite := h {n : ℕ | Even n} rfl
  have hinf : (_root_.Set.range fun k : ℕ ↦ 2 * k + 1).Infinite :=
    _root_.Set.infinite_range_of_injective fun _ _ hxy ↦ by omega
  refine hinf (hfin.subset ?_)
  rintro _ ⟨k, rfl⟩
  refine ⟨_root_.Set.mem_univ _, ?_⟩
  simp only [_root_.Set.mem_ofPred_eq, Nat.not_even_iff_odd]
  exact ⟨k, by omega⟩

end Witnesses

end PaperLib.Cardinal

end
