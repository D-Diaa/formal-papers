/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TuringDegree.Enumeration.Operator
public import PaperLib.Computability.TuringDegree.SingleOracle.Enumeration
public import PaperLib.Computability.TuringDegree.TotalDegree
public import TauCeti.Computability.SingleOracle.Evaln

import Mathlib.Computability.Primrec.List
import PaperLib.Computability.TuringDegree.SingleOracle.Use.Basic
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Relative

/-!
# Selman's Theorem on Enumeration Reducibility and $\Sigma^0_1$ Degree Characterizations

This module formalizes Selman's theorem (Selman, 1971; Montalbán, 2021, Lemma IV.11) bridging
enumeration reducibility $\le_{\mathrm{e}}$ and relative computable enumerability ($\Sigma^0_1$)
across the total Turing degrees $\mathcal{D}_T$:

1. **Partial-function graphs and degree-level $\Sigma^0_1$**: `PaperLib.PFun.graph` defines the
   Cantor-paired graph $\mathrm{graph}(p) = \{z \in \mathbb{N} \mid \pi_2(z) \in p(\pi_1(z))\}$
   of $p : \mathbb{N} \rightharpoonup \mathbb{N}$, `PaperLib.Enumeration.IsSigmaOneInTotal`
   captures $A \in \Sigma^0_1(\mathbf{d})$ for $\mathbf{d} \in \mathcal{D}_T$, and
   `PaperLib.Enumeration.IsCEInDegree` captures computable enumerability in an arbitrary partial
   Turing degree $\mathbf{d} \in \mathcal{D}$, together with the five-way equivalence on total
   degrees (including the Friedberg--Rogers characterization $A \le_{\mathrm{e}} D^{\pm}$ and total
   $D$-computable range enumerations).
2. **Admissible finite prefixes and prefix-forced halting sets**:
   `PaperLib.Enumeration.posSupport`, `PaperLib.Enumeration.IsAdmissible`, and
   `PaperLib.Enumeration.forcedHaltingSet` develop the $0$-padded finite-extension forcing
   framework and prove $E^B_{\sigma, c} \le_{\mathrm{e}} B$.
3. **Stage-by-stage construction and Selman's theorems**: `PaperLib.Enumeration.selmanStage`,
   `PaperLib.Enumeration.selmanLimitFun`, and `PaperLib.Enumeration.selmanLimitSet` carry out the
   finite-extension coding and diagonalization construction, yielding Selman's theorem for countable
   families of subsets, Montalbán's partial-function graph formulation, and Selman's
   characterization $A \le_{\mathrm{e}} B \iff \forall \mathbf{d} \in \mathcal{D}_T,\;
   B \in \Sigma^0_1(\mathbf{d}) \implies A \in \Sigma^0_1(\mathbf{d})$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.PFun.graph`: Cantor-paired graph of a partial function `ℕ →. ℕ`.
- `PaperLib.Enumeration.IsSigmaOneInTotal`, `PaperLib.Enumeration.IsCEInDegree`: degree-level
  relative computable enumerability on total and general Turing degrees.
- `PaperLib.Enumeration.posSupport`, `PaperLib.Enumeration.IsAdmissible`,
  `PaperLib.Enumeration.forcedHaltingSet`: $B$-admissible prefixes and prefix-forced halting sets.
- `PaperLib.Enumeration.selmanCodingExt`, `PaperLib.Enumeration.selmanDiagExt`,
  `PaperLib.Enumeration.selmanStage`, `PaperLib.Enumeration.selmanLimitFun`,
  `PaperLib.Enumeration.selmanLimitSet`: stage-by-stage finite-extension construction.

## Main results

- `PaperLib.PFun.recursiveIn_iff_isSigma_one_graph`: $p$ is partial $Z$-recursive iff
  $\mathrm{graph}(p) \in \Sigma^0_1(Z)$.
- `PaperLib.Enumeration.isSigmaOneInTotal_ofSet_iff`,
  `PaperLib.Enumeration.isCEInDegree_ofSet_iff`,
  `PaperLib.Enumeration.isSigma_one_iff_eq_empty_or_exists_computableIn_range`: degree-level
  $\Sigma^0_1$ characterizations on total Turing degrees.
- `PaperLib.Enumeration.forcedHaltingSet_enumerationReducible`:
  $E^B_{\sigma, c} \le_{\mathrm{e}} B$.
- `PaperLib.Enumeration.selman_set_family`, `PaperLib.Enumeration.selman_totalDegree_family`,
  `PaperLib.Enumeration.selman_countable_collection`: Selman's theorem for countable families.
- `PaperLib.Enumeration.selman_partial_function`: Montalbán's partial-function graph formulation.
- `PaperLib.Enumeration.enumerationReducible_iff_forall_isSigma_one`,
  `PaperLib.Enumeration.enumerationReducible_iff_forall_isSigmaOneInTotal`,
  `PaperLib.Enumeration.enumerationReducible_pfunGraph_iff_forall_isSigmaOneInTotal`: Selman's
  characterization of enumeration reducibility.

## References

- A. L. Selman, *Arithmetical reducibilities I*, Z. Math. Logik Grundlag. Math. **17** (1971),
  335--350.
- A. Montalbán, *Computable Structure Theory: Within the Arithmetic*, Perspectives in Logic,
  Cambridge University Press, 2021, Lemma IV.11, `doi:10.1017/9781108525749`.
- R. M. Friedberg and H. Rogers, Jr., *Reducibility and completeness for sets of integers*, Z.
  Math. Logik Grundlag. Math. **5** (1959), 117--125, `doi:10.1002/malq.19590050703`.
-/

public section

open scoped Computability

namespace PaperLib

open Encodable Denumerable TauCeti.ArithmeticalHierarchy TauCeti.Oracle.Single
open PaperLib.Computability

/-! ### Partial-function graphs -/

namespace PFun

/-- The Cantor-paired graph `{z : ℕ | z.unpair.2 ∈ p z.unpair.1}` of a partial function
`p : ℕ →. ℕ`. -/
@[expose] def graph (p : ℕ →. ℕ) : Set ℕ := {z : ℕ | z.unpair.2 ∈ p z.unpair.1}

/-- Definitional unfolding of `PaperLib.PFun.graph`. -/
theorem graph_def (p : ℕ →. ℕ) : graph p = {z : ℕ | z.unpair.2 ∈ p z.unpair.1} := rfl

/-- Membership characterization for `PaperLib.PFun.graph`. -/
theorem mem_graph {p : ℕ →. ℕ} {z : ℕ} : z ∈ graph p ↔ z.unpair.2 ∈ p z.unpair.1 := Iff.rfl

/-- A Cantor pair `Nat.pair x y` belongs to `graph p` if and only if `y ∈ p x`. -/
@[simp, grind =]
theorem pair_mem_graph {p : ℕ →. ℕ} {x y : ℕ} : Nat.pair x y ∈ graph p ↔ y ∈ p x := by
  simp [graph]

/-- For a total function `g : ℕ → ℕ`, the partial-function graph `graph (g : ℕ →. ℕ)` coincides
with `_root_.Set.funGraph g`. -/
@[simp, grind =]
theorem graph_coe (g : ℕ → ℕ) : graph (g : ℕ →. ℕ) = _root_.Set.funGraph g := by
  ext z; simp [graph, _root_.Set.mem_funGraph]

/-- `graph p` is nonempty if and only if `p` has nonempty domain. -/
theorem graph_nonempty_iff {p : ℕ →. ℕ} :
    (graph p).Nonempty ↔ ∃ x : ℕ, (p x).Dom := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z.unpair.1, Part.dom_iff_mem.mpr ⟨z.unpair.2, hz⟩⟩
  · rintro ⟨x, hx⟩
    exact ⟨Nat.pair x ((p x).get hx), pair_mem_graph.mpr (Part.get_mem hx)⟩

/-- A partial function `p : ℕ →. ℕ` is partial `Z`-recursive if and only if its Cantor-paired
graph `graph p` is $\Sigma^0_1(Z)$. -/
theorem recursiveIn_iff_isSigma_one_graph {p : ℕ →. ℕ} {Z : Set ℕ} :
    RecursiveIn {Z.oracle} p ↔ IsSigma Z 1 (· ∈ graph p) := by
  let indZ : ℕ → ℕ := Z.indicator (1 : ℕ → ℕ)
  have hO : Z.oracle = (indZ : ℕ →. ℕ) := funext fun z ↦ by simp [indZ]
  rw [← rePredIn_singleton_oracle_iff_isSigma_one, hO, recursiveIn_iff_rePredIn_graph]
  constructor
  · intro hp
    exact hp.preimage Primrec.unpair.to_comp.computableIn
  · intro hgr
    exact (hgr.preimage (Primrec₂.natPair.comp Primrec.fst Primrec.snd).to_comp.computableIn).of_eq
      fun q ↦ by simp [graph]

end PFun

/-! ### Degree-level relative $\Sigma^0_1$ characterizations -/

namespace Enumeration

private lemma rePredIn_congr_turingEquivalent {α : Type*} [Primcodable α]
    {f₁ f₂ : ℕ →. ℕ} (hf : f₁ ≡ᵀ f₂) {p : α → Prop} :
    REPredIn {f₁} p ↔ REPredIn {f₂} p :=
  ⟨fun h ↦ rePredIn_iff.mpr
      ((rePredIn_iff.mp h).subst fun _ hq ↦ _root_.Set.mem_singleton_iff.mp hq ▸ hf.1),
   fun h ↦ rePredIn_iff.mpr
      ((rePredIn_iff.mp h).subst fun _ hq ↦ _root_.Set.mem_singleton_iff.mp hq ▸ hf.2)⟩

/-- A subset `A ⊆ ℕ` is $\Sigma^0_1$ relative to a total Turing degree `d : TuringDegree.Total`
(equivalently, `d` enumerates `A`) if `IsSigma D 1 (· ∈ A)` for some set representative `D` of
`d`. -/
@[expose] def IsSigmaOneInTotal (d : _root_.TuringDegree.Total) (A : Set ℕ) : Prop :=
  ∃ D : Set ℕ, _root_.TuringDegree.Total.ofSet D = d ∧ IsSigma D 1 (· ∈ A)

/-- Definitional unfolding of `PaperLib.Enumeration.IsSigmaOneInTotal`. -/
theorem isSigmaOneInTotal_def (d : _root_.TuringDegree.Total) (A : Set ℕ) :
    IsSigmaOneInTotal d A =
      (∃ D : Set ℕ, _root_.TuringDegree.Total.ofSet D = d ∧ IsSigma D 1 (· ∈ A)) := rfl

/-- A subset `A ⊆ ℕ` is computably enumerable in a (possibly partial) Turing degree
`d : TuringDegree` if there exists a partial oracle `f : ℕ →. ℕ` representing `d` such that `A`
is the halting domain of a partial function recursive in `{f}`. -/
@[expose] def IsCEInDegree (d : TuringDegree) (A : Set ℕ) : Prop :=
  ∃ f : ℕ →. ℕ, TuringDegree.ofPFun f = d ∧
    ∃ g : ℕ →. ℕ, RecursiveIn {f} g ∧ ∀ x, x ∈ A ↔ (g x).Dom

/-- Definitional unfolding of `PaperLib.Enumeration.IsCEInDegree`. -/
theorem isCEInDegree_def (d : TuringDegree) (A : Set ℕ) :
    IsCEInDegree d A =
      (∃ f : ℕ →. ℕ, TuringDegree.ofPFun f = d ∧
        ∃ g : ℕ →. ℕ, RecursiveIn {f} g ∧ ∀ x, x ∈ A ↔ (g x).Dom) := rfl

/-- `IsCEInDegree d A` holds iff `REPredIn {f} (· ∈ A)` for some partial oracle `f` representing
`d`. -/
theorem isCEInDegree_iff_exists_rePredIn {d : TuringDegree} {A : Set ℕ} :
    IsCEInDegree d A ↔ ∃ f : ℕ →. ℕ, TuringDegree.ofPFun f = d ∧ REPredIn {f} (· ∈ A) := by
  simp only [IsCEInDegree, rePredIn_iff_exists_recursiveIn_domain]

/-- On any total Turing degree `ofSet D`, `IsSigmaOneInTotal (ofSet D) A` coincides with
`IsSigma D 1 (· ∈ A)`. -/
theorem isSigmaOneInTotal_ofSet_iff {D A : Set ℕ} :
    IsSigmaOneInTotal (_root_.TuringDegree.Total.ofSet D) A ↔ IsSigma D 1 (· ∈ A) := by
  constructor
  · rintro ⟨D', hD', hA⟩
    rw [_root_.TuringDegree.Total.ofSet_eq_ofSet_iff] at hD'
    exact (isSigma_congr_oracle hD').mp hA
  · intro hA
    exact ⟨D, rfl, hA⟩

/-- On any total Turing degree `ofSet D`, `IsCEInDegree (ofSet D).toTuringDegree A` holds iff
`REPredIn {f} (· ∈ A)` for every partial oracle `f ≡ᵀ D.oracle`. -/
theorem isCEInDegree_ofSet_iff_forall {D A : Set ℕ} :
    IsCEInDegree (_root_.TuringDegree.Total.ofSet D).toTuringDegree A ↔
      ∀ f : ℕ →. ℕ, f ≡ᵀ D.oracle → REPredIn {f} (· ∈ A) := by
  rw [isCEInDegree_iff_exists_rePredIn, _root_.TuringDegree.Total.toTuringDegree_ofSet,
    _root_.TuringDegree.ofSet_eq_ofPFun_oracle]
  constructor
  · rintro ⟨f₀, hf₀, hre⟩ f hf
    have hf₀_eq : f₀ ≡ᵀ D.oracle := TuringDegree.ofPFun_eq_ofPFun_iff.mp hf₀
    exact (rePredIn_congr_turingEquivalent ⟨hf.1.trans hf₀_eq.2, hf₀_eq.1.trans hf.2⟩).mpr hre
  · intro h
    exact ⟨D.oracle, rfl, h D.oracle .rfl⟩

/-- `IsCEInDegree (ofSet D).toTuringDegree A` is equivalent to `IsSigma D 1 (· ∈ A)`. -/
theorem isCEInDegree_ofSet_iff {D A : Set ℕ} :
    IsCEInDegree (_root_.TuringDegree.Total.ofSet D).toTuringDegree A ↔ IsSigma D 1 (· ∈ A) := by
  rw [isCEInDegree_ofSet_iff_forall, ← rePredIn_singleton_oracle_iff_isSigma_one]
  exact ⟨fun h ↦ h D.oracle .rfl,
    fun h f hf ↦ (rePredIn_congr_turingEquivalent hf).mpr h⟩

/-- A subset `A ⊆ ℕ` is $\Sigma^0_1(D)$ if and only if either `A = ∅` or `A` is the range of a
total `D`-computable function `e : ℕ → ℕ`. -/
theorem isSigma_one_iff_eq_empty_or_exists_computableIn_range {D A : Set ℕ} :
    IsSigma D 1 (· ∈ A) ↔
      A = ∅ ∨ ∃ e : ℕ → ℕ, ComputableIn {D.oracle} e ∧ _root_.Set.range e = A := by
  let indD : ℕ → ℕ := D.indicator (1 : ℕ → ℕ)
  have hO : D.oracle = (indD : ℕ →. ℕ) := funext fun z ↦ by simp [indD]
  rw [← rePredIn_singleton_oracle_iff_isSigma_one, hO]
  constructor
  · intro hA
    rcases _root_.Set.eq_empty_or_nonempty A with rfl | ⟨x₀, hx₀⟩
    · exact Or.inl rfl
    · right
      obtain ⟨q, hq, hq_iff⟩ := rePredIn_singleton_coe_iff.mp hA
      rw [computablePredIn_iff] at hq
      obtain ⟨b, hb, hb_iff⟩ := hq
      let e : ℕ → ℕ := fun n ↦ cond (b (n.unpair.1, n.unpair.2)) n.unpair.1 x₀
      have he : ComputableIn {(indD : ℕ →. ℕ)} e := by
        have hb' : ComputableIn {(indD : ℕ →. ℕ)} (fun n : ℕ ↦ b (n.unpair.1, n.unpair.2)) :=
          hb.comp ((Primrec.fst.comp Primrec.unpair).pair
            (Primrec.snd.comp Primrec.unpair)).to_comp.computableIn
        have hcond : Primrec (fun p : Bool × (ℕ × ℕ) ↦ cond p.1 p.2.1 p.2.2) :=
          Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
        exact hcond.computableIn.comp
          (hb'.pair ((Primrec.fst.comp Primrec.unpair).computableIn.pair (ComputableIn.const x₀)))
      refine ⟨e, he, _root_.Set.ext fun x ↦ ?_⟩
      constructor
      · rintro ⟨n, rfl⟩
        dsimp only [e]
        cases hbn : b (n.unpair.1, n.unpair.2)
        · exact hx₀
        · exact (hq_iff n.unpair.1).mpr ⟨n.unpair.2, (hb_iff _).mpr hbn⟩
      · intro hx
        obtain ⟨y, hy⟩ := (hq_iff x).mp hx
        refine ⟨Nat.pair x y, ?_⟩
        simp [e, (hb_iff (x, y)).mp hy]
  · rintro (rfl | ⟨e, he, rfl⟩)
    · exact (rePredIn_const_false _).of_eq fun _ ↦ by simp
    · refine (REPredIn.exists_nat (p := fun p : ℕ × ℕ ↦ e p.2 = p.1) ?_).of_eq fun x ↦ by
        simp [_root_.Set.mem_range, eq_comm]
      exact (computableIn_iff_rePredIn_graph.mp he).preimage
        (ComputableIn.snd.pair ComputableIn.fst)

/-- Five-way characterization of relative $\Sigma^0_1$ for a total Turing degree `ofSet D`:
`IsSigmaOneInTotal (ofSet D) A`, `IsSigma D 1 (· ∈ A)`, `EnumerationReducible A D.totalGraph`,
`IsCEInDegree (ofSet D).toTuringDegree A`, and empty-or-computable-range. -/
theorem isSigma_one_total_tfae (D A : Set ℕ) :
    List.TFAE
      [ IsSigmaOneInTotal (_root_.TuringDegree.Total.ofSet D) A,
        IsSigma D 1 (· ∈ A),
        EnumerationReducible A (PaperLib.Set.totalGraph D),
        IsCEInDegree (_root_.TuringDegree.Total.ofSet D).toTuringDegree A,
        A = ∅ ∨ ∃ e : ℕ → ℕ, ComputableIn {D.oracle} e ∧ _root_.Set.range e = A ] := by
  tfae_have 1 ↔ 2 := isSigmaOneInTotal_ofSet_iff
  tfae_have 2 ↔ 3 := isSigma_one_iff_enumerationReducible_totalGraph
  tfae_have 4 ↔ 2 := isCEInDegree_ofSet_iff
  tfae_have 2 ↔ 5 := isSigma_one_iff_eq_empty_or_exists_computableIn_range
  tfae_finish

/-! ### Admissible finite prefixes and prefix-forced halting sets -/

/-- The finite positive support `F(τ) := {y - 1 | y ∈ τ, y > 0}` of a list `τ : List ℕ`. -/
@[expose] def posSupport (τ : List ℕ) : Finset ℕ :=
  ((τ.map fun y ↦ if y = 0 then ([] : List ℕ) else [y - 1]).flatten).toFinset

/-- Definitional unfolding of `PaperLib.Enumeration.posSupport`. -/
theorem posSupport_def (τ : List ℕ) :
    posSupport τ =
      ((τ.map fun y ↦ if y = 0 then ([] : List ℕ) else [y - 1]).flatten).toFinset := rfl

/-- Membership characterization for `posSupport`: `x ∈ posSupport τ` iff `x + 1 ∈ τ`. -/
@[simp, grind =]
theorem mem_posSupport {τ : List ℕ} {x : ℕ} : x ∈ posSupport τ ↔ x + 1 ∈ τ := by
  simp only [posSupport, List.mem_toFinset, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨l, ⟨y, hy_mem, rfl⟩, hxl⟩
    split_ifs at hxl with hy0
    · simp at hxl
    · rw [List.mem_singleton] at hxl
      rwa [hxl, Nat.sub_add_cancel (Nat.pos_of_ne_zero hy0)]
  · intro hmem
    exact ⟨[x], ⟨x + 1, hmem, by simp⟩, List.mem_singleton_self x⟩

/-- A list `τ : List ℕ` is `$B$-admissible` (`IsAdmissible B τ`) if every entry `y ∈ τ` satisfies
`y = 0 ∨ y - 1 ∈ B`. -/
@[expose] def IsAdmissible (B : Set ℕ) (τ : List ℕ) : Prop :=
  ∀ y ∈ τ, y = 0 ∨ y - 1 ∈ B

/-- Definitional unfolding of `PaperLib.Enumeration.IsAdmissible`. -/
theorem isAdmissible_def (B : Set ℕ) (τ : List ℕ) :
    IsAdmissible B τ = (∀ y ∈ τ, y = 0 ∨ y - 1 ∈ B) := rfl

/-- A list `τ` is `$B$-admissible` if and only if its finite positive support `posSupport τ` is
contained in `B`. -/
theorem isAdmissible_iff_posSupport_subset {B : Set ℕ} {τ : List ℕ} :
    IsAdmissible B τ ↔ (posSupport τ : Set ℕ) ⊆ B := by
  constructor
  · intro hadm x hx
    rw [Finset.mem_coe, mem_posSupport] at hx
    rcases hadm (x + 1) hx with h0 | hxB
    · omega
    · simpa using hxB
  · intro hsub y hy
    rcases Nat.eq_zero_or_pos y with rfl | hy_pos
    · exact Or.inl rfl
    · right
      have hy1 : y - 1 + 1 = y := Nat.sub_add_cancel hy_pos
      exact hsub (by simpa [Finset.mem_coe, mem_posSupport, hy1] using hy)

/-- The prefix-forced halting set $E^B_{\sigma, c}$ consisting of all inputs `x : ℕ` on which
some `$B$-admissible` extension `τ` of `σ` makes single-oracle program `c` halt within some
bounded fuel `k` against the partial oracle table `fun z ↦ τ[z]?`. -/
@[expose] def forcedHaltingSet (B : Set ℕ) (σ : List ℕ) (c : Code) : Set ℕ :=
  {x : ℕ | ∃ (τ : List ℕ) (k : ℕ),
    σ <+: τ ∧ IsAdmissible B τ ∧ (Code.evaln (fun z ↦ τ[z]?) k c x).isSome}

/-- Definitional unfolding of `PaperLib.Enumeration.forcedHaltingSet`. -/
theorem forcedHaltingSet_def (B : Set ℕ) (σ : List ℕ) (c : Code) :
    forcedHaltingSet B σ c = {x : ℕ | ∃ (τ : List ℕ) (k : ℕ),
      σ <+: τ ∧ IsAdmissible B τ ∧ (Code.evaln (fun z ↦ τ[z]?) k c x).isSome} := rfl

private def posSupportCode (τ : List ℕ) : ℕ :=
  Finset.equivBitIndices.symm (posSupport τ)

private lemma primrec_posSupportCode : Primrec posSupportCode := by
  have hstep : Primrec₂ fun (_ : List ℕ) (y : ℕ) ↦
      if y = 0 then ([] : List ℕ) else [y - 1] :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const ([] : List ℕ))
      (Primrec.list_cons.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))
        (Primrec.const ([] : List ℕ)))
  have hflat : Primrec fun τ : List ℕ ↦
      (τ.map fun y ↦ if y = 0 then ([] : List ℕ) else [y - 1]).flatten :=
    Primrec.list_flatten.comp (Primrec.list_map Primrec.id hstep)
  exact Primrec.equivBitIndices_symm_toFinset.comp hflat

private lemma primrecPred_isPrefix (σ : List ℕ) : PrimrecPred fun τ : List ℕ ↦ σ <+: τ := by
  have htake : PrimrecPred fun τ : List ℕ ↦ τ.take σ.length = σ :=
    Primrec.eq.comp (Primrec.list_take.comp (Primrec.const σ.length) Primrec.id) (Primrec.const σ)
  exact htake.of_eq fun τ ↦ ⟨fun h ↦ h.symm ▸ List.take_prefix _ _, fun h ↦ by
    obtain ⟨t, ht⟩ := h; rw [← ht]; simp⟩

/-- For every set `B : Set ℕ`, prefix `σ : List ℕ`, and single-oracle program `c : Code`, the
prefix-forced halting set `forcedHaltingSet B σ c` is enumeration reducible to `B`. -/
theorem forcedHaltingSet_enumerationReducible (B : Set ℕ) (σ : List ℕ) (c : Code) :
    EnumerationReducible (forcedHaltingSet B σ c) B := by
  let W : Set ℕ :=
    {z : ℕ | ∃ p : List ℕ × ℕ, z.unpair.2 = posSupportCode p.1 ∧ σ <+: p.1 ∧
      (Code.evaln (fun i ↦ p.1[i]?) p.2 c z.unpair.1).isSome}
  have hcode : PrimrecPred fun q : ℕ × (List ℕ × ℕ) ↦ q.1.unpair.2 = posSupportCode q.2.1 :=
    Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
      (primrec_posSupportCode.comp (Primrec.fst.comp Primrec.snd))
  have hpref : PrimrecPred fun q : ℕ × (List ℕ × ℕ) ↦ σ <+: q.2.1 :=
    (primrecPred_isPrefix σ).comp (Primrec.fst.comp Primrec.snd)
  have heval : PrimrecPred fun q : ℕ × (List ℕ × ℕ) ↦
      (Code.evaln (fun i ↦ q.2.1[i]?) q.2.2 c q.1.unpair.1).isSome := by
    have hargs : Primrec fun q : ℕ × (List ℕ × ℕ) ↦
        (q.2.1, q.2.2, c, q.1.unpair.1) :=
      (Primrec.fst.comp Primrec.snd).pair
        ((Primrec.snd.comp Primrec.snd).pair
          ((Primrec.const c).pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))))
    exact Primrec.eq.comp (Primrec.option_isSome.comp (Code.primrec_evaln_list.comp hargs))
      (Primrec.const true)
  have hW : REPred (· ∈ W) :=
    REPred.exists_primcodable (hcode.and (hpref.and heval)).computablePred.to_re
  rw [enumerationReducible_def]
  refine ⟨W, hW, _root_.Set.ext fun x ↦ ?_⟩
  rw [mem_enumOp]
  constructor
  · rintro ⟨u, ⟨⟨τ, k⟩, hu, hσ, hev⟩, hsub⟩
    simp only [Nat.unpair_pair] at hu hev
    refine ⟨τ, k, hσ, isAdmissible_iff_posSupport_subset.mpr ?_, hev⟩
    rwa [hu, posSupportCode, Finset.equivBitIndices.apply_symm_apply] at hsub
  · rintro ⟨τ, k, hσ, hadm, hev⟩
    refine ⟨posSupportCode τ, ⟨⟨τ, k⟩, by simp, ?_⟩, ?_⟩
    · rw [Nat.unpair_pair]; exact ⟨hσ, hev⟩
    · simpa [posSupportCode, Finset.equivBitIndices.apply_symm_apply] using
        isAdmissible_iff_posSupport_subset.mp hadm

/-! ### Stage-by-stage construction and invariants -/

/-- Coding step of Selman's finite-extension construction: appends `s + 1` if `s ∈ B` and `0`
otherwise. -/
noncomputable def selmanCodingExt (B : Set ℕ) (s : ℕ) (σ : List ℕ) : List ℕ := by
  classical
  exact if s ∈ B then σ ++ [s + 1] else σ ++ [0]

/-- Diagonalization step of Selman's finite-extension construction at stage `s`: extends
`σ' := selmanCodingExt B s σ` to a `$B$-admissible` prefix forcing program `ofNat Code s.unpair.2`
to halt on some `x ∉ A s.unpair.1` if possible, and leaves `σ'` unchanged otherwise. -/
noncomputable def selmanDiagExt (B : Set ℕ) (A : ℕ → Set ℕ) (s : ℕ) (σ : List ℕ) : List ℕ := by
  classical
  let i := s.unpair.1
  let e := s.unpair.2
  let σ' := selmanCodingExt B s σ
  exact if h : ∃ (τ : List ℕ) (k x : ℕ),
      σ' <+: τ ∧ IsAdmissible B τ ∧
        (Code.evaln (fun z ↦ τ[z]?) k (ofNat Code e) x).isSome ∧ x ∉ A i
    then h.choose else σ'

/-- Stage sequence `(σ_s)_{s ∈ ℕ}` of lists in Selman's finite-extension construction. -/
noncomputable def selmanStage (B : Set ℕ) (A : ℕ → Set ℕ) : ℕ → List ℕ
  | 0 => []
  | s + 1 => selmanDiagExt B A s (selmanStage B A s)

/-- Total limit function `g : ℕ → ℕ` extracted from `selmanStage`, taking default `0` out of
bounds. -/
noncomputable def selmanLimitFun (B : Set ℕ) (A : ℕ → Set ℕ) (n : ℕ) : ℕ :=
  (selmanStage B A (n + 1))[n]?.getD 0

/-- Graph oracle set `D := PFun.graph (selmanLimitFun B A : ℕ →. ℕ)` of Selman's limit function. -/
noncomputable def selmanLimitSet (B : Set ℕ) (A : ℕ → Set ℕ) : Set ℕ :=
  PFun.graph (selmanLimitFun B A : ℕ →. ℕ)

private lemma isAdmissible_selmanCodingExt {B : Set ℕ} {s : ℕ} {σ : List ℕ}
    (hσ : IsAdmissible B σ) : IsAdmissible B (selmanCodingExt B s σ) := by
  classical
  intro y hy
  dsimp only [selmanCodingExt] at hy
  split_ifs at hy with hs
  · rcases List.mem_append.mp hy with hyσ | hys
    · exact hσ y hyσ
    · rw [List.mem_singleton] at hys; right; simp [hys, hs]
  · rcases List.mem_append.mp hy with hyσ | hys
    · exact hσ y hyσ
    · rw [List.mem_singleton] at hys; exact Or.inl hys

private lemma isPrefix_selmanCodingExt (B : Set ℕ) (s : ℕ) (σ : List ℕ) :
    σ <+: selmanCodingExt B s σ := by
  classical
  dsimp only [selmanCodingExt]
  split_ifs <;> exact List.prefix_append _ _

private lemma length_selmanCodingExt (B : Set ℕ) (s : ℕ) (σ : List ℕ) :
    (selmanCodingExt B s σ).length = σ.length + 1 := by
  classical
  dsimp only [selmanCodingExt]
  split_ifs <;> simp

private lemma isPrefix_selmanDiagExt (B : Set ℕ) (A : ℕ → Set ℕ) (s : ℕ) (σ : List ℕ) :
    selmanCodingExt B s σ <+: selmanDiagExt B A s σ := by
  classical
  dsimp only [selmanDiagExt]
  split_ifs with h
  · exact h.choose_spec.choose_spec.choose_spec.1
  · exact List.prefix_rfl

private lemma isAdmissible_selmanDiagExt {B : Set ℕ} (A : ℕ → Set ℕ) (s : ℕ) {σ : List ℕ}
    (hσ : IsAdmissible B σ) : IsAdmissible B (selmanDiagExt B A s σ) := by
  classical
  dsimp only [selmanDiagExt]
  split_ifs with h
  · exact h.choose_spec.choose_spec.choose_spec.2.1
  · exact isAdmissible_selmanCodingExt hσ

/-- Stage-monotonicity, admissibility, and length invariants for `selmanStage`. -/
theorem selmanStage_invariants (B : Set ℕ) (A : ℕ → Set ℕ) :
    (∀ s, IsAdmissible B (selmanStage B A s) ∧
      selmanStage B A s <+: selmanCodingExt B s (selmanStage B A s) ∧
      selmanCodingExt B s (selmanStage B A s) <+: selmanStage B A (s + 1) ∧
      (selmanStage B A s).length + 1 = (selmanCodingExt B s (selmanStage B A s)).length ∧
      (selmanCodingExt B s (selmanStage B A s)).length ≤ (selmanStage B A (s + 1)).length) ∧
    (∀ s, s ≤ (selmanStage B A s).length) ∧
    (∀ {s₁ s₂}, s₁ ≤ s₂ → selmanStage B A s₁ <+: selmanStage B A s₂) := by
  have hadm : ∀ s, IsAdmissible B (selmanStage B A s) := by
    intro s
    induction s with
    | zero => intro y hy; simp [selmanStage] at hy
    | succ s ih => exact isAdmissible_selmanDiagExt A s ih
  have hstep : ∀ s, IsAdmissible B (selmanStage B A s) ∧
      selmanStage B A s <+: selmanCodingExt B s (selmanStage B A s) ∧
      selmanCodingExt B s (selmanStage B A s) <+: selmanStage B A (s + 1) ∧
      (selmanStage B A s).length + 1 = (selmanCodingExt B s (selmanStage B A s)).length ∧
      (selmanCodingExt B s (selmanStage B A s)).length ≤ (selmanStage B A (s + 1)).length := by
    intro s
    have hp1 := isPrefix_selmanCodingExt B s (selmanStage B A s)
    have hp2 := isPrefix_selmanDiagExt B A s (selmanStage B A s)
    exact ⟨hadm s, hp1, hp2, (length_selmanCodingExt B s _).symm, hp2.length_le⟩
  have hlen : ∀ s, s ≤ (selmanStage B A s).length := by
    intro s
    induction s with
    | zero => simp [selmanStage]
    | succ s ih =>
      have hs := hstep s
      omega
  have hmono : ∀ {s₁ s₂}, s₁ ≤ s₂ → selmanStage B A s₁ <+: selmanStage B A s₂ := by
    intro s₁ s₂ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => exact List.prefix_rfl
    | succ d ih =>
      have hs := hstep (s₁ + d)
      exact ih.trans (hs.2.1.trans hs.2.2.1)
  exact ⟨hstep, hlen, hmono⟩

/-- Agreement of every stage `selmanStage B A s` with `selmanLimitFun B A` within its length, and
`$B$-admissibility` of every value `selmanLimitFun B A n`. -/
theorem selmanLimitFun_agrees_and_admissible (B : Set ℕ) (A : ℕ → Set ℕ) :
    (∀ s n, n < (selmanStage B A s).length →
      (selmanStage B A s)[n]? = some (selmanLimitFun B A n)) ∧
    (∀ n, selmanLimitFun B A n = 0 ∨ selmanLimitFun B A n - 1 ∈ B) := by
  have inv := selmanStage_invariants B A
  have hag : ∀ s n, n < (selmanStage B A s).length →
      (selmanStage B A s)[n]? = some (selmanLimitFun B A n) := by
    intro s n hns
    have hn1 : n < (selmanStage B A (n + 1)).length :=
      lt_of_lt_of_le (Nat.lt_succ_self n) (inv.2.1 (n + 1))
    have hdef : (selmanStage B A (n + 1))[n]? = some (selmanLimitFun B A n) := by
      simp [selmanLimitFun, List.getElem?_eq_getElem hn1]
    rcases le_total s (n + 1) with hle | hge
    · obtain ⟨t, ht⟩ := inv.2.2 hle
      rw [← hdef, ← ht, List.getElem?_append_left hns]
    · obtain ⟨t, ht⟩ := inv.2.2 hge
      rw [← hdef, ← ht, List.getElem?_append_left hn1]
  refine ⟨hag, fun n ↦ ?_⟩
  have hn1 : n < (selmanStage B A (n + 1)).length :=
    lt_of_lt_of_le (Nat.lt_succ_self n) (inv.2.1 (n + 1))
  have hmem : selmanLimitFun B A n ∈ selmanStage B A (n + 1) := by
    have hget : (selmanStage B A (n + 1))[n]? = some (selmanLimitFun B A n) := hag (n + 1) n hn1
    rw [List.getElem?_eq_getElem hn1, Option.some.injEq] at hget
    rw [← hget]
    exact List.getElem_mem hn1
  exact (inv.1 (n + 1)).1 (selmanLimitFun B A n) hmem

/-- Exact coding of `B` into `selmanLimitFun B A` and `selmanLimitSet B A`, showing that `B` is
$\Sigma^0_1$ relative to `selmanLimitSet B A`. -/
theorem selmanLimitSet_coding (B : Set ℕ) (A : ℕ → Set ℕ) :
    B = {x : ℕ | ∃ n : ℕ, selmanLimitFun B A n = x + 1} ∧
    B = {x : ℕ | ∃ n : ℕ, Nat.pair n (x + 1) ∈ selmanLimitSet B A} ∧
    IsSigma (selmanLimitSet B A) 1 (· ∈ B) := by
  have inv := selmanStage_invariants B A
  have hag := selmanLimitFun_agrees_and_admissible B A
  have hB1 : B = {x : ℕ | ∃ n : ℕ, selmanLimitFun B A n = x + 1} := by
    ext x
    constructor
    · intro hx
      let n := (selmanStage B A x).length
      have hx_len : n < (selmanCodingExt B x (selmanStage B A x)).length := by
        rw [length_selmanCodingExt]; omega
      have hx_pref := (inv.1 x).2.2.1
      have hn_lt : n < (selmanStage B A (x + 1)).length := lt_of_lt_of_le hx_len hx_pref.length_le
      have h_at_n : (selmanStage B A (x + 1))[n]? = some (x + 1) := by
        obtain ⟨t, ht⟩ := hx_pref
        rw [← ht, List.getElem?_append_left hx_len]
        have hcod : selmanCodingExt B x (selmanStage B A x) = selmanStage B A x ++ [x + 1] := by
          classical simp [selmanCodingExt, hx]
        rw [hcod, List.getElem?_append_right (le_refl n)]
        simp [n]
      have h_ag := hag.1 (x + 1) n hn_lt
      rw [h_at_n, Option.some.injEq] at h_ag
      exact ⟨n, h_ag.symm⟩
    · rintro ⟨n, hn⟩
      rcases hag.2 n with h0 | hB
      · omega
      · simpa [hn] using hB
  have hB2 : B = {x : ℕ | ∃ n : ℕ, Nat.pair n (x + 1) ∈ selmanLimitSet B A} := by
    ext x
    have hx : x ∈ B ↔ ∃ n : ℕ, selmanLimitFun B A n = x + 1 := _root_.Set.ext_iff.mp hB1 x
    rw [hx]
    simp [selmanLimitSet, eq_comm]
  refine ⟨hB1, hB2, ?_⟩
  let indD : ℕ → ℕ := (selmanLimitSet B A).indicator (1 : ℕ → ℕ)
  have hO : (selmanLimitSet B A).oracle = (indD : ℕ →. ℕ) := funext fun z ↦ by simp [indD]
  rw [← rePredIn_singleton_oracle_iff_isSigma_one, hO]
  have hB2_iff : ∀ x : ℕ, (∃ n : ℕ, Nat.pair n (x + 1) ∈ selmanLimitSet B A) ↔ x ∈ B :=
    fun x ↦ (_root_.Set.ext_iff.mp hB2 x).symm
  refine (REPredIn.exists_nat (p := fun p : ℕ × ℕ ↦
      Nat.pair p.2 (p.1 + 1) ∈ selmanLimitSet B A) ?_).of_eq fun x ↦ hB2_iff x
  exact ((computablePredIn_mem_self (selmanLimitSet B A)).preimage
    (Primrec₂.natPair.comp Primrec.snd (Primrec.succ.comp Primrec.fst)).to_comp.computableIn
    |>.of_eq fun p ↦ Iff.rfl).mono (by rw [hO]) |>.rePredIn

/-- Diagonalization avoidance for `selmanLimitSet B A`: if `¬ EnumerationReducible (A i) B` for
every `i : ℕ`, then `¬ IsSigma (selmanLimitSet B A) 1 (· ∈ A i)` for every `i : ℕ`. -/
theorem not_isSigma_one_selmanLimitSet (B : Set ℕ) {A : ℕ → Set ℕ}
    (hnot : ∀ i : ℕ, ¬ EnumerationReducible (A i) B) (i : ℕ) :
    ¬ IsSigma (selmanLimitSet B A) 1 (· ∈ A i) := by
  intro hAi
  let g := selmanLimitFun B A
  let D := selmanLimitSet B A
  have hD_red : D.oracle ≤ᵀ (g : ℕ →. ℕ) := by
    have hD_eq : D = _root_.Set.funGraph g := PFun.graph_coe g
    rw [hD_eq]
    exact _root_.Set.oracle_funGraph_turingReducible g
  have hAi_re : REPredIn {(g : ℕ →. ℕ)} (· ∈ A i) :=
    rePredIn_iff.mpr ((rePredIn_iff.mp (rePredIn_singleton_oracle_iff_isSigma_one.mpr hAi)).subst
      fun _ hq ↦ _root_.Set.mem_singleton_iff.mp hq ▸ hD_red)
  obtain ⟨c, hc⟩ := rePredIn_singleton_iff_exists_code.mp hAi_re
  have hc' : ∀ x : ℕ, x ∈ A i ↔ (Code.eval (g : ℕ →. ℕ) c x).Dom := fun x ↦ by
    simpa [encode_nat] using hc x
  let e : ℕ := encode c
  let s : ℕ := Nat.pair i e
  let σ' := selmanCodingExt B s (selmanStage B A s)
  have hag := selmanLimitFun_agrees_and_admissible B A
  by_cases hbranch : ∃ (τ : List ℕ) (k x : ℕ),
      σ' <+: τ ∧ IsAdmissible B τ ∧
        (Code.evaln (fun z ↦ τ[z]?) k (ofNat Code s.unpair.2) x).isSome ∧
        x ∉ A s.unpair.1
  · let τ := hbranch.choose
    obtain ⟨k, x, hσ'τ, hτ_adm, hev_some, hx_notin⟩ := hbranch.choose_spec
    have hs1 : selmanStage B A (s + 1) = τ := by
      change selmanDiagExt B A s (selmanStage B A s) = τ
      dsimp only [selmanDiagExt]
      exact dite_eq_left hbranch
    have hce : ofNat Code s.unpair.2 = c := by simp [s, e]
    have hev_c : (Code.evaln (fun z ↦ τ[z]?) k c x).isSome = true := hce ▸ hev_some
    simp only [s, Nat.unpair_pair] at hx_notin
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hev_c
    have hsound : d.output ∈ Code.eval (g : ℕ →. ℕ) c x := by
      refine Code.evaln_sound hd fun z hz y hy ↦ ?_
      have hlen : z < τ.length := by
        by_contra hge
        rw [List.getElem?_eq_none (not_lt.mp hge)] at hy
        cases hy
      have h_ag : τ[z]? = some (g z) := by
        rw [← hs1]
        exact hag.1 (s + 1) z (hs1.symm ▸ hlen)
      rw [h_ag, Option.some.injEq] at hy
      simp [hy]
    exact hx_notin ((hc' x).mpr (Part.dom_iff_mem.mpr ⟨d.output, hsound⟩))
  · have hs1 : selmanStage B A (s + 1) = σ' := by
      change selmanDiagExt B A s (selmanStage B A s) = σ'
      dsimp only [selmanDiagExt]
      exact dite_eq_right hbranch
    have hsub : forcedHaltingSet B σ' c ⊆ A i := by
      intro x hx
      by_contra hx_notin
      obtain ⟨τ, k, hσ'τ, hτ_adm, hev_some⟩ := hx
      refine hbranch ⟨τ, k, x, hσ'τ, hτ_adm, ?_, ?_⟩
      · simpa [s, e] using hev_some
      · simpa [s] using hx_notin
    have hne : forcedHaltingSet B σ' c ≠ A i := by
      intro heq
      exact hnot i (heq ▸ forcedHaltingSet_enumerationReducible B σ' c)
    have hssub : forcedHaltingSet B σ' c ⊂ A i := ssubset_of_subset_of_ne hsub hne
    obtain ⟨x, hx_in, hx_not_forced⟩ := _root_.Set.exists_of_ssubset hssub
    have hx_dom : (Code.eval (g : ℕ →. ℕ) c x).Dom := (hc' x).mp hx_in
    obtain ⟨y, hy_mem⟩ := Part.dom_iff_mem.mp hx_dom
    obtain ⟨k, d, hd_eval, _⟩ := Code.mem_eval_iff_exists_evaln_range_map.mp hy_mem
    let L : ℕ := max k σ'.length
    let τ : List ℕ := (List.range L).map g
    have hσ'τ : σ' <+: τ := by
      rw [List.prefix_iff_eq_take]
      refine List.ext_getElem? fun z ↦ ?_
      by_cases hz : z < σ'.length
      · have hz1 : z < (selmanStage B A (s + 1)).length := by rw [hs1]; exact hz
        have h_ag : σ'[z]? = some (g z) := by
          rw [← hs1]; exact hag.1 (s + 1) z hz1
        have hzL : z < L := hz.trans_le (le_max_right k σ'.length)
        have htake : (τ.take σ'.length)[z]? = τ[z]? := by
          rw [List.getElem?_take_of_lt hz]
        rw [htake, List.getElem?_map, List.getElem?_range hzL]
        simpa using h_ag
      · have hle : σ'.length ≤ z := not_lt.mp hz
        rw [List.getElem?_eq_none hle,
          List.getElem?_eq_none ((List.length_take.trans_le (Nat.min_le_left _ _)).trans hle)]
    have hτ_adm : IsAdmissible B τ := by
      intro w hw
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hw
      exact hag.2 n
    have hkL : k ≤ L := le_max_left k σ'.length
    have hd_L : Code.evaln (fun z ↦ τ[z]?) L c x = some d := by
      have hd_mono : Code.evaln (fun z ↦ ((List.range k).map g)[z]?) L c x = some d :=
        Code.evaln_mono hkL hd_eval
      refine PaperLib.Oracle.Single.Code.evaln_eq_some_of_forall_lt_use hd_mono fun z hz w hw ↦ ?_
      have hz_use : d.use ≤ k := Code.evaln_use_le hd_eval
      have hzk : z < k := hz.trans_le hz_use
      have hzL : z < L := hzk.trans_le hkL
      simp only [List.getElem?_map, List.getElem?_range hzk, Option.map_some,
        Option.some.injEq] at hw
      subst hw
      simp [τ, List.getElem?_map, List.getElem?_range hzL]
    exact hx_not_forced ⟨τ, L, hσ'τ, hτ_adm, Option.isSome_iff_exists.mpr ⟨d, hd_L⟩⟩

/-! ### Selman's theorem and characterization of enumeration reducibility -/

/-- **Selman's Theorem for Countable Families (Set Form).** Given `B : Set ℕ` and any countable
family `(A i)_{i : ι}` of subsets of `ℕ` none of which is enumeration reducible to `B`, there
exists a single set `D : Set ℕ` such that `B` is $\Sigma^0_1(D)$ (equivalently `B ≤ₑ D.totalGraph`)
while every `A i` is not $\Sigma^0_1(D)$ (equivalently `¬ A i ≤ₑ D.totalGraph`). -/
theorem selman_set_family (B : Set ℕ) {ι : Type*} [Countable ι] (A : ι → Set ℕ)
    (hnot : ∀ i : ι, ¬ EnumerationReducible (A i) B) :
    ∃ D : Set ℕ, (IsSigma D 1 (· ∈ B) ∧ EnumerationReducible B (PaperLib.Set.totalGraph D)) ∧
      ∀ i : ι, ¬ IsSigma D 1 (· ∈ A i) ∧
        ¬ EnumerationReducible (A i) (PaperLib.Set.totalGraph D) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · refine ⟨B, ?_, fun i ↦ (IsEmpty.false i).elim⟩
    have hB : IsSigma B 1 (· ∈ B) := by
      rw [← rePredIn_singleton_oracle_iff_isSigma_one]
      exact (computablePredIn_mem_self B).rePredIn
    exact ⟨hB, isSigma_one_iff_enumerationReducible_totalGraph.mp hB⟩
  · obtain ⟨r, hr⟩ := exists_surjective_nat ι
    let Aseq : ℕ → Set ℕ := fun n ↦ A (r n)
    have hnot_seq : ∀ n : ℕ, ¬ EnumerationReducible (Aseq n) B := fun n ↦ hnot (r n)
    let D := selmanLimitSet B Aseq
    have hB : IsSigma D 1 (· ∈ B) := (selmanLimitSet_coding B Aseq).2.2
    refine ⟨D, ⟨hB, isSigma_one_iff_enumerationReducible_totalGraph.mp hB⟩, fun i ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hr i
    have hAi : ¬ IsSigma D 1 (· ∈ Aseq n) := not_isSigma_one_selmanLimitSet B hnot_seq n
    exact ⟨hAi, fun hred ↦ hAi (isSigma_one_iff_enumerationReducible_totalGraph.mpr hred)⟩

/-- **Selman's Theorem for Countable Families (Total Turing Degree Form).** Given `B : Set ℕ` and
any countable family `(A i)_{i : ι}` with `¬ EnumerationReducible (A i) B`, there exists a total
Turing degree `d : TuringDegree.Total` enumerating `B` (`IsSigmaOneInTotal d B`) such that
`¬ IsSigmaOneInTotal d (A i)` for every `i : ι`. -/
theorem selman_totalDegree_family (B : Set ℕ) {ι : Type*} [Countable ι] (A : ι → Set ℕ)
    (hnot : ∀ i : ι, ¬ EnumerationReducible (A i) B) :
    ∃ d : _root_.TuringDegree.Total,
      IsSigmaOneInTotal d B ∧ ∀ i : ι, ¬ IsSigmaOneInTotal d (A i) := by
  obtain ⟨D, hB, hA⟩ := selman_set_family B A hnot
  refine ⟨_root_.TuringDegree.Total.ofSet D, isSigmaOneInTotal_ofSet_iff.mpr hB.1, fun i ↦ ?_⟩
  exact mt isSigmaOneInTotal_ofSet_iff.mp (hA i).1

/-- **Selman's Theorem for Countable Collections.** Given `B : Set ℕ` and any countable collection
`ℱ : Set (Set ℕ)` of subsets not enumeration reducible to `B`, there exists a total Turing degree
`d : TuringDegree.Total` enumerating `B` such that `¬ IsSigmaOneInTotal d A` for every `A ∈ ℱ`. -/
theorem selman_countable_collection (B : Set ℕ) (ℱ : Set (Set ℕ)) (hℱ : ℱ.Countable)
    (hnot : ∀ A ∈ ℱ, ¬ EnumerationReducible A B) :
    ∃ d : _root_.TuringDegree.Total,
      IsSigmaOneInTotal d B ∧ ∀ A ∈ ℱ, ¬ IsSigmaOneInTotal d A := by
  have : Countable ℱ := hℱ.to_subtype
  obtain ⟨d, hB, hA⟩ := selman_totalDegree_family B (fun A : ℱ ↦ (A : Set ℕ))
    fun ⟨A, hAℱ⟩ ↦ hnot A hAℱ
  exact ⟨d, hB, fun A hAℱ ↦ hA ⟨A, hAℱ⟩⟩

/-- **Selman's Theorem for Partial Functions (Montalbán, 2021, Lemma IV.11).** Given any partial
function `p : ℕ →. ℕ` and any countable family `(A i)_{i : ι}` with
`¬ EnumerationReducible (A i) (PFun.graph p)`, there exists a total Turing degree `d` (with
representative `D : Set ℕ`) enumerating `PFun.graph p`—i.e. `IsSigmaOneInTotal d (PFun.graph p)`,
`EnumerationReducible (PFun.graph p) (PaperLib.Set.totalGraph D)`, and if `(p x).Dom` for some `x`
then `PFun.graph p` is the range of a total `D`-computable function—such that
`¬ IsSigmaOneInTotal d (A i)` for every `i : ι`. -/
theorem selman_partial_function (p : ℕ →. ℕ) {ι : Type*} [Countable ι] (A : ι → Set ℕ)
    (hnot : ∀ i : ι, ¬ EnumerationReducible (A i) (PFun.graph p)) :
    ∃ (d : _root_.TuringDegree.Total) (D : Set ℕ),
      _root_.TuringDegree.Total.ofSet D = d ∧
      IsSigmaOneInTotal d (PFun.graph p) ∧
      EnumerationReducible (PFun.graph p) (PaperLib.Set.totalGraph D) ∧
      ((∃ x : ℕ, (p x).Dom) →
        ∃ e : ℕ → ℕ, ComputableIn {D.oracle} e ∧ _root_.Set.range e = PFun.graph p) ∧
      ∀ i : ι, ¬ IsSigmaOneInTotal d (A i) := by
  obtain ⟨D, hB, hA⟩ := selman_set_family (PFun.graph p) A hnot
  refine ⟨_root_.TuringDegree.Total.ofSet D, D, rfl,
    isSigmaOneInTotal_ofSet_iff.mpr hB.1, hB.2, ?_, fun i ↦ ?_⟩
  · intro hdom
    rcases isSigma_one_iff_eq_empty_or_exists_computableIn_range.mp hB.1 with hemp | hrange
    · obtain ⟨z, hz⟩ := PFun.graph_nonempty_iff.mpr hdom
      rw [hemp] at hz
      exact False.elim hz
    · exact hrange
  · exact mt isSigmaOneInTotal_ofSet_iff.mp (hA i).1

/-- **Selman's Characterization of Enumeration Reducibility (Set Form).** `A ≤ₑ B` if and only if
every set `D : Set ℕ` relative to which `B` is $\Sigma^0_1$ also makes `A` $\Sigma^0_1$. -/
theorem enumerationReducible_iff_forall_isSigma_one {A B : Set ℕ} :
    EnumerationReducible A B ↔ ∀ D : Set ℕ, IsSigma D 1 (· ∈ B) → IsSigma D 1 (· ∈ A) := by
  constructor
  · intro hAB D hBD
    rw [isSigma_one_iff_enumerationReducible_totalGraph] at hBD ⊢
    exact hAB.trans hBD
  · intro h
    by_contra hnot
    obtain ⟨D, hB, hA⟩ := selman_set_family B (fun _ : Unit ↦ A) fun _ ↦ hnot
    exact (hA ()).1 (h D hB.1)

/-- **Selman's Characterization of Enumeration Reducibility (Total Turing Degree Form).** `A ≤ₑ B`
if and only if every total Turing degree `d : TuringDegree.Total` enumerating `B` also enumerates
`A`. -/
theorem enumerationReducible_iff_forall_isSigmaOneInTotal {A B : Set ℕ} :
    EnumerationReducible A B ↔
      ∀ d : _root_.TuringDegree.Total, IsSigmaOneInTotal d B → IsSigmaOneInTotal d A := by
  rw [enumerationReducible_iff_forall_isSigma_one]
  constructor
  · intro h d hd
    obtain ⟨D, rfl, hBD⟩ := hd
    exact isSigmaOneInTotal_ofSet_iff.mpr (h D hBD)
  · intro h D hBD
    exact isSigmaOneInTotal_ofSet_iff.mp
      (h (_root_.TuringDegree.Total.ofSet D) (isSigmaOneInTotal_ofSet_iff.mpr hBD))

/-- **Selman's Characterization for Partial-Function Graphs.** `A ≤ₑ PFun.graph p` if and only if
every total Turing degree enumerating `PFun.graph p` also enumerates `A`. -/
theorem enumerationReducible_pfunGraph_iff_forall_isSigmaOneInTotal {A : Set ℕ} {p : ℕ →. ℕ} :
    EnumerationReducible A (PFun.graph p) ↔
      ∀ d : _root_.TuringDegree.Total,
        IsSigmaOneInTotal d (PFun.graph p) → IsSigmaOneInTotal d A :=
  enumerationReducible_iff_forall_isSigmaOneInTotal

/-! ### Non-degenerate boundary and non-vacuity witnesses -/

/-- Empty partial function boundary witness: the everywhere-divergent partial function has empty
graph, `Kᶜ ≰ₑ ∅`, and `⊥` witnesses `selman_partial_function`. -/
example :
    let pBot : ℕ →. ℕ := fun _ ↦ Part.none
    let K : Set ℕ := _root_.Nat.Partrec.diagonalHaltingSet
    PFun.graph pBot = ∅ ∧
    ¬ EnumerationReducible Kᶜ (PFun.graph pBot) ∧
    (IsSigmaOneInTotal (⊥ : _root_.TuringDegree.Total) (PFun.graph pBot) ∧
      ¬ IsSigmaOneInTotal (⊥ : _root_.TuringDegree.Total) Kᶜ) := by
  intro pBot K
  have hgr : PFun.graph pBot = ∅ := by ext z; simp [PFun.graph, pBot]
  have hnot_re : ¬ REPred (· ∈ Kᶜ) := PaperLib.Nat.Partrec.not_rePred_compl_diagonalHaltingSet
  have hnot_er : ¬ EnumerationReducible Kᶜ (PFun.graph pBot) := by
    rw [hgr]
    exact not_enumerationReducible_compl_diagonalHaltingSet_empty
  have hbot_eq : (⊥ : _root_.TuringDegree.Total) = _root_.TuringDegree.Total.ofSet ∅ :=
    _root_.TuringDegree.Total.ofSet_empty.symm
  have hsig_emp : IsSigmaOneInTotal (⊥ : _root_.TuringDegree.Total) (PFun.graph pBot) := by
    rw [hbot_eq, isSigmaOneInTotal_ofSet_iff, hgr, ← rePredIn_singleton_oracle_iff_isSigma_one]
    exact rePredIn_const_false _
  have hnot_sig_K : ¬ IsSigmaOneInTotal (⊥ : _root_.TuringDegree.Total) Kᶜ := by
    rw [hbot_eq, isSigmaOneInTotal_ofSet_iff, isSigma_one_iff_enumerationReducible_totalGraph]
    intro hred
    exact hnot_re (REPred.of_enumerationReducible hred
      computablePred_mem_totalGraph_empty.to_re)
  exact ⟨hgr, hnot_er, hsig_emp, hnot_sig_K⟩

/-- Non-computable partial function witness: taking `p n = 0` on `Kᶜ` and divergent on `K`, and
`A₀ := (Kᶜ).jumpᶜ`, we have `graph p ≡ₑ Kᶜ` (hence non-c.e.) and `A₀ ≰ₑ graph p`, unconditionally
inhabiting the hypotheses of `selman_partial_function`. -/
example :
    let K : Set ℕ := _root_.Nat.Partrec.diagonalHaltingSet
    let p : ℕ →. ℕ := fun n ↦ Part.assert (n ∈ Kᶜ) fun _ ↦ Part.some 0
    let A₀ : Set ℕ := (Kᶜ).jumpᶜ
    PFun.graph p = {z : ℕ | ∃ n ∈ Kᶜ, z = Nat.pair n 0} ∧
    EnumerationEquiv (PFun.graph p) Kᶜ ∧
    ¬ REPred (· ∈ PFun.graph p) ∧
    ¬ EnumerationReducible A₀ (PFun.graph p) := by
  intro K p A₀
  have hgr : PFun.graph p = {z : ℕ | ∃ n ∈ Kᶜ, z = Nat.pair n 0} := by
    ext z
    constructor
    · intro hz
      refine ⟨z.unpair.1, ?_, ?_⟩
      · obtain ⟨hn, _⟩ := Part.mem_assert_iff.mp hz
        exact hn
      · obtain ⟨_, h0⟩ := Part.mem_assert_iff.mp hz
        have h0' : z.unpair.2 = 0 := by simpa using h0
        rw [← h0', Nat.pair_unpair]
    · rintro ⟨n, hn, rfl⟩
      simpa [PFun.graph, p] using hn
  have hp_le : EnumerationReducible (PFun.graph p) Kᶜ := by
    rw [enumerationReducible_def]
    refine ⟨{z : ℕ | ∃ n : ℕ, z = Nat.pair (Nat.pair n 0) (2 ^ n)}, ?_, _root_.Set.ext fun z ↦ ?_⟩
    · have hc : ComputablePred fun z : ℕ ↦
          z.unpair.1.unpair.2 = 0 ∧ z.unpair.2 = 2 ^ z.unpair.1.unpair.1 :=
        ((Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp
          (Primrec.fst.comp Primrec.unpair))) (Primrec.const 0)).and
          (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair)
            (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.fst.comp (Primrec.unpair.comp
              (Primrec.fst.comp Primrec.unpair)))))).computablePred
      refine hc.to_re.of_eq fun z ↦ ?_
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨z.unpair.1.unpair.1, ?_⟩
        conv_lhs => rw [← Nat.pair_unpair z, ← Nat.pair_unpair z.unpair.1, h1, h2]
      · rintro ⟨n, rfl⟩; simp
    · rw [mem_enumOp, hgr]
      constructor
      · rintro ⟨u, ⟨n, hn⟩, hsub⟩
        have hpair : z = Nat.pair n 0 ∧ u = 2 ^ n := by
          have := congrArg Nat.unpair hn
          simpa using this
        refine ⟨n, ?_, hpair.1⟩
        apply hsub
        simp [hpair.2]
      · rintro ⟨n, hn, rfl⟩
        refine ⟨2 ^ n, ⟨n, rfl⟩, ?_⟩
        intro y hy
        have hsingle : Finset.equivBitIndices (2 ^ n) = {n} := by ext m; simp
        rw [hsingle, Finset.mem_coe, Finset.mem_singleton] at hy
        rwa [hy]
  have hle_p : EnumerationReducible Kᶜ (PFun.graph p) :=
    ManyOneReducible.enumerationReducible
      ⟨fun n ↦ Nat.pair n 0, (Primrec₂.natPair.comp Primrec.id (Primrec.const 0)).to_comp,
        fun n ↦ by simp [PFun.graph, p]⟩
  have hequiv : EnumerationEquiv (PFun.graph p) Kᶜ := by
    rw [enumerationEquiv_iff]; exact ⟨hp_le, hle_p⟩
  have hnot_re : ¬ REPred (· ∈ PFun.graph p) := fun h ↦
    PaperLib.Nat.Partrec.not_rePred_compl_diagonalHaltingSet
      (REPred.of_enumerationReducible hle_p h)
  have hnot_A₀_total : ¬ EnumerationReducible A₀ (PaperLib.Set.totalGraph Kᶜ) := by
    intro hred
    rw [← isSigma_one_iff_enumerationReducible_totalGraph] at hred
    exact not_isSigma_add_one_compl_iterate_jump Kᶜ 0 (by simpa [A₀] using hred)
  have hK_total : EnumerationReducible Kᶜ (PaperLib.Set.totalGraph Kᶜ) :=
    ManyOneReducible.enumerationReducible
      ⟨(2 * ·), Primrec.nat_double.to_comp, fun _ ↦ by simp⟩
  have hnot_A₀ : ¬ EnumerationReducible A₀ (PFun.graph p) := fun h ↦
    hnot_A₀_total (h.trans (hp_le.trans hK_total))
  exact ⟨hgr, hequiv, hnot_re, hnot_A₀⟩

end Enumeration

end PaperLib
