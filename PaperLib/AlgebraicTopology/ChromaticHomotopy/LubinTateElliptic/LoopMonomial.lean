/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.LubinTateElliptic.RavenelMultiplicity
public import PaperLib.AlgebraicTopology.ConfigurationSpace.Unordered
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Linarith

/-!
# Unordered Configuration Orbits and Exterior-Truncated-Polynomial Loop Monomials

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops
topological and combinatorial foundations for unordered configuration spaces and
single/double-loop Morava $K$-theory basis monomials:

1. **Unordered configuration spaces**: right `(Equiv.Perm I)ᵐᵒᵖ`-orbit identification, canonical
   quotient homeomorphism `PaperLib.Topology.UnorderedConfigurationSpace.quotientPermOpHomeomorph`,
   and nontriviality of `UnorderedConfigurationSpace ℝ (Fin 2)`.
2. **Exterior-tensor-truncated-polynomial monomials**:
   `PaperLib.ChromaticHomotopy.ExteriorTruncPolyMonomial`, the top-slice embedding
   `toTamakiTruncSlice` into `TamakiTripleLoopMonomial 2`, truncation admissibility `IsAdmissible`
   unified via `TamakiTripleLoopMonomial.IsAdmissible`, Snaith weight, degree parity,
   distinguished weight-$p$ generators $u_1$ (`exteriorGenUOne`) and $x_1$ (`truncPolyGenXOne`),
   exact weight-$p$ classification, and exact cardinality $2$.

## Main definitions

- `PaperLib.Topology.UnorderedConfigurationSpace.quotientPermOpHomeomorph`: canonical
  homeomorphism identifying the right `(Equiv.Perm I)ᵐᵒᵖ`-orbit quotient of
  `OrderedConfigurationSpace X I` with `UnorderedConfigurationSpace X I`.
- `PaperLib.ChromaticHomotopy.ExteriorTruncPolyMonomial`: basis monomials in the
  exterior-tensor-truncated-polynomial algebra.
- `PaperLib.ChromaticHomotopy.ExteriorTruncPolyMonomial.toTamakiTruncSlice`: top $j = 0$ slice
  embedding into `TamakiTripleLoopMonomial 2`.
- `PaperLib.ChromaticHomotopy.ExteriorTruncPolyMonomial.IsAdmissible`: truncation admissibility at
  base $p$ and height $T$.
- `PaperLib.ChromaticHomotopy.ExteriorTruncPolyMonomial.weight`,
  `PaperLib.ChromaticHomotopy.ExteriorTruncPolyMonomial.isOddDegree`: Snaith weight and
  $\mathbb{Z}/2$-degree parity.
- `PaperLib.ChromaticHomotopy.exteriorGenUOne`, `PaperLib.ChromaticHomotopy.truncPolyGenXOne`:
  distinguished weight-$p$ generators $u_1$ and $x_1$.

## Main results

- `PaperLib.Topology.UnorderedConfigurationSpace.orbitRel_permOp_eq_orbitRel_perm`,
  `PaperLib.Topology.UnorderedConfigurationSpace.mk_op_smul`,
  `PaperLib.Topology.UnorderedConfigurationSpace.mk_eq_mk_iff_exists_op_smul`,
  `PaperLib.Topology.UnorderedConfigurationSpace.quotientPermOpHomeomorph_mk`,
  `PaperLib.Topology.UnorderedConfigurationSpace.quotientPermOpHomeomorph_symm_mk`,
  `PaperLib.Topology.UnorderedConfigurationSpace.instNontrivialRealFinTwo`: right-orbit
  identifications and nontriviality of `UnorderedConfigurationSpace ℝ (Fin 2)`.
- `PaperLib.ChromaticHomotopy.ExteriorTruncPolyMonomial.isAdmissible_iff_toTamakiTruncSlice`,
  `PaperLib.ChromaticHomotopy.ExteriorTruncPolyMonomial.isAdmissible_iff`: characterizations of
  truncation admissibility.
- `PaperLib.ChromaticHomotopy.isAdmissible_exteriorGenUOne`,
  `PaperLib.ChromaticHomotopy.isAdmissible_truncPolyGenXOne`,
  `PaperLib.ChromaticHomotopy.weight_exteriorGenUOne`,
  `PaperLib.ChromaticHomotopy.weight_truncPolyGenXOne`,
  `PaperLib.ChromaticHomotopy.isOddDegree_exteriorGenUOne`,
  `PaperLib.ChromaticHomotopy.isOddDegree_truncPolyGenXOne`,
  `PaperLib.ChromaticHomotopy.exteriorGenUOne_ne_truncPolyGenXOne`: properties and distinctness of
  the generators $u_1$ and $x_1$.
- `PaperLib.ChromaticHomotopy.weight_eq_prime_iff_exteriorGenUOne_or_truncPolyGenXOne`,
  `PaperLib.ChromaticHomotopy.natCard_weight_eq_prime_exteriorTruncPolyMonomial`: exact
  classification and cardinality $2$ of the weight-$p$ admissible basis slice.
- `PaperLib.ChromaticHomotopy.exists_nontrivial_isAdmissible_exteriorTruncPolyMonomial`,
  `PaperLib.ChromaticHomotopy.exists_nontrivial_not_isAdmissible_exteriorTruncPolyMonomial`:
  nontrivial admissibility existence and non-admissibility theorems.

## References

* [J. R. Munkres, *Topology*][Munkres2000] (2000), Prentice Hall, Inc., Upper Saddle River, NJ, Ch.
  2, §22, ISBN 0-13-181629-2.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press, Ch.
  3–4, §§3.2, 4.3, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

configuration space, symmetric group action, chromatic homotopy, loop space, Snaith weight,
Morava K-theory
-/

public section

namespace PaperLib

/-! ### 1. Unordered configuration spaces: right-action orbits and real binary nontriviality -/

namespace Topology
namespace UnorderedConfigurationSpace

open _root_.Topology

universe u v

private lemma op_inv_smul_eq_perm_smul {X : Type u} {I : Type v} (σ : Equiv.Perm I)
    (p : OrderedConfigurationSpace X I) : MulOpposite.op σ⁻¹ • p = σ • p := rfl

private lemma rel_perm_smul {X : Type u} {I : Type v} (σ : Equiv.Perm I)
    (p : OrderedConfigurationSpace X I) :
    MulAction.orbitRel (Equiv.Perm I)ᵐᵒᵖ (OrderedConfigurationSpace X I) (σ • p) p :=
  MulAction.orbitRel_apply.mpr <| MulAction.mem_orbit_iff.mpr ⟨MulOpposite.op σ⁻¹, rfl⟩

private def toQuotientPermOp (X : Type u) (I : Type v) :
    UnorderedConfigurationSpace X I →
      Quotient (MulAction.orbitRel (Equiv.Perm I)ᵐᵒᵖ (OrderedConfigurationSpace X I)) :=
  UnorderedConfigurationSpace.lift
    (Quotient.mk (MulAction.orbitRel (Equiv.Perm I)ᵐᵒᵖ (OrderedConfigurationSpace X I)))
    fun σ p ↦ Quotient.sound (rel_perm_smul σ p)

/-- The right `(Equiv.Perm I)ᵐᵒᵖ`-orbit relation on `OrderedConfigurationSpace X I` coincides with
the left `Equiv.Perm I`-orbit relation defining `UnorderedConfigurationSpace X I`. -/
theorem orbitRel_permOp_eq_orbitRel_perm (X : Type u) (I : Type v) :
    MulAction.orbitRel (Equiv.Perm I)ᵐᵒᵖ (OrderedConfigurationSpace X I) =
      MulAction.orbitRel (Equiv.Perm I) (OrderedConfigurationSpace X I) := by
  ext p q
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g.unop⁻¹, hg ▸ (op_inv_smul_eq_perm_smul g.unop⁻¹ q).symm.trans
      (by simp)⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨MulOpposite.op σ⁻¹, hσ⟩⟩

/-- `UnorderedConfigurationSpace.mk` is invariant under the right `(Equiv.Perm I)ᵐᵒᵖ`-action. -/
@[simp, grind =]
theorem mk_op_smul {X : Type u} {I : Type v} (g : (Equiv.Perm I)ᵐᵒᵖ)
    (p : OrderedConfigurationSpace X I) : mk (g • p) = mk p := by
  rw [OrderedConfigurationSpace.smul_def, mk_reindex]

/-- Two ordered configurations project to the same unordered configuration if and only if they
lie in the same right `(Equiv.Perm I)ᵐᵒᵖ`-orbit. -/
theorem mk_eq_mk_iff_exists_op_smul {X : Type u} {I : Type v}
    {p q : OrderedConfigurationSpace X I} :
    mk p = mk q ↔ ∃ g : (Equiv.Perm I)ᵐᵒᵖ, g • q = p := by
  rw [mk_eq_mk_iff]
  exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨MulOpposite.op σ⁻¹, hσ⟩,
    fun ⟨g, hg⟩ ↦ ⟨g.unop⁻¹, hg ▸ (op_inv_smul_eq_perm_smul g.unop⁻¹ q).symm.trans (by simp)⟩⟩

/-- Canonical homeomorphism identifying the right `(Equiv.Perm I)ᵐᵒᵖ`-orbit quotient of
`OrderedConfigurationSpace X I` with `UnorderedConfigurationSpace X I`. -/
def quotientPermOpHomeomorph (X : Type u) [TopologicalSpace X] (I : Type v) :
    Quotient (MulAction.orbitRel (Equiv.Perm I)ᵐᵒᵖ (OrderedConfigurationSpace X I)) ≃ₜ
      UnorderedConfigurationSpace X I where
  toFun := Quotient.lift mk fun _ q h ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact mk_op_smul g q
  invFun := toQuotientPermOp X I
  left_inv q := Quotient.inductionOn' q fun _ ↦ UnorderedConfigurationSpace.lift_mk _ _ _
  right_inv c := by
    induction c using UnorderedConfigurationSpace.inductionOn with | h p =>
      dsimp only [toQuotientPermOp]
      rw [UnorderedConfigurationSpace.lift_mk]
      rfl
  continuous_toFun := continuous_quot_lift _ continuous_mk
  continuous_invFun := continuous_iff_comp_mk.mpr <| by
    have heq : toQuotientPermOp X I ∘ mk =
        Quotient.mk (MulAction.orbitRel (Equiv.Perm I)ᵐᵒᵖ (OrderedConfigurationSpace X I)) := by
      funext p
      exact UnorderedConfigurationSpace.lift_mk _ _ p
    rw [heq]
    exact continuous_quot_mk

/-- `quotientPermOpHomeomorph X I` sends the right-orbit class of `p` to `mk p`. -/
@[simp, grind =]
theorem quotientPermOpHomeomorph_mk (X : Type u) [TopologicalSpace X] (I : Type v)
    (p : OrderedConfigurationSpace X I) :
    quotientPermOpHomeomorph X I
      (Quotient.mk (MulAction.orbitRel (Equiv.Perm I)ᵐᵒᵖ (OrderedConfigurationSpace X I)) p) =
      mk p := by
  rfl

/-- The inverse `(quotientPermOpHomeomorph X I).symm` sends `mk p` to the right-orbit class of
`p`. -/
@[simp, grind =]
theorem quotientPermOpHomeomorph_symm_mk (X : Type u) [TopologicalSpace X] (I : Type v)
    (p : OrderedConfigurationSpace X I) :
    (quotientPermOpHomeomorph X I).symm (mk p) =
      Quotient.mk (MulAction.orbitRel (Equiv.Perm I)ᵐᵒᵖ (OrderedConfigurationSpace X I)) p :=
  UnorderedConfigurationSpace.lift_mk _ _ p

private theorem exists_real_fin_two_witness :
    ∃ p₁ p₂ p₃ : OrderedConfigurationSpace ℝ (Fin 2),
      ⇑p₁ = ![(0 : ℝ), 1] ∧ ⇑p₂ = ![(1 : ℝ), 0] ∧ ⇑p₃ = ![(0 : ℝ), 2] ∧
      p₁ ≠ p₂ ∧ mk p₁ = mk p₂ ∧ (mk p₁).support = ({0, 1} : Set ℝ) ∧ mk p₁ ≠ mk p₃ := by
  let p₁ : OrderedConfigurationSpace ℝ (Fin 2) := ⟨![(0 : ℝ), 1], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  let p₂ : OrderedConfigurationSpace ℝ (Fin 2) := ⟨![(1 : ℝ), 0], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  let p₃ : OrderedConfigurationSpace ℝ (Fin 2) := ⟨![(0 : ℝ), 2], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have hsupp₁ : Set.range (⇑p₁) = ({0, 1} : Set ℝ) := by
    ext x
    simp only [p₁, Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hsupp₂ : Set.range (⇑p₂) = ({0, 1} : Set ℝ) := by
    ext x
    simp only [p₂, Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  refine ⟨p₁, p₂, p₃, rfl, rfl, rfl, ?_, mk_eq_mk_iff_range_eq.mpr (hsupp₁.trans hsupp₂.symm),
    by rw [support_mk, hsupp₁], ?_⟩
  · intro h12
    have h0 : (0 : ℝ) = 1 := DFunLike.congr_fun h12 0
    exact zero_ne_one h0
  · intro h13
    have hmem : (2 : ℝ) ∈ (mk p₁).support := by
      rw [h13, mem_support_mk]
      exact ⟨1, rfl⟩
    rw [support_mk, hsupp₁] at hmem
    simp at hmem

/-- `UnorderedConfigurationSpace ℝ (Fin 2)` is nontrivial, witnessed by `{0, 1}` and `{0, 2}`. -/
scoped instance instNontrivialRealFinTwo : Nontrivial (UnorderedConfigurationSpace ℝ (Fin 2)) := by
  obtain ⟨p₁, _, p₃, _, _, _, _, _, _, hne⟩ := exists_real_fin_two_witness
  exact ⟨mk p₁, mk p₃, hne⟩

end UnorderedConfigurationSpace
end Topology

/-! ### 2. Exterior-tensor-truncated-polynomial loop monomials -/

namespace ChromaticHomotopy

open _root_.ChromaticHomotopy (TamakiTripleLoopMonomial)

section ExteriorTruncPolyMonomials

/-- Basis monomial in the exterior-tensor-truncated-polynomial algebra
$\Lambda(u_a \mid 1 \le a \le L) \otimes T^{p^T}(x_i \mid i \ge 1)$ governing Langsetmo's
height-$1$ loop-space algebra ($L = T = m$) and Yamaguchi's double-loop algebra ($L = T = h$). -/
@[ext]
structure ExteriorTruncPolyMonomial (L : ℕ) where
  /-- Presence mask for odd-degree exterior generators $u_1, \dots, u_L$ (`extMask b` encodes
  $u_{b+1}$ of Snaith weight $p^{b+1}$). -/
  extMask : Fin L → Bool
  /-- Finitely supported exponent tuple for even generators $x_1, x_2, \dots$ (`truncExp k`
  encodes the exponent of $x_{k+1}$ of Snaith weight $p^{k+1}$). -/
  truncExp : ℕ →₀ ℕ

/-- Canonical embedding of the truncated-polynomial part of `ExteriorTruncPolyMonomial L` into
the top $j = 0$ slice of `TamakiTripleLoopMonomial 2`, sending $x_{k+1}$ to $y_{k+1, 1}$. -/
noncomputable def ExteriorTruncPolyMonomial.toTamakiTruncSlice {L : ℕ}
    (μ : ExteriorTruncPolyMonomial L) : TamakiTripleLoopMonomial 2 where
  polyExp _ := 0
  extMask _ _ := false
  truncExp := μ.truncExp.embDomain
    ⟨fun k ↦ (k, (0 : Fin 1)), fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Every polynomial exponent of `μ.toTamakiTruncSlice` is `0`. -/
@[simp, grind =]
lemma ExteriorTruncPolyMonomial.toTamakiTruncSlice_polyExp {L : ℕ}
    (μ : ExteriorTruncPolyMonomial L) (a : Fin 3) :
    μ.toTamakiTruncSlice.polyExp a = 0 := by rfl

/-- Every exterior presence bit of `μ.toTamakiTruncSlice` is `false`. -/
@[simp, grind =]
lemma ExteriorTruncPolyMonomial.toTamakiTruncSlice_extMask {L : ℕ}
    (μ : ExteriorTruncPolyMonomial L) (i : Fin 2) (j : Fin 3) :
    μ.toTamakiTruncSlice.extMask i j = false := by rfl

/-- The truncated-polynomial exponent tuple of `μ.toTamakiTruncSlice` agrees with `μ.truncExp`
along `k ↦ (k, 0)`. -/
@[simp, grind =]
lemma ExteriorTruncPolyMonomial.toTamakiTruncSlice_truncExp {L : ℕ}
    (μ : ExteriorTruncPolyMonomial L) (k : ℕ) :
    μ.toTamakiTruncSlice.truncExp (k, (0 : Fin 1)) = μ.truncExp k := by
  unfold ExteriorTruncPolyMonomial.toTamakiTruncSlice
  exact Finsupp.embDomain_apply_self _ μ.truncExp k

/-- Truncation admissibility predicate for `ExteriorTruncPolyMonomial L` at base $p$ and
truncation height $T$: every exponent `μ.truncExp k` of $x_{k+1}$ is strictly below $p^T$,
defined via the top truncated-polynomial slice `μ.toTamakiTruncSlice` in
`TamakiTripleLoopMonomial.IsAdmissible` at base $p^T$. -/
def ExteriorTruncPolyMonomial.IsAdmissible (p T : ℕ) {L : ℕ}
    (μ : ExteriorTruncPolyMonomial L) : Prop :=
  TamakiTripleLoopMonomial.IsAdmissible (p ^ T) μ.toTamakiTruncSlice

/-- Characterization of `ExteriorTruncPolyMonomial.IsAdmissible` directly in terms of
`TamakiTripleLoopMonomial.IsAdmissible`. -/
theorem ExteriorTruncPolyMonomial.isAdmissible_iff_toTamakiTruncSlice (p T : ℕ) {L : ℕ}
    (μ : ExteriorTruncPolyMonomial L) :
    μ.IsAdmissible p T ↔ TamakiTripleLoopMonomial.IsAdmissible (p ^ T) μ.toTamakiTruncSlice := by
  rfl

/-- Unfolding characterization of `ExteriorTruncPolyMonomial.IsAdmissible`. -/
@[grind =]
lemma ExteriorTruncPolyMonomial.isAdmissible_iff (p T : ℕ) {L : ℕ}
    (μ : ExteriorTruncPolyMonomial L) :
    μ.IsAdmissible p T ↔ ∀ k : ℕ, μ.truncExp k < p ^ T := by
  rw [ExteriorTruncPolyMonomial.isAdmissible_iff_toTamakiTruncSlice,
    TamakiTripleLoopMonomial.isAdmissible_iff]
  simp only [ExteriorTruncPolyMonomial.toTamakiTruncSlice_extMask, Bool.false_eq_true,
    false_implies, implies_true, true_and]
  refine ⟨fun h k ↦ ?_, fun h ⟨k, j⟩ ↦ ?_⟩
  · have hk := h (k, (0 : Fin 1))
    rw [ExteriorTruncPolyMonomial.toTamakiTruncSlice_truncExp] at hk
    simpa [Fin.val_zero] using hk
  · have hj : j = (0 : Fin 1) := Fin.ext (by omega)
    subst hj
    rw [ExteriorTruncPolyMonomial.toTamakiTruncSlice_truncExp]
    simpa [Fin.val_zero] using h k

/-- Total Snaith weight of an `ExteriorTruncPolyMonomial L` at base $p$, summing $p^{b+1}$ over
active exterior generators $u_{b+1}$ and $e_k \cdot p^{k+1}$ over truncated polynomial powers. -/
def ExteriorTruncPolyMonomial.weight (p : ℕ) {L : ℕ} (μ : ExteriorTruncPolyMonomial L) : ℕ :=
  (∑ b : Fin L, if μ.extMask b then p ^ (b.val + 1) else 0) +
    μ.truncExp.sum (fun k e ↦ e * p ^ (k + 1))

/-- Definitional unfolding of `ExteriorTruncPolyMonomial.weight`. -/
lemma ExteriorTruncPolyMonomial.weight_def (p : ℕ) {L : ℕ} (μ : ExteriorTruncPolyMonomial L) :
    μ.weight p =
      (∑ b : Fin L, if μ.extMask b then p ^ (b.val + 1) else 0) +
        μ.truncExp.sum (fun k e ↦ e * p ^ (k + 1)) := by rfl

/-- Parity ($\mathbb{Z}/2$-degree, `false` = even, `true` = odd) of an
`ExteriorTruncPolyMonomial L`. -/
def ExteriorTruncPolyMonomial.isOddDegree {L : ℕ} (μ : ExteriorTruncPolyMonomial L) : Bool :=
  decide (Odd (Finset.univ.filter (fun b ↦ μ.extMask b = true)).card)

/-- Definitional unfolding of `ExteriorTruncPolyMonomial.isOddDegree`. -/
lemma ExteriorTruncPolyMonomial.isOddDegree_def {L : ℕ} (μ : ExteriorTruncPolyMonomial L) :
    μ.isOddDegree = decide (Odd (Finset.univ.filter (fun b ↦ μ.extMask b = true)).card) := by rfl

/-- Distinguished odd-degree weight-$p$ exterior generator $u_1$ in
`ExteriorTruncPolyMonomial L`. -/
def exteriorGenUOne (L : ℕ) : ExteriorTruncPolyMonomial L where
  extMask b := decide (b.val = 0)
  truncExp := 0

/-- Definitional unfolding of `exteriorGenUOne L`. -/
lemma exteriorGenUOne_def (L : ℕ) :
    exteriorGenUOne L = ⟨fun b ↦ decide (b.val = 0), 0⟩ := by rfl

/-- The exterior presence mask of `exteriorGenUOne L` selects precisely index `0`. -/
@[simp, grind =]
lemma exteriorGenUOne_extMask {L : ℕ} (b : Fin L) :
    (exteriorGenUOne L).extMask b = decide (b.val = 0) := by rfl

/-- The truncated-polynomial exponent tuple of `exteriorGenUOne L` is zero. -/
@[simp, grind =]
lemma exteriorGenUOne_truncExp (L : ℕ) : (exteriorGenUOne L).truncExp = 0 := by rfl

/-- For $p \ge 1$, `exteriorGenUOne L` is admissible at base $p$ and truncation height $T$. -/
theorem isAdmissible_exteriorGenUOne {p T L : ℕ} (hp : 1 ≤ p) :
    (exteriorGenUOne L).IsAdmissible p T :=
  (ExteriorTruncPolyMonomial.isAdmissible_iff p T _).mpr fun _ ↦ Nat.one_le_pow T p hp

/-- Distinguished even-degree weight-$p$ truncated-polynomial generator $x_1$ in
`ExteriorTruncPolyMonomial L`. -/
noncomputable def truncPolyGenXOne (L : ℕ) : ExteriorTruncPolyMonomial L where
  extMask _ := false
  truncExp := Finsupp.single 0 1

/-- Definitional unfolding of `truncPolyGenXOne L`. -/
lemma truncPolyGenXOne_def (L : ℕ) :
    truncPolyGenXOne L = ⟨fun _ ↦ false, Finsupp.single 0 1⟩ := by rfl

/-- Every exterior presence bit of `truncPolyGenXOne L` is `false`. -/
@[simp, grind =]
lemma truncPolyGenXOne_extMask {L : ℕ} (b : Fin L) :
    (truncPolyGenXOne L).extMask b = false := by rfl

/-- The truncated-polynomial exponent tuple of `truncPolyGenXOne L` is `Finsupp.single 0 1`. -/
@[simp, grind =]
lemma truncPolyGenXOne_truncExp (L : ℕ) :
    (truncPolyGenXOne L).truncExp = Finsupp.single 0 1 := by rfl

/-- For $T \ge 1$ and $p \ge 2$, `truncPolyGenXOne L` is admissible at base $p$ and height $T$. -/
theorem isAdmissible_truncPolyGenXOne {p T L : ℕ} (hT : 1 ≤ T) (hp : 2 ≤ p) :
    (truncPolyGenXOne L).IsAdmissible p T := by
  rw [ExteriorTruncPolyMonomial.isAdmissible_iff]
  intro k
  by_cases hk : k = 0
  · subst hk
    simp only [truncPolyGenXOne_truncExp, Finsupp.single_eq_same]
    exact lt_of_lt_of_le (by rw [pow_one]; omega) (Nat.pow_le_pow_right (by omega) hT)
  · simp only [truncPolyGenXOne_truncExp, Finsupp.single_eq_of_ne hk]
    exact Nat.one_le_pow T p (by omega)

/-- For $L \ge 1$, the Snaith weight of `exteriorGenUOne L` at base $p$ equals $p$. -/
@[simp, grind =]
theorem weight_exteriorGenUOne {p L : ℕ} (hL : 1 ≤ L) :
    (exteriorGenUOne L).weight p = p := by
  rw [ExteriorTruncPolyMonomial.weight_def, exteriorGenUOne_truncExp, Finsupp.sum_zero_index,
    add_zero, Finset.sum_eq_single (⟨0, hL⟩ : Fin L)]
  · simp
  · intro b _ hb; simp [show (b : ℕ) ≠ 0 from fun h ↦ hb (Fin.ext h)]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- The Snaith weight of `truncPolyGenXOne L` at base $p$ equals $p$. -/
@[simp, grind =]
theorem weight_truncPolyGenXOne (p L : ℕ) : (truncPolyGenXOne L).weight p = p := by
  simp [ExteriorTruncPolyMonomial.weight_def]

/-- For $L \ge 1$, `exteriorGenUOne L` has odd degree. -/
@[simp, grind =]
theorem isOddDegree_exteriorGenUOne {L : ℕ} (hL : 1 ≤ L) :
    (exteriorGenUOne L).isOddDegree = true := by
  rw [ExteriorTruncPolyMonomial.isOddDegree_def]
  have hf : Finset.univ.filter (fun b : Fin L ↦ (exteriorGenUOne L).extMask b = true) =
      {⟨0, hL⟩} := by
    ext b
    simp [Fin.ext_iff]
  rw [hf, Finset.card_singleton]
  decide

/-- `truncPolyGenXOne L` has even degree (`isOddDegree = false`). -/
@[simp, grind =]
theorem isOddDegree_truncPolyGenXOne (L : ℕ) : (truncPolyGenXOne L).isOddDegree = false := by
  simp [ExteriorTruncPolyMonomial.isOddDegree_def]

/-- The two weight-$p$ generators `exteriorGenUOne L` and `truncPolyGenXOne L` are distinct. -/
theorem exteriorGenUOne_ne_truncPolyGenXOne {L : ℕ} :
    exteriorGenUOne L ≠ truncPolyGenXOne L := fun h ↦ by
  have h0 := Finsupp.ext_iff.mp (congrArg ExteriorTruncPolyMonomial.truncExp h) 0
  simp at h0

private lemma eq_false_of_ite_pow_eq_zero {b : Bool} {p n : ℕ} (hp : 0 < p)
    (h : (if b = true then p ^ n else 0) = 0) : b = false := by
  cases b
  · rfl
  · exact absurd h (Nat.pow_pos hp).ne'

private lemma eq_exteriorGenUOne_of_truncExp_eq_zero {p L : ℕ} (hp : 2 ≤ p) (hL : 1 ≤ L)
    {μ : ExteriorTruncPolyMonomial L} (htr0 : μ.truncExp = 0) (hw : μ.weight p = p) :
    μ = exteriorGenUOne L := by
  rw [ExteriorTruncPolyMonomial.weight_def, htr0, Finsupp.sum_zero_index, add_zero] at hw
  set S_ext := ∑ b : Fin L, if μ.extMask b then p ^ ((b : ℕ) + 1) else 0
  let i0 : Fin L := ⟨0, hL⟩
  have hi0 : μ.extMask i0 = true := by
    by_contra hfalse
    simp only [Bool.not_eq_true] at hfalse
    have hdiv : p ^ 2 ∣ S_ext := Finset.dvd_sum fun b _ ↦ by
      by_cases hb0 : b = i0
      · simp [hb0, hfalse]
      · have hbne : (b : ℕ) ≠ 0 := fun h ↦ hb0 (Fin.ext h)
        split_ifs
        · exact Nat.pow_dvd_pow p (by omega)
        · exact dvd_zero _
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd (by omega) (hw ▸ hdiv)
    nlinarith
  have hrest0 : ∑ b ∈ Finset.univ.erase i0,
      (if μ.extMask b then p ^ ((b : ℕ) + 1) else 0) = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun b : Fin L ↦ if μ.extMask b then p ^ ((b : ℕ) + 1) else 0) (Finset.mem_univ i0)
    change (if μ.extMask i0 then p ^ (i0.val + 1) else 0) + _ = S_ext at hsplit
    have hterm : (if μ.extMask i0 = true then p ^ (i0.val + 1) else 0) = p := by simp [i0, hi0]
    rw [hterm, hw] at hsplit
    omega
  refine ExteriorTruncPolyMonomial.ext (funext fun b ↦ ?_) htr0
  by_cases hb : b = i0
  · subst hb
    simp [i0, hi0]
  · simp only [exteriorGenUOne_extMask, show (b : ℕ) ≠ 0 from fun h ↦ hb (Fin.ext h),
      decide_false]
    exact eq_false_of_ite_pow_eq_zero (by omega)
      (Finset.sum_eq_zero_iff.mp hrest0 b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩))

private lemma eq_truncPolyGenXOne_of_truncExp_ne_zero {p L : ℕ} (hp : 2 ≤ p)
    {μ : ExteriorTruncPolyMonomial L} (htr0 : μ.truncExp ≠ 0) (hw : μ.weight p = p) :
    μ = truncPolyGenXOne L := by
  rw [ExteriorTruncPolyMonomial.weight_def] at hw
  set S_ext := ∑ b : Fin L, if μ.extMask b then p ^ ((b : ℕ) + 1) else 0
  set S_tr := μ.truncExp.sum (fun k e ↦ e * p ^ (k + 1))
  obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr htr0
  have hk₀_ne : μ.truncExp k₀ ≠ 0 := Finsupp.mem_support_iff.mp hk₀
  have hterm_le : μ.truncExp k₀ * p ^ (k₀ + 1) ≤ S_tr :=
    Finset.single_le_sum (f := fun j ↦ μ.truncExp j * p ^ (j + 1))
      (fun _ _ ↦ Nat.zero_le _) hk₀
  have hk0_eq : k₀ = 0 := by
    by_contra hne
    have hp2 : p ^ 2 ≤ p ^ (k₀ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hge : 1 * p ^ 2 ≤ μ.truncExp k₀ * p ^ (k₀ + 1) :=
      Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr hk₀_ne) hp2
    nlinarith
  subst hk0_eq
  have he0 : μ.truncExp 0 = 1 := by
    have hpos : 1 ≤ μ.truncExp 0 := Nat.one_le_iff_ne_zero.mpr hk₀_ne
    have hle : μ.truncExp 0 * p ≤ p := by
      simpa using hterm_le.trans ((Nat.le_add_left S_tr S_ext).trans hw.le)
    nlinarith
  have hStr_ge : p ≤ S_tr := by simpa [he0] using hterm_le
  have hSext0 : S_ext = 0 := by omega
  have hStr_eq : S_tr = p := by omega
  have htr_rest0 : ∑ k ∈ μ.truncExp.support.erase 0, μ.truncExp k * p ^ (k + 1) = 0 := by
    have hsplit := Finset.add_sum_erase μ.truncExp.support
      (fun k ↦ μ.truncExp k * p ^ (k + 1)) hk₀
    change μ.truncExp 0 * p ^ (0 + 1) + _ = S_tr at hsplit
    rw [he0, one_mul, zero_add, pow_one, hStr_eq] at hsplit
    omega
  refine ExteriorTruncPolyMonomial.ext (funext fun b ↦ ?_) (Finsupp.ext fun k ↦ ?_)
  · exact eq_false_of_ite_pow_eq_zero (by omega)
      (Finset.sum_eq_zero_iff.mp hSext0 b (Finset.mem_univ b))
  · by_cases hk : k = 0
    · subst hk
      simp [he0]
    · simp only [truncPolyGenXOne_truncExp, Finsupp.single_eq_of_ne hk]
      by_contra hkne
      have hzk := Finset.sum_eq_zero_iff.mp htr_rest0 k
        (Finset.mem_erase.mpr ⟨hk, Finsupp.mem_support_iff.mpr hkne⟩)
      exact hkne ((mul_eq_zero.mp hzk).resolve_right (Nat.pow_pos (by omega)).ne')

/-- Exact classification of weight-$p$ admissible monomials in
$\Lambda(u_1, \dots, u_L) \otimes T^{p^T}(x_1, x_2, \dots)$ for $p \ge 2$, $L \ge 1$, $T \ge 1$:
an admissible basis monomial has Snaith weight $p$ if and only if it equals `exteriorGenUOne L`
($u_1$) or `truncPolyGenXOne L` ($x_1$). -/
theorem weight_eq_prime_iff_exteriorGenUOne_or_truncPolyGenXOne {p L T : ℕ}
    (hp : 2 ≤ p) (hL : 1 ≤ L) (hT : 1 ≤ T) (μ : ExteriorTruncPolyMonomial L) :
    (μ.IsAdmissible p T ∧ μ.weight p = p) ↔
      μ = exteriorGenUOne L ∨ μ = truncPolyGenXOne L := by
  constructor
  · rintro ⟨_, hw⟩
    -- Step 1: Split on whether the truncated-polynomial exponent tuple vanishes.
    by_cases htr0 : μ.truncExp = 0
    · exact Or.inl (eq_exteriorGenUOne_of_truncExp_eq_zero hp hL htr0 hw)
    -- Step 2: Otherwise `x₁` consumes the entire Snaith weight `p`.
    · exact Or.inr (eq_truncPolyGenXOne_of_truncExp_ne_zero hp htr0 hw)
  · rintro (rfl | rfl)
    · exact ⟨isAdmissible_exteriorGenUOne (by omega), weight_exteriorGenUOne hL⟩
    · exact ⟨isAdmissible_truncPolyGenXOne hT hp, weight_truncPolyGenXOne p L⟩

/-- Exact cardinality $2$ of the weight-$p$ admissible basis slice of
$\Lambda(u_1, \dots, u_L) \otimes T^{p^T}(x_1, x_2, \dots)$ for $p \ge 2$, $L \ge 1$, $T \ge 1$. -/
theorem natCard_weight_eq_prime_exteriorTruncPolyMonomial {p L T : ℕ}
    (hp : 2 ≤ p) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    Nat.card {μ : ExteriorTruncPolyMonomial L // μ.IsAdmissible p T ∧ μ.weight p = p} = 2 := by
  let u₁ : {μ : ExteriorTruncPolyMonomial L // μ.IsAdmissible p T ∧ μ.weight p = p} :=
    ⟨exteriorGenUOne L, isAdmissible_exteriorGenUOne (by omega), weight_exteriorGenUOne hL⟩
  let x₁ : {μ : ExteriorTruncPolyMonomial L // μ.IsAdmissible p T ∧ μ.weight p = p} :=
    ⟨truncPolyGenXOne L, isAdmissible_truncPolyGenXOne hT hp, weight_truncPolyGenXOne p L⟩
  have hne : u₁ ≠ x₁ := fun h ↦ exteriorGenUOne_ne_truncPolyGenXOne (congrArg Subtype.val h)
  have hbij : Function.Bijective (fun b : Bool ↦ if b then u₁ else x₁) := by
    refine ⟨fun b₁ b₂ heq ↦ by cases b₁ <;> cases b₂ <;> simp_all, ?_⟩
    rintro ⟨μ, hμ⟩
    rcases (weight_eq_prime_iff_exteriorGenUOne_or_truncPolyGenXOne hp hL hT μ).mp hμ with
      rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]
  simp

/-- Positive `[Nontrivial]` admissibility existence theorem for
`ExteriorTruncPolyMonomial.IsAdmissible`. -/
theorem exists_nontrivial_isAdmissible_exteriorTruncPolyMonomial :
    ∃ (_ : Nontrivial (ExteriorTruncPolyMonomial 1)) (μ : ExteriorTruncPolyMonomial 1),
      μ.IsAdmissible 3 1 :=
  ⟨⟨exteriorGenUOne 1, truncPolyGenXOne 1, exteriorGenUOne_ne_truncPolyGenXOne⟩,
    exteriorGenUOne 1, isAdmissible_exteriorGenUOne (by decide)⟩

/-- Negative `[Nontrivial]` non-admissibility theorem for `ExteriorTruncPolyMonomial.IsAdmissible`:
an exponent $3 \not< 3^1$ violates the truncation bound. -/
theorem exists_nontrivial_not_isAdmissible_exteriorTruncPolyMonomial :
    ∃ (_ : Nontrivial (ExteriorTruncPolyMonomial 1)) (μ : ExteriorTruncPolyMonomial 1),
      ¬ μ.IsAdmissible 3 1 := by
  refine ⟨⟨exteriorGenUOne 1, truncPolyGenXOne 1, exteriorGenUOne_ne_truncPolyGenXOne⟩,
    ⟨fun _ ↦ false, Finsupp.single 0 3⟩, fun hV ↦ ?_⟩
  have h0 := (ExteriorTruncPolyMonomial.isAdmissible_iff 3 1 _).mp hV 0
  simp at h0

end ExteriorTruncPolyMonomials

end ChromaticHomotopy

end PaperLib
