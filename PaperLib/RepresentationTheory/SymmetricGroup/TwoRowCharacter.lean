module

public import PaperLib.Combinatorics.Derangements.Rencontre
public import PaperLib.RepresentationTheory.SymmetricGroup.TwoRowSpecht
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Augmentation.BaseChange
import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

/-!
# Characters and Specht-Module Identification for Two-Row Partitions $(n - 2, 2)$

This module computes the character of the symmetric group representation on unordered distinct
pairs $\mathrm{EdgePair}(V)$, its star-span subrepresentation $\mathrm{starSpan}_R(V)$, and its
zero-degree edge subrepresentation $W_V(R)$, and identifies $W_{\mathrm{Fin}(n+4)}(\mathbb{Q})$
explicitly with the Specht module $S^{(n+2, 2)}$ over $\mathbb{Q}$ and $\mathbb{C}$.

All results are proved under standard Lean axioms.

## Main declarations

* `Equiv.Perm.twoCycleCount`, `Equiv.Perm.twoCycleCount_def`,
  `Equiv.Perm.twoCycleCount_eq_count_cycleType`, `Equiv.Perm.twoCycleCount_one`,
  `Equiv.Perm.twoCycleCount_swap`, `Equiv.Perm.twoCycleCount_conj`: the count of $2$-cycles in a
  permutation $\sigma$ via $\sigma$-fixed off-diagonal pairs without fixed endpoints, identified
  with $\sigma.\mathrm{cycleType}.\mathrm{count}\; 2$.
* `Equiv.Perm.card_edgePair_fixed`, `Equiv.Perm.trace_ofMulAction_edgePair`: the number of
  unordered distinct pairs fixed by $\sigma$ equals $\binom{f(\sigma)}{2} + c_2(\sigma)$, giving
  the trace of $\sigma$ on $R[\mathrm{EdgePair}(V)]$.
* `Equiv.Perm.starSpanSubrepresentationEquiv`,
  `Equiv.Perm.starSpanSubrepresentationEquiv_apply_single`,
  `Equiv.Perm.trace_starSpanSubrepresentation`: equivariant isomorphism
  $R[V] \simeq \mathrm{starSpan}_R(V)$ when $2 \in R^\times$ and $|V| \ge 3$, yielding
  $\mathrm{tr}(\sigma \mid \mathrm{starSpan}_R(V)) = f(\sigma)$.
* `Equiv.Perm.trace_zeroDegreeEdgeSubrepresentation`: over any commutative $\mathbb{Q}$-algebra
  $R$ and $|V| \ge 3$,
  $\mathrm{tr}(\sigma \mid W_V(R)) = \binom{f(\sigma)}{2} + c_2(\sigma) - f(\sigma)$.
* `Equiv.Perm.permutationModuleEquivEdgeSpaceℚ`, `Equiv.Perm.zeroDegreeEdgeEquivSpechtModuleℚ`:
  explicit $\mathbb{Q}[\mathfrak{S}_{n+4}]$-equivalences
  $M^{(n+2,2)} \simeq \mathbb{Q}[\mathrm{EdgePair}(\mathrm{Fin}(n+4))]$ and
  $W_{\mathrm{Fin}(n+4)}(\mathbb{Q}) \simeq S^{(n+2,2)}$ via polytabloids and alternating
  $4$-cycles.
* `Equiv.Perm.zeroDegreeEdgeFDRepIsoSpechtModuleℂ`,
  `Equiv.Perm.zeroDegreeEdgeFDRepIsoSpechtModuleℂOfLe`,
  `Equiv.Perm.isIrreducible_zeroDegreeEdgeSubrepresentationℂ`,
  `Equiv.Perm.edgeSpaceFDRepIsoSpechtModuleℂ`: complex `FDRep` isomorphisms, irreducibility of
  $W_{\mathrm{Fin}(n+4)}(\mathbb{C})$, and the complete irreducible decomposition
  $\mathbb{C}[\mathrm{EdgePair}(\mathrm{Fin}(n+4))] \cong S^{(n+4)} \oplus S^{(n+3,1)} \oplus
  S^{(n+2,2)}$.
* `Equiv.Perm.spechtChar_twoSecondRow`, `Equiv.Perm.spechtChar_twoSecondRowOfLe`: exact
  integer-valued Specht character formula
  $\chi^{(n-2,2)}(\sigma) = \binom{f(\sigma)}{2} + c_2(\sigma) - f(\sigma)$ for all $n \ge 4$.
-/

public section

namespace Equiv.Perm

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

/-! ### 1. Counting $2$-cycles and fixed unordered distinct pairs -/

section TwoCycles

private lemma edgePair_twoCycle_mk_iff {V : Type*} (σ : Equiv.Perm V) {a b : V} (hab : a ≠ b) :
    (σ • EdgePair.mk hab = EdgePair.mk hab ∧ ∀ v ∈ (EdgePair.mk hab : Sym2 V), σ v ≠ v) ↔
      σ a = b ∧ σ b = a := by
  constructor
  · rintro ⟨hfix, hne⟩
    have hpair : s(σ a, σ b) = s(a, b) := congrArg EdgePair.val hfix
    rw [Sym2.eq_iff] at hpair
    rcases hpair with ⟨ha, _⟩ | ⟨ha, hb⟩
    · exact absurd ha (hne a (by simp))
    · exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    refine ⟨EdgePair.ext (by simp [ha, hb, Sym2.eq_swap]), fun v hv ↦ ?_⟩
    rw [EdgePair.coe_mk, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ha.symm ▸ hab.symm
    · exact hb.symm ▸ hab

private def edgePairSwap {V : Type*} [DecidableEq V] (e : EdgePair V) : Equiv.Perm V :=
  Sym2.lift ⟨Equiv.swap, fun _ _ ↦ Equiv.swap_comm _ _⟩ (e : Sym2 V)

private lemma edgePairSwap_mk {V : Type*} [DecidableEq V] {a b : V} (hab : a ≠ b) :
    edgePairSwap (EdgePair.mk hab) = Equiv.swap a b := rfl

private lemma edgePairSwap_injective {V : Type*} [DecidableEq V] :
    Function.Injective (edgePairSwap (V := V)) := by
  intro e₁ e₂ h
  induction e₁ using EdgePair.inductionOn with
  | h hab =>
    rename_i a b
    induction e₂ using EdgePair.inductionOn with
    | h hcd =>
      rename_i c d
      have ha : b = Equiv.swap c d a := by
        simpa [edgePairSwap_mk] using congrArg (fun f : Equiv.Perm V ↦ f a) h
      rw [EdgePair.mk_eq_mk_iff]
      rcases eq_or_ne a c with rfl | hac
      · exact Or.inl ⟨rfl, by simpa using ha⟩
      · rcases eq_or_ne a d with rfl | had
        · exact Or.inr ⟨rfl, by simpa using ha⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hac had] at ha
          exact absurd ha.symm hab

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of $2$-cycles of a permutation `σ`, counted as unordered pairs of distinct vertices
preserved setwise by `σ` with neither endpoint fixed. -/
def twoCycleCount (σ : Equiv.Perm V) : ℕ :=
  (Finset.univ.filter fun e : EdgePair V ↦ σ • e = e ∧ ∀ v ∈ (e : Sym2 V), σ v ≠ v).card

/-- Definitional unfolding of `Equiv.Perm.twoCycleCount`. -/
theorem twoCycleCount_def (σ : Equiv.Perm V) :
    σ.twoCycleCount =
      (Finset.univ.filter fun e : EdgePair V ↦
        σ • e = e ∧ ∀ v ∈ (e : Sym2 V), σ v ≠ v).card :=
  (rfl)

/-- `twoCycleCount σ` equals the multiplicity of `2` in `σ.cycleType`. -/
theorem twoCycleCount_eq_count_cycleType (σ : Equiv.Perm V) :
    σ.twoCycleCount = σ.cycleType.count 2 := by
  classical
  rw [twoCycleCount_def, Equiv.Perm.cycleType_def, Multiset.count_map]
  change _ = (σ.cycleFactorsFinset.filter fun c ↦ 2 = c.support.card).card
  refine Finset.card_bij (fun e _ ↦ edgePairSwap e) ?_ (fun _ _ _ _ h ↦ edgePairSwap_injective h) ?_
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    induction e using EdgePair.inductionOn with
    | h hab =>
      rename_i a b
      obtain ⟨ha, hb⟩ := (edgePair_twoCycle_mk_iff σ hab).mp he.2
      rw [edgePairSwap_mk, Equiv.Perm.mem_cycleFactorsFinset_iff, eq_comm,
        Equiv.Perm.card_support_eq_two]
      refine ⟨⟨Equiv.Perm.IsSwap.isCycle ⟨a, b, hab, rfl⟩, fun x hx ↦ ?_⟩, ⟨a, b, hab, rfl⟩⟩
      rw [Equiv.Perm.support_swap hab, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [Equiv.swap_apply_left, ha]
      · rw [Equiv.swap_apply_right, hb]
  · intro c hc
    rw [Finset.mem_filter, Equiv.Perm.mem_cycleFactorsFinset_iff, eq_comm,
      Equiv.Perm.card_support_eq_two] at hc
    obtain ⟨⟨_, hagree⟩, ⟨a, b, hab, rfl⟩⟩ := hc
    refine ⟨EdgePair.mk hab, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (edgePair_twoCycle_mk_iff σ hab).mpr ⟨?_, ?_⟩⟩, edgePairSwap_mk hab⟩
    · simpa [Equiv.swap_apply_left] using
        (hagree a (by rw [Equiv.Perm.support_swap hab]; simp)).symm
    · simpa [Equiv.swap_apply_right] using
        (hagree b (by rw [Equiv.Perm.support_swap hab]; simp)).symm

/-- The identity permutation has no $2$-cycles. -/
@[simp]
theorem twoCycleCount_one : (1 : Equiv.Perm V).twoCycleCount = 0 := by
  rw [twoCycleCount_eq_count_cycleType, Equiv.Perm.cycleType_one]; rfl

/-- A transposition `Equiv.swap a b` with `a ≠ b` has exactly one $2$-cycle. -/
@[simp]
theorem twoCycleCount_swap {a b : V} (hab : a ≠ b) : (Equiv.swap a b).twoCycleCount = 1 := by
  rw [twoCycleCount_eq_count_cycleType, Equiv.Perm.isSwap_iff_cycleType.mp ⟨a, b, hab, rfl⟩]; simp

/-- Conjugation preserves the number of $2$-cycles. -/
@[simp]
theorem twoCycleCount_conj (τ σ : Equiv.Perm V) :
    (τ * σ * τ⁻¹).twoCycleCount = σ.twoCycleCount := by
  rw [twoCycleCount_eq_count_cycleType, Equiv.Perm.cycleType_conj,
    ← twoCycleCount_eq_count_cycleType]

/-- The number of unordered distinct vertex pairs fixed by `σ` equals
$\binom{\mathrm{fixedPointCount}(\sigma)}{2} + \mathrm{twoCycleCount}(\sigma)$. -/
theorem card_edgePair_fixed (σ : Equiv.Perm V) :
    (Finset.univ.filter fun e : EdgePair V ↦ σ • e = e).card =
      σ.fixedPointCount.choose 2 + σ.twoCycleCount := by
  classical
  let sFixed : Finset (EdgePair V) :=
    Finset.univ.filter fun e : EdgePair V ↦ ∀ v ∈ (e : Sym2 V), σ v = v
  let sTwo : Finset (EdgePair V) :=
    Finset.univ.filter fun e : EdgePair V ↦ σ • e = e ∧ ∀ v ∈ (e : Sym2 V), σ v ≠ v
  have hunion : (Finset.univ.filter fun e : EdgePair V ↦ σ • e = e) = sFixed ∪ sTwo := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sFixed, sTwo]
    induction e using EdgePair.inductionOn with
    | h hab =>
      rename_i a b
      constructor
      · intro hfix
        have hpair : s(σ a, σ b) = s(a, b) := congrArg EdgePair.val hfix
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · refine Or.inl fun v hv ↦ ?_
          rw [EdgePair.coe_mk, Sym2.mem_iff] at hv
          rcases hv with rfl | rfl <;> assumption
        · exact Or.inr ((edgePair_twoCycle_mk_iff σ hab).mpr ⟨ha, hb⟩)
      · rintro (hfix | ⟨hfix, _⟩)
        · exact EdgePair.ext (by simp [hfix a (by simp), hfix b (by simp)])
        · exact hfix
  have hdisj : _root_.Disjoint sFixed sTwo := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sFixed, sTwo] at he₁ he₂
    induction e using EdgePair.inductionOn with
    | h _ =>
      rename_i a b
      exact he₂.2 a (by simp) (he₁ a (by simp))
  have hcardFixed : sFixed.card = σ.fixedPointCount.choose 2 := by
    rw [fixedPointCount_def, ← Fintype.card_coe (s := σ.fixedPointFinset),
      ← card_edgePair σ.fixedPointFinset, ← Finset.card_univ]
    symm
    refine Finset.card_bij
      (fun e _ ↦ (⟨(e : Sym2 σ.fixedPointFinset).map Subtype.val,
        (Sym2.isDiag_map Subtype.val_injective).not.mpr e.not_isDiag⟩ : EdgePair V)) ?_ ?_ ?_
    · intro e _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩
      obtain ⟨w, _, rfl⟩ := Sym2.mem_map.mp hv
      exact mem_fixedPointFinset_iff.mp w.2
    · intro e₁ _ e₂ _ h
      exact EdgePair.ext (Sym2.map.injective Subtype.val_injective (congrArg EdgePair.val h))
    · intro e he
      rw [Finset.mem_filter] at he
      induction e using EdgePair.inductionOn with
      | h hab =>
        rename_i a b
        have ha : a ∈ σ.fixedPointFinset := mem_fixedPointFinset_iff.mpr (he.2 a (by simp))
        have hb : b ∈ σ.fixedPointFinset := mem_fixedPointFinset_iff.mpr (he.2 b (by simp))
        exact ⟨EdgePair.mk (show (⟨a, ha⟩ : σ.fixedPointFinset) ≠ ⟨b, hb⟩ from
          fun h ↦ hab (congrArg Subtype.val h)), Finset.mem_univ _, EdgePair.ext rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcardFixed, twoCycleCount_def]

private lemma trace_ofMulAction_eq_card_filter (R : Type*) [CommRing R] {G X : Type*}
    [Monoid G] [MulAction G X] [Fintype X] [DecidableEq X] (g : G) :
    LinearMap.trace R (MonoidAlgebra R X) (Representation.ofMulAction R G X g) =
      ((Finset.univ.filter fun x : X ↦ g • x = x).card : R) := by
  rw [LinearMap.trace_eq_matrix_trace R (MonoidAlgebra.basis X R), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply,
    MonoidAlgebra.basis_repr, Representation.ofMulAction_single, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finset.sum_boole]

/-- Trace of a permutation `σ` acting on the edge permutation space `MonoidAlgebra R (EdgePair V)`
over any commutative ring `R`. -/
theorem trace_ofMulAction_edgePair (R : Type*) [CommRing R] (σ : Equiv.Perm V) :
    LinearMap.trace R (MonoidAlgebra R (EdgePair V))
        (Representation.ofMulAction R (Equiv.Perm V) (EdgePair V) σ) =
      ((σ.fixedPointCount.choose 2 + σ.twoCycleCount : ℕ) : R) := by
  rw [trace_ofMulAction_eq_card_filter, card_edgePair_fixed]

end TwoCycles

/-! ### 2. Star-span equivalence and traces of subrepresentations -/

section Traces

variable (R : Type*) [CommRing R] (V : Type*) [Fintype V] [DecidableEq V]

private noncomputable def starSpanBasisOfIsUnit (h2 : IsUnit (2 : R)) (hV : 3 ≤ Fintype.card V) :
    Module.Basis V R (starSpanSubrepresentation R V).toSubmodule :=
  Module.Basis.mk (v := fun v ↦ ⟨starVector R v, starVector_mem_starSpanSubmodule R v⟩)
    ((linearIndependent_starVector_of_isUnit R V h2 hV).of_comp (starSpanSubmodule R V).subtype)
    (by
      rw [top_le_iff, eq_top_iff]
      rintro ⟨x, hx⟩ _
      rw [Submodule.mem_span_range_iff_exists_fun]
      change x ∈ starSpanSubmodule R V at hx
      rw [starSpanSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, rfl⟩ := hx
      exact ⟨c, Subtype.ext (by simp)⟩)

/-- Explicit `Equiv.Perm V`-equivariant isomorphism from the vertex permutation module
`MonoidAlgebra R V` to `starSpanSubrepresentation R V` sending `single v 1` to `starVector R v`,
whenever `2` is a unit in `R` and `3 ≤ Fintype.card V`. -/
noncomputable def starSpanSubrepresentationEquiv (h2 : IsUnit (2 : R))
    (hV : 3 ≤ Fintype.card V) :
    (Representation.ofMulAction R (Equiv.Perm V) V).Equiv
      (starSpanSubrepresentation R V).toRepresentation :=
  Representation.Equiv.mk
    ((MonoidAlgebra.basis V R).equiv (starSpanBasisOfIsUnit R V h2 hV) (Equiv.refl V))
    fun σ ↦ (MonoidAlgebra.basis V R).ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      have hact : Representation.ofMulAction R (Equiv.Perm V) V σ (MonoidAlgebra.basis V R v) =
          MonoidAlgebra.basis V R (σ v) := by
        simp [MonoidAlgebra.basis_apply]
      rw [hact, Module.Basis.equiv_apply, Module.Basis.equiv_apply, Equiv.refl_apply,
        Equiv.refl_apply]
      apply Subtype.ext
      simp [starSpanBasisOfIsUnit, Subrepresentation.toRepresentation_apply]

/-- Evaluation of `starSpanSubrepresentationEquiv` on a single basis vector. -/
@[simp]
theorem starSpanSubrepresentationEquiv_apply_single (h2 : IsUnit (2 : R))
    (hV : 3 ≤ Fintype.card V) (v : V) (r : R) :
    (starSpanSubrepresentationEquiv R V h2 hV (MonoidAlgebra.single v r) :
        MonoidAlgebra R (EdgePair V)) =
      r • starVector R v := by
  have h1 : (starSpanSubrepresentationEquiv R V h2 hV (MonoidAlgebra.basis V R v) :
      MonoidAlgebra R (EdgePair V)) = starVector R v := by
    change ((MonoidAlgebra.basis V R).equiv (starSpanBasisOfIsUnit R V h2 hV) (Equiv.refl V)
      (MonoidAlgebra.basis V R v) : MonoidAlgebra R (EdgePair V)) = starVector R v
    rw [Module.Basis.equiv_apply, Equiv.refl_apply]
    simp [starSpanBasisOfIsUnit]
  rw [MonoidAlgebra.basis_apply] at h1
  have hsingle : MonoidAlgebra.single v r = r • MonoidAlgebra.single v (1 : R) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, map_smul, SetLike.val_smul, h1]

/-- Trace of `σ` on `starSpanSubrepresentation R V` equals `σ.fixedPointCount` whenever `2` is a
unit in `R` and `3 ≤ Fintype.card V`. -/
theorem trace_starSpanSubrepresentation (h2 : IsUnit (2 : R)) (hV : 3 ≤ Fintype.card V)
    (σ : Equiv.Perm V) :
    LinearMap.trace R (starSpanSubmodule R V)
        ((starSpanSubrepresentation R V).toRepresentation σ) =
      (σ.fixedPointCount : R) := by
  let e := starSpanSubrepresentationEquiv R V h2 hV
  have hconj : (starSpanSubrepresentation R V).toRepresentation σ =
      e.toLinearEquiv.conj (Representation.ofMulAction R (Equiv.Perm V) V σ) := by
    refine LinearMap.ext fun x ↦ ?_
    have hcomm := LinearMap.congr_fun (e.isIntertwining' σ) (e.toLinearEquiv.symm x)
    change e.toLinearEquiv
        (Representation.ofMulAction R (Equiv.Perm V) V σ (e.toLinearEquiv.symm x)) =
      (starSpanSubrepresentation R V).toRepresentation σ
        (e.toLinearEquiv (e.toLinearEquiv.symm x)) at hcomm
    rw [e.toLinearEquiv.apply_symm_apply] at hcomm
    exact hcomm.symm
  change LinearMap.trace R (starSpanSubrepresentation R V).toSubmodule
      ((starSpanSubrepresentation R V).toRepresentation σ) = _
  rw [hconj, LinearMap.trace_conj', trace_ofMulAction_eq_card_filter]
  simp only [Equiv.Perm.smul_def, fixedPointCount_eq_card_filter]

private lemma isUnit_natCast_of_algebra_rat [Algebra ℚ R] (m : ℕ) (hm : m ≠ 0) :
    IsUnit (m : R) := by
  have hR := RingHom.isUnit_map (algebraMap ℚ R) (Ne.isUnit (Nat.cast_ne_zero.mpr hm : (m : ℚ) ≠ 0))
  rwa [map_natCast] at hR

/-- Trace of `σ` on `zeroDegreeEdgeSubrepresentation R V` over any commutative `ℚ`-algebra `R`
with `3 ≤ Fintype.card V`. -/
theorem trace_zeroDegreeEdgeSubrepresentation [Algebra ℚ R] (hV : 3 ≤ Fintype.card V)
    (σ : Equiv.Perm V) :
    LinearMap.trace R (zeroDegreeEdgeSubmodule R V)
        ((zeroDegreeEdgeSubrepresentation R V).toRepresentation σ) =
      ((σ.fixedPointCount.choose 2 : ℤ) + σ.twoCycleCount - σ.fixedPointCount : R) := by
  have h2 : IsUnit (2 : R) := isUnit_natCast_of_algebra_rat R 2 (by decide)
  have hn1 : IsUnit ((Fintype.card V - 1 : ℕ) : R) :=
    isUnit_natCast_of_algebra_rat R (Fintype.card V - 1) (by omega)
  have hn2 : IsUnit ((Fintype.card V - 2 : ℕ) : R) :=
    isUnit_natCast_of_algebra_rat R (Fintype.card V - 2) (by omega)
  have hcompl : IsCompl (starSpanSubrepresentation R V) (zeroDegreeEdgeSubrepresentation R V) :=
    Subrepresentation.isCompl_toSubmodule.mp
      (isCompl_starSpan_zeroDegreeEdgeSubmodule_of_isUnit R V h2 hn1 hn2 hV)
  let e := Subrepresentation.equivProdOfIsCompl hcompl
  have : Module.Free R (starSpanSubrepresentation R V).toSubmodule :=
    Module.Free.of_basis (starSpanBasisOfIsUnit R V h2 hV)
  have : Module.Finite R (starSpanSubrepresentation R V).toSubmodule :=
    Module.Finite.of_basis (starSpanBasisOfIsUnit R V h2 hV)
  have : Module.Free R (zeroDegreeEdgeSubrepresentation R V).toSubmodule :=
    inferInstanceAs (Module.Free R (zeroDegreeEdgeSubmodule R V))
  have : Module.Finite R (zeroDegreeEdgeSubrepresentation R V).toSubmodule :=
    inferInstanceAs (Module.Finite R (zeroDegreeEdgeSubmodule R V))
  have hconj : LinearMap.prodMap ((starSpanSubrepresentation R V).toRepresentation σ)
      ((zeroDegreeEdgeSubrepresentation R V).toRepresentation σ) =
      e.toLinearEquiv.conj (Representation.ofMulAction R (Equiv.Perm V) (EdgePair V) σ) := by
    refine LinearMap.ext fun x ↦ ?_
    have hcomm := LinearMap.congr_fun (e.isIntertwining' σ) (e.toLinearEquiv.symm x)
    change e.toLinearEquiv
        (Representation.ofMulAction R (Equiv.Perm V) (EdgePair V) σ (e.toLinearEquiv.symm x)) =
      LinearMap.prodMap ((starSpanSubrepresentation R V).toRepresentation σ)
        ((zeroDegreeEdgeSubrepresentation R V).toRepresentation σ)
        (e.toLinearEquiv (e.toLinearEquiv.symm x)) at hcomm
    rw [e.toLinearEquiv.apply_symm_apply] at hcomm
    exact hcomm.symm
  have htr : LinearMap.trace R (starSpanSubrepresentation R V).toSubmodule
        ((starSpanSubrepresentation R V).toRepresentation σ) +
      LinearMap.trace R (zeroDegreeEdgeSubrepresentation R V).toSubmodule
        ((zeroDegreeEdgeSubrepresentation R V).toRepresentation σ) =
      LinearMap.trace R (MonoidAlgebra R (EdgePair V))
        (Representation.ofMulAction R (Equiv.Perm V) (EdgePair V) σ) := by
    rw [← LinearMap.trace_prodMap', hconj, LinearMap.trace_conj']
  change LinearMap.trace R (starSpanSubmodule R V) _ +
      LinearMap.trace R (zeroDegreeEdgeSubmodule R V) _ = _ at htr
  rw [trace_starSpanSubrepresentation R V h2 hV σ, trace_ofMulAction_edgePair R σ] at htr
  rw [eq_sub_of_add_eq' htr]
  push_cast
  ring

end Traces

/-! ### 3. Alternating $4$-cycles and spanning of the zero-degree edge submodule -/

section AlternatingFourCycles

private noncomputable def alternatingFourCycle (R : Type*) [Ring R] {V : Type*}
    {a b c d : V} (hab : a ≠ b) (hcb : c ≠ b) (had : a ≠ d) (hcd : c ≠ d) :
    MonoidAlgebra R (EdgePair V) :=
  MonoidAlgebra.single (EdgePair.mk hab) 1 - MonoidAlgebra.single (EdgePair.mk hcb) 1 -
    MonoidAlgebra.single (EdgePair.mk had) 1 + MonoidAlgebra.single (EdgePair.mk hcd) 1

private lemma alternatingFourCycle_mem_zeroDegree (R : Type*) [CommRing R] {V : Type*}
    [Fintype V] [DecidableEq V] {a b c d : V}
    (hab : a ≠ b) (hcb : c ≠ b) (had : a ≠ d) (hcd : c ≠ d) :
    alternatingFourCycle R hab hcb had hcd ∈ zeroDegreeEdgeSubmodule R V := by
  rw [← ker_vertexDegreeMap, LinearMap.mem_ker]
  ext v
  simp only [alternatingFourCycle, map_add, map_sub, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
    vertexDegreeMap_single_mk]
  ring

private noncomputable def fourCycleSpan (V : Type*) :
    Submodule ℚ (MonoidAlgebra ℚ (EdgePair V)) :=
  Submodule.span ℚ {z | ∃ (a b c d : V) (hab : a ≠ b) (_hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (_hbd : b ≠ d) (hcd : c ≠ d),
    z = alternatingFourCycle ℚ hab hbc.symm had hcd}

private lemma alternatingFourCycle_mem_fourCycleSpan {V : Type*} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    alternatingFourCycle ℚ hab hbc.symm had hcd ∈ fourCycleSpan V :=
  Submodule.subset_span ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma fourCycleSpan_le_zeroDegree : fourCycleSpan V ≤ zeroDegreeEdgeSubmodule ℚ V := by
  rw [fourCycleSpan, Submodule.span_le]
  rintro _ ⟨a, b, c, d, hab, _, had, hbc, _, hcd, rfl⟩
  exact alternatingFourCycle_mem_zeroDegree ℚ hab hbc.symm had hcd

/-- Over `ℚ`, every zero-degree edge vector on a set `V` with three pairwise distinct vertices
`v₀, v₁, v₂` lies in the span of alternating $4$-cycles. -/
private lemma zeroDegreeEdgeSubmodule_le_fourCycleSpan {v₀ v₁ v₂ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂) :
    zeroDegreeEdgeSubmodule ℚ V ≤ fourCycleSpan V := by
  let e01 : MonoidAlgebra ℚ (EdgePair V) := MonoidAlgebra.single (EdgePair.mk h01) 1
  let e02 : MonoidAlgebra ℚ (EdgePair V) := MonoidAlgebra.single (EdgePair.mk h02) 1
  let e12 : MonoidAlgebra ℚ (EdgePair V) := MonoidAlgebra.single (EdgePair.mk h12) 1
  let u0 : MonoidAlgebra ℚ (EdgePair V) := (2 : ℚ)⁻¹ • (e01 + e02 - e12)
  let u1 : MonoidAlgebra ℚ (EdgePair V) := (2 : ℚ)⁻¹ • (e01 + e12 - e02)
  let u2 : MonoidAlgebra ℚ (EdgePair V) := (2 : ℚ)⁻¹ • (e02 + e12 - e01)
  let u : V → MonoidAlgebra ℚ (EdgePair V) := fun x ↦
    if hx0 : x = v₀ then u0 else if x = v₁ then u1 else if x = v₂ then u2
    else MonoidAlgebra.single (EdgePair.mk (Ne.symm hx0)) 1 - u0
  have hu0 : u v₀ = u0 := by simp [u]
  have hu1 : u v₁ = u1 := by simp [u, h01.symm]
  have hu2 : u v₂ = u2 := by simp [u, h02.symm, h12.symm]
  have hu_out : ∀ {x : V} (hx0 : x ≠ v₀), x ≠ v₁ → x ≠ v₂ →
      u x = MonoidAlgebra.single (EdgePair.mk hx0.symm) 1 - u0 := fun hx0 hx1 hx2 ↦ by
    simp [u, hx0, hx1, hx2]
  have hsum01 : u0 + u1 = e01 := by dsimp only [u0, u1]; rw [← smul_add]; module
  have hsum02 : u0 + u2 = e02 := by dsimp only [u0, u2]; rw [← smul_add]; module
  have hsum12 : u1 + u2 = e12 := by dsimp only [u1, u2]; rw [← smul_add]; module
  have hsub10 : u1 - u0 = e12 - e02 := by dsimp only [u0, u1]; rw [← smul_sub]; module
  have hsub20 : u2 - u0 = e12 - e01 := by dsimp only [u0, u2]; rw [← smul_sub]; module
  have htwo0 : u0 + u0 = e01 + e02 - e12 := by dsimp only [u0]; rw [← add_smul]; module
  have hedge : ∀ {a b : V} (hab : a ≠ b),
      MonoidAlgebra.single (EdgePair.mk hab) (1 : ℚ) - (u a + u b) ∈ fourCycleSpan V := by
    have hcase : ∀ {a b : V} (hab : a ≠ b),
        (a = v₀ ∨ a = v₁ ∨ a = v₂) ∨ (a ≠ v₀ ∧ a ≠ v₁ ∧ a ≠ v₂ ∧ b ≠ v₀ ∧ b ≠ v₁ ∧ b ≠ v₂) →
        MonoidAlgebra.single (EdgePair.mk hab) (1 : ℚ) - (u a + u b) ∈ fourCycleSpan V := by
      intro a b hab h
      rcases h with (ha | ha | ha) | ⟨ha0, ha1, ha2, hb0, hb1, hb2⟩
      · subst a
        rcases eq_or_ne b v₁ with hb1 | hb1
        · subst b; rw [hu0, hu1, hsum01, sub_self]; exact Submodule.zero_mem _
        · rcases eq_or_ne b v₂ with hb2 | hb2
          · subst b; rw [hu0, hu2, hsum02, sub_self]; exact Submodule.zero_mem _
          · rw [hu0, hu_out hab.symm hb1 hb2, add_sub_cancel, sub_self]
            exact Submodule.zero_mem _
      · subst a
        rcases eq_or_ne b v₀ with hb0 | hb0
        · subst b
          rw [← EdgePair.mk_swap hab, hu1, hu0, add_comm, hsum01, sub_self]
          exact Submodule.zero_mem _
        · rcases eq_or_ne b v₂ with hb2 | hb2
          · subst b; rw [hu1, hu2, hsum12, sub_self]; exact Submodule.zero_mem _
          · have hmem := alternatingFourCycle_mem_fourCycleSpan hab h01.symm h12 hb0 hb2 h02
            have heq : MonoidAlgebra.single (EdgePair.mk hab) (1 : ℚ) - (u v₁ + u b) =
                alternatingFourCycle ℚ hab hb0.symm h12 h02 := by
              rw [hu1, hu_out hb0 hab.symm hb2, alternatingFourCycle]
              have : u1 + (MonoidAlgebra.single (EdgePair.mk hb0.symm) 1 - u0) =
                  MonoidAlgebra.single (EdgePair.mk hb0.symm) 1 + (u1 - u0) := by abel
              rw [this, hsub10]; dsimp only [e02, e12]; abel
            exact heq.symm ▸ hmem
      · subst a
        rcases eq_or_ne b v₀ with hb0 | hb0
        · subst b
          rw [← EdgePair.mk_swap hab, hu2, hu0, add_comm, hsum02, sub_self]
          exact Submodule.zero_mem _
        · rcases eq_or_ne b v₁ with hb1 | hb1
          · subst b
            rw [← EdgePair.mk_swap hab, hu2, hu1, add_comm, hsum12, sub_self]
            exact Submodule.zero_mem _
          · have hmem := alternatingFourCycle_mem_fourCycleSpan hab h02.symm h12.symm hb0 hb1 h01
            have heq : MonoidAlgebra.single (EdgePair.mk hab) (1 : ℚ) - (u v₂ + u b) =
                alternatingFourCycle ℚ hab hb0.symm h12.symm h01 := by
              rw [hu2, hu_out hb0 hb1 hab.symm, alternatingFourCycle]
              have : u2 + (MonoidAlgebra.single (EdgePair.mk hb0.symm) 1 - u0) =
                  MonoidAlgebra.single (EdgePair.mk hb0.symm) 1 + (u2 - u0) := by abel
              rw [this, hsub20]; dsimp only [e01, e12]; rw [EdgePair.mk_swap h12]; abel
            exact heq.symm ▸ hmem
      · have h1 := alternatingFourCycle_mem_fourCycleSpan hab ha0 ha1 hb0 hb1 h01
        have h2 := alternatingFourCycle_mem_fourCycleSpan ha1.symm h01.symm h12 ha0 ha2 h02
        have hsum : MonoidAlgebra.single (EdgePair.mk hab) (1 : ℚ) - (u a + u b) =
            alternatingFourCycle ℚ hab hb0.symm ha1 h01 +
              alternatingFourCycle ℚ ha1.symm ha0.symm h12 h02 := by
          rw [hu_out ha0 ha1 ha2, hu_out hb0 hb1 hb2, alternatingFourCycle, alternatingFourCycle,
            EdgePair.mk_swap ha1.symm]
          have hsub : (MonoidAlgebra.single (EdgePair.mk ha0.symm) (1 : ℚ) - u0) +
              (MonoidAlgebra.single (EdgePair.mk hb0.symm) 1 - u0) =
              MonoidAlgebra.single (EdgePair.mk ha0.symm) 1 +
                MonoidAlgebra.single (EdgePair.mk hb0.symm) 1 - (u0 + u0) := by abel
          rw [hsub, htwo0]; dsimp only [e01, e02, e12]; abel
        exact hsum.symm ▸ Submodule.add_mem _ h1 h2
    intro a b hab
    by_cases ha : a = v₀ ∨ a = v₁ ∨ a = v₂
    · exact hcase hab (Or.inl ha)
    · by_cases hb : b = v₀ ∨ b = v₁ ∨ b = v₂
      · rw [← EdgePair.mk_swap hab, add_comm]; exact hcase hab.symm (Or.inl hb)
      · push Not at ha hb
        exact hcase hab (Or.inr ⟨ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2⟩)
  intro z hz
  let f : EdgePair V → MonoidAlgebra ℚ (EdgePair V) := fun e ↦
    Sym2.lift ⟨fun a b ↦ u a + u b, fun _ _ ↦ add_comm _ _⟩ (e : Sym2 V)
  have hf_sum : ∀ e : EdgePair V, f e = ∑ v : V, if v ∈ (e : Sym2 V) then u v else 0 := by
    intro e
    induction e using EdgePair.inductionOn with
    | h hab =>
      rename_i a b
      change u a + u b = _
      have hite : ∀ v : V, (if v ∈ (EdgePair.mk hab : Sym2 V) then u v else 0) =
          (if v = a then u a else 0) + (if v = b then u b else 0) := fun v ↦ by
        by_cases hva : v = a <;> by_cases hvb : v = b
        · exact absurd (hva.symm.trans hvb) hab
        · subst hva; simp [hvb]
        · subst hvb; simp [hva]
        · simp [hva, hvb]
      simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hzero : ∑ e : EdgePair V, z.coeff e • f e = 0 := by
    simp_rw [hf_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hterm : ∀ e : EdgePair V,
        z.coeff e • (if v ∈ (e : Sym2 V) then u v else 0) =
          (if v ∈ (e : Sym2 V) then z.coeff e else 0) • u v := fun e ↦ by split_ifs <;> simp
    simp_rw [hterm, ← Finset.sum_smul]
    rw [(mem_zeroDegreeEdgeSubmodule_iff ℚ).mp hz v, zero_smul]
  have hz_decomp : z = ∑ e : EdgePair V, z.coeff e • (MonoidAlgebra.single e 1 - f e) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, hzero, sub_zero]
    ext e
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single e]
    · simp
    · intro e' _ he'; simp [MonoidAlgebra.coeff_single, he']
    · intro h; exact absurd (Finset.mem_univ e) h
  rw [hz_decomp]
  refine Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ ?_
  induction e using EdgePair.inductionOn with
  | h hab => exact hedge hab

end AlternatingFourCycles

/-! ### 4. Explicit $\mathbb{Q}$-equivalence with the Specht module $S^{(n+2, 2)}$ -/

section RationalSpecht

private lemma exists_perm_extend {α : Type*} {s : Finset α}
    (σ : Equiv.Perm α) {u v : α} (hu : ∀ x ∈ s, x ≠ u) (hv : ∀ x ∈ s, σ x ≠ v) :
    ∃ τ : Equiv.Perm α, (∀ x ∈ s, τ x = σ x) ∧ τ u = v := by
  classical
  exact ⟨Equiv.swap (σ u) v * σ, fun x hx ↦ by
      rw [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (σ.injective.ne (hu x hx)) (hv x hx)],
    by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]⟩

private lemma exists_perm_map_four {α : Type*} {a₀ b₀ c₀ d₀ a b c d : α}
    (hab₀ : a₀ ≠ b₀) (hac₀ : a₀ ≠ c₀) (had₀ : a₀ ≠ d₀)
    (hbc₀ : b₀ ≠ c₀) (hbd₀ : b₀ ≠ d₀) (hcd₀ : c₀ ≠ d₀)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm α, σ a₀ = a ∧ σ b₀ = b ∧ σ c₀ = c ∧ σ d₀ = d := by
  classical
  let σ₁ : Equiv.Perm α := Equiv.swap a₀ a
  have h1a : σ₁ a₀ = a := Equiv.swap_apply_left a₀ a
  obtain ⟨σ₂, h2, h2b⟩ := exists_perm_extend (s := {a₀}) σ₁
    (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hab₀)
    (fun x hx ↦ by rw [Finset.mem_singleton.mp hx, h1a]; exact hab)
  have h2a : σ₂ a₀ = a := (h2 a₀ (Finset.mem_singleton_self _)).trans h1a
  obtain ⟨σ₃, h3, h3c⟩ := exists_perm_extend (s := {a₀, b₀}) σ₂
    (fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hac₀
      · rw [Finset.mem_singleton.mp hx]; exact hbc₀)
    (fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [h2a]; exact hac
      · rw [Finset.mem_singleton.mp hx, h2b]; exact hbc)
  have h3a : σ₃ a₀ = a := (h3 a₀ (by simp)).trans h2a
  have h3b : σ₃ b₀ = b := (h3 b₀ (by simp)).trans h2b
  obtain ⟨σ₄, h4, h4d⟩ := exists_perm_extend (s := {a₀, b₀, c₀}) σ₃
    (fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact had₀
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hbd₀
        · rw [Finset.mem_singleton.mp hx]; exact hcd₀)
    (fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [h3a]; exact had
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [h3b]; exact hbd
        · rw [Finset.mem_singleton.mp hx, h3c]; exact hcd)
  exact ⟨σ₄, (h4 a₀ (by simp)).trans h3a, (h4 b₀ (by simp)).trans h3b,
    (h4 c₀ (by simp)).trans h3c, h4d⟩

section TwoRowDiagram

variable {μ : YoungDiagram}

private lemma mem_cells_twoRow (h1 : μ.rowLen 1 = 2) {r c : ℕ} (hr : r ≤ 1) (hc : c ≤ 1) :
    ((r, c) : ℕ × ℕ) ∈ μ.cells := by
  have h0 := μ.rowLen_anti 0 1 (by omega)
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl <;> omega

private def cellVal (h1 : μ.rowLen 1 = 2) (r c : ℕ) (hr : r ≤ 1) (hc : c ≤ 1)
    (t : TauCeti.YoungTableau μ) : Fin μ.card :=
  t ⟨(r, c), mem_cells_twoRow h1 hr hc⟩

private lemma cellVal_ne (h1 : μ.rowLen 1 = 2) (r₁ c₁ r₂ c₂ : ℕ)
    (hr₁ : r₁ ≤ 1) (hc₁ : c₁ ≤ 1) (hr₂ : r₂ ≤ 1) (hc₂ : c₂ ≤ 1)
    (hne : (r₁, c₁) ≠ (r₂, c₂)) (t : TauCeti.YoungTableau μ) :
    cellVal h1 r₁ c₁ hr₁ hc₁ t ≠ cellVal h1 r₂ c₂ hr₂ hc₂ t :=
  t.injective.ne fun h ↦ hne (congrArg Subtype.val h)

private lemma cellVal_relabel (h1 : μ.rowLen 1 = 2) (r c : ℕ) (hr : r ≤ 1) (hc : c ≤ 1)
    (σ : Equiv.Perm (Fin μ.card)) (t : TauCeti.YoungTableau μ) :
    cellVal h1 r c hr hc (TauCeti.YoungTableau.relabel σ t) = σ (cellVal h1 r c hr hc t) :=
  TauCeti.YoungTableau.relabel_apply σ t _

private def secondRowPair (h1 : μ.rowLen 1 = 2) (t : TauCeti.YoungTableau μ) :
    EdgePair (Fin μ.card) :=
  EdgePair.mk (cellVal_ne h1 1 0 1 1 (by omega) (by omega) (by omega) (by omega) (by decide) t)

private lemma secondRowPair_relabel (h1 : μ.rowLen 1 = 2) (σ : Equiv.Perm (Fin μ.card))
    (t : TauCeti.YoungTableau μ) :
    secondRowPair h1 (TauCeti.YoungTableau.relabel σ t) = σ • secondRowPair h1 t :=
  EdgePair.ext (by simp [secondRowPair, cellVal_relabel])

private lemma rowIndex_le_one_of_rowLen_two (h2 : μ.rowLen 2 = 0)
    (t : TauCeti.YoungTableau μ) (k : Fin μ.card) :
    TauCeti.YoungTableau.rowIndex t k ≤ 1 := by
  by_contra hk
  have hmem := TauCeti.YoungTableau.rowIndex_colIndex_mem t k
  rw [YoungDiagram.mem_iff_lt_rowLen] at hmem
  have := μ.rowLen_anti 2 (TauCeti.YoungTableau.rowIndex t k) (by omega)
  omega

private lemma rowIndex_eq_one_iff_mem_secondRowPair (h1 : μ.rowLen 1 = 2)
    (t : TauCeti.YoungTableau μ) (k : Fin μ.card) :
    TauCeti.YoungTableau.rowIndex t k = 1 ↔ k ∈ (secondRowPair h1 t : Sym2 (Fin μ.card)) := by
  rw [secondRowPair, EdgePair.coe_mk, Sym2.mem_iff]
  constructor
  · intro hr
    have hc := TauCeti.YoungTableau.colIndex_lt_rowLen t k
    rw [hr, h1] at hc
    rcases (by omega : TauCeti.YoungTableau.colIndex t k = 0 ∨
        TauCeti.YoungTableau.colIndex t k = 1) with hcol | hcol
    · exact Or.inl (TauCeti.YoungTableau.rowIndex_colIndex_injective t (by
        simp [cellVal, TauCeti.YoungTableau.rowIndex_apply,
          TauCeti.YoungTableau.colIndex_apply, hr, hcol]))
    · exact Or.inr (TauCeti.YoungTableau.rowIndex_colIndex_injective t (by
        simp [cellVal, TauCeti.YoungTableau.rowIndex_apply,
          TauCeti.YoungTableau.colIndex_apply, hr, hcol]))
  · rintro (rfl | rfl) <;> exact TauCeti.YoungTableau.rowIndex_apply t _

private lemma tabloid_eq_iff_secondRowPair_eq (h1 : μ.rowLen 1 = 2) (h2 : μ.rowLen 2 = 0)
    {t u : TauCeti.YoungTableau μ} :
    TauCeti.YoungTableau.tabloid t = TauCeti.YoungTableau.tabloid u ↔
      secondRowPair h1 t = secondRowPair h1 u := by
  rw [TauCeti.YoungTableau.tabloid_eq_iff_rowIndex_eq]
  constructor
  · intro h
    apply EdgePair.ext
    ext k
    rw [← rowIndex_eq_one_iff_mem_secondRowPair h1 t,
      ← rowIndex_eq_one_iff_mem_secondRowPair h1 u, h]
  · intro h
    funext k
    have ht := rowIndex_le_one_of_rowLen_two h2 t k
    have hu := rowIndex_le_one_of_rowLen_two h2 u k
    have hiff : TauCeti.YoungTableau.rowIndex t k = 1 ↔
        TauCeti.YoungTableau.rowIndex u k = 1 := by
      rw [rowIndex_eq_one_iff_mem_secondRowPair h1 t,
        rowIndex_eq_one_iff_mem_secondRowPair h1 u, h]
    omega

private lemma mem_colSubgroup_twoRow_iff (h1 : μ.rowLen 1 = 2) (h2 : μ.rowLen 2 = 0)
    (t : TauCeti.YoungTableau μ) (σ : Equiv.Perm (Fin μ.card)) :
    σ ∈ TauCeti.YoungTableau.colSubgroup t ↔
      σ = 1 ∨ σ = Equiv.swap (cellVal h1 0 0 (by omega) (by omega) t)
          (cellVal h1 1 0 (by omega) (by omega) t) ∨
        σ = Equiv.swap (cellVal h1 0 1 (by omega) (by omega) t)
          (cellVal h1 1 1 (by omega) (by omega) t) ∨
        σ = Equiv.swap (cellVal h1 0 0 (by omega) (by omega) t)
          (cellVal h1 1 0 (by omega) (by omega) t) *
          Equiv.swap (cellVal h1 0 1 (by omega) (by omega) t)
            (cellVal h1 1 1 (by omega) (by omega) t) := by
  set c := cellVal h1 0 0 (by omega) (by omega) t
  set d := cellVal h1 0 1 (by omega) (by omega) t
  set a := cellVal h1 1 0 (by omega) (by omega) t
  set b := cellVal h1 1 1 (by omega) (by omega) t
  have hca : c ≠ a :=
    cellVal_ne h1 0 0 1 0 (by omega) (by omega) (by omega) (by omega) (by decide) t
  have hdb : d ≠ b :=
    cellVal_ne h1 0 1 1 1 (by omega) (by omega) (by omega) (by omega) (by decide) t
  have hcd : c ≠ d :=
    cellVal_ne h1 0 0 0 1 (by omega) (by omega) (by omega) (by omega) (by decide) t
  have hcb : c ≠ b :=
    cellVal_ne h1 0 0 1 1 (by omega) (by omega) (by omega) (by omega) (by decide) t
  have had : a ≠ d :=
    cellVal_ne h1 1 0 0 1 (by omega) (by omega) (by omega) (by omega) (by decide) t
  have hab : a ≠ b :=
    cellVal_ne h1 1 0 1 1 (by omega) (by omega) (by omega) (by omega) (by decide) t
  have hc0 : TauCeti.YoungTableau.colIndex t c = 0 := TauCeti.YoungTableau.colIndex_apply t _
  have ha0 : TauCeti.YoungTableau.colIndex t a = 0 := TauCeti.YoungTableau.colIndex_apply t _
  have hd1 : TauCeti.YoungTableau.colIndex t d = 1 := TauCeti.YoungTableau.colIndex_apply t _
  have hb1 : TauCeti.YoungTableau.colIndex t b = 1 := TauCeti.YoungTableau.colIndex_apply t _
  have hcol0 : ∀ k, TauCeti.YoungTableau.colIndex t k = 0 ↔ k = c ∨ k = a := fun k ↦
    ⟨fun hk ↦ by
      have hr := rowIndex_le_one_of_rowLen_two h2 t k
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with hr | hr
      · exact Or.inl (TauCeti.YoungTableau.rowIndex_colIndex_injective t (by
          simp [c, cellVal, TauCeti.YoungTableau.rowIndex_apply,
            TauCeti.YoungTableau.colIndex_apply, hr, hk]))
      · exact Or.inr (TauCeti.YoungTableau.rowIndex_colIndex_injective t (by
          simp [a, cellVal, TauCeti.YoungTableau.rowIndex_apply,
            TauCeti.YoungTableau.colIndex_apply, hr, hk])),
     fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
  have hcol1 : ∀ k, TauCeti.YoungTableau.colIndex t k = 1 ↔ k = d ∨ k = b := fun k ↦
    ⟨fun hk ↦ by
      have hr := rowIndex_le_one_of_rowLen_two h2 t k
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with hr | hr
      · exact Or.inl (TauCeti.YoungTableau.rowIndex_colIndex_injective t (by
          simp [d, cellVal, TauCeti.YoungTableau.rowIndex_apply,
            TauCeti.YoungTableau.colIndex_apply, hr, hk]))
      · exact Or.inr (TauCeti.YoungTableau.rowIndex_colIndex_injective t (by
          simp [b, cellVal, TauCeti.YoungTableau.rowIndex_apply,
            TauCeti.YoungTableau.colIndex_apply, hr, hk])),
     fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
  have hfix_of_mem : ∀ {π : Equiv.Perm (Fin μ.card)},
      (∀ k, TauCeti.YoungTableau.colIndex t (π k) = TauCeti.YoungTableau.colIndex t k) →
      ∀ k, k ≠ c → k ≠ a → k ≠ d → k ≠ b → π k = k := by
    intro π hπ k hkc hka hkd hkb
    have hk0 : TauCeti.YoungTableau.colIndex t k ≠ 0 := fun h ↦ by
      rcases (hcol0 k).mp h with rfl | rfl <;> contradiction
    have hk1 : TauCeti.YoungTableau.colIndex t k ≠ 1 := fun h ↦ by
      rcases (hcol1 k).mp h with rfl | rfl <;> contradiction
    have hrow : ∀ j, TauCeti.YoungTableau.colIndex t j ≠ 0 →
        TauCeti.YoungTableau.colIndex t j ≠ 1 → TauCeti.YoungTableau.rowIndex t j = 0 := by
      intro j hj0 hj1
      have hr := rowIndex_le_one_of_rowLen_two h2 t j
      have hc := TauCeti.YoungTableau.colIndex_lt_rowLen t j
      by_contra hr0
      have hr1 : TauCeti.YoungTableau.rowIndex t j = 1 := by omega
      rw [hr1, h1] at hc; omega
    exact TauCeti.YoungTableau.rowIndex_colIndex_injective t (Prod.ext
      (by dsimp only; rw [hrow k hk0 hk1,
        hrow (π k) (by rw [hπ k]; exact hk0) (by rw [hπ k]; exact hk1)]) (hπ k))
  have hswap0 : ∀ k, TauCeti.YoungTableau.colIndex t (Equiv.swap c a k) =
      TauCeti.YoungTableau.colIndex t k := fun k ↦ by
    rcases eq_or_ne k c with rfl | hkc
    · rw [Equiv.swap_apply_left, ha0, hc0]
    · rcases eq_or_ne k a with rfl | hka
      · rw [Equiv.swap_apply_right, hc0, ha0]
      · rw [Equiv.swap_apply_of_ne_of_ne hkc hka]
  have hswap1 : ∀ k, TauCeti.YoungTableau.colIndex t (Equiv.swap d b k) =
      TauCeti.YoungTableau.colIndex t k := fun k ↦ by
    rcases eq_or_ne k d with rfl | hkd
    · rw [Equiv.swap_apply_left, hb1, hd1]
    · rcases eq_or_ne k b with rfl | hkb
      · rw [Equiv.swap_apply_right, hd1, hb1]
      · rw [Equiv.swap_apply_of_ne_of_ne hkd hkb]
  have hswap01 : ∀ k, TauCeti.YoungTableau.colIndex t ((Equiv.swap c a * Equiv.swap d b) k) =
      TauCeti.YoungTableau.colIndex t k := fun k ↦ by rw [Equiv.Perm.mul_apply, hswap0, hswap1]
  rw [TauCeti.YoungTableau.mem_colSubgroup]
  constructor
  · intro hσ
    have heq : ∀ {τ : Equiv.Perm (Fin μ.card)},
        (∀ k, TauCeti.YoungTableau.colIndex t (τ k) = TauCeti.YoungTableau.colIndex t k) →
        σ c = τ c → σ a = τ a → σ d = τ d → σ b = τ b → σ = τ := by
      intro τ hτ h1c h1a h1d h1b
      refine Equiv.ext fun k ↦ ?_
      rcases eq_or_ne k c with rfl | hkc
      · exact h1c
      · rcases eq_or_ne k a with rfl | hka
        · exact h1a
        · rcases eq_or_ne k d with rfl | hkd
          · exact h1d
          · rcases eq_or_ne k b with rfl | hkb
            · exact h1b
            · rw [hfix_of_mem hσ k hkc hka hkd hkb, hfix_of_mem hτ k hkc hka hkd hkb]
    have hcases : (σ c = c ∧ σ a = a ∨ σ c = a ∧ σ a = c) ∧
        (σ d = d ∧ σ b = b ∨ σ d = b ∧ σ b = d) := by
      constructor
      · rcases (hcol0 (σ c)).mp (by rw [hσ c, hc0]) with h1' | h1' <;>
          rcases (hcol0 (σ a)).mp (by rw [hσ a, ha0]) with h2' | h2'
        · exact absurd (σ.injective (h1'.trans h2'.symm)) hca
        · exact Or.inl ⟨h1', h2'⟩
        · exact Or.inr ⟨h1', h2'⟩
        · exact absurd (σ.injective (h1'.trans h2'.symm)) hca
      · rcases (hcol1 (σ d)).mp (by rw [hσ d, hd1]) with h1' | h1' <;>
          rcases (hcol1 (σ b)).mp (by rw [hσ b, hb1]) with h2' | h2'
        · exact absurd (σ.injective (h1'.trans h2'.symm)) hdb
        · exact Or.inl ⟨h1', h2'⟩
        · exact Or.inr ⟨h1', h2'⟩
        · exact absurd (σ.injective (h1'.trans h2'.symm)) hdb
    rcases hcases with ⟨⟨h1c, h1a⟩ | ⟨h1c, h1a⟩, ⟨h1d, h1b⟩ | ⟨h1d, h1b⟩⟩
    · exact Or.inl (heq (fun _ ↦ rfl) h1c h1a h1d h1b)
    · exact Or.inr (Or.inr (Or.inl (heq hswap1
        (h1c.trans (Equiv.swap_apply_of_ne_of_ne hcd hcb).symm)
        (h1a.trans (Equiv.swap_apply_of_ne_of_ne had hab).symm)
        (by simp [h1d]) (by simp [h1b]))))
    · exact Or.inr (Or.inl (heq hswap0 (by simp [h1c]) (by simp [h1a])
        (h1d.trans (Equiv.swap_apply_of_ne_of_ne hcd.symm had.symm).symm)
        (h1b.trans (Equiv.swap_apply_of_ne_of_ne hcb.symm hab.symm).symm)))
    · exact Or.inr (Or.inr (Or.inr (heq hswap01
        (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hcd hcb,
          Equiv.swap_apply_left, h1c])
        (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne had hab,
          Equiv.swap_apply_right, h1a])
        (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hcb.symm hab.symm, h1d])
        (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hcd.symm had.symm, h1b]))))
  · rintro (rfl | rfl | rfl | rfl) k
    · rfl
    · exact hswap0 k
    · exact hswap1 k
    · exact hswap01 k

private noncomputable def twoRowTabloidEquiv (h1 : μ.rowLen 1 = 2) (h2 : μ.rowLen 2 = 0) :
    (Equiv.Perm (Fin μ.card) ⧸ TauCeti.youngSubgroup (TauCeti.shapePartition μ)) ≃
      EdgePair (Fin μ.card) := by
  let f : (Equiv.Perm (Fin μ.card) ⧸ TauCeti.youngSubgroup (TauCeti.shapePartition μ)) →
      EdgePair (Fin μ.card) := fun X ↦
    secondRowPair h1 (TauCeti.YoungTableau.tabloid_surjective X).choose
  have hf_tab : ∀ t : TauCeti.YoungTableau μ,
      f (TauCeti.YoungTableau.tabloid t) = secondRowPair h1 t := fun t ↦
    (tabloid_eq_iff_secondRowPair_eq h1 h2).mp
      (TauCeti.YoungTableau.tabloid_surjective (TauCeti.YoungTableau.tabloid t)).choose_spec
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro X Y hXY
    obtain ⟨t, rfl⟩ := TauCeti.YoungTableau.tabloid_surjective X
    obtain ⟨u, rfl⟩ := TauCeti.YoungTableau.tabloid_surjective Y
    rw [hf_tab, hf_tab] at hXY
    exact (tabloid_eq_iff_secondRowPair_eq h1 h2).mpr hXY
  · intro e
    obtain ⟨t₀⟩ := TauCeti.YoungTableau.nonempty μ
    induction e using EdgePair.inductionOn with
    | h hxy =>
      rename_i x y
      let a₀ := cellVal h1 1 0 (by omega) (by omega) t₀
      let b₀ := cellVal h1 1 1 (by omega) (by omega) t₀
      have hab₀ : a₀ ≠ b₀ :=
        cellVal_ne h1 1 0 1 1 (by omega) (by omega) (by omega) (by omega) (by decide) t₀
      let σ₁ : Equiv.Perm (Fin μ.card) := Equiv.swap a₀ x
      have h1a : σ₁ a₀ = x := Equiv.swap_apply_left a₀ x
      obtain ⟨σ, hσa', hσb⟩ := exists_perm_extend (s := {a₀}) σ₁
        (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact hab₀)
        (fun z hz ↦ by rw [Finset.mem_singleton.mp hz, h1a]; exact hxy)
      have hσa : σ a₀ = x := (hσa' a₀ (Finset.mem_singleton_self _)).trans h1a
      refine ⟨TauCeti.YoungTableau.tabloid (TauCeti.YoungTableau.relabel σ t₀), ?_⟩
      rw [hf_tab, secondRowPair_relabel]
      exact EdgePair.ext (by change s(σ a₀, σ b₀) = s(x, y); rw [hσa, hσb])

private lemma twoRowTabloidEquiv_tabloid (h1 : μ.rowLen 1 = 2) (h2 : μ.rowLen 2 = 0)
    (t : TauCeti.YoungTableau μ) :
    twoRowTabloidEquiv h1 h2 (TauCeti.YoungTableau.tabloid t) = secondRowPair h1 t := by
  dsimp [twoRowTabloidEquiv]
  exact (tabloid_eq_iff_secondRowPair_eq h1 h2).mp
    (TauCeti.YoungTableau.tabloid_surjective (TauCeti.YoungTableau.tabloid t)).choose_spec

private lemma twoRowTabloidEquiv_smul (h1 : μ.rowLen 1 = 2) (h2 : μ.rowLen 2 = 0)
    (σ : Equiv.Perm (Fin μ.card))
    (X : Equiv.Perm (Fin μ.card) ⧸ TauCeti.youngSubgroup (TauCeti.shapePartition μ)) :
    twoRowTabloidEquiv h1 h2 (σ • X) = σ • twoRowTabloidEquiv h1 h2 X := by
  obtain ⟨t, rfl⟩ := TauCeti.YoungTableau.tabloid_surjective X
  rw [← TauCeti.YoungTableau.tabloid_relabel, twoRowTabloidEquiv_tabloid,
    twoRowTabloidEquiv_tabloid, secondRowPair_relabel]

private noncomputable def twoRowTabloidRepEquiv (h1 : μ.rowLen 1 = 2) (h2 : μ.rowLen 2 = 0) :
    (TauCeti.permutationModule (R := ℚ) (TauCeti.shapePartition μ)).ρ.Equiv
      (Representation.ofMulAction ℚ (Equiv.Perm (Fin μ.card)) (EdgePair (Fin μ.card))) :=
  TauCeti.ofMulActionEquivCongr ℚ (twoRowTabloidEquiv h1 h2) (twoRowTabloidEquiv_smul h1 h2)

private lemma twoRowTabloidRepEquiv_polytabloid (h1 : μ.rowLen 1 = 2) (h2 : μ.rowLen 2 = 0)
    (t : TauCeti.YoungTableau μ) :
    twoRowTabloidRepEquiv h1 h2 (TauCeti.YoungTableau.polytabloid (R := ℚ) t) =
      alternatingFourCycle ℚ
        (cellVal_ne h1 1 0 1 1 (by omega) (by omega) (by omega) (by omega) (by decide) t)
        (cellVal_ne h1 0 0 1 1 (by omega) (by omega) (by omega) (by omega) (by decide) t)
        (cellVal_ne h1 1 0 0 1 (by omega) (by omega) (by omega) (by omega) (by decide) t)
        (cellVal_ne h1 0 0 0 1 (by omega) (by omega) (by omega) (by omega) (by decide) t) := by
  classical
  set c := cellVal h1 0 0 (by omega) (by omega) t
  set d := cellVal h1 0 1 (by omega) (by omega) t
  set a := cellVal h1 1 0 (by omega) (by omega) t
  set b := cellVal h1 1 1 (by omega) (by omega) t
  have hca : c ≠ a :=
    cellVal_ne h1 0 0 1 0 (by omega) (by omega) (by omega) (by omega) (by decide) t
  have hdb : d ≠ b :=
    cellVal_ne h1 0 1 1 1 (by omega) (by omega) (by omega) (by omega) (by decide) t
  have hcd : c ≠ d :=
    cellVal_ne h1 0 0 0 1 (by omega) (by omega) (by omega) (by omega) (by decide) t
  have hcb : c ≠ b :=
    cellVal_ne h1 0 0 1 1 (by omega) (by omega) (by omega) (by omega) (by decide) t
  have had : a ≠ d :=
    cellVal_ne h1 1 0 0 1 (by omega) (by omega) (by omega) (by omega) (by decide) t
  have hab : a ≠ b :=
    cellVal_ne h1 1 0 1 1 (by omega) (by omega) (by omega) (by omega) (by decide) t
  let s₀ : Equiv.Perm (Fin μ.card) := Equiv.swap c a
  let s₁ : Equiv.Perm (Fin μ.card) := Equiv.swap d b
  let q₀ : TauCeti.YoungTableau.colSubgroup t := 1
  let q₁ : TauCeti.YoungTableau.colSubgroup t :=
    ⟨s₀, (mem_colSubgroup_twoRow_iff h1 h2 t s₀).mpr (Or.inr (Or.inl rfl))⟩
  let q₂ : TauCeti.YoungTableau.colSubgroup t :=
    ⟨s₁, (mem_colSubgroup_twoRow_iff h1 h2 t s₁).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let q₃ : TauCeti.YoungTableau.colSubgroup t :=
    ⟨s₀ * s₁, (mem_colSubgroup_twoRow_iff h1 h2 t (s₀ * s₁)).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have huniv : (Finset.univ : Finset (TauCeti.YoungTableau.colSubgroup t)) = {q₀, q₁, q₂, q₃} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Subtype.ext_iff]
    exact (mem_colSubgroup_twoRow_iff h1 h2 t q.1).mp q.2
  have hq0 : (q₀.1 c, q₀.1 d) = (c, d) := rfl
  have hq1 : (q₁.1 c, q₁.1 d) = (a, d) :=
    Prod.ext (Equiv.swap_apply_left c a) (Equiv.swap_apply_of_ne_of_ne hcd.symm had.symm)
  have hq2 : (q₂.1 c, q₂.1 d) = (c, b) :=
    Prod.ext (Equiv.swap_apply_of_ne_of_ne hcd hcb) (Equiv.swap_apply_left d b)
  have hq3 : (q₃.1 c, q₃.1 d) = (a, b) := Prod.ext
    (by rw [show q₃.1 c = s₀ (s₁ c) from rfl, Equiv.swap_apply_of_ne_of_ne hcd hcb,
      Equiv.swap_apply_left])
    (by rw [show q₃.1 d = s₀ (s₁ d) from rfl, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hcb.symm hab.symm])
  have hne : ∀ {x y : TauCeti.YoungTableau.colSubgroup t},
      (x.1 c, x.1 d) ≠ (y.1 c, y.1 d) → x ≠ y := fun h hxy ↦ h (hxy ▸ rfl)
  have h01 : q₀ ≠ q₁ := hne (by rw [hq0, hq1]; simp [hca])
  have h02 : q₀ ≠ q₂ := hne (by rw [hq0, hq2]; simp [hdb])
  have h03 : q₀ ≠ q₃ := hne (by rw [hq0, hq3]; simp [hca])
  have h12 : q₁ ≠ q₂ := hne (by rw [hq1, hq2]; simp [hca.symm])
  have h13 : q₁ ≠ q₃ := hne (by rw [hq1, hq3]; simp [hdb])
  have h23 : q₂ ≠ q₃ := hne (by rw [hq2, hq3]; simp [hca])
  rw [TauCeti.YoungTableau.polytabloid_eq_sum, huniv,
    Finset.sum_insert (by simp [h01, h02, h03]), Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
  simp only [map_add, map_smul, twoRowTabloidRepEquiv, TauCeti.ofMulActionEquivCongr_apply_single,
    twoRowTabloidEquiv_smul, twoRowTabloidEquiv_tabloid]
  have hs0_sign : Equiv.Perm.sign s₀ = -1 := Equiv.Perm.sign_swap hca
  have hs1_sign : Equiv.Perm.sign s₁ = -1 := Equiv.Perm.sign_swap hdb
  have hs01_sign : Equiv.Perm.sign (s₀ * s₁) = 1 := by rw [map_mul, hs0_sign, hs1_sign]; decide
  have he0 : (1 : Equiv.Perm (Fin μ.card)) • secondRowPair h1 t = EdgePair.mk hab :=
    (one_smul _ _).trans (EdgePair.ext rfl)
  have he1 : s₀ • secondRowPair h1 t = EdgePair.mk hcb := EdgePair.ext (by
    change s(s₀ a, s₀ b) = s(c, b)
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hcb.symm hab.symm])
  have he2 : s₁ • secondRowPair h1 t = EdgePair.mk had := EdgePair.ext (by
    change s(s₁ a, s₁ b) = s(a, d)
    rw [Equiv.swap_apply_of_ne_of_ne had hab, Equiv.swap_apply_right])
  have he3 : (s₀ * s₁) • secondRowPair h1 t = EdgePair.mk hcd := EdgePair.ext (by
    change s(s₀ (s₁ a), s₀ (s₁ b)) = s(c, d)
    rw [Equiv.swap_apply_of_ne_of_ne had hab, Equiv.swap_apply_right, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hcd.symm had.symm])
  simp only [q₀, q₁, q₂, q₃, OneMemClass.coe_one, map_one, Units.val_one, Int.cast_one, one_smul,
    hs0_sign, hs1_sign, hs01_sign, Units.val_neg, Int.cast_neg, neg_smul, he0, he1, he2, he3,
    alternatingFourCycle]
  abel

private lemma map_spechtSubrepresentation_eq_zeroDegree
    (h1 : μ.rowLen 1 = 2) (h2 : μ.rowLen 2 = 0) :
    Submodule.map
        ((twoRowTabloidRepEquiv h1 h2).toLinearEquiv :
          (TauCeti.permutationModule (R := ℚ) (TauCeti.shapePartition μ)).V →ₗ[ℚ]
            MonoidAlgebra ℚ (EdgePair (Fin μ.card)))
        (TauCeti.spechtSubrepresentation (R := ℚ) μ).toSubmodule =
      zeroDegreeEdgeSubmodule ℚ (Fin μ.card) := by
  have hspan : Submodule.map
      ((twoRowTabloidRepEquiv h1 h2).toLinearEquiv :
        (TauCeti.permutationModule (R := ℚ) (TauCeti.shapePartition μ)).V →ₗ[ℚ]
          MonoidAlgebra ℚ (EdgePair (Fin μ.card)))
      (TauCeti.spechtSubrepresentation (R := ℚ) μ).toSubmodule = fourCycleSpan (Fin μ.card) := by
    rw [TauCeti.spechtSubrepresentation_toSubmodule, Submodule.map_span]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      change twoRowTabloidRepEquiv h1 h2 (TauCeti.YoungTableau.polytabloid (R := ℚ) t) ∈
        fourCycleSpan (Fin μ.card)
      rw [twoRowTabloidRepEquiv_polytabloid h1 h2 t]
      exact alternatingFourCycle_mem_fourCycleSpan
        (cellVal_ne h1 1 0 1 1 (by omega) (by omega) (by omega) (by omega) (by decide) t)
        (cellVal_ne h1 1 0 0 0 (by omega) (by omega) (by omega) (by omega) (by decide) t)
        (cellVal_ne h1 1 0 0 1 (by omega) (by omega) (by omega) (by omega) (by decide) t)
        (cellVal_ne h1 1 1 0 0 (by omega) (by omega) (by omega) (by omega) (by decide) t)
        (cellVal_ne h1 1 1 0 1 (by omega) (by omega) (by omega) (by omega) (by decide) t)
        (cellVal_ne h1 0 0 0 1 (by omega) (by omega) (by omega) (by omega) (by decide) t)
    · rw [fourCycleSpan, Submodule.span_le]
      rintro _ ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
      obtain ⟨t₀⟩ := TauCeti.YoungTableau.nonempty μ
      obtain ⟨σ, hσa, hσb, hσc, hσd⟩ := exists_perm_map_four
        (cellVal_ne h1 1 0 1 1 (by omega) (by omega) (by omega) (by omega) (by decide) t₀)
        (cellVal_ne h1 1 0 0 0 (by omega) (by omega) (by omega) (by omega) (by decide) t₀)
        (cellVal_ne h1 1 0 0 1 (by omega) (by omega) (by omega) (by omega) (by decide) t₀)
        (cellVal_ne h1 1 1 0 0 (by omega) (by omega) (by omega) (by omega) (by decide) t₀)
        (cellVal_ne h1 1 1 0 1 (by omega) (by omega) (by omega) (by omega) (by decide) t₀)
        (cellVal_ne h1 0 0 0 1 (by omega) (by omega) (by omega) (by omega) (by decide) t₀)
        hab hac had hbc hbd hcd
      let t := TauCeti.YoungTableau.relabel σ t₀
      have h10 : cellVal h1 1 0 (by omega) (by omega) t = a :=
        (cellVal_relabel h1 1 0 _ _ σ t₀).trans hσa
      have h11 : cellVal h1 1 1 (by omega) (by omega) t = b :=
        (cellVal_relabel h1 1 1 _ _ σ t₀).trans hσb
      have h00 : cellVal h1 0 0 (by omega) (by omega) t = c :=
        (cellVal_relabel h1 0 0 _ _ σ t₀).trans hσc
      have h01 : cellVal h1 0 1 (by omega) (by omega) t = d :=
        (cellVal_relabel h1 0 1 _ _ σ t₀).trans hσd
      refine Submodule.subset_span ⟨TauCeti.YoungTableau.polytabloid (R := ℚ) t, ⟨t, rfl⟩, ?_⟩
      change twoRowTabloidRepEquiv h1 h2 (TauCeti.YoungTableau.polytabloid (R := ℚ) t) = _
      rw [twoRowTabloidRepEquiv_polytabloid h1 h2 t]
      dsimp only [alternatingFourCycle]
      have mk_eq : ∀ {x y x' y' : Fin μ.card} (hxy : x ≠ y) (hxy' : x' ≠ y'),
          x = x' → y = y' →
          MonoidAlgebra.single (EdgePair.mk hxy) (1 : ℚ) =
            MonoidAlgebra.single (EdgePair.mk hxy') 1 := fun _ _ hx hy ↦
        congrArg (MonoidAlgebra.single · 1) (EdgePair.ext (by simp [hx, hy]))
      rw [mk_eq _ hab h10 h11, mk_eq _ hbc.symm h00 h11, mk_eq _ had h10 h01, mk_eq _ hcd h00 h01]
  rw [hspan]
  obtain ⟨t₀⟩ := TauCeti.YoungTableau.nonempty μ
  exact le_antisymm fourCycleSpan_le_zeroDegree
    (zeroDegreeEdgeSubmodule_le_fourCycleSpan
      (cellVal_ne h1 0 0 0 1 (by omega) (by omega) (by omega) (by omega) (by decide) t₀)
      (cellVal_ne h1 0 0 1 0 (by omega) (by omega) (by omega) (by omega) (by decide) t₀)
      (cellVal_ne h1 0 1 1 0 (by omega) (by omega) (by omega) (by omega) (by decide) t₀))

private noncomputable def zeroDegreeEdgeEquivSpechtSubrep (h1 : μ.rowLen 1 = 2)
    (h2 : μ.rowLen 2 = 0) :
    (zeroDegreeEdgeSubrepresentation ℚ (Fin μ.card)).toRepresentation.Equiv
      (TauCeti.spechtSubrepresentation (R := ℚ) μ).toRepresentation :=
  (Representation.Equiv.mk
    (LinearEquiv.ofSubmodules (twoRowTabloidRepEquiv h1 h2).toLinearEquiv _ _
      (map_spechtSubrepresentation_eq_zeroDegree h1 h2))
    fun σ ↦ LinearMap.ext fun v ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.ofSubmodules_apply,
        Subrepresentation.toRepresentation_apply, LinearMap.coe_restrict_apply,
        Representation.Equiv.toLinearEquiv_apply]
      exact LinearMap.congr_fun ((twoRowTabloidRepEquiv h1 h2).isIntertwining' σ) v).symm

private noncomputable def permutationModuleEquivEdgeSpaceOfCard {N : ℕ} {μ : YoungDiagram}
    (ν : N.Partition) (h1 : μ.rowLen 1 = 2) (h2 : μ.rowLen 2 = 0)
    (hN : μ.card = N) (hν : μ = YoungDiagram.ofPartition ν) :
    (TauCeti.permutationModule (R := ℚ) ν).ρ.Equiv
      (Representation.ofMulAction ℚ (Equiv.Perm (Fin N)) (EdgePair (Fin N))) := by
  subst hN
  have hshape : TauCeti.shapePartition μ = ν :=
    YoungDiagram.ofPartition_injective ((TauCeti.ofPartition_shapePartition μ).trans hν)
  subst hshape
  exact twoRowTabloidRepEquiv h1 h2

private noncomputable def zeroDegreeEdgeEquivSpechtSubrepOfCard {N : ℕ} {μ : YoungDiagram}
    (h1 : μ.rowLen 1 = 2) (h2 : μ.rowLen 2 = 0) (hN : μ.card = N) :
    (zeroDegreeEdgeSubrepresentation ℚ (Fin N)).toRepresentation.Equiv
      ((TauCeti.spechtSubrepresentation (R := ℚ) μ).toRepresentation.comp
        (finCongr hN.symm).permCongrHom.toMonoidHom) := by
  subst hN
  exact zeroDegreeEdgeEquivSpechtSubrep h1 h2

end TwoRowDiagram

/-- Explicit `ℚ`-representation isomorphism between the Young permutation module
`M^{(n+2, 2)}` and the edge permutation representation on `EdgePair (Fin (n + 4))`. -/
noncomputable def permutationModuleEquivEdgeSpaceℚ (n : ℕ) :
    (TauCeti.permutationModule (R := ℚ) (Nat.Partition.twoSecondRow n)).ρ.Equiv
      (Representation.ofMulAction ℚ (Equiv.Perm (Fin (n + 4))) (EdgePair (Fin (n + 4)))) :=
  permutationModuleEquivEdgeSpaceOfCard (Nat.Partition.twoSecondRow n)
    (Nat.Partition.rowLen_ofPartition_twoSecondRow_one n)
    (Nat.Partition.rowLen_ofPartition_twoSecondRow_two n)
    (YoungDiagram.card_ofPartition _) rfl

/-- Explicit `ℚ`-representation isomorphism between the zero-degree edge subrepresentation
`W_{Fin (n + 4)}(ℚ)` and the Specht module `S^{(n+2, 2)}`. -/
noncomputable def zeroDegreeEdgeEquivSpechtModuleℚ (n : ℕ) :
    (zeroDegreeEdgeSubrepresentation ℚ (Fin (n + 4))).toRepresentation.Equiv
      (TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoSecondRow n)).ρ :=
  zeroDegreeEdgeEquivSpechtSubrepOfCard
    (Nat.Partition.rowLen_ofPartition_twoSecondRow_one n)
    (Nat.Partition.rowLen_ofPartition_twoSecondRow_two n)
    (YoungDiagram.card_ofPartition _)

end RationalSpecht

/-! ### 5. Complex `FDRep` isomorphisms, irreducibility, and edge-space decomposition -/

section ComplexFDRep

private noncomputable def baseChangeRepEquiv {R S G M N : Type*}
    [CommSemiring R] [CommRing S] [Algebra R S] [Monoid G]
    [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N]
    {ρ : Representation R G M} {σ : Representation S G N}
    (f : M →ₗ[R] N) (hf : IsBaseChange S f)
    (hcomm : ∀ g m, f (ρ g m) = σ g (f m)) :
    (Representation.baseChange S ρ).Equiv σ :=
  Representation.Equiv.mk hf.equiv fun g ↦ LinearMap.ext fun x ↦
    TensorProduct.inductionOn x
      (fun s m ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.baseChange_apply,
          LinearMap.baseChange_tmul, IsBaseChange.equiv_tmul, map_smul, hcomm])
      (fun x y hx hy ↦ by simp only [LinearMap.comp_apply, map_add, hx, hy])

private noncomputable def fdRepProdIsoBiprod.{u, v} {k V W : Type u} {G : Type v}
    [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    (ρ : Representation k G V) (σ : Representation k G W) :
    FDRep.of (ρ.prod σ) ≅ FDRep.of ρ ⊞ FDRep.of σ := by
  let p₁ : FDRep.of (ρ.prod σ) ⟶ FDRep.of ρ :=
    { hom := FGModuleCat.ofHom (LinearMap.fst k V W)
      comm := fun _ ↦ FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) }
  let p₂ : FDRep.of (ρ.prod σ) ⟶ FDRep.of σ :=
    { hom := FGModuleCat.ofHom (LinearMap.snd k V W)
      comm := fun _ ↦ FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) }
  let i₁ : FDRep.of ρ ⟶ FDRep.of (ρ.prod σ) :=
    { hom := FGModuleCat.ofHom (LinearMap.inl k V W)
      comm := fun g ↦ FGModuleCat.hom_ext (LinearMap.ext fun v ↦ by
        change (ρ g v, (0 : W)) = (ρ g v, σ g 0); simp) }
  let i₂ : FDRep.of σ ⟶ FDRep.of (ρ.prod σ) :=
    { hom := FGModuleCat.ofHom (LinearMap.inr k V W)
      comm := fun g ↦ FGModuleCat.hom_ext (LinearMap.ext fun w ↦ by
        change ((0 : V), σ g w) = (ρ g 0, σ g w); simp) }
  have hi₁p₁ : i₁ ≫ p₁ = 𝟙 (FDRep.of ρ) :=
    Action.hom_ext _ _ (FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
  have hi₁p₂ : i₁ ≫ p₂ = 0 :=
    Action.hom_ext _ _ (FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
  have hi₂p₁ : i₂ ≫ p₁ = 0 :=
    Action.hom_ext _ _ (FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
  have hi₂p₂ : i₂ ≫ p₂ = 𝟙 (FDRep.of σ) :=
    Action.hom_ext _ _ (FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
  have htot : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 (FDRep.of (ρ.prod σ)) :=
    Action.hom_ext _ _ (FGModuleCat.hom_ext (LinearMap.ext fun ⟨v, w⟩ ↦ by
      change (v, (0 : W)) + ((0 : V), w) = (v, w); simp))
  exact
    { hom := biprod.lift p₁ p₂
      inv := biprod.desc i₁ i₂
      hom_inv_id := by rw [biprod.lift_desc, htot]
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp [Category.assoc, hi₁p₁, hi₁p₂, hi₂p₁, hi₂p₂] }

private noncomputable def repEquivToFDRepIso.{u, v} {k V W : Type u} {G : Type v}
    [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) :
    FDRep.of ρ ≅ FDRep.of σ :=
  e.toLinearEquiv.toFDRepIso fun g x ↦ LinearMap.congr_fun (e.isIntertwining' g) x

/-- Complex `FDRep` isomorphism identifying the zero-degree edge representation on `Fin (n + 4)`
with the complex Specht module `TauCeti.spechtModuleℂ (Nat.Partition.twoSecondRow n)`. -/
noncomputable def zeroDegreeEdgeFDRepIsoSpechtModuleℂ (n : ℕ) :
    FDRep.of (zeroDegreeEdgeSubrepresentation ℂ (Fin (n + 4))).toRepresentation ≅
      TauCeti.spechtModuleℂ (Nat.Partition.twoSecondRow n) := by
  rw [TauCeti.spechtModuleℂ_def]
  let eBC := baseChangeRepEquiv (zeroDegreeEdgeScalarMap ℚ ℂ (Fin (n + 4)))
    (isBaseChange_zeroDegreeEdgeScalarMap ℂ (Fin (n + 4)))
    (zeroDegreeEdgeScalarMap_action ℚ ℂ (Fin (n + 4)))
  exact repEquivToFDRepIso (eBC.symm.trans ((zeroDegreeEdgeEquivSpechtModuleℚ n).baseChange ℂ))

private noncomputable def zeroDegreeEdgeFDRepIsoSpechtModuleℂOfEq {n m : ℕ} (h : m + 4 = n)
    (hn : 4 ≤ n) :
    FDRep.of (zeroDegreeEdgeSubrepresentation ℂ (Fin n)).toRepresentation ≅
      TauCeti.spechtModuleℂ (Nat.Partition.twoSecondRowOfLe n hn) := by
  subst h
  have hp : Nat.Partition.twoSecondRowOfLe (m + 4) hn = Nat.Partition.twoSecondRow m := by
    apply Nat.Partition.ext; simp
  rw [hp]
  exact zeroDegreeEdgeFDRepIsoSpechtModuleℂ m

/-- Complex `FDRep` isomorphism identifying `zeroDegreeEdgeSubrepresentation ℂ (Fin n)` with
`TauCeti.spechtModuleℂ (Nat.Partition.twoSecondRowOfLe n hn)` for all `4 ≤ n`. -/
noncomputable def zeroDegreeEdgeFDRepIsoSpechtModuleℂOfLe {n : ℕ} (hn : 4 ≤ n) :
    FDRep.of (zeroDegreeEdgeSubrepresentation ℂ (Fin n)).toRepresentation ≅
      TauCeti.spechtModuleℂ (Nat.Partition.twoSecondRowOfLe n hn) :=
  zeroDegreeEdgeFDRepIsoSpechtModuleℂOfEq (m := n - 4) (by omega) hn

/-- The complex zero-degree edge representation on `Fin (n + 4)` is irreducible. -/
theorem isIrreducible_zeroDegreeEdgeSubrepresentationℂ (n : ℕ) :
    (zeroDegreeEdgeSubrepresentation ℂ (Fin (n + 4))).toRepresentation.IsIrreducible := by
  have hsimple :
      Simple (FDRep.of (zeroDegreeEdgeSubrepresentation ℂ (Fin (n + 4))).toRepresentation) :=
    Simple.of_iso (zeroDegreeEdgeFDRepIsoSpechtModuleℂ n)
  exact (FDRep.simple_iff_isIrreducible _).mp hsimple

/-- Complete irreducible decomposition of the complex edge permutation representation on
`Fin (n + 4)` into Specht modules:
$\mathbb{C}[\mathrm{EdgePair}(\mathrm{Fin}(n+4))] \cong S^{(n+4)} \oplus S^{(n+3,1)} \oplus
S^{(n+2,2)}$. -/
noncomputable def edgeSpaceFDRepIsoSpechtModuleℂ (n : ℕ) :
    FDRep.of (Representation.ofMulAction ℂ (Equiv.Perm (Fin (n + 4))) (EdgePair (Fin (n + 4)))) ≅
      (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete (n + 4)) ⊞
        TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.singletonSecondRow (n + 2))) ⊞
      TauCeti.spechtModuleℂ (Nat.Partition.twoSecondRow n) := by
  have hcompl : IsCompl (starSpanSubrepresentation ℂ (Fin (n + 4)))
      (zeroDegreeEdgeSubrepresentation ℂ (Fin (n + 4))) :=
    Subrepresentation.isCompl_toSubmodule.mp
      (isCompl_starSpan_zeroDegreeEdgeSubmodule_of_charZero ℂ (Fin (n + 4)))
  let eStar :=
    (starSpanSubrepresentationEquiv ℂ (Fin (n + 4)) (Ne.isUnit two_ne_zero) (by simp)).symm
  let eSplit :
      (Representation.ofMulAction ℂ (Equiv.Perm (Fin (n + 4))) (EdgePair (Fin (n + 4)))).Equiv
        ((Representation.ofMulAction ℂ (Equiv.Perm (Fin (n + 4))) (Fin (n + 4))).prod
          (zeroDegreeEdgeSubrepresentation ℂ (Fin (n + 4))).toRepresentation) :=
    (Subrepresentation.equivProdOfIsCompl hcompl).trans
      (Representation.Equiv.mk
        (LinearEquiv.prodCongr eStar.toLinearEquiv (LinearEquiv.refl ℂ _))
        fun σ ↦ LinearMap.ext fun ⟨x, y⟩ ↦
          Prod.ext (LinearMap.congr_fun (eStar.isIntertwining' σ) x) rfl)
  let isoEdge := repEquivToFDRepIso eSplit ≪≫ fdRepProdIsoBiprod _ _
  let eAug : (Representation.ofMulAction ℂ (Equiv.Perm (Fin (n + 4))) (Fin (n + 4))).Equiv
      ((Representation.trivial ℂ (Equiv.Perm (Fin (n + 4))) ℂ).prod
        (TauCeti.standardRepresentation ℂ (Fin (n + 4)))) :=
    (TauCeti.ofMulActionEquivProdAugmentation ℂ (Equiv.Perm (Fin (n + 4))) (Fin (n + 4))
      (by rw [isUnit_iff_ne_zero, Fintype.card_fin]; exact Nat.cast_ne_zero.mpr (by omega))).trans
      (Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun σ ↦ by
        rw [TauCeti.toRepresentation_augmentationSubrepresentation]; simp)
  let isoVert := repEquivToFDRepIso eAug ≪≫ fdRepProdIsoBiprod _ _
  let isoTriv : FDRep.of (Representation.trivial ℂ (Equiv.Perm (Fin (n + 4))) ℂ) ≅
      TauCeti.spechtModuleℂ (Nat.Partition.indiscrete (n + 4)) := by
    rw [TauCeti.spechtModuleℂ_def]
    let bTrivℚ := Module.finBasisOfFinrankEq ℚ
      (TauCeti.spechtModule (R := ℚ) (Nat.Partition.indiscrete (n + 4)))
      (TauCeti.finrank_spechtModule_indiscrete (n + 4))
    let eTrivLin : (FDRep.of (Representation.trivial ℂ (Equiv.Perm (Fin (n + 4))) ℂ)) ≃ₗ[ℂ]
        (FDRep.of (Representation.baseChange ℂ
          (TauCeti.spechtModule (R := ℚ) (Nat.Partition.indiscrete (n + 4))).ρ)) :=
      (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm.trans (bTrivℚ.baseChange ℂ).equivFun.symm
    exact eTrivLin.toFDRepIso fun σ _ ↦ by
      have hact : ∀ y : ℂ ⊗[ℚ] (TauCeti.spechtModule (R := ℚ) (Nat.Partition.indiscrete (n + 4))),
          Representation.baseChange ℂ
            (TauCeti.spechtModule (R := ℚ) (Nat.Partition.indiscrete (n + 4))).ρ σ y = y := by
        intro y
        rw [TauCeti.spechtModule_indiscrete_ρ_eq_trivial, Representation.baseChange_apply]
        have h1 : Representation.trivial ℚ (Equiv.Perm (Fin (n + 4)))
            (TauCeti.spechtModule (R := ℚ) (Nat.Partition.indiscrete (n + 4))) σ =
            LinearMap.id := LinearMap.ext fun _ ↦ rfl
        rw [h1, LinearMap.baseChange_id, LinearMap.id_apply]
      exact (hact _).symm
  let isoStd : FDRep.of (TauCeti.standardRepresentation ℂ (Fin (n + 4))) ≅
      TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.singletonSecondRow (n + 2)) := by
    rw [TauCeti.spechtModuleℂ_def]
    let eBC := baseChangeRepEquiv
      (ρ := TauCeti.standardRepresentation ℚ (Fin (n + 4)))
      (σ := TauCeti.standardRepresentation ℂ (Fin (n + 4)))
      (TauCeti.augmentationScalarMap ℚ ℂ (Equiv.Perm (Fin (n + 4))) (Fin (n + 4)))
      (TauCeti.isBaseChange_augmentationScalarMap ℚ ℂ (Equiv.Perm (Fin (n + 4))) (Fin (n + 4)))
      (fun g v ↦ by
        rw [← TauCeti.toRepresentation_augmentationSubrepresentation,
          ← TauCeti.toRepresentation_augmentationSubrepresentation]
        exact TauCeti.augmentationScalarMap_action ℚ ℂ (Equiv.Perm (Fin (n + 4))) (Fin (n + 4)) g v)
    exact repEquivToFDRepIso
      (eBC.symm.trans
        ((TauCeti.standardRepresentationEquivSpechtModuleSingletonSecondRow (n + 2)).baseChange ℂ))
  exact isoEdge ≪≫ biprod.mapIso (isoVert ≪≫ biprod.mapIso isoTriv isoStd)
    (zeroDegreeEdgeFDRepIsoSpechtModuleℂ n)

end ComplexFDRep

/-! ### 6. Exact Specht character formulas for $(n + 2, 2)$ and $(n - 2, 2)$ -/

section SpechtCharacter

/-- Exact Specht character formula for the two-row partition `(n + 2, 2) ⊢ n + 4`:
$\chi^{(n+2,2)}(\sigma) = \binom{f(\sigma)}{2} + c_2(\sigma) - f(\sigma)$. -/
theorem spechtChar_twoSecondRow (n : ℕ) (σ : Equiv.Perm (Fin (n + 4))) :
    TauCeti.spechtChar (Nat.Partition.twoSecondRow n) σ =
      (σ.fixedPointCount.choose 2 : ℤ) + σ.twoCycleCount - σ.fixedPointCount := by
  apply Int.cast_injective (α := ℚ)
  rw [TauCeti.spechtChar_cast, ← FDRep.character_ρ,
    ← Representation.char_iso (zeroDegreeEdgeEquivSpechtModuleℚ n), Representation.character]
  change LinearMap.trace ℚ (zeroDegreeEdgeSubmodule ℚ (Fin (n + 4)))
      ((zeroDegreeEdgeSubrepresentation ℚ (Fin (n + 4))).toRepresentation σ) = _
  rw [trace_zeroDegreeEdgeSubrepresentation ℚ (Fin (n + 4)) (by simp) σ]
  push_cast
  ring

/-- Exact Specht character formula for the two-row partition `(n - 2, 2) ⊢ n` for all `4 ≤ n`:
$\chi^{(n-2,2)}(\sigma) = \binom{f(\sigma)}{2} + c_2(\sigma) - f(\sigma)$. -/
theorem spechtChar_twoSecondRowOfLe {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) :
    TauCeti.spechtChar (Nat.Partition.twoSecondRowOfLe n hn) σ =
      (σ.fixedPointCount.choose 2 : ℤ) + σ.twoCycleCount - σ.fixedPointCount := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
  have hp : Nat.Partition.twoSecondRowOfLe (m + 4) hn = Nat.Partition.twoSecondRow m := by
    apply Nat.Partition.ext; simp
  rw [hp]
  exact spechtChar_twoSecondRow m σ

end SpechtCharacter

end Equiv.Perm
