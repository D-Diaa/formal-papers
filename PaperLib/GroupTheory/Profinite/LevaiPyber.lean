module

public import PaperLib.GroupTheory.Profinite.ProductHaar
public import PaperLib.GroupTheory.Profinite.SplittingRatio
public import PaperLib.GroupTheory.Profinite.TorsionHaar
public import TauCeti.Topology.Algebra.Group.Profinite.ProC

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Separation.Connected
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# The Lévai–Pyber Conjecture, Twisted Splitting Equivalences, and Pro-Solvable Reduction

This module develops the profinite Lévai–Pyber theory over `Group.splittingRatio`,
`Group.classSplittingRatioSup`, `TauCeti.haarProb`, and `TauCeti.IsProC` under standard Lean
axioms:

1. **Named conjectures and open questions (`Group`)**: `LevaiPyberConjecture`,
   `TwistedLevaiPyberConjecture`, `SplittingRatioSupLtOne`, `AllSplittingRatioSupLtOne`,
   `SolvableSplittingRatioSupLtOne`, `HughesThompsonBoundedIndex`,
   `HughesThompsonImpliesSplittingRatioLtOne`, `HughesThompsonPrimeImpliesSplittingRatioLtOne`,
   and `SplittingRatioPrimePowerClosed`.
2. **Pro-`C` Haar density reduction and virtually pro-solvable reduction**:
   `ProfiniteGrp.IsVirtuallyProSolvable`, subgroup permanence, the pro-`C` Haar density bound
   `ProfiniteGrp.haarProb_twistedSolutionSet_le_classSplittingRatioSup` (and its `IsProC` form),
   and `Group.levaiPyber_of_isVirtuallyProSolvable_of_solvableSplittingRatioSupLtOne`.
3. **Full equivalence `SR(n) ↔ TLP(n) ↔ LP(n)`**: `φ`-core coset shrinking from `SR(n)` to
   `TLP(n)`, specialization `φ = 1`, direct coset proof `SR(n) → LP(n)`, universal coprime
   transfer `Group.twistedSolutionSet_pow_eq_univ_of_isUnit`, cyclic-shift witness `(V, σ)`, and
   the countable product-semidirect construction for `LP(n) → SR(n)`.
4. **Hughes–Thompson bound and unconditional base cases (`n = 0, 1, 2`)**: strict bound
   `Group.hughesSubgroup_index_lt_of_splittingRatioSup_lt_one`, `HughesThompsonBoundedIndex`, and
   unconditional results at `n = 0, 1, 2` (using Manning's `c₂ = 3/4`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

universe u

/-! ### 1. Named Conjectures and Open Questions -/

namespace Group

section Conjectures

/-- The **Lévai–Pyber conjecture** at exponent `n`: positive normalized Haar probability of
`x^n = 1` in a profinite group `G` implies a coset `t * H` of an open subgroup whose elements
all have order dividing `n`. -/
def LevaiPyberConjecture (n : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G],
    0 < TauCeti.haarProb G (Monoid.powSolSet n G) →
    ∃ (H : OpenSubgroup G) (t : G), ∀ h ∈ H, orderOf (t * h) ∣ n

/-- Definitional unfolding of `Group.LevaiPyberConjecture`. -/
theorem levaiPyberConjecture_def (n : ℕ) :
    LevaiPyberConjecture.{u} n =
      (∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G],
        0 < TauCeti.haarProb G (Monoid.powSolSet n G) →
        ∃ (H : OpenSubgroup G) (t : G), ∀ h ∈ H, orderOf (t * h) ∣ n) := by rfl

/-- Characterization of `Group.LevaiPyberConjecture`. -/
@[simp, grind =]
theorem levaiPyberConjecture_iff (n : ℕ) :
    LevaiPyberConjecture.{u} n ↔
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G],
        0 < TauCeti.haarProb G (Monoid.powSolSet n G) →
        ∃ (H : OpenSubgroup G) (t : G), ∀ h ∈ H, orderOf (t * h) ∣ n := Iff.rfl

/-- The **twisted Lévai–Pyber conjecture** at exponent `n`: for any profinite group `G` and
continuous automorphism `φ` with `φ^n = 1`, positive Haar probability of `X_{n,φ}(G)` implies
nonempty interior of `X_{n,φ}(G)`. -/
def TwistedLevaiPyberConjecture (n : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G] (φ : TauCeti.ContinuousAut G),
    φ.toMulAut ^ n = 1 →
    0 < TauCeti.haarProb G (twistedSolutionSet G φ.toMulAut.toMonoidHom n) →
    (interior (twistedSolutionSet G φ.toMulAut.toMonoidHom n)).Nonempty

/-- Definitional unfolding of `Group.TwistedLevaiPyberConjecture`. -/
theorem twistedLevaiPyberConjecture_def (n : ℕ) :
    TwistedLevaiPyberConjecture.{u} n =
      (∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
        (φ : TauCeti.ContinuousAut G), φ.toMulAut ^ n = 1 →
        0 < TauCeti.haarProb G (twistedSolutionSet G φ.toMulAut.toMonoidHom n) →
        (interior (twistedSolutionSet G φ.toMulAut.toMonoidHom n)).Nonempty) := by rfl

/-- Characterization of `Group.TwistedLevaiPyberConjecture`. -/
@[simp, grind =]
theorem twistedLevaiPyberConjecture_iff (n : ℕ) :
    TwistedLevaiPyberConjecture.{u} n ↔
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
        (φ : TauCeti.ContinuousAut G), φ.toMulAut ^ n = 1 →
        0 < TauCeti.haarProb G (twistedSolutionSet G φ.toMulAut.toMonoidHom n) →
        (interior (twistedSolutionSet G φ.toMulAut.toMonoidHom n)).Nonempty := Iff.rfl

/-- Predicate stating that `classSplittingRatioSup C n < 1`. -/
def SplittingRatioSupLtOne (C : FiniteGrp.{u} → Prop) (n : ℕ) : Prop :=
  classSplittingRatioSup C n < 1

/-- Definitional unfolding of `Group.SplittingRatioSupLtOne`. -/
theorem splittingRatioSupLtOne_def (C : FiniteGrp.{u} → Prop) (n : ℕ) :
    SplittingRatioSupLtOne C n = (classSplittingRatioSup C n < 1) := by rfl

/-- Characterization of `Group.SplittingRatioSupLtOne`. -/
@[simp, grind =]
theorem splittingRatioSupLtOne_iff (C : FiniteGrp.{u} → Prop) (n : ℕ) :
    SplittingRatioSupLtOne C n ↔ classSplittingRatioSup C n < 1 := Iff.rfl

/-- Predicate stating that `classSplittingRatioSup allFiniteGroups n < 1`. -/
def AllSplittingRatioSupLtOne (n : ℕ) : Prop := SplittingRatioSupLtOne allFiniteGroups.{u} n

/-- Definitional unfolding of `Group.AllSplittingRatioSupLtOne`. -/
theorem allSplittingRatioSupLtOne_def (n : ℕ) :
    AllSplittingRatioSupLtOne.{u} n = (classSplittingRatioSup allFiniteGroups.{u} n < 1) := by rfl

/-- Characterization of `Group.AllSplittingRatioSupLtOne`. -/
@[simp, grind =]
theorem allSplittingRatioSupLtOne_iff (n : ℕ) :
    AllSplittingRatioSupLtOne.{u} n ↔ classSplittingRatioSup allFiniteGroups.{u} n < 1 := Iff.rfl

/-- Predicate stating that `classSplittingRatioSup solvableFiniteGroups n < 1`. -/
def SolvableSplittingRatioSupLtOne (n : ℕ) : Prop :=
  SplittingRatioSupLtOne solvableFiniteGroups.{u} n

/-- Definitional unfolding of `Group.SolvableSplittingRatioSupLtOne`. -/
theorem solvableSplittingRatioSupLtOne_def (n : ℕ) :
    SolvableSplittingRatioSupLtOne.{u} n =
      (classSplittingRatioSup solvableFiniteGroups.{u} n < 1) := by rfl

/-- Characterization of `Group.SolvableSplittingRatioSupLtOne`. -/
@[simp, grind =]
theorem solvableSplittingRatioSupLtOne_iff (n : ℕ) :
    SolvableSplittingRatioSupLtOne.{u} n ↔
      classSplittingRatioSup solvableFiniteGroups.{u} n < 1 := Iff.rfl

/-- Predicate stating that the Hughes–Thompson subgroup `H_n(G)` has uniformly bounded index
whenever `H_n(G) ≠ ⊥` across all finite groups `G` in universe `u`. -/
def HughesThompsonBoundedIndex (n : ℕ) : Prop :=
  ∃ k : ℕ, ∀ (G : Type u) [Group G] [Finite G],
    hughesSubgroup G n ≠ ⊥ → (hughesSubgroup G n).index ≤ k

/-- Definitional unfolding of `Group.HughesThompsonBoundedIndex`. -/
theorem hughesThompsonBoundedIndex_def (n : ℕ) :
    HughesThompsonBoundedIndex.{u} n =
      (∃ k : ℕ, ∀ (G : Type u) [Group G] [Finite G],
        hughesSubgroup G n ≠ ⊥ → (hughesSubgroup G n).index ≤ k) := by rfl

/-- Characterization of `Group.HughesThompsonBoundedIndex`. -/
@[simp, grind =]
theorem hughesThompsonBoundedIndex_iff (n : ℕ) :
    HughesThompsonBoundedIndex.{u} n ↔
      ∃ k : ℕ, ∀ (G : Type u) [Group G] [Finite G],
        hughesSubgroup G n ≠ ⊥ → (hughesSubgroup G n).index ≤ k := Iff.rfl

/-- Open question: for `n > 0`, does `HughesThompsonBoundedIndex n` imply `c_n < 1`? -/
def HughesThompsonImpliesSplittingRatioLtOne (n : ℕ) : Prop :=
  0 < n → HughesThompsonBoundedIndex.{u} n → classSplittingRatioSup allFiniteGroups.{u} n < 1

/-- Definitional unfolding of `Group.HughesThompsonImpliesSplittingRatioLtOne`. -/
theorem hughesThompsonImpliesSplittingRatioLtOne_def (n : ℕ) :
    HughesThompsonImpliesSplittingRatioLtOne.{u} n =
      (0 < n → HughesThompsonBoundedIndex.{u} n →
        classSplittingRatioSup allFiniteGroups.{u} n < 1) := by rfl

/-- Characterization of `Group.HughesThompsonImpliesSplittingRatioLtOne`. -/
@[simp, grind =]
theorem hughesThompsonImpliesSplittingRatioLtOne_iff (n : ℕ) :
    HughesThompsonImpliesSplittingRatioLtOne.{u} n ↔
      (0 < n → HughesThompsonBoundedIndex.{u} n →
        classSplittingRatioSup allFiniteGroups.{u} n < 1) := Iff.rfl

/-- Prime specialization of the Hughes–Thompson splitting ratio question. -/
def HughesThompsonPrimeImpliesSplittingRatioLtOne (p : ℕ) : Prop :=
  p.Prime → HughesThompsonBoundedIndex.{u} p → classSplittingRatioSup allFiniteGroups.{u} p < 1

/-- Definitional unfolding of `Group.HughesThompsonPrimeImpliesSplittingRatioLtOne`. -/
theorem hughesThompsonPrimeImpliesSplittingRatioLtOne_def (p : ℕ) :
    HughesThompsonPrimeImpliesSplittingRatioLtOne.{u} p =
      (p.Prime → HughesThompsonBoundedIndex.{u} p →
        classSplittingRatioSup allFiniteGroups.{u} p < 1) := by rfl

/-- Characterization of `Group.HughesThompsonPrimeImpliesSplittingRatioLtOne`. -/
@[simp, grind =]
theorem hughesThompsonPrimeImpliesSplittingRatioLtOne_iff (p : ℕ) :
    HughesThompsonPrimeImpliesSplittingRatioLtOne.{u} p ↔
      (p.Prime → HughesThompsonBoundedIndex.{u} p →
        classSplittingRatioSup allFiniteGroups.{u} p < 1) := Iff.rfl

/-- Open question: if `c_{p^k} < 1` for every prime power `p^k ∣ n`, does `c_n < 1` hold? -/
def SplittingRatioPrimePowerClosed (n : ℕ) : Prop :=
  1 < n →
  (∀ p k : ℕ, p.Prime → p ^ k ∣ n → classSplittingRatioSup allFiniteGroups.{u} (p ^ k) < 1) →
  classSplittingRatioSup allFiniteGroups.{u} n < 1

/-- Definitional unfolding of `Group.SplittingRatioPrimePowerClosed`. -/
theorem splittingRatioPrimePowerClosed_def (n : ℕ) :
    SplittingRatioPrimePowerClosed.{u} n =
      (1 < n →
        (∀ p k : ℕ, p.Prime → p ^ k ∣ n →
          classSplittingRatioSup allFiniteGroups.{u} (p ^ k) < 1) →
        classSplittingRatioSup allFiniteGroups.{u} n < 1) := by rfl

/-- Characterization of `Group.SplittingRatioPrimePowerClosed`. -/
@[simp, grind =]
theorem splittingRatioPrimePowerClosed_iff (n : ℕ) :
    SplittingRatioPrimePowerClosed.{u} n ↔
      1 < n →
      (∀ p k : ℕ, p.Prime → p ^ k ∣ n →
        classSplittingRatioSup allFiniteGroups.{u} (p ^ k) < 1) →
      classSplittingRatioSup allFiniteGroups.{u} n < 1 := Iff.rfl

end Conjectures

end Group

/-! ### 2. `ProfiniteGrp.IsVirtuallyProSolvable` and Pro-`C` Haar Density Reduction -/

namespace ProfiniteGrp

section VirtuallyProSolvable

/-- A topological group `G` is **virtually pro-solvable** if it contains an open subgroup `U`
which is pro-solvable (`TauCeti.IsProC TauCeti.finiteGroupClassSolvable`). -/
def IsVirtuallyProSolvable (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ U : OpenSubgroup G, TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{u} U.toSubgroup

/-- Definitional unfolding of `ProfiniteGrp.IsVirtuallyProSolvable`. -/
theorem isVirtuallyProSolvable_def (G : Type u) [Group G] [TopologicalSpace G] :
    IsVirtuallyProSolvable.{u} G =
      (∃ U : OpenSubgroup G,
        TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{u} U.toSubgroup) := by rfl

/-- Characterization of `ProfiniteGrp.IsVirtuallyProSolvable`. -/
@[simp, grind =]
theorem isVirtuallyProSolvable_iff (G : Type u) [Group G] [TopologicalSpace G] :
    IsVirtuallyProSolvable.{u} G ↔
      ∃ U : OpenSubgroup G,
        TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{u} U.toSubgroup := Iff.rfl

/-- Subgroup permanence for `TauCeti.IsProC`: if `K ≤ H` are profinite subgroups of `G` and `H`
is pro-`𝒞`, then `K` is pro-`𝒞`. -/
theorem isProC_of_subgroup_le {G : Type*} [Group G] [TopologicalSpace G]
    (𝒞 : TauCeti.FiniteGroupClass.{u}) {H K : Subgroup G} (hKH : K ≤ H)
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    [IsTopologicalGroup K] [CompactSpace K] [TotallyDisconnectedSpace K]
    (hH : TauCeti.IsProC 𝒞 H) : TauCeti.IsProC 𝒞 K := by
  rw [← TauCeti.proCKernel_eq_bot_iff, eq_bot_iff]
  intro x hx
  have hx1 := TauCeti.proCKernel_le_comap (Subgroup.inclusion hKH)
    (continuous_induced_rng.mpr continuous_subtype_val) hx
  rw [hH.proCKernel_eq_bot, Subgroup.mem_comap, Subgroup.mem_bot] at hx1
  exact (Subgroup.inclusion_injective hKH) hx1

private lemma isProC_of_compact_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (𝒞 : TauCeti.FiniteGroupClass.{u}) (K : Subgroup G)
    [IsTopologicalGroup K] [CompactSpace K] [TotallyDisconnectedSpace K]
    (hG : TauCeti.IsProC 𝒞 G) : TauCeti.IsProC 𝒞 K := by
  rw [← TauCeti.proCKernel_eq_bot_iff, eq_bot_iff]
  intro x hx
  have hx1 := TauCeti.proCKernel_le_comap K.subtype continuous_subtype_val hx
  rw [hG.proCKernel_eq_bot, Subgroup.mem_comap, Subgroup.mem_bot] at hx1
  exact K.subtype_injective hx1

private lemma isProC_top_openNormalSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    (𝒞 : TauCeti.FiniteGroupClass.{u}) (hG : TauCeti.IsProC 𝒞 G) :
    TauCeti.IsProC 𝒞 (⊤ : OpenNormalSubgroup G).toSubgroup :=
  hG.of_surjective { toFun := fun x ↦ ⟨x, trivial⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    (continuous_id.subtype_mk _) fun ⟨x, _⟩ ↦ ⟨x, rfl⟩

/-- Any pro-solvable topological group is virtually pro-solvable. -/
theorem isVirtuallyProSolvable_of_isProC (G : Type u) [Group G] [TopologicalSpace G]
    (hG : TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{u} G) :
    IsVirtuallyProSolvable.{u} G :=
  ⟨⊤, isProC_top_openNormalSubgroup TauCeti.finiteGroupClassSolvable.{u} hG⟩

/-- Every discrete topological group is virtually pro-solvable (taking `U = ⊥`). -/
theorem isVirtuallyProSolvable_of_discreteTopology (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsVirtuallyProSolvable.{u} G := by
  refine ⟨⟨⊥, isOpen_discrete _⟩, TauCeti.isProC_iff.mpr fun U ↦ ?_⟩
  have : Subsingleton (↥(⊥ : Subgroup G) ⧸ U.toSubgroup) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦
      congrArg QuotientGroup.mk (Subsingleton.elim x y)⟩
  exact TauCeti.FiniteGroupClass.memFinite_of_subsingleton

private lemma finiteIndex_normalCore {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    H.normalCore.FiniteIndex := by
  have : Finite (G ⧸ H) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  have : Finite (G ⧸ (MulAction.toPermHom G (G ⧸ H)).ker) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective _)
  rw [Subgroup.normalCore_eq_ker]
  exact Subgroup.finiteIndex_of_finite_quotient

/-- A profinite group is virtually pro-solvable if and only if it admits an open normal subgroup
that is pro-solvable. -/
theorem isVirtuallyProSolvable_iff_exists_openNormalSubgroup (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    IsVirtuallyProSolvable.{u} G ↔
      ∃ M : OpenNormalSubgroup G,
        TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{u} M.toSubgroup := by
  constructor
  · rintro ⟨U, hU⟩
    have hfi : U.toSubgroup.normalCore.FiniteIndex := finiteIndex_normalCore U.toSubgroup
    have hopen : IsOpen (U.toSubgroup.normalCore : Set G) :=
      Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ U.isClosed)
    let M : OpenNormalSubgroup G := ⟨⟨U.toSubgroup.normalCore, hopen⟩, Subgroup.normalCore_normal _⟩
    have : CompactSpace ↥U.toSubgroup := isCompact_iff_compactSpace.mp U.isClosed.isCompact
    have : CompactSpace ↥M.toSubgroup := isCompact_iff_compactSpace.mp M.isClosed.isCompact
    exact ⟨M, isProC_of_subgroup_le TauCeti.finiteGroupClassSolvable.{u}
      (Subgroup.normalCore_le U.toSubgroup) hU⟩
  · rintro ⟨M, hM⟩
    exact ⟨M.toOpenSubgroup, hM⟩

end VirtuallyProSolvable

section HaarDensityReduction

private lemma haarProb_twistedSolutionSet_le_of_quotient {H : Type u} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [MeasurableSpace H] [BorelSpace H] {C : FiniteGrp.{u} → Prop} {n : ℕ}
    (φ : TauCeti.ContinuousAut H) (hφn : φ.toMulAut ^ n = 1) (V : OpenNormalSubgroup H)
    (hinv : V.toSubgroup.map φ.toMulAut.toMonoidHom ≤ V.toSubgroup)
    (hC : C (FiniteGrp.of (H ⧸ V.toSubgroup))) {x : H}
    (hx : Group.twistedPowProd φ.toMulAut.toMonoidHom n x ∉ V.toSubgroup) :
    (TauCeti.haarProb H).real (Group.twistedSolutionSet H φ.toMulAut.toMonoidHom n) ≤
      Group.classSplittingRatioSup C n := by
  let Q : Type u := H ⧸ V.toSubgroup
  let barφ : MulAut Q := QuotientGroup.quotientAutOfMapLe V.toSubgroup φ.toMulAut hinv
  have hbarφ_pow : barφ ^ n = 1 :=
    QuotientGroup.quotientAutOfMapLe_pow_eq_one V.toSubgroup φ.toMulAut hinv hφn
  have heq_equiv : ∀ y : H,
      QuotientGroup.mk' V.toSubgroup (φ.toMulAut.toMonoidHom y) =
        barφ.toMonoidHom (QuotientGroup.mk' V.toSubgroup y) := fun y ↦
    (QuotientGroup.quotientAutOfMapLe_mk V.toSubgroup φ.toMulAut hinv y).symm
  have hx_not : (QuotientGroup.mk' V.toSubgroup x : Q) ∉
      Group.twistedSolutionSet Q barφ.toMonoidHom n := by
    intro hmem
    rw [Group.mem_twistedSolutionSet_iff,
      ← Group.map_twistedPowProd (QuotientGroup.mk' V.toSubgroup) _ _ heq_equiv] at hmem
    exact hx ((QuotientGroup.eq_one_iff _).mp hmem)
  have hne_Q : Group.splittingRatio Q barφ n ≠ 1 := by
    rw [ne_eq, Group.splittingRatio_eq_one_iff]
    exact fun huniv ↦ hx_not (huniv ▸ Set.mem_univ _)
  have himg_sub : QuotientGroup.mk' V.toSubgroup ''
      Group.twistedSolutionSet H φ.toMulAut.toMonoidHom n ⊆
      Group.twistedSolutionSet Q barφ.toMonoidHom n :=
    Group.image_subset_twistedSolutionSet (QuotientGroup.mk' V.toSubgroup) heq_equiv n
  calc
    (TauCeti.haarProb H).real (Group.twistedSolutionSet H φ.toMulAut.toMonoidHom n)
        ≤ ((QuotientGroup.mk' V.toSubgroup ''
            Group.twistedSolutionSet H φ.toMulAut.toMonoidHom n).ncard : ℝ) / Nat.card Q :=
          OpenNormalSubgroup.haarProb_real_le_ncard_image_mk_div V _
    _ ≤ ((Group.twistedSolutionSet Q barφ.toMonoidHom n).ncard : ℝ) / Nat.card Q :=
          div_le_div_of_nonneg_right
            (by exact_mod_cast Set.ncard_le_ncard himg_sub (Set.toFinite _)) (Nat.cast_nonneg _)
    _ = Group.splittingRatio Q barφ n := (Group.splittingRatio_def Q barφ n).symm
    _ ≤ Group.classSplittingRatioSup C n :=
          Group.splittingRatio_le_classSplittingRatioSup (G := FiniteGrp.of Q) hC hbarφ_pow hne_Q

/-- **Pro-`C` Haar density reduction**: on an open normal subgroup `M` of a profinite group `G`
whose `φ`-invariant open normal quotients lie in a finite-group class `C`, if
`X_{n,φ}(M) ≠ M`, then the normalized Haar probability of `X_{n,φ}(M)` is at most
`c_n(C)`. -/
theorem haarProb_twistedSolutionSet_le_classSplittingRatioSup {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {C : FiniteGrp.{u} → Prop} {n : ℕ} (M : OpenNormalSubgroup G)
    [MeasurableSpace ↥M.toSubgroup] [BorelSpace ↥M.toSubgroup]
    (φ : TauCeti.ContinuousAut ↥M.toSubgroup) (hφn : φ.toMulAut ^ n = 1)
    (hinv : ∀ N : OpenNormalSubgroup G, N ≤ M →
      (N.toSubgroup.comap M.toSubgroup.subtype).map φ.toMulAut.toMonoidHom ≤
        N.toSubgroup.comap M.toSubgroup.subtype)
    (hquot : ∀ N : OpenNormalSubgroup G, N ≤ M →
      C (FiniteGrp.of (↥M.toSubgroup ⧸ N.toSubgroup.comap M.toSubgroup.subtype)))
    (hne : Group.twistedSolutionSet ↥M.toSubgroup φ.toMulAut.toMonoidHom n ≠ Set.univ) :
    (TauCeti.haarProb ↥M.toSubgroup).real
        (Group.twistedSolutionSet ↥M.toSubgroup φ.toMulAut.toMonoidHom n) ≤
      Group.classSplittingRatioSup C n := by
  have hex : ∃ x : ↥M.toSubgroup, Group.twistedPowProd φ.toMulAut.toMonoidHom n x ≠ 1 := by
    by_contra hnot; push Not at hnot; apply hne; ext x
    simpa [Group.mem_twistedSolutionSet_iff] using hnot x
  obtain ⟨x, hx⟩ := hex
  have hnot_all : ¬ ∀ K : OpenNormalSubgroup G,
      ((Group.twistedPowProd φ.toMulAut.toMonoidHom n x : ↥M.toSubgroup) : G) ∈ K.toSubgroup :=
    fun hall ↦ hx (Subtype.ext (Subgroup.eq_one_of_mem_iInf_openNormalSubgroup hall))
  push Not at hnot_all
  obtain ⟨K, hK⟩ := hnot_all
  let N : OpenNormalSubgroup G := K ⊓ M
  let V : OpenNormalSubgroup ↥M.toSubgroup :=
    OpenNormalSubgroup.comap N M.toSubgroup.subtype continuous_subtype_val
  exact haarProb_twistedSolutionSet_le_of_quotient φ hφn V (hinv N inf_le_right)
    (hquot N inf_le_right) fun h ↦ hK h.1

private def openNormalCore {G : Type*} [Group G] [TopologicalSpace G]
    (φ : TauCeti.ContinuousAut G) (N : OpenNormalSubgroup G) : ℕ → OpenNormalSubgroup G
  | 0 => ⊤
  | k + 1 => openNormalCore φ N k ⊓
      N.comap (φ ^ k).toMulAut.toMonoidHom
        (by rw [MulEquiv.coe_toMonoidHom, TauCeti.ContinuousAut.coe_toMulAut]
            exact (φ ^ k).continuous)

private lemma openNormalCore_le_comap {G : Type*} [Group G] [TopologicalSpace G]
    (φ : TauCeti.ContinuousAut G) (N : OpenNormalSubgroup G) {m k : ℕ} (hk : k < m) :
    openNormalCore φ N m ≤
      N.comap (φ ^ k).toMulAut.toMonoidHom
        (by rw [MulEquiv.coe_toMonoidHom, TauCeti.ContinuousAut.coe_toMulAut]
            exact (φ ^ k).continuous) := by
  induction m with
  | zero => cases hk
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact le_trans inf_le_left (ih hlt)
    · exact inf_le_right

private lemma openNormalCore_le {G : Type*} [Group G] [TopologicalSpace G]
    (φ : TauCeti.ContinuousAut G) (N : OpenNormalSubgroup G) {n : ℕ} (hn : 0 < n) :
    openNormalCore φ N n ≤ N := by
  intro x hx
  have hx' := openNormalCore_le_comap φ N hn hx
  change (φ ^ 0).toMulAut x ∈ N at hx'
  simpa only [pow_zero, map_one, MulAut.one_apply] using hx'

private lemma map_openNormalCore_le {G : Type*} [Group G] [TopologicalSpace G]
    (φ : TauCeti.ContinuousAut G) (N : OpenNormalSubgroup G) {n : ℕ} (hn : 0 < n)
    (hφn : φ.toMulAut ^ n = 1) :
    (openNormalCore φ N n).toSubgroup.map φ.toMulAut.toMonoidHom ≤
      (openNormalCore φ N n).toSubgroup := by
  rintro _ ⟨x, hx, rfl⟩
  have hmem : ∀ m : ℕ, m ≤ n → φ.toMulAut x ∈ (openNormalCore φ N m).toSubgroup := fun m hm ↦ by
    induction m with
    | zero => rw [openNormalCore, OpenNormalSubgroup.toSubgroup_top]; exact Subgroup.mem_top _
    | succ m ih =>
      rw [openNormalCore, OpenNormalSubgroup.toSubgroup_inf, Subgroup.mem_inf]
      refine ⟨ih (Nat.le_of_succ_le hm), ?_⟩
      change (φ ^ m).toMulAut (φ.toMulAut x) ∈ N.toSubgroup
      have hact : (φ ^ m).toMulAut (φ.toMulAut x) = ((φ ^ (m + 1)).toMulAut) x := by
        rw [pow_succ, map_mul, MulAut.mul_apply]
      rw [hact]
      rcases lt_or_eq_of_le hm with hlt | heq
      · exact openNormalCore_le_comap φ N hlt hx
      · have h1 : ((φ ^ (m + 1)).toMulAut) x = x := by
          rw [heq, map_pow TauCeti.ContinuousAut.toMulAut, hφn, MulAut.one_apply]
        rw [h1]
        exact openNormalCore_le φ N hn hx
  exact hmem n le_rfl

/-- **Pro-`𝒞` Haar density reduction (arbitrary `φ : TauCeti.ContinuousAut H`)**: if `H` is a
profinite group satisfying `TauCeti.IsProC 𝒞 H` and `φ.toMulAut ^ n = 1` with
`X_{n,φ}(H) ≠ H`, then `(TauCeti.haarProb H).real (X_{n,φ}(H)) ≤ c_n(𝒞)`. -/
theorem haarProb_twistedSolutionSet_le_classSplittingRatioSup_of_isProC {H : Type u} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (𝒞 : TauCeti.FiniteGroupClass.{u})
    (hH : TauCeti.IsProC 𝒞 H) {n : ℕ} (φ : TauCeti.ContinuousAut H) (hφn : φ.toMulAut ^ n = 1)
    (hne : Group.twistedSolutionSet H φ.toMulAut.toMonoidHom n ≠ Set.univ) :
    (TauCeti.haarProb H).real (Group.twistedSolutionSet H φ.toMulAut.toMonoidHom n) ≤
      Group.classSplittingRatioSup (fun K : FiniteGrp.{u} ↦ 𝒞.mem K) n := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    exact hne Group.twistedSolutionSet_zero
  have hex : ∃ x : H, Group.twistedPowProd φ.toMulAut.toMonoidHom n x ≠ 1 := by
    by_contra hnot; push Not at hnot; apply hne; ext x
    simpa [Group.mem_twistedSolutionSet_iff] using hnot x
  obtain ⟨x, hx⟩ := hex
  have hnot_all : ¬ ∀ K : OpenNormalSubgroup H,
      Group.twistedPowProd φ.toMulAut.toMonoidHom n x ∈ K.toSubgroup :=
    fun hall ↦ hx (Subgroup.eq_one_of_mem_iInf_openNormalSubgroup hall)
  push Not at hnot_all
  obtain ⟨K, hK⟩ := hnot_all
  let V : OpenNormalSubgroup H := openNormalCore φ K n
  have hmemC : 𝒞.mem (FiniteGrp.of (H ⧸ V.toSubgroup)) := by
    rw [← TauCeti.FiniteGroupClass.memFinite_iff (C := 𝒞)]
    exact TauCeti.memFinite_quotient_of_proCKernel_le (hH.proCKernel_eq_bot ▸ bot_le)
  exact haarProb_twistedSolutionSet_le_of_quotient φ hφn V (map_openNormalCore_le φ K hn hφn)
    hmemC fun hmem ↦ hK (openNormalCore_le φ K hn hmem)

/-- **Pro-`𝒞` coset-collapse theorem**: if `G` is profinite, `H` is an open normal subgroup
satisfying `TauCeti.IsProC 𝒞 H.toSubgroup`, `c_n(𝒞) < 1`, and `0 < TauCeti.haarProb G (S_n(G))`,
then there exist an open normal subgroup `N ≤ H` and `t ∈ G` such that `orderOf (t * h) ∣ n`
for all `h ∈ N`. -/
theorem exists_openNormalSubgroup_coset_powSolSet_of_isProC {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (𝒞 : TauCeti.FiniteGroupClass.{u})
    (H : OpenNormalSubgroup G) (hH : TauCeti.IsProC 𝒞 H.toSubgroup) {n : ℕ}
    (hC : Group.classSplittingRatioSup (fun K : FiniteGrp.{u} ↦ 𝒞.mem K) n < 1)
    (hpos : 0 < TauCeti.haarProb G (Monoid.powSolSet n G)) :
    ∃ (N : OpenNormalSubgroup G) (t : G), N ≤ H ∧ ∀ h ∈ N, orderOf (t * h) ∣ n := by
  have : T1Space G := TotallyDisconnectedSpace.t1Space
  let A : Set G := Monoid.powSolSet n G
  obtain ⟨g, hgA, N, hNH, hgt⟩ := ProfiniteGrp.exists_openNormalSubgroup_le_haarProb_coset_gt
    (Monoid.isClosed_powSolSet n) hpos H hC
  have hg_pow : g ^ n = 1 := Monoid.mem_powSolSet_iff.mp hgA
  have hN_proC : TauCeti.IsProC 𝒞 N.toSubgroup :=
    isProC_of_subgroup_le 𝒞 (OpenNormalSubgroup.toSubgroup_le.mpr hNH) hH
  let φ : TauCeti.ContinuousAut ↥N.toSubgroup := TauCeti.ContinuousAut.conjNormal g
  have hφ_eq : φ.toMulAut = MulAut.conjNormal g := TauCeti.ContinuousAut.toMulAut_conjNormal g
  have hφn : φ.toMulAut ^ n = 1 := by
    rw [hφ_eq, ← map_pow MulAut.conjNormal, hg_pow, map_one]
  have himg_eq : (fun x : G ↦ x * g⁻¹) '' ((fun x : G ↦ x * g) '' (N : Set G) ∩ A) =
      (N : Set G) ∩ ((fun x : G ↦ x * g) ⁻¹' A) := by
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun ⟨_, ⟨⟨u, hu, h1⟩, hyA⟩, h2⟩ ↦
        ⟨by rw [← h2, ← h1, mul_inv_cancel_right]; exact hu,
         by rw [← h2, inv_mul_cancel_right]; exact hyA⟩,
      fun ⟨hyN, hygA⟩ ↦ ⟨y * g, ⟨⟨y, hyN, rfl⟩, hygA⟩, by simp⟩⟩
  have hpre_eq : N.toSubgroup.subtype ⁻¹' ((fun x : G ↦ x * g) ⁻¹' A) =
      Group.twistedSolutionSet ↥N.toSubgroup φ.toMulAut.toMonoidHom n := by
    ext x
    simp only [Set.mem_preimage, Subgroup.coe_subtype, A]
    rw [Group.mul_mem_powSolSet_iff_mem_twistedSolutionSet x hg_pow, hφ_eq]
  have hprob_eq : (TauCeti.haarProb G).real ((fun x ↦ x * g) '' (N : Set G) ∩ A) /
      (TauCeti.haarProb G).real (N : Set G) =
      (TauCeti.haarProb ↥N.toSubgroup).real
        (Group.twistedSolutionSet ↥N.toSubgroup φ.toMulAut.toMonoidHom n) := by
    rw [← MeasureTheory.haarProb_real_mul_right g⁻¹ ((fun x ↦ x * g) '' (N : Set G) ∩ A),
      himg_eq, OpenNormalSubgroup.haarProb_real_inter_div_eq, hpre_eq]
  have huniv : Group.twistedSolutionSet ↥N.toSubgroup φ.toMulAut.toMonoidHom n = Set.univ := by
    by_contra hne
    have hle := haarProb_twistedSolutionSet_le_classSplittingRatioSup_of_isProC 𝒞 hN_proC φ hφn hne
    linarith
  refine ⟨N, g, hNH, fun h hh ↦ ?_⟩
  have hconj : g * h * g⁻¹ ∈ N.toSubgroup := N.isNormal'.conj_mem h hh g
  have hmem : (⟨g * h * g⁻¹, hconj⟩ : ↥N.toSubgroup) ∈
      Group.twistedSolutionSet ↥N.toSubgroup φ.toMulAut.toMonoidHom n := by rw [huniv]; trivial
  rw [hφ_eq] at hmem
  have hpow : (g * h) ^ n = 1 := by
    have hm := (Group.mul_mem_powSolSet_iff_mem_twistedSolutionSet
      ⟨g * h * g⁻¹, hconj⟩ hg_pow).mpr hmem
    simpa [Monoid.mem_powSolSet_iff, mul_assoc] using hm
  exact orderOf_dvd_iff_pow_eq_one.mpr hpow

end HaarDensityReduction

end ProfiniteGrp

namespace Group

section VirtuallyProSolvableBridge

/-- Unconditional virtually pro-solvable coset bridge: if `G` is virtually pro-solvable,
`c_n(solvable) < 1`, and `0 < TauCeti.haarProb G (Monoid.powSolSet n G)`, then some coset of
an open subgroup consists of elements whose order divides `n`. -/
theorem exists_coset_powSolSet_of_isVirtuallyProSolvable {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {n : ℕ}
    (hvs : ProfiniteGrp.IsVirtuallyProSolvable.{u} G)
    (hs : classSplittingRatioSup solvableFiniteGroups.{u} n < 1)
    (hpos : 0 < TauCeti.haarProb G (Monoid.powSolSet n G)) :
    ∃ (H : OpenSubgroup G) (t : G), ∀ h ∈ H, orderOf (t * h) ∣ n := by
  obtain ⟨M, hM⟩ := (ProfiniteGrp.isVirtuallyProSolvable_iff_exists_openNormalSubgroup G).mp hvs
  have hCeq : (fun K : FiniteGrp.{u} ↦ TauCeti.finiteGroupClassSolvable.{u}.mem K) =
      solvableFiniteGroups.{u} :=
    funext fun K ↦ propext
      (TauCeti.finiteGroupClassSolvable_mem_iff K |>.trans (solvableFiniteGroups_apply K).symm)
  have hs' : classSplittingRatioSup
      (fun K : FiniteGrp.{u} ↦ TauCeti.finiteGroupClassSolvable.{u}.mem K) n < 1 := by rwa [hCeq]
  obtain ⟨N, t, -, ht⟩ := ProfiniteGrp.exists_openNormalSubgroup_coset_powSolSet_of_isProC
    TauCeti.finiteGroupClassSolvable.{u} M hM hs' hpos
  exact ⟨N.toOpenSubgroup, t, ht⟩

/-- Virtually pro-solvable Lévai–Pyber conclusion from `SolvableSplittingRatioSupLtOne n`. -/
theorem levaiPyber_of_isVirtuallyProSolvable_of_solvableSplittingRatioSupLtOne {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G] {n : ℕ}
    (hvs : ProfiniteGrp.IsVirtuallyProSolvable.{u} G)
    (hs : SolvableSplittingRatioSupLtOne.{u} n)
    (hpos : 0 < TauCeti.haarProb G (Monoid.powSolSet n G)) :
    ∃ (H : OpenSubgroup G) (t : G), ∀ h ∈ H, orderOf (t * h) ∣ n :=
  exists_coset_powSolSet_of_isVirtuallyProSolvable hvs
    ((solvableSplittingRatioSupLtOne_iff n).mp hs) hpos

end VirtuallyProSolvableBridge

end Group

/-! ### 3. Equivalences `SR(n) ↔ TLP(n) ↔ LP(n)` -/

namespace Group

section SplittingRatioToTwisted

private lemma coset_pigeonhole_openNormalSubgroup_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {N₀ N : OpenNormalSubgroup G} (hle : N₀ ≤ N) {A : Set G} (hA : IsClosed A) {g : G} {c : ℝ}
    (hc0 : 0 ≤ c)
    (hgt : c < (TauCeti.haarProb G).real ((fun x ↦ x * g) '' (N : Set G) ∩ A) /
      (TauCeti.haarProb G).real (N : Set G)) :
    ∃ g₁ ∈ (fun x ↦ x * g) '' (N : Set G) ∩ A,
      c < (TauCeti.haarProb G).real ((fun x ↦ x * g₁) '' (N₀ : Set G) ∩ A) /
        (TauCeti.haarProb G).real (N₀ : Set G) := by
  classical
  have : DiscreteTopology (G ⧸ N₀.toSubgroup) := QuotientGroup.discreteTopology N₀.isOpen
  have : Finite (G ⧸ N₀.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N₀.isOpen
  let D : Set G := (fun x ↦ x * g) '' (N : Set G)
  let Q₁ : Set (G ⧸ N₀.toSubgroup) := QuotientGroup.mk' N₀.toSubgroup '' (D ∩ A)
  let Q₁fin : Finset (G ⧸ N₀.toSubgroup) := Q₁.toFinite.toFinset
  let f₀ : G ⧸ N₀.toSubgroup → Set G := fun q ↦ (QuotientGroup.mk' N₀.toSubgroup) ⁻¹' {q}
  let f₁ : G ⧸ N₀.toSubgroup → Set G := fun q ↦ f₀ q ∩ A
  have hpre_coset : ∀ y : G, f₀ (QuotientGroup.mk' N₀.toSubgroup y) =
      (fun z ↦ z * y) '' (N₀ : Set G) := fun y ↦ by
    ext x
    simp only [f₀, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, QuotientGroup.mk'_apply]
    refine ⟨fun hx ↦ ⟨x * y⁻¹, ?_, inv_mul_cancel_right x y⟩,
      fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z).mpr hz,
        one_mul]⟩
    change x * y⁻¹ ∈ N₀.toSubgroup
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, hx, QuotientGroup.mk_inv, mul_inv_cancel]
  have hf₀_sub : ∀ q ∈ Q₁fin, f₀ q ⊆ D := by
    intro q hq x hx
    rw [Q₁.toFinite.mem_toFinset] at hq
    rcases hq with ⟨y, ⟨⟨u, huN, rfl⟩, -⟩, rfl⟩
    rw [hpre_coset] at hx
    rcases hx with ⟨z, hzN₀, rfl⟩
    exact ⟨z * u, N.toSubgroup.mul_mem (hle hzN₀) huN, mul_assoc z u g⟩
  have hDA_union : D ∩ A = ⋃ q ∈ Q₁fin, f₁ q := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, f₁]
    exact ⟨fun ⟨hxD, hxA⟩ ↦ ⟨QuotientGroup.mk' N₀.toSubgroup x,
      Q₁.toFinite.mem_toFinset.mpr ⟨x, ⟨hxD, hxA⟩, rfl⟩, ⟨rfl, hxA⟩⟩,
      fun ⟨q, hq, hxq, hxA⟩ ↦ ⟨hf₀_sub q hq hxq, hxA⟩⟩
  have hdisj₀ : Set.PairwiseDisjoint (Q₁fin : Set (G ⧸ N₀.toSubgroup)) f₀ := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  have hdisj₁ : Set.PairwiseDisjoint (Q₁fin : Set (G ⧸ N₀.toSubgroup)) f₁ := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.1.symm.trans hx₂.1)
  have hmeas₀ : ∀ q ∈ Q₁fin, MeasurableSet (f₀ q) := fun q _ ↦
    ((isClosed_discrete {q}).preimage QuotientGroup.continuous_mk).measurableSet
  have hmeas₁ : ∀ q ∈ Q₁fin, MeasurableSet (f₁ q) := fun q hq ↦
    (hmeas₀ q hq).inter hA.measurableSet
  have hsum_f₀ : ∑ q ∈ Q₁fin, (TauCeti.haarProb G).real (f₀ q) ≤
      (TauCeti.haarProb G).real D := by
    rw [← measureReal_biUnion_finset hdisj₀ hmeas₀ (fun _ _ ↦ measure_ne_top _ _)]
    exact measureReal_mono (Set.iUnion₂_subset hf₀_sub) (measure_ne_top _ _)
  have hsum_term : ∀ q ∈ Q₁fin, (TauCeti.haarProb G).real (f₀ q) =
      (TauCeti.haarProb G).real (N₀ : Set G) := fun q hq ↦ by
    rcases Q₁.toFinite.mem_toFinset.mp hq with ⟨y, -, rfl⟩
    rw [hpre_coset, MeasureTheory.haarProb_real_mul_right]
  have hsum_DA : (TauCeti.haarProb G).real (D ∩ A) =
      ∑ q ∈ Q₁fin, (TauCeti.haarProb G).real (f₁ q) := by
    rw [hDA_union, measureReal_biUnion_finset hdisj₁ hmeas₁ (fun _ _ ↦ measure_ne_top _ _)]
  have hsum_gt : ∑ _q ∈ Q₁fin, c * (TauCeti.haarProb G).real (N₀ : Set G) <
      ∑ q ∈ Q₁fin, (TauCeti.haarProb G).real (f₁ q) := by
    have hmul_lt : c * (TauCeti.haarProb G).real (N : Set G) < (TauCeti.haarProb G).real (D ∩ A) :=
      (lt_div_iff₀ (OpenNormalSubgroup.haarProb_real_pos N)).mp hgt
    have hle_lhs : ∑ _q ∈ Q₁fin, c * (TauCeti.haarProb G).real (N₀ : Set G) ≤
        c * (TauCeti.haarProb G).real D := by
      calc ∑ _q ∈ Q₁fin, c * (TauCeti.haarProb G).real (N₀ : Set G)
          = ∑ q ∈ Q₁fin, c * (TauCeti.haarProb G).real (f₀ q) :=
            Finset.sum_congr rfl fun q hq ↦ by rw [hsum_term q hq]
        _ = c * ∑ q ∈ Q₁fin, (TauCeti.haarProb G).real (f₀ q) := (Finset.mul_sum _ _ _).symm
        _ ≤ c * (TauCeti.haarProb G).real D := mul_le_mul_of_nonneg_left hsum_f₀ hc0
    rw [← MeasureTheory.haarProb_real_mul_right g (N : Set G), hsum_DA] at hmul_lt
    exact hle_lhs.trans_lt hmul_lt
  have hex : ∃ q ∈ Q₁fin, c * (TauCeti.haarProb G).real (N₀ : Set G) <
      (TauCeti.haarProb G).real (f₁ q) := by
    by_contra hnot; push Not at hnot; linarith [Finset.sum_le_sum hnot]
  obtain ⟨q₁, hq₁, hq₁_gt⟩ := hex
  rcases Q₁.toFinite.mem_toFinset.mp hq₁ with ⟨g₁, hg₁, rfl⟩
  refine ⟨g₁, hg₁, ?_⟩
  have hf₁_eq : f₁ (QuotientGroup.mk' N₀.toSubgroup g₁) =
      (fun x ↦ x * g₁) '' (N₀ : Set G) ∩ A := by simp only [f₁, hpre_coset]
  rw [← hf₁_eq]
  exact (lt_div_iff₀ (OpenNormalSubgroup.haarProb_real_pos N₀)).mpr hq₁_gt

private lemma iterate_mulAut_eq {G : Type*} [Group G] (φ : MulAut G) :
    ∀ (m : ℕ) (y : G), (φ.toMonoidHom^[m]) y = (φ ^ m) y
  | 0, _ => rfl
  | m + 1, y => by
    rw [Function.iterate_succ_apply', iterate_mulAut_eq φ m y, pow_succ', MulAut.mul_apply]; rfl

private lemma twistedConjAut_pow_apply {G : Type*} [Group G] (φ : MulAut G) (g : G) :
    ∀ (k : ℕ) (x : G),
      ((MulAut.conj g * φ) ^ k) x =
        twistedPowProd φ.toMonoidHom k g * (φ ^ k) x * (twistedPowProd φ.toMonoidHom k g)⁻¹
  | 0, x => by simp
  | k + 1, x => by
    rw [pow_succ', MulAut.mul_apply, twistedConjAut_pow_apply φ g k x, MulAut.mul_apply,
      MulAut.conj_apply, map_mul, map_mul, map_inv, twistedPowProd_succ', pow_succ',
      MulAut.mul_apply]
    simp only [MulEquiv.coe_toMonoidHom]; group

private lemma twistedPowProd_mul_eq {G : Type*} [Group G] (φ : MulAut G) (g : G) :
    ∀ (k : ℕ) (x : G),
      twistedPowProd φ.toMonoidHom k (x * g) =
        twistedPowProd (MulAut.conj g * φ).toMonoidHom k x * twistedPowProd φ.toMonoidHom k g
  | 0, _ => by simp
  | k + 1, x => by
    rw [twistedPowProd_succ, twistedPowProd_mul_eq φ g k x]
    have hiter : (φ.toMonoidHom^[k]) (x * g) = (φ ^ k) x * (φ ^ k) g := by
      rw [iterate_mulAut_eq, map_mul]
    have hconj : (φ ^ k) x = (twistedPowProd φ.toMonoidHom k g)⁻¹ *
        ((MulAut.conj g * φ) ^ k) x * twistedPowProd φ.toMonoidHom k g := by
      rw [twistedConjAut_pow_apply]; group
    rw [hiter, hconj, twistedPowProd_succ, iterate_mulAut_eq, twistedPowProd_succ,
      iterate_mulAut_eq]
    group

private def restrictContinuousAut {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (N : OpenNormalSubgroup G)
    (φ : TauCeti.ContinuousAut G)
    (hinv : N.toSubgroup.map φ.toMulAut.toMonoidHom ≤ N.toSubgroup) :
    TauCeti.ContinuousAut ↥N.toSubgroup :=
  have hcomap : N.toSubgroup.comap φ.toMulAut.toMonoidHom = N.toSubgroup :=
    Subgroup.comap_eq_self_of_map_le_of_finiteIndex N.toSubgroup φ.toMulAut hinv
  { toFun := fun x ↦ ⟨φ x, by
      have hx : φ.toMulAut (x : G) ∈ N.toSubgroup := hinv ⟨x, x.2, rfl⟩
      rwa [TauCeti.ContinuousAut.coe_toMulAut] at hx⟩
    invFun := fun x ↦ ⟨φ.symm x, by
      have hmem : φ.symm (x : G) ∈ N.toSubgroup.comap φ.toMulAut.toMonoidHom := by
        change φ.toMulAut (φ.symm (x : G)) ∈ N.toSubgroup
        rw [TauCeti.ContinuousAut.coe_toMulAut, φ.apply_symm_apply]; exact x.2
      rwa [hcomap] at hmem⟩
    left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x)
    right_inv := fun x ↦ Subtype.ext (φ.apply_symm_apply x)
    map_mul' := fun x y ↦ Subtype.ext (φ.map_mul x y)
    continuous_toFun := (φ.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

/-- **SR(n) → TLP(n)**: if `classSplittingRatioSup allFiniteGroups n < 1`, then the twisted
Lévai–Pyber conjecture holds at exponent `n`. -/
theorem splittingRatioSupLtOne_implies_twistedLevaiPyber {n : ℕ}
    (hsup : classSplittingRatioSup allFiniteGroups.{u} n < 1) :
    TwistedLevaiPyberConjecture.{u} n := by
  intro G _ _ _ _ _ _ _ φ hφn hpos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [twistedSolutionSet_zero, interior_univ]; exact ⟨1, trivial⟩
  · have : T1Space G := TotallyDisconnectedSpace.t1Space
    let A : Set G := twistedSolutionSet G φ.toMulAut.toMonoidHom n
    have hφ_cont : Continuous φ.toMulAut.toMonoidHom := by
      rw [MulEquiv.coe_toMonoidHom, TauCeti.ContinuousAut.coe_toMulAut]; exact φ.continuous
    have hA_closed : IsClosed A := isClosed_twistedSolutionSet hφ_cont n
    obtain ⟨g, _, N, _, hgt⟩ :=
      ProfiniteGrp.exists_openNormalSubgroup_le_haarProb_coset_gt hA_closed hpos ⊤ hsup
    let N₀ : OpenNormalSubgroup G := ProfiniteGrp.openNormalCore φ N n
    obtain ⟨g₁, ⟨_, hg₁A⟩, hgt₁⟩ := coset_pigeonhole_openNormalSubgroup_le
      (ProfiniteGrp.openNormalCore_le φ N hn) hA_closed (classSplittingRatioSup_nonneg _ n) hgt
    have hg₁_eq : twistedPowProd φ.toMulAut.toMonoidHom n g₁ = 1 :=
      mem_twistedSolutionSet_iff.mp hg₁A
    let ψ : TauCeti.ContinuousAut G := TauCeti.ContinuousAut.conj g₁ * φ
    have hψ_mul : ψ.toMulAut = MulAut.conj g₁ * φ.toMulAut := by
      rw [map_mul, TauCeti.ContinuousAut.toMulAut_conj]
    have hψn : ψ.toMulAut ^ n = 1 := by
      ext x
      rw [hψ_mul, twistedConjAut_pow_apply φ.toMulAut g₁ n x, hg₁_eq, one_mul, inv_one,
        mul_one, hφn]
    have hN₀_inv_ψ : N₀.toSubgroup.map ψ.toMulAut.toMonoidHom ≤ N₀.toSubgroup := by
      rintro _ ⟨x, hx, rfl⟩
      change ψ.toMulAut x ∈ N₀.toSubgroup
      rw [hψ_mul, MulAut.mul_apply, MulAut.conj_apply]
      exact N₀.isNormal'.conj_mem _
        (ProfiniteGrp.map_openNormalCore_le φ N hn hφn ⟨x, hx, rfl⟩) g₁
    let ψ₀ : TauCeti.ContinuousAut ↥N₀.toSubgroup := restrictContinuousAut N₀ ψ hN₀_inv_ψ
    have hψ₀_eval : ∀ (m : ℕ) (y : ↥N₀.toSubgroup),
        ((ψ₀.toMulAut ^ m) y : G) = (ψ.toMulAut ^ m) (y : G) := fun m ↦ by
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro y
        rw [pow_succ', MulAut.mul_apply, pow_succ', MulAut.mul_apply,
          TauCeti.ContinuousAut.coe_toMulAut]
        change ψ ((ψ₀.toMulAut ^ m) y : G) = ψ.toMulAut ((ψ.toMulAut ^ m) (y : G))
        rw [← TauCeti.ContinuousAut.coe_toMulAut ψ, ih y]
    have hψ₀n : ψ₀.toMulAut ^ n = 1 := by
      ext x; change ((ψ₀.toMulAut ^ n) x : G) = (x : G); rw [hψ₀_eval, hψn, MulAut.one_apply]
    have himg_eq : (fun x : G ↦ x * g₁⁻¹) '' ((fun x : G ↦ x * g₁) '' (N₀ : Set G) ∩ A) =
        (N₀ : Set G) ∩ ((fun x : G ↦ x * g₁) ⁻¹' A) := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨_, ⟨⟨u, hu, h1⟩, hyA⟩, h2⟩ ↦
          ⟨by rw [← h2, ← h1, mul_inv_cancel_right]; exact hu,
           by rw [← h2, inv_mul_cancel_right]; exact hyA⟩,
        fun ⟨hyN₀, hyg₁A⟩ ↦ ⟨y * g₁, ⟨⟨y, hyN₀, rfl⟩, hyg₁A⟩, by simp⟩⟩
    have hsub_twisted : ∀ m (x : ↥N₀.toSubgroup),
        ((twistedPowProd ψ₀.toMulAut.toMonoidHom m x : ↥N₀.toSubgroup) : G) =
          twistedPowProd ψ.toMulAut.toMonoidHom m (x : G) := fun m ↦ by
      induction m with
      | zero => intro _; simp only [twistedPowProd_zero, OneMemClass.coe_one]
      | succ m ih =>
        intro x; rw [twistedPowProd_succ', twistedPowProd_succ']
        change (x : G) * (ψ₀.toMulAut (twistedPowProd ψ₀.toMulAut.toMonoidHom m x) : G) =
          (x : G) * ψ.toMulAut (twistedPowProd ψ.toMulAut.toMonoidHom m (x : G))
        rw [TauCeti.ContinuousAut.coe_toMulAut ψ₀]
        change (x : G) * ψ ((twistedPowProd ψ₀.toMulAut.toMonoidHom m x : ↥N₀.toSubgroup) : G) = _
        rw [← TauCeti.ContinuousAut.coe_toMulAut ψ, ih x]
    have hpre_eq : N₀.toSubgroup.subtype ⁻¹' ((fun x : G ↦ x * g₁) ⁻¹' A) =
        twistedSolutionSet ↥N₀.toSubgroup ψ₀.toMulAut.toMonoidHom n := by
      ext x
      simp only [Set.mem_preimage, Subgroup.coe_subtype, mem_twistedSolutionSet_iff, A]
      rw [twistedPowProd_mul_eq, hg₁_eq, mul_one, ← hψ_mul, ← hsub_twisted, Subtype.ext_iff]; rfl
    have hprob_eq : (TauCeti.haarProb G).real ((fun x ↦ x * g₁) '' (N₀ : Set G) ∩ A) /
        (TauCeti.haarProb G).real (N₀ : Set G) =
        (TauCeti.haarProb ↥N₀.toSubgroup).real
          (twistedSolutionSet ↥N₀.toSubgroup ψ₀.toMulAut.toMonoidHom n) := by
      rw [← MeasureTheory.haarProb_real_mul_right g₁⁻¹ ((fun x ↦ x * g₁) '' (N₀ : Set G) ∩ A),
        himg_eq, OpenNormalSubgroup.haarProb_real_inter_div_eq, hpre_eq]
    have hG_proAll : TauCeti.IsProC TauCeti.finiteGroupClassAll.{u} G :=
      TauCeti.proCKernel_eq_bot_iff.mp TauCeti.proCKernel_finiteGroupClassAll_eq_bot
    have hN₀_proAll : TauCeti.IsProC TauCeti.finiteGroupClassAll.{u} N₀.toSubgroup :=
      ProfiniteGrp.isProC_of_compact_subgroup TauCeti.finiteGroupClassAll.{u} N₀.toSubgroup
        hG_proAll
    have hCeq : (fun K : FiniteGrp.{u} ↦ TauCeti.finiteGroupClassAll.{u}.mem K) =
        allFiniteGroups.{u} :=
      funext fun K ↦ propext ⟨fun _ ↦ (allFiniteGroups_apply K).mpr trivial,
        fun _ ↦ TauCeti.finiteGroupClassAll_mem K⟩
    have huniv : twistedSolutionSet ↥N₀.toSubgroup ψ₀.toMulAut.toMonoidHom n = Set.univ := by
      by_contra hne
      have hle := ProfiniteGrp.haarProb_twistedSolutionSet_le_classSplittingRatioSup_of_isProC
        TauCeti.finiteGroupClassAll.{u} hN₀_proAll ψ₀ hψ₀n hne
      rw [hCeq] at hle; linarith
    have hcoset_left : (fun h : G ↦ g₁ * h) '' (N₀ : Set G) ⊆ A := by
      rintro _ ⟨h, hh, rfl⟩
      have hconj : g₁ * h * g₁⁻¹ ∈ (N₀ : Set G) := N₀.isNormal'.conj_mem h hh g₁
      have hmem : (⟨g₁ * h * g₁⁻¹, hconj⟩ : ↥N₀.toSubgroup) ∈
          twistedSolutionSet ↥N₀.toSubgroup ψ₀.toMulAut.toMonoidHom n := by rw [huniv]; trivial
      rw [← hpre_eq, Set.mem_preimage, Set.mem_preimage, Subgroup.coe_subtype] at hmem
      simpa [mul_assoc] using hmem
    exact (OpenNormalSubgroup.exists_coset_subset_iff_interior_nonempty A).mp ⟨N₀, g₁, hcoset_left⟩

/-- **TLP(n) → LP(n)**: the twisted Lévai–Pyber conjecture at `n` implies the Lévai–Pyber
conjecture at `n`. -/
theorem twistedLevaiPyber_implies_levaiPyber {n : ℕ}
    (htw : TwistedLevaiPyberConjecture.{u} n) : LevaiPyberConjecture.{u} n := by
  intro G _ _ _ _ _ _ _ hpos
  have h1 : (1 : TauCeti.ContinuousAut G).toMulAut ^ n = 1 := by rw [map_one, one_pow]
  have hid : (1 : TauCeti.ContinuousAut G).toMulAut.toMonoidHom = MonoidHom.id G := by
    rw [map_one]; rfl
  have hpos' : 0 < TauCeti.haarProb G
      (twistedSolutionSet G (1 : TauCeti.ContinuousAut G).toMulAut.toMonoidHom n) := by
    rwa [hid, twistedSolutionSet_id]
  have hint := htw G 1 h1 hpos'
  rw [hid, twistedSolutionSet_id] at hint
  exact (Subgroup.exists_openSubgroup_coset_orderOf_dvd_iff_interior_nonempty n).mpr hint

/-- **SR(n) → LP(n)** (direct coset proof): if `classSplittingRatioSup allFiniteGroups n < 1`,
then `Group.LevaiPyberConjecture n` holds. -/
theorem splittingRatioSupLtOne_implies_levaiPyber {n : ℕ}
    (hsup : classSplittingRatioSup allFiniteGroups.{u} n < 1) : LevaiPyberConjecture.{u} n := by
  intro G _ _ _ _ _ _ _ hpos
  have hG_proAll : TauCeti.IsProC TauCeti.finiteGroupClassAll.{u} G :=
    TauCeti.proCKernel_eq_bot_iff.mp TauCeti.proCKernel_finiteGroupClassAll_eq_bot
  have htop_proAll : TauCeti.IsProC TauCeti.finiteGroupClassAll.{u}
      (⊤ : OpenNormalSubgroup G).toSubgroup :=
    ProfiniteGrp.isProC_top_openNormalSubgroup TauCeti.finiteGroupClassAll.{u} hG_proAll
  have hCeq : (fun K : FiniteGrp.{u} ↦ TauCeti.finiteGroupClassAll.{u}.mem K) =
      allFiniteGroups.{u} :=
    funext fun K ↦ propext ⟨fun _ ↦ (allFiniteGroups_apply K).mpr trivial,
      fun _ ↦ TauCeti.finiteGroupClassAll_mem K⟩
  have hsup' : classSplittingRatioSup
      (fun K : FiniteGrp.{u} ↦ TauCeti.finiteGroupClassAll.{u}.mem K) n < 1 := by rwa [hCeq]
  obtain ⟨N, t, -, ht⟩ := ProfiniteGrp.exists_openNormalSubgroup_coset_powSolSet_of_isProC
    TauCeti.finiteGroupClassAll.{u} ⊤ htop_proAll hsup' hpos
  exact ⟨N.toOpenSubgroup, t, ht⟩

end SplittingRatioToTwisted

section LevaiPyberToSplittingRatio

/-- **Universal coprime transfer**: if `ψ ^ n = 1` and `twistedSolutionSet B ψ n = Set.univ`, then
`twistedSolutionSet B (ψ ^ q.val) n = Set.univ` for every unit `q : ZMod n`. -/
theorem twistedSolutionSet_pow_eq_univ_of_isUnit {B : Type*} [Group B] {n : ℕ}
    {ψ : MulAut B} (hψ : ψ ^ n = 1) {q : ZMod n} (hq : IsUnit q)
    (huniv : twistedSolutionSet B ψ.toMonoidHom n = Set.univ) :
    twistedSolutionSet B (ψ ^ q.val).toMonoidHom n = Set.univ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact twistedSolutionSet_zero
  · have : NeZero n := ⟨hn.ne'⟩
    let m : ℕ := q.val
    let r : ℕ := ((hq.unit⁻¹ : (ZMod n)ˣ) : ZMod n).val
    have hrm_cast : (r : ZMod n) * (m : ZMod n) = 1 := by
      have hr : (r : ZMod n) = ((hq.unit⁻¹ : (ZMod n)ˣ) : ZMod n) := ZMod.natCast_zmod_val _
      have hm : (m : ZMod n) = q := ZMod.natCast_zmod_val q
      rw [hr, hm]
      exact (congrArg (((hq.unit⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) hq.unit_spec.symm).trans
        (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    have hcop : Nat.Coprime r n := (ZMod.isUnit_iff_coprime r n).mp
      ⟨⟨(r : ZMod n), (m : ZMod n), hrm_cast, by rw [mul_comm, hrm_cast]⟩, rfl⟩
    let q₁ : Multiplicative (ZMod n) := Multiplicative.ofAdd (1 : ZMod n)
    have hq₁n : q₁ ^ n = 1 := Multiplicative.toAdd.injective <| by
      change (n : ℕ) • (1 : ZMod n) = 0; rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
    have hqm_r : (q₁ ^ m) ^ r = q₁ := Multiplicative.toAdd.injective <| by
      change (r : ℕ) • ((m : ℕ) • (1 : ZMod n)) = 1
      simp only [nsmul_eq_mul, mul_one]; exact hrm_cast
    have hqm_rn : (q₁ ^ m) ^ (r + n) = q₁ := by
      rw [pow_add, hqm_r, ← pow_mul, mul_comm m n, pow_mul, hq₁n, one_pow, mul_one]
    ext z; simp only [Set.mem_univ, iff_true]
    let E := B ⋊[zmodAutAction ψ hψ] Multiplicative (ZMod n)
    let g : E := ⟨z, q₁ ^ m⟩
    have hslice_n : ∀ w : E, w.right = q₁ → w ^ n = 1 := fun w hw ↦
        Monoid.mem_powSolSet_iff.mp <| by
      rw [SemidirectProduct.mem_powSolSet_iff_and, hw, zmodAutAction_ofAdd_one, huniv]
      exact ⟨Set.mem_univ _, Monoid.mem_powSolSet_iff.mpr hq₁n⟩
    have hgr_n : (g ^ n) ^ r = 1 := by
      rw [← pow_mul, mul_comm n r, pow_mul]
      exact hslice_n (g ^ r) (by rw [SemidirectProduct.pow_right]; exact hqm_r)
    have hgrn_n : (g ^ n) ^ (r + n) = 1 := by
      rw [← pow_mul, mul_comm n (r + n), pow_mul]
      exact hslice_n (g ^ (r + n)) (by rw [SemidirectProduct.pow_right]; exact hqm_rn)
    have hgn_n : (g ^ n) ^ n = 1 := by rw [pow_add, hgr_n, one_mul] at hgrn_n; exact hgrn_n
    have hord1 : orderOf (g ^ n) = 1 := Nat.eq_one_of_dvd_one <| hcop.gcd_eq_one ▸
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hgr_n) (orderOf_dvd_of_pow_eq_one hgn_n)
    have hq₁m : q₁ ^ m = Multiplicative.ofAdd (m : ZMod n) := Multiplicative.toAdd.injective <| by
      change (m : ℕ) • (1 : ZMod n) = (m : ZMod n); rw [nsmul_eq_mul, mul_one]
    have hmem_g : g ∈ Monoid.powSolSet n E :=
      Monoid.mem_powSolSet_iff.mpr (orderOf_eq_one_iff.mp hord1)
    rw [SemidirectProduct.mem_powSolSet_iff_and] at hmem_g
    have hz_mem := hmem_g.1
    change z ∈ twistedSolutionSet B (zmodAutAction ψ hψ (q₁ ^ m)).toMonoidHom n at hz_mem
    rwa [hq₁m, zmodAutAction_ofAdd_natCast] at hz_mem

/-- Universal coprime transfer biconditional for units `q : ZMod n`. -/
theorem twistedSolutionSet_pow_eq_univ_iff_of_isUnit {B : Type*} [Group B] {n : ℕ}
    {ψ : MulAut B} (hψ : ψ ^ n = 1) {q : ZMod n} (hq : IsUnit q) :
    twistedSolutionSet B (ψ ^ q.val).toMonoidHom n = Set.univ ↔
      twistedSolutionSet B ψ.toMonoidHom n = Set.univ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [twistedSolutionSet_zero]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
    · rw [pow_one] at hψ; rw [hψ, one_pow]
    · have : NeZero n := ⟨hn.ne'⟩
      have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
      refine ⟨fun hq_univ ↦ ?_, twistedSolutionSet_pow_eq_univ_of_isUnit hψ hq⟩
      have hψq_n : (ψ ^ q.val) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hψ, one_pow]
      have hq_inv : IsUnit (q⁻¹) :=
        ⟨⟨q⁻¹, q, by rw [mul_comm, ZMod.mul_inv_of_unit q hq], ZMod.mul_inv_of_unit q hq⟩, rfl⟩
      have hres := twistedSolutionSet_pow_eq_univ_of_isUnit hψq_n hq_inv hq_univ
      have hpow_eq : (ψ ^ q.val) ^ (q⁻¹).val = ψ := by
        rw [← pow_mul]
        have hmul_mod : (q.val : ZMod n) * ((q⁻¹).val : ZMod n) = 1 := by
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit q hq]
        have hpos_prod : 1 ≤ q.val * (q⁻¹).val := by
          by_contra hlt
          have h0 : q.val * (q⁻¹).val = 0 := by omega
          have h01 : ((0 : ℕ) : ZMod n) = 1 := by rw [← h0, Nat.cast_mul]; exact hmul_mod
          exact zero_ne_one (by rw [Nat.cast_zero] at h01; exact h01)
        have hdvd : n ∣ q.val * (q⁻¹).val - 1 := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos_prod, Nat.cast_mul, Nat.cast_one,
            hmul_mod, sub_self]
        obtain ⟨k, hk⟩ := hdvd
        have hprod : q.val * (q⁻¹).val = n * k + 1 := by omega
        rw [hprod, pow_add, pow_mul, hψ, one_pow, one_mul, pow_one]
      rwa [hpow_eq] at hres

private def zeroSumSubgroup (n p : ℕ) : AddSubgroup (Fin n → ZMod p) where
  carrier := {v | ∑ i, v i = 0}
  zero_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at ha hb ⊢
    rw [ha, hb, add_zero]
  neg_mem' ha := by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib] at ha ⊢
    rw [ha, neg_zero]

private def cyclicShiftMulAut (n p : ℕ) [NeZero n] :
    MulAut (ULift.{u} (Multiplicative (zeroSumSubgroup n p))) where
  toFun x := ULift.up (Multiplicative.ofAdd ⟨fun i ↦ (Multiplicative.toAdd x.down).1 (i + 1), by
    change ∑ i : Fin n, (Multiplicative.toAdd x.down).1 (i + 1) = 0
    exact (Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _
      (fun i ↦ (Multiplicative.toAdd x.down).1 i) (fun _ ↦ rfl)).trans
      (Multiplicative.toAdd x.down).2⟩)
  invFun x := ULift.up (Multiplicative.ofAdd ⟨fun i ↦ (Multiplicative.toAdd x.down).1 (i - 1), by
    change ∑ i : Fin n, (Multiplicative.toAdd x.down).1 (i - 1) = 0
    exact (Fintype.sum_equiv (Equiv.subRight (1 : Fin n)) _
      (fun i ↦ (Multiplicative.toAdd x.down).1 i) (fun _ ↦ rfl)).trans
      (Multiplicative.toAdd x.down).2⟩)
  left_inv x := by apply ULift.down_injective; apply Multiplicative.toAdd.injective; ext i; simp
  right_inv x := by apply ULift.down_injective; apply Multiplicative.toAdd.injective; ext i; simp
  map_mul' _ _ := by
    apply ULift.down_injective; apply Multiplicative.toAdd.injective; ext i; rfl

private lemma cyclicShiftMulAut_pow_val {n p : ℕ} [NeZero n] (k : ℕ)
    (x : ULift.{u} (Multiplicative (zeroSumSubgroup n p))) (i : Fin n) :
    (Multiplicative.toAdd (ULift.down ((cyclicShiftMulAut.{u} n p ^ k) x))).1 i =
      (Multiplicative.toAdd (ULift.down x)).1 (i + Fin.ofNat n k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply]
    have step : (Multiplicative.toAdd (ULift.down
        (cyclicShiftMulAut.{u} n p ((cyclicShiftMulAut.{u} n p ^ k) x)))).1 i =
        (Multiplicative.toAdd (ULift.down ((cyclicShiftMulAut.{u} n p ^ k) x))).1 (i + 1) := rfl
    rw [step, ih (i + 1), add_assoc]
    refine congrArg _ (Fin.ext ?_)
    simp [Fin.val_add, Nat.add_mod, Nat.add_comm]

private lemma cyclicShiftMulAut_pow_eq_one {n p : ℕ} [NeZero n] :
    cyclicShiftMulAut.{u} n p ^ n = 1 := by
  refine MulEquiv.ext fun x ↦ ULift.down_injective (Multiplicative.toAdd.injective
    (Subtype.ext (funext fun i ↦ ?_)))
  have h := cyclicShiftMulAut_pow_val.{u} (p := p) n x i
  rwa [Fin.ofNat_eq_cast, Fin.natCast_self, add_zero] at h

private lemma twistedPowProd_cyclicShiftMulAut_val {n p : ℕ} [NeZero n] (m : ℕ) :
    ∀ (k : ℕ) (x : ULift.{u} (Multiplicative (zeroSumSubgroup n p))) (i : Fin n),
      (Multiplicative.toAdd (ULift.down
        (twistedPowProd (cyclicShiftMulAut.{u} n p ^ m).toMonoidHom k x))).1 i =
        ∑ j ∈ Finset.range k,
          (Multiplicative.toAdd (ULift.down x)).1 (i + Fin.ofNat n (m * j))
  | 0, _, _ => by simp
  | k + 1, x, i => by
    rw [twistedPowProd_succ]
    have hmul : ∀ a b : ULift.{u} (Multiplicative (zeroSumSubgroup n p)),
        (Multiplicative.toAdd (ULift.down (a * b))).1 i =
          (Multiplicative.toAdd (ULift.down a)).1 i +
            (Multiplicative.toAdd (ULift.down b)).1 i := fun _ _ ↦ rfl
    have hiter : ∀ s : ℕ, (((cyclicShiftMulAut.{u} n p ^ m).toMonoidHom^[s]) x) =
        (cyclicShiftMulAut.{u} n p ^ (m * s)) x := fun s ↦ by
      induction s with
      | zero => simp
      | succ s ihs =>
        rw [Function.iterate_succ_apply', ihs, MulEquiv.coe_toMonoidHom, ← MulAut.mul_apply,
          ← pow_add, Nat.add_comm m (m * s), ← Nat.mul_succ]
    rw [hmul, twistedPowProd_cyclicShiftMulAut_val m k x i, hiter,
      cyclicShiftMulAut_pow_val, Finset.sum_range_succ]

private lemma twistedSolutionSet_cyclicShiftMulAut_eq_univ {n p : ℕ} [NeZero n] :
    twistedSolutionSet (ULift.{u} (Multiplicative (zeroSumSubgroup n p)))
      (cyclicShiftMulAut.{u} n p).toMonoidHom n = Set.univ := by
  ext x; simp only [mem_twistedSolutionSet_iff, Set.mem_univ, iff_true]
  apply ULift.down_injective; apply Multiplicative.toAdd.injective; apply Subtype.ext; funext i
  have h1 := twistedPowProd_cyclicShiftMulAut_val.{u} (n := n) (p := p) 1 n x i
  simp only [pow_one, one_mul] at h1
  have hsum : ∑ j ∈ Finset.range n,
      (Multiplicative.toAdd (ULift.down x)).1 (i + Fin.ofNat n j) =
      ∑ j : Fin n, (Multiplicative.toAdd (ULift.down x)).1 (i + j) := by
    rw [← Fin.sum_univ_eq_sum_range fun j : ℕ ↦
      (Multiplicative.toAdd (ULift.down x)).1 (i + Fin.ofNat n j)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.ofNat_eq_cast]
  have hshift := Fintype.sum_equiv (Equiv.addLeft i)
    (fun j : Fin n ↦ (Multiplicative.toAdd (ULift.down x)).1 (i + j))
    (fun j : Fin n ↦ (Multiplicative.toAdd (ULift.down x)).1 j) (fun _ ↦ rfl)
  rw [h1, hsum, hshift]; exact (Multiplicative.toAdd (ULift.down x)).2

private lemma twistedSolutionSet_cyclicShiftMulAut_pow_ne_univ {n p : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    (hnp : n < p) {q : ZMod n} (hq : ¬ IsUnit q) :
    twistedSolutionSet (ULift.{u} (Multiplicative (zeroSumSubgroup n p)))
      (cyclicShiftMulAut.{u} n p ^ q.val).toMonoidHom n ≠ Set.univ := by
  have h01 : (0 : Fin n) ≠ (1 : Fin n) := fun h ↦ by
    have hv := congrArg Fin.val h; simp [Nat.mod_eq_of_lt hn2] at hv
  let v₀fun : Fin n → ZMod p := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
  have hv₀_eq : ∀ i : Fin n,
      v₀fun i = (if i = 0 then (1 : ZMod p) else 0) + (if i = 1 then -1 else 0) := fun i ↦ by
    by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp [v₀fun, h0, h1, h01, h01.symm]
  have hv₀_sum : ∑ i : Fin n, v₀fun i = 0 := by
    simp only [hv₀_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      add_neg_cancel]
  let x₀ : ULift.{u} (Multiplicative (zeroSumSubgroup n p)) :=
    ULift.up (Multiplicative.ofAdd ⟨v₀fun, hv₀_sum⟩)
  intro huniv
  have hmem : x₀ ∈ twistedSolutionSet (ULift.{u} (Multiplicative (zeroSumSubgroup n p)))
      (cyclicShiftMulAut.{u} n p ^ q.val).toMonoidHom n := by rw [huniv]; trivial
  have hval0 := twistedPowProd_cyclicShiftMulAut_val.{u} (n := n) (p := p) q.val n x₀ 0
  rw [mem_twistedSolutionSet_iff] at hmem; rw [hmem] at hval0
  have hzero : (Multiplicative.toAdd (ULift.down
      (1 : ULift.{u} (Multiplicative (zeroSumSubgroup n p))))).1 0 = (0 : ZMod p) := rfl
  rw [hzero] at hval0
  have hnot_cop : ¬ q.val.Coprime n := by rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  let d : ℕ := Nat.gcd q.val n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right q.val (by omega)
  have hd_ge2 : 2 ≤ d := by omega
  have hno_one : ∀ j : ℕ, Fin.ofNat n (q.val * j) ≠ (1 : Fin n) := by
    intro j hj
    have hv := congrArg Fin.val hj
    change (q.val * j) % n = 1 % n at hv
    rw [Nat.mod_eq_of_lt hn2] at hv
    have hd_dvd_mod : d ∣ (q.val * j) % n := (Nat.dvd_mod_iff (Nat.gcd_dvd_right q.val n)).mpr
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left q.val n) j)
    rw [hv] at hd_dvd_mod
    exact absurd (Nat.le_of_dvd Nat.zero_lt_one hd_dvd_mod) (by omega)
  let S : Finset ℕ := (Finset.range n).filter fun j ↦ Fin.ofNat n (q.val * j) = 0
  have hsum_card : ∑ j ∈ Finset.range n,
      (Multiplicative.toAdd (ULift.down x₀)).1 (0 + Fin.ofNat n (q.val * j)) =
      (S.card : ZMod p) := by
    have hterm : ∀ j : ℕ,
        (Multiplicative.toAdd (ULift.down x₀)).1 (0 + Fin.ofNat n (q.val * j)) =
          if Fin.ofNat n (q.val * j) = 0 then (1 : ZMod p) else 0 := fun j ↦ by
      change v₀fun (0 + Fin.ofNat n (q.val * j)) = _; rw [zero_add]; simp only [v₀fun]
      split_ifs with h0 h1
      · rfl
      · exact absurd h1 (hno_one j)
      · rfl
    simp_rw [hterm, Finset.sum_boole, S]
  rw [hsum_card, eq_comm, ZMod.natCast_eq_zero_iff] at hval0
  have hS_pos : 0 < S.card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
  have hS_le : S.card ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
  exact absurd (Nat.le_of_dvd hS_pos hval0) (by omega)

private lemma mulEquiv_prodCongr_pow {A B : Type*} [Group A] [Group B]
    (f : MulAut A) (g : MulAut B) :
    ∀ m : ℕ, MulEquiv.prodCongr f g ^ m = MulEquiv.prodCongr (f ^ m) (g ^ m)
  | 0 => by ext ⟨a, b⟩ <;> rfl
  | m + 1 => by rw [pow_succ, mulEquiv_prodCongr_pow f g m]; ext ⟨a, b⟩ <;> rfl

private lemma product_semidirect_contradiction {n : ℕ} [NeZero n]
    (hLP : LevaiPyberConjecture.{u} n)
    (V : Type u) [Group V] [Finite V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalGroup V]
    (σ : MulAut V) (hσn : σ ^ n = 1)
    (hV_univ : twistedSolutionSet V σ.toMonoidHom n = Set.univ)
    (hV_nonunit : ∀ q : ZMod n, ¬ IsUnit q →
      twistedSolutionSet V (σ ^ q.val).toMonoidHom n ≠ Set.univ)
    (Gfam : ℕ → Type u) [∀ k, Group (Gfam k)] [∀ k, Finite (Gfam k)]
    [∀ k, TopologicalSpace (Gfam k)] [∀ k, DiscreteTopology (Gfam k)]
    [∀ k, IsTopologicalGroup (Gfam k)]
    (φfam : ∀ k, MulAut (Gfam k)) (hφ_pow : ∀ k, φfam k ^ n = 1)
    (hφ_ne : ∀ k, splittingRatio (Gfam k) (φfam k) n ≠ 1)
    {ε : ℕ → ℝ} (hε_sum : Summable ε) (hε_lt : ∑' k : ℕ, ε k < 1)
    (hφ_gt : ∀ k, 1 - ε k < splittingRatio (Gfam k) (φfam k) n) : False := by
  let Hk : ℕ → Type u := fun k ↦ Gfam k × V
  let _ : ∀ k, MeasurableSpace (Hk k) := fun _ ↦ borel _
  have _ : ∀ k, BorelSpace (Hk k) := fun _ ↦ ⟨rfl⟩
  let ψk : ∀ k, MulAut (Hk k) := fun k ↦ MulEquiv.prodCongr (φfam k) σ
  have hψ_pow : ∀ k, ψk k ^ n = 1 := fun k ↦ by
    rw [mulEquiv_prodCongr_pow, hφ_pow k, hσn]; ext ⟨a, b⟩ <;> rfl
  let H : Type u := ∀ k : ℕ, Hk k
  let _ : MeasurableSpace H := borel _
  have _ : BorelSpace H := ⟨rfl⟩
  let Φ : TauCeti.ContinuousAut H :=
    { toFun := fun f k ↦ ψk k (f k)
      invFun := fun f k ↦ (ψk k).symm (f k)
      left_inv := fun f ↦ funext fun k ↦ (ψk k).symm_apply_apply (f k)
      right_inv := fun f ↦ funext fun k ↦ (ψk k).apply_symm_apply (f k)
      map_mul' := fun f g ↦ funext fun k ↦ (ψk k).map_mul (f k) (g k)
      continuous_toFun :=
        continuous_pi fun k ↦ continuous_of_discreteTopology.comp (continuous_apply k)
      continuous_invFun :=
        continuous_pi fun k ↦ continuous_of_discreteTopology.comp (continuous_apply k) }
  have hΦ_pow_eval : ∀ (m : ℕ) (f : H) (k : ℕ),
      (Φ.toMulAut ^ m) f k = (ψk k ^ m) (f k) := fun m ↦ by
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro f k
      rw [pow_succ', MulAut.mul_apply, TauCeti.ContinuousAut.coe_toMulAut, pow_succ',
        MulAut.mul_apply]
      change ψk k ((Φ.toMulAut ^ m) f k) = ψk k ((ψk k ^ m) (f k)); rw [ih]
  have hΦn : Φ.toMulAut ^ n = 1 := MulEquiv.ext fun f ↦ funext fun k ↦ by
    rw [hΦ_pow_eval, hψ_pow k, MulAut.one_apply, MulAut.one_apply]
  let E : Type u := H ⋊[zmodAutAction Φ.toMulAut hΦn] Multiplicative (ZMod n)
  let _ : MeasurableSpace E := borel _
  have _ : BorelSpace E := ⟨rfl⟩
  let q₁ : Multiplicative (ZMod n) := Multiplicative.ofAdd (1 : ZMod n)
  have hq₁n : q₁ ^ n = 1 := Multiplicative.toAdd.injective <| by
    change (n : ℕ) • (1 : ZMod n) = 0; rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
  have hslice_pos : 0 < TauCeti.haarProb H
      ((fun x : H ↦ (⟨x, q₁⟩ : E)) ⁻¹' Monoid.powSolSet n E) := by
    have hpre_eq : (fun x : H ↦ (⟨x, q₁⟩ : E)) ⁻¹' Monoid.powSolSet n E =
        Set.univ.pi fun k ↦ twistedSolutionSet (Hk k) (ψk k).toMonoidHom n := by
      ext x
      rw [Set.mem_preimage, SemidirectProduct.mem_powSolSet_iff x hq₁n, zmodAutAction_ofAdd_one]
      have hhom : Φ.toMulAut.toMonoidHom = MonoidHom.piMap fun k ↦ (ψk k).toMonoidHom :=
        MonoidHom.ext fun f ↦ funext fun k ↦ by
          change Φ.toMulAut f k = ψk k (f k); rw [TauCeti.ContinuousAut.coe_toMulAut]; rfl
      rw [hhom, twistedSolutionSet_pi]
    rw [hpre_eq]
    refine MeasureTheory.haarProb_pi_univ_pos_of_tsum_lt_one hε_sum (fun k ↦ ?_) hε_lt
    rw [TauCeti.haarProb_real_apply, ← splittingRatio_def, splittingRatio_prodCongr (φfam k) σ n,
      (splittingRatio_eq_one_iff σ n).mpr hV_univ, mul_one]
    exact (hφ_gt k).le
  have hE_pos : 0 < TauCeti.haarProb E (Monoid.powSolSet n E) :=
    SemidirectProduct.haarProb_pos_of_slice_pos q₁ hslice_pos
  obtain ⟨U, t, ht⟩ := hLP E hE_pos
  let U_H : Set H := SemidirectProduct.inl ⁻¹' (U : Set E)
  have hUH_open : IsOpen U_H :=
    U.isOpen.preimage (SemidirectProduct.continuous_mk continuous_id continuous_const)
  obtain ⟨I, u, hu_props, hIsub⟩ := (isOpen_pi_iff.mp hUH_open) 1 U.one_mem
  obtain ⟨k₀, hk₀⟩ := Infinite.exists_notMem_finset I
  let m₀ : ZMod n := Multiplicative.toAdd t.right
  have hm₀_eq : t.right = Multiplicative.ofAdd (m₀.val : ZMod n) := by
    rw [ZMod.natCast_zmod_val, ofAdd_toAdd]
  have hcoset_k₀ : twistedSolutionSet (Hk k₀) (ψk k₀ ^ m₀.val).toMonoidHom n = Set.univ := by
    ext z; simp only [Set.mem_univ, iff_true]
    let y : Hk k₀ := (ψk k₀ ^ m₀.val)⁻¹ ((t.left k₀)⁻¹ * z)
    let e : H := Pi.mulSingle k₀ y
    have he_mem : e ∈ U_H := hIsub fun k hkI ↦ by
      have hne : k ≠ k₀ := fun h ↦ hk₀ (h ▸ hkI)
      change Pi.mulSingle k₀ y k ∈ u k
      rw [Pi.mulSingle_eq_of_ne hne]; exact (hu_props k hkI).2
    have hpow_tu : (t * (⟨e, 1⟩ : E)) ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (ht _ he_mem)
    have htu_left : (t * (⟨e, 1⟩ : E)).left =
        t.left * zmodAutAction Φ.toMulAut hΦn t.right e := rfl
    have htu_right : (t * (⟨e, 1⟩ : E)).right = t.right := mul_one t.right
    have hleft_mem : (t * (⟨e, 1⟩ : E)).left ∈
        twistedSolutionSet H (zmodAutAction Φ.toMulAut hΦn t.right).toMonoidHom n := by
      have hmem_E := Monoid.mem_powSolSet_iff.mpr hpow_tu
      rw [SemidirectProduct.mem_powSolSet_iff_and, htu_right] at hmem_E; exact hmem_E.1
    rw [htu_left, hm₀_eq, zmodAutAction_ofAdd_natCast] at hleft_mem
    have hcoord : (t.left * (Φ.toMulAut ^ m₀.val) e) k₀ = z := by
      rw [Pi.mul_apply, hΦ_pow_eval]; dsimp only [e]; rw [Pi.mulSingle_eq_same]; simp [y]
    have hintw : ∀ f : H, (Pi.evalMonoidHom Hk k₀) ((Φ.toMulAut ^ m₀.val).toMonoidHom f) =
        (ψk k₀ ^ m₀.val).toMonoidHom ((Pi.evalMonoidHom Hk k₀) f) := fun f ↦
      hΦ_pow_eval m₀.val f k₀
    exact hcoord ▸ map_mem_twistedSolutionSet (Pi.evalMonoidHom Hk k₀) hintw hleft_mem
  have hprod_eq : twistedSolutionSet (Hk k₀) (ψk k₀ ^ m₀.val).toMonoidHom n =
      twistedSolutionSet (Gfam k₀) (φfam k₀ ^ m₀.val).toMonoidHom n ×ˢ
        twistedSolutionSet V (σ ^ m₀.val).toMonoidHom n := by
    rw [mulEquiv_prodCongr_pow, twistedSolutionSet_mulEquiv_prod]
  rw [hprod_eq] at hcoset_k₀
  by_cases hunit : IsUnit m₀
  · have hG_univ : twistedSolutionSet (Gfam k₀) (φfam k₀ ^ m₀.val).toMonoidHom n = Set.univ := by
      ext a; have hmem : (a, (1 : V)) ∈ Set.univ := trivial
      rw [← hcoset_k₀, Set.mem_prod] at hmem; simpa using hmem.1
    have hG_orig := (twistedSolutionSet_pow_eq_univ_iff_of_isUnit (hφ_pow k₀) hunit).mp hG_univ
    exact hφ_ne k₀ ((splittingRatio_eq_one_iff (φfam k₀) n).mpr hG_orig)
  · have hV_univ' : twistedSolutionSet V (σ ^ m₀.val).toMonoidHom n = Set.univ := by
      ext b; have hmem : ((1 : Gfam k₀), b) ∈ Set.univ := trivial
      rw [← hcoset_k₀, Set.mem_prod] at hmem; simpa using hmem.2
    exact hV_nonunit m₀ hunit hV_univ'

/-- **Repaired `LP(n) → SR(n)` for `1 ≤ n`**: the Lévai–Pyber conjecture at exponent `n ≥ 1`
implies `classSplittingRatioSup allFiniteGroups n < 1`. -/
theorem levaiPyber_implies_splittingRatioSupLtOne_of_pos {n : ℕ} (hn : 1 ≤ n)
    (hLP : LevaiPyberConjecture.{u} n) :
    classSplittingRatioSup allFiniteGroups.{u} n < 1 := by
  by_contra hnot
  have hsup_eq : classSplittingRatioSup allFiniteGroups.{u} n = 1 :=
    le_antisymm (classSplittingRatioSup_le_one _ n) (not_lt.mp hnot)
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [classSplittingRatioSup_all_one] at hsup_eq; norm_num at hsup_eq
  · obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n + 1)
    have hp_gt : n < p := by omega
    have : NeZero n := ⟨by omega⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    let V : Type u := ULift.{u} (Multiplicative (zeroSumSubgroup n p))
    let ε : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k
    have hex_pair : ∀ k : ℕ, ∃ (G : FiniteGrp.{u}) (φ : MulAut G),
        φ ^ n = 1 ∧ splittingRatio G φ n ≠ 1 ∧ 1 - ε k < splittingRatio G φ n := fun k ↦ by
      by_contra hnone; push Not at hnone
      have hle_sup : classSplittingRatioSup allFiniteGroups.{u} n ≤ max (1 - ε k) 0 := by
        rw [classSplittingRatioSup_def]; refine Real.sSup_le ?_ (le_max_right _ _)
        rintro r ⟨G, -, φ, hφ, hne, rfl⟩; exact (hnone G φ hφ hne).trans (le_max_left _ _)
      have hε_pos : 0 < ε k := by positivity
      have hmax_lt : max (1 - ε k) 0 < 1 := max_lt (by linarith) zero_lt_one; linarith
    let Gfam : ℕ → FiniteGrp.{u} := fun k ↦ Classical.choose (hex_pair k)
    let φfam : ∀ k : ℕ, MulAut (Gfam k) := fun k ↦
      Classical.choose (Classical.choose_spec (hex_pair k))
    have hφ_pow : ∀ k, φfam k ^ n = 1 := fun k ↦
      (Classical.choose_spec (Classical.choose_spec (hex_pair k))).1
    have hφ_ne : ∀ k, splittingRatio (Gfam k) (φfam k) n ≠ 1 := fun k ↦
      (Classical.choose_spec (Classical.choose_spec (hex_pair k))).2.1
    have hφ_gt : ∀ k, 1 - ε k < splittingRatio (Gfam k) (φfam k) n := fun k ↦
      (Classical.choose_spec (Classical.choose_spec (hex_pair k))).2.2
    let _ : ∀ k, TopologicalSpace (Gfam k) := fun _ ↦ ⊥
    have _ : ∀ k, DiscreteTopology (Gfam k) := fun _ ↦ ⟨rfl⟩
    let _ : TopologicalSpace V := ⊥
    have _ : DiscreteTopology V := ⟨rfl⟩
    have hε_sum : Summable ε :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ)
    have hε_lt : ∑' k : ℕ, ε k < 1 := by
      simp only [ε, tsum_mul_left, tsum_geometric_two]; norm_num
    exact product_semidirect_contradiction hLP V (cyclicShiftMulAut.{u} n p)
      cyclicShiftMulAut_pow_eq_one twistedSolutionSet_cyclicShiftMulAut_eq_univ
      (fun q hq ↦ twistedSolutionSet_cyclicShiftMulAut_pow_ne_univ hn2 hp_gt hq)
      (fun k ↦ Gfam k) φfam hφ_pow hφ_ne hε_sum hε_lt hφ_gt

/-- **LP(n) → SR(n) for all `n : ℕ`**: at `n = 0` we have `c₀ = 0 < 1`, and for `n ≥ 1` this
follows from `Group.levaiPyber_implies_splittingRatioSupLtOne_of_pos`. -/
theorem levaiPyber_implies_splittingRatioSupLtOne (n : ℕ) :
    LevaiPyberConjecture.{u} n → classSplittingRatioSup allFiniteGroups.{u} n < 1 := by
  cases n with
  | zero => intro _; rw [classSplittingRatioSup_zero]; norm_num
  | succ n => exact levaiPyber_implies_splittingRatioSupLtOne_of_pos (Nat.succ_pos n)

/-- Full equivalence between `Group.LevaiPyberConjecture n` and
`classSplittingRatioSup allFiniteGroups n < 1` for all `n : ℕ`. -/
theorem levaiPyber_iff_splittingRatioSupLtOne (n : ℕ) :
    LevaiPyberConjecture.{u} n ↔ classSplittingRatioSup allFiniteGroups.{u} n < 1 :=
  ⟨levaiPyber_implies_splittingRatioSupLtOne n, splittingRatioSupLtOne_implies_levaiPyber⟩

/-- Full equivalence between `Group.LevaiPyberConjecture n` and
`Group.AllSplittingRatioSupLtOne n` for all `n : ℕ`. -/
theorem levaiPyber_iff_allSplittingRatioSupLtOne (n : ℕ) :
    LevaiPyberConjecture.{u} n ↔ AllSplittingRatioSupLtOne.{u} n := by
  simpa only [allSplittingRatioSupLtOne_iff] using levaiPyber_iff_splittingRatioSupLtOne.{u} n

/-- Full equivalence between `Group.TwistedLevaiPyberConjecture n` and
`classSplittingRatioSup allFiniteGroups n < 1` for all `n : ℕ`. -/
theorem twistedLevaiPyber_iff_splittingRatioSupLtOne (n : ℕ) :
    TwistedLevaiPyberConjecture.{u} n ↔ classSplittingRatioSup allFiniteGroups.{u} n < 1 :=
  ⟨fun h ↦ levaiPyber_implies_splittingRatioSupLtOne n (twistedLevaiPyber_implies_levaiPyber h),
    splittingRatioSupLtOne_implies_twistedLevaiPyber⟩

/-- Full equivalence between `Group.TwistedLevaiPyberConjecture n` and
`Group.AllSplittingRatioSupLtOne n` for all `n : ℕ`. -/
theorem twistedLevaiPyber_iff_allSplittingRatioSupLtOne (n : ℕ) :
    TwistedLevaiPyberConjecture.{u} n ↔ AllSplittingRatioSupLtOne.{u} n := by
  simpa only [allSplittingRatioSupLtOne_iff] using
    twistedLevaiPyber_iff_splittingRatioSupLtOne.{u} n

/-- Full equivalence between the twisted and untwisted Lévai–Pyber conjectures for all `n : ℕ`. -/
theorem twistedLevaiPyber_iff_levaiPyber (n : ℕ) :
    TwistedLevaiPyberConjecture.{u} n ↔ LevaiPyberConjecture.{u} n :=
  (twistedLevaiPyber_iff_splittingRatioSupLtOne.{u} n).trans
    (levaiPyber_iff_splittingRatioSupLtOne.{u} n).symm

end LevaiPyberToSplittingRatio

/-! ### 4. Hughes–Thompson Index Bound and Unconditional Base Cases (`n = 0, 1, 2`) -/

section HughesThompsonAndBaseCases

/-- **Hughes–Thompson index bound**: if `c_n < 1` and `H_n(G) ≠ ⊥` in a finite group `G`, then
`[G : H_n(G)] < 1 / (1 - c_n)`. -/
theorem hughesSubgroup_index_lt_of_splittingRatioSup_lt_one {n : ℕ}
    (hsup : classSplittingRatioSup allFiniteGroups.{u} n < 1) {G : Type u} [Group G] [Finite G]
    (hH : hughesSubgroup G n ≠ ⊥) :
    ((hughesSubgroup G n).index : ℝ) < 1 / (1 - classSplittingRatioSup allFiniteGroups.{u} n) := by
  have huniv_ne : Monoid.powSolSet n G ≠ Set.univ :=
    (hughesSubgroup_eq_bot_iff_powSolSet_eq_univ n).not.mp hH
  have hsr_ne : splittingRatio G 1 n ≠ 1 := by
    rw [ne_eq, splittingRatio_eq_one_iff]
    change twistedSolutionSet G (MonoidHom.id G) n ≠ Set.univ; rwa [twistedSolutionSet_id]
  have hsr_le : splittingRatio G 1 n ≤ classSplittingRatioSup allFiniteGroups.{u} n :=
    splittingRatio_le_classSplittingRatioSup (G := FiniteGrp.of G)
      ((allFiniteGroups_apply (FiniteGrp.of G)).mpr trivial) (one_pow n) hsr_ne
  have hssub : (hughesSubgroup G n : Set G)ᶜ ⊂ Monoid.powSolSet n G := by
    refine ssubset_iff_subset_ne.mpr ⟨compl_hughesSubgroup_subset_powSolSet n, fun heq ↦ ?_⟩
    have h1_mem : (1 : G) ∈ Monoid.powSolSet n G := Monoid.one_mem_powSolSet n
    rw [← heq] at h1_mem; exact h1_mem (hughesSubgroup G n).one_mem
  have hcard_lt : ((hughesSubgroup G n : Set G)ᶜ).ncard < (Monoid.powSolSet n G).ncard :=
    Set.ncard_lt_ncard hssub (Set.toFinite _)
  have hcompl_add : (hughesSubgroup G n : Set G).ncard +
      ((hughesSubgroup G n : Set G)ᶜ).ncard = Nat.card G := Set.ncard_add_ncard_compl _
  have hH_ncard : (hughesSubgroup G n : Set G).ncard = Nat.card (hughesSubgroup G n) :=
    (Nat.card_coe_set_eq _).symm
  have hidx_mul : (hughesSubgroup G n).index * Nat.card (hughesSubgroup G n) = Nat.card G :=
    Subgroup.index_mul_card (hughesSubgroup G n)
  have hG_pos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hidx_pos : (0 : ℝ) < ((hughesSubgroup G n).index : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_mul] at hidx_mul; exact Nat.card_pos.ne' hidx_mul.symm)
  have hcompl_real : (((hughesSubgroup G n : Set G)ᶜ).ncard : ℝ) / (Nat.card G : ℝ) =
      1 - ((hughesSubgroup G n).index : ℝ)⁻¹ := by
    have hcompl_nat : ((hughesSubgroup G n : Set G)ᶜ).ncard =
        Nat.card G - Nat.card (hughesSubgroup G n) := by omega
    have hcard_H_real : (Nat.card (hughesSubgroup G n) : ℝ) =
        (Nat.card G : ℝ) / ((hughesSubgroup G n).index : ℝ) :=
      (eq_div_iff hidx_pos.ne').mpr (by exact_mod_cast (mul_comm _ _).trans hidx_mul)
    have hH_le_G : Nat.card (hughesSubgroup G n) ≤ Nat.card G := by
      rw [← hH_ncard]
      exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (Set.ncard_univ G)
    rw [hcompl_nat, Nat.cast_sub hH_le_G, sub_div, div_self hG_pos.ne', hcard_H_real]; field_simp
  have hsr_id : splittingRatio G 1 n = (Monoid.powSolSet n G).ncard / (Nat.card G : ℝ) := by
    rw [splittingRatio_def]
    change ((twistedSolutionSet G (MonoidHom.id G) n).ncard : ℝ) / (Nat.card G : ℝ) = _
    rw [twistedSolutionSet_id]
  have hstrict : 1 - ((hughesSubgroup G n).index : ℝ)⁻¹ <
      classSplittingRatioSup allFiniteGroups.{u} n := by
    calc 1 - ((hughesSubgroup G n).index : ℝ)⁻¹
        = (((hughesSubgroup G n : Set G)ᶜ).ncard : ℝ) / (Nat.card G : ℝ) := hcompl_real.symm
      _ < ((Monoid.powSolSet n G).ncard : ℝ) / (Nat.card G : ℝ) :=
          div_lt_div_of_pos_right (Nat.cast_lt.mpr hcard_lt) hG_pos
      _ = splittingRatio G 1 n := hsr_id.symm
      _ ≤ classSplittingRatioSup allFiniteGroups.{u} n := hsr_le
  have hpos_den : 0 < 1 - classSplittingRatioSup allFiniteGroups.{u} n := sub_pos.mpr hsup
  exact (lt_one_div hidx_pos hpos_den).mpr (by rw [one_div]; linarith)

/-- If `c_n < 1`, then the Hughes–Thompson subgroup `H_n(G)` has uniformly bounded index across
all finite groups `G` with `H_n(G) ≠ ⊥`. -/
theorem hughesThompsonBoundedIndex_of_splittingRatioSup_lt_one {n : ℕ}
    (hsup : classSplittingRatioSup allFiniteGroups.{u} n < 1) :
    HughesThompsonBoundedIndex.{u} n := by
  refine ⟨Nat.floor (1 / (1 - classSplittingRatioSup allFiniteGroups.{u} n)), fun G _ _ hH ↦ ?_⟩
  have hlt := hughesSubgroup_index_lt_of_splittingRatioSup_lt_one hsup hH
  by_contra hnot
  have hge : Nat.floor (1 / (1 - classSplittingRatioSup allFiniteGroups.{u} n)) + 1 ≤
      (hughesSubgroup G n).index := by omega
  have hfloor := Nat.lt_floor_add_one (1 / (1 - classSplittingRatioSup allFiniteGroups.{u} n))
  have hle_r : ((Nat.floor (1 / (1 - classSplittingRatioSup allFiniteGroups.{u} n)) + 1 : ℕ) : ℝ) ≤
      ((hughesSubgroup G n).index : ℝ) := Nat.cast_le.mpr hge
  push_cast at hle_r; linarith

/-- If the Lévai–Pyber conjecture holds at `n`, then `H_n(G)` has uniformly bounded index. -/
theorem hughesThompsonBoundedIndex_of_levaiPyber {n : ℕ} (hLP : LevaiPyberConjecture.{u} n) :
    HughesThompsonBoundedIndex.{u} n :=
  hughesThompsonBoundedIndex_of_splittingRatioSup_lt_one
    (levaiPyber_implies_splittingRatioSupLtOne n hLP)

/-- Unconditional base case `n = 0` for `Group.LevaiPyberConjecture`. -/
theorem levaiPyberConjecture_zero : LevaiPyberConjecture.{u} 0 :=
  splittingRatioSupLtOne_implies_levaiPyber (by rw [classSplittingRatioSup_zero]; norm_num)

/-- Unconditional base case `n = 0` for `Group.TwistedLevaiPyberConjecture`. -/
theorem twistedLevaiPyberConjecture_zero : TwistedLevaiPyberConjecture.{u} 0 :=
  splittingRatioSupLtOne_implies_twistedLevaiPyber (by rw [classSplittingRatioSup_zero]; norm_num)

/-- Unconditional base case `n = 0` for `Group.HughesThompsonBoundedIndex` (vacuous since
`H_0(G) = ⊥`). -/
theorem hughesThompsonBoundedIndex_zero : HughesThompsonBoundedIndex.{u} 0 :=
  ⟨0, fun _ _ _ hH ↦ False.elim (hH hughesSubgroup_zero)⟩

/-- Unconditional base case `n = 1` for `Group.LevaiPyberConjecture` (from `c₁ = 1 / 2 < 1`). -/
theorem levaiPyberConjecture_one : LevaiPyberConjecture.{u} 1 :=
  splittingRatioSupLtOne_implies_levaiPyber (by rw [classSplittingRatioSup_all_one]; norm_num)

/-- Unconditional base case `n = 1` for `Group.TwistedLevaiPyberConjecture`
(from `c₁ = 1 / 2 < 1`). -/
theorem twistedLevaiPyberConjecture_one : TwistedLevaiPyberConjecture.{u} 1 :=
  splittingRatioSupLtOne_implies_twistedLevaiPyber
    (by rw [classSplittingRatioSup_all_one]; norm_num)

/-- Unconditional base case `n = 1` for `Group.HughesThompsonBoundedIndex` (`H_1(G) = ⊤` has
index `1`). -/
theorem hughesThompsonBoundedIndex_one : HughesThompsonBoundedIndex.{u} 1 :=
  ⟨1, fun G _ _ _ ↦ by rw [hughesSubgroup_one, Subgroup.index_top]⟩

/-- Unconditional base case `n = 2` for `Group.LevaiPyberConjecture` (from Manning's theorem
`c₂ = 3 / 4 < 1`). -/
theorem levaiPyberConjecture_two : LevaiPyberConjecture.{u} 2 :=
  splittingRatioSupLtOne_implies_levaiPyber (by rw [classSplittingRatioSup_all_two]; norm_num)

/-- Unconditional base case `n = 2` for `Group.TwistedLevaiPyberConjecture` (from Manning's
theorem `c₂ = 3 / 4 < 1`). -/
theorem twistedLevaiPyberConjecture_two : TwistedLevaiPyberConjecture.{u} 2 :=
  splittingRatioSupLtOne_implies_twistedLevaiPyber
    (by rw [classSplittingRatioSup_all_two]; norm_num)

/-- At exponent `2`, every finite group `G` with `H_2(G) ≠ ⊥` satisfies `[G : H_2(G)] < 4`. -/
theorem hughesSubgroup_index_lt_four_of_two {G : Type u} [Group G] [Finite G]
    (hH : hughesSubgroup G 2 ≠ ⊥) :
    (hughesSubgroup G 2).index < 4 := by
  have hlt := hughesSubgroup_index_lt_of_splittingRatioSup_lt_one
    (by rw [classSplittingRatioSup_all_two]; norm_num) hH
  rw [classSplittingRatioSup_all_two] at hlt
  have hreal : ((hughesSubgroup G 2).index : ℝ) < (4 : ℕ) := by norm_num at hlt ⊢; exact hlt
  exact Nat.cast_lt.mp hreal

/-- Unconditional base case `n = 2` for `Group.HughesThompsonBoundedIndex` (`[G : H_2(G)] ≤ 3`).
-/
theorem hughesThompsonBoundedIndex_two : HughesThompsonBoundedIndex.{u} 2 :=
  ⟨3, fun _ _ _ hH ↦ Nat.lt_succ_iff.mp (hughesSubgroup_index_lt_four_of_two hH)⟩

end HughesThompsonAndBaseCases

end Group
