module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex

/-!
# Foundational Poset, Apartment, and Opposition Carriers of the Spherical Tits Building

Given a division ring `F` and a left `F`-module `V`, this module defines the canonical shared
carriers for the spherical Tits building `T(V)` and `T_n(F)` following Quillen (1973, §2),
Borel–Serre (1973, §8), and Weibel (*The K-Book*, Ch. IV.8–9 & V.8):

* `ProperSubspace F V` and `ProperSubspacePoset F n`: the poset of proper nonzero `F`-subspaces.
* `titsBuilding F V` and `titsBuildingStd F n`: the spherical Tits building realized as the
  order complex `TauCeti.AbstractSimplicialComplex.orderComplex (ProperSubspace F V)`.
* `ProperFinset n` and `basisSpanSubspace b I`: the proper nonempty subset poset of `Fin n` and
  its coordinate subspace realization for any `F`-basis `b`.
* `standardSubspace F n k`, `CompleteFlag F V n`, `IsOppositeToStandard F n`, and
  `OppositeChamber F n`: complete flags and chambers opposite to the standard coordinate flag.
-/

@[expose] public section

namespace NumberTheory.KTheory.SolomonTitsBuilding

universe u v

/-! ### 1. Poset of proper nonzero subspaces and order-complex spherical building -/

/-- The poset of proper nonzero `F`-subspaces `{W : Submodule F V // W ≠ ⊥ ∧ W ≠ ⊤}` ordered by
subspace inclusion (`\label{def:stb-proper-subspace-poset}`). -/
def ProperSubspace (F : Type u) [DivisionRing F] (V : Type v) [AddCommGroup V] [Module F V] :
    Type v :=
  {W : Submodule F V // W ≠ ⊥ ∧ W ≠ ⊤}

namespace ProperSubspace

variable {F : Type u} [DivisionRing F] {V : Type v} [AddCommGroup V] [Module F V]

instance instPartialOrder : PartialOrder (ProperSubspace F V) :=
  Subtype.partialOrder _

/-- Underlying `F`-submodule of a proper nonzero subspace. -/
def toSubmodule (W : ProperSubspace F V) : Submodule F V :=
  W.1

@[simp]
theorem toSubmodule_mk (W : Submodule F V) (h : W ≠ ⊥ ∧ W ≠ ⊤) :
    toSubmodule ⟨W, h⟩ = W :=
  rfl

theorem ne_bot (W : ProperSubspace F V) : W.1 ≠ ⊥ :=
  W.2.1

theorem ne_top (W : ProperSubspace F V) : W.1 ≠ ⊤ :=
  W.2.2

@[ext]
theorem ext {W₁ W₂ : ProperSubspace F V} (h : W₁.1 = W₂.1) : W₁ = W₂ :=
  Subtype.ext h

theorem mk_le_mk {W₁ W₂ : Submodule F V} {h₁ : W₁ ≠ ⊥ ∧ W₁ ≠ ⊤} {h₂ : W₂ ≠ ⊥ ∧ W₂ ≠ ⊤} :
    (⟨W₁, h₁⟩ : ProperSubspace F V) ≤ ⟨W₂, h₂⟩ ↔ W₁ ≤ W₂ :=
  Iff.rfl

theorem le_iff {W₁ W₂ : ProperSubspace F V} : W₁ ≤ W₂ ↔ W₁.1 ≤ W₂.1 :=
  Iff.rfl

theorem lt_iff {W₁ W₂ : ProperSubspace F V} : W₁ < W₂ ↔ W₁.1 < W₂.1 :=
  Iff.rfl

/-- Dimension (`finrank`) of a proper nonzero subspace (`\label{lem:stb-rank-bounds}`). -/
noncomputable def subspaceRank (W : ProperSubspace F V) : ℕ :=
  Module.finrank F W.1

@[simp]
theorem subspaceRank_def (W : ProperSubspace F V) :
    W.subspaceRank = Module.finrank F W.1 :=
  rfl

/-- Every proper nonzero subspace of a finite-dimensional vector space has `1 ≤ finrank`
(`\label{lem:stb-rank-bounds}`). -/
theorem one_le_subspaceRank [FiniteDimensional F V] (W : ProperSubspace F V) :
    1 ≤ W.subspaceRank := by
  rw [subspaceRank_def, Nat.succ_le_iff, Module.finrank_pos_iff]
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  apply W.ne_bot
  rw [eq_bot_iff]
  intro x hx
  have hzero : (⟨x, hx⟩ : W.1) = 0 := Subsingleton.elim _ _
  have hx0 : x = 0 := congrArg Subtype.val hzero
  rw [hx0]
  exact Submodule.zero_mem ⊥

/-- Every proper nonzero subspace of a finite-dimensional vector space satisfies
`finrank W < finrank V` (`\label{lem:stb-rank-bounds}`). -/
theorem subspaceRank_lt_finrank [FiniteDimensional F V] (W : ProperSubspace F V) :
    W.subspaceRank < Module.finrank F V :=
  Submodule.finrank_lt W.ne_top

/-- Every proper nonzero subspace satisfies `finrank W ≤ finrank V - 1`
(`\label{lem:stb-rank-bounds}`). -/
theorem subspaceRank_le_finrank_sub_one [FiniteDimensional F V] (W : ProperSubspace F V) :
    W.subspaceRank ≤ Module.finrank F V - 1 := by
  have hlt := W.subspaceRank_lt_finrank
  omega

/-- Dimension is strictly monotone on `ProperSubspace F V` when `V` is finite-dimensional
(`\label{lem:stb-rank-bounds}`). -/
theorem subspaceRank_strictMono [FiniteDimensional F V] :
    StrictMono (subspaceRank (F := F) (V := V)) := by
  intro W₁ W₂ hlt
  exact Submodule.finrank_lt_finrank_of_lt hlt

/-- When `finrank F V ≤ 1`, `V` has no proper nonzero subspaces
(`\label{lem:stb-rank-bounds}`). -/
theorem isEmpty_properSubspace_of_finrank_le_one [FiniteDimensional F V]
    (h : Module.finrank F V ≤ 1) :
    IsEmpty (ProperSubspace F V) := by
  refine ⟨fun W ↦ ?_⟩
  have h1 := W.one_le_subspaceRank
  have h2 := W.subspaceRank_lt_finrank
  omega

end ProperSubspace

/-- Standard poset of proper nonzero `F`-subspaces of `F^n = (Fin n → F)`
(`\label{def:stb-proper-subspace-poset}`). -/
abbrev ProperSubspacePoset (F : Type u) [DivisionRing F] (n : ℕ) : Type u :=
  ProperSubspace F (Fin n → F)

/-- The spherical Tits building `T(V)` of a vector space `V` over `F`, defined as the order
complex of `ProperSubspace F V` (`\label{def:stb-proper-subspace-poset}`). -/
noncomputable def titsBuilding (F : Type u) [DivisionRing F] (V : Type v)
    [AddCommGroup V] [Module F V] :
    AbstractSimplicialComplex (ProperSubspace F V) :=
  TauCeti.AbstractSimplicialComplex.orderComplex (ProperSubspace F V)

@[simp]
theorem titsBuilding_def (F : Type u) [DivisionRing F] (V : Type v)
    [AddCommGroup V] [Module F V] :
    titsBuilding F V = TauCeti.AbstractSimplicialComplex.orderComplex (ProperSubspace F V) :=
  rfl

/-- The standard spherical Tits building `T_n(F)` on `Fin n → F`
(`\label{def:stb-proper-subspace-poset}`). -/
noncomputable abbrev titsBuildingStd (F : Type u) [DivisionRing F] (n : ℕ) :
    AbstractSimplicialComplex (ProperSubspacePoset F n) :=
  titsBuilding F (Fin n → F)

/-! ### 2. Proper subset poset, coordinate spans, complete flags, and opposite chambers -/

/-- Poset of nonempty proper subsets `∅ ⊂neq I ⊂neq Fin n` modeling an apartment of `T_n(F)`
(`\label{def:stb-chambers-opposition}`). -/
def ProperFinset (n : ℕ) : Type :=
  {I : Finset (Fin n) // I.Nonempty ∧ I ≠ Finset.univ}

namespace ProperFinset

instance instPartialOrder (n : ℕ) : PartialOrder (ProperFinset n) :=
  Subtype.partialOrder _

instance instDecidableEq (n : ℕ) : DecidableEq (ProperFinset n) :=
  inferInstanceAs (DecidableEq {I : Finset (Fin n) // I.Nonempty ∧ I ≠ Finset.univ})

instance instFintype (n : ℕ) : Fintype (ProperFinset n) :=
  Subtype.fintype fun I : Finset (Fin n) ↦ I.Nonempty ∧ I ≠ Finset.univ

@[ext]
theorem ext {n : ℕ} {I J : ProperFinset n} (h : I.1 = J.1) : I = J :=
  Subtype.ext h

@[simp]
theorem le_iff {n : ℕ} {I J : ProperFinset n} : I ≤ J ↔ I.1 ⊆ J.1 :=
  Iff.rfl

@[simp]
theorem lt_iff {n : ℕ} {I J : ProperFinset n} : I < J ↔ I.1 ⊂ J.1 :=
  Iff.rfl

end ProperFinset

/-- Coordinate subspace `span_F {b i | i ∈ I}` determined by an `F`-basis `b` and `I ⊆ Fin n`
(`\label{def:stb-chambers-opposition}`). -/
noncomputable def basisSpanSubspace {F : Type u} [DivisionRing F] {V : Type v}
    [AddCommGroup V] [Module F V] {n : ℕ} (b : Module.Basis (Fin n) F V)
    (I : Finset (Fin n)) : Submodule F V :=
  Submodule.span F (b '' (I : Set (Fin n)))

@[simp]
theorem basisSpanSubspace_empty {F : Type u} [DivisionRing F] {V : Type v}
    [AddCommGroup V] [Module F V] {n : ℕ} (b : Module.Basis (Fin n) F V) :
    basisSpanSubspace b ∅ = ⊥ := by
  simp [basisSpanSubspace]

theorem basisSpanSubspace_mono {F : Type u} [DivisionRing F] {V : Type v}
    [AddCommGroup V] [Module F V] {n : ℕ} (b : Module.Basis (Fin n) F V)
    {I J : Finset (Fin n)} (hIJ : I ⊆ J) :
    basisSpanSubspace b I ≤ basisSpanSubspace b J :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hIJ))

/-- The `k`-th standard coordinate prefix subspace `span_F {e_i | i.val < k}` of `Fin n → F`
(`\label{def:stb-chambers-opposition}`). -/
def standardSubspace (F : Type u) [DivisionRing F] (n k : ℕ) : Submodule F (Fin n → F) :=
  Submodule.span F {v : Fin n → F | ∃ i : Fin n, i.val < k ∧ v = Pi.single i (1 : F)}

@[simp]
theorem standardSubspace_zero (F : Type u) [DivisionRing F] (n : ℕ) :
    standardSubspace F n 0 = ⊥ := by
  rw [standardSubspace]
  have hempty : {v : Fin n → F | ∃ i : Fin n, i.val < 0 ∧ v = Pi.single i (1 : F)} = ∅ := by
    ext v
    simp
  rw [hempty, Submodule.span_empty]

theorem standardSubspace_mono (F : Type u) [DivisionRing F] (n : ℕ) {k l : ℕ} (hkl : k ≤ l) :
    standardSubspace F n k ≤ standardSubspace F n l := by
  refine Submodule.span_mono ?_
  rintro v ⟨i, hik, rfl⟩
  exact ⟨i, Nat.lt_of_lt_of_le hik hkl, rfl⟩

/-- A complete flag (chamber for `n ≥ 2`) in an `n`-dimensional space `V`: a strictly increasing
chain `flag : Fin (n - 1) → ProperSubspace F V` with `finrank F (flag j) = j + 1`
(`\label{def:stb-chambers-opposition}`). -/
@[ext]
structure CompleteFlag (F : Type u) [DivisionRing F] (V : Type v)
    [AddCommGroup V] [Module F V] (n : ℕ) where
  /-- Underlying chain of proper nonzero subspaces. -/
  flag : Fin (n - 1) → ProperSubspace F V
  /-- Strict inclusion along `Fin (n - 1)`. -/
  strictMono_flag : StrictMono flag
  /-- Exact dimension `j + 1` at step `j`. -/
  finrank_flag : ∀ j : Fin (n - 1), Module.finrank F (flag j).toSubmodule = j.val + 1

/-- A complete flag `C` in `Fin n → F` is opposite to the standard coordinate flag when
`U_{n - 1 - j} ∩ W_j = ⊥` for every `j : Fin (n - 1)` (`\label{def:stb-chambers-opposition}`). -/
def IsOppositeToStandard (F : Type u) [DivisionRing F] (n : ℕ)
    (C : CompleteFlag F (Fin n → F) n) : Prop :=
  ∀ j : Fin (n - 1), Disjoint (standardSubspace F n (n - 1 - j.val)) (C.flag j).toSubmodule

@[simp]
theorem isOppositeToStandard_iff {F : Type u} [DivisionRing F] {n : ℕ}
    {C : CompleteFlag F (Fin n → F) n} :
    IsOppositeToStandard F n C ↔
      ∀ j : Fin (n - 1),
        Disjoint (standardSubspace F n (n - 1 - j.val)) (C.flag j).toSubmodule :=
  Iff.rfl

/-- Type of chambers in `T_n(F)` opposite to the standard coordinate flag
(`\label{def:stb-chambers-opposition}`). -/
def OppositeChamber (F : Type u) [DivisionRing F] (n : ℕ) : Type u :=
  {C : CompleteFlag F (Fin n → F) n // IsOppositeToStandard F n C}

/-! ### 3. Unconditional projective-line witnesses in `ℚ^2` and `ProperFinset 2` -/

/-- Nonempty proper subset `{0} ⊂ Fin 2` (`\label{def:stb-chambers-opposition}`). -/
def properFinsetTwoZero : ProperFinset 2 :=
  ⟨{0}, Finset.singleton_nonempty 0, by decide⟩

/-- Nonempty proper subset `{1} ⊂ Fin 2` (`\label{def:stb-chambers-opposition}`). -/
def properFinsetTwoOne : ProperFinset 2 :=
  ⟨{1}, Finset.singleton_nonempty 1, by decide⟩

theorem properFinsetTwoZero_ne_one : properFinsetTwoZero ≠ properFinsetTwoOne := by
  decide

/-- First standard basis vector `(1, 0)` of `ℚ^2`. -/
def ratVecE0 : Fin 2 → ℚ :=
  Pi.single 0 (1 : ℚ)

/-- Second standard basis vector `(0, 1)` of `ℚ^2`. -/
def ratVecE1 : Fin 2 → ℚ :=
  Pi.single 1 (1 : ℚ)

/-- Diagonal vector `(1, 1)` of `ℚ^2`. -/
def ratVecDiag : Fin 2 → ℚ :=
  fun _ ↦ (1 : ℚ)

theorem ratVecE0_ne_zero : ratVecE0 ≠ 0 := by
  intro h
  have h0 : ratVecE0 0 = 0 := congrFun h 0
  simp [ratVecE0] at h0

theorem ratVecE1_ne_zero : ratVecE1 ≠ 0 := by
  intro h
  have h1 : ratVecE1 1 = 0 := congrFun h 1
  simp [ratVecE1] at h1

theorem ratVecDiag_ne_zero : ratVecDiag ≠ 0 := by
  intro h
  have h0 : ratVecDiag 0 = 0 := congrFun h 0
  simp [ratVecDiag] at h0

/-- Standard horizontal line `ℚ · e_0` in `ℚ^2` (`\label{prop:stb-rank-two-witnesses}`). -/
def ratStdLine2 : ProperSubspacePoset ℚ 2 :=
  ⟨Submodule.span ℚ {ratVecE0}, by
    constructor
    · intro hbot
      have hmem : ratVecE0 ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) :=
        hbot ▸ Submodule.mem_span_singleton_self ratVecE0
      exact ratVecE0_ne_zero ((Submodule.mem_bot ℚ).mp hmem)
    · intro htop
      have hmem : ratVecE1 ∈ (⊤ : Submodule ℚ (Fin 2 → ℚ)) := trivial
      rw [← htop, Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      have h1 : (c • ratVecE0) 1 = ratVecE1 1 := congrFun hc 1
      simp [ratVecE0, ratVecE1] at h1⟩

/-- Vertical coordinate line `ℚ · e_1` in `ℚ^2` (`\label{prop:stb-rank-two-witnesses}`). -/
def ratOppLine2 : ProperSubspacePoset ℚ 2 :=
  ⟨Submodule.span ℚ {ratVecE1}, by
    constructor
    · intro hbot
      have hmem : ratVecE1 ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) :=
        hbot ▸ Submodule.mem_span_singleton_self ratVecE1
      exact ratVecE1_ne_zero ((Submodule.mem_bot ℚ).mp hmem)
    · intro htop
      have hmem : ratVecE0 ∈ (⊤ : Submodule ℚ (Fin 2 → ℚ)) := trivial
      rw [← htop, Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      have h0 : (c • ratVecE1) 0 = ratVecE0 0 := congrFun hc 0
      simp [ratVecE0, ratVecE1] at h0⟩

/-- Diagonal line `ℚ · (e_0 + e_1)` in `ℚ^2` (`\label{prop:stb-rank-two-witnesses}`). -/
def ratDiagLine2 : ProperSubspacePoset ℚ 2 :=
  ⟨Submodule.span ℚ {ratVecDiag}, by
    constructor
    · intro hbot
      have hmem : ratVecDiag ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) :=
        hbot ▸ Submodule.mem_span_singleton_self ratVecDiag
      exact ratVecDiag_ne_zero ((Submodule.mem_bot ℚ).mp hmem)
    · intro htop
      have hmem : ratVecE0 ∈ (⊤ : Submodule ℚ (Fin 2 → ℚ)) := trivial
      rw [← htop, Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      have h0 : c = 1 := by
        simpa [ratVecDiag, ratVecE0] using congrFun hc 0
      have h1 : c = 0 := by
        simpa [ratVecDiag, ratVecE0] using congrFun hc 1
      exact one_ne_zero (h0.symm.trans h1)⟩

private lemma finrank_span_ratVec {v : Fin 2 → ℚ} (hv : v ≠ 0) :
    Module.finrank ℚ (Submodule.span ℚ {v}) = 1 := by
  apply le_antisymm
  · exact finrank_span_le_card ({v} : Set (Fin 2 → ℚ))
  · rw [Nat.succ_le_iff, Module.finrank_pos_iff]
    exact ⟨⟨v, Submodule.mem_span_singleton_self v⟩, 0, fun h ↦ hv (congrArg Subtype.val h)⟩

private lemma finrank_ratStdLine2 : Module.finrank ℚ ratStdLine2.1 = 1 :=
  finrank_span_ratVec ratVecE0_ne_zero

private lemma finrank_ratOppLine2 : Module.finrank ℚ ratOppLine2.1 = 1 :=
  finrank_span_ratVec ratVecE1_ne_zero

private lemma finrank_ratDiagLine2 : Module.finrank ℚ ratDiagLine2.1 = 1 :=
  finrank_span_ratVec ratVecDiag_ne_zero

/-- Standard complete flag `(ℚ · e_0)` in `ℚ^2` (`\label{prop:stb-rank-two-witnesses}`). -/
def ratStdChamber2 : CompleteFlag ℚ (Fin 2 → ℚ) 2 where
  flag := fun _ ↦ ratStdLine2
  strictMono_flag := fun _ _ hij ↦ absurd hij (by omega)
  finrank_flag := fun j ↦ by
    have hj : j.val = 0 := by omega
    rw [hj]
    exact finrank_ratStdLine2

/-- Opposite coordinate chamber `(ℚ · e_1)` in `ℚ^2` (`\label{prop:stb-rank-two-witnesses}`). -/
def ratOppChamber2 : CompleteFlag ℚ (Fin 2 → ℚ) 2 where
  flag := fun _ ↦ ratOppLine2
  strictMono_flag := fun _ _ hij ↦ absurd hij (by omega)
  finrank_flag := fun j ↦ by
    have hj : j.val = 0 := by omega
    rw [hj]
    exact finrank_ratOppLine2

/-- Diagonal opposite chamber `(ℚ · (e_0 + e_1))` in `ℚ^2`
(`\label{prop:stb-rank-two-witnesses}`). -/
def ratDiagChamber2 : CompleteFlag ℚ (Fin 2 → ℚ) 2 where
  flag := fun _ ↦ ratDiagLine2
  strictMono_flag := fun _ _ hij ↦ absurd hij (by omega)
  finrank_flag := fun j ↦ by
    have hj : j.val = 0 := by omega
    rw [hj]
    exact finrank_ratDiagLine2

private lemma standardSubspace_two_one :
    standardSubspace ℚ 2 1 = Submodule.span ℚ {ratVecE0} := by
  rw [standardSubspace]
  congr 1
  ext v
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    rfl
  · intro hv
    rw [Set.mem_singleton_iff] at hv
    exact ⟨0, by omega, hv⟩

/-- `ratOppChamber2` is opposite to the standard coordinate flag in `ℚ^2`
(`\label{prop:stb-rank-two-witnesses}`). -/
theorem isOppositeToStandard_ratOppChamber2 :
    IsOppositeToStandard ℚ 2 ratOppChamber2 := by
  intro j
  obtain rfl : j = ⟨0, by omega⟩ := Fin.ext (by omega)
  change Disjoint (standardSubspace ℚ 2 1) (Submodule.span ℚ {ratVecE1})
  rw [standardSubspace_two_one, Submodule.disjoint_def]
  intro x hx0 hx1
  rw [Submodule.mem_span_singleton] at hx0 hx1
  rcases hx0 with ⟨a, rfl⟩
  rcases hx1 with ⟨b, hb⟩
  have ha0 : a = 0 := by
    have h0 := congrFun hb 0
    simpa [ratVecE0, ratVecE1] using h0.symm
  rw [ha0, zero_smul]

/-- `ratDiagChamber2` is opposite to the standard coordinate flag in `ℚ^2`
(`\label{prop:stb-rank-two-witnesses}`). -/
theorem isOppositeToStandard_ratDiagChamber2 :
    IsOppositeToStandard ℚ 2 ratDiagChamber2 := by
  intro j
  obtain rfl : j = ⟨0, by omega⟩ := Fin.ext (by omega)
  change Disjoint (standardSubspace ℚ 2 1) (Submodule.span ℚ {ratVecDiag})
  rw [standardSubspace_two_one, Submodule.disjoint_def]
  intro x hx0 hxd
  rw [Submodule.mem_span_singleton] at hx0 hxd
  rcases hx0 with ⟨a, rfl⟩
  rcases hxd with ⟨b, hb⟩
  have hb0 : b = 0 := by
    simpa [ratVecDiag, ratVecE0] using congrFun hb 1
  rw [hb0, zero_smul] at hb
  exact hb.symm

/-- First bundled opposite chamber in `ℚ^2` (`\label{prop:stb-rank-two-witnesses}`). -/
def ratOppositeWitnessOne : OppositeChamber ℚ 2 :=
  ⟨ratOppChamber2, isOppositeToStandard_ratOppChamber2⟩

/-- Second distinct bundled opposite chamber in `ℚ^2` (`\label{prop:stb-rank-two-witnesses}`). -/
def ratOppositeWitnessTwo : OppositeChamber ℚ 2 :=
  ⟨ratDiagChamber2, isOppositeToStandard_ratDiagChamber2⟩

/-- Negative witness: `ratStdChamber2` is NOT opposite to the standard flag in `ℚ^2`
(`\label{prop:stb-rank-two-witnesses}`). -/
theorem not_isOppositeToStandard_ratStdChamber2 :
    ¬ IsOppositeToStandard ℚ 2 ratStdChamber2 := by
  intro hopp
  have hd : Disjoint (standardSubspace ℚ 2 1) (Submodule.span ℚ {ratVecE0}) :=
    hopp ⟨0, by omega⟩
  rw [standardSubspace_two_one, disjoint_self] at hd
  exact ratStdLine2.ne_bot hd

end NumberTheory.KTheory.SolomonTitsBuilding
