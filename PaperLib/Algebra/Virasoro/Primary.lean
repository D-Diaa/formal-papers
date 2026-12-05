module

public import PaperLib.Algebra.Vertex.Conformal
public import PaperLib.Algebra.Virasoro.Basic
public import PaperLib.Algebra.Virasoro.IntermediateSeries
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Data.PNat.Basic

import TauCeti.Algebra.Lie.Subalgebra.Character
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Character

/-!
# Primary Vectors, Descendants, and Level-One Singular Vectors for the Virasoro Algebra

Develops conformal weight vectors, quasi-primary vectors, primary (highest-weight) vectors, and
creation-mode descendant operators for arbitrary modules over `LieAlgebra.Virasoro K` (`K` any
commutative `ℚ`-algebra), proves the two-generator criterion (`L_1` and `L_2` suffice for
primarity) and Kac's level-one singular-vector theorem at conformal weight `h = 0` together with
its sharpness for `h • v ≠ 0`, bridges conformal vectors in formal vertex algebras to
`LieAlgebra.Virasoro` representations, and constructs Virasoro Verma modules `M(c₀, h₀)` as
non-degenerate witnesses. All results hold under standard Lean axioms.

## Main declarations

* `LieAlgebra.Virasoro.lie_L_of_add_ne_zero`, `LieAlgebra.Virasoro.lie_L_neg`,
  `LieAlgebra.Virasoro.lie_L_zero_L`, `LieAlgebra.Virasoro.lie_L_c`,
  `LieAlgebra.Virasoro.lie_c_L`: physics-generator commutation identities.
* `LieAlgebra.Virasoro.HasWeight`, `LieAlgebra.Virasoro.IsQuasiPrimary`,
  `LieAlgebra.Virasoro.IsPrimary`, `LieAlgebra.Virasoro.weightSubmodule`,
  `LieAlgebra.Virasoro.quasiPrimarySubmodule`, `LieAlgebra.Virasoro.primarySubmodule`: conformal
  weight, quasi-primary, and primary vectors and their `K`-submodules.
* `LieAlgebra.Virasoro.isPrimary_iff_one_two`,
  `LieAlgebra.Virasoro.isPrimary_iff_posSubalgebra`: reduction of primarity to `L_1` and `L_2`
  and equivalence with annihilation by `posSubalgebra K`.
* `LieAlgebra.Virasoro.descendant`, `LieAlgebra.Virasoro.HasWeight.lie_L`,
  `LieAlgebra.Virasoro.HasWeight.descendant`: creation-mode descendant operators
  `L_{-m₁} ⋯ L_{-mᵣ}` and conformal weight shift.
* `LieAlgebra.Virasoro.lie_L_lie_L_neg_one`, `LieAlgebra.Virasoro.IsPrimary.lie_L_one_neg_one`,
  `LieAlgebra.Virasoro.IsPrimary.lie_L_ge_two_neg_one`,
  `LieAlgebra.Virasoro.IsPrimary.lie_L_neg_one_of_zero`,
  `LieAlgebra.Virasoro.IsPrimary.descendant_singleton_one_of_zero`,
  `LieAlgebra.Virasoro.IsPrimary.not_isPrimary_lie_L_neg_one`,
  `LieAlgebra.Virasoro.IsPrimary.not_isPrimary_lie_L_neg_one_of_ne_zero`: Kac level-one singular
  vector theorem at weight `h = 0` and sharpness.
* `LieAlgebra.Virasoro.conformalAction`, `LieAlgebra.Virasoro.conformalAction_lie`,
  `LieAlgebra.Virasoro.ConformalVertexModule`,
  `LieAlgebra.Virasoro.isPrimary_translation_of_zero`,
  `LieAlgebra.Virasoro.isPrimary_intermediateSeries_v_zero`,
  `LieAlgebra.Virasoro.borelLinearForm`, `LieAlgebra.Virasoro.vermaIdeal`,
  `LieAlgebra.Virasoro.VermaModule`, `LieAlgebra.Virasoro.vermaVacuum`: conformal vertex algebra
  bridge, intermediate-series witness, and Virasoro Verma module witnesses.
-/

public section

namespace LieAlgebra.Virasoro

/-! ### 1. Physics-Generator Identities, Conformal Weight, and Primary Vectors -/

section ModeRelations
variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- Commutation relation of Virasoro generators `L_m` and `L_n` when `m + n ≠ 0`. -/
theorem lie_L_of_add_ne_zero {m n : ℤ} (h : m + n ≠ 0) :
    ⁅L K m, L K n⁆ = (m - n) • L K (m + n) := by simp [lie_L, h]

/-- Commutation relation of opposite Virasoro generators `L_m` and `L_{-m}`. -/
@[grind =] theorem lie_L_neg (m : ℤ) :
    ⁅L K m, L K (-m)⁆ = (2 * m) • L K 0 + algebraMap ℚ K (centralCoeff m) • c K := by
  rw [lie_L]; simp only [add_neg_cancel, ↓reduceIte]; congr 2; ring

/-- `L_0` acts adjointly on `L_n` with eigenvalue `-n`: `⁅L K 0, L K n⁆ = -(n • L K n)`. -/
@[grind =] theorem lie_L_zero_L (n : ℤ) : ⁅L K 0, L K n⁆ = -(n • L K n) := by simp [lie_L]

/-- Every generator `L_n` commutes on the left with the central element `c K`. -/
@[grind =] theorem lie_L_c (n : ℤ) : ⁅L K n, c K⁆ = 0 := lie_c_right (L K n)

/-- Every generator `L_n` commutes on the right with the central element `c K`. -/
@[grind =] theorem lie_c_L (n : ℤ) : ⁅c K, L K n⁆ = 0 := lie_c_left (L K n)
end ModeRelations

section PrimaryDefs

private lemma inv_rat_smul_int_smul {K M : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup M]
    [Module K M] {a : ℤ} (ha : a ≠ 0) (v : M) :
    algebraMap ℚ K ((a : ℚ)⁻¹) • (a • v) = v := by
  rw [← Int.cast_smul_eq_zsmul K a v, smul_smul, ← map_intCast (algebraMap ℚ K) a, ← map_mul,
    inv_mul_cancel₀ (Int.cast_ne_zero.mpr ha), map_one, one_smul]

/-- A vector `v` in a `LieAlgebra.Virasoro K`-module `M` has conformal weight `h ∈ K` if
`⁅L K 0, v⁆ = h • v`. -/
def HasWeight (K : Type*) [CommRing K] [Algebra ℚ K] {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (Virasoro K) M] (h : K) (v : M) : Prop := ⁅L K 0, v⁆ = h • v

/-- Definitional formula for `LieAlgebra.Virasoro.HasWeight`. -/
theorem hasWeight_def (K : Type*) [CommRing K] [Algebra ℚ K] {M : Type*} [AddCommGroup M]
    [Module K M] [LieRingModule (Virasoro K) M] (h : K) (v : M) :
    HasWeight K h v = (⁅L K 0, v⁆ = h • v) := by rfl

@[simp, grind =] theorem hasWeight_iff {K : Type*} [CommRing K] [Algebra ℚ K] {M : Type*}
    [AddCommGroup M] [Module K M] [LieRingModule (Virasoro K) M] {h : K} {v : M} :
    HasWeight K h v ↔ ⁅L K 0, v⁆ = h • v := by rfl

/-- A vector `v` in a `LieAlgebra.Virasoro K`-module `M` is quasi-primary of conformal weight
`h ∈ K` if `HasWeight K h v` and `⁅L K 1, v⁆ = 0`. -/
def IsQuasiPrimary (K : Type*) [CommRing K] [Algebra ℚ K] {M : Type*} [AddCommGroup M]
    [Module K M] [LieRingModule (Virasoro K) M] (h : K) (v : M) : Prop :=
  HasWeight K h v ∧ ⁅L K 1, v⁆ = 0

/-- Definitional formula for `LieAlgebra.Virasoro.IsQuasiPrimary`. -/
theorem isQuasiPrimary_def (K : Type*) [CommRing K] [Algebra ℚ K] {M : Type*} [AddCommGroup M]
    [Module K M] [LieRingModule (Virasoro K) M] (h : K) (v : M) :
    IsQuasiPrimary K h v = (HasWeight K h v ∧ ⁅L K 1, v⁆ = 0) := by rfl

@[simp, grind =] theorem isQuasiPrimary_iff {K : Type*} [CommRing K] [Algebra ℚ K] {M : Type*}
    [AddCommGroup M] [Module K M] [LieRingModule (Virasoro K) M] {h : K} {v : M} :
    IsQuasiPrimary K h v ↔ ⁅L K 0, v⁆ = h • v ∧ ⁅L K 1, v⁆ = 0 := by rfl

/-- A vector `v` in a `LieAlgebra.Virasoro K`-module `M` is primary (a Virasoro highest-weight
vector) of conformal weight `h ∈ K` if `HasWeight K h v` and `⁅L K n, v⁆ = 0` for all `n ≥ 1`. -/
def IsPrimary (K : Type*) [CommRing K] [Algebra ℚ K] {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (Virasoro K) M] (h : K) (v : M) : Prop :=
  HasWeight K h v ∧ ∀ n : ℤ, 1 ≤ n → ⁅L K n, v⁆ = 0

/-- Definitional formula for `LieAlgebra.Virasoro.IsPrimary`. -/
theorem isPrimary_def (K : Type*) [CommRing K] [Algebra ℚ K] {M : Type*} [AddCommGroup M]
    [Module K M] [LieRingModule (Virasoro K) M] (h : K) (v : M) :
    IsPrimary K h v = (HasWeight K h v ∧ ∀ n : ℤ, 1 ≤ n → ⁅L K n, v⁆ = 0) := by rfl

@[simp, grind =] theorem isPrimary_iff {K : Type*} [CommRing K] [Algebra ℚ K] {M : Type*}
    [AddCommGroup M] [Module K M] [LieRingModule (Virasoro K) M] {h : K} {v : M} :
    IsPrimary K h v ↔ ⁅L K 0, v⁆ = h • v ∧ ∀ n : ℤ, 1 ≤ n → ⁅L K n, v⁆ = 0 := by rfl

section RingModuleProps
variable {K : Type*} [CommRing K] [Algebra ℚ K] {M : Type*} [AddCommGroup M] [Module K M]
  [LieRingModule (Virasoro K) M]

/-- Every quasi-primary vector of weight `h` has conformal weight `h`. -/
theorem IsQuasiPrimary.hasWeight {h : K} {v : M} (hv : IsQuasiPrimary K h v) :
    HasWeight K h v := hv.1

/-- Every quasi-primary vector is annihilated by `L_1`. -/
theorem IsQuasiPrimary.lie_L_one {h : K} {v : M} (hv : IsQuasiPrimary K h v) :
    ⁅L K 1, v⁆ = 0 := hv.2

/-- Every primary vector of weight `h` has conformal weight `h`. -/
theorem IsPrimary.hasWeight {h : K} {v : M} (hv : IsPrimary K h v) : HasWeight K h v := hv.1

/-- Every primary vector of weight `h` is quasi-primary of weight `h`. -/
theorem IsPrimary.isQuasiPrimary {h : K} {v : M} (hv : IsPrimary K h v) :
    IsQuasiPrimary K h v := ⟨hv.1, hv.2 1 le_rfl⟩

/-- Every primary vector is annihilated by `L_n` for all `n ≥ 1`. -/
theorem IsPrimary.lie_L_eq_zero_of_one_le {h : K} {v : M} (hv : IsPrimary K h v) {n : ℤ}
    (hn : 1 ≤ n) : ⁅L K n, v⁆ = 0 := hv.2 n hn

/-- Two-mode generation criterion for primarity: since `L_1` and `L_2` generate all positive
Virasoro modes over a `ℚ`-algebra `K`, a vector `v` is primary of weight `h` if and only if
`HasWeight K h v`, `⁅L K 1, v⁆ = 0`, and `⁅L K 2, v⁆ = 0`. -/
theorem isPrimary_iff_one_two (h : K) (v : M) :
    IsPrimary K h v ↔ HasWeight K h v ∧ ⁅L K 1, v⁆ = 0 ∧ ⁅L K 2, v⁆ = 0 := by
  refine ⟨fun hv ↦ ⟨hv.1, hv.2 1 le_rfl, hv.2 2 (by omega)⟩, fun ⟨hw, h1, h2⟩ ↦ ⟨hw, ?_⟩⟩
  have hall : ∀ k : ℕ, ⁅L K ((k : ℤ) + 1), v⁆ = 0 := by
    intro k; induction k with
    | zero => simpa using h1
    | succ k ih =>
      cases k with
      | zero => simpa using h2
      | succ m =>
        set r : ℤ := (m : ℤ) + 2
        have hadd : 1 + r ≠ 0 := by omega
        have hsub : 1 - r ≠ 0 := by omega
        have ih' : ⁅L K r, v⁆ = 0 := by simpa [r, add_assoc] using ih
        have hcomm : (1 - r : ℤ) • ⁅L K (1 + r), v⁆ = 0 := by
          have hleib := leibniz_lie (L K 1) (L K r) v
          rw [ih', h1, lie_zero, lie_zero, add_zero, lie_L_of_add_ne_zero K hadd,
            zsmul_lie] at hleib
          exact hleib.symm
        have hzero : ⁅L K (1 + r), v⁆ = 0 := by
          rw [← inv_rat_smul_int_smul (K := K) hsub ⁅L K (1 + r), v⁆, hcomm, smul_zero]
        simpa [r, add_comm, add_left_comm, add_assoc] using hzero
  intro n hn; rw [show n = ((n - 1).toNat : ℤ) + 1 by omega]; exact hall (n - 1).toNat

/-- Homomorphisms of Virasoro modules preserve conformal weight `h`. -/
theorem HasWeight.map {N : Type*} [AddCommGroup N] [Module K N] [LieRingModule (Virasoro K) N]
    {h : K} {v : M} (hv : HasWeight K h v) (f : M →ₗ⁅K,Virasoro K⁆ N) :
    HasWeight K h (f v) := by rw [hasWeight_iff, ← f.map_lie, hv, map_smul]

/-- Homomorphisms of Virasoro modules preserve quasi-primary vectors of weight `h`. -/
theorem IsQuasiPrimary.map {N : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (Virasoro K) N] {h : K} {v : M} (hv : IsQuasiPrimary K h v)
    (f : M →ₗ⁅K,Virasoro K⁆ N) : IsQuasiPrimary K h (f v) :=
  ⟨hv.1.map f, by rw [← f.map_lie, hv.2, map_zero]⟩

/-- Homomorphisms of Virasoro modules preserve primary vectors of weight `h`. -/
theorem IsPrimary.map {N : Type*} [AddCommGroup N] [Module K N] [LieRingModule (Virasoro K) N]
    {h : K} {v : M} (hv : IsPrimary K h v) (f : M →ₗ⁅K,Virasoro K⁆ N) :
    IsPrimary K h (f v) := ⟨hv.1.map f, fun n hn ↦ by rw [← f.map_lie, hv.2 n hn, map_zero]⟩
end RingModuleProps

section Submodules
variable (K : Type*) [CommRing K] [Algebra ℚ K] (M : Type*) [AddCommGroup M] [Module K M]
  [LieRingModule (Virasoro K) M] [LieModule K (Virasoro K) M]

/-- The `K`-submodule `{v ∈ M | HasWeight K h v}` of vectors of conformal weight `h`. -/
def weightSubmodule (h : K) : Submodule K M where
  carrier := {v : M | HasWeight K h v}
  zero_mem' := by simp [HasWeight]
  add_mem' {u v} hu hv := by change ⁅L K 0, u + v⁆ = h • (u + v); rw [lie_add, hu, hv, smul_add]
  smul_mem' r {v} hv := by change ⁅L K 0, r • v⁆ = h • (r • v); rw [lie_smul, hv, smul_comm]

/-- Definitional carrier of `LieAlgebra.Virasoro.weightSubmodule`. -/
theorem weightSubmodule_def (h : K) :
    (weightSubmodule K M h : Set M) = {v : M | HasWeight K h v} := by rfl

/-- The `K`-submodule `{v ∈ M | IsQuasiPrimary K h v}` of quasi-primary vectors of weight `h`. -/
def quasiPrimarySubmodule (h : K) : Submodule K M where
  carrier := {v : M | IsQuasiPrimary K h v}
  zero_mem' := by simp [IsQuasiPrimary]
  add_mem' {u v} hu hv :=
    ⟨(weightSubmodule K M h).add_mem hu.1 hv.1, by rw [lie_add, hu.2, hv.2, add_zero]⟩
  smul_mem' r {v} hv :=
    ⟨(weightSubmodule K M h).smul_mem r hv.1, by rw [lie_smul, hv.2, smul_zero]⟩

/-- Definitional carrier of `LieAlgebra.Virasoro.quasiPrimarySubmodule`. -/
theorem quasiPrimarySubmodule_def (h : K) :
    (quasiPrimarySubmodule K M h : Set M) = {v : M | IsQuasiPrimary K h v} := by rfl

/-- The `K`-submodule `{v ∈ M | IsPrimary K h v}` of primary vectors of weight `h`. -/
def primarySubmodule (h : K) : Submodule K M where
  carrier := {v : M | IsPrimary K h v}
  zero_mem' := by simp [IsPrimary]
  add_mem' {u v} hu hv :=
    ⟨(weightSubmodule K M h).add_mem hu.1 hv.1,
      fun n hn ↦ by rw [lie_add, hu.2 n hn, hv.2 n hn, add_zero]⟩
  smul_mem' r {v} hv :=
    ⟨(weightSubmodule K M h).smul_mem r hv.1,
      fun n hn ↦ by rw [lie_smul, hv.2 n hn, smul_zero]⟩

/-- Definitional carrier of `LieAlgebra.Virasoro.primarySubmodule`. -/
theorem primarySubmodule_def (h : K) :
    (primarySubmodule K M h : Set M) = {v : M | IsPrimary K h v} := by rfl

variable {K M}

@[simp, grind =] theorem mem_weightSubmodule_iff {h : K} {v : M} :
    v ∈ weightSubmodule K M h ↔ HasWeight K h v := by rfl

@[simp, grind =] theorem mem_quasiPrimarySubmodule_iff {h : K} {v : M} :
    v ∈ quasiPrimarySubmodule K M h ↔ IsQuasiPrimary K h v := by rfl

@[simp, grind =] theorem mem_primarySubmodule_iff {h : K} {v : M} :
    v ∈ primarySubmodule K M h ↔ IsPrimary K h v := by rfl

variable (K M) in
/-- `weightSubmodule K M h` coincides with the `h`-eigenspace of the endomorphism `L_0`. -/
theorem weightSubmodule_eq_eigenspace (h : K) :
    weightSubmodule K M h = (LieModule.toEnd K (Virasoro K) M (L K 0)).eigenspace h := by
  ext v; rw [mem_weightSubmodule_iff, hasWeight_iff, Module.End.mem_eigenspace_iff,
    LieModule.toEnd_apply_apply]

variable (K M) in
/-- Inclusion of `primarySubmodule` into `quasiPrimarySubmodule`. -/
theorem primarySubmodule_le_quasiPrimarySubmodule (h : K) :
    primarySubmodule K M h ≤ quasiPrimarySubmodule K M h := fun _ hv ↦ hv.isQuasiPrimary

variable (K M) in
/-- Inclusion of `quasiPrimarySubmodule` into `weightSubmodule`. -/
theorem quasiPrimarySubmodule_le_weightSubmodule (h : K) :
    quasiPrimarySubmodule K M h ≤ weightSubmodule K M h := fun _ hv ↦ hv.hasWeight

/-- Characterization of primary vectors via annihilation by `posSubalgebra K`. -/
theorem isPrimary_iff_posSubalgebra (h : K) (v : M) :
    IsPrimary K h v ↔ HasWeight K h v ∧ ∀ x ∈ posSubalgebra K, ⁅x, v⁆ = 0 := by
  refine ⟨fun hv ↦ ⟨hv.1, fun x hx ↦ ?_⟩, fun ⟨hw, hpos⟩ ↦ ⟨hw, fun n hn ↦ ?_⟩⟩
  · obtain ⟨hx_mode, hx_cent⟩ := mem_posSubalgebra.mp hx
    rw [eq_sum_d_add_smul_c x, hx_cent, zero_smul, add_zero, Finsupp.sum, sum_lie]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_pos : 1 ≤ n := by
      by_contra hle; exact (Finsupp.mem_support_iff.mp hn) (hx_mode n (by omega))
    rw [smul_lie, ← neg_L, neg_lie, hv.2 n hn_pos, neg_zero, smul_zero]
  · rw [L_def, neg_lie, hpos (d K n) (d_mem_posSubalgebra K (by omega)), neg_zero]
end Submodules
end PrimaryDefs

/-! ### 2. Creation-Mode Descendant Operators and Weight Shift -/

section Descendants
variable (K : Type*) [CommRing K] [Algebra ℚ K] (M : Type*) [AddCommGroup M] [Module K M]
  [LieRingModule (Virasoro K) M] [LieModule K (Virasoro K) M]

/-- For a list `μ = [m₁, …, mᵣ]` of positive integers (`ℕ+`), the creation-mode descendant
operator `L_{-m₁} ⋯ L_{-mᵣ} : M →ₗ[K] M` on a `LieAlgebra.Virasoro K`-module `M`. -/
noncomputable def descendant (μ : List ℕ+) : M →ₗ[K] M :=
  match μ with
  | [] => LinearMap.id
  | m :: μ => LieModule.toEnd K (Virasoro K) M (L K (-(m : ℤ))) ∘ₗ descendant μ

/-- The empty-word descendant operator is the identity `K`-linear map. -/
theorem descendant_nil : descendant K M [] = LinearMap.id := by rfl

/-- Recursive step for `LieAlgebra.Virasoro.descendant` on `m :: μ`. -/
theorem descendant_cons (m : ℕ+) (μ : List ℕ+) :
    descendant K M (m :: μ) =
      LieModule.toEnd K (Virasoro K) M (L K (-(m : ℤ))) ∘ₗ descendant K M μ := by rfl

@[simp, grind =] theorem descendant_nil_apply (v : M) : descendant K M [] v = v := by rfl

@[simp, grind =] theorem descendant_cons_apply (m : ℕ+) (μ : List ℕ+) (v : M) :
    descendant K M (m :: μ) v = ⁅L K (-(m : ℤ)), descendant K M μ v⁆ := by rfl

/-- Applying a singleton descendant `[m]` acts by `L_{-m}`. -/
theorem descendant_singleton_apply (m : ℕ+) (v : M) :
    descendant K M [m] v = ⁅L K (-(m : ℤ)), v⁆ := by simp

/-- Concatenation of mode lists corresponds to composition of descendant operators. -/
theorem descendant_append (μ₁ μ₂ : List ℕ+) :
    descendant K M (μ₁ ++ μ₂) = descendant K M μ₁ ∘ₗ descendant K M μ₂ := by
  induction μ₁ with
  | nil => ext v; simp
  | cons m μ₁ ih => ext v; simp [ih]

/-- Evaluation of `descendant` on a concatenated list `μ₁ ++ μ₂`. -/
theorem descendant_append_apply (μ₁ μ₂ : List ℕ+) (v : M) :
    descendant K M (μ₁ ++ μ₂) v = descendant K M μ₁ (descendant K M μ₂ v) := by
  rw [descendant_append, LinearMap.comp_apply]

variable {K M}

/-- Virasoro module homomorphisms intertwine every descendant operator `descendant K M μ`. -/
theorem map_descendant {N : Type*} [AddCommGroup N] [Module K N] [LieRingModule (Virasoro K) N]
    [LieModule K (Virasoro K) N] (f : M →ₗ⁅K,Virasoro K⁆ N) (μ : List ℕ+) (v : M) :
    f (descendant K M μ v) = descendant K N μ (f v) := by
  induction μ with
  | nil => simp
  | cons m μ ih => simp [f.map_lie, ih]

/-- Acting by `L_n` shifts conformal weight from `h` to `h - n`. -/
theorem HasWeight.lie_L {h : K} {v : M} (hv : HasWeight K h v) (n : ℤ) :
    HasWeight K (h - n) ⁅L K n, v⁆ := by
  rw [hasWeight_iff, leibniz_lie, lie_L_zero_L, neg_lie, zsmul_lie, ← Int.cast_smul_eq_zsmul K,
    hv, lie_smul, sub_smul, neg_add_eq_sub]

/-- Applying `descendant K M μ` to a vector of conformal weight `h` produces a vector of
conformal weight `h + ∑ m ∈ μ, m`. -/
theorem HasWeight.descendant {h : K} {v : M} (hv : HasWeight K h v) (μ : List ℕ+) :
    HasWeight K (h + (((μ.map PNat.val).sum : ℕ) : K)) (descendant K M μ v) := by
  induction μ with
  | nil => simpa using hv
  | cons m μ ih =>
    rw [descendant_cons_apply]
    convert ih.lie_L (-(m : ℤ)) using 1
    simp only [List.map_cons, List.sum_cons]; push_cast; ring

end Descendants

/-! ### 3. Kac Level-One Singular-Vector Theorem at Weight Zero and Sharpness -/

section SingularVectorWeightZero

/-- Commutator identity for `L_n` (`n ∈ ℤ`) with `L_{-1}` on any Virasoro module: because
`n + (-1) = 0` holds only at `n = 1` where `centralCoeff 1 = 0`, the central term vanishes
identically for every central charge and every `n ∈ ℤ`. -/
theorem lie_L_lie_L_neg_one {K M : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup M]
    [LieRingModule (Virasoro K) M] (n : ℤ) (v : M) :
    ⁅L K n, ⁅L K (-1), v⁆⁆ = (n + 1 : ℤ) • ⁅L K (n - 1), v⁆ + ⁅L K (-1), ⁅L K n, v⁆⁆ := by
  have hbr : ⁅L K n, L K (-1)⁆ = (n + 1 : ℤ) • L K (n - 1) := by
    rw [lie_L]
    have hc0 : (if n + -1 = 0 then algebraMap ℚ K (centralCoeff n) • c K else 0) = 0 := by
      by_cases hn1 : n = 1
      · subst hn1; simp
      · simp [show n + -1 ≠ 0 by omega]
    rw [hc0, add_zero, sub_neg_eq_add, show n + -1 = n - 1 by omega]
  rw [leibniz_lie, hbr, zsmul_lie]

variable {K : Type*} [CommRing K] [Algebra ℚ K] {M : Type*} [AddCommGroup M] [Module K M]
  [LieRingModule (Virasoro K) M]

/-- For a primary vector `v` of conformal weight `h`, `⁅L K 1, ⁅L K (-1), v⁆⁆ = (2 * h) • v`
independently of the central charge action. -/
theorem IsPrimary.lie_L_one_neg_one {h : K} {v : M} (hv : IsPrimary K h v) :
    ⁅L K 1, ⁅L K (-1), v⁆⁆ = (2 * h) • v := by
  rw [lie_L_lie_L_neg_one, sub_self, hv.lie_L_eq_zero_of_one_le le_rfl, lie_zero, add_zero,
    hv.hasWeight, show (1 + 1 : ℤ) = 2 by omega, ← Int.cast_smul_eq_zsmul K, Int.cast_ofNat,
    smul_smul]

/-- For any primary vector `v` and every integer `n ≥ 2`, `⁅L K n, ⁅L K (-1), v⁆⁆ = 0`. -/
theorem IsPrimary.lie_L_ge_two_neg_one {h : K} {v : M} (hv : IsPrimary K h v) {n : ℤ}
    (hn : 2 ≤ n) : ⁅L K n, ⁅L K (-1), v⁆⁆ = 0 := by
  rw [lie_L_lie_L_neg_one, hv.lie_L_eq_zero_of_one_le (by omega),
    hv.lie_L_eq_zero_of_one_le (by omega), smul_zero, lie_zero, add_zero]

/-- **Kac level-one singular-vector theorem at conformal weight zero**: if `v` is primary of
conformal weight `0`, then `⁅L K (-1), v⁆` is primary of conformal weight `1` regardless of how
the central element `c K` acts on `M`. -/
theorem IsPrimary.lie_L_neg_one_of_zero {v : M} (hv : IsPrimary K 0 v) :
    IsPrimary K 1 ⁅L K (-1), v⁆ := by
  rw [isPrimary_iff_one_two]
  refine ⟨?_, ?_, hv.lie_L_ge_two_neg_one (by omega)⟩
  · rw [hasWeight_iff, lie_L_lie_L_neg_one, zero_add, zero_sub, hv.hasWeight, zero_smul,
      lie_zero, add_zero, one_smul, one_smul]
  · rw [hv.lie_L_one_neg_one, mul_zero, zero_smul]

/-- Descendant form of `IsPrimary.lie_L_neg_one_of_zero`: for a weight-zero primary vector `v`,
`descendant K M [1] v` is primary of conformal weight `1`. -/
theorem IsPrimary.descendant_singleton_one_of_zero [LieModule K (Virasoro K) M] {v : M}
    (hv : IsPrimary K 0 v) : IsPrimary K 1 (descendant K M [1] v) := by
  simpa [descendant_singleton_apply] using hv.lie_L_neg_one_of_zero

/-- **Sharpness of the weight-zero hypothesis**: if `v` is primary of weight `h` and `h • v ≠ 0`,
then `⁅L K (-1), v⁆` is not primary of any conformal weight `h' ∈ K`. -/
theorem IsPrimary.not_isPrimary_lie_L_neg_one {h : K} {v : M} (hv : IsPrimary K h v)
    (hhv : h • v ≠ 0) (h' : K) : ¬ IsPrimary K h' ⁅L K (-1), v⁆ := by
  intro hp
  have hzero : (2 * h) • v = 0 := by
    rw [← hv.lie_L_one_neg_one]; exact hp.lie_L_eq_zero_of_one_le le_rfl
  apply hhv
  calc
    h • v = (algebraMap ℚ K (2⁻¹ : ℚ) * (2 : K)) • (h • v) := by
      rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul,
        inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), map_one, one_smul]
    _ = algebraMap ℚ K (2⁻¹ : ℚ) • ((2 * h) • v) := by rw [mul_smul, mul_smul]
    _ = 0 := by rw [hzero, smul_zero]

/-- Field specialization of `IsPrimary.not_isPrimary_lie_L_neg_one`: over a characteristic-zero
field, if `v ≠ 0` is primary of nonzero weight `h ≠ 0`, then `⁅L F (-1), v⁆` is not primary of
any weight `h'`. -/
theorem IsPrimary.not_isPrimary_lie_L_neg_one_of_ne_zero {F : Type*} [Field F] [CharZero F]
    {N : Type*} [AddCommGroup N] [Module F N] [LieRingModule (Virasoro F) N] {h : F} {v : N}
    (hv : IsPrimary F h v) (hh : h ≠ 0) (hv0 : v ≠ 0) (h' : F) :
    ¬ IsPrimary F h' ⁅L F (-1), v⁆ :=
  hv.not_isPrimary_lie_L_neg_one (smul_ne_zero hh hv0) h'

end SingularVectorWeightZero

/-! ### 4. Conformal Vertex Algebra Bridge and Non-Vacuity / Sharpness Witnesses -/

section ConformalVertexBridge

section LinearAction

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Canonical `K`-linear map `Virasoro K →ₗ[K] Module.End K V` associated to a state `ω ∈ V` and
scalar `c₀ ∈ K` in a formal vertex algebra `A`, sending `L_n ↦ A.virasoroMode ω n` and
`c K ↦ c₀ • 1`. -/
noncomputable def conformalAction (A : TauCeti.FormalVertexAxioms K V) (ω : V) (c₀ : K) :
    Virasoro K →ₗ[K] Module.End K V :=
  ((Finsupp.lsum K fun n : ℤ ↦ LinearMap.toSpanSingleton K (Module.End K V) (-A.virasoroMode ω n))
      |>.coprod (LinearMap.toSpanSingleton K (Module.End K V) (c₀ • (1 : Module.End K V)))) ∘ₗ
    (ofFinsuppLinearEquiv K).symm.toLinearMap

@[simp, grind =] theorem conformalAction_d (A : TauCeti.FormalVertexAxioms K V) (ω : V) (c₀ : K)
    (n : ℤ) : conformalAction A ω c₀ (d K n) = -A.virasoroMode ω n := by
  simp [conformalAction, d_def]

@[simp, grind =] theorem conformalAction_L (A : TauCeti.FormalVertexAxioms K V) (ω : V) (c₀ : K)
    (n : ℤ) : conformalAction A ω c₀ (L K n) = A.virasoroMode ω n := by
  rw [L_def, map_neg, conformalAction_d, neg_neg]

@[simp, grind =] theorem conformalAction_c (A : TauCeti.FormalVertexAxioms K V) (ω : V) (c₀ : K) :
    conformalAction A ω c₀ (c K) = c₀ • (1 : Module.End K V) := by
  simp [conformalAction, c_def]

end LinearAction

variable {K V : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup V] [Module K V]

/-- When `ω` is a conformal vector of central charge `c₀` in `A`, `conformalAction A ω c₀`
preserves Lie brackets (`Virasoro K` commutator to endomorphism commutator). -/
theorem conformalAction_lie {A : TauCeti.FormalVertexAxioms K V} {ω : V} {c₀ : K}
    (hω : A.IsConformalVector ω c₀) (x y : Virasoro K) :
    conformalAction A ω c₀ ⁅x, y⁆ = ⁅conformalAction A ω c₀ x, conformalAction A ω c₀ y⁆ := by
  set φ := conformalAction A ω c₀
  have hc_comm : ∀ f : Module.End K V, ⁅c₀ • (1 : Module.End K V), f⁆ = 0 := fun f ↦ by
    rw [Ring.lie_def, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one, sub_self]
  let lhsR : Virasoro K →ₗ[K] Module.End K V :=
    { toFun := fun u ↦ φ ⁅u, y⁆, map_add' := fun _ _ ↦ by rw [add_lie, map_add]
      map_smul' := fun r u ↦ by
        rw [← lie_skew, LieAlgebra.lie_smul, ← smul_neg, lie_skew, map_smul]; rfl }
  let rhsR : Virasoro K →ₗ[K] Module.End K V :=
    ((LinearMap.mul K (Module.End K V)).flip (φ y) - LinearMap.mul K (Module.End K V) (φ y)) ∘ₗ φ
  suffices lhsR = rhsR from LinearMap.congr_fun this x
  refine linearMap_ext_d_c (fun m ↦ ?_) (by
    change φ ⁅c K, y⁆ = ⁅φ (c K), φ y⁆; rw [lie_c_left, map_zero, conformalAction_c, hc_comm])
  let lhsL : Virasoro K →ₗ[K] Module.End K V := φ ∘ₗ LieAlgebra.ad K (Virasoro K) (d K m)
  let rhsL : Virasoro K →ₗ[K] Module.End K V :=
    (LinearMap.mul K (Module.End K V) (φ (d K m)) -
      (LinearMap.mul K (Module.End K V)).flip (φ (d K m))) ∘ₗ φ
  suffices lhsL = rhsL from LinearMap.congr_fun this y
  refine linearMap_ext_d_c (fun n ↦ ?_) (by
    change φ ⁅d K m, c K⁆ = ⁅φ (d K m), φ (c K)⁆
    rw [lie_c_right, map_zero, conformalAction_c, Ring.lie_def, Algebra.mul_smul_comm, mul_one,
      Algebra.smul_mul_assoc, one_mul, sub_self])
  change φ ⁅d K m, d K n⁆ = ⁅φ (d K m), φ (d K n)⁆
  rw [conformalAction_d, conformalAction_d, Ring.lie_def, neg_mul_neg, neg_mul_neg,
    ← Ring.lie_def, hω.lie_virasoroMode m n, lie_d, map_add, map_zsmul, conformalAction_d]
  congr 1
  · rw [smul_neg, ← neg_smul, neg_sub]
  · by_cases hmn : m + n = 0
    · simp only [hmn, ↓reduceIte, map_smul, centralCoeff_def]
      rw [show φ (c K) = c₀ • (1 : Module.End K V) from conformalAction_c A ω c₀, smul_smul]
      push_cast; rfl
    · simp [hmn]

/-- Type wrapper equipping the state space `V` of a formal vertex algebra `A` with the
`LieAlgebra.Virasoro K`-module structure induced by `hω : A.IsConformalVector ω c₀`. -/
@[ext]
structure ConformalVertexModule {A : TauCeti.FormalVertexAxioms K V} {ω : V} {c₀ : K}
    (hω : A.IsConformalVector ω c₀) where
  /-- Underlying state in `V`. -/
  toVertex : V

namespace ConformalVertexModule
variable {A : TauCeti.FormalVertexAxioms K V} {ω : V} {c₀ : K} {hω : A.IsConformalVector ω c₀}

/-- Additive commutative group structure on `ConformalVertexModule hω`. -/
instance instAddCommGroup : AddCommGroup (ConformalVertexModule hω) where
  zero := ⟨0⟩; add x y := ⟨x.1 + y.1⟩; neg x := ⟨-x.1⟩; sub x y := ⟨x.1 - y.1⟩
  nsmul n x := ⟨n • x.1⟩; zsmul z x := ⟨z • x.1⟩
  add_assoc _ _ _ := ConformalVertexModule.ext (add_assoc _ _ _)
  zero_add _ := ConformalVertexModule.ext (zero_add _)
  add_zero _ := ConformalVertexModule.ext (add_zero _)
  nsmul_zero _ := ConformalVertexModule.ext (zero_nsmul _)
  nsmul_succ _ _ := ConformalVertexModule.ext (succ_nsmul _ _)
  zsmul_zero' _ := ConformalVertexModule.ext (zero_zsmul _)
  zsmul_succ' _ _ := ConformalVertexModule.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ConformalVertexModule.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ConformalVertexModule.ext (neg_add_cancel _)
  add_comm _ _ := ConformalVertexModule.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ConformalVertexModule.ext (sub_eq_add_neg _ _)

/-- `K`-module structure on `ConformalVertexModule hω`. -/
instance instModule : Module K (ConformalVertexModule hω) where
  smul r x := ⟨r • x.1⟩; one_smul _ := ConformalVertexModule.ext (one_smul _ _)
  mul_smul _ _ _ := ConformalVertexModule.ext (mul_smul _ _ _)
  smul_zero _ := ConformalVertexModule.ext (smul_zero _)
  smul_add _ _ _ := ConformalVertexModule.ext (smul_add _ _ _)
  add_smul _ _ _ := ConformalVertexModule.ext (add_smul _ _ _)
  zero_smul _ := ConformalVertexModule.ext (zero_smul _ _)

@[simp, grind =] theorem zero_toVertex : (0 : ConformalVertexModule hω).toVertex = 0 := by rfl

@[simp, grind =] theorem add_toVertex (x y : ConformalVertexModule hω) :
    (x + y).toVertex = x.toVertex + y.toVertex := by rfl

@[simp, grind =] theorem smul_toVertex (r : K) (x : ConformalVertexModule hω) :
    (r • x).toVertex = r • x.toVertex := by rfl

/-- Lie bracket action of `Virasoro K` on `ConformalVertexModule hω`. -/
noncomputable instance instBracket : Bracket (Virasoro K) (ConformalVertexModule hω) :=
  ⟨fun x v ↦ ⟨conformalAction A ω c₀ x v.toVertex⟩⟩

@[simp, grind =] theorem lie_toVertex (x : Virasoro K) (v : ConformalVertexModule hω) :
    (⁅x, v⁆ : ConformalVertexModule hω).toVertex = conformalAction A ω c₀ x v.toVertex := by rfl

/-- `LieRingModule (Virasoro K)` structure on `ConformalVertexModule hω`. -/
noncomputable instance instLieRingModule :
    LieRingModule (Virasoro K) (ConformalVertexModule hω) where
  add_lie _ _ _ := ConformalVertexModule.ext <| by simp
  lie_add _ _ _ := ConformalVertexModule.ext <| by simp
  leibniz_lie x y v := ConformalVertexModule.ext <| by
    simp only [lie_toVertex, add_toVertex, conformalAction_lie hω]
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, sub_add_cancel]

/-- `LieModule K (Virasoro K)` structure on `ConformalVertexModule hω`. -/
noncomputable instance instLieModule : LieModule K (Virasoro K) (ConformalVertexModule hω) where
  smul_lie _ _ _ := ConformalVertexModule.ext <| by simp
  lie_smul _ _ _ := ConformalVertexModule.ext <| by simp

/-- Conformal weight on `ConformalVertexModule hω` matches vertex-algebraic conformal weight. -/
@[grind =] theorem hasWeight_mk_iff (h : K) (v : V) :
    HasWeight K h (⟨v⟩ : ConformalVertexModule hω) ↔ A.HasConformalWeight ω v h := by
  simp [ConformalVertexModule.ext_iff]

/-- Quasi-primarity on `ConformalVertexModule hω` matches vertex-algebraic quasi-primarity. -/
@[grind =] theorem isQuasiPrimary_mk_iff (h : K) (v : V) :
    IsQuasiPrimary K h (⟨v⟩ : ConformalVertexModule hω) ↔ A.IsQuasiPrimary ω v h := by
  simp [ConformalVertexModule.ext_iff]

/-- Primarity on `ConformalVertexModule hω` matches vertex-algebraic primarity. -/
@[grind =] theorem isPrimary_mk_iff (h : K) (v : V) :
    IsPrimary K h (⟨v⟩ : ConformalVertexModule hω) ↔ A.IsPrimary ω v h := by
  simp [ConformalVertexModule.ext_iff]
end ConformalVertexModule

/-- Transport of Kac's weight-zero singular-vector theorem to any formal vertex algebra `A` with
conformal vector `ω`: if `v` is primary of conformal weight `0`, then `A.translation v` is
primary of conformal weight `1`. -/
theorem isPrimary_translation_of_zero {A : TauCeti.FormalVertexAxioms K V} {ω v : V} {c₀ : K}
    (hω : A.IsConformalVector ω c₀) (hv : A.IsPrimary ω v 0) :
    A.IsPrimary ω (A.translation v) 1 := by
  have hv' : IsPrimary K 0 (⟨v⟩ : ConformalVertexModule hω) :=
    (ConformalVertexModule.isPrimary_mk_iff (hω := hω) 0 v).mpr hv
  have heq : (⁅L K (-1), (⟨v⟩ : ConformalVertexModule hω)⁆) = ⟨A.translation v⟩ := by
    ext; simp [hω.virasoroMode_neg_one_eq_translation]
  exact (ConformalVertexModule.isPrimary_mk_iff (hω := hω) 1 (A.translation v)).mp
    (heq ▸ hv'.lie_L_neg_one_of_zero)
end ConformalVertexBridge

section Witnesses

/-- Non-vacuity witness on `IntermediateSeries K 0 0`: the basis vector `v_0` is primary of
conformal weight `0`. -/
theorem isPrimary_intermediateSeries_v_zero (K : Type*) [CommRing K] [Algebra ℚ K] :
    IsPrimary K 0 (IntermediateSeries.v K 0 0 0) :=
  ⟨by rw [hasWeight_iff, L_def, neg_lie, IntermediateSeries.lie_d_v]; simp,
    fun n _ ↦ by rw [L_def, neg_lie, IntermediateSeries.lie_d_v]; simp⟩

section VermaWitness

/-- The `K`-linear functional on `Virasoro K` sending `d_0 ↦ -h₀` (so `L_0 ↦ h₀`), `c K ↦ c₀`,
and `d_n ↦ 0` for `n ≠ 0`. -/
def borelLinearForm (K : Type*) [CommRing K] (c₀ h₀ : K) : Virasoro K →ₗ[K] K where
  toFun x := -h₀ * x.mode 0 + c₀ * x.central
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

@[simp, grind =] theorem borelLinearForm_apply {K : Type*} [CommRing K] (c₀ h₀ : K)
    (x : Virasoro K) : borelLinearForm K c₀ h₀ x = -h₀ * x.mode 0 + c₀ * x.central := by rfl

variable (K : Type*) [CommRing K] [Algebra ℚ K]

private lemma borelLinearForm_lie_eq_zero (c₀ h₀ : K) {x y : Virasoro K}
    (hx : x ∈ borelSubalgebra K) (hy : y ∈ borelSubalgebra K) :
    borelLinearForm K c₀ h₀ ⁅x, y⁆ = 0 := by
  obtain ⟨hmode, hcent⟩ := mem_posSubalgebra.mp (bracket_borel_mem_pos hx hy)
  rw [borelLinearForm_apply, hmode 0 le_rfl, hcent, mul_zero, mul_zero, add_zero]

/-- Left ideal of `UniversalEnvelopingAlgebra K (Virasoro K)` defining the Virasoro Verma module
of central charge `c₀` and highest weight `h₀`. -/
noncomputable def vermaIdeal (c₀ h₀ : K) :
    Submodule (UniversalEnvelopingAlgebra K (Virasoro K))
      (UniversalEnvelopingAlgebra K (Virasoro K)) :=
  Submodule.span (UniversalEnvelopingAlgebra K (Virasoro K))
    (Set.range fun x : borelSubalgebra K ↦
      UniversalEnvelopingAlgebra.ι K (x : Virasoro K) -
        algebraMap K (UniversalEnvelopingAlgebra K (Virasoro K))
          (borelLinearForm K c₀ h₀ (x : Virasoro K)))

/-- The Virasoro Verma module `M(c₀, h₀)` over a commutative `ℚ`-algebra `K`, constructed as the
quotient of `UniversalEnvelopingAlgebra K (Virasoro K)` by `vermaIdeal K c₀ h₀`. -/
@[ext] structure VermaModule (c₀ h₀ : K) where
  /-- Underlying coset in `U(Vir_K) ⧸ vermaIdeal K c₀ h₀`. -/
  toQuotient : UniversalEnvelopingAlgebra K (Virasoro K) ⧸ vermaIdeal K c₀ h₀

namespace VermaModule
variable {K} {c₀ h₀ : K}

/-- Additive commutative group structure on `VermaModule K c₀ h₀`. -/
noncomputable instance instAddCommGroup : AddCommGroup (VermaModule K c₀ h₀) where
  zero := ⟨0⟩; add x y := ⟨x.1 + y.1⟩; neg x := ⟨-x.1⟩; sub x y := ⟨x.1 - y.1⟩
  nsmul n x := ⟨n • x.1⟩; zsmul z x := ⟨z • x.1⟩
  add_assoc _ _ _ := VermaModule.ext (add_assoc _ _ _)
  zero_add _ := VermaModule.ext (zero_add _)
  add_zero _ := VermaModule.ext (add_zero _)
  nsmul_zero _ := VermaModule.ext (zero_nsmul _)
  nsmul_succ _ _ := VermaModule.ext (succ_nsmul _ _)
  zsmul_zero' _ := VermaModule.ext (zero_zsmul _)
  zsmul_succ' _ _ := VermaModule.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := VermaModule.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := VermaModule.ext (neg_add_cancel _)
  add_comm _ _ := VermaModule.ext (add_comm _ _)
  sub_eq_add_neg _ _ := VermaModule.ext (sub_eq_add_neg _ _)

/-- `K`-module structure on `VermaModule K c₀ h₀`. -/
noncomputable instance instModule : Module K (VermaModule K c₀ h₀) where
  smul r x := ⟨r • x.1⟩; one_smul _ := VermaModule.ext (one_smul _ _)
  mul_smul _ _ _ := VermaModule.ext (mul_smul _ _ _)
  smul_zero _ := VermaModule.ext (smul_zero _)
  smul_add _ _ _ := VermaModule.ext (smul_add _ _ _)
  add_smul _ _ _ := VermaModule.ext (add_smul _ _ _)
  zero_smul _ := VermaModule.ext (zero_smul _ _)

@[simp, grind =] theorem zero_toQuotient : (0 : VermaModule K c₀ h₀).toQuotient = 0 := by rfl

@[simp, grind =] theorem add_toQuotient (x y : VermaModule K c₀ h₀) :
    (x + y).toQuotient = x.toQuotient + y.toQuotient := by rfl

@[simp, grind =] theorem smul_toQuotient (r : K) (x : VermaModule K c₀ h₀) :
    (r • x).toQuotient = r • x.toQuotient := by rfl

/-- Lie bracket action of `Virasoro K` on `VermaModule K c₀ h₀`. -/
noncomputable instance instBracket : Bracket (Virasoro K) (VermaModule K c₀ h₀) :=
  ⟨fun g x ↦ ⟨(UniversalEnvelopingAlgebra.ι K g) • x.1⟩⟩

theorem lie_toQuotient (g : Virasoro K) (x : VermaModule K c₀ h₀) :
    (⁅g, x⁆ : VermaModule K c₀ h₀).toQuotient =
      (UniversalEnvelopingAlgebra.ι K g) • x.toQuotient := by rfl

/-- `LieRingModule (Virasoro K)` structure on `VermaModule K c₀ h₀`. -/
noncomputable instance instLieRingModule : LieRingModule (Virasoro K) (VermaModule K c₀ h₀) where
  add_lie _ _ _ := VermaModule.ext <| by
    rw [lie_toQuotient, add_toQuotient, lie_toQuotient, lie_toQuotient, map_add, add_smul]
  lie_add _ _ _ := VermaModule.ext <| by
    rw [lie_toQuotient, add_toQuotient, add_toQuotient, lie_toQuotient, lie_toQuotient, smul_add]
  leibniz_lie _ _ _ := VermaModule.ext <| by
    let _ : LieRing (UniversalEnvelopingAlgebra K (Virasoro K)) := LieRing.ofAssociativeRing
    rw [lie_toQuotient, lie_toQuotient, add_toQuotient, lie_toQuotient, lie_toQuotient,
      lie_toQuotient, (UniversalEnvelopingAlgebra.ι K).map_lie,
      LieRing.of_associative_ring_bracket, sub_smul, mul_smul, mul_smul, sub_add_cancel]

/-- `LieModule K (Virasoro K)` structure on `VermaModule K c₀ h₀`. -/
noncomputable instance instLieModule : LieModule K (Virasoro K) (VermaModule K c₀ h₀) where
  smul_lie _ _ _ := VermaModule.ext <| by
    rw [lie_toQuotient, smul_toQuotient, lie_toQuotient, map_smul, smul_assoc]
  lie_smul _ _ _ := VermaModule.ext <| by
    rw [lie_toQuotient, smul_toQuotient, smul_toQuotient, lie_toQuotient, smul_comm]
end VermaModule

/-- The canonical highest-weight generator `v_{c₀, h₀}` of `VermaModule K c₀ h₀`. -/
noncomputable def vermaVacuum (c₀ h₀ : K) : VermaModule K c₀ h₀ := ⟨Submodule.Quotient.mk 1⟩

private lemma lie_borel_vermaVacuum {c₀ h₀ : K} (x : borelSubalgebra K) :
    ⁅(x : Virasoro K), vermaVacuum K c₀ h₀⁆ =
      borelLinearForm K c₀ h₀ (x : Virasoro K) • vermaVacuum K c₀ h₀ := by
  ext; rw [VermaModule.lie_toQuotient, VermaModule.smul_toQuotient]
  change Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι K (x : Virasoro K) * 1) =
    Submodule.Quotient.mk (algebraMap K _ (borelLinearForm K c₀ h₀ (x : Virasoro K)) * 1)
  rw [mul_one, mul_one, Submodule.Quotient.eq]; exact Submodule.subset_span ⟨x, rfl⟩

/-- The central element `c K` acts on `vermaVacuum K c₀ h₀` by scalar multiplication by `c₀`. -/
@[simp, grind =] theorem lie_c_vermaVacuum (c₀ h₀ : K) :
    ⁅c K, vermaVacuum K c₀ h₀⁆ = c₀ • vermaVacuum K c₀ h₀ := by
  simpa using lie_borel_vermaVacuum K ⟨c K, c_mem_borelSubalgebra K⟩

/-- The highest-weight generator `vermaVacuum K c₀ h₀` is primary of conformal weight `h₀`. -/
theorem isPrimary_vermaVacuum (c₀ h₀ : K) : IsPrimary K h₀ (vermaVacuum K c₀ h₀) := by
  refine ⟨?_, fun n hn ↦ ?_⟩
  · have hb : L K 0 ∈ borelSubalgebra K := by
      rw [L_def]; exact (borelSubalgebra K).neg_mem (d_mem_borelSubalgebra K le_rfl)
    simpa [HasWeight] using lie_borel_vermaVacuum K (c₀ := c₀) (h₀ := h₀) ⟨L K 0, hb⟩
  · have hb : L K n ∈ borelSubalgebra K := by
      rw [L_def]; exact (borelSubalgebra K).neg_mem (d_mem_borelSubalgebra K (by omega))
    have h0 : (Finsupp.single n (1 : K)) 0 = 0 := Finsupp.single_eq_of_ne (by omega)
    simpa [h0] using lie_borel_vermaVacuum K (c₀ := c₀) (h₀ := h₀) ⟨L K n, hb⟩

open TauCeti.UniversalEnvelopingAlgebra in
private lemma ι_sub_algebraMap_mem_vermaIdeal_iff {c₀ h₀ : K} {x : Virasoro K} {a : K} :
    UniversalEnvelopingAlgebra.ι K x -
        algebraMap K (UniversalEnvelopingAlgebra K (Virasoro K)) a ∈ vermaIdeal K c₀ h₀ ↔
      ∃ y : borelSubalgebra K, (y : Virasoro K) = x ∧
        borelLinearForm K c₀ h₀ (y : Virasoro K) = a := by
  let _ : LieRing K := LieRing.ofAssociativeRing
  let eNeg : negSubalgebra K ≃ₗ[K] (negSubalgebra K : Submodule K (Virasoro K)) :=
    { toFun := fun u ↦ ⟨u.1, u.2⟩, invFun := fun u ↦ ⟨u.1, u.2⟩, left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let _ : Module.Free K (negSubalgebra K : Submodule K (Virasoro K)) :=
    Module.Free.of_basis ((negSubalgebraBasis K).map eNeg)
  simpa [vermaIdeal] using (ι_sub_algebraMap_mem_span_range_ι_sub_algebraMap_iff_of_isCompl
    (B := borelSubalgebra K) (χ := (borelSubalgebra K).restrictCharacter (borelLinearForm K c₀ h₀)
      fun _ hu _ hv ↦ borelLinearForm_lie_eq_zero K c₀ h₀ hu hv)
    (isCompl_negSubalgebra_borelSubalgebra K) (x := x) (a := a))

/-- Over any nontrivial commutative `ℚ`-algebra `K`, `vermaVacuum K c₀ h₀` is nonzero. -/
theorem vermaVacuum_ne_zero [Nontrivial K] (c₀ h₀ : K) : vermaVacuum K c₀ h₀ ≠ 0 := by
  intro h
  have hrel : UniversalEnvelopingAlgebra.ι K (0 : Virasoro K) -
      algebraMap K (UniversalEnvelopingAlgebra K (Virasoro K)) (-1) ∈ vermaIdeal K c₀ h₀ := by
    simpa using (Submodule.Quotient.mk_eq_zero _).mp (congrArg VermaModule.toQuotient h)
  obtain ⟨_, hy0, hχ⟩ := (ι_sub_algebraMap_mem_vermaIdeal_iff K).mp hrel
  rw [hy0, map_zero] at hχ; exact one_ne_zero (neg_eq_zero.mp hχ.symm)

/-- Over any nontrivial commutative `ℚ`-algebra `K`, every negative Virasoro mode `L_m` (`m < 0`)
acts nontrivially on `vermaVacuum K c₀ h₀`: `⁅L K m, vermaVacuum K c₀ h₀⁆ ≠ 0`. -/
theorem lie_L_neg_vermaVacuum_ne_zero [Nontrivial K] (c₀ h₀ : K) {m : ℤ} (hm : m < 0) :
    ⁅L K m, vermaVacuum K c₀ h₀⁆ ≠ 0 := by
  intro h
  have hmem : UniversalEnvelopingAlgebra.ι K (L K m) ∈ vermaIdeal K c₀ h₀ := by
    have hq := congrArg VermaModule.toQuotient h
    rw [VermaModule.lie_toQuotient, VermaModule.zero_toQuotient] at hq
    change Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι K (L K m) * 1) = 0 at hq
    rwa [mul_one, Submodule.Quotient.mk_eq_zero] at hq
  have hrel : UniversalEnvelopingAlgebra.ι K (L K m) -
      algebraMap K (UniversalEnvelopingAlgebra K (Virasoro K)) 0 ∈ vermaIdeal K c₀ h₀ := by
    simpa using hmem
  obtain ⟨y, hy, _⟩ := (ι_sub_algebraMap_mem_vermaIdeal_iff K).mp hrel
  have h0 : y.1.mode m = 0 := (mem_borelSubalgebra.mp y.2) m hm
  rw [hy, L_mode, Finsupp.neg_apply, Finsupp.single_eq_same] at h0
  exact one_ne_zero (neg_eq_zero.mp h0)

/-- Non-degenerate singular-vector witness: over any nontrivial `ℚ`-algebra `K` and for every
central charge `c₀ ∈ K`, `⁅L K (-1), vermaVacuum K c₀ 0⁆` is a **nonzero** primary vector of
conformal weight `1`. -/
theorem isPrimary_lie_L_neg_one_vermaVacuum [Nontrivial K] (c₀ : K) :
    IsPrimary K 1 ⁅L K (-1), vermaVacuum K c₀ 0⁆ ∧ ⁅L K (-1), vermaVacuum K c₀ 0⁆ ≠ 0 :=
  ⟨(isPrimary_vermaVacuum K c₀ 0).lie_L_neg_one_of_zero,
    lie_L_neg_vermaVacuum_ne_zero K c₀ 0 (m := -1) (by omega)⟩

/-- Concrete sharpness witness: over any nontrivial `ℚ`-algebra `K` and for every central charge
`c₀ ∈ K`, `vermaVacuum K c₀ 1` is primary of weight `1`, whereas `⁅L K (-1), vermaVacuum K c₀ 1⁆`
is nonzero and **not** primary of any conformal weight `h' ∈ K`. -/
theorem not_isPrimary_lie_L_neg_one_vermaVacuum_one [Nontrivial K] (c₀ h' : K) :
    ¬ IsPrimary K h' ⁅L K (-1), vermaVacuum K c₀ 1⁆ :=
  (isPrimary_vermaVacuum K c₀ 1).not_isPrimary_lie_L_neg_one
    (by rw [one_smul]; exact vermaVacuum_ne_zero K c₀ 1) h'
end VermaWitness
end Witnesses
end LieAlgebra.Virasoro
