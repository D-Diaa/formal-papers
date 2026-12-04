module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.GroupTheory.GroupAction.DomAct

import Mathlib.Algebra.Ring.Action.Field
import Mathlib.Algebra.Ring.Action.Invariant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Borel Semi-Invariants and Open-Orbit Multiplicity-One Weight Monoids

This module develops the representation-theoretic and function-algebra foundations of Borel
semi-invariants and open-orbit multiplicity-one weight monoids

1. **Borel semi-invariants, weight sets, spherical fields, and weight subgroups**: defines the
   `B`-semi-invariant `K`-submodule `MulAction.semiInvariantSubmodule K χ` of weight `χ : B →* Kˣ`,
   its multiplicative compatibility on `K`-algebras, `MulAction.semiInvariantWeightSet`,
   `B`-spherical field extensions `MulAction.IsSphericalField`, semi-invariant units
   `MulAction.semiInvariantUnits`, and spherical weight subgroups
   `MulAction.sphericalWeightSubgroup`.
2. **Linear independence of weight spaces and open-orbit multiplicity one**: proves finite-sum and
   lattice (`iSupIndep`) linear independence of `{M_χ^{(B)}}_χ`, constructs the opt-in
   contravariant `B`-action `(b • f) x = f (b⁻¹ • x)` on `X → R`, proves that evaluation at a base
   point `x₀` embeds `A_χ^{(B)} ↪ K` linearly for any `B`-equivariant `φ : A →ₐ[K] (X → K)`
   over a transitive `B`-set `X` (yielding `Module.finrank K A_χ^{(B)} ≤ 1`), characterizes
   nonvanishing weights via `MulAction.stabilizer B x₀ ≤ χ.ker`, and packages
   `MulAction.semiInvariantWeightSubmonoid`.
3. **standard Lean axioms `[Nontrivial]` witnesses**: exhibits positive and negative membership
   witnesses for
   `semiInvariantSubmodule` on `ℚ` under `ℚˣ` and for both `semiInvariantSubmodule` and
   `semiInvariantWeightSet` on `Fin 2 → ℚ` under `Equiv.Perm (Fin 2)` and `Fin 3 → ℚ` under
   `Equiv.Perm (Fin 3)` (via the opt-in contravariant action). Positive and negative witnesses for
   `MulAction.IsSphericalField` on `RatFunc ℚ` are supplied in
   `PaperLib.AlgebraicGeometry.SphericalFlagVariety.WeightLattice`.

## Main declarations

- `MulAction.semiInvariantSubmodule`, `MulAction.semiInvariantWeightSet`,
  `MulAction.mul_mem_semiInvariantSubmodule`
- `MulAction.IsSphericalField`, `MulAction.semiInvariantUnits`, `MulAction.sphericalWeightSubgroup`
- `MulAction.eq_zero_of_sum_semiInvariantSubmodule_eq_zero`,
  `MulAction.iSupIndep_semiInvariantSubmodule`
- `MulAction.contravariantFunMulSemiringAction`, `MulAction.semiInvariantEvalLinearMap`,
  `MulAction.semiInvariantEvalLinearMap_injective`,
  `MulAction.finrank_semiInvariantSubmodule_le_one_of_equivariant_injective`,
  `MulAction.stabilizer_le_ker_of_semiInvariantSubmodule_ne_bot`,
  `MulAction.contravariantFun_semiInvariantSubmodule_ne_bot_iff`,
  `MulAction.semiInvariantWeightSubmonoid`
- Witnesses: `MulAction.one_mem_semiInvariantSubmodule_id_rat`,
  `MulAction.semiInvariantSubmodule_id_rat_ne_bot`,
  `MulAction.one_not_mem_semiInvariantSubmodule_one_rat`,
  `MulAction.semiInvariantSubmodule_one_rat_eq_bot`,
  `MulAction.permFinTwoSignChar`, `MulAction.permFinTwoSignChar_mem_semiInvariantWeightSet`,
  `MulAction.altFunFinTwo_not_mem_semiInvariantSubmodule_one`,
  `MulAction.permFinThreeSignChar`, `MulAction.permFinThreeSignChar_not_mem_semiInvariantWeightSet`,
  `MulAction.semiInvariantSubmodule_permFinThreeSignChar_eq_bot`
-/

@[expose] public section

namespace MulAction

/-! ### 1. Borel semi-invariants, spherical function fields, and weight lattices -/

section SemiInvariantSubmodule

variable (K : Type*) {B M : Type*} [CommSemiring K] [Monoid B] [AddCommMonoid M]
  [Module K M] [DistribMulAction B M] [SMulCommClass B K M]

/-- For a monoid `B` acting `K`-linearly on a `K`-module `M` and a multiplicative character
`χ : B →* Kˣ`, `MulAction.semiInvariantSubmodule K χ` is the `B`-semi-invariant weight submodule
`{m : M | ∀ b : B, b • m = (χ b : K) • m}`. -/
def semiInvariantSubmodule (χ : B →* Kˣ) : Submodule K M where
  carrier := {m : M | ∀ b : B, b • m = (χ b : K) • m}
  zero_mem' b := by simp
  add_mem' hx hy b := by rw [smul_add, hx b, hy b, smul_add]
  smul_mem' c {x} hx b := by rw [smul_comm b c x, hx b, smul_comm c (χ b : K) x]

variable {K}

/-- The underlying set of `semiInvariantSubmodule K χ` consists of all `m : M` satisfying
`b • m = (χ b : K) • m` for every `b : B`. -/
theorem coe_semiInvariantSubmodule (χ : B →* Kˣ) :
    (semiInvariantSubmodule K (M := M) χ : Set M) = {m : M | ∀ b : B, b • m = (χ b : K) • m} :=
  rfl

/-- Membership criterion for `semiInvariantSubmodule K χ`: `m ∈ semiInvariantSubmodule K χ` if and
only if `b • m = (χ b : K) • m` for all `b : B`. -/
@[grind =]
theorem mem_semiInvariantSubmodule_iff {χ : B →* Kˣ} {m : M} :
    m ∈ semiInvariantSubmodule K χ ↔ ∀ b : B, b • m = (χ b : K) • m :=
  Iff.rfl

/-- At the trivial character `1 : B →* Kˣ`, membership in `semiInvariantSubmodule K 1` coincides
with membership in `MulAction.fixedPoints B M`. -/
theorem mem_semiInvariantSubmodule_one_iff {m : M} :
    m ∈ semiInvariantSubmodule K (1 : B →* Kˣ) ↔ m ∈ fixedPoints B M := by
  simp [mem_semiInvariantSubmodule_iff, mem_fixedPoints]

/-- The underlying set of `semiInvariantSubmodule K (1 : B →* Kˣ)` is `MulAction.fixedPoints B M`.
-/
theorem coe_semiInvariantSubmodule_one :
    (semiInvariantSubmodule K (B := B) (M := M) 1 : Set M) = fixedPoints B M := by
  ext m
  exact mem_semiInvariantSubmodule_one_iff

/-- Every `B`-semi-invariant submodule is stable under the action of `B`. -/
theorem smul_mem_semiInvariantSubmodule {χ : B →* Kˣ} {m : M}
    (hm : m ∈ semiInvariantSubmodule K χ) (b : B) :
    b • m ∈ semiInvariantSubmodule K χ := by
  rw [hm b]
  exact Submodule.smul_mem _ _ hm

end SemiInvariantSubmodule

section AlgebraSemiInvariants

variable {K B A : Type*} [CommSemiring K] [Semiring A] [Algebra K A] [Monoid B]
  [MulSemiringAction B A] [SMulCommClass B K A]

/-- The multiplicative identity `1 : A` is a `B`-semi-invariant of trivial weight `1`. -/
theorem one_mem_semiInvariantSubmodule_one :
    (1 : A) ∈ semiInvariantSubmodule K (1 : B →* Kˣ) := by
  simp [mem_semiInvariantSubmodule_iff]

/-- Every scalar `algebraMap K A c` is a `B`-semi-invariant of trivial weight `1`. -/
theorem algebraMap_mem_semiInvariantSubmodule_one (c : K) :
    algebraMap K A c ∈ semiInvariantSubmodule K (1 : B →* Kˣ) := by
  simp [mem_semiInvariantSubmodule_iff, smul_algebraMap]

/-- Multiplication of `B`-semi-invariants in a `K`-algebra adds (multiplies) their character
weights: if `f₁ ∈ A_{χ₁}^{(B)}` and `f₂ ∈ A_{χ₂}^{(B)}`, then `f₁ * f₂ ∈ A_{χ₁ * χ₂}^{(B)}`. -/
theorem mul_mem_semiInvariantSubmodule {χ₁ χ₂ : B →* Kˣ} {f₁ f₂ : A}
    (hf₁ : f₁ ∈ semiInvariantSubmodule K χ₁) (hf₂ : f₂ ∈ semiInvariantSubmodule K χ₂) :
    f₁ * f₂ ∈ semiInvariantSubmodule K (χ₁ * χ₂) := by
  intro b
  rw [smul_mul', hf₁ b, hf₂ b, smul_mul_assoc, mul_smul_comm, smul_smul, MonoidHom.mul_apply,
    Units.val_mul]

/-- Natural-number powers of a `B`-semi-invariant of weight `χ` have weight `χ ^ n`. -/
theorem pow_mem_semiInvariantSubmodule {χ : B →* Kˣ} {f : A}
    (hf : f ∈ semiInvariantSubmodule K χ) (n : ℕ) :
    f ^ n ∈ semiInvariantSubmodule K (χ ^ n) := by
  induction n with
  | zero => simp [mem_semiInvariantSubmodule_iff]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact mul_mem_semiInvariantSubmodule ih hf

end AlgebraSemiInvariants

section CommAlgebraWeightSet

variable (K B A : Type*) [CommSemiring K] [CommSemiring A] [Algebra K A] [Monoid B]
  [MulSemiringAction B A] [SMulCommClass B K A]

/-- For a commutative `K`-algebra `A` with a `K`-linear `MulSemiringAction` of `B`,
`MulAction.semiInvariantWeightSet K B A` is the set `{χ : B →* Kˣ | A_χ^{(B)} ≠ ⊥}` of characters
with nonzero `B`-semi-invariant weight submodule. -/
def semiInvariantWeightSet : Set (B →* Kˣ) :=
  {χ : B →* Kˣ | semiInvariantSubmodule K (M := A) χ ≠ ⊥}

variable {K B A}

/-- Definitional unfolding of `semiInvariantWeightSet K B A` as the set of characters
`χ : B →* Kˣ` with nonzero `B`-semi-invariant weight submodule `A_χ^{(B)}`. -/
theorem semiInvariantWeightSet_def :
    semiInvariantWeightSet K B A = {χ : B →* Kˣ | semiInvariantSubmodule K (M := A) χ ≠ ⊥} :=
  rfl

/-- A character `χ : B →* Kˣ` lies in `semiInvariantWeightSet K B A` if and only if
`semiInvariantSubmodule K (M := A) χ ≠ ⊥`. -/
@[simp, grind =]
theorem mem_semiInvariantWeightSet_iff {χ : B →* Kˣ} :
    χ ∈ semiInvariantWeightSet K B A ↔ semiInvariantSubmodule K (M := A) χ ≠ ⊥ :=
  Iff.rfl

/-- A character `χ` belongs to `semiInvariantWeightSet K B A` if and only if `A` admits a nonzero
`B`-semi-invariant element of weight `χ`. -/
theorem mem_semiInvariantWeightSet_iff_exists_ne_zero {χ : B →* Kˣ} :
    χ ∈ semiInvariantWeightSet K B A ↔ ∃ a : A, a ∈ semiInvariantSubmodule K χ ∧ a ≠ 0 := by
  rw [mem_semiInvariantWeightSet_iff, Submodule.ne_bot_iff _]

end CommAlgebraWeightSet

section SphericalFieldDefs

variable (K B L : Type*) [Field K] [Field L] [Algebra K L] [Group B]
  [MulSemiringAction B L] [SMulCommClass B K L]

/-- A field extension `L / K` equipped with a `MulSemiringAction` of a group `B` is `B`-spherical
over `K` (`L^B = K`) if its fixed-point set `MulAction.fixedPoints B L` equals
`Set.range (algebraMap K L)`. -/
def IsSphericalField : Prop :=
  fixedPoints B L = Set.range (algebraMap K L)

variable {K B L}

omit [SMulCommClass B K L] in
/-- Definitional characterization of `IsSphericalField`: `L` is `B`-spherical over `K` if and only
if `MulAction.fixedPoints B L = Set.range (algebraMap K L)`. -/
theorem isSphericalField_def :
    IsSphericalField K B L ↔ fixedPoints B L = Set.range (algebraMap K L) :=
  Iff.rfl

/-- Elementwise characterization of `IsSphericalField` under `[SMulCommClass B K L]`: `L` is
`B`-spherical over `K` if and only if every `B`-fixed element of `L` lies in the image of
`algebraMap K L`. -/
@[grind =]
theorem isSphericalField_iff :
    IsSphericalField K B L ↔
      ∀ x : L, (∀ b : B, b • x = x) → x ∈ Set.range (algebraMap K L) := by
  rw [isSphericalField_def, Set.Subset.antisymm_iff]
  refine ⟨fun h x hx ↦ h.1 hx, fun h ↦ ⟨fun x hx ↦ h x hx, ?_⟩⟩
  rintro _ ⟨c, rfl⟩ b
  exact smul_algebraMap b c

/-- Inversion in a field `L` sends any `B`-semi-invariant of weight `χ` to a `B`-semi-invariant of
weight `χ⁻¹`. -/
theorem inv_mem_semiInvariantSubmodule {χ : B →* Kˣ} {f : L}
    (hf : f ∈ semiInvariantSubmodule K (B := B) χ) :
    f⁻¹ ∈ semiInvariantSubmodule K (B := B) χ⁻¹ := by
  intro b
  rw [smul_inv'', hf b, Algebra.smul_def, Algebra.smul_def, mul_inv, MonoidHom.inv_apply,
    Units.val_inv_eq_inv_val, map_inv₀]

/-- Integer powers in a field `L` send a `B`-semi-invariant of weight `χ` to a `B`-semi-invariant
of weight `χ ^ n`. -/
theorem zpow_mem_semiInvariantSubmodule {χ : B →* Kˣ} {f : L}
    (hf : f ∈ semiInvariantSubmodule K (B := B) χ) (n : ℤ) :
    f ^ n ∈ semiInvariantSubmodule K (B := B) (χ ^ n) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]
    exact pow_mem_semiInvariantSubmodule hf k
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc]
    exact inv_mem_semiInvariantSubmodule (pow_mem_semiInvariantSubmodule hf (k + 1))

variable (K B L)

/-- The subgroup `L^{(B), ×} ≤ Lˣ` of `B`-semi-invariant units of a field extension `L / K`. -/
def semiInvariantUnits : Subgroup Lˣ where
  carrier := {u : Lˣ | ∃ χ : B →* Kˣ, ∀ b : B, b • (u : L) = (χ b : K) • (u : L)}
  one_mem' := ⟨1, fun b ↦ by simp⟩
  mul_mem' := by
    rintro u₁ u₂ ⟨χ₁, h₁⟩ ⟨χ₂, h₂⟩
    exact ⟨χ₁ * χ₂, mul_mem_semiInvariantSubmodule h₁ h₂⟩
  inv_mem' := by
    rintro u ⟨χ, h⟩
    refine ⟨χ⁻¹, fun b ↦ ?_⟩
    simpa only [Units.val_inv_eq_inv_val] using inv_mem_semiInvariantSubmodule h b

/-- The spherical weight subgroup `Λ_B(L) ≤ (B →* Kˣ)` consisting of characters `χ` whose
`B`-semi-invariant subspace `L_χ^{(B)}` is nonzero. -/
def sphericalWeightSubgroup : Subgroup (B →* Kˣ) where
  carrier := {χ : B →* Kˣ | semiInvariantSubmodule K (M := L) χ ≠ ⊥}
  one_mem' := (Submodule.ne_bot_iff _).mpr ⟨1, one_mem_semiInvariantSubmodule_one, one_ne_zero⟩
  mul_mem' := by
    intro χ₁ χ₂ h₁ h₂
    obtain ⟨f₁, hf₁, hf₁0⟩ := (Submodule.ne_bot_iff _).mp h₁
    obtain ⟨f₂, hf₂, hf₂0⟩ := (Submodule.ne_bot_iff _).mp h₂
    exact (Submodule.ne_bot_iff _).mpr
      ⟨f₁ * f₂, mul_mem_semiInvariantSubmodule hf₁ hf₂, mul_ne_zero hf₁0 hf₂0⟩
  inv_mem' := by
    intro χ h
    obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).mp h
    exact (Submodule.ne_bot_iff _).mpr
      ⟨f⁻¹, inv_mem_semiInvariantSubmodule hf, inv_ne_zero hf0⟩

variable {K B L}

/-- The underlying set of `semiInvariantUnits K B L` consists of all units `u : Lˣ` scaling by
some character `χ : B →* Kˣ` under the `B`-action on `L`. -/
theorem coe_semiInvariantUnits :
    (semiInvariantUnits K B L : Set Lˣ) =
      {u : Lˣ | ∃ χ : B →* Kˣ, ∀ b : B, b • (u : L) = (χ b : K) • (u : L)} :=
  rfl

/-- Membership criterion for `semiInvariantUnits K B L`: a unit `u : Lˣ` belongs to
`semiInvariantUnits K B L` if and only if there exists `χ : B →* Kˣ` with
`b • (u : L) = (χ b : K) • (u : L)` for all `b : B`. -/
@[grind =]
theorem mem_semiInvariantUnits_iff {u : Lˣ} :
    u ∈ semiInvariantUnits K B L ↔
      ∃ χ : B →* Kˣ, ∀ b : B, b • (u : L) = (χ b : K) • (u : L) :=
  Iff.rfl

/-- Definitional unfolding of the underlying set of `sphericalWeightSubgroup K B L` as
`{χ : B →* Kˣ | semiInvariantSubmodule K (M := L) χ ≠ ⊥}`. -/
theorem sphericalWeightSubgroup_def :
    (sphericalWeightSubgroup K B L : Set (B →* Kˣ)) =
      {χ : B →* Kˣ | semiInvariantSubmodule K (M := L) χ ≠ ⊥} :=
  rfl

/-- Coercing `sphericalWeightSubgroup K B L` to a set yields `semiInvariantWeightSet K B L`. -/
@[simp]
theorem coe_sphericalWeightSubgroup :
    (sphericalWeightSubgroup K B L : Set (B →* Kˣ)) = semiInvariantWeightSet K B L :=
  rfl

/-- A character `χ : B →* Kˣ` lies in `sphericalWeightSubgroup K B L` if and only if
`semiInvariantSubmodule K (M := L) χ ≠ ⊥`. -/
@[simp, grind =]
theorem mem_sphericalWeightSubgroup_iff {χ : B →* Kˣ} :
    χ ∈ sphericalWeightSubgroup K B L ↔ semiInvariantSubmodule K (M := L) χ ≠ ⊥ :=
  Iff.rfl

end SphericalFieldDefs

/-! ### 2. Linear independence of weight spaces and open-orbit multiplicity one -/

section LinearIndependence

variable {K B M : Type*} [Field K] [Monoid B] [AddCommGroup M] [Module K M]
  [DistribMulAction B M] [SMulCommClass B K M]

/-- Distinct character weight subspaces of a `K`-vector space with `K`-linear `B`-action are
linearly independent in finite sums: if `∑ χ ∈ F, m χ = 0` with `m χ ∈ M_χ^{(B)}`, then `m χ = 0`
for every `χ ∈ F`. -/
theorem eq_zero_of_sum_semiInvariantSubmodule_eq_zero (F : Finset (B →* Kˣ))
    (m : (B →* Kˣ) → M) (hm : ∀ χ ∈ F, m χ ∈ semiInvariantSubmodule K χ)
    (hsum : ∑ χ ∈ F, m χ = 0) :
    ∀ χ ∈ F, m χ = 0 := by
  classical
  induction F using Finset.induction_on generalizing m with
  | empty => simp
  | insert χ₁ s hχ₁ ih =>
    have h_ins : m χ₁ + ∑ χ ∈ s, m χ = 0 := by simpa [Finset.sum_insert hχ₁] using hsum
    have hs_zero : ∀ χ₀ ∈ s, m χ₀ = 0 := by
      intro χ₀ hχ₀
      have hne : χ₀ ≠ χ₁ := fun h ↦ hχ₁ (h ▸ hχ₀)
      obtain ⟨b, hb⟩ : ∃ b : B, χ₀ b ≠ χ₁ b := by
        by_contra! h_eq
        exact hne (DFunLike.ext _ _ h_eq)
      have hb_sub : (χ₀ b : K) - (χ₁ b : K) ≠ 0 :=
        sub_ne_zero.mpr (mt Units.ext hb)
      have h_b : (χ₁ b : K) • m χ₁ + ∑ χ ∈ s, (χ b : K) • m χ = 0 := by
        have h1 : b • (m χ₁ + ∑ χ ∈ s, m χ) = 0 := by rw [h_ins, smul_zero]
        rw [smul_add, hm χ₁ (Finset.mem_insert_self χ₁ s) b, Finset.smul_sum] at h1
        have hsum_eq : ∑ χ ∈ s, b • m χ = ∑ χ ∈ s, (χ b : K) • m χ :=
          Finset.sum_congr rfl fun χ hχ ↦ hm χ (Finset.mem_insert_of_mem hχ) b
        rwa [hsum_eq] at h1
      have h_c : (χ₁ b : K) • m χ₁ + ∑ χ ∈ s, (χ₁ b : K) • m χ = 0 := by
        simpa [smul_add, Finset.smul_sum] using congrArg ((χ₁ b : K) • ·) h_ins
      have h_diff : ∑ χ ∈ s, ((χ b : K) - (χ₁ b : K)) • m χ = 0 := by
        have hsub :
            ((χ₁ b : K) • m χ₁ + ∑ χ ∈ s, (χ b : K) • m χ) -
              ((χ₁ b : K) • m χ₁ + ∑ χ ∈ s, (χ₁ b : K) • m χ) = 0 := by
          rw [h_b, h_c, sub_zero]
        simpa [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, sub_smul] using hsub
      have hm' : ∀ χ ∈ s, ((χ b : K) - (χ₁ b : K)) • m χ ∈ semiInvariantSubmodule K χ :=
        fun χ hχ ↦ Submodule.smul_mem _ _ (hm χ (Finset.mem_insert_of_mem hχ))
      have h0 := ih (fun χ ↦ ((χ b : K) - (χ₁ b : K)) • m χ) hm' h_diff χ₀ hχ₀
      exact (smul_eq_zero.mp h0).resolve_left hb_sub
    have hχ₁_zero : m χ₁ = 0 := by
      simpa [Finset.sum_eq_zero hs_zero] using h_ins
    intro χ hχ
    rcases Finset.mem_insert.mp hχ with rfl | hχs
    · exact hχ₁_zero
    · exact hs_zero χ hχs

/-- The indexed family of `B`-semi-invariant weight subspaces `{M_χ^{(B)}}_χ` of a `K`-vector
space `M` is supremum-independent (`iSupIndep`). -/
theorem iSupIndep_semiInvariantSubmodule :
    iSupIndep (semiInvariantSubmodule K (B := B) (M := M)) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  exact eq_zero_of_sum_semiInvariantSubmodule_eq_zero

end LinearIndependence

section ContravariantFun

/-- Opt-in contravariant `B`-action on functions `X → R` from a left `B`-set `X` into a semiring
`R`, defined via `DomMulAct` by `(b • f) x = f (b⁻¹ • x)`.

Enable locally via `attribute [local instance] MulAction.contravariantFunMulSemiringAction
MulAction.contravariantFunSMulCommClass`; it is not a global instance so it cannot conflict with
the pointwise codomain action on `X → R`. -/
abbrev contravariantFunMulSemiringAction (B X R : Type*) [Group B] [MulAction B X] [Semiring R] :
    MulSemiringAction B (X → R) :=
  MulSemiringAction.compHom (X → R)
    { toFun := fun b ↦ DomMulAct.mk b⁻¹
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [mul_inv_rev] }

attribute [local instance] contravariantFunMulSemiringAction

/-- The contravariant `B`-action on `X → R` commutes with pointwise scalar multiplication on the
codomain `R`. -/
theorem contravariantFunSMulCommClass {B X K R : Type*} [Group B]
    [MulAction B X] [Semiring R] [SMul K R] :
    SMulCommClass B K (X → R) where
  smul_comm _ _ _ := rfl

attribute [local instance] contravariantFunSMulCommClass

/-- Under `contravariantFunMulSemiringAction`, `b : B` acts on `f : X → R` by
`(b • f) x = f (b⁻¹ • x)`. -/
theorem contravariantFun_smul_apply {B X R : Type*} [Group B] [MulAction B X] [Semiring R]
    (b : B) (f : X → R) (x : X) :
    (b • f) x = f (b⁻¹ • x) :=
  rfl

end ContravariantFun

section OpenOrbitMultiplicityOne

section EvalMap
variable {K B X A : Type*} [Field K] [Group B]
  [CommRing A] [Algebra K A] [MulSemiringAction B A] [SMulCommClass B K A]

/-- Given a base point `x₀ : X` and a `K`-algebra homomorphism `φ : A →ₐ[K] (X → K)`,
`MulAction.semiInvariantEvalLinearMap x₀ φ χ` is the `K`-linear evaluation map
`A_χ^{(B)} →ₗ[K] K` sending `f` to `φ f x₀`. -/
def semiInvariantEvalLinearMap (x₀ : X) (φ : A →ₐ[K] (X → K)) (χ : B →* Kˣ) :
    semiInvariantSubmodule K (B := B) (M := A) χ →ₗ[K] K :=
  (LinearMap.proj x₀).comp (φ.toLinearMap.comp (semiInvariantSubmodule K χ).subtype)

/-- Definitional unfolding of `semiInvariantEvalLinearMap x₀ φ χ` as the composite of the
submodule inclusion, `φ.toLinearMap`, and coordinate projection `LinearMap.proj x₀`. -/
theorem semiInvariantEvalLinearMap_def (x₀ : X) (φ : A →ₐ[K] (X → K)) (χ : B →* Kˣ) :
    semiInvariantEvalLinearMap x₀ φ χ =
      (LinearMap.proj x₀).comp (φ.toLinearMap.comp (semiInvariantSubmodule K χ).subtype) :=
  rfl

/-- Evaluation of `semiInvariantEvalLinearMap x₀ φ χ` at `f` equals `φ f.1 x₀`. -/
@[simp, grind =]
theorem semiInvariantEvalLinearMap_apply (x₀ : X) (φ : A →ₐ[K] (X → K)) (χ : B →* Kˣ)
    (f : semiInvariantSubmodule K (B := B) (M := A) χ) :
    semiInvariantEvalLinearMap x₀ φ χ f = φ f.1 x₀ :=
  rfl
end EvalMap

variable {K B X A : Type*} [Field K] [Group B] [MulAction B X] [IsPretransitive B X]
  [CommRing A] [Algebra K A] [MulSemiringAction B A] [SMulCommClass B K A]

/-- On a pretransitive left `B`-set `X` with base point `x₀`, if `φ : A →ₐ[K] (X → K)` is injective
and `B`-equivariant against the contravariant `B`-action on `X → K`, then evaluation at `x₀`
restricts to an injective `K`-linear map `A_χ^{(B)} →ₗ[K] K`. -/
theorem semiInvariantEvalLinearMap_injective (x₀ : X) (φ : A →ₐ[K] (X → K))
    (hφ_inj : Function.Injective φ)
    (hφ_equiv : ∀ (b : B) (a : A) (x : X), φ (b • a) x = φ a (b⁻¹ • x))
    (χ : B →* Kˣ) :
    Function.Injective (semiInvariantEvalLinearMap x₀ φ χ) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨f, hf⟩ hf0
  simp only [LinearMap.mem_ker, semiInvariantEvalLinearMap_apply] at hf0
  ext1
  change f = 0
  apply hφ_inj
  rw [map_zero]
  ext x
  obtain ⟨b, hb⟩ := exists_smul_eq B x x₀
  have hx : x = b⁻¹ • x₀ := by rw [← hb, inv_smul_smul]
  rw [Pi.zero_apply, hx, ← hφ_equiv b f x₀, hf b, map_smul, Pi.smul_apply, hf0, smul_zero]

/-- Under an injective `B`-equivariant `K`-algebra embedding `φ : A →ₐ[K] (X → K)` over a
pretransitive left `B`-set `X` with base point `x₀`, every `B`-semi-invariant weight subspace
`A_χ^{(B)}` is finite-dimensional over `K`. -/
theorem finite_semiInvariantSubmodule_of_equivariant_injective (x₀ : X) (φ : A →ₐ[K] (X → K))
    (hφ_inj : Function.Injective φ)
    (hφ_equiv : ∀ (b : B) (a : A) (x : X), φ (b • a) x = φ a (b⁻¹ • x))
    (χ : B →* Kˣ) :
    Module.Finite K (semiInvariantSubmodule K (B := B) (M := A) χ) :=
  Module.Finite.of_injective (semiInvariantEvalLinearMap x₀ φ χ)
    (semiInvariantEvalLinearMap_injective x₀ φ hφ_inj hφ_equiv χ)

/-- Under an injective `B`-equivariant `K`-algebra embedding `φ : A →ₐ[K] (X → K)` over a
pretransitive left `B`-set `X` with base point `x₀`, every `B`-semi-invariant weight subspace
`A_χ^{(B)}` has `K`-dimension at most `1`. -/
theorem finrank_semiInvariantSubmodule_le_one_of_equivariant_injective (x₀ : X)
    (φ : A →ₐ[K] (X → K)) (hφ_inj : Function.Injective φ)
    (hφ_equiv : ∀ (b : B) (a : A) (x : X), φ (b • a) x = φ a (b⁻¹ • x))
    (χ : B →* Kˣ) :
    Module.finrank K (semiInvariantSubmodule K (B := B) (M := A) χ) ≤ 1 :=
  (LinearMap.finrank_le_finrank_of_injective
    (semiInvariantEvalLinearMap_injective x₀ φ hφ_inj hφ_equiv χ)).trans_eq (Module.finrank_self K)

/-- If `A_χ^{(B)} ≠ ⊥` under an injective `B`-equivariant `K`-algebra embedding into `X → K` over a
pretransitive left `B`-set `X` with base point `x₀`, then the stabilizer `MulAction.stabilizer B x₀`
is contained in `χ.ker`. -/
theorem stabilizer_le_ker_of_semiInvariantSubmodule_ne_bot (x₀ : X) (φ : A →ₐ[K] (X → K))
    (hφ_inj : Function.Injective φ)
    (hφ_equiv : ∀ (b : B) (a : A) (x : X), φ (b • a) x = φ a (b⁻¹ • x))
    {χ : B →* Kˣ} (hχ : semiInvariantSubmodule K (B := B) (M := A) χ ≠ ⊥) :
    stabilizer B x₀ ≤ χ.ker := by
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).mp hχ
  have heval_ne : φ f x₀ ≠ 0 := by
    intro h0
    have hsub : (⟨f, hf⟩ : semiInvariantSubmodule K χ) = 0 :=
      semiInvariantEvalLinearMap_injective x₀ φ hφ_inj hφ_equiv χ (by simpa using h0)
    exact hf0 (congrArg Subtype.val hsub)
  intro h hh
  rw [mem_stabilizer_iff] at hh
  have hh_inv : h⁻¹ • x₀ = x₀ := by rw [inv_smul_eq_iff, hh]
  have hscalar : (χ h : K) * φ f x₀ = 1 * φ f x₀ := by
    calc
      (χ h : K) * φ f x₀ = φ ((χ h : K) • f) x₀ := by simp
      _ = φ (h • f) x₀ := by rw [hf h]
      _ = φ f (h⁻¹ • x₀) := hφ_equiv h f x₀
      _ = 1 * φ f x₀ := by rw [hh_inv, one_mul]
  rw [MonoidHom.mem_ker]
  exact Units.ext (mul_right_cancel₀ heval_ne hscalar)

attribute [local instance] contravariantFunMulSemiringAction contravariantFunSMulCommClass in
/-- On the full contravariant function algebra `X → K` of a pretransitive left `B`-set `X` with
base point `x₀`, `semiInvariantSubmodule K (M := X → K) χ ≠ ⊥` holds if and only if
`MulAction.stabilizer B x₀ ≤ χ.ker`. -/
theorem contravariantFun_semiInvariantSubmodule_ne_bot_iff (x₀ : X) (χ : B →* Kˣ) :
    semiInvariantSubmodule K (B := B) (M := X → K) χ ≠ ⊥ ↔ stabilizer B x₀ ≤ χ.ker := by
  refine ⟨stabilizer_le_ker_of_semiInvariantSubmodule_ne_bot x₀ (AlgHom.id K (X → K))
    Function.injective_id (fun _ _ _ ↦ rfl), fun hstab ↦ ?_⟩
  classical
  let g : X → K := fun x ↦ ((χ (Classical.choose (exists_smul_eq B x₀ x)))⁻¹ : Kˣ)
  have hg_orb : ∀ b : B, g (b • x₀) = ((χ b)⁻¹ : Kˣ) := by
    intro b
    set b₁ := Classical.choose (exists_smul_eq B x₀ (b • x₀))
    have hb₁ : b₁ • x₀ = b • x₀ := Classical.choose_spec (exists_smul_eq B x₀ (b • x₀))
    have hmem : b₁⁻¹ * b ∈ stabilizer B x₀ := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hb₁]
    have hker : χ (b₁⁻¹ * b) = 1 := hstab hmem
    rw [map_mul, map_inv, inv_mul_eq_one] at hker
    simp [g, b₁, hker]
  have hg_mem : g ∈ semiInvariantSubmodule K (B := B) (M := X → K) χ := by
    intro h
    ext x
    obtain ⟨b, rfl⟩ := exists_smul_eq B x₀ x
    calc
      (h • g) (b • x₀) = g ((h⁻¹ * b) • x₀) := by rw [contravariantFun_smul_apply, mul_smul]
      _ = ((χ (h⁻¹ * b))⁻¹ : Kˣ) := hg_orb (h⁻¹ * b)
      _ = (χ h : K) * ((χ b)⁻¹ : Kˣ) := by
        rw [map_mul, map_inv, mul_inv_rev, inv_inv, Units.val_mul, mul_comm]
      _ = ((χ h : K) • g) (b • x₀) := by rw [Pi.smul_apply, smul_eq_mul, hg_orb b]
  have hg_ne : g ≠ 0 := by
    intro hg0
    have h1 : g ((1 : B) • x₀) = 0 := by simp [hg0]
    rw [hg_orb 1, map_one, inv_one, Units.val_one] at h1
    exact one_ne_zero h1
  exact (Submodule.ne_bot_iff _).mpr ⟨g, hg_mem, hg_ne⟩

/-- Under an injective `B`-equivariant `K`-algebra embedding `φ : A →ₐ[K] (X → K)` on a
pretransitive left `B`-set `X` with base point `x₀`, the weight set `semiInvariantWeightSet K B A`
forms a submonoid of `B →* Kˣ`. -/
def semiInvariantWeightSubmonoid (x₀ : X) (φ : A →ₐ[K] (X → K))
    (hφ_inj : Function.Injective φ)
    (hφ_equiv : ∀ (b : B) (a : A) (x : X), φ (b • a) x = φ a (b⁻¹ • x)) :
    Submonoid (B →* Kˣ) where
  carrier := semiInvariantWeightSet K B A
  one_mem' := by
    rw [mem_semiInvariantWeightSet_iff_exists_ne_zero]
    refine ⟨1, one_mem_semiInvariantSubmodule_one, ?_⟩
    intro h1
    have h0 : φ 1 x₀ = 0 := by rw [h1, map_zero, Pi.zero_apply]
    rw [map_one, Pi.one_apply] at h0
    exact one_ne_zero h0
  mul_mem' := by
    intro χ₁ χ₂ h₁ h₂
    obtain ⟨f₁, hf₁, hf₁0⟩ := mem_semiInvariantWeightSet_iff_exists_ne_zero.mp h₁
    obtain ⟨f₂, hf₂, hf₂0⟩ := mem_semiInvariantWeightSet_iff_exists_ne_zero.mp h₂
    have hev₁ : φ f₁ x₀ ≠ 0 := fun h0 ↦ hf₁0 <| congrArg Subtype.val <|
      @semiInvariantEvalLinearMap_injective K B X A _ _ _ _ _ _ _ _ x₀ φ hφ_inj hφ_equiv χ₁
        ⟨f₁, hf₁⟩ 0 (by simpa using h0)
    have hev₂ : φ f₂ x₀ ≠ 0 := fun h0 ↦ hf₂0 <| congrArg Subtype.val <|
      @semiInvariantEvalLinearMap_injective K B X A _ _ _ _ _ _ _ _ x₀ φ hφ_inj hφ_equiv χ₂
        ⟨f₂, hf₂⟩ 0 (by simpa using h0)
    rw [mem_semiInvariantWeightSet_iff_exists_ne_zero]
    refine ⟨f₁ * f₂, mul_mem_semiInvariantSubmodule hf₁ hf₂, ?_⟩
    intro hmul
    have hprod : φ (f₁ * f₂) x₀ = 0 := by rw [hmul, map_zero, Pi.zero_apply]
    rw [map_mul, Pi.mul_apply] at hprod
    exact mul_ne_zero hev₁ hev₂ hprod

/-- Coercing `semiInvariantWeightSubmonoid x₀ φ hφ_inj hφ_equiv` to a set yields
`semiInvariantWeightSet K B A`. -/
@[simp]
theorem coe_semiInvariantWeightSubmonoid (x₀ : X) (φ : A →ₐ[K] (X → K))
    (hφ_inj : Function.Injective φ)
    (hφ_equiv : ∀ (b : B) (a : A) (x : X), φ (b • a) x = φ a (b⁻¹ • x)) :
    (semiInvariantWeightSubmonoid x₀ φ hφ_inj hφ_equiv : Set (B →* Kˣ)) =
      semiInvariantWeightSet K B A :=
  rfl

/-- A character `χ : B →* Kˣ` belongs to `semiInvariantWeightSubmonoid x₀ φ hφ_inj hφ_equiv` if
and only if `semiInvariantSubmodule K (B := B) (M := A) χ ≠ ⊥`. -/
@[simp, grind =]
theorem mem_semiInvariantWeightSubmonoid_iff (x₀ : X) (φ : A →ₐ[K] (X → K))
    (hφ_inj : Function.Injective φ)
    (hφ_equiv : ∀ (b : B) (a : A) (x : X), φ (b • a) x = φ a (b⁻¹ • x)) {χ : B →* Kˣ} :
    χ ∈ semiInvariantWeightSubmonoid x₀ φ hφ_inj hφ_equiv ↔
      semiInvariantSubmodule K (B := B) (M := A) χ ≠ ⊥ :=
  Iff.rfl

end OpenOrbitMultiplicityOne

/-! ### 3. standard Lean axioms `[Nontrivial]` witnesses -/

section Witnesses

/-- Positive membership witness for `semiInvariantSubmodule` on `ℚ`: under the canonical left
action of `ℚˣ` on `ℚ`, `1 : ℚ` has nontrivial weight `MonoidHom.id ℚˣ`. -/
theorem one_mem_semiInvariantSubmodule_id_rat :
    (1 : ℚ) ∈ semiInvariantSubmodule ℚ (B := ℚˣ) (MonoidHom.id ℚˣ) := by
  rw [mem_semiInvariantSubmodule_iff]
  intro u
  simp [Units.smul_def]

/-- Non-vacuity witness: the `MonoidHom.id ℚˣ` weight submodule of `ℚ` under `ℚˣ` is nonzero. -/
theorem semiInvariantSubmodule_id_rat_ne_bot :
    semiInvariantSubmodule ℚ (B := ℚˣ) (M := ℚ) (MonoidHom.id ℚˣ) ≠ ⊥ :=
  (Submodule.ne_bot_iff _).mpr ⟨1, one_mem_semiInvariantSubmodule_id_rat, one_ne_zero⟩

/-- Negative membership witness for `semiInvariantSubmodule` on `ℚ`: under the canonical left
action of `ℚˣ` on `ℚ`, `1 : ℚ` is not fixed (does not have trivial weight `1`). -/
theorem one_not_mem_semiInvariantSubmodule_one_rat :
    (1 : ℚ) ∉ semiInvariantSubmodule ℚ (B := ℚˣ) (1 : ℚˣ →* ℚˣ) := by
  rw [mem_semiInvariantSubmodule_iff]
  intro h
  have hneg : ((-1 : ℚˣ) : ℚ) * (1 : ℚ) = ((1 : ℚˣ) : ℚ) * (1 : ℚ) := by
    simpa [Units.smul_def, MonoidHom.one_apply] using h (-1 : ℚˣ)
  norm_num at hneg

/-- Non-tautology witness: the trivial-weight submodule of `ℚ` under `ℚˣ` is `⊥`. -/
theorem semiInvariantSubmodule_one_rat_eq_bot :
    semiInvariantSubmodule ℚ (B := ℚˣ) (M := ℚ) (1 : ℚˣ →* ℚˣ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro q hq
  have hneg : -q = q := by simpa [Units.smul_def] using hq (-1 : ℚˣ)
  have h2 : q + q = 0 := (congrArg (· + q) hneg.symm).trans (neg_add_cancel q)
  have h2' : (2 : ℚ) * q = 0 := by rw [two_mul]; exact h2
  exact (mul_eq_zero.mp h2').resolve_left (by norm_num)

private lemma permFinTwo_cases (σ : Equiv.Perm (Fin 2)) :
    (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
  have h : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  exact h (σ 0) (σ 1) (fun heq ↦ absurd (σ.injective heq) (by decide))

/-- The sign character `Equiv.Perm (Fin 2) →* ℚˣ` sending `id ↦ 1` and `Equiv.swap 0 1 ↦ -1`. -/
def permFinTwoSignChar : Equiv.Perm (Fin 2) →* ℚˣ where
  toFun σ := if σ 0 = 0 then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    rcases permFinTwo_cases σ with ⟨hσ0, hσ1⟩ | ⟨hσ0, hσ1⟩ <;>
      rcases permFinTwo_cases τ with ⟨hτ0, _⟩ | ⟨hτ0, _⟩ <;>
      simp [Equiv.Perm.mul_apply, hσ0, hσ1, hτ0]

/-- Evaluation formula for `permFinTwoSignChar`. -/
@[simp, grind =]
theorem permFinTwoSignChar_apply (σ : Equiv.Perm (Fin 2)) :
    permFinTwoSignChar σ = if σ 0 = 0 then 1 else -1 :=
  rfl

/-- `permFinTwoSignChar` is nontrivial (distinct from the trivial character `1`). -/
theorem permFinTwoSignChar_ne_one : permFinTwoSignChar ≠ 1 := by
  intro h
  have hval : (-1 : ℚ) = 1 := by
    simpa using congrArg (fun χ : Equiv.Perm (Fin 2) →* ℚˣ ↦ (χ (Equiv.swap 0 1) : ℚ)) h
  norm_num at hval

section PermFinTwoWitnesses

attribute [local instance] contravariantFunMulSemiringAction contravariantFunSMulCommClass

/-- Positive membership witness for `semiInvariantSubmodule` under a nontrivial `MulSemiringAction`:
on `Fin 2 → ℚ` with the contravariant `Equiv.Perm (Fin 2)`-action, the alternating function
`i ↦ if i = 0 then 1 else -1` lies in the weight submodule of `permFinTwoSignChar`. -/
theorem altFunFinTwo_mem_semiInvariantSubmodule_sign :
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℚ) else -1) ∈
      semiInvariantSubmodule ℚ (B := Equiv.Perm (Fin 2)) permFinTwoSignChar := by
  rw [mem_semiInvariantSubmodule_iff]
  intro σ
  ext i
  rw [contravariantFun_smul_apply, Pi.smul_apply, smul_eq_mul, permFinTwoSignChar_apply]
  rcases permFinTwo_cases σ with ⟨hσ0, hσ1⟩ | ⟨hσ0, hσ1⟩
  · have hσinv0 : σ⁻¹ 0 = 0 := σ.injective (by simp [hσ0])
    have hσinv1 : σ⁻¹ 1 = 1 := σ.injective (by simp [hσ1])
    fin_cases i <;> simp [hσ0, hσinv0, hσinv1]
  · have hσinv0 : σ⁻¹ 0 = 1 := σ.injective (by simp [hσ1])
    have hσinv1 : σ⁻¹ 1 = 0 := σ.injective (by simp [hσ0])
    fin_cases i <;> simp [hσ0, hσinv0, hσinv1]

/-- Positive `semiInvariantWeightSet` witness for a nontrivial character: `permFinTwoSignChar`
belongs to `semiInvariantWeightSet ℚ (Equiv.Perm (Fin 2)) (Fin 2 → ℚ)`. -/
theorem permFinTwoSignChar_mem_semiInvariantWeightSet :
    permFinTwoSignChar ∈ semiInvariantWeightSet ℚ (Equiv.Perm (Fin 2)) (Fin 2 → ℚ) := by
  rw [mem_semiInvariantWeightSet_iff_exists_ne_zero]
  refine ⟨fun i : Fin 2 ↦ if i = 0 then (1 : ℚ) else -1,
    altFunFinTwo_mem_semiInvariantSubmodule_sign, ?_⟩
  intro h0
  have := congrFun h0 0
  simp at this

/-- Positive `semiInvariantWeightSet` witness for the trivial character on `Fin 2 → ℚ` under
`Equiv.Perm (Fin 2)`. -/
theorem one_mem_semiInvariantWeightSet_permFinTwo :
    (1 : Equiv.Perm (Fin 2) →* ℚˣ) ∈ semiInvariantWeightSet ℚ (Equiv.Perm (Fin 2)) (Fin 2 → ℚ) := by
  rw [mem_semiInvariantWeightSet_iff_exists_ne_zero]
  exact ⟨1, one_mem_semiInvariantSubmodule_one, one_ne_zero⟩

/-- Negative membership witness under a nontrivial `MulSemiringAction`: the alternating function
on `Fin 2 → ℚ` does not belong to the trivial-weight submodule under `Equiv.Perm (Fin 2)`. -/
theorem altFunFinTwo_not_mem_semiInvariantSubmodule_one :
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℚ) else -1) ∉
      semiInvariantSubmodule ℚ (B := Equiv.Perm (Fin 2)) (1 : Equiv.Perm (Fin 2) →* ℚˣ) := by
  rw [mem_semiInvariantSubmodule_iff]
  intro h
  have h0 : (-1 : ℚ) = 1 := by
    simpa [contravariantFun_smul_apply] using congrFun (h (Equiv.swap 0 1)) 0
  norm_num at h0

/-- Negative membership witness: the constant function `1 : Fin 2 → ℚ` does not have nontrivial
weight `permFinTwoSignChar` under `Equiv.Perm (Fin 2)`. -/
theorem one_not_mem_semiInvariantSubmodule_permFinTwoSignChar :
    (1 : Fin 2 → ℚ) ∉
      semiInvariantSubmodule ℚ (B := Equiv.Perm (Fin 2)) permFinTwoSignChar := by
  rw [mem_semiInvariantSubmodule_iff]
  intro h
  have h0 : (1 : ℚ) = -1 := by
    simpa [contravariantFun_smul_apply] using congrFun (h (Equiv.swap 0 1)) 0
  norm_num at h0

end PermFinTwoWitnesses

private lemma permFinThree_cases (σ : Equiv.Perm (Fin 3)) :
    (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨
    (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨
    (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨
    (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
    (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨
    (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by
  have h : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨
      (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨
      (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by
    decide
  exact h (σ 0) (σ 1) (σ 2)
    (fun heq ↦ absurd (σ.injective heq) (by decide))
    (fun heq ↦ absurd (σ.injective heq) (by decide))
    (fun heq ↦ absurd (σ.injective heq) (by decide))

/-- The sign character `Equiv.Perm (Fin 3) →* ℚˣ` sending even permutations to `1` and odd
permutations to `-1`. -/
def permFinThreeSignChar : Equiv.Perm (Fin 3) →* ℚˣ where
  toFun σ :=
    if (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0) then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    rcases permFinThree_cases σ with ⟨hσ0, hσ1, hσ2⟩ | ⟨hσ0, hσ1, hσ2⟩ | ⟨hσ0, hσ1, hσ2⟩ |
      ⟨hσ0, hσ1, hσ2⟩ | ⟨hσ0, hσ1, hσ2⟩ | ⟨hσ0, hσ1, hσ2⟩ <;>
    rcases permFinThree_cases τ with ⟨hτ0, hτ1, _⟩ | ⟨hτ0, hτ1, _⟩ | ⟨hτ0, hτ1, _⟩ |
      ⟨hτ0, hτ1, _⟩ | ⟨hτ0, hτ1, _⟩ | ⟨hτ0, hτ1, _⟩ <;>
    simp [Equiv.Perm.mul_apply, hσ0, hσ1, hσ2, hτ0, hτ1]

/-- Evaluation formula for `permFinThreeSignChar`. -/
@[simp, grind =]
theorem permFinThreeSignChar_apply (σ : Equiv.Perm (Fin 3)) :
    permFinThreeSignChar σ =
      if (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0) then 1 else -1 :=
  rfl

/-- `permFinThreeSignChar` evaluates to `-1` on the transposition `Equiv.swap 1 2`. -/
theorem permFinThreeSignChar_swap_one_two :
    permFinThreeSignChar (Equiv.swap (1 : Fin 3) 2) = -1 := by
  have h0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have h1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  simp [h0, h1]

/-- `permFinThreeSignChar` is nontrivial (distinct from the trivial character `1`). -/
theorem permFinThreeSignChar_ne_one : permFinThreeSignChar ≠ 1 := by
  intro h
  have hval := congrArg (fun χ : Equiv.Perm (Fin 3) →* ℚˣ ↦ (χ (Equiv.swap (1 : Fin 3) 2) : ℚ)) h
  rw [permFinThreeSignChar_swap_one_two, MonoidHom.one_apply, Units.val_neg, Units.val_one] at hval
  norm_num at hval

section PermFinThreeWitnesses

attribute [local instance] contravariantFunMulSemiringAction contravariantFunSMulCommClass

/-- Positive `semiInvariantWeightSet` witness on `Fin 3 → ℚ` under the contravariant
`Equiv.Perm (Fin 3)`-action: the trivial character `1` belongs to the weight set. -/
theorem one_mem_semiInvariantWeightSet_permFinThree :
    (1 : Equiv.Perm (Fin 3) →* ℚˣ) ∈ semiInvariantWeightSet ℚ (Equiv.Perm (Fin 3)) (Fin 3 → ℚ) := by
  rw [mem_semiInvariantWeightSet_iff_exists_ne_zero]
  exact ⟨1, one_mem_semiInvariantSubmodule_one, one_ne_zero⟩

/-- Negative `semiInvariantWeightSet` witness under a nontrivial transitive `MulSemiringAction`:
on `Fin 3 → ℚ` under `Equiv.Perm (Fin 3)`, the stabilizer of `0` contains `Equiv.swap 1 2`, on
which `permFinThreeSignChar` evaluates to `-1 ≠ 1`, so `permFinThreeSignChar` is excluded from
`semiInvariantWeightSet ℚ (Equiv.Perm (Fin 3)) (Fin 3 → ℚ)`. -/
theorem permFinThreeSignChar_not_mem_semiInvariantWeightSet :
    permFinThreeSignChar ∉ semiInvariantWeightSet ℚ (Equiv.Perm (Fin 3)) (Fin 3 → ℚ) := by
  rw [mem_semiInvariantWeightSet_iff,
    contravariantFun_semiInvariantSubmodule_ne_bot_iff (0 : Fin 3)]
  intro hstab
  have hmem : Equiv.swap (1 : Fin 3) 2 ∈ stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
    rw [mem_stabilizer_iff]
    decide
  have hker : permFinThreeSignChar (Equiv.swap (1 : Fin 3) 2) = 1 := hstab hmem
  rw [permFinThreeSignChar_swap_one_two] at hker
  have hval := congrArg (Units.val : ℚˣ → ℚ) hker
  norm_num at hval

/-- The `permFinThreeSignChar`-weight submodule of `Fin 3 → ℚ` under the contravariant
`Equiv.Perm (Fin 3)`-action is `⊥`. -/
theorem semiInvariantSubmodule_permFinThreeSignChar_eq_bot :
    semiInvariantSubmodule ℚ (B := Equiv.Perm (Fin 3)) (M := Fin 3 → ℚ)
      permFinThreeSignChar = ⊥ := by
  by_contra hne
  exact permFinThreeSignChar_not_mem_semiInvariantWeightSet
    (mem_semiInvariantWeightSet_iff.mpr hne)

end PermFinThreeWitnesses

end Witnesses

end MulAction
