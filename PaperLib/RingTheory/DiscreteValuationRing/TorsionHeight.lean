/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Torsion Exponent, Divisibility Height, and Finite-Height Modules over DVRs

This module develops the divisibility and torsion filtrations associated with an element `p` of a
commutative (semi)ring `R` acting on an `R`-module `M`, specialized to uniformizers of discrete
valuation rings:

1. **Uniformizer factorization, extended multiplicity, and `p`-power torsion**: monotonicity and
   directed supremum characterization of `p ^ k`-torsion submodules (`Module.IsTorsion' M
   (Submonoid.powers p)`), unit-power factorization in a discrete valuation ring, agreement of
   `emultiplicity p α` with `IsDiscreteValuationRing.addVal R α`, invertibility of `1 - γ * p ^ t`
   and `1 - p ^ t * γ` (`t ≥ 1`), and equivalence of `Module.IsTorsion R M` with `p`-power torsion.
2. **Filtered height-exponent submodules, `p`-exponent, and `p`-height**: the submodules
   `M^s_k = p^s M ⊓ M[p^k]` (`Submodule.pHeightExpSubmodule`), the `p`-exponent `Module.pExponent`
   (bridged to `Submodule.pOrder`), the `p`-height `Module.pHeight` and relative `p`-height
   `Submodule.pHeightRelative` valued in `ℕ∞`, their invariance under units and `R`-linear
   equivalences, and their ultrametric inequalities.
3. **Finite `p`-height (`p`-reduced) modules**: `Module.HasFinitePHeight`, its equivalence with
   vanishing intersection `⨅ s, p^s M = ⊥` and `(p)`-adic Hausdorffness
   `IsHausdorff (Ideal.span {p}) M`, sufficient condition from bounded divisibility `p^m M = ⊥`, and
   nontrivial positive and negative witnesses on `ZMod 2`.

## Main declarations

* `Module.isTorsion'_powers_iff_iSup_torsionBy_eq_top`,
  `IsDiscreteValuationRing.exists_eq_pow_mul_unit_of_irreducible`,
  `IsDiscreteValuationRing.emultiplicity_eq_addVal`,
  `Module.isTorsion_iff_isTorsion'_powers`: supremum characterization of `p`-power torsion,
  unit-power factorization, multiplicity-valuation agreement, and equivalence of DVR torsion with
  `p`-power torsion.
* `Submodule.pHeightExpSubmodule`, `LinearEquiv.map_pHeightExpSubmodule`: the bigraded family
  `M^s_k = (p ^ s • ⊤) ⊓ Submodule.torsionBy R M (p ^ k)` and its `R`-linear invariance.
* `Module.pExponent`, `Module.pExponent_eq_pOrder`, `LinearEquiv.pExponent_apply`: element
  `p`-exponent, agreement with `Submodule.pOrder` on `p`-power torsion modules, and ultrametricity.
* `Module.pHeight`, `Submodule.pHeightRelative`, `LinearEquiv.pHeight_apply`,
  `LinearEquiv.pHeightRelative_map`: element `p`-height and relative submodule `p`-height in `ℕ∞`.
* `Module.HasFinitePHeight`, `Module.hasFinitePHeight_iff_iInf_pPow_smul_top_eq_bot`,
  `Module.hasFinitePHeight_iff_isHausdorff`, `LinearEquiv.hasFinitePHeight_iff`: finite `p`-height
  (`p`-reduced) modules and equivalence with `(p)`-adic Hausdorffness.
-/

@[expose] public section

/-! ### Uniformizer factorization, extended multiplicity, and `p`-power torsion -/

section SemiringPowerTorsion

variable {R : Type*} [CommSemiring R]

/-- For any `p ∈ R` and `R`-module `M`, the `p ^ k`-torsion filtration
`k ↦ Submodule.torsionBy R M (p ^ k)` is monotone. -/
theorem Submodule.torsionBy_pPow_mono (p : R) (M : Type*) [AddCommMonoid M] [Module R M] :
    Monotone (fun k : ℕ ↦ Submodule.torsionBy R M (p ^ k)) := by
  intro a b hab x hx
  rw [Submodule.mem_torsionBy_iff] at hx ⊢
  rw [← Nat.sub_add_cancel hab, pow_add, mul_smul, hx, smul_zero]

variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- An `R`-module `M` is `p`-power torsion (`Module.IsTorsion' M (Submonoid.powers p)`) if and only
if the supremum `⨆ k : ℕ, Submodule.torsionBy R M (p ^ k)` equals `⊤`. -/
theorem Module.isTorsion'_powers_iff_iSup_torsionBy_eq_top (p : R) :
    Module.IsTorsion' M (Submonoid.powers p) ↔
      (⨆ k : ℕ, Submodule.torsionBy R M (p ^ k)) = ⊤ := by
  rw [Submodule.eq_top_iff', Submodule.isTorsion'_powers_iff]
  refine forall_congr' fun x ↦ ?_
  rw [Submodule.mem_iSup_of_directed _ (Submodule.torsionBy_pPow_mono p M).directed_le]
  simp

end SemiringPowerTorsion

section DVRUniformizerAndTorsion

open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- In a discrete valuation ring `R` with irreducible uniformizer `p`, every nonzero `α ∈ R`
factors as `α = p ^ s * γ` for some `s : ℕ` and unit `γ ∈ R`. -/
theorem IsDiscreteValuationRing.exists_eq_pow_mul_unit_of_irreducible {p α : R}
    (hp : Irreducible p) (hα : α ≠ 0) : ∃ (s : ℕ) (γ : R), IsUnit γ ∧ α = p ^ s * γ := by
  obtain ⟨s, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hα hp
  exact ⟨s, u, u.isUnit, mul_comm _ _⟩

/-- In a discrete valuation ring `R` with irreducible uniformizer `p`, the extended multiplicity
`emultiplicity p α` agrees with the additive valuation `IsDiscreteValuationRing.addVal R α` for
every `α ∈ R`. -/
theorem IsDiscreteValuationRing.emultiplicity_eq_addVal {p : R} (hp : Irreducible p) (α : R) :
    emultiplicity p α = IsDiscreteValuationRing.addVal R α := by
  rw [IsDiscreteValuationRing.addVal, multiplicity_addValuation_apply]
  exact emultiplicity_eq_of_associated_left
    (IsDiscreteValuationRing.associated_of_irreducible R hp
      (Classical.choose_spec (IsDiscreteValuationRing.exists_prime R)).irreducible).symm

/-- In a discrete valuation ring `R` with irreducible uniformizer `p`, `emultiplicity p 1 = 0`. -/
theorem IsDiscreteValuationRing.emultiplicity_one {p : R} (hp : Irreducible p) :
    emultiplicity p 1 = 0 :=
  (emultiplicity_eq_addVal hp 1).trans IsDiscreteValuationRing.addVal_one

/-- In a discrete valuation ring `R` with irreducible uniformizer `p`, `emultiplicity p p = 1`. -/
theorem IsDiscreteValuationRing.emultiplicity_self {p : R} (hp : Irreducible p) :
    emultiplicity p p = 1 :=
  (emultiplicity_eq_addVal hp p).trans (IsDiscreteValuationRing.addVal_uniformizer hp)

/-- In a discrete valuation ring `R` with irreducible uniformizer `p`, `emultiplicity p (p ^ s * γ)
= s` for every unit `γ ∈ R` and `s : ℕ`. -/
theorem IsDiscreteValuationRing.emultiplicity_pow_mul_of_isUnit {p γ : R} (hp : Irreducible p)
    (hγ : IsUnit γ) (s : ℕ) : emultiplicity p (p ^ s * γ) = (s : ℕ∞) := by
  rcases hγ with ⟨u, rfl⟩
  rw [emultiplicity_eq_addVal hp, mul_comm, IsDiscreteValuationRing.addVal_def' u hp s]

/-- In a discrete valuation ring `R` with irreducible uniformizer `p`, `emultiplicity p (γ * p ^ s)
= s` for every unit `γ ∈ R` and `s : ℕ`. -/
theorem IsDiscreteValuationRing.emultiplicity_mul_pow_of_isUnit {p γ : R} (hp : Irreducible p)
    (hγ : IsUnit γ) (s : ℕ) : emultiplicity p (γ * p ^ s) = (s : ℕ∞) := by
  rcases hγ with ⟨u, rfl⟩
  rw [emultiplicity_eq_addVal hp, IsDiscreteValuationRing.addVal_def' u hp s]

/-- In a discrete valuation ring `R` with irreducible uniformizer `p`, extended multiplicity is
additive on products: `emultiplicity p (α * β) = emultiplicity p α + emultiplicity p β`. -/
theorem IsDiscreteValuationRing.emultiplicity_mul {p : R} (hp : Irreducible p) (α β : R) :
    emultiplicity p (α * β) = emultiplicity p α + emultiplicity p β := by
  rw [emultiplicity_eq_addVal hp, emultiplicity_eq_addVal hp, emultiplicity_eq_addVal hp,
    IsDiscreteValuationRing.addVal_mul]

/-- In a discrete valuation ring `R` with irreducible uniformizer `p`, extended multiplicity
satisfies `min (emultiplicity p α) (emultiplicity p β) ≤ emultiplicity p (α + β)`. -/
theorem IsDiscreteValuationRing.min_emultiplicity_le_emultiplicity_add {p : R} (hp : Irreducible p)
    (α β : R) : min (emultiplicity p α) (emultiplicity p β) ≤ emultiplicity p (α + β) := by
  rw [emultiplicity_eq_addVal hp, emultiplicity_eq_addVal hp, emultiplicity_eq_addVal hp]
  exact IsDiscreteValuationRing.addVal_add

/-- In a discrete valuation ring `R` with irreducible uniformizer `p`, `1 - γ * p ^ t` is a unit
for every `γ ∈ R` and `1 ≤ t`. -/
theorem IsDiscreteValuationRing.isUnit_one_sub_mul_pow_of_irreducible {p : R} (hp : Irreducible p)
    (γ : R) {t : ℕ} (ht : 1 ≤ t) : IsUnit (1 - γ * p ^ t) := by
  have hp_max : p ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal p).mpr hp.not_isUnit
  have hpt_max : γ * p ^ t ∈ IsLocalRing.maximalIdeal R := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp ht)
    rw [pow_succ, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ hp_max
  exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
    ((IsLocalRing.mem_maximalIdeal _).mp hpt_max)

/-- In a discrete valuation ring `R` with irreducible uniformizer `p`, `1 - p ^ t * γ` is a unit
for every `γ ∈ R` and `1 ≤ t`. -/
theorem IsDiscreteValuationRing.isUnit_one_sub_pow_mul_of_irreducible {p : R} (hp : Irreducible p)
    (γ : R) {t : ℕ} (ht : 1 ≤ t) : IsUnit (1 - p ^ t * γ) :=
  mul_comm (p ^ t) γ ▸ isUnit_one_sub_mul_pow_of_irreducible hp γ ht

/-- Over a discrete valuation ring `R` with irreducible uniformizer `p`, an `R`-module `M` is
torsion (`Module.IsTorsion R M`) if and only if it is `p`-power torsion
(`Module.IsTorsion' M (Submonoid.powers p)`). -/
theorem Module.isTorsion_iff_isTorsion'_powers {M : Type*} [AddCommMonoid M] [Module R M] {p : R}
    (hp : Irreducible p) : Module.IsTorsion R M ↔ Module.IsTorsion' M (Submonoid.powers p) := by
  rw [Submodule.isTorsion'_powers_iff]
  refine ⟨fun hT x ↦ ?_, fun hP x ↦ ?_⟩
  · obtain ⟨⟨a, ha⟩, hax⟩ := @hT x
    obtain ⟨k, u, rfl⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero ha) hp
    have hux : (u : R) • (p ^ k) • x = 0 := by rwa [← mul_smul]
    exact ⟨k, by simpa using congr_arg ((↑u⁻¹ : R) • ·) hux⟩
  · obtain ⟨k, hk⟩ := hP x
    exact ⟨⟨p ^ k, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hp.ne_zero)⟩, hk⟩

end DVRUniformizerAndTorsion

/-! ### Divisibility submodules and filtered height-exponent submodules -/

section DivisibilitySubmodules

open scoped Pointwise

variable {R : Type*} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]

/-- An element `x ∈ M` lies in the divisibility submodule `(p ^ s) • ⊤` if and only if
`(p ^ s) • y = x` for some `y ∈ M`. -/
lemma Submodule.mem_pPow_smul_top_iff {p : R} {s : ℕ} {x : M} :
    x ∈ (p ^ s) • (⊤ : Submodule R M) ↔ ∃ y : M, (p ^ s) • y = x := by
  simp [Submodule.mem_smul_pointwise_iff_exists]

/-- For a submodule `W ≤ M`, an element `x ∈ M` lies in `(p ^ n) • W` if and only if
`(p ^ n) • w = x` for some `w ∈ W`. -/
lemma Submodule.mem_pPow_smul_iff {p : R} {n : ℕ} {W : Submodule R M} {x : M} :
    x ∈ (p ^ n) • W ↔ ∃ w ∈ W, (p ^ n) • w = x :=
  Submodule.mem_smul_pointwise_iff_exists x (p ^ n) W

end DivisibilitySubmodules

section HeightExponentSubmodules

open scoped Pointwise

variable {R : Type*} [CommSemiring R] (p : R) (M : Type*) [AddCommMonoid M] [Module R M]

/-- At exponent `0`, the divisibility submodule `(p ^ 0) • ⊤` is `⊤`. -/
theorem Submodule.pPow_smul_top_zero : (p ^ 0) • (⊤ : Submodule R M) = ⊤ := by simp

/-- The divisibility filtration `s ↦ (p ^ s) • (⊤ : Submodule R M)` is antitone. -/
theorem Submodule.pPow_smul_top_anti : Antitone (fun s : ℕ ↦ (p ^ s) • (⊤ : Submodule R M)) := by
  intro a b hab x hx
  rw [Submodule.mem_pPow_smul_top_iff] at hx ⊢
  rcases hx with ⟨y, rfl⟩
  exact ⟨(p ^ (b - a)) • y, by rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hab]⟩

/-- At exponent `0`, the torsion submodule `Submodule.torsionBy R M (p ^ 0)` is `⊥`. -/
theorem Submodule.torsionBy_pPow_zero : Submodule.torsionBy R M (p ^ 0) = ⊥ := by ext x; simp

/-- Filtered height-exponent submodule `M^s_k = ((p ^ s) • ⊤) ⊓ Submodule.torsionBy R M (p ^ k)`
consisting of `p ^ k`-torsion elements of `M` divisible by `p ^ s`. -/
def Submodule.pHeightExpSubmodule (s k : ℕ) : Submodule R M :=
  (p ^ s) • (⊤ : Submodule R M) ⊓ Submodule.torsionBy R M (p ^ k)

/-- Definitional unfolding of `Submodule.pHeightExpSubmodule`. -/
lemma Submodule.pHeightExpSubmodule_def (s k : ℕ) :
    Submodule.pHeightExpSubmodule p M s k =
      (p ^ s) • (⊤ : Submodule R M) ⊓ Submodule.torsionBy R M (p ^ k) := rfl

@[simp, grind =]
theorem Submodule.pHeightExpSubmodule_zero_right (s : ℕ) :
    Submodule.pHeightExpSubmodule p M s 0 = ⊥ := by simp [Submodule.pHeightExpSubmodule_def]

end HeightExponentSubmodules

section HeightExponentSubmoduleLattice

open scoped Pointwise

variable {R : Type*} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]

@[simp, grind =]
lemma Submodule.mem_pHeightExpSubmodule_iff {p : R} {s k : ℕ} {x : M} :
    x ∈ Submodule.pHeightExpSubmodule p M s k ↔
      x ∈ (p ^ s) • (⊤ : Submodule R M) ∧ (p ^ k) • x = 0 := Iff.rfl

/-- Monotonicity of `Submodule.pHeightExpSubmodule`: antitone in the divisibility index `s` and
monotone in the torsion index `k`. -/
theorem Submodule.pHeightExpSubmodule_mono {p : R} {s₁ s k k₁ : ℕ} (hs : s₁ ≤ s) (hk : k ≤ k₁) :
    Submodule.pHeightExpSubmodule p M s k ≤ Submodule.pHeightExpSubmodule p M s₁ k₁ :=
  inf_le_inf (Submodule.pPow_smul_top_anti p M hs) (Submodule.torsionBy_pPow_mono p M hk)

end HeightExponentSubmoduleLattice

section HeightExponentSubmoduleEquiv

open scoped Pointwise

variable {R : Type*} [CommSemiring R]

/-- For all `s, k : ℕ`, `M^{s+1}_k ⊔ M^s_{k-1} ≤ M^s_k` (with truncated natural subtraction at
`k = 0`, where `M^s_0 = ⊥`, and genuine predecessor `k - 1` for `1 ≤ k`). -/
theorem Submodule.sup_pHeightExpSubmodule_succ_sub_le (p : R) (M : Type*)
    [AddCommMonoid M] [Module R M] (s k : ℕ) :
    Submodule.pHeightExpSubmodule p M (s + 1) k ⊔
        Submodule.pHeightExpSubmodule p M s (k - 1) ≤
      Submodule.pHeightExpSubmodule p M s k :=
  sup_le (Submodule.pHeightExpSubmodule_mono (Nat.le_succ s) le_rfl)
    (Submodule.pHeightExpSubmodule_mono le_rfl (Nat.sub_le k 1))

variable {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- An `R`-linear equivalence `e : M ≃ₗ[R] N` maps `(p ^ s) • ⊤` onto `(p ^ s) • ⊤`. -/
theorem LinearEquiv.map_pPow_smul_top (e : M ≃ₗ[R] N) (p : R) (s : ℕ) :
    ((p ^ s) • (⊤ : Submodule R M)).map (e : M →ₗ[R] N) = (p ^ s) • (⊤ : Submodule R N) := by
  rw [Submodule.map_pointwise_smul, Submodule.map_top, LinearEquiv.range]

/-- An `R`-linear equivalence `e : M ≃ₗ[R] N` maps `Submodule.torsionBy R M a` onto
`Submodule.torsionBy R N a`. -/
theorem LinearEquiv.map_torsionBy (e : M ≃ₗ[R] N) (a : R) :
    (Submodule.torsionBy R M a).map (e : M →ₗ[R] N) = Submodule.torsionBy R N a := by
  ext y
  rw [Submodule.mem_map, Submodule.mem_torsionBy_iff]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Submodule.mem_torsionBy_iff] at hx
    rw [LinearEquiv.coe_coe, ← map_smul, hx, map_zero]
  · rw [Submodule.mem_torsionBy_iff, ← map_smul, hy, map_zero]

@[simp, grind =]
theorem LinearEquiv.map_pHeightExpSubmodule (e : M ≃ₗ[R] N) (p : R) (s k : ℕ) :
    (Submodule.pHeightExpSubmodule p M s k).map (e : M →ₗ[R] N) =
      Submodule.pHeightExpSubmodule p N s k := by
  rw [Submodule.pHeightExpSubmodule_def, Submodule.pHeightExpSubmodule_def,
    Submodule.map_inf (e : M →ₗ[R] N) e.injective, e.map_pPow_smul_top, e.map_torsionBy]

end HeightExponentSubmoduleEquiv

/-! ### Element `p`-exponent and bridge to `Submodule.pOrder` -/

section PExponentMonoid

variable {R : Type*} [CommSemiring R] {M N : Type*}
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The `p`-exponent `e(x) = sInf {k : ℕ | (p ^ k) • x = 0}` of `x ∈ M` (the minimal `k : ℕ` with
`(p ^ k) • x = 0` when `M` is `p`-power torsion, and `0` when no power of `p` annihilates `x`). -/
noncomputable def Module.pExponent (p : R) (x : M) : ℕ :=
  sInf {k : ℕ | (p ^ k) • x = 0}

/-- Definitional unfolding of `Module.pExponent`. -/
lemma Module.pExponent_def (p : R) (x : M) :
    Module.pExponent p x = sInf {k : ℕ | (p ^ k) • x = 0} := rfl

@[simp, grind =]
theorem Module.pExponent_zero (p : R) : Module.pExponent p (0 : M) = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (by simp))

/-- In a `p`-power torsion module `M`, `(p ^ Module.pExponent p x) • x = 0` for every `x ∈ M`. -/
theorem Module.pPow_pExponent_smul {p : R} (hM : Module.IsTorsion' M (Submonoid.powers p))
    (x : M) : (p ^ Module.pExponent p x) • x = 0 :=
  Nat.sInf_mem (s := {k : ℕ | (p ^ k) • x = 0}) ((Submodule.isTorsion'_powers_iff p).mp hM x)

/-- In a `p`-power torsion module `M`, `Module.pExponent p x ≤ k` iff `(p ^ k) • x = 0`. -/
theorem Module.pExponent_le_iff {p : R} (hM : Module.IsTorsion' M (Submonoid.powers p)) {x : M}
    {k : ℕ} : Module.pExponent p x ≤ k ↔ (p ^ k) • x = 0 := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ Nat.sInf_le hk⟩
  rw [← Nat.sub_add_cancel hk, pow_add, mul_smul, Module.pPow_pExponent_smul hM x, smul_zero]

/-- In a `p`-power torsion module `M`, `k < Module.pExponent p x` iff `(p ^ k) • x ≠ 0`. -/
theorem Module.lt_pExponent_iff {p : R} (hM : Module.IsTorsion' M (Submonoid.powers p)) {x : M}
    {k : ℕ} : k < Module.pExponent p x ↔ (p ^ k) • x ≠ 0 := by
  rw [← not_le, Module.pExponent_le_iff hM]

/-- In a `p`-power torsion module `M`, `Module.pExponent p x = 0` iff `x = 0`. -/
theorem Module.pExponent_eq_zero_iff {p : R} (hM : Module.IsTorsion' M (Submonoid.powers p))
    {x : M} : Module.pExponent p x = 0 ↔ x = 0 := by
  rw [← Nat.le_zero, Module.pExponent_le_iff hM, pow_zero, one_smul]

/-- In a `p`-power torsion module `M`, `0 < Module.pExponent p x` iff `x ≠ 0`. -/
theorem Module.pExponent_pos_iff {p : R} (hM : Module.IsTorsion' M (Submonoid.powers p)) {x : M} :
    0 < Module.pExponent p x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Module.pExponent_eq_zero_iff hM]

/-- In a `p`-power torsion module `M`, `(p ^ (Module.pExponent p x - 1)) • x ≠ 0` for every
nonzero `x ∈ M`. -/
theorem Module.pPow_pred_pExponent_smul_ne_zero {p : R}
    (hM : Module.IsTorsion' M (Submonoid.powers p)) {x : M} (hx : x ≠ 0) :
    (p ^ (Module.pExponent p x - 1)) • x ≠ 0 := by
  rw [← Module.lt_pExponent_iff hM]
  have hpos : 0 < Module.pExponent p x := (Module.pExponent_pos_iff hM).mpr hx
  omega

/-- In a `p`-power torsion module `M`, for `0 < k`, `Module.pExponent p x = k` holds if and only
if `(p ^ k) • x = 0` and `(p ^ (k - 1)) • x ≠ 0`. -/
theorem Module.pExponent_eq_iff {p : R} (hM : Module.IsTorsion' M (Submonoid.powers p)) {x : M}
    {k : ℕ} (hk : 0 < k) : Module.pExponent p x = k ↔ (p ^ k) • x = 0 ∧ (p ^ (k - 1)) • x ≠ 0 := by
  rw [← Module.pExponent_le_iff hM, ← Module.lt_pExponent_iff hM]
  omega

/-- Scaling `x ∈ M` by a unit `γ ∈ R` preserves `Module.pExponent p`. -/
theorem Module.pExponent_isUnit_smul (p : R) {γ : R} (hγ : IsUnit γ) (x : M) :
    Module.pExponent p (γ • x) = Module.pExponent p x := by
  rcases hγ with ⟨u, rfl⟩
  have hset (k : ℕ) : (p ^ k) • (u : R) • x = 0 ↔ (p ^ k) • x = 0 := by
    rw [smul_comm]
    exact ⟨fun h ↦ by simpa using congr_arg ((↑u⁻¹ : R) • ·) h, fun h ↦ by simp [h]⟩
  simp only [Module.pExponent_def, hset]

@[simp, grind =]
theorem LinearEquiv.pExponent_apply (e : M ≃ₗ[R] N) (p : R) (x : M) :
    Module.pExponent p (e x) = Module.pExponent p x := by
  have hset (k : ℕ) : (p ^ k) • e x = 0 ↔ (p ^ k) • x = 0 := by
    rw [← map_smul, e.map_eq_zero_iff]
  simp only [Module.pExponent_def, hset]

/-- In a `p`-power torsion module `M`, `Module.pExponent p ((p ^ j) • x) = Module.pExponent p x - j`
(with natural-number subtraction) for all `j : ℕ` and `x ∈ M`. -/
theorem Module.pExponent_pPow_smul {p : R} (hM : Module.IsTorsion' M (Submonoid.powers p))
    (j : ℕ) (x : M) : Module.pExponent p ((p ^ j) • x) = Module.pExponent p x - j := by
  apply le_antisymm
  · rw [Module.pExponent_le_iff hM, ← mul_smul, ← pow_add, ← Module.pExponent_le_iff hM]
    omega
  · rw [Nat.sub_le_iff_le_add, Module.pExponent_le_iff hM, pow_add, mul_smul]
    exact Module.pPow_pExponent_smul hM ((p ^ j) • x)

/-- In a `p`-power torsion module `M`,
`Module.pExponent p (x + y) ≤ max (Module.pExponent p x) (Module.pExponent p y)`. -/
theorem Module.pExponent_add_le {p : R} (hM : Module.IsTorsion' M (Submonoid.powers p))
    (x y : M) : Module.pExponent p (x + y) ≤ max (Module.pExponent p x) (Module.pExponent p y) := by
  rw [Module.pExponent_le_iff hM, smul_add,
    (Module.pExponent_le_iff hM).mp (le_max_left _ _),
    (Module.pExponent_le_iff hM).mp (le_max_right _ _), add_zero]

/-- In a `p`-power torsion module `M`, `x ∈ Submodule.torsionBy R M (p ^ k)` if and only if
`Module.pExponent p x ≤ k`. -/
theorem Submodule.mem_torsionBy_pPow_iff_pExponent_le {p : R}
    (hM : Module.IsTorsion' M (Submonoid.powers p)) {x : M} {k : ℕ} :
    x ∈ Submodule.torsionBy R M (p ^ k) ↔ Module.pExponent p x ≤ k :=
  (Module.pExponent_le_iff hM).symm

/-- In a `p`-power torsion module `M`, `Module.pExponent p x` coincides with Mathlib's
`Submodule.pOrder hM x`. -/
theorem Module.pExponent_eq_pOrder {p : R} (hM : Module.IsTorsion' M (Submonoid.powers p)) (x : M)
    [∀ n : ℕ, Decidable ((p ^ n) • x = 0)] : Module.pExponent p x = Submodule.pOrder hM x :=
  le_antisymm ((Module.pExponent_le_iff hM).mpr (Submodule.pow_pOrder_smul hM x))
    (Nat.find_min' _ (Module.pPow_pExponent_smul hM x))

end PExponentMonoid

section PExponentGroup

variable {R : Type*} [CommSemiring R] {M : Type*} [AddCommGroup M] [Module R M]

@[simp, grind =]
theorem Module.pExponent_neg (p : R) (x : M) :
    Module.pExponent p (-x) = Module.pExponent p x := by
  simp only [Module.pExponent_def, smul_neg, neg_eq_zero]

/-- In a `p`-power torsion module `M`,
`Module.pExponent p (x - y) ≤ max (Module.pExponent p x) (Module.pExponent p y)`. -/
theorem Module.pExponent_sub_le {p : R} (hM : Module.IsTorsion' M (Submonoid.powers p))
    (x y : M) : Module.pExponent p (x - y) ≤ max (Module.pExponent p x) (Module.pExponent p y) := by
  rw [sub_eq_add_neg, ← Module.pExponent_neg p y]
  exact Module.pExponent_add_le hM x (-y)

/-- In a `p`-power torsion module `M`, if `Module.pExponent p y < Module.pExponent p x`, then
`Module.pExponent p (x + y) = Module.pExponent p x`. -/
theorem Module.pExponent_add_eq_left_of_gt {p : R} (hM : Module.IsTorsion' M (Submonoid.powers p))
    {x y : M} (h : Module.pExponent p y < Module.pExponent p x) :
    Module.pExponent p (x + y) = Module.pExponent p x := by
  apply le_antisymm
  · exact (Module.pExponent_add_le hM x y).trans (max_eq_left (le_of_lt h)).le
  · have hle := Module.pExponent_sub_le hM (x + y) y
    rw [add_sub_cancel_right] at hle
    omega

/-- In a `p`-power torsion module `M`, if `Module.pExponent p x < Module.pExponent p y`, then
`Module.pExponent p (x + y) = Module.pExponent p y`. -/
theorem Module.pExponent_add_eq_right_of_lt {p : R} (hM : Module.IsTorsion' M (Submonoid.powers p))
    {x y : M} (h : Module.pExponent p x < Module.pExponent p y) :
    Module.pExponent p (x + y) = Module.pExponent p y :=
  add_comm x y ▸ Module.pExponent_add_eq_left_of_gt hM h

/-- In a `p`-power torsion module `M`, if `Module.pExponent p x ≠ Module.pExponent p y`, then
`Module.pExponent p (x + y) = max (Module.pExponent p x) (Module.pExponent p y)`. -/
theorem Module.pExponent_add_eq_max_of_ne {p : R} (hM : Module.IsTorsion' M (Submonoid.powers p))
    {x y : M} (h : Module.pExponent p x ≠ Module.pExponent p y) :
    Module.pExponent p (x + y) = max (Module.pExponent p x) (Module.pExponent p y) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [Module.pExponent_add_eq_right_of_lt hM hlt, max_eq_right (le_of_lt hlt)]
  · rw [Module.pExponent_add_eq_left_of_gt hM hgt, max_eq_left (le_of_lt hgt)]

end PExponentGroup

/-! ### Element `p`-height and relative submodule `p`-height -/

section PHeightMonoid

open scoped Pointwise

variable {R : Type*} [CommSemiring R] {M M' : Type*}
variable [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']

/-- The `p`-height `h(x) ∈ ℕ∞` of `x ∈ M`, defined as the supremum of `(s : ℕ∞)` over all `s : ℕ`
such that `x ∈ (p ^ s) • ⊤`. -/
noncomputable def Module.pHeight (p : R) (x : M) : ℕ∞ :=
  ⨆ (s : ℕ) (_ : x ∈ (p ^ s) • (⊤ : Submodule R M)), (s : ℕ∞)

/-- Definitional unfolding of `Module.pHeight`. -/
lemma Module.pHeight_def (p : R) (x : M) :
    Module.pHeight p x = ⨆ (s : ℕ) (_ : x ∈ (p ^ s) • (⊤ : Submodule R M)), (s : ℕ∞) := rfl

@[simp, grind =]
theorem Module.le_pHeight_iff {p : R} {x : M} {s : ℕ} :
    (s : ℕ∞) ≤ Module.pHeight p x ↔ x ∈ (p ^ s) • (⊤ : Submodule R M) := by
  refine ⟨fun hs ↦ ?_, fun hx ↦
    le_iSup₂ (f := fun (m : ℕ) (_ : x ∈ (p ^ m) • (⊤ : Submodule R M)) ↦ (m : ℕ∞)) s hx⟩
  by_cases h0 : s = 0
  · subst h0; simp
  · contrapose! hs
    rw [Module.pHeight_def]
    have hlt : ((s - 1 : ℕ) : ℕ∞) < (s : ℕ∞) := Nat.cast_lt.mpr (by omega)
    refine lt_of_le_of_lt (iSup_le fun m ↦ iSup_le fun hm ↦ ?_) hlt
    have hms : m < s := by
      by_contra! hle
      exact hs (Submodule.pPow_smul_top_anti p M hle hm)
    exact Nat.cast_le.mpr (by omega)

/-- For `a : ℕ∞`, `a ≤ Module.pHeight p x` holds if and only if `x ∈ (p ^ s) • ⊤` for all `s : ℕ`
with `(s : ℕ∞) ≤ a`. -/
lemma Module.pHeight_le_iff_forall_mem {p : R} {x : M} {a : ℕ∞} :
    a ≤ Module.pHeight p x ↔ ∀ s : ℕ, (s : ℕ∞) ≤ a → x ∈ (p ^ s) • (⊤ : Submodule R M) := by
  refine ⟨fun ha s hs ↦ Module.le_pHeight_iff.mp (hs.trans ha), fun h ↦ ?_⟩
  cases a with
  | top =>
    rw [top_le_iff, ENat.eq_top_iff_forall_ge]
    exact fun s ↦ Module.le_pHeight_iff.mpr (h s le_top)
  | coe s => exact Module.le_pHeight_iff.mpr (h s le_rfl)

/-- For `s : ℕ`, `Module.pHeight p x = (s : ℕ∞)` holds if and only if `x ∈ (p ^ s) • ⊤` and
`x ∉ (p ^ (s + 1)) • ⊤`. -/
theorem Module.pHeight_eq_coe_iff {p : R} {x : M} {s : ℕ} :
    Module.pHeight p x = (s : ℕ∞) ↔
      x ∈ (p ^ s) • (⊤ : Submodule R M) ∧ x ∉ (p ^ (s + 1)) • (⊤ : Submodule R M) := by
  rw [← Module.le_pHeight_iff, ← Module.le_pHeight_iff]
  refine ⟨fun h ↦ by rw [h]; exact ⟨le_rfl, by norm_cast; omega⟩, fun ⟨hle, hnot⟩ ↦ ?_⟩
  exact le_antisymm (by contrapose! hnot; exact Order.add_one_le_of_lt hnot) hle

/-- `Module.pHeight p x = ⊤` holds if and only if `x ∈ (p ^ s) • ⊤` for all `s : ℕ`. -/
theorem Module.pHeight_eq_top_iff {p : R} {x : M} :
    Module.pHeight p x = ⊤ ↔ ∀ s : ℕ, x ∈ (p ^ s) • (⊤ : Submodule R M) := by
  simp [ENat.eq_top_iff_forall_ge]

@[simp, grind =]
theorem Module.pHeight_zero (p : R) : Module.pHeight p (0 : M) = ⊤ :=
  Module.pHeight_eq_top_iff.mpr fun _ ↦ Submodule.zero_mem _

/-- Scaling `x ∈ M` by a unit `γ ∈ R` preserves `Module.pHeight p`. -/
theorem Module.pHeight_isUnit_smul (p : R) {γ : R} (hγ : IsUnit γ) (x : M) :
    Module.pHeight p (γ • x) = Module.pHeight p x := by
  rcases hγ with ⟨u, rfl⟩
  apply le_antisymm <;> rw [Module.pHeight_le_iff_forall_mem] <;> intro s hs
  · rw [Module.le_pHeight_iff] at hs
    simpa using Submodule.smul_mem _ (↑u⁻¹ : R) hs
  · rw [Module.le_pHeight_iff] at hs
    exact Submodule.smul_mem _ (u : R) hs

@[simp, grind =]
theorem LinearEquiv.pHeight_apply (e : M ≃ₗ[R] M') (p : R) (x : M) :
    Module.pHeight p (e x) = Module.pHeight p x := by
  have hmem (s : ℕ) :
      e x ∈ (p ^ s) • (⊤ : Submodule R M') ↔ x ∈ (p ^ s) • (⊤ : Submodule R M) := by
    rw [← e.map_pPow_smul_top p s]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  simp only [Module.pHeight_def, hmem]

/-- Superadditivity of `p`-height under `p ^ j`-multiplication:
`(j : ℕ∞) + Module.pHeight p x ≤ Module.pHeight p ((p ^ j) • x)`. -/
theorem Module.add_pHeight_le_pHeight_pPow_smul (p : R) (j : ℕ) (x : M) :
    (j : ℕ∞) + Module.pHeight p x ≤ Module.pHeight p ((p ^ j) • x) := by
  cases h : Module.pHeight p x with
  | top =>
    simp only [add_top, top_le_iff]
    rw [Module.pHeight_eq_top_iff] at h ⊢
    intro s
    obtain ⟨y, hy⟩ := Submodule.mem_pPow_smul_top_iff.mp (h s)
    exact Submodule.mem_pPow_smul_top_iff.mpr ⟨(p ^ j) • y, by rw [smul_comm, hy]⟩
  | coe s =>
    rw [← Nat.cast_add, Module.le_pHeight_iff]
    have hx : x ∈ (p ^ s) • (⊤ : Submodule R M) := by rw [← Module.le_pHeight_iff, h]
    obtain ⟨y, rfl⟩ := Submodule.mem_pPow_smul_top_iff.mp hx
    exact Submodule.mem_pPow_smul_top_iff.mpr ⟨y, by rw [pow_add, mul_smul]⟩

/-- Ultrametric inequality for `p`-height under addition:
`min (Module.pHeight p x) (Module.pHeight p y) ≤ Module.pHeight p (x + y)`. -/
theorem Module.min_pHeight_le_pHeight_add (p : R) (x y : M) :
    min (Module.pHeight p x) (Module.pHeight p y) ≤ Module.pHeight p (x + y) := by
  rw [Module.pHeight_le_iff_forall_mem]
  intro s hs
  rw [le_min_iff, Module.le_pHeight_iff, Module.le_pHeight_iff] at hs
  exact Submodule.add_mem _ hs.1 hs.2

/-- In a `p`-power torsion module `M`, `x ∈ Submodule.pHeightExpSubmodule p M s k` holds if and
only if `Module.pExponent p x ≤ k` and `(s : ℕ∞) ≤ Module.pHeight p x`. -/
theorem Submodule.mem_pHeightExpSubmodule_iff_pExponent_le_and_le_pHeight {p : R}
    (hM : Module.IsTorsion' M (Submonoid.powers p)) {x : M} {s k : ℕ} :
    x ∈ Submodule.pHeightExpSubmodule p M s k ↔
      Module.pExponent p x ≤ k ∧ (s : ℕ∞) ≤ Module.pHeight p x := by
  rw [Submodule.mem_pHeightExpSubmodule_iff, Module.le_pHeight_iff,
    Module.pExponent_le_iff hM, and_comm]

/-- Relative `p`-height `h_W(w) ∈ ℕ∞` of an element `w` of a submodule `W ≤ M`, defined as the
supremum of `(s : ℕ∞)` over all `s : ℕ` with `(w : M) ∈ (p ^ s) • W`. -/
noncomputable def Submodule.pHeightRelative (p : R) (W : Submodule R M) (w : W) : ℕ∞ :=
  ⨆ (s : ℕ) (_ : (w : M) ∈ (p ^ s) • W), (s : ℕ∞)

/-- Definitional unfolding of `Submodule.pHeightRelative`. -/
lemma Submodule.pHeightRelative_def (p : R) (W : Submodule R M) (w : W) :
    Submodule.pHeightRelative p W w = ⨆ (s : ℕ) (_ : (w : M) ∈ (p ^ s) • W), (s : ℕ∞) := rfl

/-- For any submodule `W ≤ M`, the divisibility family `s ↦ (p ^ s) • W` is antitone. -/
theorem Submodule.pPow_smul_anti (p : R) (W : Submodule R M) :
    Antitone (fun s : ℕ ↦ (p ^ s) • W) := by
  intro a b hab x hx
  rw [Submodule.mem_pPow_smul_iff] at hx ⊢
  rcases hx with ⟨w, hw, rfl⟩
  exact ⟨(p ^ (b - a)) • w, W.smul_mem _ hw, by rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hab]⟩

private lemma mem_pPow_smul_top_submodule_iff {p : R} {W : Submodule R M} {w : W} {s : ℕ} :
    w ∈ (p ^ s) • (⊤ : Submodule R W) ↔ (w : M) ∈ (p ^ s) • W := by
  rw [Submodule.mem_pPow_smul_top_iff, Submodule.mem_pPow_smul_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.1, y.2, congr_arg Subtype.val hy⟩,
    fun ⟨u, hu, hux⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext hux⟩⟩

/-- The intrinsic `p`-height of `w : W` in the `R`-module `W` coincides with its relative height
`Submodule.pHeightRelative p W w`. -/
theorem Submodule.pHeight_coe_eq_pHeightRelative (p : R) (W : Submodule R M) (w : W) :
    Module.pHeight p w = Submodule.pHeightRelative p W w := by
  simp only [Module.pHeight_def, Submodule.pHeightRelative_def, mem_pPow_smul_top_submodule_iff]

@[simp, grind =]
theorem Submodule.le_pHeightRelative_iff {p : R} {W : Submodule R M} {w : W} {s : ℕ} :
    (s : ℕ∞) ≤ Submodule.pHeightRelative p W w ↔ (w : M) ∈ (p ^ s) • W := by
  rw [← Submodule.pHeight_coe_eq_pHeightRelative, Module.le_pHeight_iff,
    mem_pPow_smul_top_submodule_iff]

@[simp, grind =]
theorem LinearEquiv.pHeightRelative_map (e : M ≃ₗ[R] M') (p : R) (W : Submodule R M) (w : W) :
    Submodule.pHeightRelative p (W.map (e : M →ₗ[R] M')) ⟨e w, Submodule.mem_map_of_mem w.2⟩ =
      Submodule.pHeightRelative p W w := by
  have hmem (s : ℕ) :
      e (w : M) ∈ (p ^ s) • W.map (e : M →ₗ[R] M') ↔ (w : M) ∈ (p ^ s) • W := by
    rw [← Submodule.map_pointwise_smul]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hw ↦ ⟨w, hw, rfl⟩⟩
  simp only [Submodule.pHeightRelative_def, hmem]

/-- Relative `p`-height in a submodule `W ≤ M` is bounded above by ambient `p`-height in `M`. -/
theorem Submodule.pHeightRelative_le_pHeight (p : R) (W : Submodule R M) (w : W) :
    Submodule.pHeightRelative p W w ≤ Module.pHeight p (w : M) := by
  rw [Module.pHeight_le_iff_forall_mem]
  intro s hs
  rw [Submodule.le_pHeightRelative_iff, Submodule.mem_pPow_smul_iff] at hs
  rcases hs with ⟨u, _, hux⟩
  exact Submodule.mem_pPow_smul_top_iff.mpr ⟨u, hux⟩

end PHeightMonoid

section PHeightGroup

open scoped Pointwise

variable {R : Type*} [CommSemiring R] {M : Type*} [AddCommGroup M] [Module R M]

@[simp, grind =]
theorem Module.pHeight_neg (p : R) (x : M) : Module.pHeight p (-x) = Module.pHeight p x := by
  apply le_antisymm <;> rw [Module.pHeight_le_iff_forall_mem] <;> intro s hs <;>
    rw [Module.le_pHeight_iff] at hs <;> rw [Submodule.mem_pPow_smul_top_iff] at hs ⊢
  · rcases hs with ⟨y, hy⟩
    exact ⟨-y, by rw [smul_neg, hy, neg_neg]⟩
  · rcases hs with ⟨y, rfl⟩
    exact ⟨-y, smul_neg _ _⟩

/-- Ultrametric inequality for `p`-height under subtraction:
`min (Module.pHeight p x) (Module.pHeight p y) ≤ Module.pHeight p (x - y)`. -/
theorem Module.min_pHeight_le_pHeight_sub (p : R) (x y : M) :
    min (Module.pHeight p x) (Module.pHeight p y) ≤ Module.pHeight p (x - y) := by
  rw [sub_eq_add_neg, ← Module.pHeight_neg p y]
  exact Module.min_pHeight_le_pHeight_add p x (-y)

/-- If `Module.pHeight p x < Module.pHeight p y`, then
`Module.pHeight p (x + y) = Module.pHeight p x`. -/
theorem Module.pHeight_add_eq_left_of_lt {p : R} {x y : M}
    (h : Module.pHeight p x < Module.pHeight p y) :
    Module.pHeight p (x + y) = Module.pHeight p x := by
  refine le_antisymm ?_
    ((min_eq_left (le_of_lt h)).symm.trans_le (Module.min_pHeight_le_pHeight_add p x y))
  by_contra! hlt
  have hle := Module.min_pHeight_le_pHeight_sub p (x + y) y
  rw [add_sub_cancel_right] at hle
  exact (lt_min hlt h).not_ge hle

/-- If `Module.pHeight p y < Module.pHeight p x`, then
`Module.pHeight p (x + y) = Module.pHeight p y`. -/
theorem Module.pHeight_add_eq_right_of_lt {p : R} {x y : M}
    (h : Module.pHeight p y < Module.pHeight p x) :
    Module.pHeight p (x + y) = Module.pHeight p y :=
  add_comm x y ▸ Module.pHeight_add_eq_left_of_lt h

/-- If `Module.pHeight p x ≠ Module.pHeight p y`, then
`Module.pHeight p (x + y) = min (Module.pHeight p x) (Module.pHeight p y)`. -/
theorem Module.pHeight_add_eq_min_of_ne {p : R} {x y : M}
    (h : Module.pHeight p x ≠ Module.pHeight p y) :
    Module.pHeight p (x + y) = min (Module.pHeight p x) (Module.pHeight p y) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [Module.pHeight_add_eq_left_of_lt hlt, min_eq_left (le_of_lt hlt)]
  · rw [Module.pHeight_add_eq_right_of_lt hgt, min_eq_right (le_of_lt hgt)]

end PHeightGroup

/-! ### Finite `p`-height (`p`-reduced) modules and Hausdorffness -/

section FinitePHeightMonoid

open scoped Pointwise

variable {R : Type*} [CommSemiring R]

/-- An `R`-module `M` has finite `p`-height (or is `p`-reduced) if every nonzero element `x ∈ M`
has finite `p`-height `Module.pHeight p x ≠ ⊤`. -/
def Module.HasFinitePHeight (p : R) (M : Type*) [AddCommMonoid M] [Module R M] : Prop :=
  ∀ x : M, x ≠ 0 → Module.pHeight p x ≠ ⊤

/-- Definitional unfolding of `Module.HasFinitePHeight`. -/
lemma Module.hasFinitePHeight_def (p : R) (M : Type*) [AddCommMonoid M] [Module R M] :
    Module.HasFinitePHeight p M = (∀ x : M, x ≠ 0 → Module.pHeight p x ≠ ⊤) := rfl

variable {M M' : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']

@[simp, grind =]
lemma Module.hasFinitePHeight_iff {p : R} :
    Module.HasFinitePHeight p M ↔ ∀ x : M, x ≠ 0 → Module.pHeight p x ≠ ⊤ := Iff.rfl

/-- Transport of `Module.HasFinitePHeight` along an `R`-linear equivalence `e : M ≃ₗ[R] M'`. -/
theorem Module.HasFinitePHeight.congr {p : R} (e : M ≃ₗ[R] M') (h : Module.HasFinitePHeight p M) :
    Module.HasFinitePHeight p M' := fun y hy ↦ by
  simpa using h (e.symm y) (by simpa using hy)

/-- Invariance of `Module.HasFinitePHeight` under `R`-linear equivalences. -/
theorem LinearEquiv.hasFinitePHeight_iff (e : M ≃ₗ[R] M') (p : R) :
    Module.HasFinitePHeight p M ↔ Module.HasFinitePHeight p M' :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

/-- An `R`-module `M` has finite `p`-height if and only if `⨅ s : ℕ, (p ^ s) • ⊤ = ⊥`. -/
theorem Module.hasFinitePHeight_iff_iInf_pPow_smul_top_eq_bot {p : R} :
    Module.HasFinitePHeight p M ↔ (⨅ s : ℕ, (p ^ s) • (⊤ : Submodule R M)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  simp only [Module.hasFinitePHeight_iff, Submodule.mem_iInf, ← Module.pHeight_eq_top_iff]
  exact ⟨fun h x hx ↦ by_contra fun hx0 ↦ h x hx0 hx, fun h x hx0 hx ↦ hx0 (h x hx)⟩

/-- For any `p ∈ R` and `s : ℕ`, `(Ideal.span {p}) ^ s • ⊤ = (p ^ s) • ⊤` on `M`. -/
lemma Submodule.span_singleton_pow_smul_top (p : R) (s : ℕ) :
    (Ideal.span {p}) ^ s • (⊤ : Submodule R M) = (p ^ s) • (⊤ : Submodule R M) := by
  rw [Ideal.span_singleton_pow]
  refine le_antisymm (Submodule.smul_le.mpr fun r hr m _ ↦ ?_) fun x hx ↦ ?_
  · rcases Ideal.mem_span_singleton.mp hr with ⟨c, rfl⟩
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨c • m, trivial, by rw [mul_smul]⟩
  · rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx with ⟨y, _, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (p ^ s)) trivial

/-- If `(p ^ m) • (⊤ : Submodule R M) = ⊥` for some `m : ℕ`, then `M` has finite `p`-height. -/
theorem Module.hasFinitePHeight_of_pPow_smul_top_eq_bot {p : R} {m : ℕ}
    (hm : (p ^ m) • (⊤ : Submodule R M) = ⊥) : Module.HasFinitePHeight p M := by
  rw [Module.hasFinitePHeight_iff_iInf_pPow_smul_top_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hxm : x ∈ (p ^ m) • (⊤ : Submodule R M) := (Submodule.mem_iInf _).mp hx m
  rwa [hm, Submodule.mem_bot] at hxm

/-- If `(p ^ m) • (⊤ : Submodule R M) = ⊥` for some `m : ℕ`, then `M` is `p`-power torsion. -/
theorem Module.isTorsion'_powers_of_pPow_smul_top_eq_bot {p : R} {m : ℕ}
    (hm : (p ^ m) • (⊤ : Submodule R M) = ⊥) : Module.IsTorsion' M (Submonoid.powers p) :=
  (Submodule.isTorsion'_powers_iff p).mpr fun x ↦ ⟨m, by
    have hx : (p ^ m) • x ∈ (p ^ m) • (⊤ : Submodule R M) :=
      Submodule.mem_pPow_smul_top_iff.mpr ⟨x, rfl⟩
    rwa [hm, Submodule.mem_bot] at hx⟩

end FinitePHeightMonoid

section FinitePHeightHausdorff

open scoped Pointwise

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring `R`, an `R`-module `M` has finite `p`-height if and only if `M` is
Hausdorff for the `(p)`-adic filtration (`IsHausdorff (Ideal.span {p}) M`). -/
theorem Module.hasFinitePHeight_iff_isHausdorff {p : R} :
    Module.HasFinitePHeight p M ↔ IsHausdorff (Ideal.span {p}) M := by
  rw [Module.hasFinitePHeight_iff_iInf_pPow_smul_top_eq_bot, Submodule.eq_bot_iff, isHausdorff_iff]
  simp only [Submodule.mem_iInf, SModEq.zero, Submodule.span_singleton_pow_smul_top]

end FinitePHeightHausdorff

section FinitePHeightWitnesses

open scoped Pointwise

/-- Positive non-vacuity witness for `Module.HasFinitePHeight`: the nontrivial `ℤ`-module `ZMod 2`
has finite `2`-height. -/
lemma Module.exists_nontrivial_hasFinitePHeight :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℤ M) (_ : Nontrivial M),
      Module.HasFinitePHeight (2 : ℤ) M := by
  refine ⟨ZMod 2, inferInstance, inferInstance, inferInstance, ?_⟩
  apply Module.hasFinitePHeight_of_pPow_smul_top_eq_bot (m := 1)
  rw [Submodule.eq_bot_iff]
  intro x hx
  rcases Submodule.mem_pPow_smul_top_iff.mp hx with ⟨y, rfl⟩
  rw [pow_one, zsmul_eq_mul, Int.cast_ofNat]
  exact ZMod.natCast_self 2 ▸ zero_mul y

/-- Negative non-tautology witness for `Module.HasFinitePHeight`: the nontrivial `ℤ`-module
`ZMod 2` does not have finite `3`-height since `(3 ^ s : ℤ) • (1 : ZMod 2) = 1` for all `s : ℕ`. -/
lemma Module.exists_nontrivial_not_hasFinitePHeight :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℤ M) (_ : Nontrivial M),
      ¬ Module.HasFinitePHeight (3 : ℤ) M := by
  refine ⟨ZMod 2, inferInstance, inferInstance, inferInstance, fun h ↦ ?_⟩
  refine h (1 : ZMod 2) one_ne_zero (Module.pHeight_eq_top_iff.mpr fun s ↦ ?_)
  rw [Submodule.mem_pPow_smul_top_iff]
  refine ⟨1, ?_⟩
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_ofNat]
  have h3 : (3 : ZMod 2) = 1 := rfl
  simp [h3]

end FinitePHeightWitnesses

end
