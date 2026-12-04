module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Substitution

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Serre–Tate Formal-Subtorus Linearity for Unitary PEL Shimura Varieties

This module formalizes the algebraic and formal-power-series core of Serre–Tate formal linearity
at an ordinary complex-multiplication point of a unitary PEL Shimura variety in signature `(r, s)`
with `2 ≤ r` and `2 ≤ s`, following R. Noot (*J. Algebraic Geom.* 5, 1996, Theorems 2.8 and 3.7)
and B. Moonen (*J. Algebraic Geom.* 7, 1998, Theorems 3.7 and 4.3, and *Compos. Math.* 114, 1998,
Theorems 3.7 and 4.5):
1. Unitary PEL signature grids `(r, s)` at odd split primes `p ≥ 3` and Serre–Tate pairing.
2. Saturated sublattices, prime saturation, cotangent annihilator polarity, and rank duality.
3. Formal torus coordinate rings, toric binomials, spanning-set ideals, and Zariski tangents.
4. Frobenius `[q]^*` cascade, PEL endomorphism duality, Noot–Moonen linearity, and rigidity.
5. Explicit CM realizations in `(2, 2)` and `(2, 3)` and three sharpness counterexamples.
-/

@[expose] public section

namespace AlgebraicGeometry.ShimuraVarieties.FormalSubtorusSpecial

/-! ### 1. Canonical Unitary PEL Signature Grids and Character-Cocharacter Pairing -/

/-- Parameters `(leftRank, rightRank, splitPrime)` for the ordinary Serre–Tate formal torus. -/
structure PelTorusGrid where
  /-- First unitary signature component `r`. -/
  leftRank : ℕ
  /-- Second unitary signature component `s`. -/
  rightRank : ℕ
  /-- Rational prime `p` splitting in the reflex imaginary quadratic field. -/
  splitPrime : ℕ

/-- Extensionality for `PelTorusGrid`. -/
@[scoped ext] theorem pelTorusGrid_ext {G₁ G₂ : PelTorusGrid} (hl : G₁.leftRank = G₂.leftRank)
    (hr : G₁.rightRank = G₂.rightRank) (hp : G₁.splitPrime = G₂.splitPrime) : G₁ = G₂ := by
  cases G₁
  cases G₂
  congr

/-- Dimension `r * s` of the Serre–Tate formal deformation torus associated to `G`. -/
def pelTorusRank (G : PelTorusGrid) : ℕ := G.leftRank * G.rightRank

/-- Nondegeneracy predicate for a unitary PEL grid: `2 ≤ r`, `2 ≤ s`, and prime `3 ≤ p`. -/
def IsNondegenGrid (G : PelTorusGrid) : Prop :=
  2 ≤ G.leftRank ∧ 2 ≤ G.rightRank ∧ Nat.Prime G.splitPrime ∧ 3 ≤ G.splitPrime

/-- Every nondegenerate unitary PEL signature grid has Serre–Tate formal torus rank at least `4`. -/
theorem four_le_pelTorusRank {G : PelTorusGrid} (hG : IsNondegenGrid G) : 4 ≤ pelTorusRank G := by
  rcases hG with ⟨hr, hs, -, -⟩
  unfold pelTorusRank
  nlinarith

/-- In a nondegenerate unitary PEL grid, the split prime `p` is strictly odd. -/
theorem odd_splitPrime_of_nondegen {G : PelTorusGrid} (hG : IsNondegenGrid G) :
    Odd (PelTorusGrid.splitPrime G) :=
  hG.2.2.1.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by decide) hG.2.2.2))

/-- Example unitary PEL signature grid of signature `(2, 3)` at the split prime `p = 5`. -/
def pelGrid23 : PelTorusGrid := { leftRank := 2, rightRank := 3, splitPrime := 5 }

/-- Example unitary PEL signature grid of signature `(3, 4)` at the split prime `p = 7`. -/
def pelGrid34 : PelTorusGrid := { leftRank := 3, rightRank := 4, splitPrime := 7 }

/-- Verification that `pelGrid23` is a nondegenerate unitary PEL signature grid. -/
theorem isNondegenGrid_pelGrid23 : IsNondegenGrid pelGrid23 :=
  ⟨by decide, by decide, by norm_num [pelGrid23], by decide⟩

/-- Verification that `pelGrid34` is a nondegenerate unitary PEL signature grid. -/
theorem isNondegenGrid_pelGrid34 : IsNondegenGrid pelGrid34 :=
  ⟨by decide, by decide, by norm_num [pelGrid34], by decide⟩

/-- Lower bounds on the signature components, split prime, and torus rank of `pelGrid23`. -/
theorem pelGrid23_field_bounds :
    2 ≤ PelTorusGrid.leftRank pelGrid23 ∧ 3 ≤ PelTorusGrid.rightRank pelGrid23 ∧
      5 ≤ PelTorusGrid.splitPrime pelGrid23 ∧ 6 ≤ pelTorusRank pelGrid23 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Lower bounds on the signature components, split prime, and torus rank of `pelGrid34`. -/
theorem pelGrid34_field_bounds :
    3 ≤ PelTorusGrid.leftRank pelGrid34 ∧ 4 ≤ PelTorusGrid.rightRank pelGrid34 ∧
      7 ≤ PelTorusGrid.splitPrime pelGrid34 ∧ 12 ≤ pelTorusRank pelGrid34 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Canonical bilinear Serre–Tate evaluation pairing `∑ (i, j), χ (i, j) * v (i, j)`. -/
def pelPairing {r s : ℕ} (χ v : Fin r × Fin s → ℤ) : ℤ := ∑ ij : Fin r × Fin s, χ ij * v ij

/-- Vanishing of `pelPairing` when the cocharacter argument is zero. -/
@[scoped simp] theorem pelPairing_zero_right {r s : ℕ} (χ : Fin r × Fin s → ℤ) :
    pelPairing χ 0 = 0 := by simp [pelPairing]

/-- Symmetry of the coordinate Serre–Tate pairing on `Fin r × Fin s → ℤ`. -/
theorem pelPairing_comm {r s : ℕ} (χ v : Fin r × Fin s → ℤ) : pelPairing χ v = pelPairing v χ :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Right additivity of `pelPairing`. -/
theorem pelPairing_add_right {r s : ℕ} (χ v₁ v₂ : Fin r × Fin s → ℤ) :
    pelPairing χ (v₁ + v₂) = pelPairing χ v₁ + pelPairing χ v₂ := by
  unfold pelPairing
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _

/-- Evaluating `pelPairing` against a basis cocharacter `Pi.single ij 1` extracts `χ ij`. -/
@[scoped simp] theorem pelPairing_single_right {r s : ℕ} (χ : Fin r × Fin s → ℤ)
    (ij : Fin r × Fin s) : pelPairing χ (Pi.single ij 1) = χ ij := by
  unfold pelPairing
  rw [Finset.sum_eq_single ij]
  · simp
  · intro ab _ hab
    rw [Pi.single_eq_of_ne hab, mul_zero]
  · exact fun hij ↦ absurd (Finset.mem_univ ij) hij

/-- Strict positivity of `pelPairing χ χ` for every nonzero character `χ`. -/
theorem pelPairing_self_pos_of_ne_zero {r s : ℕ} {χ : Fin r × Fin s → ℤ} (hχ : χ ≠ 0) :
    0 < pelPairing χ χ := by
  have hex : ∃ ij : Fin r × Fin s, χ ij ≠ 0 := by
    by_contra hall
    apply hχ
    ext ij
    by_contra hij
    exact hall ⟨ij, hij⟩
  rcases hex with ⟨ij₀, hij₀⟩
  exact Finset.sum_pos' (fun ij _ ↦ mul_self_nonneg (χ ij))
    ⟨ij₀, Finset.mem_univ ij₀, mul_self_pos.mpr hij₀⟩

/-- Bundled `ℤ`-linear duality map sending each character `χ` to `v ↦ pelPairing χ v`. -/
def pelPairingLin (r s : ℕ) : (Fin r × Fin s → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin r × Fin s → ℤ) where
  toFun χ :=
    { toFun := fun v ↦ pelPairing χ v
      map_add' := fun v₁ v₂ ↦ pelPairing_add_right χ v₁ v₂
      map_smul' := fun n v ↦ by
        simp only [pelPairing, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' χ₁ χ₂ := LinearMap.ext fun v ↦ by
    change pelPairing (χ₁ + χ₂) v = pelPairing χ₁ v + pelPairing χ₂ v
    rw [pelPairing_comm, pelPairing_add_right, pelPairing_comm v χ₁, pelPairing_comm v χ₂]
  map_smul' n χ := LinearMap.ext fun v ↦ by
    change pelPairing (n • χ) v = n * pelPairing χ v
    simp only [pelPairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Evaluation rule for `pelPairingLin`. -/
@[scoped simp] theorem pelPairingLin_apply (r s : ℕ) (χ v : Fin r × Fin s → ℤ) :
    pelPairingLin r s χ v = pelPairing χ v := rfl

/-- Nondegeneracy of the Serre–Tate pairing: `pelPairingLin r s` is injective. -/
theorem pelPairingLin_injective (r s : ℕ) : Function.Injective (pelPairingLin r s) := by
  intro χ₁ χ₂ h
  ext ij
  have h1 : pelPairing χ₁ (Pi.single ij 1) = pelPairing χ₂ (Pi.single ij 1) :=
    LinearMap.congr_fun h (Pi.single ij 1)
  rwa [pelPairing_single_right, pelPairing_single_right] at h1

/-! ### 2. Saturated Sublattices, Prime Saturation, and Cotangent Annihilator Polarity -/

/-- A `ℤ`-submodule `L` is **saturated** if `n • v ∈ L` with `n ≠ 0` implies `v ∈ L`. -/
def IsSaturatedSublattice {r s : ℕ} (L : Submodule ℤ (Fin r × Fin s → ℤ)) : Prop :=
  ∀ (n : ℤ) (v : Fin r × Fin s → ℤ), n ≠ 0 → n • v ∈ L → v ∈ L

/-- A `ℤ`-submodule `L` is **`p`-saturated** if `(p : ℤ) ^ k • v ∈ L` implies `v ∈ L`. -/
def IsPrimeSaturated {r s : ℕ} (p : ℕ) (L : Submodule ℤ (Fin r × Fin s → ℤ)) : Prop :=
  ∀ (k : ℕ) (v : Fin r × Fin s → ℤ), ((p : ℤ) ^ k) • v ∈ L → v ∈ L

/-- Saturation is preserved by binary intersections of `ℤ`-submodules. -/
theorem isSaturatedSublattice_inf {r s : ℕ} {L₁ L₂ : Submodule ℤ (Fin r × Fin s → ℤ)}
    (h₁ : IsSaturatedSublattice L₁) (h₂ : IsSaturatedSublattice L₂) :
    IsSaturatedSublattice (L₁ ⊓ L₂) := fun n v hn hv ↦ ⟨h₁ n v hn hv.1, h₂ n v hn hv.2⟩

/-- The kernel of any `ℤ`-linear map into a torsion-free additive group is saturated. -/
theorem isSaturatedSublattice_ker {r s : ℕ} {M : Type*} [AddCommGroup M] [NoZeroSMulDivisors ℤ M]
    (f : (Fin r × Fin s → ℤ) →ₗ[ℤ] M) : IsSaturatedSublattice (LinearMap.ker f) := by
  intro n v hn hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [f.map_smul, smul_eq_zero] at hv
  exact hv.resolve_left hn

/-- Every globally saturated sublattice is `p`-saturated at every prime `p`. -/
theorem isPrimeSaturated_of_saturated {r s p : ℕ} [Fact (Nat.Prime p)]
    {L : Submodule ℤ (Fin r × Fin s → ℤ)} (hL : IsSaturatedSublattice L) :
    IsPrimeSaturated p L := fun k v hv ↦
  hL ((p : ℤ) ^ k) v (pow_ne_zero k (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)) hv
private theorem mem_of_nat_smul_of_forall_prime {r s : ℕ} {L : Submodule ℤ (Fin r × Fin s → ℤ)}
    (h : ∀ p : ℕ, Nat.Prime p → IsPrimeSaturated p L) :
    ∀ m : ℕ, 0 < m → ∀ v : Fin r × Fin s → ℤ, (m : ℤ) • v ∈ L → v ∈ L := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm v hv
    by_cases hm1 : m = 1
    · subst hm1
      simpa using hv
    · let p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hm1
      rcases Nat.minFac_dvd m with ⟨q, hmq⟩
      have hq_pos : 0 < q := by
        by_contra hq0
        have hq_eq : q = 0 := by omega
        rw [hq_eq, mul_zero] at hmq
        omega
      have hp2 : 2 ≤ p := hp.two_le
      have hmul : ((p : ℤ) ^ 1) • ((q : ℤ) • v) ∈ L := by
        rw [pow_one, smul_smul, ← Nat.cast_mul, ← hmq]
        exact hv
      exact ih q (by nlinarith) hq_pos v (h p hp 1 ((q : ℤ) • v) hmul)

/-- **Local-to-global saturation equivalence**: `L` is saturated iff `p`-saturated for all `p`. -/
theorem isSaturated_iff_forall_prime {r s : ℕ} (L : Submodule ℤ (Fin r × Fin s → ℤ)) :
    IsSaturatedSublattice L ↔ ∀ p : ℕ, Nat.Prime p → IsPrimeSaturated p L := by
  refine ⟨fun hL p hp k v hv ↦ hL ((p : ℤ) ^ k) v (pow_ne_zero k (by exact_mod_cast hp.ne_zero)) hv,
    fun h n v hn hv ↦ ?_⟩
  have hnat_mem : (n.natAbs : ℤ) • v ∈ L := by
    rcases Int.natAbs_eq n with h_eq | h_neg
    · rwa [← h_eq]
    · have hneg : (n.natAbs : ℤ) = -n := by omega
      rw [hneg, neg_smul]
      exact L.neg_mem hv
  exact mem_of_nat_smul_of_forall_prime h n.natAbs (Int.natAbs_pos.mpr hn) v hnat_mem

/-- Cocharacter / formal-tangent annihilator `{v | ∀ χ ∈ L, pelPairing χ v = 0}`. -/
def cocharOrth {r s : ℕ} (L : Submodule ℤ (Fin r × Fin s → ℤ)) :
    Submodule ℤ (Fin r × Fin s → ℤ) where
  carrier := {v | ∀ χ ∈ L, pelPairing χ v = 0}
  zero_mem' χ _ := pelPairing_zero_right χ
  add_mem' {v₁ v₂} hv₁ hv₂ χ hχ := by rw [pelPairing_add_right, hv₁ χ hχ, hv₂ χ hχ, add_zero]
  smul_mem' n {v} hv χ hχ := by
    have hsmul := (pelPairingLin r s χ).map_smul n v
    simp only [pelPairingLin_apply, smul_eq_mul] at hsmul
    rw [hsmul, hv χ hχ, mul_zero]

/-- Character annihilator `{χ | ∀ v ∈ M, pelPairing χ v = 0}` of a tangent sublattice `M`. -/
def charOrth {r s : ℕ} (M : Submodule ℤ (Fin r × Fin s → ℤ)) :
    Submodule ℤ (Fin r × Fin s → ℤ) where
  carrier := {χ | ∀ v ∈ M, pelPairing χ v = 0}
  zero_mem' v _ := by rw [pelPairing_comm, pelPairing_zero_right]
  add_mem' {χ₁ χ₂} hχ₁ hχ₂ v hv := by
    rw [pelPairing_comm, pelPairing_add_right, pelPairing_comm v, pelPairing_comm v,
      hχ₁ v hv, hχ₂ v hv, add_zero]
  smul_mem' n {χ} hχ v hv := by
    have hsmul := LinearMap.congr_fun ((pelPairingLin r s).map_smul n χ) v
    simp only [LinearMap.smul_apply, pelPairingLin_apply, smul_eq_mul] at hsmul
    rw [hsmul, hχ v hv, mul_zero]

/-- Membership characterization for `cocharOrth`. -/
theorem mem_cocharOrth_iff {r s : ℕ} {L : Submodule ℤ (Fin r × Fin s → ℤ)}
    {v : Fin r × Fin s → ℤ} : v ∈ cocharOrth L ↔ ∀ χ ∈ L, pelPairing χ v = 0 := Iff.rfl

/-- Membership characterization for `charOrth`. -/
theorem mem_charOrth_iff {r s : ℕ} {M : Submodule ℤ (Fin r × Fin s → ℤ)}
    {χ : Fin r × Fin s → ℤ} : χ ∈ charOrth M ↔ ∀ v ∈ M, pelPairing χ v = 0 := Iff.rfl

/-- Every cocharacter annihilator `cocharOrth L` is automatically saturated. -/
theorem isSaturatedSublattice_cocharOrth {r s : ℕ} (L : Submodule ℤ (Fin r × Fin s → ℤ)) :
    IsSaturatedSublattice (cocharOrth L) := by
  intro n v hn hv χ hχ
  have hsmul := (pelPairingLin r s χ).map_smul n v
  simp only [pelPairingLin_apply, smul_eq_mul] at hsmul
  exact (mul_eq_zero.mp (hsmul.symm.trans (hv χ hχ))).resolve_left hn

/-- Every character annihilator `charOrth M` is automatically saturated. -/
theorem isSaturatedSublattice_charOrth {r s : ℕ} (M : Submodule ℤ (Fin r × Fin s → ℤ)) :
    IsSaturatedSublattice (charOrth M) := by
  intro n χ hn hχ v hv
  have hsmul := LinearMap.congr_fun ((pelPairingLin r s).map_smul n χ) v
  simp only [LinearMap.smul_apply, pelPairingLin_apply, smul_eq_mul] at hsmul
  exact (mul_eq_zero.mp (hsmul.symm.trans (hχ v hv))).resolve_left hn

/-- Galois unit inclusion `L ≤ charOrth (cocharOrth L)`. -/
theorem le_charOrth_cocharOrth {r s : ℕ} (L : Submodule ℤ (Fin r × Fin s → ℤ)) :
    L ≤ charOrth (cocharOrth L) := fun χ hχ _ hv ↦ hv χ hχ

/-- Triple-annihilator stabilization `charOrth (cocharOrth (charOrth M)) = charOrth M`. -/
@[scoped simp] theorem charOrth_cocharOrth_charOrth {r s : ℕ}
    (M : Submodule ℤ (Fin r × Fin s → ℤ)) : charOrth (cocharOrth (charOrth M)) = charOrth M :=
  le_antisymm (fun _ hχ v hv ↦ hχ v fun _ h' ↦ h' v hv) (le_charOrth_cocharOrth (charOrth M))

/-- Coordinate-block sublattice supported on a finite subset `S ⊆ Fin r × Fin s`. -/
def coordSublattice {r s : ℕ} (S : Finset (Fin r × Fin s)) :
    Submodule ℤ (Fin r × Fin s → ℤ) where
  carrier := {v | ∀ ij : Fin r × Fin s, ij ∉ S → v ij = 0}
  zero_mem' _ _ := rfl
  add_mem' {u v} hu hv ij hij := by simp [hu ij hij, hv ij hij]
  smul_mem' _ {v} hv ij hij := by simp [hv ij hij]

/-- Membership characterization for `coordSublattice S`. -/
theorem mem_coordSublattice_iff {r s : ℕ} {S : Finset (Fin r × Fin s)}
    {v : Fin r × Fin s → ℤ} : v ∈ coordSublattice S ↔ ∀ ij : Fin r × Fin s, ij ∉ S → v ij = 0 :=
  Iff.rfl

/-- Every coordinate-block sublattice `coordSublattice S` is saturated. -/
theorem isSaturated_coordSublattice {r s : ℕ} (S : Finset (Fin r × Fin s)) :
    IsSaturatedSublattice (coordSublattice S) := by
  intro n v hn hv ij hij
  have hmul : n * v ij = 0 := by simpa [Pi.smul_apply, smul_eq_mul] using hv ij hij
  exact (mul_eq_zero.mp hmul).resolve_left hn

/-- Exact orthogonal complement `cocharOrth (coordSublattice S) = coordSublattice Sᶜ`. -/
theorem cocharOrth_coordSublattice {r s : ℕ} (S : Finset (Fin r × Fin s)) :
    cocharOrth (coordSublattice S) = coordSublattice Sᶜ := by
  ext v
  simp only [mem_cocharOrth_iff, mem_coordSublattice_iff, Finset.mem_compl, not_not]
  constructor
  · intro hv ij hij
    have hsingle : (Pi.single ij 1 : Fin r × Fin s → ℤ) ∈ coordSublattice S := fun ab hab ↦
      Pi.single_eq_of_ne (fun heq : ab = ij ↦ hab (heq.symm ▸ hij)) 1
    have h0 := hv (Pi.single ij 1) hsingle
    rw [pelPairing_comm, pelPairing_single_right] at h0
    exact h0
  · intro hv χ hχ
    refine Finset.sum_eq_zero fun ij _ ↦ ?_
    by_cases hij : ij ∈ S
    · rw [hv ij hij, mul_zero]
    · rw [hχ ij hij, zero_mul]

/-- Double-orthogonal reflexivity of `coordSublattice S`. -/
theorem charOrth_cocharOrth_coordSublat {r s : ℕ} (S : Finset (Fin r × Fin s)) :
    charOrth (cocharOrth (coordSublattice S)) = coordSublattice S := by
  have hsymm : ∀ M : Submodule ℤ (Fin r × Fin s → ℤ), charOrth M = cocharOrth M := fun M ↦ by
    ext χ
    exact ⟨fun h v hv ↦ pelPairing_comm v χ ▸ h v hv, fun h v hv ↦ pelPairing_comm χ v ▸ h v hv⟩
  rw [cocharOrth_coordSublattice, hsymm, cocharOrth_coordSublattice, compl_compl]

/-- Canonical `ℤ`-linear equivalence between `coordSublattice S` and `(S → ℤ)`. -/
def coordSublatticeEquiv {r s : ℕ} (S : Finset (Fin r × Fin s)) :
    coordSublattice S ≃ₗ[ℤ] (S → ℤ) where
  toFun v ij := v.1 ij.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun ij ↦ if h : ij ∈ S then f ⟨ij, h⟩ else 0, fun _ hij ↦ by simp [hij]⟩
  left_inv v := by
    ext ij
    by_cases hij : ij ∈ S
    · simp [hij]
    · simp [hij, v.2 ij hij]
  right_inv f := by
    ext ⟨ij, hij⟩
    simp [hij]

/-- Injectivity of `coordSublatticeEquiv S`. -/
theorem coordSublatticeEquiv_injective {r s : ℕ} (S : Finset (Fin r × Fin s)) :
    Function.Injective (coordSublatticeEquiv S) := (coordSublatticeEquiv S).injective

/-- **Rank complementarity for coordinate sublattices**: `coordSublattice S` is finite and
`finrank(coordSublattice S) + finrank(cocharOrth (coordSublattice S)) = r * s`. -/
theorem finrank_coordSublattice_add_orth {r s : ℕ} (S : Finset (Fin r × Fin s)) :
    Module.Finite ℤ (coordSublattice S) ∧
      Module.finrank ℤ (coordSublattice S) +
        Module.finrank ℤ (cocharOrth (coordSublattice S)) = r * s := by
  refine ⟨Module.Finite.equiv (coordSublatticeEquiv S).symm, ?_⟩
  rw [cocharOrth_coordSublattice]
  have h1 : Module.finrank ℤ (coordSublattice S) = S.card := by
    rw [LinearEquiv.finrank_eq (coordSublatticeEquiv S), Module.finrank_pi, Fintype.card_coe]
  have h2 : Module.finrank ℤ (coordSublattice Sᶜ) = Sᶜ.card := by
    rw [LinearEquiv.finrank_eq (coordSublatticeEquiv Sᶜ), Module.finrank_pi, Fintype.card_coe]
  rw [h1, h2, Finset.card_add_card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-! ### 3. Formal Torus Coordinate Rings, Toric Binomials, and Torsion Translates -/

/-- Nonnegative positive-part exponent vector `χ⁺ (i, j) = |max(χ(i, j), 0)|`. -/
def pelPosPart {r s : ℕ} (χ : Fin r × Fin s → ℤ) : Fin r × Fin s → ℕ :=
  fun ij ↦ Int.natAbs (max (χ ij) 0)

/-- Nonnegative negative-part exponent vector `χ⁻ (i, j) = |max(-χ(i, j), 0)|`. -/
def pelNegPart {r s : ℕ} (χ : Fin r × Fin s → ℤ) : Fin r × Fin s → ℕ :=
  fun ij ↦ Int.natAbs (max (-χ ij) 0)
private def pelCancelExp {r s : ℕ} (χ₁ χ₂ : Fin r × Fin s → ℤ) : Fin r × Fin s → ℕ :=
  fun ij ↦ min (pelPosPart χ₁ ij + pelPosPart χ₂ ij) (pelNegPart χ₁ ij + pelNegPart χ₂ ij)
private theorem pelPosPart_neg {r s : ℕ} (χ : Fin r × Fin s → ℤ) :
    pelPosPart (-χ) = pelNegPart χ := funext fun ij ↦ by simp [pelPosPart, pelNegPart]
private theorem pelNegPart_neg {r s : ℕ} (χ : Fin r × Fin s → ℤ) :
    pelNegPart (-χ) = pelPosPart χ := funext fun ij ↦ by simp [pelPosPart, pelNegPart]

/-- Strict positivity of `pelPosPart` and `pelNegPart` at any positive coordinate `0 < χ ij`. -/
theorem pelPosNeg_pos_of_pos {r s : ℕ} {χ : Fin r × Fin s → ℤ} {ij : Fin r × Fin s}
    (h : 0 < χ ij) : 0 < pelPosPart χ ij ∧ 0 < pelNegPart (-χ) ij := by
  have hp : 0 < pelPosPart χ ij := by
    unfold pelPosPart
    rw [max_eq_left (le_of_lt h)]
    exact Int.natAbs_pos.mpr (ne_of_gt h)
  exact ⟨hp, pelNegPart_neg χ ▸ hp⟩

/-- Signed decomposition `χ⁺ (i, j) - χ⁻ (i, j) = χ (i, j)` in `ℤ`. -/
theorem pelPosPart_sub_pelNegPart {r s : ℕ} (χ : Fin r × Fin s → ℤ) (ij : Fin r × Fin s) :
    (pelPosPart χ ij : ℤ) - (pelNegPart χ ij : ℤ) = χ ij := by
  unfold pelPosPart pelNegPart
  by_cases h : 0 ≤ χ ij
  · rw [max_eq_left h, max_eq_right (by omega), Int.natAbs_of_nonneg h]
    simp
  · have hle : 0 ≤ -χ ij := by omega
    rw [max_eq_right (by omega), max_eq_left hle, Int.natAbs_of_nonneg hle]
    simp

/-- Disjointness of positive and negative character supports. -/
theorem min_pelPosPart_pelNegPart {r s : ℕ} (χ : Fin r × Fin s → ℤ) (ij : Fin r × Fin s) :
    min (pelPosPart χ ij) (pelNegPart χ ij) = 0 := by
  unfold pelPosPart pelNegPart
  by_cases h : 0 ≤ χ ij
  · rw [max_eq_right (by omega : -χ ij ≤ 0)]
    simp
  · rw [max_eq_right (by omega : χ ij ≤ 0)]
    simp
private theorem pelCancelExp_add_parts {r s : ℕ} (χ₁ χ₂ : Fin r × Fin s → ℤ) :
    pelCancelExp χ₁ χ₂ + pelPosPart (χ₁ + χ₂) = pelPosPart χ₁ + pelPosPart χ₂ ∧
      pelCancelExp χ₁ χ₂ + pelNegPart (χ₁ + χ₂) = pelNegPart χ₁ + pelNegPart χ₂ := by
  have key : ∀ ij, pelCancelExp χ₁ χ₂ ij + pelPosPart (χ₁ + χ₂) ij =
      pelPosPart χ₁ ij + pelPosPart χ₂ ij ∧
        pelCancelExp χ₁ χ₂ ij + pelNegPart (χ₁ + χ₂) ij =
          pelNegPart χ₁ ij + pelNegPart χ₂ ij := fun ij ↦ by
    have h1 := pelPosPart_sub_pelNegPart χ₁ ij
    have h2 := pelPosPart_sub_pelNegPart χ₂ ij
    have h12 := pelPosPart_sub_pelNegPart (χ₁ + χ₂) ij
    have hm12 := min_pelPosPart_pelNegPart (χ₁ + χ₂) ij
    simp only [Pi.add_apply, pelCancelExp] at h12 ⊢
    omega
  exact ⟨funext fun ij ↦ (key ij).1, funext fun ij ↦ (key ij).2⟩

/-- Shifted multiplicative formal torus monomial `∏ (i, j), (1 + T_{i, j})^{e(i, j)}`. -/
noncomputable def torusMonomial (R : Type*) [CommRing R] {r s : ℕ} (e : Fin r × Fin s → ℕ) :
    MvPowerSeries (Fin r × Fin s) R := ∏ ij : Fin r × Fin s, (1 + MvPowerSeries.X ij) ^ e ij

/-- Multiplicativity of `torusMonomial` under addition of nonnegative exponent vectors. -/
theorem torusMonomial_add (R : Type*) [CommRing R] {r s : ℕ} (e₁ e₂ : Fin r × Fin s → ℕ) :
    torusMonomial R (e₁ + e₂) = torusMonomial R e₁ * torusMonomial R e₂ := by
  unfold torusMonomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun ij _ ↦ by simp [Pi.add_apply, pow_add]

/-- Every `torusMonomial R e` has constant coefficient `1` at `T = 0`. -/
@[scoped simp] theorem constantCoeff_torusMonomial (R : Type*) [CommRing R] {r s : ℕ}
    (e : Fin r × Fin s → ℕ) : MvPowerSeries.constantCoeff (torusMonomial R e) = 1 := by
  unfold torusMonomial
  rw [map_prod]
  exact Finset.prod_eq_one fun _ _ ↦ by simp

/-- Every formal torus monomial `torusMonomial R e` is a unit in the formal power series ring. -/
theorem isUnit_torusMonomial (R : Type*) [CommRing R] {r s : ℕ} (e : Fin r × Fin s → ℕ) :
    IsUnit (torusMonomial R e) :=
  IsUnit.of_mul_eq_one (MvPowerSeries.invOfUnit (torusMonomial R e) 1)
    (MvPowerSeries.mul_invOfUnit (torusMonomial R e) 1 (constantCoeff_torusMonomial R e))
private theorem single_ne_zero_aux {r s : ℕ} (ij : Fin r × Fin s) {k : ℕ} (hk : k ≠ 0) :
    (Finsupp.single ij k : Fin r × Fin s →₀ ℕ) ≠ 0 := fun h ↦ by
  have hc := Finsupp.ext_iff.mp h ij
  simp [hk] at hc
private theorem not_single_le_single_of_ne {r s : ℕ} {ij₁ ij₂ : Fin r × Fin s}
    (hne : ij₁ ≠ ij₂) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (k₂ : ℕ) :
    ¬ (Finsupp.single ij₁ k₁ ≤ Finsupp.single ij₂ k₂) := fun hle ↦ by
  have hc := hle ij₁
  rw [Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right (Ne.symm hne)] at hc
  omega
private theorem coeff_single_one_mul {R : Type*} [CommRing R] {r s : ℕ}
    (ij : Fin r × Fin s) (φ ψ : MvPowerSeries (Fin r × Fin s) R) :
    MvPowerSeries.coeff (Finsupp.single ij 1) (φ * ψ) =
      MvPowerSeries.constantCoeff φ * MvPowerSeries.coeff (Finsupp.single ij 1) ψ +
        MvPowerSeries.coeff (Finsupp.single ij 1) φ * MvPowerSeries.constantCoeff ψ := by
  classical
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
    Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map, Finset.Nat.antidiagonal_zero]
  simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
private theorem coeff_single_one_one_add_X_pow (R : Type*) [CommRing R] {r s : ℕ}
    (ij ab : Fin r × Fin s) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single ij 1)
        ((1 + MvPowerSeries.X ab : MvPowerSeries (Fin r × Fin s) R) ^ n) =
      if ij = ab then (n : R) else 0 := by
  have hs_ne := single_ne_zero_aux ij one_ne_zero
  induction n with
  | zero => simp [MvPowerSeries.coeff_one, hs_ne]
  | succ n ih =>
    have hc1 : MvPowerSeries.constantCoeff
        ((1 + MvPowerSeries.X ab : MvPowerSeries (Fin r × Fin s) R) ^ n) = 1 := by simp
    have hc2 : MvPowerSeries.constantCoeff
        (1 + MvPowerSeries.X ab : MvPowerSeries (Fin r × Fin s) R) = 1 := by simp
    rw [pow_succ, coeff_single_one_mul, hc1, hc2, one_mul, mul_one, ih, map_add]
    have h1 : MvPowerSeries.coeff (Finsupp.single ij 1)
        (1 : MvPowerSeries (Fin r × Fin s) R) = 0 := by simp [MvPowerSeries.coeff_one, hs_ne]
    rw [h1, zero_add, MvPowerSeries.coeff_index_single_X]
    by_cases hab : ij = ab
    · subst hab
      simp [Nat.cast_add, add_comm]
    · simp [hab]

/-- **Degree-1 formal-logarithm linearization**: `coeff(T_{i,j}, torusMonomial R e) = e(i, j)`. -/
theorem coeff_single_one_torusMonomial (R : Type*) [CommRing R] {r s : ℕ}
    (e : Fin r × Fin s → ℕ) (ij : Fin r × Fin s) :
    MvPowerSeries.coeff (Finsupp.single ij 1) (torusMonomial R e) = (e ij : R) := by
  unfold torusMonomial
  have hs_ne := single_ne_zero_aux ij one_ne_zero
  have hprod : ∀ S : Finset (Fin r × Fin s),
      (MvPowerSeries.constantCoeff
          (∏ ab ∈ S, (1 + MvPowerSeries.X ab : MvPowerSeries (Fin r × Fin s) R) ^ e ab) = 1) ∧
        MvPowerSeries.coeff (Finsupp.single ij 1)
            (∏ ab ∈ S, (1 + MvPowerSeries.X ab : MvPowerSeries (Fin r × Fin s) R) ^ e ab) =
          ∑ ab ∈ S, if ij = ab then (e ab : R) else 0 := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => exact ⟨by simp, by simp [MvPowerSeries.coeff_one, hs_ne]⟩
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hca : MvPowerSeries.constantCoeff
          ((1 + MvPowerSeries.X a : MvPowerSeries (Fin r × Fin s) R) ^ e a) = 1 := by simp
      exact ⟨by rw [map_mul, hca, ih.1, mul_one], by
        rw [coeff_single_one_mul, hca, ih.1, one_mul, mul_one, ih.2,
          coeff_single_one_one_add_X_pow, add_comm]⟩
  rw [(hprod Finset.univ).2]
  simp

/-- Identity-centered toric binomial generator `(1 + T)^{χ⁺} - (1 + T)^{χ⁻}`. -/
noncomputable def subtorusBinomial (R : Type*) [CommRing R] {r s : ℕ}
    (χ : Fin r × Fin s → ℤ) : MvPowerSeries (Fin r × Fin s) R :=
  torusMonomial R (pelPosPart χ) - torusMonomial R (pelNegPart χ)

/-- Every `subtorusBinomial R χ` vanishes at the identity point `T = 0`. -/
@[scoped simp] theorem constantCoeff_subtorusBinomial (R : Type*) [CommRing R] {r s : ℕ}
    (χ : Fin r × Fin s → ℤ) : MvPowerSeries.constantCoeff (subtorusBinomial R χ) = 0 := by
  simp [subtorusBinomial]

/-- **Exact cotangent linear form**: `coeff(T_{i,j}, subtorusBinomial R χ) = χ(i, j)`. -/
@[scoped simp] theorem coeff_single_one_subtorusBinomial (R : Type*) [CommRing R] {r s : ℕ}
    (χ : Fin r × Fin s → ℤ) (ij : Fin r × Fin s) :
    MvPowerSeries.coeff (Finsupp.single ij 1) (subtorusBinomial R χ) = (χ ij : R) := by
  unfold subtorusBinomial
  rw [map_sub, coeff_single_one_torusMonomial, coeff_single_one_torusMonomial]
  simpa [Int.cast_sub] using congr_arg (Int.cast (R := R)) (pelPosPart_sub_pelNegPart χ ij)

/-- Over `[CharZero R]`, `χ ↦ subtorusBinomial R χ` is injective on `Fin r × Fin s → ℤ`. -/
theorem subtorusBinomial_injective (R : Type*) [CommRing R] [CharZero R] (r s : ℕ) :
    Function.Injective (subtorusBinomial R (r := r) (s := s)) := by
  intro χ₁ χ₂ h
  ext ij
  have hij := congr_arg (MvPowerSeries.coeff (Finsupp.single ij 1)) h
  rw [coeff_single_one_subtorusBinomial, coeff_single_one_subtorusBinomial] at hij
  exact Int.cast_injective hij

/-- Multiplicative-character translation `(charMap, orderBound)` with values in `Rˣ`. -/
structure TorsionCharShift (R : Type*) [CommRing R] (r s : ℕ) where
  /-- Multiplicative character homomorphism `Multiplicative (Fin r × Fin s → ℤ) →* Rˣ`. -/
  charMap : Multiplicative (Fin r × Fin s → ℤ) →* Rˣ
  /-- Finite torsion exponent bound `N`. -/
  orderBound : ℕ

/-- Extensionality for `TorsionCharShift`. -/
@[scoped ext] theorem torsionCharShift_ext {R : Type*} [CommRing R] {r s : ℕ}
    {S₁ S₂ : TorsionCharShift R r s} (hc : S₁.charMap = S₂.charMap)
    (ho : S₁.orderBound = S₂.orderBound) : S₁ = S₂ := by
  cases S₁
  cases S₂
  congr

/-- Finite-order torsion predicate: `2 ≤ orderBound` and `charMap(χ) ^ orderBound = 1`. -/
def IsTorsionShift {R : Type*} [CommRing R] {r s : ℕ} (S : TorsionCharShift R r s) : Prop :=
  2 ≤ S.orderBound ∧
    ∀ χ : Fin r × Fin s → ℤ, S.charMap (Multiplicative.ofAdd χ) ^ S.orderBound = 1

/-- Shifted toric binomial `(1 + T)^{χ⁺} - ζ(χ) · (1 + T)^{χ⁻}` for a multiplicative coset. -/
noncomputable def torsionBinomial {R : Type*} [CommRing R] {r s : ℕ}
    (ζ : Multiplicative (Fin r × Fin s → ℤ) →* Rˣ) (χ : Fin r × Fin s → ℤ) :
    MvPowerSeries (Fin r × Fin s) R :=
  torusMonomial R (pelPosPart χ) -
    MvPowerSeries.C ((ζ (Multiplicative.ofAdd χ) : Rˣ) : R) * torusMonomial R (pelNegPart χ)

/-- Vanishing of `torsionBinomial` on the zero character. -/
@[scoped simp] theorem torsionBinomial_zero {R : Type*} [CommRing R] {r s : ℕ}
    (ζ : Multiplicative (Fin r × Fin s → ℤ) →* Rˣ) :
    torsionBinomial ζ (0 : Fin r × Fin s → ℤ) = 0 := by
  have hp0 : pelPosPart (0 : Fin r × Fin s → ℤ) = 0 := funext fun _ ↦ rfl
  have hn0 : pelNegPart (0 : Fin r × Fin s → ℤ) = 0 := funext fun _ ↦ rfl
  unfold torsionBinomial
  rw [ofAdd_zero, map_one, Units.val_one, map_one, one_mul, hp0, hn0, sub_self]
private theorem torsionBinomial_eq_subtorusBinomial_of_eq_one {R : Type*} [CommRing R] {r s : ℕ}
    {ζ : Multiplicative (Fin r × Fin s → ℤ) →* Rˣ} {χ : Fin r × Fin s → ℤ}
    (hζ : ζ (Multiplicative.ofAdd χ) = 1) : torsionBinomial ζ χ = subtorusBinomial R χ := by
  simp [torsionBinomial, subtorusBinomial, hζ]

/-- Constant coefficient of `torsionBinomial ζ χ` at `T = 0` vanishes iff `ζ (ofAdd χ) = 1`. -/
theorem constCoeff_torsionBinomial_iff {R : Type*} [CommRing R] {r s : ℕ}
    (ζ : Multiplicative (Fin r × Fin s → ℤ) →* Rˣ) (χ : Fin r × Fin s → ℤ) :
    MvPowerSeries.constantCoeff (torsionBinomial ζ χ) = 0 ↔ ζ (Multiplicative.ofAdd χ) = 1 := by
  unfold torsionBinomial
  rw [map_sub, map_mul, constantCoeff_torusMonomial, constantCoeff_torusMonomial,
    MvPowerSeries.constantCoeff_C, mul_one, sub_eq_zero, eq_comm]
  exact ⟨fun h ↦ Units.ext h, fun h ↦ by rw [h, Units.val_one]⟩

/-- Over `[CharZero R]`, `torsionBinomial ζ` is injective whenever `ζ` restricts to `1`. -/
theorem torsionBinomial_inj_of_one {R : Type*} [CommRing R] [CharZero R] {r s : ℕ}
    {ζ : Multiplicative (Fin r × Fin s → ℤ) →* Rˣ}
    (hζ : ∀ χ : Fin r × Fin s → ℤ, ζ (Multiplicative.ofAdd χ) = 1) :
    Function.Injective (torsionBinomial ζ) := by
  have heq : torsionBinomial ζ = subtorusBinomial R (r := r) (s := s) :=
    funext fun χ ↦ torsionBinomial_eq_subtorusBinomial_of_eq_one (hζ χ)
  exact heq ▸ subtorusBinomial_injective R r s

/-- Formal subtorus ideal generated by `subtorusBinomial R χ` for `χ ∈ L`. -/
noncomputable def subtorusIdeal (R : Type*) [CommRing R] {r s : ℕ}
    (L : Submodule ℤ (Fin r × Fin s → ℤ)) : Ideal (MvPowerSeries (Fin r × Fin s) R) :=
  Ideal.span (subtorusBinomial R '' (L : Set (Fin r × Fin s → ℤ)))

/-- Formal torsion-translate ideal generated by `torsionBinomial S.charMap χ` for `χ ∈ L`. -/
noncomputable def torsionIdeal {R : Type*} [CommRing R] {r s : ℕ}
    (L : Submodule ℤ (Fin r × Fin s → ℤ)) (S : TorsionCharShift R r s) :
    Ideal (MvPowerSeries (Fin r × Fin s) R) :=
  Ideal.span (torsionBinomial S.charMap '' (L : Set (Fin r × Fin s → ℤ)))
private theorem linear_comb_sub_ring {A : Type*} [CommRing A]
    (u p12 p1 p2 n12 n1 n2 c1 c2 : A) (hp : u * p12 = p1 * p2) (hn : u * n12 = n1 * n2) :
    u * (p12 - (c1 * c2) * n12) = p2 * (p1 - c1 * n1) + c1 * n1 * (p2 - c2 * n2) := by
  calc
    u * (p12 - (c1 * c2) * n12) = u * p12 - (c1 * c2) * (u * n12) := by ring
    _ = p1 * p2 - (c1 * c2) * (n1 * n2) := by rw [hp, hn]
    _ = p2 * (p1 - c1 * n1) + c1 * n1 * (p2 - c2 * n2) := by ring
private theorem torsionBinomial_add_mem_span {R : Type*} [CommRing R] {r s : ℕ}
    (ζ : Multiplicative (Fin r × Fin s → ℤ) →* Rˣ) {I : Ideal (MvPowerSeries (Fin r × Fin s) R)}
    {χ₁ χ₂ : Fin r × Fin s → ℤ}
    (h₁ : torsionBinomial ζ χ₁ ∈ I) (h₂ : torsionBinomial ζ χ₂ ∈ I) :
    torsionBinomial ζ (χ₁ + χ₂) ∈ I := by
  let U := torusMonomial R (pelCancelExp χ₁ χ₂)
  let Uinv := MvPowerSeries.invOfUnit U 1
  have hUinv : Uinv * U = 1 :=
    (mul_comm Uinv U).trans (MvPowerSeries.mul_invOfUnit U 1 (constantCoeff_torusMonomial R _))
  have hpos : U * torusMonomial R (pelPosPart (χ₁ + χ₂)) =
      torusMonomial R (pelPosPart χ₁) * torusMonomial R (pelPosPart χ₂) := by
    rw [← torusMonomial_add, (pelCancelExp_add_parts χ₁ χ₂).1, torusMonomial_add]
  have hneg : U * torusMonomial R (pelNegPart (χ₁ + χ₂)) =
      torusMonomial R (pelNegPart χ₁) * torusMonomial R (pelNegPart χ₂) := by
    rw [← torusMonomial_add, (pelCancelExp_add_parts χ₁ χ₂).2, torusMonomial_add]
  have hζ : MvPowerSeries.C (σ := Fin r × Fin s) ((ζ (Multiplicative.ofAdd (χ₁ + χ₂)) : Rˣ) : R) =
      MvPowerSeries.C ((ζ (Multiplicative.ofAdd χ₁) : Rˣ) : R) *
        MvPowerSeries.C ((ζ (Multiplicative.ofAdd χ₂) : Rˣ) : R) := by
    rw [ofAdd_add, map_mul, Units.val_mul, map_mul]
  have hmul : U * torsionBinomial ζ (χ₁ + χ₂) =
      torusMonomial R (pelPosPart χ₂) * torsionBinomial ζ χ₁ +
        MvPowerSeries.C ((ζ (Multiplicative.ofAdd χ₁) : Rˣ) : R) *
          torusMonomial R (pelNegPart χ₁) * torsionBinomial ζ χ₂ := by
    unfold torsionBinomial
    rw [hζ]
    exact linear_comb_sub_ring U _ _ _ _ _ _ _ _ hpos hneg
  have hfinal := I.mul_mem_left Uinv (hmul ▸ I.add_mem (I.mul_mem_left _ h₁) (I.mul_mem_left _ h₂))
  rwa [← mul_assoc, hUinv, one_mul] at hfinal
private theorem neg_sub_ring {A : Type*} [CommRing A] (a b u uinv : A) (hu : uinv * u = 1) :
    b - uinv * a = -uinv * (a - u * b) := by
  calc
    b - uinv * a = (uinv * u) * b - uinv * a := by rw [hu, one_mul]
    _ = -uinv * (a - u * b) := by ring
private theorem torsionBinomial_neg_mem_span {R : Type*} [CommRing R] {r s : ℕ}
    (ζ : Multiplicative (Fin r × Fin s → ℤ) →* Rˣ) {I : Ideal (MvPowerSeries (Fin r × Fin s) R)}
    {χ : Fin r × Fin s → ℤ} (h : torsionBinomial ζ χ ∈ I) :
    torsionBinomial ζ (-χ) ∈ I := by
  have hunit : MvPowerSeries.C (σ := Fin r × Fin s) (((ζ (Multiplicative.ofAdd χ))⁻¹ : Rˣ) : R) *
      MvPowerSeries.C ((ζ (Multiplicative.ofAdd χ) : Rˣ) : R) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hid : torsionBinomial ζ (-χ) =
      -MvPowerSeries.C (σ := Fin r × Fin s) (((ζ (Multiplicative.ofAdd χ))⁻¹ : Rˣ) : R) *
        torsionBinomial ζ χ := by
    unfold torsionBinomial
    rw [pelPosPart_neg, pelNegPart_neg, ofAdd_neg, map_inv]
    exact neg_sub_ring _ _ _ _ hunit
  exact hid ▸ I.mul_mem_left _ h

/-- **Formal toric basis-generation theorem**: `torsionIdeal (span ℤ G) S` is generated by `G`. -/
theorem torsionIdeal_span_eq {R : Type*} [CommRing R] {r s : ℕ}
    (G : Set (Fin r × Fin s → ℤ)) (S : TorsionCharShift R r s) :
    torsionIdeal (Submodule.span ℤ G) S = Ideal.span (torsionBinomial S.charMap '' G) := by
  refine le_antisymm ?_ (Ideal.span_mono (Set.image_mono Submodule.subset_span))
  rw [torsionIdeal, Ideal.span_le]
  rintro _ ⟨χ, hχ, rfl⟩
  let J := Ideal.span (torsionBinomial S.charMap '' G)
  change torsionBinomial S.charMap χ ∈ J
  refine Submodule.span_induction (p := fun x _ ↦ torsionBinomial S.charMap x ∈ J)
    (fun x hx ↦ Ideal.subset_span ⟨x, hx, rfl⟩) (by simp)
    (fun _ _ _ _ hx hy ↦ torsionBinomial_add_mem_span S.charMap hx hy)
    (fun n x _ hx ↦ ?_) hχ
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_smul, one_smul]
    exact torsionBinomial_add_mem_span S.charMap ih hx
  | pred k ih =>
    rw [sub_eq_add_neg, add_smul, neg_one_smul]
    exact torsionBinomial_add_mem_span S.charMap ih (torsionBinomial_neg_mem_span S.charMap hx)

/-- Every formal series in `subtorusIdeal R L` vanishes at the identity point `T = 0`. -/
theorem constCoeff_zero_of_subtorusIdeal {R : Type*} [CommRing R] {r s : ℕ}
    {L : Submodule ℤ (Fin r × Fin s → ℤ)} {f : MvPowerSeries (Fin r × Fin s) R}
    (hf : f ∈ subtorusIdeal R L) : MvPowerSeries.constantCoeff f = 0 := by
  refine (Ideal.span_le.mpr ?_ : subtorusIdeal R L ≤ RingHom.ker MvPowerSeries.constantCoeff) hf
  rintro _ ⟨χ, -, rfl⟩
  exact constantCoeff_subtorusBinomial R χ
private theorem torsionIdeal_eq_subtorusIdeal_of_forall_one {R : Type*} [CommRing R] {r s : ℕ}
    (L : Submodule ℤ (Fin r × Fin s → ℤ)) (S : TorsionCharShift R r s)
    (h : ∀ χ ∈ L, S.charMap (Multiplicative.ofAdd χ) = 1) :
    torsionIdeal L S = subtorusIdeal R L := by
  unfold torsionIdeal subtorusIdeal
  congr 1
  ext g
  simp only [Set.mem_image]
  exact ⟨fun ⟨χ, hχ, hg⟩ ↦ ⟨χ, hχ,
      (torsionBinomial_eq_subtorusBinomial_of_eq_one (h χ hχ)).symm.trans hg⟩,
    fun ⟨χ, hχ, hg⟩ ↦ ⟨χ, hχ,
      (torsionBinomial_eq_subtorusBinomial_of_eq_one (h χ hχ)).trans hg⟩⟩

/-- **Origin-incidence criterion**: `torsionIdeal L S` vanishes at `0` iff `charMap = 1` on `L`. -/
theorem torsionIdeal_passes_origin_iff {R : Type*} [CommRing R] {r s : ℕ}
    (L : Submodule ℤ (Fin r × Fin s → ℤ)) (S : TorsionCharShift R r s) :
    (∀ f ∈ torsionIdeal L S, MvPowerSeries.constantCoeff f = 0) ↔
      ∀ χ ∈ L, S.charMap (Multiplicative.ofAdd χ) = 1 :=
  ⟨fun h χ hχ ↦ (constCoeff_torsionBinomial_iff S.charMap χ).mp
      (h _ (Ideal.subset_span ⟨χ, hχ, rfl⟩)),
    fun h _ hf ↦ constCoeff_zero_of_subtorusIdeal
      ((torsionIdeal_eq_subtorusIdeal_of_forall_one L S h) ▸ hf)⟩

/-- First-order Zariski tangent evaluation `∑ (i, j), v(i, j) · coeff(T_{i, j}, f)` at `T = 0`. -/
noncomputable def formalTangentEval (R : Type*) [CommRing R] {r s : ℕ}
    (v : Fin r × Fin s → ℤ) (f : MvPowerSeries (Fin r × Fin s) R) : R :=
  ∑ ij : Fin r × Fin s, (v ij : R) * MvPowerSeries.coeff (Finsupp.single ij 1) f

/-- Evaluating `formalTangentEval R v` on `subtorusBinomial R χ` recovers `(pelPairing χ v : R)`. -/
@[scoped simp] theorem tangentEval_subtorusBinomial (R : Type*) [CommRing R] {r s : ℕ}
    (v χ : Fin r × Fin s → ℤ) :
    formalTangentEval R v (subtorusBinomial R χ) = (pelPairing χ v : R) := by
  unfold formalTangentEval pelPairing
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [coeff_single_one_subtorusBinomial, Int.cast_mul, mul_comm]

/-- Strict positivity of `formalTangentEval ℚ χ (subtorusBinomial ℚ χ)` for nonzero `χ`. -/
theorem formalTangentEval_self_pos {r s : ℕ} {χ : Fin r × Fin s → ℤ} (hχ : χ ≠ 0) :
    (0 : ℚ) < formalTangentEval ℚ χ (subtorusBinomial ℚ χ) := by
  rw [tangentEval_subtorusBinomial]
  exact_mod_cast pelPairing_self_pos_of_ne_zero hχ
private theorem formalTangentEval_mul_of_constantCoeff_zero {R : Type*} [CommRing R] {r s : ℕ}
    (v : Fin r × Fin s → ℤ) (φ : MvPowerSeries (Fin r × Fin s) R)
    {ψ : MvPowerSeries (Fin r × Fin s) R} (hψ : MvPowerSeries.constantCoeff ψ = 0) :
    formalTangentEval R v (φ * ψ) =
      MvPowerSeries.constantCoeff φ * formalTangentEval R v ψ := by
  unfold formalTangentEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [coeff_single_one_mul, hψ, mul_zero, add_zero]
  ring

/-- **Formal Zariski tangent space theorem**: over `[CharZero R]`, `v ∈ cocharOrth L` iff
`formalTangentEval R v` vanishes on `subtorusIdeal R L`. -/
theorem mem_cocharOrth_iff_subtorusIdeal {R : Type*} [CommRing R] [CharZero R] {r s : ℕ}
    (L : Submodule ℤ (Fin r × Fin s → ℤ)) (v : Fin r × Fin s → ℤ) :
    v ∈ cocharOrth L ↔ ∀ f ∈ subtorusIdeal R L, formalTangentEval R v f = 0 := by
  constructor
  · intro hv
    let K : Ideal (MvPowerSeries (Fin r × Fin s) R) :=
      { carrier := {f | MvPowerSeries.constantCoeff f = 0 ∧ formalTangentEval R v f = 0}
        zero_mem' := ⟨by simp, by simp [formalTangentEval]⟩
        add_mem' := fun {f₁ f₂} hf₁ hf₂ ↦ by
          refine ⟨by rw [map_add, hf₁.1, hf₂.1, add_zero], ?_⟩
          have hadd : formalTangentEval R v (f₁ + f₂) =
              formalTangentEval R v f₁ + formalTangentEval R v f₂ := by
            unfold formalTangentEval
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun ij _ ↦ by rw [map_add, mul_add]
          rw [hadd, hf₁.2, hf₂.2, add_zero]
        smul_mem' := fun φ {ψ} hψ ↦ by
          change MvPowerSeries.constantCoeff (φ * ψ) = 0 ∧ formalTangentEval R v (φ * ψ) = 0
          exact ⟨by rw [map_mul, hψ.1, mul_zero],
            by rw [formalTangentEval_mul_of_constantCoeff_zero v φ hψ.1, hψ.2, mul_zero]⟩ }
    have hle : subtorusIdeal R L ≤ K := by
      rw [subtorusIdeal, Ideal.span_le]
      rintro _ ⟨χ, hχ, rfl⟩
      exact ⟨constantCoeff_subtorusBinomial R χ,
        by rw [tangentEval_subtorusBinomial, hv χ hχ, Int.cast_zero]⟩
    exact fun f hf ↦ (hle hf).2
  · intro hf χ hχ
    have h0 := hf _ (Ideal.subset_span ⟨χ, hχ, rfl⟩)
    rw [tangentEval_subtorusBinomial] at h0
    exact Int.cast_eq_zero.mp h0

/-! ### 4. Frobenius Pullback Cascade, PEL Endomorphism Duality, and Noot–Moonen Linearity -/

/-- Substitution family `ij ↦ ((1 + T_{i, j})^q) - 1` encoding `[q]^*` on the formal torus. -/
noncomputable def frobSubstMap (R : Type*) [CommRing R] {r s : ℕ} (q : ℕ) :
    Fin r × Fin s → MvPowerSeries (Fin r × Fin s) R := fun ij ↦ ((1 + MvPowerSeries.X ij) ^ q) - 1

/-- Every `[q]^*` torus substitution family has zero constant coefficients (`HasSubst`). -/
theorem hasSubst_frobSubstMap (R : Type*) [CommRing R] (r s q : ℕ) :
    MvPowerSeries.HasSubst (frobSubstMap R (r := r) (s := s) q) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun ij ↦ by simp [frobSubstMap]

/-- Canonical `R`-algebra endomorphism `[q]^*` induced by `[q]` on the formal torus. -/
noncomputable def frobPullbackHom (R : Type*) [CommRing R] (r s q : ℕ) :
    MvPowerSeries (Fin r × Fin s) R →ₐ[R] MvPowerSeries (Fin r × Fin s) R :=
  MvPowerSeries.substAlgHom (hasSubst_frobSubstMap R r s q)

/-- Action of `frobPullbackHom` on a formal parameter `MvPowerSeries.X ij`. -/
@[scoped simp] theorem frobPullbackHom_X (R : Type*) [CommRing R] {r s : ℕ} (q : ℕ)
    (ij : Fin r × Fin s) :
    frobPullbackHom R r s q (MvPowerSeries.X ij) = ((1 + MvPowerSeries.X ij) ^ q) - 1 := by
  rw [frobPullbackHom, MvPowerSeries.substAlgHom_X]
  rfl

/-- Multiplicative coordinate law `[q]^* (1 + T_{i, j}) = (1 + T_{i, j})^q`. -/
@[scoped simp] theorem frobPullbackHom_one_add_X (R : Type*) [CommRing R] {r s : ℕ} (q : ℕ)
    (ij : Fin r × Fin s) :
    frobPullbackHom R r s q (1 + MvPowerSeries.X ij) = (1 + MvPowerSeries.X ij) ^ q := by
  rw [map_add, map_one, frobPullbackHom_X, add_sub_cancel]

/-- Exact character-eigenpower law `[q]^* (torusMonomial R e) = (torusMonomial R e)^q`. -/
theorem frobPullbackHom_torusMonomial (R : Type*) [CommRing R] {r s : ℕ} (q : ℕ)
    (e : Fin r × Fin s → ℕ) :
    frobPullbackHom R r s q (torusMonomial R e) = torusMonomial R e ^ q := by
  unfold torusMonomial
  rw [map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ij _ ↦ ?_
  rw [map_pow, frobPullbackHom_one_add_X, ← pow_mul, mul_comm, pow_mul]

/-- **Formal subtorus `[q]^*`-invariance**: `frobPullbackHom` maps `subtorusIdeal R L` to itself. -/
theorem subtorusIdeal_map_frobPullback_le (R : Type*) [CommRing R] {r s : ℕ}
    (L : Submodule ℤ (Fin r × Fin s → ℤ)) (q : ℕ) :
    Ideal.map (frobPullbackHom R r s q).toRingHom (subtorusIdeal R L) ≤ subtorusIdeal R L := by
  rw [subtorusIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨χ, hχ, rfl⟩, rfl⟩
  change frobPullbackHom R r s q (subtorusBinomial R χ) ∈ subtorusIdeal R L
  unfold subtorusBinomial
  rw [map_sub, frobPullbackHom_torusMonomial, frobPullbackHom_torusMonomial]
  rcases sub_dvd_pow_sub_pow (torusMonomial R (pelPosPart χ))
    (torusMonomial R (pelNegPart χ)) q with ⟨w, hw⟩
  exact hw ▸ Ideal.mul_mem_right w _ (Ideal.subset_span ⟨χ, hχ, rfl⟩)

/-- `q`-th power torsion-character shift `χ ↦ S.charMap(χ)^q` preserving `orderBound`. -/
def powTorsionShift {R : Type*} [CommRing R] {r s : ℕ} (q : ℕ)
    (S : TorsionCharShift R r s) : TorsionCharShift R r s where
  charMap :=
    { toFun := fun x ↦ S.charMap x ^ q
      map_one' := by rw [map_one, one_pow]
      map_mul' := fun x y ↦ by rw [map_mul, mul_pow] }
  orderBound := S.orderBound

/-- `powTorsionShift q` preserves `IsTorsionShift`. -/
theorem isTorsionShift_powTorsionShift {R : Type*} [CommRing R] {r s : ℕ} (q : ℕ)
    {S : TorsionCharShift R r s} (hS : IsTorsionShift S) :
    IsTorsionShift (powTorsionShift q S) := by
  refine ⟨hS.1, fun χ ↦ ?_⟩
  change (S.charMap (Multiplicative.ofAdd χ) ^ q) ^ S.orderBound = 1
  rw [← pow_mul, mul_comm, pow_mul, hS.2 χ, one_pow]

/-- **Torsion-translate `[q]^*`-pullback law**: `[q]^*` pulls `powTorsionShift q S` into `S`. -/
theorem torsionIdeal_map_frobPullback_le {R : Type*} [CommRing R] {r s : ℕ}
    (L : Submodule ℤ (Fin r × Fin s → ℤ)) (S : TorsionCharShift R r s) (q : ℕ) :
    Ideal.map (frobPullbackHom R r s q).toRingHom
        (torsionIdeal L (powTorsionShift q S)) ≤ torsionIdeal L S := by
  rw [torsionIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨χ, hχ, rfl⟩, rfl⟩
  change frobPullbackHom R r s q (torsionBinomial (powTorsionShift q S).charMap χ) ∈
    torsionIdeal L S
  unfold torsionBinomial
  let c : R := (((powTorsionShift q S).charMap (Multiplicative.ofAdd χ) : Rˣ) : R)
  have hC : (frobPullbackHom R r s q) (MvPowerSeries.C (σ := Fin r × Fin s) c) =
      MvPowerSeries.C (σ := Fin r × Fin s) ((S.charMap (Multiplicative.ofAdd χ) : Rˣ) : R) ^ q := by
    have hc_smul : (MvPowerSeries.C c : MvPowerSeries (Fin r × Fin s) R) = c • 1 := by
      rw [MvPowerSeries.smul_eq_C_mul, mul_one]
    rw [hc_smul, map_smul, map_one, ← hc_smul]
    change MvPowerSeries.C (σ := Fin r × Fin s)
        (((S.charMap (Multiplicative.ofAdd χ) ^ q : Rˣ) : R)) = _
    rw [Units.val_pow_eq_pow_val, map_pow]
  rw [map_sub, map_mul, frobPullbackHom_torusMonomial, frobPullbackHom_torusMonomial]
  change torusMonomial R (pelPosPart χ) ^ q -
    (frobPullbackHom R r s q) (MvPowerSeries.C c) * torusMonomial R (pelNegPart χ) ^ q ∈ _
  rw [hC, ← mul_pow]
  rcases sub_dvd_pow_sub_pow (torusMonomial R (pelPosPart χ))
    (MvPowerSeries.C ((S.charMap (Multiplicative.ofAdd χ) : Rˣ) : R) *
      torusMonomial R (pelNegPart χ)) q with ⟨w, hw⟩
  exact hw ▸ Ideal.mul_mem_right w _ (Ideal.subset_span ⟨χ, hχ, rfl⟩)

/-- **Congruent Frobenius stability**: if `q ≡ 1 [MOD S.orderBound]`, `[q]^*` fixes the ideal. -/
theorem torsionIdeal_frobStable_of_modEq {R : Type*} [CommRing R] {r s : ℕ}
    (L : Submodule ℤ (Fin r × Fin s → ℤ)) {S : TorsionCharShift R r s}
    (hS : IsTorsionShift S) {q : ℕ} (hq : q ≡ 1 [MOD S.orderBound]) :
    Ideal.map (frobPullbackHom R r s q).toRingHom (torsionIdeal L S) ≤ torsionIdeal L S := by
  have hpow : powTorsionShift q S = S := by
    refine torsionCharShift_ext (MonoidHom.ext fun x ↦ ?_) rfl
    change S.charMap x ^ q = S.charMap x
    have hgt1 : 1 < S.orderBound := hS.1
    have hmod : q % S.orderBound = 1 := by
      change q % S.orderBound = 1 % S.orderBound at hq
      rw [hq, Nat.mod_eq_of_lt hgt1]
    have hdiv := Nat.div_add_mod q S.orderBound
    rw [hmod] at hdiv
    have hx : S.charMap x ^ S.orderBound = 1 := by simpa using hS.2 (Multiplicative.toAdd x)
    rw [← hdiv, pow_add, pow_mul, pow_one, hx, one_pow, one_mul]
  simpa [hpow] using torsionIdeal_map_frobPullback_le L S q

/-- PEL endomorphism pair `(leftMat, rightMat)` acting on the `(1, 0)` and `(0, 1)` Tate blocks. -/
structure PelEndoAction (r s : ℕ) where
  /-- Integer matrix `A ∈ M_r(ℤ)` acting on the rank-`r` component. -/
  leftMat : Matrix (Fin r) (Fin r) ℤ
  /-- Integer matrix `B ∈ M_s(ℤ)` acting on the rank-`s` component. -/
  rightMat : Matrix (Fin s) (Fin s) ℤ

/-- Extensionality for `PelEndoAction`. -/
@[scoped ext] theorem pelEndoAction_ext {r s : ℕ} {E₁ E₂ : PelEndoAction r s}
    (hl : E₁.leftMat = E₂.leftMat) (hr : E₁.rightMat = E₂.rightMat) : E₁ = E₂ := by
  cases E₁
  cases E₂
  congr

/-- Transpose-dual PEL endomorphism pair `(leftMatᵀ, rightMatᵀ)` on the cocharacter lattice. -/
def pelEndoDual {r s : ℕ} (E : PelEndoAction r s) : PelEndoAction r s :=
  { leftMat := E.leftMat.transpose, rightMat := E.rightMat.transpose }

/-- Sylvester / intertwining difference operator `χ ↦ A χ - χ B` on `Fin r × Fin s → ℤ`. -/
def pelEndoDiff {r s : ℕ} (E : PelEndoAction r s) :
    (Fin r × Fin s → ℤ) →ₗ[ℤ] (Fin r × Fin s → ℤ) where
  toFun χ ij :=
    (∑ a : Fin r, E.leftMat ij.1 a * χ (a, ij.2)) -
      (∑ b : Fin s, χ (ij.1, b) * E.rightMat b ij.2)
  map_add' χ₁ χ₂ := by
    ext ij
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' n χ := by
    ext ij
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ ↦ by ring
    · exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Adjointness of `pelEndoDiff` and `pelEndoDual`** under `pelPairing`. -/
theorem pelPairing_pelEndoDiff {r s : ℕ} (E : PelEndoAction r s) (χ v : Fin r × Fin s → ℤ) :
    pelPairing (pelEndoDiff E χ) v = pelPairing χ (pelEndoDiff (pelEndoDual E) v) := by
  unfold pelPairing pelEndoDiff pelEndoDual
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib, Fintype.sum_prod_type]
  congr 1
  · have hL : (∑ i : Fin r, ∑ j : Fin s, (∑ a : Fin r, E.leftMat i a * χ (a, j)) * v (i, j)) =
        ∑ i : Fin r, ∑ a : Fin r, ∑ j : Fin s, χ (a, j) * (E.leftMat i a * v (i, j)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hR : (∑ j : Fin s, (∑ b : Fin s, χ (i, b) * E.rightMat b j) * v (i, j)) =
        ∑ j : Fin s, ∑ b : Fin s, χ (i, b) * (v (i, j) * E.rightMat b j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hR, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm

/-- Stability of a character or cocharacter sublattice `L` under `pelEndoDiff E`. -/
def IsEndoStable {r s : ℕ} (E : PelEndoAction r s)
    (L : Submodule ℤ (Fin r × Fin s → ℤ)) : Prop := ∀ χ ∈ L, pelEndoDiff E χ ∈ L

/-- If `L` is `E`-stable, then `cocharOrth L` is `(pelEndoDual E)`-stable. -/
theorem isEndoStable_cocharOrth_dual {r s : ℕ} {E : PelEndoAction r s}
    {L : Submodule ℤ (Fin r × Fin s → ℤ)} (hL : IsEndoStable E L) :
    IsEndoStable (pelEndoDual E) (cocharOrth L) := fun v hv χ hχ ↦ by
  rw [← pelPairing_pelEndoDiff]
  exact hv (pelEndoDiff E χ) (hL χ hχ)

/-- For reflexive `L = charOrth (cocharOrth L)`, `E`-stability is equivalent to dual stability. -/
theorem isEndoStable_iff_dual_cocharOrth {r s : ℕ} (E : PelEndoAction r s)
    {L : Submodule ℤ (Fin r × Fin s → ℤ)} (hrefl : L = charOrth (cocharOrth L)) :
    IsEndoStable E L ↔ IsEndoStable (pelEndoDual E) (cocharOrth L) := by
  refine ⟨isEndoStable_cocharOrth_dual, fun hdual χ hχ ↦ ?_⟩
  rw [hrefl, mem_charOrth_iff]
  intro v hv
  rw [pelPairing_pelEndoDiff]
  exact (hrefl ▸ hχ : χ ∈ charOrth (cocharOrth L)) _ (hdual v hv)

/-- Saturated character sublattice cutting out the formal locus where `E` lifts. -/
def pelEndoLocus {r s : ℕ} (E : PelEndoAction r s) : Submodule ℤ (Fin r × Fin s → ℤ) :=
  charOrth (LinearMap.ker (pelEndoDiff (pelEndoDual E)))

/-- Every `pelEndoLocus E` is saturated. -/
theorem isSaturated_pelEndoLocus {r s : ℕ} (E : PelEndoAction r s) :
    IsSaturatedSublattice (pelEndoLocus E) := isSaturatedSublattice_charOrth _

/-- Every `pelEndoDiff E χ` lies in `pelEndoLocus E`. -/
theorem pelEndoDiff_mem_pelEndoLocus {r s : ℕ} (E : PelEndoAction r s)
    (χ : Fin r × Fin s → ℤ) : pelEndoDiff E χ ∈ pelEndoLocus E := fun v hv ↦ by
  rw [pelPairing_pelEndoDiff, LinearMap.mem_ker.mp hv, pelPairing_zero_right]

/-- Every `pelEndoLocus E` is invariant under both `E` and `(pelEndoDual E)` on `cocharOrth`. -/
theorem isEndoStable_pelEndoLocus {r s : ℕ} (E : PelEndoAction r s) :
    IsEndoStable E (pelEndoLocus E) ∧
      IsEndoStable (pelEndoDual E) (cocharOrth (pelEndoLocus E)) := by
  have hE : IsEndoStable E (pelEndoLocus E) := fun χ _ ↦ pelEndoDiff_mem_pelEndoLocus E χ
  exact ⟨hE, isEndoStable_cocharOrth_dual hE⟩

/-- Formal-subscheme specification `(charLat, pelEndo, torShift)` at an ordinary CM point. -/
structure FormalSubtorusSpec (R : Type*) [CommRing R] (r s : ℕ) where
  /-- Defining character sublattice `L ⊆ (Fin r × Fin s → ℤ)`. -/
  charLat : Submodule ℤ (Fin r × Fin s → ℤ)
  /-- PEL complex-multiplication endomorphism action `(A, B)`. -/
  pelEndo : PelEndoAction r s
  /-- Multiplicative torsion-character coset shift `ζ`. -/
  torShift : TorsionCharShift R r s

/-- Geometric / cotangent special-formal-locus predicate through the ordinary CM origin `T = 0`. -/
def IsSpecialLocus {R : Type*} [CommRing R] {r s : ℕ} (X : FormalSubtorusSpec R r s) : Prop :=
  X.charLat = charOrth (cocharOrth X.charLat) ∧
    IsEndoStable (pelEndoDual X.pelEndo) (cocharOrth X.charLat) ∧
    IsTorsionShift X.torShift ∧
    ∀ f ∈ torsionIdeal X.charLat X.torShift, MvPowerSeries.constantCoeff f = 0

/-- **Noot–Moonen Formal Linearity Criterion (iff characterization)** at an ordinary CM point. -/
theorem nootMoonen_formalLinearity_iff {R : Type*} [CommRing R] {r s : ℕ}
    (X : FormalSubtorusSpec R r s) :
    IsSpecialLocus X ↔
      (X.charLat = charOrth (cocharOrth X.charLat) ∧
          ∀ p : ℕ, Nat.Prime p → IsPrimeSaturated p X.charLat) ∧
        IsEndoStable X.pelEndo X.charLat ∧ IsTorsionShift X.torShift ∧
        ∀ χ ∈ X.charLat, X.torShift.charMap (Multiplicative.ofAdd χ) = 1 := by
  unfold IsSpecialLocus
  constructor
  · rintro ⟨hrefl, hdual, htor, horig⟩
    have hsat : IsSaturatedSublattice X.charLat := hrefl ▸ isSaturatedSublattice_charOrth _
    exact ⟨⟨hrefl, (isSaturated_iff_forall_prime X.charLat).mp hsat⟩,
      (isEndoStable_iff_dual_cocharOrth X.pelEndo hrefl).mpr hdual, htor,
      (torsionIdeal_passes_origin_iff X.charLat X.torShift).mp horig⟩
  · rintro ⟨⟨hrefl, _⟩, hendo, htor, htriv⟩
    exact ⟨hrefl, (isEndoStable_iff_dual_cocharOrth X.pelEndo hrefl).mp hendo, htor,
      (torsionIdeal_passes_origin_iff X.charLat X.torShift).mpr htriv⟩

/-- **Frobenius stability and tangent duality** for special formal loci over `[CharZero R]`. -/
theorem nootMoonen_special_frob_tangent {R : Type*} [CommRing R] [CharZero R] {r s : ℕ}
    {X : FormalSubtorusSpec R r s} (hX : IsSpecialLocus X) (q : ℕ) :
    IsSaturatedSublattice X.charLat ∧
      torsionIdeal X.charLat X.torShift = subtorusIdeal R X.charLat ∧
      Ideal.map (frobPullbackHom R r s q).toRingHom
          (torsionIdeal X.charLat X.torShift) ≤ torsionIdeal X.charLat X.torShift ∧
      (∀ v : Fin r × Fin s → ℤ, v ∈ cocharOrth X.charLat ↔
        ∀ f ∈ torsionIdeal X.charLat X.torShift, formalTangentEval R v f = 0) := by
  rcases (nootMoonen_formalLinearity_iff X).mp hX with ⟨⟨_, hprimes⟩, -, -, htriv⟩
  have hideal := torsionIdeal_eq_subtorusIdeal_of_forall_one X.charLat X.torShift htriv
  exact ⟨(isSaturated_iff_forall_prime X.charLat).mpr hprimes, hideal,
    hideal ▸ subtorusIdeal_map_frobPullback_le R X.charLat q,
    fun v ↦ hideal ▸ mem_cocharOrth_iff_subtorusIdeal X.charLat v⟩

/-- Non-linear formal parabola `T_{ij₁} - T_{ij₂}^2` with tangent hyperplane `T_{ij₁} = 0`. -/
noncomputable def parabolaSeries (R : Type*) [CommRing R] {r s : ℕ}
    (ij₁ ij₂ : Fin r × Fin s) : MvPowerSeries (Fin r × Fin s) R :=
  MvPowerSeries.X ij₁ - MvPowerSeries.X ij₂ ^ 2

/-- First-order tangent evaluation gives `parabolaSeries ℚ ij₁ ij₂` unit slope along `ij₁`. -/
theorem tangentEval_parabolaSeries_pos {r s : ℕ} (ij₁ ij₂ : Fin r × Fin s) :
    (0 : ℚ) < formalTangentEval ℚ (Pi.single ij₁ 1) (parabolaSeries ℚ ij₁ ij₂) := by
  unfold formalTangentEval parabolaSeries
  rw [Finset.sum_eq_single ij₁]
  · rw [Pi.single_eq_same, Int.cast_one, one_mul, map_sub,
      MvPowerSeries.coeff_index_single_self_X, sq, coeff_single_one_mul]
    simp
  · intro ab _ hab
    rw [Pi.single_eq_of_ne hab, Int.cast_zero, zero_mul]
  · exact fun hij ↦ absurd (Finset.mem_univ ij₁) hij
private theorem coeff_single_two_sq_of_const_zero {R : Type*} [CommRing R] {r s : ℕ}
    (ij : Fin r × Fin s) {g : MvPowerSeries (Fin r × Fin s) R}
    (hg : MvPowerSeries.constantCoeff g = 0) :
    MvPowerSeries.coeff (Finsupp.single ij 2) (g ^ 2) =
      MvPowerSeries.coeff (Finsupp.single ij 1) g ^ 2 := by
  classical
  rw [sq, sq, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
    Finset.Nat.antidiagonal_succ_succ', Finset.sum_cons, Finset.sum_cons, Finset.sum_map,
    Finset.Nat.antidiagonal_zero]
  simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hg]
private theorem coeff_single_two_one_add_X_pow_of_ne {R : Type*} [CommRing R] {r s : ℕ}
    {ij₁ ij₂ : Fin r × Fin s} (hne : ij₁ ≠ ij₂) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single ij₂ 2)
        ((1 + MvPowerSeries.X ij₁ : MvPowerSeries (Fin r × Fin s) R) ^ n) = 0 := by
  have hs_ne := single_ne_zero_aux ij₂ (by decide : (2 : ℕ) ≠ 0)
  have hnle := not_single_le_single_of_ne hne le_rfl 2
  induction n with
  | zero => simp [MvPowerSeries.coeff_one, hs_ne]
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one, map_add, ih, zero_add, MvPowerSeries.X_def,
      MvPowerSeries.coeff_mul_monomial, ite_eq_right hnle]

/-- **Moonen's Frobenius cascade rigidity**: over `[CharZero K]`, `T_{ij₁} - T_{ij₂}^2` is never
`[q]^*`-invariant for `ij₁ ≠ ij₂` and `2 ≤ q`. -/
theorem not_frobPullback_mem_parabola {K : Type*} [CommRing K] [CharZero K] {r s : ℕ}
    {ij₁ ij₂ : Fin r × Fin s} (hne : ij₁ ≠ ij₂) {q : ℕ} (hq : 2 ≤ q) :
    frobPullbackHom K r s q (parabolaSeries K ij₁ ij₂) ∉
      Ideal.span {parabolaSeries K ij₁ ij₂} := by
  intro hmem
  rcases Ideal.mem_span_singleton.mp hmem with ⟨h, hh⟩
  have hh' : frobPullbackHom K r s q (parabolaSeries K ij₁ ij₂) =
      h * parabolaSeries K ij₁ ij₂ := by rw [hh, mul_comm]
  have hs1_ne := single_ne_zero_aux ij₁ one_ne_zero
  have hs2_ne := single_ne_zero_aux ij₂ (by decide : (2 : ℕ) ≠ 0)
  have hnle_21 := not_single_le_single_of_ne (Ne.symm hne) (by decide : 1 ≤ 2) 1
  have hnle_12 := not_single_le_single_of_ne hne le_rfl 2
  let g₂ : MvPowerSeries (Fin r × Fin s) K := ((1 + MvPowerSeries.X ij₂) ^ q) - 1
  have hg₂_const : MvPowerSeries.constantCoeff g₂ = 0 := by simp [g₂]
  have h_lin_lhs : MvPowerSeries.coeff (Finsupp.single ij₁ 1)
      (frobPullbackHom K r s q (parabolaSeries K ij₁ ij₂)) = (q : K) := by
    unfold parabolaSeries
    rw [map_sub, map_pow, frobPullbackHom_X, frobPullbackHom_X, map_sub, map_sub,
      coeff_single_one_one_add_X_pow]
    have h1 : MvPowerSeries.coeff (Finsupp.single ij₁ 1)
        (1 : MvPowerSeries (Fin r × Fin s) K) = 0 := by simp [MvPowerSeries.coeff_one, hs1_ne]
    have hsq : MvPowerSeries.coeff (Finsupp.single ij₁ 1) (g₂ ^ 2) = 0 := by
      rw [sq, coeff_single_one_mul, hg₂_const, mul_zero, zero_mul, add_zero]
    simp [h1, g₂, hsq]
  have h_lin_rhs : MvPowerSeries.coeff (Finsupp.single ij₁ 1) (h * parabolaSeries K ij₁ ij₂) =
      MvPowerSeries.constantCoeff h := by
    unfold parabolaSeries
    rw [mul_sub, map_sub, MvPowerSeries.X_pow_eq ij₂ 2, MvPowerSeries.X_def ij₁,
      MvPowerSeries.coeff_mul_monomial, MvPowerSeries.coeff_mul_monomial,
      ite_eq_left le_rfl, ite_eq_right hnle_21, tsub_self]
    simp
  have hconst : MvPowerSeries.constantCoeff h = (q : K) :=
    (h_lin_rhs.symm.trans (congr_arg (MvPowerSeries.coeff (Finsupp.single ij₁ 1)) hh').symm).trans
      h_lin_lhs
  have h_quad_lhs : MvPowerSeries.coeff (Finsupp.single ij₂ 2)
      (frobPullbackHom K r s q (parabolaSeries K ij₁ ij₂)) = -((q : K) ^ 2) := by
    unfold parabolaSeries
    rw [map_sub, map_pow, frobPullbackHom_X, frobPullbackHom_X, map_sub, map_sub,
      coeff_single_two_one_add_X_pow_of_ne hne]
    have h1 : MvPowerSeries.coeff (Finsupp.single ij₂ 2)
        (1 : MvPowerSeries (Fin r × Fin s) K) = 0 := by simp [MvPowerSeries.coeff_one, hs2_ne]
    have hsq : MvPowerSeries.coeff (Finsupp.single ij₂ 2) (g₂ ^ 2) = (q : K) ^ 2 := by
      rw [coeff_single_two_sq_of_const_zero ij₂ hg₂_const]
      have hs21_ne := single_ne_zero_aux ij₂ one_ne_zero
      have hg₂_lin : MvPowerSeries.coeff (Finsupp.single ij₂ 1) g₂ = (q : K) := by
        simp [g₂, map_sub, coeff_single_one_one_add_X_pow, MvPowerSeries.coeff_one, hs21_ne]
      rw [hg₂_lin]
    rw [h1, sub_zero, zero_sub]
    exact congr_arg Neg.neg hsq
  have h_quad_rhs : MvPowerSeries.coeff (Finsupp.single ij₂ 2) (h * parabolaSeries K ij₁ ij₂) =
      -MvPowerSeries.constantCoeff h := by
    unfold parabolaSeries
    rw [mul_sub, map_sub, MvPowerSeries.X_pow_eq ij₂ 2, MvPowerSeries.X_def ij₁,
      MvPowerSeries.coeff_mul_monomial, MvPowerSeries.coeff_mul_monomial,
      ite_eq_right hnle_12, ite_eq_left le_rfl, tsub_self]
    simp
  have hquad_eq := congr_arg (MvPowerSeries.coeff (Finsupp.single ij₂ 2)) hh'
  rw [h_quad_lhs, h_quad_rhs, hconst, neg_inj, ← Nat.cast_pow] at hquad_eq
  have hnat : q ^ 2 = q := Nat.cast_injective hquad_eq
  nlinarith

/-! ### 5. Concrete Ground Realizations and Sharpness Counterexamples -/

/-- Sign-character homomorphism `χ ↦ (-1)^{χ(ij₁) + χ(ij₂)}` into `ℚˣ` on `Fin r × Fin s → ℤ`. -/
def signCoordHom {r s : ℕ} (ij₁ ij₂ : Fin r × Fin s) :
    Multiplicative (Fin r × Fin s → ℤ) →* ℚˣ where
  toFun x := (-1 : ℚˣ) ^ (Multiplicative.toAdd x ij₁ + Multiplicative.toAdd x ij₂)
  map_one' := by simp
  map_mul' x y := by
    rw [toAdd_mul, Pi.add_apply, Pi.add_apply]
    have hexp : (Multiplicative.toAdd x ij₁ + Multiplicative.toAdd y ij₁) +
        (Multiplicative.toAdd x ij₂ + Multiplicative.toAdd y ij₂) =
      (Multiplicative.toAdd x ij₁ + Multiplicative.toAdd x ij₂) +
        (Multiplicative.toAdd y ij₁ + Multiplicative.toAdd y ij₂) := by ring
    rw [hexp, zpow_add]

/-- Strict positivity of `signCoordHom ij ij` on the unit basis character `Pi.single ij 1`. -/
theorem signCoordHom_diag_pos {r s : ℕ} (ij : Fin r × Fin s) :
    (0 : ℚ) < ((signCoordHom ij ij (Multiplicative.ofAdd (Pi.single ij 1)) : ℚˣ) : ℚ) := by
  change (0 : ℚ) < (((-1 : ℚˣ) ^ ((Pi.single ij 1 : Fin r × Fin s → ℤ) ij +
    (Pi.single ij 1 : Fin r × Fin s → ℤ) ij) : ℚˣ) : ℚ)
  rw [Pi.single_eq_same]
  norm_num

/-- Canonical order-`2` torsion shift on `Fin 2 × Fin 2 → ℤ` over `ℚ`. -/
def torsionShift22 : TorsionCharShift ℚ 2 2 :=
  { charMap := signCoordHom (0, 1) (1, 0), orderBound := 2 }

/-- Canonical exponent-`4` torsion shift on `Fin 2 × Fin 3 → ℤ` over `ℚ`. -/
def torsionShift23 : TorsionCharShift ℚ 2 3 :=
  { charMap := signCoordHom (0, 0) (1, 1), orderBound := 4 }

/-- Ground verification that `torsionShift22` satisfies `IsTorsionShift`. -/
theorem isTorsionShift_torsionShift22 : IsTorsionShift torsionShift22 := by
  refine ⟨by decide, fun χ ↦ ?_⟩
  change ((-1 : ℚˣ) ^ (χ (0, 1) + χ (1, 0))) ^ (2 : ℕ) = 1
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  have h2 : (-1 : ℚˣ) ^ ((2 : ℕ) : ℤ) = 1 := Units.ext (by norm_num)
  rw [h2, one_zpow]

/-- Ground verification that `torsionShift23` satisfies `IsTorsionShift`. -/
theorem isTorsionShift_torsionShift23 : IsTorsionShift torsionShift23 := by
  refine ⟨by decide, fun χ ↦ ?_⟩
  change ((-1 : ℚˣ) ^ (χ (0, 0) + χ (1, 1))) ^ (4 : ℕ) = 1
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  have h4 : (-1 : ℚˣ) ^ ((4 : ℕ) : ℤ) = 1 := Units.ext (by norm_num)
  rw [h4, one_zpow]

/-- Nontriviality and field bounds of `torsionShift22`. -/
theorem torsionShift22_field_bounds :
    ((TorsionCharShift.charMap torsionShift22 (Multiplicative.ofAdd
      (Pi.single ((0 : Fin 2), (1 : Fin 2)) (1 : ℤ) : Fin 2 × Fin 2 → ℤ)) : ℚˣ) : ℚ) < 0 ∧
      2 ≤ TorsionCharShift.orderBound torsionShift22 := by
  refine ⟨?_, by decide⟩
  let e01 : Fin 2 × Fin 2 → ℤ := Pi.single (0, 1) 1
  change (((-1 : ℚˣ) ^ (e01 (0, 1) + e01 (1, 0)) : ℚˣ) : ℚ) < 0
  have h01 : e01 (0, 1) + e01 (1, 0) = 1 := by decide
  rw [h01, zpow_one]
  norm_num

/-- Nontriviality and field bounds of `torsionShift23`. -/
theorem torsionShift23_field_bounds :
    ((TorsionCharShift.charMap torsionShift23 (Multiplicative.ofAdd
      (Pi.single ((0 : Fin 2), (0 : Fin 3)) (1 : ℤ) : Fin 2 × Fin 3 → ℤ)) : ℚˣ) : ℚ) < 0 ∧
      4 ≤ TorsionCharShift.orderBound torsionShift23 := by
  refine ⟨?_, by decide⟩
  let e00 : Fin 2 × Fin 3 → ℤ := Pi.single (0, 0) 1
  change (((-1 : ℚˣ) ^ (e00 (0, 0) + e00 (1, 1)) : ℚˣ) : ℚ) < 0
  have h00 : e00 (0, 0) + e00 (1, 1) = 1 := by decide
  rw [h00, zpow_one]
  norm_num

/-- Concrete `ℤ[√(-2)]` complex-multiplication PEL endomorphism pair in signature `(2, 2)`. -/
def pelEndo22 : PelEndoAction 2 2 :=
  { leftMat := Matrix.of ![![(0 : ℤ), -2], ![1, 0]],
    rightMat := Matrix.of ![![(0 : ℤ), 1], ![-2, 0]] }

/-- Concrete `ℤ[√(-3)]` complex-multiplication PEL endomorphism pair in signature `(2, 3)`. -/
def pelEndo23 : PelEndoAction 2 3 :=
  { leftMat := Matrix.of ![![(1 : ℤ), -3], ![1, 1]],
    rightMat := Matrix.of ![![(1 : ℤ), -3, 0], ![1, 1, 0], ![0, 0, 2]] }

/-- Strict determinant bounds exercising both matrix fields of `pelEndo22`. -/
theorem pelEndo22_det_bounds :
    1 < Matrix.det (PelEndoAction.leftMat pelEndo22) ∧
      1 < Matrix.det (PelEndoAction.rightMat pelEndo22) := by
  unfold pelEndo22
  simp [Matrix.det_fin_two]

/-- Strict determinant bounds exercising both matrix fields of `pelEndo23`. -/
theorem pelEndo23_det_bounds :
    3 < Matrix.det (PelEndoAction.leftMat pelEndo23) ∧
      7 < Matrix.det (PelEndoAction.rightMat pelEndo23) := by
  unfold pelEndo23
  simp [Matrix.det_fin_two, Matrix.det_fin_three]

/-- Ground formal-subtorus specification in unitary signature `(2, 2)`. -/
def specialSpec22 : FormalSubtorusSpec ℚ 2 2 :=
  { charLat := pelEndoLocus pelEndo22, pelEndo := pelEndo22, torShift := torsionShift22 }

/-- Ground formal-subtorus specification in unitary signature `(2, 3)`. -/
def specialSpec23 : FormalSubtorusSpec ℚ 2 3 :=
  { charLat := pelEndoLocus pelEndo23, pelEndo := pelEndo23, torShift := torsionShift23 }

/-- Ground verification that `specialSpec22` satisfies `IsSpecialLocus` and field bounds. -/
theorem isSpecialLocus_specialSpec22 :
    IsSpecialLocus specialSpec22 ∧
      IsSaturatedSublattice (FormalSubtorusSpec.charLat specialSpec22) ∧
      1 < Matrix.det (PelEndoAction.leftMat (FormalSubtorusSpec.pelEndo specialSpec22)) ∧
      2 ≤ TorsionCharShift.orderBound (FormalSubtorusSpec.torShift specialSpec22) := by
  let v₀ : Fin 2 × Fin 2 → ℤ := Pi.single (0, 1) 1 + Pi.single (1, 0) 1
  have hv₀ : v₀ ∈ LinearMap.ker (pelEndoDiff (pelEndoDual pelEndo22)) :=
    LinearMap.mem_ker.mpr (by decide)
  have htriv : ∀ χ ∈ pelEndoLocus pelEndo22,
      torsionShift22.charMap (Multiplicative.ofAdd χ) = 1 := fun χ hχ ↦ by
    have hpair := hχ v₀ hv₀
    dsimp only [v₀] at hpair
    rw [pelPairing_add_right, pelPairing_single_right, pelPairing_single_right] at hpair
    change (-1 : ℚˣ) ^ (χ (0, 1) + χ (1, 0)) = 1
    rw [hpair, zpow_zero]
  exact ⟨⟨(charOrth_cocharOrth_charOrth _).symm, (isEndoStable_pelEndoLocus pelEndo22).2,
      isTorsionShift_torsionShift22, (torsionIdeal_passes_origin_iff _ _).mpr htriv⟩,
    isSaturated_pelEndoLocus pelEndo22, pelEndo22_det_bounds.1, by decide⟩

/-- Ground verification that `specialSpec23` satisfies `IsSpecialLocus` and field bounds. -/
theorem isSpecialLocus_specialSpec23 :
    IsSpecialLocus specialSpec23 ∧
      IsSaturatedSublattice (FormalSubtorusSpec.charLat specialSpec23) ∧
      3 < Matrix.det (PelEndoAction.leftMat (FormalSubtorusSpec.pelEndo specialSpec23)) ∧
      4 ≤ TorsionCharShift.orderBound (FormalSubtorusSpec.torShift specialSpec23) := by
  let v₁ : Fin 2 × Fin 3 → ℤ := Pi.single (0, 0) 1 + Pi.single (1, 1) 1
  have hv₁ : v₁ ∈ LinearMap.ker (pelEndoDiff (pelEndoDual pelEndo23)) :=
    LinearMap.mem_ker.mpr (by decide)
  have htriv : ∀ χ ∈ pelEndoLocus pelEndo23,
      torsionShift23.charMap (Multiplicative.ofAdd χ) = 1 := fun χ hχ ↦ by
    have hpair := hχ v₁ hv₁
    dsimp only [v₁] at hpair
    rw [pelPairing_add_right, pelPairing_single_right, pelPairing_single_right] at hpair
    change (-1 : ℚˣ) ^ (χ (0, 0) + χ (1, 1)) = 1
    rw [hpair, zpow_zero]
  exact ⟨⟨(charOrth_cocharOrth_charOrth _).symm, (isEndoStable_pelEndoLocus pelEndo23).2,
      isTorsionShift_torsionShift23, (torsionIdeal_passes_origin_iff _ _).mpr htriv⟩,
    isSaturated_pelEndoLocus pelEndo23, pelEndo23_det_bounds.1, by decide⟩

/-- Index-`3` diagonal character `3 · (e_{0,0} + e_{1,1})` in `Fin 2 × Fin 2 → ℤ`. -/
def indexChar3 : Fin 2 × Fin 2 → ℤ := (3 : ℤ) • (Pi.single (0, 0) 1 + Pi.single (1, 1) 1)

/-- Non-saturated rank-`1` character sublattice `ℤ · (3 (e_{0,0} + e_{1,1}))`. -/
def indexSublat3 : Submodule ℤ (Fin 2 × Fin 2 → ℤ) := Submodule.span ℤ {indexChar3}

/-- Positive membership and strict saturation containment of `indexChar3` in `indexSublat3`. -/
theorem indexChar3_mem_and_strict_lt :
    indexChar3 ∈ indexSublat3 ∧ indexSublat3 < charOrth (cocharOrth indexSublat3) := by
  have hmem : indexChar3 ∈ indexSublat3 := Submodule.subset_span rfl
  refine ⟨hmem, lt_of_le_of_ne (le_charOrth_cocharOrth indexSublat3) fun heq ↦ ?_⟩
  let u : Fin 2 × Fin 2 → ℤ := Pi.single (0, 0) 1 + Pi.single (1, 1) 1
  have hu_orth : u ∈ charOrth (cocharOrth indexSublat3) :=
    isSaturatedSublattice_charOrth _ 3 u (by decide) (le_charOrth_cocharOrth indexSublat3 hmem)
  rw [← heq, indexSublat3, Submodule.mem_span_singleton] at hu_orth
  rcases hu_orth with ⟨k, hk⟩
  have hk00 := congr_fun hk (0, 0)
  have hu00 : u (0, 0) = 1 := by decide
  have hc00 : indexChar3 (0, 0) = 3 := by decide
  simp only [Pi.smul_apply, smul_eq_mul, hu00, hc00] at hk00
  omega

/-- **Sharpness Counterexample 1**: `indexSublat3` fails `3`-saturation and `ℤ`-saturation. -/
theorem not_primeSaturated_indexSublat3 :
    ¬ IsPrimeSaturated 3 indexSublat3 ∧ ¬ IsSaturatedSublattice indexSublat3 := by
  have hnot3 : ¬ IsPrimeSaturated 3 indexSublat3 := fun hp3 ↦ by
    let u : Fin 2 × Fin 2 → ℤ := Pi.single (0, 0) 1 + Pi.single (1, 1) 1
    have hsmul : ((3 : ℤ) ^ 1) • u ∈ indexSublat3 := by
      rw [pow_one]
      exact Submodule.subset_span rfl
    rcases Submodule.mem_span_singleton.mp (hp3 1 u hsmul) with ⟨k, hk⟩
    have hk00 := congr_fun hk (0, 0)
    have hu00 : u (0, 0) = 1 := by decide
    have hc00 : indexChar3 (0, 0) = 3 := by decide
    simp only [Pi.smul_apply, smul_eq_mul, hu00, hc00] at hk00
    omega
  exact ⟨hnot3, fun hsat ↦ hnot3
    ((isSaturated_iff_forall_prime indexSublat3).mp hsat 3 (by decide))⟩

/-- Non-torsion multiplicative character homomorphism `χ ↦ 2^{χ(0, 0)}` into `ℚˣ`. -/
def scaleHom2 : Multiplicative (Fin 2 × Fin 2 → ℤ) →* ℚˣ where
  toFun x := (Units.mk0 (2 : ℚ) (by norm_num)) ^ (Multiplicative.toAdd x (0, 0))
  map_one' := by simp
  map_mul' x y := by rw [toAdd_mul, Pi.add_apply, zpow_add]

/-- Non-torsion character shift candidate `(scaleHom2, N)` on `Fin 2 × Fin 2 → ℤ`. -/
def scaleShift2 (N : ℕ) : TorsionCharShift ℚ 2 2 := { charMap := scaleHom2, orderBound := N }

/-- Strict super-unit evaluation `1 < scaleHom2 (e_{0, 0})` on `scaleHom2` and `scaleShift2`. -/
theorem one_lt_scaleShift2_eval :
    (1 : ℚ) < ((scaleHom2 (Multiplicative.ofAdd
      (Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℤ) : Fin 2 × Fin 2 → ℤ)) : ℚˣ) : ℚ) ∧
    (1 : ℚ) < ((TorsionCharShift.charMap (scaleShift2 2) (Multiplicative.ofAdd
      (Pi.single ((0 : Fin 2), (0 : Fin 2)) (1 : ℤ) : Fin 2 × Fin 2 → ℤ)) : ℚˣ) : ℚ) := by
  let e00 : Fin 2 × Fin 2 → ℤ := Pi.single (0, 0) 1
  have hgt : (1 : ℚ) < (((Units.mk0 (2 : ℚ) (by norm_num)) ^ (e00 (0, 0)) : ℚˣ) : ℚ) := by
    have h1 : e00 (0, 0) = 1 := by decide
    rw [h1, zpow_one]
    norm_num
  exact ⟨hgt, hgt⟩

/-- **Sharpness Counterexample 2**: for every `N : ℕ`, `scaleShift2 N` fails `IsTorsionShift`. -/
theorem not_isTorsionShift_scaleShift2 (N : ℕ) : ¬ IsTorsionShift (scaleShift2 N) := by
  rintro ⟨hN, hpow⟩
  dsimp only [scaleShift2] at hN hpow
  let e00 : Fin 2 × Fin 2 → ℤ := Pi.single (0, 0) 1
  have hval : ((scaleHom2 (Multiplicative.ofAdd e00) ^ N : ℚˣ) : ℚ) = 1 :=
    congr_arg Units.val (hpow e00)
  rw [Units.val_pow_eq_pow_val] at hval
  change (((Units.mk0 (2 : ℚ) (by norm_num)) ^ (e00 (0, 0)) : ℚˣ) : ℚ) ^ N = 1 at hval
  have he : e00 (0, 0) = 1 := by decide
  rw [he, zpow_one] at hval
  change (2 : ℚ) ^ N = 1 at hval
  have hgt : (1 : ℚ) < (2 : ℚ) ^ N := one_lt_pow₀ (by norm_num) (by omega)
  linarith

/-- **Sharpness Counterexample 3**: `T_{0, 0} - T_{0, 1}^2` fails `[3]^*`-ideal stability. -/
theorem not_frobPullback_parabola22_q3 :
    frobPullbackHom ℚ 2 2 3 (parabolaSeries ℚ (0, 0) (0, 1)) ∉
      Ideal.span {parabolaSeries ℚ (0, 0) (0, 1)} :=
  not_frobPullback_mem_parabola (by decide) (by decide)

end AlgebraicGeometry.ShimuraVarieties.FormalSubtorusSpecial
