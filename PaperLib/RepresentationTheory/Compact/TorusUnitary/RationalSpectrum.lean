/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Compact.TorusUnitary.TorusChar
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Pi.Irrational
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Rational Torus Characters and Rational Spectrum of Unitary Z^N-Representations

This module develops rational torus characters, the rational spectrum and rational subspace of a
unitary `ℤ^N`-representation `PaperLib.UnitaryZNRep N H`, the orthogonal projection
`PaperLib.UnitaryZNRep.rationalProj`, the unconditional Hilbert-sum decomposition over rational
characters (without any separability assumption on `H`), the finite-index sublattice fixed
subspaces `PaperLib.UnitaryZNRep.latticeFixedSubspace` and their strong projection convergence to
`PaperLib.UnitaryZNRep.rationalProj`, trivial rational spectrum, and `[Nontrivial]` separation
witnesses.

## Main definitions

* `PaperLib.TorusChar.IsRational`: predicate asserting that a torus character vanishes on `m • ℤ^N`
  for some positive integer `m` (equivalently `χ ^ m = 1`, equivalently `Set.range χ.eval` is
  finite, equivalently `χ.toMonoidHom.ker` has finite index).
* `PaperLib.UnitaryZNRep.invariantSubspace` and `PaperLib.UnitaryZNRep.invariantProj`: the
  `ℤ^N`-invariant subspace `π.charEigenspace 1` and its orthogonal projection.
* `PaperLib.UnitaryZNRep.rationalSubspace`, `PaperLib.UnitaryZNRep.rationalSpectrum`,
  `PaperLib.UnitaryZNRep.HasTrivialRationalSpectrum`, and `PaperLib.UnitaryZNRep.rationalProj`: the
  closed rational subspace `ℋ_rat`, the countable rational spectrum, trivial rational spectrum, and
  the orthogonal projection `P_rat`.
* `PaperLib.UnitaryZNRep.latticeFixedSubspace` and `PaperLib.UnitaryZNRep.latticeFixedProj`:
  finite-index sublattice fixed subspaces `ℋ^{m ℤ^N}` and their orthogonal projections.

## Main results

* `PaperLib.TorusChar.countable_setOf_isRational`: the set of rational torus characters is
  countable.
* `PaperLib.TorusChar.isRational_iff_finite_range`,
  `PaperLib.TorusChar.isRational_iff_finite_quotient_ker`, and
  `PaperLib.TorusChar.isRational_iff_finiteIndex_ker`: finiteness characterizations of rational
  characters.
* `PaperLib.TorusChar.IsRational.exists_finset_forall_eval_zsmul_eq_one`: common positive period
  for a finite set of rational characters.
* `PaperLib.UnitaryZNRep.hasSum_charEigenspaceProj_rationalProj` and
  `PaperLib.UnitaryZNRep.hasSum_norm_sq_charEigenspaceProj`: unconditional orthogonal Hilbert-sum
  decomposition `P_rat v = ∑'_{χ rational} P_χ v` and norm-squared Parseval identity without
  assuming `SeparableSpace H`.
* `PaperLib.UnitaryZNRep.rationalSubspace_eq_topologicalClosure_iSup_latticeFixedSubspace` and
  `PaperLib.UnitaryZNRep.tendsto_latticeFixedProj_factorial_rationalProj`: discrete Fourier
  inversion decomposition and strong convergence of `P_{m!}` to `P_rat`.

## References

* J. von Neumann, *Proof of the Quasi-Ergodic Hypothesis*, Proceedings of the National Academy of
  Sciences, 1932, doi:10.1073/pnas.18.1.70.
* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  New York, 1982, doi:10.1007/978-1-4612-5775-2.
* U. Krengel, *Ergodic Theorems*, Walter de Gruyter, Berlin, 1985, doi:10.1515/9783110844641.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, Boca Raton, FL,
  2015, doi:10.1201/b19172.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace PaperLib

/-! ### Rational Torus Characters -/

namespace TorusChar

section Rational

variable {N : ℕ}

/-- A torus character `χ : TorusChar N` is *rational* if it vanishes identically on `m • ℤ^N`
for some positive natural number `m` (equivalently `χ ^ m = 1`). -/
def IsRational (χ : TorusChar N) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ a : Fin N → ℤ, χ.eval ((m : ℤ) • a) = 1

/-- Definitional formula for `TorusChar.IsRational`. -/
theorem isRational_def (χ : TorusChar N) :
    χ.IsRational = (∃ m : ℕ, 0 < m ∧ ∀ a : Fin N → ℤ, χ.eval ((m : ℤ) • a) = 1) := by rfl

@[grind =]
theorem isRational_iff (χ : TorusChar N) :
    χ.IsRational ↔ ∃ m : ℕ, 0 < m ∧ ∀ a : Fin N → ℤ, χ.eval ((m : ℤ) • a) = 1 := Iff.rfl

/-- A torus character is rational if and only if some positive power of it equals `1`. -/
theorem isRational_iff_pow_eq_one (χ : TorusChar N) :
    χ.IsRational ↔ ∃ m : ℕ, 0 < m ∧ χ ^ m = 1 := by
  refine ⟨fun ⟨m, hm, h⟩ ↦ ⟨m, hm, ext_eval fun a ↦ ?_⟩,
    fun ⟨m, hm, h⟩ ↦ ⟨m, hm, fun a ↦ ?_⟩⟩
  · rw [pow_eval, one_eval, ← zpow_natCast, ← eval_zsmul]
    exact h a
  · rw [eval_zsmul, zpow_natCast, ← pow_eval, h, one_eval]

/-- Coordinatewise characterization of `TorusChar.IsRational`: every coordinate `χ i` is an
`m`-th root of unity for a common `m > 0`. -/
theorem isRational_iff_forall_pow_eq_one (χ : TorusChar N) :
    χ.IsRational ↔ ∃ m : ℕ, 0 < m ∧ ∀ i : Fin N, χ i ^ m = 1 := by
  rw [isRational_iff_pow_eq_one]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  simp [funext_iff]

/-- The trivial character `1 : TorusChar N` is rational. -/
theorem isRational_one : (1 : TorusChar N).IsRational := ⟨1, Nat.one_pos, fun _ ↦ by simp⟩

/-- The inverse of a rational torus character is rational. -/
theorem IsRational.inv {χ : TorusChar N} (hχ : χ.IsRational) : χ⁻¹.IsRational := by
  obtain ⟨m, hm, hpow⟩ := (isRational_iff_pow_eq_one χ).mp hχ
  exact (isRational_iff_pow_eq_one χ⁻¹).mpr ⟨m, hm, by rw [inv_pow, hpow, inv_one]⟩

/-- The product of two rational torus characters is rational. -/
theorem IsRational.mul {χ ψ : TorusChar N} (hχ : χ.IsRational) (hψ : ψ.IsRational) :
    (χ * ψ).IsRational := by
  obtain ⟨m, hm, hχm⟩ := (isRational_iff_pow_eq_one χ).mp hχ
  obtain ⟨n, hn, hψn⟩ := (isRational_iff_pow_eq_one ψ).mp hψ
  exact (isRational_iff_pow_eq_one (χ * ψ)).mpr ⟨m * n, Nat.mul_pos hm hn, by
    rw [mul_pow, pow_mul, hχm, one_pow, one_mul, mul_comm, pow_mul, hψn, one_pow]⟩

/-- The quotient of two rational torus characters is rational. -/
theorem IsRational.div {χ ψ : TorusChar N} (hχ : χ.IsRational) (hψ : ψ.IsRational) :
    (χ / ψ).IsRational := by rw [div_eq_mul_inv]; exact hχ.mul hψ.inv

/-- Every natural power of a rational torus character is rational. -/
theorem IsRational.pow {χ : TorusChar N} (hχ : χ.IsRational) (k : ℕ) : (χ ^ k).IsRational := by
  obtain ⟨m, hm, hpow⟩ := (isRational_iff_pow_eq_one χ).mp hχ
  exact (isRational_iff_pow_eq_one (χ ^ k)).mpr ⟨m, hm, by
    rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow]⟩

/-- Every integer power of a rational torus character is rational. -/
theorem IsRational.zpow {χ : TorusChar N} (hχ : χ.IsRational) (k : ℤ) : (χ ^ k).IsRational := by
  cases k with
  | ofNat n => simpa using hχ.pow n
  | negSucc n => simpa [zpow_negSucc] using (hχ.pow (n + 1)).inv

theorem isRational_inv_iff (χ : TorusChar N) : χ⁻¹.IsRational ↔ χ.IsRational :=
  ⟨fun h ↦ by simpa using h.inv, IsRational.inv⟩

/-- Multiplying on the left by a rational character preserves rationality. -/
theorem isRational_mul_iff_left {χ ψ : TorusChar N} (hχ : χ.IsRational) :
    (χ * ψ).IsRational ↔ ψ.IsRational :=
  ⟨fun h ↦ by simpa using hχ.inv.mul h, fun hψ ↦ hχ.mul hψ⟩

/-- Multiplying on the right by a rational character preserves rationality. -/
theorem isRational_mul_iff_right {χ ψ : TorusChar N} (hψ : ψ.IsRational) :
    (χ * ψ).IsRational ↔ χ.IsRational := by rw [mul_comm]; exact isRational_mul_iff_left hψ

/-- Every finite set of rational torus characters admits a common positive period `k > 0`
annihilating all of them on `k • ℤ^N`. -/
theorem IsRational.exists_finset_forall_eval_zsmul_eq_one (F : Finset (TorusChar N))
    (hF : ∀ χ ∈ F, χ.IsRational) :
    ∃ k : ℕ, 0 < k ∧ ∀ χ ∈ F, ∀ a : Fin N → ℤ, χ.eval ((k : ℤ) • a) = 1 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert χ₀ s _ ih =>
      obtain ⟨m, hm, hχ₀⟩ := hF χ₀ (Finset.mem_insert_self χ₀ s)
      obtain ⟨k, hk, hs⟩ := ih fun χ hχ ↦ hF χ (Finset.mem_insert_of_mem hχ)
      refine ⟨m * k, Nat.mul_pos hm hk, fun χ hχ a ↦ ?_⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχs
      · rw [Nat.cast_mul, mul_smul]; exact hχ₀ ((k : ℤ) • a)
      · rw [Nat.cast_mul, mul_comm, mul_smul]; exact hs χ hχs ((m : ℤ) • a)

/-- For every `m > 0`, the set `{z : Circle | z ^ m = 1}` of `m`-th roots of unity on `Circle`
is finite. -/
private theorem finite_circle_pow_eq_one {m : ℕ} (hm : 0 < m) :
    {z : Circle | z ^ m = 1}.Finite := by
  have : NeZero m := ⟨hm.ne'⟩
  let f : {z : Circle // z ^ m = 1} → rootsOfUnity m ℂ := fun z ↦
    ⟨Circle.toUnits z.1, by
      rw [mem_rootsOfUnity', Circle.toUnits_apply, Units.val_mk0, ← Circle.coe_pow, z.2,
        Circle.coe_one]⟩
  have hf : Function.Injective f := fun z₁ z₂ h ↦ Subtype.ext <| Circle.ext <| by
    simpa only [f, Circle.toUnits_apply, Units.val_mk0] using
      congrArg (fun u : rootsOfUnity m ℂ ↦ ((u : ℂˣ) : ℂ)) h
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

/-- For every `m > 0`, the set `{χ : TorusChar N | χ ^ m = 1}` of `m`-torsion characters is
finite. -/
theorem finite_setOf_pow_eq_one {m : ℕ} (hm : 0 < m) :
    {χ : TorusChar N | χ ^ m = 1}.Finite := by
  have : Finite {z : Circle // z ^ m = 1} := (finite_circle_pow_eq_one hm).to_subtype
  let embed : {χ : TorusChar N // χ ^ m = 1} → (Fin N → {z : Circle // z ^ m = 1}) :=
    fun χ i ↦ ⟨χ.1 i, by simpa only [Pi.pow_apply, Pi.one_apply] using congrFun χ.2 i⟩
  have hinj : Function.Injective embed := fun χ₁ χ₂ h ↦
    Subtype.ext (funext fun i ↦ congrArg (fun g ↦ (g i).1) h)
  exact Set.finite_coe_iff.mp (Finite.of_injective embed hinj)

/-- The set of rational torus characters in `TorusChar N` is countable. -/
theorem countable_setOf_isRational : Set.Countable {χ : TorusChar N | χ.IsRational} := by
  have hEq : {χ : TorusChar N | χ.IsRational} =
      ⋃ m : {m : ℕ // 0 < m}, {χ : TorusChar N | χ ^ m.1 = 1} := by
    ext χ
    rw [Set.mem_iUnion, Set.mem_ofPred_eq, isRational_iff_pow_eq_one]
    simp only [Set.mem_ofPred_eq, Subtype.exists, exists_prop]
  rw [hEq]
  exact Set.countable_iUnion fun m ↦ (finite_setOf_pow_eq_one m.2).countable

/-- A torus character is rational if and only if its range `Set.range χ.eval` is finite. -/
theorem isRational_iff_finite_range (χ : TorusChar N) :
    χ.IsRational ↔ (Set.range χ.eval).Finite := by
  constructor
  · intro hχ
    obtain ⟨m, hm, hpow⟩ := (isRational_iff_pow_eq_one χ).mp hχ
    refine (finite_circle_pow_eq_one hm).subset ?_
    rintro z ⟨a, rfl⟩
    change χ.eval a ^ m = 1
    rw [← pow_eval, hpow, one_eval]
  · intro hfin
    have hfin_coord : ∀ i : Fin N, ∃ m : ℕ, 0 < m ∧ χ i ^ m = 1 := by
      intro i
      have hfin_pow : (Set.range fun k : ℕ ↦ χ i ^ k).Finite :=
        hfin.subset fun z ⟨k, hk⟩ ↦ ⟨Pi.single i (k : ℤ), by simpa using hk⟩
      have : Finite (Set.range fun k : ℕ ↦ χ i ^ k) := hfin_pow.to_subtype
      obtain ⟨k₁, k₂, hne, heq⟩ :=
        Finite.exists_ne_map_eq_of_infinite (f := fun k : ℕ ↦ (⟨χ i ^ k, ⟨k, rfl⟩⟩ :
          Set.range fun k : ℕ ↦ χ i ^ k))
      have heq' : χ i ^ k₁ = χ i ^ k₂ := congrArg Subtype.val heq
      have hcancel : ∀ a b : ℕ, a < b → χ i ^ a = χ i ^ b → ∃ m : ℕ, 0 < m ∧ χ i ^ m = 1 :=
        fun a b hab h ↦ ⟨b - a, Nat.sub_pos_of_lt hab, mul_left_cancel (a := χ i ^ a) <| by
          rw [← pow_add, Nat.add_sub_of_le hab.le, h, mul_one]⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hcancel k₁ k₂ hlt heq'
      · exact hcancel k₂ k₁ hgt heq'.symm
    choose m hmpos hmpow using hfin_coord
    let M : ℕ := ∏ i : Fin N, m i
    refine (isRational_iff_forall_pow_eq_one χ).mpr
      ⟨M, Finset.prod_pos fun i _ ↦ hmpos i, fun i ↦ ?_⟩
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    have hM : M = m i * d := hd
    rw [hM, pow_mul, hmpow i, one_pow]

/-- A torus character is rational if and only if the quotient of `Multiplicative (Fin N → ℤ)` by
`χ.toMonoidHom.ker` is finite. -/
theorem isRational_iff_finite_quotient_ker (χ : TorusChar N) :
    χ.IsRational ↔ Finite (Multiplicative (Fin N → ℤ) ⧸ χ.toMonoidHom.ker) := by
  rw [isRational_iff_finite_range]
  have hrange : (χ.toMonoidHom.range : Set Circle) = Set.range χ.eval := by
    ext z
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.toAdd, ha⟩, fun ⟨a, ha⟩ ↦ ⟨Multiplicative.ofAdd a, ha⟩⟩
  rw [← hrange, ← Set.finite_coe_iff]
  exact (QuotientGroup.quotientKerEquivRange χ.toMonoidHom).finite_iff.symm

/-- A torus character is rational if and only if `χ.toMonoidHom.ker` has finite index in
`Multiplicative (Fin N → ℤ)`. -/
theorem isRational_iff_finiteIndex_ker (χ : TorusChar N) :
    χ.IsRational ↔ χ.toMonoidHom.ker.FiniteIndex := by
  rw [isRational_iff_finite_quotient_ker, Subgroup.finiteIndex_iff,
    Subgroup.index_ne_zero_iff_finite]

end Rational

end TorusChar

/-! ### Rational Subspace, Rational Spectrum, and Orthogonal Projection -/

namespace UnitaryZNRep

section BasicSubspace

variable {N : ℕ} {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]

/-- The `ℤ^N`-invariant subspace `ℋ^{ℤ^N}` of a unitary `ℤ^N`-representation `π`, equal to the
character eigenspace `π.charEigenspace 1`. -/
def invariantSubspace (π : UnitaryZNRep N H) : Submodule ℂ H :=
  π.charEigenspace 1

/-- Definitional formula for `UnitaryZNRep.invariantSubspace`. -/
theorem invariantSubspace_def (π : UnitaryZNRep N H) :
    π.invariantSubspace = π.charEigenspace 1 := by rfl

@[grind =]
theorem mem_invariantSubspace_iff (π : UnitaryZNRep N H) (v : H) :
    v ∈ π.invariantSubspace ↔ ∀ a : Fin N → ℤ, π a v = v := by
  simp [invariantSubspace_def, mem_charEigenspace_iff]

/-- The invariant subspace of a unitary `ℤ^N`-representation is closed on a Hausdorff space. -/
theorem isClosed_invariantSubspace [T2Space H] (π : UnitaryZNRep N H) :
    IsClosed (π.invariantSubspace : Set H) :=
  π.isClosed_charEigenspace 1

/-- The rational subspace `ℋ_rat` of a unitary `ℤ^N`-representation `π`: the topological closure
of the span of all rational character eigenspaces. -/
def rationalSubspace (π : UnitaryZNRep N H) : Submodule ℂ H :=
  (⨆ χ : {χ : TorusChar N // χ.IsRational}, π.charEigenspace χ.1).topologicalClosure

/-- Definitional formula for `UnitaryZNRep.rationalSubspace`. -/
theorem rationalSubspace_def (π : UnitaryZNRep N H) :
    π.rationalSubspace =
      (⨆ χ : {χ : TorusChar N // χ.IsRational}, π.charEigenspace χ.1).topologicalClosure := by
  rfl

/-- Every rational character eigenspace is contained in `π.rationalSubspace`. -/
theorem charEigenspace_le_rationalSubspace (π : UnitaryZNRep N H) {χ : TorusChar N}
    (hχ : χ.IsRational) :
    π.charEigenspace χ ≤ π.rationalSubspace :=
  (le_iSup (fun ψ : {ψ : TorusChar N // ψ.IsRational} ↦ π.charEigenspace ψ.1) ⟨χ, hχ⟩).trans
    (Submodule.le_topologicalClosure _)

/-- The `1`-eigenspace (invariant subspace) is contained in `π.rationalSubspace`. -/
theorem charEigenspace_one_le_rationalSubspace (π : UnitaryZNRep N H) :
    π.charEigenspace 1 ≤ π.rationalSubspace :=
  π.charEigenspace_le_rationalSubspace TorusChar.isRational_one

/-- The rational subspace `π.rationalSubspace` is closed. -/
theorem isClosed_rationalSubspace (π : UnitaryZNRep N H) :
    IsClosed (π.rationalSubspace : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- The rational subspace is invariant under every operator `π a`. -/
theorem apply_mem_rationalSubspace (π : UnitaryZNRep N H) (a : Fin N → ℤ) {v : H}
    (hv : v ∈ π.rationalSubspace) :
    π a v ∈ π.rationalSubspace := by
  have hpre :
      (⨆ χ : {χ : TorusChar N // χ.IsRational}, π.charEigenspace χ.1 : Submodule ℂ H) ≤
        π.rationalSubspace.comap (π a).toLinearEquiv.toLinearMap := by
    refine iSup_le fun χ u hu ↦ ?_
    change π a u ∈ π.rationalSubspace
    rw [(mem_charEigenspace_iff _ _ _).mp hu a]
    exact π.rationalSubspace.smul_mem _ (π.charEigenspace_le_rationalSubspace χ.2 hu)
  have hclosed :
      IsClosed ((π.rationalSubspace.comap (π a).toLinearEquiv.toLinearMap : Submodule ℂ H) :
        Set H) :=
    (π.isClosed_rationalSubspace).preimage (π a).continuous
  exact Submodule.topologicalClosure_minimal _ hpre hclosed hv

/-- Twisting `π` by a rational character preserves `rationalSubspace`. -/
theorem rationalSubspace_twist_eq_of_isRational (π : UnitaryZNRep N H) {χ : TorusChar N}
    (hχ : χ.IsRational) :
    (π.twist χ).rationalSubspace = π.rationalSubspace := by
  have hsup :
      (⨆ ψ : {ψ : TorusChar N // ψ.IsRational}, (π.twist χ).charEigenspace ψ.1) =
        ⨆ ψ : {ψ : TorusChar N // ψ.IsRational}, π.charEigenspace ψ.1 := by
    refine le_antisymm (iSup_le fun ψ ↦ ?_) (iSup_le fun ψ ↦ ?_)
    · rw [charEigenspace_twist]
      exact le_iSup (fun η : {η : TorusChar N // η.IsRational} ↦ π.charEigenspace η.1)
        ⟨χ⁻¹ * ψ.1, hχ.inv.mul ψ.2⟩
    · refine le_iSup_of_le ⟨χ * ψ.1, hχ.mul ψ.2⟩ ?_
      rw [charEigenspace_twist, inv_mul_cancel_left]
  rw [rationalSubspace_def, rationalSubspace_def, hsup]

/-- The rational spectrum of a unitary `ℤ^N`-representation `π`: the set of rational torus
characters whose eigenspace is nontrivial. -/
def rationalSpectrum (π : UnitaryZNRep N H) : Set (TorusChar N) :=
  {χ : TorusChar N | χ.IsRational ∧ π.charEigenspace χ ≠ ⊥}

/-- Definitional formula for `UnitaryZNRep.rationalSpectrum`. -/
theorem rationalSpectrum_def (π : UnitaryZNRep N H) :
    π.rationalSpectrum = {χ : TorusChar N | χ.IsRational ∧ π.charEigenspace χ ≠ ⊥} := by rfl

@[simp, grind =]
theorem mem_rationalSpectrum_iff (π : UnitaryZNRep N H) (χ : TorusChar N) :
    χ ∈ π.rationalSpectrum ↔ χ.IsRational ∧ π.charEigenspace χ ≠ ⊥ := Iff.rfl

/-- The rational spectrum of every unitary `ℤ^N`-representation is countable. -/
theorem countable_rationalSpectrum (π : UnitaryZNRep N H) :
    π.rationalSpectrum.Countable :=
  TorusChar.countable_setOf_isRational.mono fun _ h ↦ h.1

/-- A unitary `ℤ^N`-representation `π` has *trivial rational spectrum* if `1` is the only
possible element of `π.rationalSpectrum` (equivalently every nontrivial rational character has
zero eigenspace). -/
def HasTrivialRationalSpectrum (π : UnitaryZNRep N H) : Prop :=
  ∀ χ ∈ π.rationalSpectrum, χ = 1

/-- Definitional formula for `UnitaryZNRep.HasTrivialRationalSpectrum`. -/
theorem hasTrivialRationalSpectrum_def (π : UnitaryZNRep N H) :
    π.HasTrivialRationalSpectrum = (∀ χ ∈ π.rationalSpectrum, χ = 1) := by rfl

@[grind =]
theorem hasTrivialRationalSpectrum_iff (π : UnitaryZNRep N H) :
    π.HasTrivialRationalSpectrum ↔
      ∀ χ : TorusChar N, χ.IsRational → χ ≠ 1 → π.charEigenspace χ = ⊥ := by
  constructor
  · intro h χ hχ hne
    by_contra hbot
    exact hne (h χ ⟨hχ, hbot⟩)
  · intro h χ hmem
    by_contra hne
    exact hmem.2 (h χ hmem.1 hne)

/-- The trivial unitary `ℤ^N`-representation has trivial rational spectrum on every normed
space `H`. -/
theorem hasTrivialRationalSpectrum_trivial :
    (trivial N H).HasTrivialRationalSpectrum := by
  rw [hasTrivialRationalSpectrum_iff]
  intro χ _ hne
  have hex : ∃ a : Fin N → ℤ, χ.eval a ≠ 1 := by
    by_contra h
    push Not at h
    exact hne (TorusChar.ext_eval fun a ↦ by simp [h a])
  obtain ⟨a, ha⟩ := hex
  ext v
  simp only [mem_charEigenspace_iff, trivial_apply, LinearIsometryEquiv.coe_one, id_eq,
    Submodule.mem_bot]
  refine ⟨fun hv ↦ ?_, fun hv b ↦ by simp [hv]⟩
  have hsub : ((χ.eval a : ℂ) - 1) • v = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact (hv a).symm
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (mt Circle.coe_eq_one.mp ha))

/-- The finite-index sublattice fixed subspace `ℋ^{m ℤ^N}` of vectors fixed by `π ((m : ℤ) • a)`
for all `a : Fin N → ℤ`. -/
def latticeFixedSubspace (π : UnitaryZNRep N H) (m : ℕ) : Submodule ℂ H where
  carrier := {v : H | ∀ a : Fin N → ℤ, π ((m : ℤ) • a) v = v}
  zero_mem' a := by simp
  add_mem' {u v} hu hv a := by rw [map_add, hu a, hv a]
  smul_mem' c {v} hv a := by rw [map_smul, hv a]

/-- Definitional carrier formula for `UnitaryZNRep.latticeFixedSubspace`. -/
theorem latticeFixedSubspace_def (π : UnitaryZNRep N H) (m : ℕ) :
    (π.latticeFixedSubspace m : Set H) = {v : H | ∀ a : Fin N → ℤ, π ((m : ℤ) • a) v = v} := by
  rfl

@[grind =]
theorem mem_latticeFixedSubspace_iff (π : UnitaryZNRep N H) (m : ℕ) (v : H) :
    v ∈ π.latticeFixedSubspace m ↔ ∀ a : Fin N → ℤ, π ((m : ℤ) • a) v = v := Iff.rfl

/-- `π.latticeFixedSubspace 1` coincides with `π.invariantSubspace`. -/
@[simp]
theorem latticeFixedSubspace_one (π : UnitaryZNRep N H) :
    π.latticeFixedSubspace 1 = π.invariantSubspace := by
  ext v
  simp [mem_latticeFixedSubspace_iff, mem_invariantSubspace_iff]

/-- Every sublattice fixed subspace `π.latticeFixedSubspace m` is closed on a Hausdorff space. -/
theorem isClosed_latticeFixedSubspace [T2Space H] (π : UnitaryZNRep N H) (m : ℕ) :
    IsClosed (π.latticeFixedSubspace m : Set H) := by
  have hset : (π.latticeFixedSubspace m : Set H) =
      ⋂ a : Fin N → ℤ, {v : H | π ((m : ℤ) • a) v = v} := by
    ext; simp [mem_latticeFixedSubspace_iff]
  rw [hset]
  exact isClosed_iInter fun a ↦ isClosed_eq (π ((m : ℤ) • a)).continuous continuous_id

/-- Divisibility implies inclusion of sublattice fixed subspaces:
`m ∣ n → ℋ^{m ℤ^N} ≤ ℋ^{n ℤ^N}`. -/
theorem latticeFixedSubspace_mono_of_dvd (π : UnitaryZNRep N H) {m n : ℕ} (hmn : m ∣ n) :
    π.latticeFixedSubspace m ≤ π.latticeFixedSubspace n := by
  obtain ⟨k, rfl⟩ := hmn
  intro v hv a
  have hsmul : ((m * k : ℕ) : ℤ) • a = (m : ℤ) • ((k : ℤ) • a) := by
    rw [Nat.cast_mul, mul_smul]
  rw [hsmul]
  exact hv ((k : ℤ) • a)

/-- The factorial sublattice fixed subspaces `m ↦ ℋ^{(m + 1)! ℤ^N}` form an increasing chain. -/
theorem monotone_latticeFixedSubspace_factorial (π : UnitaryZNRep N H) :
    Monotone fun m : ℕ ↦ π.latticeFixedSubspace (Nat.factorial (m + 1)) := by
  intro m n hmn
  exact π.latticeFixedSubspace_mono_of_dvd
    (Nat.factorial_dvd_factorial (Nat.add_le_add_right hmn 1))

/-- Every `m`-torsion character eigenspace is contained in `π.latticeFixedSubspace m`. -/
theorem charEigenspace_le_latticeFixedSubspace (π : UnitaryZNRep N H) {m : ℕ} {χ : TorusChar N}
    (hχ : χ ^ m = 1) :
    π.charEigenspace χ ≤ π.latticeFixedSubspace m := by
  intro v hv a
  rw [(mem_charEigenspace_iff _ _ _).mp hv ((m : ℤ) • a), TorusChar.eval_zsmul, zpow_natCast,
    ← TorusChar.pow_eval, hχ, TorusChar.one_eval, Circle.coe_one, one_smul]

/-- Every sublattice fixed subspace `π.latticeFixedSubspace m` is `π`-invariant. -/
theorem apply_mem_latticeFixedSubspace (π : UnitaryZNRep N H) (m : ℕ) (a : Fin N → ℤ) {v : H}
    (hv : v ∈ π.latticeFixedSubspace m) :
    π a v ∈ π.latticeFixedSubspace m := by
  intro b
  have hcomm : π ((m : ℤ) • b) (π a v) = π a (π ((m : ℤ) • b) v) := by
    change (π ((m : ℤ) • b) * π a) v = (π a * π ((m : ℤ) • b)) v
    rw [← π.apply_add, ← π.apply_add, add_comm]
  rw [hcomm, hv b]

/-! #### Discrete Fourier Decomposition of `latticeFixedSubspace` -/

/-- Explicit `m`-torsion character indexed by `k : Fin N → ZMod m`:
`(torsionChar m k) i = Circle.exp (2 * π * (k i).val / m)`. -/
private def torsionChar (m : ℕ) (k : Fin N → ZMod m) : TorusChar N :=
  fun i ↦ Circle.exp (2 * Real.pi * ((k i).val : ℝ) / (m : ℝ))

private theorem torsionChar_pow_eq_one {m : ℕ} (hm : 0 < m) (k : Fin N → ZMod m) :
    torsionChar m k ^ m = 1 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  funext i
  change Circle.exp (2 * Real.pi * ((k i).val : ℝ) / (m : ℝ)) ^ m = 1
  rw [← Circle.exp_natCast_mul, show (m : ℝ) * (2 * Real.pi * ((k i).val : ℝ) / (m : ℝ)) =
      2 * Real.pi * (((k i).val : ℤ) : ℝ) by push_cast; field_simp [hmR]]
  exact Circle.exp_two_pi_mul_int ((k i).val : ℤ)

/-- Discrete character orthogonality on `ZMod m` for a single coordinate. -/
private theorem sum_exp_zmod_eq {m : ℕ} [NeZero m] (r : ZMod m) :
    ∑ j : ZMod m,
        ((Circle.exp (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) ^ (r.val : ℤ) : Circle) : ℂ) =
      if r = 0 then (m : ℂ) else 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  by_cases hr : r = 0
  · subst hr; simp
  · simp only [hr, ↓reduceIte]
    let ζ : ℂ := (Circle.exp (2 * Real.pi * (r.val : ℝ) / (m : ℝ)) : ℂ)
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨q, hq⟩ := Circle.exp_eq_one.mp (Circle.coe_eq_one.mp h1)
      have hdiv_real : (r.val : ℝ) = (m : ℝ) * (q : ℝ) := by field_simp [hmR] at hq; exact hq
      have hdiv : (m : ℤ) ∣ (r.val : ℤ) := ⟨q, by exact_mod_cast hdiv_real⟩
      have hpos : 0 < r.val := Nat.pos_of_ne_zero fun hz ↦ hr ((ZMod.val_eq_zero r).mp hz)
      exact Nat.not_lt_of_ge (Nat.le_of_dvd hpos (Int.natCast_dvd_natCast.mp hdiv)) r.val_lt
    have hζ_pow : ζ ^ m = 1 := by
      rw [← Circle.coe_pow, ← Circle.exp_natCast_mul,
        show (m : ℝ) * (2 * Real.pi * (r.val : ℝ) / (m : ℝ)) =
          2 * Real.pi * ((r.val : ℤ) : ℝ) by push_cast; field_simp [hmR],
        Circle.exp_two_pi_mul_int, Circle.coe_one]
    have hterm : ∀ j : ZMod m,
        ((Circle.exp (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) ^ (r.val : ℤ) : Circle) : ℂ) =
          ζ ^ j.val := fun j ↦ by
      rw [← Circle.exp_intCast_mul, Int.cast_natCast, ← Circle.coe_pow, ← Circle.exp_natCast_mul]
      congr 2; ring
    simp_rw [hterm]
    have hsum_eq : ∑ j : ZMod m, ζ ^ j.val = ∑ t ∈ Finset.range m, ζ ^ t :=
      Finset.sum_bij (fun j _ ↦ j.val) (fun j _ ↦ Finset.mem_range.mpr j.val_lt)
        (fun _ _ _ _ h ↦ ZMod.val_injective m h)
        (fun t ht ↦ ⟨(t : ZMod m), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp ht)⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_eq]
    have hgeom := geom_sum_mul ζ m
    rw [hζ_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Discrete Fourier orthogonality on `Fin N → ZMod m`. -/
private theorem sum_torsionChar_eval_inv {m : ℕ} [NeZero m] (r : Fin N → ZMod m) :
    ∑ k : Fin N → ZMod m, ((torsionChar m k).eval (fun i ↦ (r i).val) : ℂ)⁻¹ =
      if r = 0 then ((m : ℂ) ^ N) else 0 := by
  have hsum :
      ∑ k : Fin N → ZMod m, ((torsionChar m k).eval (fun i ↦ (r i).val) : ℂ)⁻¹ =
        ∏ i : Fin N, ∑ j : ZMod m,
          ((Circle.exp (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) ^ (((-r i).val : ℤ)) : Circle) :
            ℂ) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TorusChar.eval_def, ← Circle.coe_inv, ← Finset.prod_inv_distrib]
    change Circle.coeHom (∏ x : Fin N, (torsionChar m k x ^ ((r x).val : ℤ))⁻¹) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (((torsionChar m k i ^ ((r i).val : ℤ))⁻¹ : Circle) : ℂ) = _
    rw [← zpow_neg]
    obtain ⟨q, hq⟩ : (m : ℤ) ∣ ((-r i).val : ℤ) + (r i).val := by
      have hz : ((((-r i).val : ℤ) + (r i).val : ℤ) : ZMod m) = 0 := by simp
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hz
    have hpow1 : Circle.exp (2 * Real.pi * ((k i).val : ℝ) / (m : ℝ)) ^ m = 1 := by
      simpa [torsionChar] using congrFun (torsionChar_pow_eq_one (NeZero.pos m) k) i
    congr 1
    rw [show ((-r i).val : ℤ) = -(r i).val + (m : ℤ) * q by linarith, zpow_add, zpow_mul,
      zpow_natCast, hpow1, one_zpow, mul_one]
    rfl
  rw [hsum]
  simp_rw [sum_exp_zmod_eq]
  by_cases hr : r = 0
  · subst hr; simp
  · simp only [hr, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin N, r i ≠ 0 := Function.ne_iff.mp hr
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [neg_ne_zero.mpr hi₀])

/-- Every finite-index sublattice fixed subspace `ℋ^{m ℤ^N}` (`0 < m`) is contained in the
algebraic span of `m`-torsion character eigenspaces, hence in `π.rationalSubspace`. -/
theorem latticeFixedSubspace_le_iSup_pow_eq_one (π : UnitaryZNRep N H) {m : ℕ} (hm : 0 < m) :
    π.latticeFixedSubspace m ≤
      ⨆ (χ : TorusChar N) (_ : χ ^ m = 1), π.charEigenspace χ := by
  have : NeZero m := ⟨hm.ne'⟩
  intro v hv
  let lift : (Fin N → ZMod m) → (Fin N → ℤ) := fun r i ↦ ((r i).val : ℤ)
  have hact_mod : ∀ a b : Fin N → ℤ, (∀ i, (a i : ZMod m) = (b i : ZMod m)) → π a v = π b v := by
    intro a b hab
    choose q hq using fun i ↦ (ZMod.intCast_eq_intCast_iff_dvd_sub (b i) (a i) m).mp (hab i).symm
    have hdecomp : a = b + (m : ℤ) • q := funext fun i ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hq i]
    rw [hdecomp, π.apply_add, LinearIsometryEquiv.coe_mul, Function.comp_apply, hv q]
  let c : ℂ := ((m : ℂ) ^ N)⁻¹
  let comp (k : Fin N → ZMod m) : H :=
    c • ∑ r : Fin N → ZMod m, (((torsionChar m k).eval (lift r) : ℂ)⁻¹) • π (lift r) v
  have hcomp_mem : ∀ k : Fin N → ZMod m, comp k ∈ π.charEigenspace (torsionChar m k) := by
    intro k
    rw [mem_charEigenspace_iff]
    intro a
    let shift : (Fin N → ZMod m) := fun i ↦ (a i : ZMod m)
    have hshift_eval : ∀ r : Fin N → ZMod m,
        (torsionChar m k).eval (lift (r + shift)) =
          (torsionChar m k).eval (lift r) * (torsionChar m k).eval a := fun r ↦ by
      choose q hq using fun i ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
        (show ((lift (r + shift) i - (lift r i + a i) : ℤ) : ZMod m) = 0 by simp [lift, shift])
      have heq : lift (r + shift) = lift r + a + (m : ℤ) • q := funext fun i ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hq i]
      rw [heq, TorusChar.eval_add, TorusChar.eval_add, TorusChar.eval_zsmul, zpow_natCast,
        ← TorusChar.pow_eval, torsionChar_pow_eq_one hm k, TorusChar.one_eval, mul_one]
    have hshift_act : ∀ r : Fin N → ZMod m, π a (π (lift r) v) = π (lift (r + shift)) v := by
      intro r
      change (π a * π (lift r)) v = π (lift (r + shift)) v
      rw [← π.apply_add]
      exact hact_mod _ _ fun i ↦ by simp [lift, shift, add_comm]
    calc
      π a (comp k)
          = c • ∑ r : Fin N → ZMod m,
              (((torsionChar m k).eval (lift r) : ℂ)⁻¹) • π (lift (r + shift)) v := by
            simp only [comp, map_smul, map_sum, hshift_act]
      _ = c • ∑ r' : Fin N → ZMod m,
              (((torsionChar m k).eval (lift (r' - shift)) : ℂ)⁻¹) • π (lift r') v := by
            congr 1; exact Fintype.sum_equiv (Equiv.addRight shift) _ _ fun r ↦ by simp
      _ = ((torsionChar m k).eval a : ℂ) • comp k := by
            change c • ∑ r' : Fin N → ZMod m,
                (((torsionChar m k).eval (lift (r' - shift)) : ℂ)⁻¹) • π (lift r') v =
              ((torsionChar m k).eval a : ℂ) • (c • ∑ r' : Fin N → ZMod m,
                (((torsionChar m k).eval (lift r') : ℂ)⁻¹) • π (lift r') v)
            rw [smul_comm ((torsionChar m k).eval a : ℂ) c]; congr 1; rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun r' _ ↦ ?_
            have hr' := hshift_eval (r' - shift); rw [sub_add_cancel] at hr'
            have hinv : ((torsionChar m k).eval (lift (r' - shift)) : ℂ)⁻¹ =
                ((torsionChar m k).eval a : ℂ) * ((torsionChar m k).eval (lift r') : ℂ)⁻¹ := by
              rw [hr', Circle.coe_mul, mul_inv, mul_comm, mul_assoc,
                inv_mul_cancel₀ (Circle.coe_ne_zero _), mul_one]
            rw [hinv, mul_smul]
  have hdecomp : ∑ k : Fin N → ZMod m, comp k = v := by
    have hmC : (m : ℂ) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hm.ne')
    calc
      ∑ k : Fin N → ZMod m, comp k
          = c • ∑ k : Fin N → ZMod m, ∑ r : Fin N → ZMod m,
              (((torsionChar m k).eval (lift r) : ℂ)⁻¹) • π (lift r) v := by
            rw [← Finset.smul_sum]
      _ = c • ∑ r : Fin N → ZMod m,
              (if r = 0 then (m : ℂ) ^ N else 0) • π (lift r) v := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.sum_smul, sum_torsionChar_eval_inv r]
      _ = c • ((m : ℂ) ^ N • π (lift 0) v) := by
            congr 1; rw [Finset.sum_eq_single 0 (fun r _ hr ↦ by simp [hr])
              (fun h ↦ (h (Finset.mem_univ 0)).elim)]; simp
      _ = v := by
            have hlift0 : lift 0 = 0 := funext fun i ↦ by simp [lift]
            rw [hlift0, π.apply_zero, LinearIsometryEquiv.coe_one, id_eq, smul_smul,
              inv_mul_cancel₀ hmC, one_smul]
  rw [← hdecomp]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.mem_iSup_of_mem (torsionChar m k)
    (Submodule.mem_iSup_of_mem (torsionChar_pow_eq_one hm k) (hcomp_mem k))

/-- Every finite-index sublattice fixed subspace `ℋ^{m ℤ^N}` (`0 < m`) lies in
`π.rationalSubspace`. -/
theorem latticeFixedSubspace_le_rationalSubspace (π : UnitaryZNRep N H) {m : ℕ} (hm : 0 < m) :
    π.latticeFixedSubspace m ≤ π.rationalSubspace :=
  (π.latticeFixedSubspace_le_iSup_pow_eq_one hm).trans <|
    iSup_le fun χ ↦ iSup_le fun hχ ↦
      π.charEigenspace_le_rationalSubspace
        ((TorusChar.isRational_iff_pow_eq_one χ).mpr ⟨m, hm, hχ⟩)

/-- The algebraic span of all rational character eigenspaces coincides with the supremum of all
finite-index sublattice fixed subspaces `ℋ^{m ℤ^N}` (`m > 0`). -/
theorem iSup_charEigenspace_isRational_eq_iSup_latticeFixedSubspace (π : UnitaryZNRep N H) :
    (⨆ χ : {χ : TorusChar N // χ.IsRational}, π.charEigenspace χ.1) =
      ⨆ m : {m : ℕ // 0 < m}, π.latticeFixedSubspace m.1 := by
  refine le_antisymm (iSup_le fun χ ↦ ?_) (iSup_le fun m ↦ ?_)
  · obtain ⟨m, hm, hpow⟩ := (TorusChar.isRational_iff_pow_eq_one χ.1).mp χ.2
    exact (π.charEigenspace_le_latticeFixedSubspace hpow).trans
      (le_iSup (fun n : {n : ℕ // 0 < n} ↦ π.latticeFixedSubspace n.1) ⟨m, hm⟩)
  · exact (π.latticeFixedSubspace_le_iSup_pow_eq_one m.2).trans <|
      iSup_le fun χ ↦ iSup_le fun hpow ↦
        le_iSup (fun ψ : {ψ : TorusChar N // ψ.IsRational} ↦ π.charEigenspace ψ.1)
          ⟨χ, (TorusChar.isRational_iff_pow_eq_one χ).mpr ⟨m.1, m.2, hpow⟩⟩

/-- **Sublattice characterization of the rational subspace**: `ℋ_rat` is the closure of the
supremum of all finite-index sublattice fixed subspaces `ℋ^{m ℤ^N}` (`m > 0`). -/
theorem rationalSubspace_eq_topologicalClosure_iSup_latticeFixedSubspace
    (π : UnitaryZNRep N H) :
    π.rationalSubspace =
      (⨆ m : {m : ℕ // 0 < m}, π.latticeFixedSubspace m.1).topologicalClosure := by
  rw [rationalSubspace_def, iSup_charEigenspace_isRational_eq_iSup_latticeFixedSubspace]

/-- The rational subspace `ℋ_rat` is also the closure of the increasing factorial chain
`⋃ m, ℋ^{(m + 1)! ℤ^N}`. -/
theorem rationalSubspace_eq_topologicalClosure_iSup_latticeFixedSubspace_factorial
    (π : UnitaryZNRep N H) :
    π.rationalSubspace =
      (⨆ m : ℕ, π.latticeFixedSubspace (Nat.factorial (m + 1))).topologicalClosure := by
  rw [rationalSubspace_eq_topologicalClosure_iSup_latticeFixedSubspace]
  congr 1
  refine le_antisymm (iSup_le fun m ↦ ?_) (iSup_le fun m ↦ ?_)
  · refine (π.latticeFixedSubspace_mono_of_dvd ?_).trans
      (le_iSup (fun n : ℕ ↦ π.latticeFixedSubspace (Nat.factorial (n + 1))) (m.1 - 1))
    rw [Nat.sub_add_cancel m.2]
    exact Nat.dvd_factorial m.2 le_rfl
  · exact le_iSup (fun n : {n : ℕ // 0 < n} ↦ π.latticeFixedSubspace n.1)
      ⟨Nat.factorial (m + 1), Nat.factorial_pos (m + 1)⟩

end BasicSubspace

section HilbertSpace

variable {N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Orthogonality characterization of `(π.rationalSubspace)ᗮ`: a vector is orthogonal to the
rational subspace if and only if it is orthogonal to every rational character eigenspace. -/
theorem mem_orthogonal_rationalSubspace_iff_forall_inner (π : UnitaryZNRep N H) (v : H) :
    v ∈ (π.rationalSubspace)ᗮ ↔
      ∀ χ : TorusChar N, χ.IsRational → ∀ u ∈ π.charEigenspace χ, ⟪u, v⟫_ℂ = 0 := by
  rw [rationalSubspace_def, Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal]
  simp [Submodule.mem_orthogonal]

/-- The family of rational character eigenspaces forms an `OrthogonalFamily`. -/
theorem orthogonalFamily_charEigenspace_isRational (π : UnitaryZNRep N H) :
    OrthogonalFamily ℂ
      (fun χ : {χ : TorusChar N // χ.IsRational} ↦ ↥(π.charEigenspace χ.1))
      (fun χ ↦ (π.charEigenspace χ.1).subtypeₗᵢ) :=
  OrthogonalFamily.of_pairwise fun _ _ hne ↦
    π.isOrtho_charEigenspace_of_ne (Subtype.coe_ne_coe.mpr hne)

/-- `π` has trivial rational spectrum if and only if `π.rationalSubspace = π.charEigenspace 1`. -/
theorem hasTrivialRationalSpectrum_iff_rationalSubspace_eq (π : UnitaryZNRep N H) :
    π.HasTrivialRationalSpectrum ↔ π.rationalSubspace = π.charEigenspace 1 := by
  constructor
  · intro h
    rw [hasTrivialRationalSpectrum_iff] at h
    refine le_antisymm ?_ π.charEigenspace_one_le_rationalSubspace
    rw [rationalSubspace_def]
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun χ ↦ ?_) (π.isClosed_charEigenspace 1)
    by_cases h1 : χ.1 = 1
    · rw [h1]
    · rw [h χ.1 χ.2 h1]; exact bot_le
  · intro heq
    rw [hasTrivialRationalSpectrum_iff]
    intro χ hχ hne
    rw [Submodule.eq_bot_iff]
    intro v hv
    exact inner_self_eq_zero.mp (inner_eq_zero_of_mem_charEigenspace_of_ne hne hv
      (heq ▸ π.charEigenspace_le_rationalSubspace hχ hv))

variable [CompleteSpace H]

/-- The invariant subspace `π.invariantSubspace` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionInvariantSubspace (π : UnitaryZNRep N H) :
    π.invariantSubspace.HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ H _ _ _ π.invariantSubspace
    (isClosed_invariantSubspace π).completeSpace_coe

/-- The orthogonal projection onto the invariant subspace `π.invariantSubspace`. -/
def invariantProj (π : UnitaryZNRep N H) : H →L[ℂ] H := π.invariantSubspace.starProjection

/-- Definitional expansion of `invariantProj` as `Submodule.starProjection`. -/
theorem invariantProj_def (π : UnitaryZNRep N H) :
    π.invariantProj = π.invariantSubspace.starProjection := by rfl

/-- `π.invariantProj` agrees with `π.charEigenspaceProj 1`. -/
theorem invariantProj_eq_charEigenspaceProj_one (π : UnitaryZNRep N H) :
    π.invariantProj = π.charEigenspaceProj 1 := by
  rw [invariantProj_def, charEigenspaceProj_def]
  refine ContinuousLinearMap.ext fun v ↦ Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [invariantSubspace_def]
    exact Submodule.starProjection_apply_mem _ v
  · rw [invariantSubspace_def]
    exact Submodule.sub_starProjection_mem_orthogonal v

/-- Every closed rational subspace `π.rationalSubspace` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionRationalSubspace (π : UnitaryZNRep N H) :
    π.rationalSubspace.HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ H _ _ _ π.rationalSubspace
    (isClosed_rationalSubspace π).completeSpace_coe

/-- The orthogonal projection `P_rat` onto the rational subspace `π.rationalSubspace`, implemented
via `Submodule.starProjection`. -/
def rationalProj (π : UnitaryZNRep N H) : H →L[ℂ] H := π.rationalSubspace.starProjection

/-- Definitional expansion of `rationalProj` as `Submodule.starProjection`. -/
theorem rationalProj_def (π : UnitaryZNRep N H) :
    π.rationalProj = π.rationalSubspace.starProjection := by rfl

/-- The image of `rationalProj` lies in `π.rationalSubspace`. -/
theorem rationalProj_mem (π : UnitaryZNRep N H) (v : H) :
    π.rationalProj v ∈ π.rationalSubspace := Submodule.starProjection_apply_mem _ v

/-- A vector is fixed by `rationalProj` if and only if it belongs to `π.rationalSubspace`. -/
theorem rationalProj_eq_self_iff (π : UnitaryZNRep N H) {v : H} :
    π.rationalProj v = v ↔ v ∈ π.rationalSubspace := Submodule.starProjection_eq_self_iff

/-- Subtracting `rationalProj v` leaves a vector orthogonal to `π.rationalSubspace`. -/
theorem sub_rationalProj_mem_orthogonal (π : UnitaryZNRep N H) (v : H) :
    v - π.rationalProj v ∈ (π.rationalSubspace)ᗮ := Submodule.sub_starProjection_mem_orthogonal v

/-- Every unitary operator `π a` commutes with the orthogonal projection `rationalProj`. -/
theorem rationalProj_comm (π : UnitaryZNRep N H) (a : Fin N → ℤ) (v : H) :
    π a (π.rationalProj v) = π.rationalProj (π a v) := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (π.apply_mem_rationalSubspace a (π.rationalProj_mem v)) fun u hu ↦ ?_).symm
  rw [← (π a).map_sub, π.inner_apply_left]
  exact Submodule.starProjection_inner_eq_zero v _ (π.apply_mem_rationalSubspace (-a) hu)

/-- `rationalProj` is idempotent. -/
theorem rationalProj_idempotent (π : UnitaryZNRep N H) (v : H) :
    π.rationalProj (π.rationalProj v) = π.rationalProj v :=
  (π.rationalProj_eq_self_iff).mpr (π.rationalProj_mem v)

/-- `rationalProj` is self-adjoint. -/
theorem rationalProj_selfAdjoint (π : UnitaryZNRep N H) : IsSelfAdjoint π.rationalProj :=
  isSelfAdjoint_starProjection π.rationalSubspace

/-- Moving `rationalProj` from the left inner-product slot to the right. -/
theorem inner_rationalProj_left (π : UnitaryZNRep N H) (u v : H) :
    ⟪π.rationalProj u, v⟫_ℂ = ⟪u, π.rationalProj v⟫_ℂ :=
  Submodule.inner_starProjection_left_eq_right π.rationalSubspace u v

/-- Moving `rationalProj` from the right inner-product slot to the left. -/
theorem inner_rationalProj_right (π : UnitaryZNRep N H) (u v : H) :
    ⟪u, π.rationalProj v⟫_ℂ = ⟪π.rationalProj u, v⟫_ℂ := (π.inner_rationalProj_left u v).symm

/-- Twisting `π` by a rational character preserves `rationalProj`. -/
theorem rationalProj_twist_eq_of_isRational (π : UnitaryZNRep N H) {χ : TorusChar N}
    (hχ : χ.IsRational) :
    (π.twist χ).rationalProj = π.rationalProj := by
  ext v
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [π.rationalSubspace_twist_eq_of_isRational hχ]; exact π.rationalProj_mem v
  · rw [π.rationalSubspace_twist_eq_of_isRational hχ]; exact π.sub_rationalProj_mem_orthogonal v

/-- A vector belongs to `(π.rationalSubspace)ᗮ` if and only if its projection onto every
rational character eigenspace vanishes. -/
theorem mem_orthogonal_rationalSubspace_iff (π : UnitaryZNRep N H) (v : H) :
    v ∈ (π.rationalSubspace)ᗮ ↔
      ∀ χ : TorusChar N, χ.IsRational → π.charEigenspaceProj χ v = 0 := by
  rw [mem_orthogonal_rationalSubspace_iff_forall_inner]
  refine forall_congr' fun χ ↦ imp_congr_right fun _ ↦ ?_
  rw [charEigenspaceProj_def, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]

/-- `π` has trivial rational spectrum if and only if `π.rationalProj = π.charEigenspaceProj 1`. -/
theorem hasTrivialRationalSpectrum_iff_rationalProj_eq (π : UnitaryZNRep N H) :
    π.HasTrivialRationalSpectrum ↔ π.rationalProj = π.charEigenspaceProj 1 := by
  rw [hasTrivialRationalSpectrum_iff_rationalSubspace_eq, rationalProj_def, charEigenspaceProj_def]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ Submodule.eq_starProjection_of_mem_orthogonal
    (by rw [h]; exact Submodule.starProjection_apply_mem _ v)
    (by rw [h]; exact Submodule.sub_starProjection_mem_orthogonal v), fun h ↦ ?_⟩
  have hr := congrArg (fun T : H →L[ℂ] H ↦ LinearMap.range (T : H →ₗ[ℂ] H)) h
  simpa only [Submodule.range_starProjection] using hr

/-! #### Hilbert-Sum Decomposition over Rational Characters -/

/-- Pairwise orthogonality of the projected vectors `χ ↦ π.charEigenspaceProj χ.1 v`. -/
theorem pairwise_inner_charEigenspaceProj (π : UnitaryZNRep N H) (v : H) :
    Pairwise fun χ₁ χ₂ : {χ : TorusChar N // χ.IsRational} ↦
      ⟪π.charEigenspaceProj χ₁.1 v, π.charEigenspaceProj χ₂.1 v⟫_ℂ = 0 :=
  fun _ _ hne ↦
    inner_eq_zero_of_mem_charEigenspace_of_ne (Subtype.coe_ne_coe.mpr hne)
      (π.charEigenspaceProj_mem _ v) (π.charEigenspaceProj_mem _ v)

/-- **Unconditional Hilbert-sum decomposition of `P_rat`**: for every `v : H` (without any
separability hypothesis on `H`), the orthogonal projections onto rational character eigenspaces
sum unconditionally to `π.rationalProj v`. -/
theorem hasSum_charEigenspaceProj_rationalProj (π : UnitaryZNRep N H) (v : H) :
    HasSum (fun χ : {χ : TorusChar N // χ.IsRational} ↦ π.charEigenspaceProj χ.1 v)
      (π.rationalProj v) := by
  classical
  let G : {χ : TorusChar N // χ.IsRational} → Type _ := fun χ ↦ ↥(π.charEigenspace χ.1)
  have hcomplete : ∀ χ : {χ : TorusChar N // χ.IsRational}, CompleteSpace (G χ) := fun χ ↦
    (π.isClosed_charEigenspace χ.1).completeSpace_coe
  let hOrtho := π.orthogonalFamily_charEigenspace_isRational
  have hmem_range : π.rationalProj v ∈ LinearMap.range hOrtho.linearIsometry.toLinearMap := by
    rw [hOrtho.range_linearIsometry]
    have hsup : (⨆ χ : {χ : TorusChar N // χ.IsRational},
        LinearMap.range ((π.charEigenspace χ.1).subtypeₗᵢ.toLinearMap)) =
        ⨆ χ : {χ : TorusChar N // χ.IsRational}, π.charEigenspace χ.1 := by
      congr 1; ext χ; simp [Submodule.subtypeₗᵢ_toLinearMap, Submodule.range_subtype]
    rw [hsup, ← rationalSubspace_def]
    exact π.rationalProj_mem v
  obtain ⟨f, hf⟩ := hmem_range
  have hsum_f :
      HasSum (fun η : {η : TorusChar N // η.IsRational} ↦ ((f η : G η) : H))
        (π.rationalProj v) := by
    have h := hOrtho.hasSum_linearIsometry f
    rwa [show hOrtho.linearIsometry f = π.rationalProj v from hf] at h
  have hf_val : ∀ χ : {χ : TorusChar N // χ.IsRational},
      ((f χ : G χ) : H) = π.charEigenspaceProj χ.1 v := by
    intro χ
    rw [charEigenspaceProj_def]
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (f χ).2 fun u hu ↦ ?_).symm
    have hinner_rat : ⟪v - π.rationalProj v, u⟫_ℂ = 0 :=
      Submodule.starProjection_inner_eq_zero v u (π.charEigenspace_le_rationalSubspace χ.2 hu)
    have hinner_sum : ⟪π.rationalProj v, u⟫_ℂ = ⟪((f χ : G χ) : H), u⟫_ℂ := by
      have hhas' : HasSum (fun η : {η : TorusChar N // η.IsRational} ↦ ⟪u, ((f η : G η) : H)⟫_ℂ)
          ⟪u, π.rationalProj v⟫_ℂ := by
        simpa only [innerSL_apply_apply] using (ContinuousLinearMap.hasSum (innerSL ℂ u) hsum_f)
      have hite : HasSum (fun η : {η : TorusChar N // η.IsRational} ↦ ⟪u, ((f η : G η) : H)⟫_ℂ)
          ⟪u, ((f χ : G χ) : H)⟫_ℂ :=
        (hasSum_ite_eq χ ⟪u, ((f χ : G χ) : H)⟫_ℂ).congr_fun fun η ↦ by
          by_cases hη : η = χ
          · subst hη; simp
          · simp only [hη, ↓reduceIte]
            exact inner_eq_zero_of_mem_charEigenspace_of_ne
              (Subtype.coe_ne_coe.mpr (Ne.symm hη)) hu (f η).2
      simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (hhas'.unique hite)
    rw [show v - ((f χ : G χ) : H) =
        (v - π.rationalProj v) + (π.rationalProj v - ((f χ : G χ) : H)) by abel,
      inner_add_left, hinner_rat, zero_add, inner_sub_left, hinner_sum, sub_self]
  exact hsum_f.congr_fun fun χ ↦ (hf_val χ).symm

/-- **Parseval norm-squared identity on `ℋ_rat`**: `∑'_{χ rational} ‖P_χ v‖² = ‖P_rat v‖²`. -/
theorem hasSum_norm_sq_charEigenspaceProj (π : UnitaryZNRep N H) (v : H) :
    HasSum (fun χ : {χ : TorusChar N // χ.IsRational} ↦ ‖π.charEigenspaceProj χ.1 v‖ ^ 2)
      (‖π.rationalProj v‖ ^ 2) :=
  TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero
    (π.pairwise_inner_charEigenspaceProj v) (π.hasSum_charEigenspaceProj_rationalProj v)

/-- The residual `P_rat v - ∑_{χ ∈ F} P_χ v` is orthogonal to every summand in `F` and satisfies
the exact Pythagorean tail identity
`‖P_rat v - ∑_{χ ∈ F} P_χ v‖² = ‖P_rat v‖² - ∑_{χ ∈ F} ‖P_χ v‖²`. -/
theorem norm_rationalProj_sub_sum_charEigenspaceProj_sq (π : UnitaryZNRep N H) (v : H)
    (F : Finset {χ : TorusChar N // χ.IsRational}) :
    ‖π.rationalProj v - ∑ χ ∈ F, π.charEigenspaceProj χ.1 v‖ ^ 2 =
      ‖π.rationalProj v‖ ^ 2 - ∑ χ ∈ F, ‖π.charEigenspaceProj χ.1 v‖ ^ 2 := by
  have horth :
      ⟪π.rationalProj v - ∑ χ ∈ F, π.charEigenspaceProj χ.1 v,
        ∑ χ ∈ F, π.charEigenspaceProj χ.1 v⟫_ℂ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun χ hχ ↦ ?_
    rw [inner_sub_left, sum_inner, Finset.sum_eq_single χ
      (fun η _ hη ↦ π.pairwise_inner_charEigenspaceProj v hη) (fun h ↦ (h hχ).elim)]
    have hself : π.charEigenspaceProj χ.1 (π.charEigenspaceProj χ.1 v) =
        π.charEigenspaceProj χ.1 v :=
      (π.charEigenspaceProj_eq_self_iff χ.1).mpr (π.charEigenspaceProj_mem χ.1 v)
    rw [π.inner_rationalProj_left, (π.rationalProj_eq_self_iff).mpr
      (π.charEigenspace_le_rationalSubspace χ.2 (π.charEigenspaceProj_mem χ.1 v))]
    rw [charEigenspaceProj_def] at hself ⊢
    rw [Submodule.inner_starProjection_left_eq_right, hself, sub_self]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (π.rationalProj v - ∑ χ ∈ F, π.charEigenspaceProj χ.1 v)
    (∑ χ ∈ F, π.charEigenspaceProj χ.1 v) horth
  rw [sub_add_cancel] at hpyth
  have hsum_sq := TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
    ((π.pairwise_inner_charEigenspaceProj v).set_pairwise F)
  linarith [sq (‖π.rationalProj v‖), sq (‖π.rationalProj v - ∑ χ ∈ F, π.charEigenspaceProj χ.1 v‖),
    sq (‖∑ χ ∈ F, π.charEigenspaceProj χ.1 v‖)]

/-- Exact tail-series identity for the squared approximation error:
`‖P_rat v - ∑_{χ ∈ F} P_χ v‖² = ∑'_{χ : {χ // χ ∉ F}} ‖P_χ v‖²`. -/
theorem norm_rationalProj_sub_sum_charEigenspaceProj_sq_eq_tsum (π : UnitaryZNRep N H) (v : H)
    (F : Finset {χ : TorusChar N // χ.IsRational}) :
    ‖π.rationalProj v - ∑ χ ∈ F, π.charEigenspaceProj χ.1 v‖ ^ 2 =
      ∑' χ : {χ : {χ : TorusChar N // χ.IsRational} // χ ∉ F},
        ‖π.charEigenspaceProj χ.1.1 v‖ ^ 2 := by
  rw [π.norm_rationalProj_sub_sum_charEigenspaceProj_sq v F]
  exact ((Finset.hasSum_iff_compl (s := F)).mp (π.hasSum_norm_sq_charEigenspaceProj v)).tsum_eq.symm

/-- Finite partial-sum approximation of `P_rat v`: for every `ε > 0`, there exists a finite set
`F` of rational characters such that `‖P_rat v - ∑_{χ ∈ F} P_χ v‖ < ε`. -/
theorem exists_finset_norm_rationalProj_sub_sum_lt (π : UnitaryZNRep N H) (v : H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset {χ : TorusChar N // χ.IsRational},
      ‖π.rationalProj v - ∑ χ ∈ F, π.charEigenspaceProj χ.1 v‖ < ε := by
  have htend : Tendsto (fun F : Finset {χ : TorusChar N // χ.IsRational} ↦
      ∑ χ ∈ F, π.charEigenspaceProj χ.1 v) atTop (𝓝 (π.rationalProj v)) :=
    π.hasSum_charEigenspaceProj_rationalProj v
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp (htend.eventually (Metric.ball_mem_nhds _ hε))
  exact ⟨F, by simpa only [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp (hF F le_rfl)⟩

/-- Finite partial-sum approximation for vectors in `π.rationalSubspace`: if `v ∈ ℋ_rat`, then
for every `ε > 0` there exists a finite set `F` of rational characters such that
`‖v - ∑_{χ ∈ F} P_χ v‖ < ε`. -/
theorem exists_finset_norm_sub_sum_lt_of_mem_rationalSubspace (π : UnitaryZNRep N H)
    {v : H} (hv : v ∈ π.rationalSubspace) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset {χ : TorusChar N // χ.IsRational},
      ‖v - ∑ χ ∈ F, π.charEigenspaceProj χ.1 v‖ < ε := by
  simpa only [(π.rationalProj_eq_self_iff).mpr hv] using
    π.exists_finset_norm_rationalProj_sub_sum_lt v hε

/-! #### Sublattice Fixed Projections and Strong Convergence -/

/-- Every closed sublattice fixed subspace `π.latticeFixedSubspace m` admits an orthogonal
projection. -/
instance instHasOrthogonalProjectionLatticeFixedSubspace (π : UnitaryZNRep N H) (m : ℕ) :
    (π.latticeFixedSubspace m).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ H _ _ _ (π.latticeFixedSubspace m)
    (isClosed_latticeFixedSubspace π m).completeSpace_coe

/-- The orthogonal projection onto the sublattice fixed subspace `ℋ^{m ℤ^N}`. -/
def latticeFixedProj (π : UnitaryZNRep N H) (m : ℕ) : H →L[ℂ] H :=
  (π.latticeFixedSubspace m).starProjection

/-- Definitional expansion of `latticeFixedProj` as `Submodule.starProjection`. -/
theorem latticeFixedProj_def (π : UnitaryZNRep N H) (m : ℕ) :
    π.latticeFixedProj m = (π.latticeFixedSubspace m).starProjection := by rfl

/-- The image of `latticeFixedProj m` lies in `π.latticeFixedSubspace m`. -/
theorem latticeFixedProj_mem (π : UnitaryZNRep N H) (m : ℕ) (v : H) :
    π.latticeFixedProj m v ∈ π.latticeFixedSubspace m := Submodule.starProjection_apply_mem _ v

/-- A vector is fixed by `latticeFixedProj m` if and only if it belongs to
`π.latticeFixedSubspace m`. -/
theorem latticeFixedProj_eq_self_iff (π : UnitaryZNRep N H) (m : ℕ) {v : H} :
    π.latticeFixedProj m v = v ↔ v ∈ π.latticeFixedSubspace m :=
  Submodule.starProjection_eq_self_iff

/-- Every unitary operator `π a` commutes with `latticeFixedProj m`. -/
theorem latticeFixedProj_comm (π : UnitaryZNRep N H) (m : ℕ) (a : Fin N → ℤ) (v : H) :
    π a (π.latticeFixedProj m v) = π.latticeFixedProj m (π a v) := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (π.apply_mem_latticeFixedSubspace m a (π.latticeFixedProj_mem m v)) fun u hu ↦ ?_).symm
  rw [← (π a).map_sub, π.inner_apply_left]
  exact Submodule.starProjection_inner_eq_zero v _ (π.apply_mem_latticeFixedSubspace m (-a) hu)

/-- **Strong convergence of factorial sublattice projections**: as `m → ∞`, the orthogonal
projections onto `ℋ^{(m + 1)! ℤ^N}` converge strongly to `π.rationalProj`. -/
theorem tendsto_latticeFixedProj_factorial_rationalProj (π : UnitaryZNRep N H) (v : H) :
    Tendsto (fun m : ℕ ↦ π.latticeFixedProj (Nat.factorial (m + 1)) v) atTop
      (𝓝 (π.rationalProj v)) := by
  have htend := Submodule.starProjection_tendsto_closure_iSup
    (fun m : ℕ ↦ π.latticeFixedSubspace (Nat.factorial (m + 1)))
    π.monotone_latticeFixedSubspace_factorial v
  have hEq : (⨆ m : ℕ, π.latticeFixedSubspace (Nat.factorial (m + 1))).topologicalClosure =
      π.rationalSubspace :=
    π.rationalSubspace_eq_topologicalClosure_iSup_latticeFixedSubspace_factorial.symm
  have hproj :
      (⨆ m : ℕ, π.latticeFixedSubspace (Nat.factorial (m + 1))).topologicalClosure.starProjection
          v =
        π.rationalProj v :=
    Submodule.eq_starProjection_of_mem_orthogonal
      (by rw [hEq]; exact π.rationalProj_mem v)
      (by rw [hEq]; exact π.sub_rationalProj_mem_orthogonal v)
  simpa only [latticeFixedProj_def, hproj] using htend

end HilbertSpace

end UnitaryZNRep

/-! ### Nontriviality and Separation Witnesses -/

section Witnesses

/-- Positive separation witness: for `N ≥ 1`, there exists a nontrivial rational torus character
(of order `2`). -/
theorem exists_isRational_ne_one (N : ℕ) [NeZero N] :
    ∃ χ : TorusChar N, χ.IsRational ∧ χ ≠ 1 := by
  refine ⟨Pi.mulSingle 0 (-1 : Circle),
    (TorusChar.isRational_iff_forall_pow_eq_one _).mpr ⟨2, Nat.two_pos, fun i ↦ ?_⟩, fun h ↦ ?_⟩
  · by_cases hi : i = 0
    · subst hi; simp [Pi.mulSingle_eq_same]
    · simp [Pi.mulSingle_eq_of_ne hi]
  · have h0 := congrArg (fun χ : TorusChar N ↦ (χ 0 : ℂ)) h
    simp only [Pi.mulSingle_eq_same, Circle.coe_neg, Circle.coe_one, Pi.one_apply] at h0
    norm_num at h0

/-- Negative separation witness: for `N ≥ 1`, there exists a non-rational torus character
(constructed from `Circle.exp 1` using the irrationality of `π`). -/
theorem exists_not_isRational (N : ℕ) [NeZero N] :
    ∃ χ : TorusChar N, ¬ χ.IsRational := by
  refine ⟨Pi.mulSingle 0 (Circle.exp 1), fun hrat ↦ ?_⟩
  obtain ⟨m, hm, hpow⟩ := (TorusChar.isRational_iff_forall_pow_eq_one _).mp hrat
  have h0 : Circle.exp 1 ^ m = 1 := by simpa only [Pi.mulSingle_eq_same] using hpow 0
  rw [← Circle.exp_natCast_mul, mul_one, Circle.exp_eq_one] at h0
  obtain ⟨k, hk⟩ := h0
  have hk_ne : (2 * k : ℤ) ≠ 0 := fun hzk ↦ by
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero, zero_mul] at hk
    exact (Nat.cast_ne_zero.mpr hm.ne') hk
  exact (irrational_pi.intCast_mul hk_ne).ne_int m (by push_cast; linarith)

/-- Positive witness for `HasTrivialRationalSpectrum`: on `ℂ`, the trivial unitary
`ℤ^N`-representation has trivial rational spectrum (and `ℂ` is nontrivial). -/
theorem exists_hasTrivialRationalSpectrum (N : ℕ) :
    ∃ (π : UnitaryZNRep N ℂ), π.HasTrivialRationalSpectrum :=
  ⟨UnitaryZNRep.trivial N ℂ, UnitaryZNRep.hasTrivialRationalSpectrum_trivial⟩

/-- Negative separation witness for `HasTrivialRationalSpectrum`: for `N ≥ 1`, twisting the
trivial representation on `ℂ` by a nontrivial rational character produces a representation on
a nontrivial Hilbert space that fails `HasTrivialRationalSpectrum`. -/
theorem exists_not_hasTrivialRationalSpectrum (N : ℕ) [NeZero N] :
    ∃ (π : UnitaryZNRep N ℂ), ¬ π.HasTrivialRationalSpectrum := by
  obtain ⟨χ, hχrat, hχne⟩ := exists_isRational_ne_one N
  refine ⟨(UnitaryZNRep.trivial N ℂ).twist χ, fun htriv ↦ ?_⟩
  have hbot : ((UnitaryZNRep.trivial N ℂ).twist χ).charEigenspace χ = ⊥ :=
    (UnitaryZNRep.hasTrivialRationalSpectrum_iff _).mp htriv χ hχrat hχne
  have hmem : (1 : ℂ) ∈ ((UnitaryZNRep.trivial N ℂ).twist χ).charEigenspace χ :=
    (UnitaryZNRep.mem_charEigenspace_iff _ _ _).mpr fun a ↦ by simp
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero hmem

end Witnesses

end PaperLib

end
