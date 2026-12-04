module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Maximal
public import
  PaperLib.NumberTheory.GaloisRepresentations.RibetLevelLowering.UnimodularHeckePairing

/-!
# Ribet's Orthogonal Congruence Criterion, Hecke Self-Adjointness, and Newform Congruences

Building on `UnimodularHeckePairing`, this module formalizes Ribet's orthogonal congruence
criterion, prime-power discriminant exponent reduction, self-adjoint Hecke invariance, old-to-new
eigenvalue congruence transfer, Hida–Ribet maximal-ideal fusion, an explicit modulo-`5` level
lowering witness on `ℤ²`, and a sharpness counterexample proving the necessity of modulo-`I`
saturation (K. A. Ribet, *Invent. Math.* **71** (1983), 193–205; K. A. Ribet, *Invent. Math.*
**100** (1990), 431–476, §§5–6; F. Diamond and R. Taylor, *Invent. Math.* **115** (1994),
435–462, §2).

Given a unimodular paired lattice `P : UnimodularPairedLattice R L` over a commutative ring `R`,
an oldspace `U : Submodule R L`, and an ideal `I : Ideal R`, we prove:

1. **Ribet's Fundamental Orthogonal Congruence Criterion**: if `L` is finitely generated and free
   over `R`, `U` is modulo-`I` saturated (`IsModSaturated I U`), and `U` admits a modulo-`I`
   pairing-radical witness `u₀ ∈ U \ (I • U)` (`IsModPairingRadical P I U u₀`), then
   `congruenceSubmodule P U ≠ ⊤`, `congruenceQuotient P U` is `Nontrivial`, and `U` and
   `orthComp P U` are not complementary direct summands.
2. **Prime-Power Exponent Reduction and Nonzero Newspace Congruence Pairs**: over an integral
   domain `R` with nonzero `ϖ : R` and `ϖ ^ k • L ≤ U ⊔ orthComp P U`, minimal-exponent reduction
   produces `z₁ ∉ U ⊔ orthComp P U`, `u₁ ∈ U \ ((ϖ) • ⊤)`, and `w₁ ∈ orthComp P U \ ((ϖ) • ⊤)`
   with `u₁ + w₁ = ϖ • z₁`, forcing `orthComp P U ≠ ⊥` and a nonzero `ϖ`-torsion element in
   `congruenceQuotient P U`.
3. **Hecke Self-Adjointness, Quotient Algebra Descent, and Eigenvalue Transfer**: self-adjoint
   endomorphisms (`IsSelfAdjointEnd P T`) preserving `U` automatically preserve `orthComp P U`,
   descend to `congruenceEnd` and `congruenceAlgHom`, transfer modulo-`I` oldspace eigenvalues to
   an intrinsic nonzero modulo-`ϖ` eigenclass in `orthComp P U ⧸ (ϖ • orthComp P U)`, and satisfy
   `oldHeckeAnnihilator ⊔ newHeckeAnnihilator ≤ congruenceHeckeAnnihilator`, yielding a common
   maximal Hecke ideal `𝔪` in `Spec(𝕋_old) ∩ Spec(𝕋_new)`.
4. **Explicit `ℓ = 5` Witness and Saturation Sharpness on `ℤ²`**: concrete instantiation on
   `dotLattice 2 ℤ` with `l5Oldspace = span ℤ {![1, 2]}`, `l5Newspace = span ℤ {![2, -1]}`, and
   distinct characteristic-zero eigenvalues `7 ≡ 2 (mod 5)`, contrasted with the unsaturated
   submodule `l5UnsatOldspace = span ℤ {![5, 0]}` where `IsModPairingRadical` holds yet no
   modulo-`5` newspace eigenvalue congruence exists.

## Main declarations

- `IsModPairingRadical`, `pairing_mem_of_mem_congruenceSubmodule`,
  `ribet_orthogonal_congruence_witness`, `ribet_congruenceSubmodule_ne_top`,
  `ribet_nontrivial_congruenceQuotient`, `ribet_not_isCompl_orthComp`.
- `exists_step_notMem_of_pow_smul_mem`, `exists_orthogonal_congruence_pair`,
  `orthComp_ne_bot_of_pow_smul_le`, `exists_nonzero_torsion_congruenceQuotient`.
- `IsAdjointPair`, `IsSelfAdjointEnd`, `orthComp_invariant_of_isAdjointPair`,
  `orthComp_invariant_of_isSelfAdjointEnd`, `congruenceEnd`, `congruenceAlgHom`,
  `forall_apply_eq_zero_iff_forall_mem_orthComp`.
- `newspace_eigenvector_congruence_of_add_mem`, `exists_newspace_congruence_witness`,
  `exists_newspace_mod_eigenvector_of_pow_smul_le`, `oldHeckeAnnihilator`, `newHeckeAnnihilator`,
  `congruenceHeckeAnnihilator`, `sup_old_new_annihilator_le_congruence`,
  `exists_shared_maximal_hecke_ideal`.
- `diagDotEnd`, `symplecticLinEnd`, `l5Oldspace`, `l5Newspace`, `l5HeckeOp`,
  `l5_explicit_old_new_eigenvalue_congruence`, `l5_exists_intrinsic_newspace_mod_eigenvector`,
  `l5UnsatOldspace`, `unsatHeckeOp`, `not_isModSaturated_l5UnsatOldspace`,
  `no_newspace_congruence_for_l5UnsatOldspace`.

## Source correspondence

- Subsection `\label{subsec:rll-orthogonal-congruence-lattice}`:
  - Definition `\label{def:rll-ocl-pairing-radical}` and Theorem
    `\label{thm:rll-ocl-ribet-congruence-criterion}`: `IsModPairingRadical`,
    `pairing_mem_of_mem_congruenceSubmodule`, `ribet_orthogonal_congruence_witness`,
    `ribet_congruenceSubmodule_ne_top`, `ribet_nontrivial_congruenceQuotient`,
    `ribet_not_isCompl_orthComp`.
  - Theorem `\label{thm:rll-ocl-explicit-congruence-element}`:
    `exists_step_notMem_of_pow_smul_mem`, `exists_orthogonal_congruence_pair`,
    `orthComp_ne_bot_of_pow_smul_le`, `exists_nonzero_torsion_congruenceQuotient`.
  - Definition `\label{def:rll-ocl-hecke-adjoint-action}` and Proposition
    `\label{prop:rll-ocl-orthcomp-invariance}`: `IsAdjointPair`, `IsSelfAdjointEnd`,
    `congruenceEnd`, `congruenceAlgHom`, `oldHeckeAnnihilator`, `newHeckeAnnihilator`,
    `congruenceHeckeAnnihilator`, `orthComp_invariant_of_isAdjointPair`,
    `orthComp_invariant_of_isSelfAdjointEnd`, `forall_apply_eq_zero_iff_forall_mem_orthComp`,
    `ker_congruenceAlgHom_eq`.
  - Theorem `\label{thm:rll-ocl-eigenvalue-and-maximal-fusion}`:
    `newspace_eigenvector_congruence_of_add_mem`, `exists_newspace_congruence_witness`,
    `exists_newspace_mod_eigenvector_of_pow_smul_le`, `sup_old_new_annihilator_le_congruence`,
    `congruenceHeckeAnnihilator_ne_top`, `exists_shared_maximal_hecke_ideal`.
  - Proposition `\label{prop:rll-ocl-operator-producers}`: `diagDotEnd`,
    `isSelfAdjointEnd_diagDotEnd`, `symplecticLinEnd`, `isAdjointPair_symplecticLinEnd`,
    `isAdjointPair_symplecticShear_int`, `isModPairingRadical_symplecticLagSubmodule`.
  - Proposition `\label{prop:rll-ocl-five-adic-witness}`: `l5OldGen`, `l5NewGen`, `l5Oldspace`,
    `l5Newspace`, `l5HeckeOp`, `isSelfAdjointEnd_l5HeckeOp`, `isAdjointPair_l5HeckeOp`,
    `orthComp_l5Oldspace_eq_l5Newspace`, `isModSaturated_l5Oldspace`,
    `isModPairingRadical_l5Oldspace`, `orthComp_orthComp_l5Oldspace`,
    `l5_explicit_old_new_eigenvalue_congruence`, `l5_exists_intrinsic_newspace_mod_eigenvector`.
  - Theorem `\label{thm:rll-ocl-saturation-sharpness}`: `l5UnsatGen`, `l5UnsatOldspace`,
    `unsatHeckeOp`, `isSelfAdjointEnd_unsatHeckeOp`, `not_isModSaturated_l5UnsatOldspace`,
    `isModPairingRadical_l5UnsatOldspace`, `orthComp_l5UnsatOldspace_eq`,
    `no_newspace_congruence_for_l5UnsatOldspace`.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.OrthogonalCongruenceLattice

open NumberTheory.GaloisRepresentations.UnimodularHeckePairing

/-! ### Part 1: Modulo-`I` Pairing Radicals and Ribet's Orthogonal Congruence Criterion -/

section RibetCriterion

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- An element `u₀ : L` is a **modulo-`I` pairing-radical witness** on `U` if `u₀ ∈ U`,
`u₀ ∉ I • U`, and `P.pairing u₀ u ∈ I` for every `u ∈ U`. -/
def IsModPairingRadical (P : UnimodularPairedLattice R L) (I : Ideal R)
    (U : Submodule R L) (u₀ : L) : Prop :=
  u₀ ∈ U ∧ u₀ ∉ I • U ∧ ∀ u ∈ U, P.pairing u₀ u ∈ I

/-- Definitional unfolding of `IsModPairingRadical`. -/
theorem isModPairingRadical_def (P : UnimodularPairedLattice R L) (I : Ideal R)
    (U : Submodule R L) (u₀ : L) :
    IsModPairingRadical P I U u₀ = (u₀ ∈ U ∧ u₀ ∉ I • U ∧ ∀ u ∈ U, P.pairing u₀ u ∈ I) :=
  rfl

/-- Characterization of `IsModPairingRadical`. -/
@[simp]
theorem isModPairingRadical_iff (P : UnimodularPairedLattice R L) (I : Ideal R)
    (U : Submodule R L) (u₀ : L) :
    IsModPairingRadical P I U u₀ ↔ u₀ ∈ U ∧ u₀ ∉ I • U ∧ ∀ u ∈ U, P.pairing u₀ u ∈ I :=
  Iff.rfl

/-- Pairing a radical witness `u₀ ∈ U` against any element of `congruenceSubmodule P U` lands in
`I`. -/
theorem pairing_mem_of_mem_congruenceSubmodule (P : UnimodularPairedLattice R L) (I : Ideal R)
    {U : Submodule R L} {u₀ : L} (hu₀ : u₀ ∈ U) (hRad : ∀ u ∈ U, P.pairing u₀ u ∈ I)
    {z : L} (hz : z ∈ congruenceSubmodule P U) :
    P.pairing u₀ z ∈ I := by
  rcases (mem_congruenceSubmodule_iff P U z).mp hz with ⟨u, hu, w, hw, rfl⟩
  rw [mem_orthComp_iff] at hw
  rw [LinearMap.map_add, hw u₀ hu₀, add_zero]
  exact hRad u hu

/-- **Ribet's Orthogonal Congruence Witness Theorem**: if `L` is finitely generated and free over
`R`, `U` is modulo-`I` saturated, and `u₀` is a modulo-`I` pairing-radical witness on `U`, then
there exists `z₀ : L` such that `P.pairing u₀ z₀ ∉ I` and `z₀ ∉ congruenceSubmodule P U`. -/
theorem ribet_orthogonal_congruence_witness [Module.Free R L] [Module.Finite R L]
    (P : UnimodularPairedLattice R L) {I : Ideal R} {U : Submodule R L} {u₀ : L}
    (hSat : IsModSaturated I U) (hRad : IsModPairingRadical P I U u₀) :
    ∃ z₀ : L, P.pairing u₀ z₀ ∉ I ∧ z₀ ∉ congruenceSubmodule P U := by
  rcases hRad with ⟨hu₀_mem, hu₀_not, hu₀_pair⟩
  have hNotAll : ¬ ∀ z : L, P.pairing u₀ z ∈ I := fun hAll ↦
    hu₀_not (hSat u₀ hu₀_mem ((mem_ideal_smul_top_iff_forall_pairing_mem P I u₀).mpr hAll))
  push Not at hNotAll
  rcases hNotAll with ⟨z₀, hz₀⟩
  exact ⟨z₀, hz₀, fun hz₀_mem ↦
    hz₀ (pairing_mem_of_mem_congruenceSubmodule P I hu₀_mem hu₀_pair hz₀_mem)⟩

/-- **Ribet's Fundamental Orthogonal Congruence Criterion (Properness)**: under `IsModSaturated I U`
and `IsModPairingRadical P I U u₀` on a finitely generated free unimodular lattice `L`,
`congruenceSubmodule P U ≠ ⊤`. -/
theorem ribet_congruenceSubmodule_ne_top [Module.Free R L] [Module.Finite R L]
    (P : UnimodularPairedLattice R L) {I : Ideal R} {U : Submodule R L} {u₀ : L}
    (hSat : IsModSaturated I U) (hRad : IsModPairingRadical P I U u₀) :
    congruenceSubmodule P U ≠ ⊤ := by
  rcases ribet_orthogonal_congruence_witness P hSat hRad with ⟨z₀, _, hz₀_not⟩
  exact fun hTop ↦ hz₀_not (hTop ▸ Submodule.mem_top)

/-- **Ribet's Fundamental Orthogonal Congruence Criterion (Nontriviality)**: under
`IsModSaturated I U` and `IsModPairingRadical P I U u₀` on a finitely generated free unimodular
lattice `L`, the congruence quotient `congruenceQuotient P U` is `Nontrivial`. -/
theorem ribet_nontrivial_congruenceQuotient [Module.Free R L] [Module.Finite R L]
    (P : UnimodularPairedLattice R L) {I : Ideal R} {U : Submodule R L} {u₀ : L}
    (hSat : IsModSaturated I U) (hRad : IsModPairingRadical P I U u₀) :
    Nontrivial (congruenceQuotient P U) := by
  rw [← not_subsingleton_iff_nontrivial, Submodule.Quotient.subsingleton_iff]
  exact ribet_congruenceSubmodule_ne_top P hSat hRad

/-- **Failure of orthogonal direct-sum splitting**: under `IsModSaturated I U` and
`IsModPairingRadical P I U u₀`, `U` and `orthComp P U` are not complementary submodules in `L`. -/
theorem ribet_not_isCompl_orthComp [Module.Free R L] [Module.Finite R L]
    (P : UnimodularPairedLattice R L) {I : Ideal R} {U : Submodule R L} {u₀ : L}
    (hSat : IsModSaturated I U) (hRad : IsModPairingRadical P I U u₀) :
    ¬ IsCompl U (orthComp P U) := by
  intro hCompl
  exact ribet_congruenceSubmodule_ne_top P hSat hRad hCompl.sup_eq_top

end RibetCriterion

/-! ### Part 2: Prime-Power Discriminant Exponent Reduction and Nonzero Newspace Pairs -/

section ExponentReduction

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- **Prime-power exponent reduction**: for any submodule `M : Submodule R L`, scalar `ϖ : R`, and
exponent `k : ℕ`, if `z ∉ M` and `ϖ ^ k • z ∈ M`, there exists `z₁ : L` with `z₁ ∉ M` and
`ϖ • z₁ ∈ M`. -/
theorem exists_step_notMem_of_pow_smul_mem (M : Submodule R L) (ϖ : R) :
    ∀ {k : ℕ} {z : L}, z ∉ M → ϖ ^ k • z ∈ M → ∃ z₁ : L, z₁ ∉ M ∧ ϖ • z₁ ∈ M
  | 0, _, hz_not, hz_mem => by
    rw [pow_zero, one_smul] at hz_mem
    exact absurd hz_mem hz_not
  | m + 1, z, hz_not, hz_mem => by
    by_cases hstep : ϖ • z ∈ M
    · exact ⟨z, hz_not, hstep⟩
    · have hpow : ϖ ^ m • (ϖ • z) ∈ M := by
        rwa [pow_succ, mul_smul] at hz_mem
      exact exists_step_notMem_of_pow_smul_mem M ϖ hstep hpow

/-- **Extraction of a nonzero old-new congruence pair**: over an integral domain `R` with nonzero
`ϖ : R`, if `U` is modulo-`(ϖ)` saturated, admits a modulo-`(ϖ)` pairing-radical witness `u₀`, and
`ϖ ^ k • L ≤ U ⊔ orthComp P U`, there exist `z₁ ∉ U ⊔ orthComp P U`, `u₁ ∈ U`, and
`w₁ ∈ orthComp P U` satisfying `u₁ + w₁ = ϖ • z₁`, `u₁ ∉ (ϖ) • ⊤`, and `w₁ ∉ (ϖ) • ⊤`. -/
theorem exists_orthogonal_congruence_pair [IsDomain R] [Module.Free R L] [Module.Finite R L]
    (P : UnimodularPairedLattice R L) {U : Submodule R L} {u₀ : L} {ϖ : R} (hϖ : ϖ ≠ 0)
    (hSat : IsModSaturated (Ideal.span ({ϖ} : Set R)) U)
    (hRad : IsModPairingRadical P (Ideal.span ({ϖ} : Set R)) U u₀)
    {k : ℕ} (hPow : ∀ z : L, ϖ ^ k • z ∈ congruenceSubmodule P U) :
    ∃ z₁ u₁ w₁ : L,
      z₁ ∉ congruenceSubmodule P U ∧
      u₁ ∈ U ∧
      w₁ ∈ orthComp P U ∧
      u₁ + w₁ = ϖ • z₁ ∧
      u₁ ∉ Ideal.span ({ϖ} : Set R) • (⊤ : Submodule R L) ∧
      w₁ ∉ Ideal.span ({ϖ} : Set R) • (⊤ : Submodule R L) := by
  rcases ribet_orthogonal_congruence_witness P hSat hRad with ⟨z₀, _, hz₀_not⟩
  rcases exists_step_notMem_of_pow_smul_mem (congruenceSubmodule P U) ϖ hz₀_not (hPow z₀) with
    ⟨z₁, hz₁_not, hz₁_mem⟩
  rcases (mem_congruenceSubmodule_iff P U (ϖ • z₁)).mp hz₁_mem with ⟨u₁, hu₁, w₁, hw₁, huw⟩
  have hu₁_not : u₁ ∉ Ideal.span ({ϖ} : Set R) • (⊤ : Submodule R L) := by
    intro hu₁_smul
    rcases (mem_span_singleton_smul_iff ϖ U u₁).mp (hSat u₁ hu₁ hu₁_smul) with ⟨u', hu', rfl⟩
    have hw₁_eq : w₁ = ϖ • (z₁ - u') := by
      rw [smul_sub]
      exact eq_sub_of_add_eq' huw
    have hz₁_sub_orth : z₁ - u' ∈ orthComp P U := by
      rw [mem_orthComp_iff]
      intro u hu
      have hw₁_orth := (mem_orthComp_iff P U w₁).mp hw₁ u hu
      have hmul : ϖ * P.pairing u (z₁ - u') = 0 := by
        rw [← smul_eq_mul, ← map_smul, ← hw₁_eq]
        exact hw₁_orth
      exact (mul_eq_zero.mp hmul).resolve_left hϖ
    exact hz₁_not ((mem_congruenceSubmodule_iff P U z₁).mpr
      ⟨u', hu', z₁ - u', hz₁_sub_orth, add_sub_cancel u' z₁⟩)
  have hw₁_not : w₁ ∉ Ideal.span ({ϖ} : Set R) • (⊤ : Submodule R L) := by
    intro hw₁_smul
    rcases (mem_span_singleton_smul_iff ϖ ⊤ w₁).mp hw₁_smul with ⟨v, _, rfl⟩
    have hu₁_eq : u₁ = ϖ • (z₁ - v) := by
      rw [smul_sub]
      exact eq_sub_of_add_eq huw
    exact hu₁_not
      ((mem_span_singleton_smul_iff ϖ ⊤ u₁).mpr ⟨z₁ - v, Submodule.mem_top, hu₁_eq.symm⟩)
  exact ⟨z₁, u₁, w₁, hz₁_not, hu₁, hw₁, huw, hu₁_not, hw₁_not⟩

/-- **Nonvanishing of the orthogonal newspace `orthComp P U`**: under the hypotheses of
`exists_orthogonal_congruence_pair`, `orthComp P U ≠ ⊥`. -/
theorem orthComp_ne_bot_of_pow_smul_le [IsDomain R] [Module.Free R L] [Module.Finite R L]
    (P : UnimodularPairedLattice R L) {U : Submodule R L} {u₀ : L} {ϖ : R} (hϖ : ϖ ≠ 0)
    (hSat : IsModSaturated (Ideal.span ({ϖ} : Set R)) U)
    (hRad : IsModPairingRadical P (Ideal.span ({ϖ} : Set R)) U u₀)
    {k : ℕ} (hPow : ∀ z : L, ϖ ^ k • z ∈ congruenceSubmodule P U) :
    orthComp P U ≠ ⊥ := by
  rcases exists_orthogonal_congruence_pair P hϖ hSat hRad hPow with
    ⟨_, _, w₁, _, _, hw₁, _, _, hw₁_not⟩
  intro hBot
  rw [hBot, Submodule.mem_bot] at hw₁
  exact hw₁_not (hw₁ ▸ Submodule.zero_mem _)

/-- **Existence of a nonzero `ϖ`-torsion congruence class**: under the hypotheses of
`exists_orthogonal_congruence_pair`, `congruenceQuotient P U` contains an element `q ≠ 0` with
`ϖ • q = 0`. -/
theorem exists_nonzero_torsion_congruenceQuotient [IsDomain R]
    [Module.Free R L] [Module.Finite R L]
    (P : UnimodularPairedLattice R L) {U : Submodule R L} {u₀ : L} {ϖ : R} (hϖ : ϖ ≠ 0)
    (hSat : IsModSaturated (Ideal.span ({ϖ} : Set R)) U)
    (hRad : IsModPairingRadical P (Ideal.span ({ϖ} : Set R)) U u₀)
    {k : ℕ} (hPow : ∀ z : L, ϖ ^ k • z ∈ congruenceSubmodule P U) :
    ∃ q : congruenceQuotient P U, q ≠ 0 ∧ ϖ • q = 0 := by
  rcases exists_orthogonal_congruence_pair P hϖ hSat hRad hPow with
    ⟨z₁, u₁, w₁, hz₁_not, hu₁, hw₁, huw, _, _⟩
  refine ⟨Submodule.Quotient.mk z₁, ?_, ?_⟩
  · intro hq0
    rw [Submodule.Quotient.mk_eq_zero] at hq0
    exact hz₁_not hq0
  · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_congruenceSubmodule_iff]
    exact ⟨u₁, hu₁, w₁, hw₁, huw⟩

end ExponentReduction

/-! ### Part 3: Hecke Adjointness, Orthogonal Invariance, and Congruence Algebra Descent -/

section HeckeAdjointAndDescent

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Two `R`-linear endomorphisms `S, T : Module.End R L` form an **adjoint pair** with respect to
`P` if `P.pairing (S x) y = P.pairing x (T y)` for all `x, y : L`. -/
def IsAdjointPair (P : UnimodularPairedLattice R L) (S T : Module.End R L) : Prop :=
  ∀ x y : L, P.pairing (S x) y = P.pairing x (T y)

/-- Definitional unfolding of `IsAdjointPair`. -/
theorem isAdjointPair_def (P : UnimodularPairedLattice R L) (S T : Module.End R L) :
    IsAdjointPair P S T = (∀ x y : L, P.pairing (S x) y = P.pairing x (T y)) :=
  rfl

/-- Characterization of `IsAdjointPair`. -/
@[simp]
theorem isAdjointPair_iff (P : UnimodularPairedLattice R L) (S T : Module.End R L) :
    IsAdjointPair P S T ↔ ∀ x y : L, P.pairing (S x) y = P.pairing x (T y) :=
  Iff.rfl

/-- An endomorphism `T : Module.End R L` is **self-adjoint** with respect to `P` if
`P.pairing (T x) y = P.pairing x (T y)` for all `x, y : L`. -/
def IsSelfAdjointEnd (P : UnimodularPairedLattice R L) (T : Module.End R L) : Prop :=
  ∀ x y : L, P.pairing (T x) y = P.pairing x (T y)

/-- Definitional unfolding of `IsSelfAdjointEnd`. -/
theorem isSelfAdjointEnd_def (P : UnimodularPairedLattice R L) (T : Module.End R L) :
    IsSelfAdjointEnd P T = (∀ x y : L, P.pairing (T x) y = P.pairing x (T y)) :=
  rfl

/-- Characterization of `IsSelfAdjointEnd`. -/
@[simp]
theorem isSelfAdjointEnd_iff (P : UnimodularPairedLattice R L) (T : Module.End R L) :
    IsSelfAdjointEnd P T ↔ ∀ x y : L, P.pairing (T x) y = P.pairing x (T y) :=
  Iff.rfl

/-- Every self-adjoint endomorphism forms an adjoint pair with itself. -/
theorem IsSelfAdjointEnd.isAdjointPair {P : UnimodularPairedLattice R L} {T : Module.End R L}
    (hT : IsSelfAdjointEnd P T) : IsAdjointPair P T T :=
  hT

/-- Scalar multiples of the identity are self-adjoint on any unimodular paired lattice. -/
theorem isSelfAdjointEnd_smul_id (P : UnimodularPairedLattice R L) (r : R) :
    IsSelfAdjointEnd P (r • LinearMap.id) := by
  intro x y
  simp [map_smul, smul_eq_mul]

/-- Sums of self-adjoint endomorphisms are self-adjoint. -/
theorem IsSelfAdjointEnd.add {P : UnimodularPairedLattice R L} {S T : Module.End R L}
    (hS : IsSelfAdjointEnd P S) (hT : IsSelfAdjointEnd P T) :
    IsSelfAdjointEnd P (S + T) := by
  intro x y
  simp [hS x y, hT x y]

/-- If `(S, T)` is an adjoint pair and `U` is `S`-invariant, then `orthComp P U` is
`T`-invariant. -/
theorem orthComp_invariant_of_isAdjointPair (P : UnimodularPairedLattice R L)
    {S T : Module.End R L} (hAdj : IsAdjointPair P S T) {U : Submodule R L}
    (hU : ∀ u ∈ U, S u ∈ U) :
    ∀ w ∈ orthComp P U, T w ∈ orthComp P U := by
  intro w hw
  rw [mem_orthComp_iff] at hw ⊢
  intro u hu
  rw [← hAdj u w]
  exact hw (S u) (hU u hu)

/-- If `T` is `P`-self-adjoint and `U` is `T`-invariant, then `orthComp P U` is automatically
`T`-invariant. -/
theorem orthComp_invariant_of_isSelfAdjointEnd (P : UnimodularPairedLattice R L)
    {T : Module.End R L} (hSelf : IsSelfAdjointEnd P T) {U : Submodule R L}
    (hU : ∀ u ∈ U, T u ∈ U) :
    ∀ w ∈ orthComp P U, T w ∈ orthComp P U :=
  orthComp_invariant_of_isAdjointPair P hSelf.isAdjointPair hU

/-- Invariance of `congruenceSubmodule P U` under an endomorphism preserving `U` and
`orthComp P U`. -/
theorem congruenceSubmodule_invariant (P : UnimodularPairedLattice R L) (U : Submodule R L)
    (T : Module.End R L) (hU : ∀ u ∈ U, T u ∈ U)
    (hW : ∀ w ∈ orthComp P U, T w ∈ orthComp P U) :
    congruenceSubmodule P U ≤ Submodule.comap T (congruenceSubmodule P U) := by
  intro z hz
  rcases (mem_congruenceSubmodule_iff P U z).mp hz with ⟨u, hu, w, hw, rfl⟩
  exact (mem_congruenceSubmodule_iff P U (T (u + w))).mpr ⟨T u, hU u hu, T w, hW w hw,
    (map_add T u w).symm⟩

/-- Induced `R`-linear endomorphism on `congruenceQuotient P U` descended from any `T` preserving
`U` and `orthComp P U`. -/
def congruenceEnd (P : UnimodularPairedLattice R L) (U : Submodule R L) (T : Module.End R L)
    (hU : ∀ u ∈ U, T u ∈ U) (hW : ∀ w ∈ orthComp P U, T w ∈ orthComp P U) :
    Module.End R (congruenceQuotient P U) :=
  Submodule.mapQ (congruenceSubmodule P U) (congruenceSubmodule P U) T
    (congruenceSubmodule_invariant P U T hU hW)

/-- Action of `congruenceEnd` on quotient classes. -/
@[simp]
theorem congruenceEnd_mk (P : UnimodularPairedLattice R L) (U : Submodule R L)
    (T : Module.End R L) (hU : ∀ u ∈ U, T u ∈ U)
    (hW : ∀ w ∈ orthComp P U, T w ∈ orthComp P U) (z : L) :
    congruenceEnd P U T hU hW (Submodule.Quotient.mk z) = Submodule.Quotient.mk (T z) :=
  rfl

/-- Canonical `R`-algebra homomorphism `𝕋 →ₐ[R] Module.End R (congruenceQuotient P U)` induced by
a self-adjoint Hecke algebra representation preserving `U`. -/
def congruenceAlgHom {𝕋 : Type*} [CommRing 𝕋] [Algebra R 𝕋]
    (P : UnimodularPairedLattice R L) (U : Submodule R L) (ρ : 𝕋 →ₐ[R] Module.End R L)
    (hSelf : ∀ t : 𝕋, IsSelfAdjointEnd P (ρ t))
    (hInvU : ∀ t : 𝕋, ∀ u ∈ U, ρ t u ∈ U) :
    𝕋 →ₐ[R] Module.End R (congruenceQuotient P U) where
  toFun t := congruenceEnd P U (ρ t) (hInvU t)
    (orthComp_invariant_of_isSelfAdjointEnd P (hSelf t) (hInvU t))
  map_one' := by
    refine LinearMap.ext fun q ↦ ?_
    induction q using Quotient.inductionOn' with
    | h z =>
      change congruenceEnd P U (ρ 1) _ _ (Submodule.Quotient.mk z) = Submodule.Quotient.mk z
      rw [congruenceEnd_mk, map_one, one_apply_eq_self]
  map_mul' s t := by
    refine LinearMap.ext fun q ↦ ?_
    induction q using Quotient.inductionOn' with
    | h z =>
      change Submodule.Quotient.mk (ρ (s * t) z) = Submodule.Quotient.mk (ρ s (ρ t z))
      rw [map_mul, mul_apply_eq_comp]
  map_zero' := by
    refine LinearMap.ext fun q ↦ ?_
    induction q using Quotient.inductionOn' with
    | h z =>
      change congruenceEnd P U (ρ 0) _ _ (Submodule.Quotient.mk z) = 0
      rw [congruenceEnd_mk, map_zero, LinearMap.zero_apply, Submodule.Quotient.mk_zero]
  map_add' s t := by
    refine LinearMap.ext fun q ↦ ?_
    induction q using Quotient.inductionOn' with
    | h z =>
      change congruenceEnd P U (ρ (s + t)) _ _ (Submodule.Quotient.mk z) =
        congruenceEnd P U (ρ s) _ _ (Submodule.Quotient.mk z) +
          congruenceEnd P U (ρ t) _ _ (Submodule.Quotient.mk z)
      rw [congruenceEnd_mk, congruenceEnd_mk, congruenceEnd_mk, map_add, LinearMap.add_apply,
        Submodule.Quotient.mk_add]
  commutes' r := by
    refine LinearMap.ext fun q ↦ ?_
    induction q using Quotient.inductionOn' with
    | h z =>
      change congruenceEnd P U (ρ (algebraMap R 𝕋 r)) _ _ (Submodule.Quotient.mk z) =
        (algebraMap R (Module.End R (congruenceQuotient P U)) r) (Submodule.Quotient.mk z)
      rw [congruenceEnd_mk, AlgHom.commutes, Module.algebraMap_end_apply,
        Module.algebraMap_end_apply, Submodule.Quotient.mk_smul]

/-- Action of `congruenceAlgHom` on a quotient class `Submodule.Quotient.mk z`. -/
@[simp]
theorem congruenceAlgHom_mk {𝕋 : Type*} [CommRing 𝕋] [Algebra R 𝕋]
    (P : UnimodularPairedLattice R L) (U : Submodule R L) (ρ : 𝕋 →ₐ[R] Module.End R L)
    (hSelf : ∀ t : 𝕋, IsSelfAdjointEnd P (ρ t))
    (hInvU : ∀ t : 𝕋, ∀ u ∈ U, ρ t u ∈ U) (t : 𝕋) (z : L) :
    congruenceAlgHom P U ρ hSelf hInvU t (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (ρ t z) :=
  rfl

/-- **Exact self-adjoint annihilator duality**: for any `P`-self-adjoint `T : Module.End R L`, `T`
vanishes identically on `U` if and only if `T` maps all of `L` into `orthComp P U`. -/
theorem forall_apply_eq_zero_iff_forall_mem_orthComp (P : UnimodularPairedLattice R L)
    (U : Submodule R L) {T : Module.End R L} (hSelf : IsSelfAdjointEnd P T) :
    (∀ u ∈ U, T u = 0) ↔ (∀ z : L, T z ∈ orthComp P U) := by
  constructor
  · intro hZero z
    rw [mem_orthComp_iff]
    intro u hu
    rw [← hSelf u z, hZero u hu, map_zero, LinearMap.zero_apply]
  · intro hOrth u hu
    apply eq_zero_of_forall_pairing_right_eq_zero P
    intro z
    rw [hSelf u z]
    exact (mem_orthComp_iff P U (T z)).mp (hOrth z) u hu

end HeckeAdjointAndDescent

/-! ### Part 4: Old-to-New Hecke Eigenvalue Transfer and Shared Maximal Hecke Ideals -/

section EigenvalueTransferAndFusion

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Every `R`-linear endomorphism maps `I • ⊤` into `I • ⊤`. -/
theorem end_apply_mem_ideal_smul_top (I : Ideal R) (T : Module.End R L) {z : L}
    (hz : z ∈ I • (⊤ : Submodule R L)) : T z ∈ I • (⊤ : Submodule R L) := by
  refine Submodule.smul_induction_on hz ?_ (fun v₁ v₂ hv₁ hv₂ ↦ by
    rw [map_add]
    exact Submodule.add_mem _ hv₁ hv₂)
  intro r hr v _
  rw [map_smul]
  exact Submodule.smul_mem_smul hr Submodule.mem_top

/-- **Element-level old-to-new eigenvector congruence transfer**: if `u₁ + w₁ ∈ I • ⊤` with
`w₁ ∈ orthComp P U` and `w₁ ∉ I • ⊤`, then any family of modulo-`I` eigenvalue relations on `u₁`
transfers identically to `w₁`. -/
theorem newspace_eigenvector_congruence_of_add_mem (P : UnimodularPairedLattice R L)
    {I : Ideal R} {U : Submodule R L} {u₁ w₁ : L}
    (hw₁ : w₁ ∈ orthComp P U) (hadd : u₁ + w₁ ∈ I • (⊤ : Submodule R L))
    (hw₁_not : w₁ ∉ I • (⊤ : Submodule R L))
    {α : Type*} (T : α → Module.End R L) (a : α → R)
    (heig : ∀ i : α, T i u₁ - a i • u₁ ∈ I • (⊤ : Submodule R L)) :
    w₁ ∈ orthComp P U ∧ w₁ ∉ I • orthComp P U ∧
      ∀ i : α, T i w₁ - a i • w₁ ∈ I • (⊤ : Submodule R L) := by
  have hle : I • orthComp P U ≤ I • (⊤ : Submodule R L) :=
    Submodule.smul_le.mpr fun _ hr _ _ ↦ Submodule.smul_mem_smul hr Submodule.mem_top
  refine ⟨hw₁, fun hw₁_sub ↦ hw₁_not (hle hw₁_sub), ?_⟩
  intro i
  have hsum : (T i u₁ - a i • u₁) + (T i w₁ - a i • w₁) ∈ I • (⊤ : Submodule R L) := by
    have hrew : (T i u₁ - a i • u₁) + (T i w₁ - a i • w₁) =
        T i (u₁ + w₁) - a i • (u₁ + w₁) := by
      rw [map_add, smul_add]
      abel
    rw [hrew]
    exact Submodule.sub_mem _ (end_apply_mem_ideal_smul_top I (T i) hadd)
      (Submodule.smul_mem _ (a i) hadd)
  have hdiff := Submodule.sub_mem _ hsum (heig i)
  rwa [add_sub_cancel_left] at hdiff

/-- **General Hecke congruence witness bridge**: if `u₁ ∈ U` and `w₁ ∈ orthComp P U` satisfy
`u₁ + w₁ ∈ I • ⊤` and `w₁ ∉ I • ⊤`, and `U` carries modulo-`I` eigenvalues `a i` for `(T i)`,
there exists `w ∈ orthComp P U` outside `I • orthComp P U` sharing the modulo-`I` eigenvalues
`a i`. -/
theorem exists_newspace_congruence_witness (P : UnimodularPairedLattice R L)
    {I : Ideal R} {U : Submodule R L} {u₁ w₁ : L}
    (hu₁ : u₁ ∈ U) (hw₁ : w₁ ∈ orthComp P U)
    (hadd : u₁ + w₁ ∈ I • (⊤ : Submodule R L))
    (hw₁_not : w₁ ∉ I • (⊤ : Submodule R L))
    {α : Type*} (T : α → Module.End R L) (a : α → R)
    (heigU : ∀ i : α, ∀ u ∈ U, T i u - a i • u ∈ I • (⊤ : Submodule R L)) :
    ∃ w ∈ orthComp P U, w ∉ I • orthComp P U ∧
      ∀ i : α, T i w - a i • w ∈ I • (⊤ : Submodule R L) := by
  have hbridge := newspace_eigenvector_congruence_of_add_mem P hw₁ hadd hw₁_not T a
    (fun i ↦ heigU i u₁ hu₁)
  exact ⟨w₁, hbridge.1, hbridge.2.1, hbridge.2.2⟩

/-- **Intrinsic newspace modulo-`ϖ` eigenclass theorem**: over an integral domain `R` with `ϖ ≠ 0`,
combining `IsModSaturated`, `IsModPairingRadical`, `ϖ ^ k • L ≤ U ⊔ orthComp P U`, and
self-adjointness of `T i` produces `w₁ ∈ orthComp P U \ ((ϖ) • orthComp P U)` satisfying the
intrinsic newspace congruence `T i w₁ - a i • w₁ ∈ (ϖ) • orthComp P U` for all `i`. -/
theorem exists_newspace_mod_eigenvector_of_pow_smul_le [IsDomain R]
    [Module.Free R L] [Module.Finite R L]
    (P : UnimodularPairedLattice R L) {U : Submodule R L} {u₀ : L} {ϖ : R} (hϖ : ϖ ≠ 0)
    (hSat : IsModSaturated (Ideal.span ({ϖ} : Set R)) U)
    (hRad : IsModPairingRadical P (Ideal.span ({ϖ} : Set R)) U u₀)
    {k : ℕ} (hPow : ∀ z : L, ϖ ^ k • z ∈ congruenceSubmodule P U)
    {α : Type*} (T : α → Module.End R L) (a : α → R)
    (hSelf : ∀ i : α, IsSelfAdjointEnd P (T i))
    (hInvU : ∀ i : α, ∀ u ∈ U, T i u ∈ U)
    (heigU : ∀ i : α, ∀ u ∈ U,
      T i u - a i • u ∈ Ideal.span ({ϖ} : Set R) • (⊤ : Submodule R L)) :
    ∃ w₁ ∈ orthComp P U,
      w₁ ∉ Ideal.span ({ϖ} : Set R) • orthComp P U ∧
      ∀ i : α, T i w₁ - a i • w₁ ∈ Ideal.span ({ϖ} : Set R) • orthComp P U := by
  rcases exists_orthogonal_congruence_pair P hϖ hSat hRad hPow with
    ⟨z₁, u₁, w₁, _, hu₁, hw₁, huw, _, hw₁_not⟩
  have hadd : u₁ + w₁ ∈ Ideal.span ({ϖ} : Set R) • (⊤ : Submodule R L) :=
    (mem_span_singleton_smul_iff ϖ ⊤ (u₁ + w₁)).mpr ⟨z₁, Submodule.mem_top, huw.symm⟩
  have hbridge := newspace_eigenvector_congruence_of_add_mem P hw₁ hadd hw₁_not T a
    (fun i ↦ heigU i u₁ hu₁)
  have hSatW := isModSaturated_orthComp_span_singleton P U hϖ
  refine ⟨w₁, hw₁, hbridge.2.1, fun i ↦ ?_⟩
  have hInvW := orthComp_invariant_of_isSelfAdjointEnd P (hSelf i) (hInvU i)
  exact hSatW _ (Submodule.sub_mem _ (hInvW w₁ hw₁) (Submodule.smul_mem _ (a i) hw₁))
    (hbridge.2.2 i)

/-- **Oldspace Hecke annihilator ideal** `{ t : 𝕋 | ∀ u ∈ U, ρ t u = 0 }` for a commutative Hecke
`R`-algebra action `ρ : 𝕋 →ₐ[R] Module.End R L`. -/
def oldHeckeAnnihilator {𝕋 : Type*} [CommRing 𝕋] [Algebra R 𝕋]
    (U : Submodule R L) (ρ : 𝕋 →ₐ[R] Module.End R L) : Ideal 𝕋 where
  carrier := { t : 𝕋 | ∀ u ∈ U, ρ t u = 0 }
  add_mem' := by
    intro s t hs ht u hu
    rw [map_add, LinearMap.add_apply, hs u hu, ht u hu, add_zero]
  zero_mem' := by
    intro u _
    rw [map_zero, LinearMap.zero_apply]
  smul_mem' := by
    intro c t ht u hu
    rw [smul_eq_mul, map_mul, mul_apply_eq_comp, ht u hu, map_zero]

/-- Membership characterization for `oldHeckeAnnihilator`. -/
@[scoped simp]
theorem mem_oldHeckeAnnihilator_iff {𝕋 : Type*} [CommRing 𝕋] [Algebra R 𝕋]
    (U : Submodule R L) (ρ : 𝕋 →ₐ[R] Module.End R L) (t : 𝕋) :
    t ∈ oldHeckeAnnihilator U ρ ↔ ∀ u ∈ U, ρ t u = 0 :=
  Iff.rfl

/-- **Newspace Hecke annihilator ideal** `{ t : 𝕋 | ∀ w ∈ orthComp P U, ρ t w = 0 }`. -/
def newHeckeAnnihilator {𝕋 : Type*} [CommRing 𝕋] [Algebra R 𝕋]
    (P : UnimodularPairedLattice R L) (U : Submodule R L) (ρ : 𝕋 →ₐ[R] Module.End R L) :
    Ideal 𝕋 :=
  oldHeckeAnnihilator (orthComp P U) ρ

/-- Membership characterization for `newHeckeAnnihilator`. -/
@[scoped simp]
theorem mem_newHeckeAnnihilator_iff {𝕋 : Type*} [CommRing 𝕋] [Algebra R 𝕋]
    (P : UnimodularPairedLattice R L) (U : Submodule R L) (ρ : 𝕋 →ₐ[R] Module.End R L) (t : 𝕋) :
    t ∈ newHeckeAnnihilator P U ρ ↔ ∀ w ∈ orthComp P U, ρ t w = 0 :=
  Iff.rfl

/-- **Congruence-module Hecke annihilator ideal**
`{ t : 𝕋 | ∀ z : L, ρ t z ∈ congruenceSubmodule P U }`. -/
def congruenceHeckeAnnihilator {𝕋 : Type*} [CommRing 𝕋] [Algebra R 𝕋]
    (P : UnimodularPairedLattice R L) (U : Submodule R L) (ρ : 𝕋 →ₐ[R] Module.End R L) :
    Ideal 𝕋 where
  carrier := { t : 𝕋 | ∀ z : L, ρ t z ∈ congruenceSubmodule P U }
  add_mem' := by
    intro s t hs ht z
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (hs z) (ht z)
  zero_mem' := by
    intro z
    rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  smul_mem' := by
    intro c t ht z
    rw [smul_eq_mul, mul_comm, map_mul, mul_apply_eq_comp]
    exact ht (ρ c z)

/-- Membership characterization for `congruenceHeckeAnnihilator`. -/
@[scoped simp]
theorem mem_congruenceHeckeAnnihilator_iff {𝕋 : Type*} [CommRing 𝕋] [Algebra R 𝕋]
    (P : UnimodularPairedLattice R L) (U : Submodule R L) (ρ : 𝕋 →ₐ[R] Module.End R L) (t : 𝕋) :
    t ∈ congruenceHeckeAnnihilator P U ρ ↔ ∀ z : L, ρ t z ∈ congruenceSubmodule P U :=
  Iff.rfl

/-- The kernel of `congruenceAlgHom P U ρ hSelf hInvU` equals `congruenceHeckeAnnihilator P U ρ`. -/
theorem ker_congruenceAlgHom_eq {𝕋 : Type*} [CommRing 𝕋] [Algebra R 𝕋]
    (P : UnimodularPairedLattice R L) (U : Submodule R L) (ρ : 𝕋 →ₐ[R] Module.End R L)
    (hSelf : ∀ t : 𝕋, IsSelfAdjointEnd P (ρ t))
    (hInvU : ∀ t : 𝕋, ∀ u ∈ U, ρ t u ∈ U) :
    RingHom.ker (congruenceAlgHom P U ρ hSelf hInvU).toRingHom =
      congruenceHeckeAnnihilator P U ρ := by
  ext t
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mem_congruenceHeckeAnnihilator_iff,
    LinearMap.ext_iff]
  constructor
  · intro h z
    have hz := h (Submodule.Quotient.mk z)
    rwa [congruenceAlgHom_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hz
  · intro hz q
    induction q using Quotient.inductionOn' with
    | h z =>
      change congruenceAlgHom P U ρ hSelf hInvU t (Submodule.Quotient.mk z) = 0
      rw [congruenceAlgHom_mk, Submodule.Quotient.mk_eq_zero]
      exact hz z

/-- **Hida–Ribet fusion ideal containment**: if `ρ` acts by `P`-self-adjoint endomorphisms and
`orthComp P (orthComp P U) = U`, then both `oldHeckeAnnihilator U ρ` and
`newHeckeAnnihilator P U ρ` lie inside `congruenceHeckeAnnihilator P U ρ`. -/
theorem sup_old_new_annihilator_le_congruence {𝕋 : Type*} [CommRing 𝕋] [Algebra R 𝕋]
    (P : UnimodularPairedLattice R L) (U : Submodule R L) (ρ : 𝕋 →ₐ[R] Module.End R L)
    (hSelf : ∀ t : 𝕋, IsSelfAdjointEnd P (ρ t))
    (hClosed : orthComp P (orthComp P U) = U) :
    oldHeckeAnnihilator U ρ ⊔ newHeckeAnnihilator P U ρ ≤
      congruenceHeckeAnnihilator P U ρ := by
  rw [sup_le_iff]
  constructor
  · intro t ht z
    rw [mem_oldHeckeAnnihilator_iff] at ht
    have hzW := (forall_apply_eq_zero_iff_forall_mem_orthComp P U (hSelf t)).mp ht z
    exact Submodule.mem_sup_right hzW
  · intro t ht z
    rw [mem_newHeckeAnnihilator_iff] at ht
    have hzWW := (forall_apply_eq_zero_iff_forall_mem_orthComp P (orthComp P U) (hSelf t)).mp ht z
    rw [hClosed] at hzWW
    exact Submodule.mem_sup_left hzWW

/-- Properness of `congruenceHeckeAnnihilator P U ρ` whenever `congruenceQuotient P U` is
nontrivial. -/
theorem congruenceHeckeAnnihilator_ne_top {𝕋 : Type*} [CommRing 𝕋] [Algebra R 𝕋]
    (P : UnimodularPairedLattice R L) (U : Submodule R L) (ρ : 𝕋 →ₐ[R] Module.End R L)
    [Nontrivial (congruenceQuotient P U)] :
    congruenceHeckeAnnihilator P U ρ ≠ ⊤ := by
  intro hTop
  have hOne : (1 : 𝕋) ∈ congruenceHeckeAnnihilator P U ρ := hTop ▸ Submodule.mem_top
  rw [mem_congruenceHeckeAnnihilator_iff] at hOne
  have hSub : congruenceSubmodule P U = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz := hOne z
    rwa [map_one, one_apply_eq_self] at hz
  have hSubsing : Subsingleton (congruenceQuotient P U) :=
    Submodule.Quotient.subsingleton_iff.mpr hSub
  exact false_of_nontrivial_of_subsingleton (congruenceQuotient P U)

/-- **Existence of a shared maximal Hecke ideal (`Spec(𝕋_old) ∩ Spec(𝕋_new)`)**: under
`IsModSaturated I U`, `IsModPairingRadical P I U u₀`, `orthComp P (orthComp P U) = U`, and a
self-adjoint commutative Hecke `R`-algebra action `ρ`, there exists a maximal ideal `𝔪 : Ideal 𝕋`
containing `congruenceHeckeAnnihilator P U ρ`, `oldHeckeAnnihilator U ρ`, and
`newHeckeAnnihilator P U ρ`. -/
theorem exists_shared_maximal_hecke_ideal [Module.Free R L] [Module.Finite R L]
    {𝕋 : Type*} [CommRing 𝕋] [Algebra R 𝕋]
    (P : UnimodularPairedLattice R L) {I : Ideal R} {U : Submodule R L} {u₀ : L}
    (hSat : IsModSaturated I U) (hRad : IsModPairingRadical P I U u₀)
    (ρ : 𝕋 →ₐ[R] Module.End R L) (hSelf : ∀ t : 𝕋, IsSelfAdjointEnd P (ρ t))
    (hClosed : orthComp P (orthComp P U) = U) :
    ∃ 𝔪 : Ideal 𝕋, 𝔪.IsMaximal ∧
      congruenceHeckeAnnihilator P U ρ ≤ 𝔪 ∧
      oldHeckeAnnihilator U ρ ≤ 𝔪 ∧
      newHeckeAnnihilator P U ρ ≤ 𝔪 := by
  have hNontriv : Nontrivial (congruenceQuotient P U) :=
    ribet_nontrivial_congruenceQuotient P hSat hRad
  have hNeTop : congruenceHeckeAnnihilator P U ρ ≠ ⊤ :=
    @congruenceHeckeAnnihilator_ne_top R L _ _ _ 𝕋 _ _ P U ρ hNontriv
  rcases Ideal.exists_le_maximal (congruenceHeckeAnnihilator P U ρ) hNeTop with ⟨𝔪, hMax, hLe⟩
  have hSup := sup_old_new_annihilator_le_congruence P U ρ hSelf hClosed
  exact ⟨𝔪, hMax, hLe, le_trans le_sup_left (le_trans hSup hLe),
    le_trans le_sup_right (le_trans hSup hLe)⟩

end EigenvalueTransferAndFusion

/-! ### Part 5: Canonical Operator Families (`diagDotEnd`, `symplecticLinEnd`) and Producers -/

/-- Diagonal linear endomorphism `v ↦ (i ↦ c i * v i)` on `Fin n → R`. -/
def diagDotEnd {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R) : Module.End R (Fin n → R) where
  toFun v i := c i * v i
  map_add' v w := by
    ext i
    simp [mul_add]
  map_smul' r v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Evaluation of `diagDotEnd c` at coordinate `i`. -/
@[simp]
theorem diagDotEnd_apply {n : ℕ} {R : Type*} [CommRing R] (c v : Fin n → R) (i : Fin n) :
    diagDotEnd c v i = c i * v i :=
  rfl

/-- Every diagonal endomorphism `diagDotEnd c` is self-adjoint on `dotLattice n R`. -/
theorem isSelfAdjointEnd_diagDotEnd {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R) :
    IsSelfAdjointEnd (dotLattice n R) (diagDotEnd c) := by
  intro x y
  simp only [dotLattice_pairing_apply, diagDotEnd_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `2 × 2` linear endomorphism `(x, y) ↦ (a * x + b * y, c * x + d * y)` on `R × R`. -/
def symplecticLinEnd {R : Type*} [CommRing R] (a b c d : R) : Module.End R (R × R) where
  toFun v := (a * v.1 + b * v.2, c * v.1 + d * v.2)
  map_add' v w := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add]
      ring
    · simp only [Prod.fst_add, Prod.snd_add]
      ring
  map_smul' r v := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
      ring

/-- Every `2 × 2` linear endomorphism on `symplecticPlane R` forms an adjoint pair with its
adjugate transpose `(d, -b, -c, a)`. -/
theorem isAdjointPair_symplecticLinEnd {R : Type*} [CommRing R] (a b c d : R) :
    IsAdjointPair (symplecticPlane R) (symplecticLinEnd a b c d)
      (symplecticLinEnd d (-b) (-c) a) := by
  intro x y
  simp only [symplecticPlane_pairing_apply, symplecticLinEnd, LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- Concrete producer 1 for `IsAdjointPair`: non-self-adjoint shear and its symplectic adjoint on
`symplecticPlane ℤ`. -/
theorem isAdjointPair_symplecticShear_int :
    IsAdjointPair (symplecticPlane ℤ) (symplecticLinEnd 1 1 0 1)
      (symplecticLinEnd 1 (-1) 0 1) :=
  isAdjointPair_symplecticLinEnd 1 1 0 1

/-- Concrete producer for `IsModPairingRadical` on `symplecticPlane ℤ`: `(1, 0)` is an isotropic
modulo-`(5)` pairing-radical witness on `symplecticLagSubmodule`. -/
theorem isModPairingRadical_symplecticLagSubmodule :
    IsModPairingRadical (symplecticPlane ℤ) (Ideal.span ({(5 : ℤ)} : Set ℤ))
      symplecticLagSubmodule (1, 0) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro hmem
    rcases (mem_span_singleton_smul_iff 5 symplecticLagSubmodule (1, 0)).mp hmem with ⟨u, _, hu⟩
    have hfst : 5 * u.1 = 1 := congrArg Prod.fst hu
    omega
  · intro u hu
    rw [mem_symplecticLagSubmodule_iff] at hu
    simp [symplecticPlane_pairing_apply, hu]

/-! ### Part 6: Explicit `ℓ = 5` Congruence Witness on `ℤ²` -/

/-- Coordinate extensionality helper on `Fin 2 → α` avoiding `⟨0, ⋯⟩` index mismatches. -/
private theorem ext_fin_two {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v :=
  funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

/-- Generator `u₀ = ![1, 2]` of the saturated modulo-`5` oldspace in `ℤ²`. -/
def l5OldGen : Fin 2 → ℤ :=
  ![1, 2]

/-- Generator `w₀ = ![2, -1]` of the orthogonal modulo-`5` newspace in `ℤ²`. -/
def l5NewGen : Fin 2 → ℤ :=
  ![2, -1]

/-- Saturated modulo-`5` oldspace `U = span ℤ {![1, 2]}` inside `Fin 2 → ℤ`. -/
def l5Oldspace : Submodule ℤ (Fin 2 → ℤ) :=
  Submodule.span ℤ {l5OldGen}

/-- Orthogonal modulo-`5` newspace `W = span ℤ {![2, -1]}` inside `Fin 2 → ℤ`. -/
def l5Newspace : Submodule ℤ (Fin 2 → ℤ) :=
  Submodule.span ℤ {l5NewGen}

/-- Symmetric Hecke operator `T ![x, y] = ![3 * x + 2 * y, 2 * x + 6 * y]` on `Fin 2 → ℤ`, with
oldform eigenvalue `7` on `l5Oldspace` and newform eigenvalue `2` on `l5Newspace`. -/
def l5HeckeOp : Module.End ℤ (Fin 2 → ℤ) where
  toFun v := ![3 * v 0 + 2 * v 1, 2 * v 0 + 6 * v 1]
  map_add' v w := by
    refine ext_fin_two ?_ ?_
    · simp only [Pi.add_apply, Matrix.cons_val_zero]
      ring
    · simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  map_smul' r v := by
    refine ext_fin_two ?_ ?_
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.cons_val_zero]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring

/-- Evaluation of `l5HeckeOp` at coordinate `0`. -/
@[simp]
theorem l5HeckeOp_apply_zero (v : Fin 2 → ℤ) :
    l5HeckeOp v 0 = 3 * v 0 + 2 * v 1 :=
  rfl

/-- Evaluation of `l5HeckeOp` at coordinate `1`. -/
@[simp]
theorem l5HeckeOp_apply_one (v : Fin 2 → ℤ) :
    l5HeckeOp v 1 = 2 * v 0 + 6 * v 1 :=
  rfl

/-- Concrete producer 1 for `IsSelfAdjointEnd`: `l5HeckeOp` is self-adjoint on `dotLattice 2 ℤ`. -/
theorem isSelfAdjointEnd_l5HeckeOp :
    IsSelfAdjointEnd (dotLattice 2 ℤ) l5HeckeOp := by
  intro x y
  simp only [dotLattice_pairing_apply, Fin.sum_univ_two, l5HeckeOp_apply_zero,
    l5HeckeOp_apply_one]
  ring

/-- Concrete producer 2 for `IsAdjointPair`: `(l5HeckeOp, l5HeckeOp)` on `dotLattice 2 ℤ`. -/
theorem isAdjointPair_l5HeckeOp :
    IsAdjointPair (dotLattice 2 ℤ) l5HeckeOp l5HeckeOp :=
  isSelfAdjointEnd_l5HeckeOp.isAdjointPair

/-- Exact orthogonal complement computation: `orthComp (dotLattice 2 ℤ) l5Oldspace = l5Newspace`. -/
theorem orthComp_l5Oldspace_eq_l5Newspace :
    orthComp (dotLattice 2 ℤ) l5Oldspace = l5Newspace := by
  ext v
  rw [mem_orthComp_iff, l5Oldspace, l5Newspace, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hv₀ := hv l5OldGen (Submodule.subset_span (Set.mem_singleton l5OldGen))
    simp only [dotLattice_pairing_apply, Fin.sum_univ_two, l5OldGen, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hv₀
    refine ⟨-v 1, ext_fin_two ?_ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, l5NewGen, Matrix.cons_val_zero]
      omega
    · simp only [Pi.smul_apply, smul_eq_mul, l5NewGen, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      omega
  · rintro ⟨c, rfl⟩ u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
    simp only [dotLattice_pairing_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      l5OldGen, l5NewGen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Modulo-`(5)` saturation of `l5Oldspace` inside `Fin 2 → ℤ`. -/
theorem isModSaturated_l5Oldspace :
    IsModSaturated (Ideal.span ({(5 : ℤ)} : Set ℤ)) l5Oldspace := by
  let π : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun v ↦ (v 0) • l5OldGen
      map_add' := fun v w ↦ by simp only [Pi.add_apply, add_smul]
      map_smul' := fun r v ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul] }
  refine isModSaturated_of_retraction (Ideal.span ({(5 : ℤ)} : Set ℤ)) l5Oldspace π
    (fun z ↦ Submodule.smul_mem l5Oldspace (z 0)
      (Submodule.subset_span (Set.mem_singleton l5OldGen))) ?_
  intro u hu
  rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
  change (c • l5OldGen) 0 • l5OldGen = c • l5OldGen
  simp [l5OldGen]

/-- Concrete producer 1 for `IsModPairingRadical`: `l5OldGen = ![1, 2]` is a modulo-`(5)`
pairing-radical witness on `l5Oldspace`, with self-pairing `1² + 2² = 5 ∈ (5)`. -/
theorem isModPairingRadical_l5Oldspace :
    IsModPairingRadical (dotLattice 2 ℤ) (Ideal.span ({(5 : ℤ)} : Set ℤ)) l5Oldspace l5OldGen := by
  refine ⟨Submodule.subset_span (Set.mem_singleton l5OldGen), ?_, ?_⟩
  · intro hmem
    rcases (mem_span_singleton_smul_iff (5 : ℤ) l5Oldspace l5OldGen).mp hmem with ⟨u, hu, hu_eq⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    have h0 : ((5 : ℤ) • (c • l5OldGen)) 0 = l5OldGen 0 := congrFun hu_eq 0
    simp only [Pi.smul_apply, smul_eq_mul, l5OldGen, Matrix.cons_val_zero] at h0
    omega
  · intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨c, ?_⟩
    simp only [dotLattice_pairing_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      l5OldGen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Explicit index-`5` spanning and congruence-eigenvalue verification on `ℤ²`:
`5 • ⊤ ≤ l5Oldspace ⊔ orthComp`, `![1, 0] ∉ l5Oldspace ⊔ orthComp`, `l5HeckeOp l5OldGen =
7 • l5OldGen`, `l5HeckeOp l5NewGen = 2 • l5NewGen`, `7 ≠ 2`, `7 - 2 ∈ (5)`, and
`3 • l5OldGen + l5NewGen ∈ (5) • ⊤` with `l5NewGen ∉ (5) • ⊤`. -/
theorem l5_explicit_old_new_eigenvalue_congruence :
    (∀ z : Fin 2 → ℤ, (5 : ℤ) • z ∈ congruenceSubmodule (dotLattice 2 ℤ) l5Oldspace) ∧
    (![(1 : ℤ), 0] ∉ congruenceSubmodule (dotLattice 2 ℤ) l5Oldspace) ∧
    l5HeckeOp l5OldGen = (7 : ℤ) • l5OldGen ∧
    l5HeckeOp l5NewGen = (2 : ℤ) • l5NewGen ∧
    ((7 : ℤ) ≠ 2) ∧
    ((7 : ℤ) - 2 ∈ Ideal.span ({(5 : ℤ)} : Set ℤ)) ∧
    ((3 : ℤ) • l5OldGen + l5NewGen ∈
      Ideal.span ({(5 : ℤ)} : Set ℤ) • (⊤ : Submodule ℤ (Fin 2 → ℤ)) ∧
      l5NewGen ∉ Ideal.span ({(5 : ℤ)} : Set ℤ) • (⊤ : Submodule ℤ (Fin 2 → ℤ))) := by
  refine ⟨?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · intro z
    rw [congruenceSubmodule_def, orthComp_l5Oldspace_eq_l5Newspace, Submodule.mem_sup]
    refine ⟨(z 0 + 2 * z 1) • l5OldGen,
      Submodule.smul_mem l5Oldspace _ (Submodule.subset_span (Set.mem_singleton l5OldGen)),
      (2 * z 0 - z 1) • l5NewGen,
      Submodule.smul_mem l5Newspace _ (Submodule.subset_span (Set.mem_singleton l5NewGen)), ?_⟩
    refine ext_fin_two ?_ ?_
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, l5OldGen, l5NewGen,
        Matrix.cons_val_zero]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, l5OldGen, l5NewGen,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  · intro hmem
    rw [congruenceSubmodule_def, orthComp_l5Oldspace_eq_l5Newspace, Submodule.mem_sup] at hmem
    rcases hmem with ⟨u, hu, w, hw, heq⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨b, rfl⟩
    have h0 : (a • l5OldGen + b • l5NewGen) 0 = (![(1 : ℤ), 0] : Fin 2 → ℤ) 0 := congrFun heq 0
    have h1 : (a • l5OldGen + b • l5NewGen) 1 = (![(1 : ℤ), 0] : Fin 2 → ℤ) 1 := congrFun heq 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, l5OldGen, l5NewGen,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    omega
  · exact ext_fin_two rfl rfl
  · exact ext_fin_two rfl rfl
  · rw [Ideal.mem_span_singleton]
    exact ⟨1, by ring⟩
  · refine ⟨(mem_span_singleton_smul_iff (5 : ℤ) ⊤ _).mpr ⟨![1, 1], Submodule.mem_top,
      ext_fin_two rfl rfl⟩, ?_⟩
    intro hmem
    rcases (mem_span_singleton_smul_iff (5 : ℤ) ⊤ l5NewGen).mp hmem with ⟨v, _, hv⟩
    have h0 : ((5 : ℤ) • v) 0 = l5NewGen 0 := congrFun hv 0
    simp only [Pi.smul_apply, smul_eq_mul, l5NewGen, Matrix.cons_val_zero] at h0
    omega

/-- Double-orthogonal closure `orthComp (orthComp l5Oldspace) = l5Oldspace` on `dotLattice 2 ℤ`. -/
theorem orthComp_orthComp_l5Oldspace :
    orthComp (dotLattice 2 ℤ) (orthComp (dotLattice 2 ℤ) l5Oldspace) = l5Oldspace := by
  refine orthComp_orthComp_eq_of_smul_mem (dotLattice 2 ℤ) isReflexivePairing_dotLattice_two_int
    l5Oldspace (by decide : (5 : ℤ) ≠ 0) l5_explicit_old_new_eigenvalue_congruence.1 ?_
  intro x hx
  rcases Submodule.mem_span_singleton.mp hx with ⟨c, hc⟩
  have h0 : c * 1 = 5 * x 0 := by
    have h := congrFun hc 0
    simp only [Pi.smul_apply, smul_eq_mul, l5OldGen, Matrix.cons_val_zero] at h
    exact h
  have h1 : c * 2 = 5 * x 1 := by
    have h := congrFun hc 1
    simp only [Pi.smul_apply, smul_eq_mul, l5OldGen, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    exact h
  rw [l5Oldspace, Submodule.mem_span_singleton]
  refine ⟨x 0, ext_fin_two ?_ ?_⟩
  · simp [l5OldGen]
  · simp only [Pi.smul_apply, smul_eq_mul, l5OldGen, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    omega

/-- End-to-end instantiation of `exists_newspace_mod_eigenvector_of_pow_smul_le` on `l5Oldspace`:
our general abstract theorem extracts an intrinsic modulo-`5` eigenvector in `l5Newspace` matching
the oldform eigenvalue `7` of `l5HeckeOp`. -/
theorem l5_exists_intrinsic_newspace_mod_eigenvector :
    ∃ w₁ ∈ l5Newspace,
      w₁ ∉ Ideal.span ({(5 : ℤ)} : Set ℤ) • l5Newspace ∧
      l5HeckeOp w₁ - (7 : ℤ) • w₁ ∈ Ideal.span ({(5 : ℤ)} : Set ℤ) • l5Newspace := by
  rw [← orthComp_l5Oldspace_eq_l5Newspace]
  have hpow : ∀ z : Fin 2 → ℤ,
      (5 : ℤ) ^ 1 • z ∈ congruenceSubmodule (dotLattice 2 ℤ) l5Oldspace := by
    intro z
    rw [pow_one]
    exact l5_explicit_old_new_eigenvalue_congruence.1 z
  have hInvU : ∀ _ : Unit, ∀ u ∈ l5Oldspace, l5HeckeOp u ∈ l5Oldspace := by
    intro _ u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [map_smul, l5_explicit_old_new_eigenvalue_congruence.2.2.1, smul_smul]
    exact Submodule.smul_mem l5Oldspace _ (Submodule.subset_span (Set.mem_singleton l5OldGen))
  have heigU : ∀ _ : Unit, ∀ u ∈ l5Oldspace,
      l5HeckeOp u - (7 : ℤ) • u ∈
        Ideal.span ({(5 : ℤ)} : Set ℤ) • (⊤ : Submodule ℤ (Fin 2 → ℤ)) := by
    intro _ u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [map_smul, l5_explicit_old_new_eigenvalue_congruence.2.2.1, smul_comm, sub_self]
    exact Submodule.zero_mem _
  rcases exists_newspace_mod_eigenvector_of_pow_smul_le (dotLattice 2 ℤ) (by decide : (5 : ℤ) ≠ 0)
    isModSaturated_l5Oldspace isModPairingRadical_l5Oldspace hpow
    (fun _ : Unit ↦ l5HeckeOp) (fun _ : Unit ↦ (7 : ℤ))
    (fun _ ↦ isSelfAdjointEnd_l5HeckeOp) hInvU heigU with ⟨w₁, hw₁, hw₁_not, hw₁_eig⟩
  exact ⟨w₁, hw₁, hw₁_not, hw₁_eig ()⟩

/-! ### Part 7: Sharpness of Ihara Saturation (Unsaturated Counterexample on `ℤ²`) -/

/-- Generator `u_bad = ![5, 0]` of the unsaturated modulo-`5` counterexample submodule in `ℤ²`. -/
def l5UnsatGen : Fin 2 → ℤ :=
  ![5, 0]

/-- Unsaturated submodule `U_bad = span ℤ {![5, 0]}` inside `Fin 2 → ℤ`. -/
def l5UnsatOldspace : Submodule ℤ (Fin 2 → ℤ) :=
  Submodule.span ℤ {l5UnsatGen}

/-- Self-adjoint diagonal Hecke operator `T_bad = diagDotEnd ![1, 2]` (`![x, y] ↦ ![x, 2 * y]`),
acting with eigenvalue `1` on `l5UnsatOldspace` and incongruent eigenvalue `2` on its orthogonal
complement. -/
def unsatHeckeOp : Module.End ℤ (Fin 2 → ℤ) :=
  diagDotEnd ![(1 : ℤ), 2]

/-- Concrete producer 2 for `IsSelfAdjointEnd`: `unsatHeckeOp` is self-adjoint on
`dotLattice 2 ℤ`. -/
theorem isSelfAdjointEnd_unsatHeckeOp :
    IsSelfAdjointEnd (dotLattice 2 ℤ) unsatHeckeOp :=
  isSelfAdjointEnd_diagDotEnd ![(1 : ℤ), 2]

/-- **Failure of modulo-`5` saturation**: `l5UnsatOldspace` is NOT modulo-`(5)` saturated in
`ℤ²`. -/
theorem not_isModSaturated_l5UnsatOldspace :
    ¬ IsModSaturated (Ideal.span ({(5 : ℤ)} : Set ℤ)) l5UnsatOldspace := by
  intro hSat
  have hmemU : l5UnsatGen ∈ l5UnsatOldspace :=
    Submodule.subset_span (Set.mem_singleton l5UnsatGen)
  have hmemTop : l5UnsatGen ∈
      Ideal.span ({(5 : ℤ)} : Set ℤ) • (⊤ : Submodule ℤ (Fin 2 → ℤ)) :=
    (mem_span_singleton_smul_iff (5 : ℤ) ⊤ l5UnsatGen).mpr
      ⟨![1, 0], Submodule.mem_top, ext_fin_two rfl rfl⟩
  rcases (mem_span_singleton_smul_iff (5 : ℤ) l5UnsatOldspace l5UnsatGen).mp
      (hSat l5UnsatGen hmemU hmemTop) with ⟨u, hu, hu_eq⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨k, rfl⟩
  have h0 : ((5 : ℤ) • (k • l5UnsatGen)) 0 = l5UnsatGen 0 := congrFun hu_eq 0
  simp only [Pi.smul_apply, smul_eq_mul, l5UnsatGen, Matrix.cons_val_zero] at h0
  omega

/-- Concrete producer 2 for `IsModPairingRadical`: despite unsaturation, `l5UnsatGen = ![5, 0]`
satisfies ALL modulo-`(5)` pairing-radical conditions on `l5UnsatOldspace`. -/
theorem isModPairingRadical_l5UnsatOldspace :
    IsModPairingRadical (dotLattice 2 ℤ) (Ideal.span ({(5 : ℤ)} : Set ℤ))
      l5UnsatOldspace l5UnsatGen := by
  refine ⟨Submodule.subset_span (Set.mem_singleton l5UnsatGen), ?_, ?_⟩
  · intro hmem
    rcases (mem_span_singleton_smul_iff (5 : ℤ) l5UnsatOldspace l5UnsatGen).mp hmem with
      ⟨u, hu, hu_eq⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨k, rfl⟩
    have h0 : ((5 : ℤ) • (k • l5UnsatGen)) 0 = l5UnsatGen 0 := congrFun hu_eq 0
    simp only [Pi.smul_apply, smul_eq_mul, l5UnsatGen, Matrix.cons_val_zero] at h0
    omega
  · intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨k, rfl⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨5 * k, ?_⟩
    simp only [dotLattice_pairing_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      l5UnsatGen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Orthogonal complement of `l5UnsatOldspace` is `span ℤ {![0, 1]}`. -/
theorem orthComp_l5UnsatOldspace_eq :
    orthComp (dotLattice 2 ℤ) l5UnsatOldspace = Submodule.span ℤ {(![0, 1] : Fin 2 → ℤ)} := by
  ext v
  rw [mem_orthComp_iff, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hv₀ := hv l5UnsatGen (Submodule.subset_span (Set.mem_singleton l5UnsatGen))
    simp only [dotLattice_pairing_apply, Fin.sum_univ_two, l5UnsatGen, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero] at hv₀
    have hv0_eq : v 0 = 0 := by omega
    refine ⟨v 1, ext_fin_two ?_ ?_⟩
    · simp [hv0_eq]
    · simp
  · rintro ⟨m, rfl⟩ u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨k, rfl⟩
    simp only [dotLattice_pairing_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      l5UnsatGen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- **Sharpness of Ihara saturation**: `unsatHeckeOp` is self-adjoint, acts on `l5UnsatOldspace` as
eigenvalue `1`, and acts on `orthComp (dotLattice 2 ℤ) l5UnsatOldspace` as eigenvalue `2`, yet
`1 - 2 ∉ (5)` and NO vector `w ∈ orthComp (dotLattice 2 ℤ) l5UnsatOldspace` outside `5 • ℤ²`
satisfies the modulo-`5` congruence `unsatHeckeOp w - 1 • w ∈ 5 • ℤ²`. -/
theorem no_newspace_congruence_for_l5UnsatOldspace :
    (∀ u ∈ l5UnsatOldspace, unsatHeckeOp u = (1 : ℤ) • u) ∧
    (∀ w ∈ orthComp (dotLattice 2 ℤ) l5UnsatOldspace, unsatHeckeOp w = (2 : ℤ) • w) ∧
    ((1 : ℤ) - 2 ∉ Ideal.span ({(5 : ℤ)} : Set ℤ)) ∧
    ¬ ∃ w ∈ orthComp (dotLattice 2 ℤ) l5UnsatOldspace,
      w ∉ Ideal.span ({(5 : ℤ)} : Set ℤ) • (⊤ : Submodule ℤ (Fin 2 → ℤ)) ∧
      unsatHeckeOp w - (1 : ℤ) • w ∈
        Ideal.span ({(5 : ℤ)} : Set ℤ) • (⊤ : Submodule ℤ (Fin 2 → ℤ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨k, rfl⟩
    exact ext_fin_two (by simp [unsatHeckeOp, l5UnsatGen]) (by simp [unsatHeckeOp, l5UnsatGen])
  · intro w hw
    rw [orthComp_l5UnsatOldspace_eq, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨m, rfl⟩
    exact ext_fin_two (by simp [unsatHeckeOp]) (by simp [unsatHeckeOp])
  · intro hmem
    rcases Ideal.mem_span_singleton.mp hmem with ⟨c, hc⟩
    omega
  · rintro ⟨w, hw, hw_not, hw_cong⟩
    have hw_act : unsatHeckeOp w = (2 : ℤ) • w := by
      rw [orthComp_l5UnsatOldspace_eq, Submodule.mem_span_singleton] at hw
      rcases hw with ⟨m, rfl⟩
      exact ext_fin_two (by simp [unsatHeckeOp]) (by simp [unsatHeckeOp])
    have hdiff : unsatHeckeOp w - (1 : ℤ) • w = w := by
      rw [hw_act]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdiff] at hw_cong
    exact hw_not hw_cong

end NumberTheory.GaloisRepresentations.OrthogonalCongruenceLattice
