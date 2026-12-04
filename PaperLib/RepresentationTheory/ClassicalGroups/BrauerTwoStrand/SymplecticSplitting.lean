/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.BrauerTwoStrand.OrthogonalSplitting
public import TauCeti.LinearAlgebra.TensorSquare
public import TauCeti.RepresentationTheory.ClassicalGroups.BrauerGenerators.Symplectic.TraceSplitting
public import TauCeti.RepresentationTheory.SymmetricPower

/-!
# Symplectic Two-Strand Tensor-Square Splitting and Dimensions

This module defines the symmetric, antisymmetric, and traceless exterior symplectic two-strand
submodules and subrepresentations of `(stdSymplecticRep k n).tensorPower 2`, proves the
three-summand `Sp_{2n}(k)`-decomposition into the symmetric square, traceless exterior tensors,
and the trace line when `2` and `2 * n` are invertible, and computes their dimensions over fields
away from characteristic `2`. All results are proved under standard Lean axioms.

## Main definitions

Inside `PaperLib.ClassicalGroups.BrauerTwoStrand`:

* `symmetricSymplecticTensors`, `antisymmetricSymplecticTensors`,
  `tracelessExteriorSymplecticTensors`: symmetric, antisymmetric, and traceless exterior
  two-strand submodules of `⨂[k]^2 ((Fin n ⊕ Fin n) → k)`.
* `symmetricSymplecticSubrep`, `antisymmetricSymplecticSubrep`,
  `tracelessExteriorSymplecticSubrep`: corresponding `Sp_{2n}(k)`-subrepresentations of
  `(stdSymplecticRep k n).tensorPower 2`.
* `harmonicSymplecticTwoEquiv`: equivariant splitting of the two-strand symplectic harmonic
  tensors into symmetric and traceless exterior summands.
* `symmetricSymplecticLinearEquiv`, `symmetricSymplecticSubrepEquiv`,
  `stdSymplecticRepTensorSquareThreeSummandEquiv`: identification of the symmetric summand with
  `(stdSymplecticRep k n).symmetricPower 2` and the full three-summand `Sp_{2n}(k)`-decomposition
  of `(stdSymplecticRep k n).tensorPower 2`.

## Main results

Inside `PaperLib.ClassicalGroups.BrauerTwoStrand`:

* `isCompl_comap_harmonicSymplecticTwo`,
  `tracelessExterior_sup_symplecticTraceLine_eq_antisymmetric`: complementarity in the two-strand
  harmonic subrepresentation (`2 ∈ kˣ`) and splitting of the antisymmetric subrepresentation into
  traceless exterior tensors and the trace line (`2n ∈ kˣ`).
* `finrank_symmetricSymplecticTensors`, `finrank_tracelessExteriorSymplecticTensors_add_one`:
  dimension formulas `n * (2 * n + 1)` and `n * (2 * n - 1) - 1` (stated additively) over fields
  of characteristic different from `2`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. III,
  §§5–7, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. XV, §§8–10 and
  Ch. XVI, §§7–8, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [N. Bourbaki, *Algèbre. Chapitre IX*][bourbaki2007] (2007), Springer, §§5–6, ISBN
  978-3-540-35338-6.

## Tags

symplectic group, Brauer algebra, tensor square, harmonic tensors, trace line
-/

public section

universe u

namespace PaperLib.ClassicalGroups.BrauerTwoStrand

open TauCeti
open scoped TensorProduct

/-! ### Symplectic two-strand submodules and subrepresentations -/

section Symplectic

variable (k : Type u) [CommRing k] (n : ℕ)

/-- Symmetric tensor submodule of `⨂[k]^2 ((Fin n ⊕ Fin n) → k)` (`+1`-eigenspace of flip). -/
noncomputable def symmetricSymplecticTensors : Submodule k (⨂[k]^2 ((Fin n ⊕ Fin n) → k)) :=
  LinearMap.eqLocus (symplecticFlip k n) LinearMap.id

/-- Explicit formula for `symmetricSymplecticTensors`. -/
theorem symmetricSymplecticTensors_def :
    symmetricSymplecticTensors k n = LinearMap.eqLocus (symplecticFlip k n) LinearMap.id := (rfl)

/-- Membership criterion for `symmetricSymplecticTensors k n`. -/
@[simp, grind =]
theorem mem_symmetricSymplecticTensors_iff {x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)} :
    x ∈ symmetricSymplecticTensors k n ↔ symplecticFlip k n x = x := Iff.rfl

/-- Antisymmetric tensor submodule of `⨂[k]^2 ((Fin n ⊕ Fin n) → k)` (`-1`-eigenspace of flip). -/
noncomputable def antisymmetricSymplecticTensors : Submodule k (⨂[k]^2 ((Fin n ⊕ Fin n) → k)) :=
  Module.End.eigenspace (symplecticFlip k n) (-1)

/-- Explicit formula for `antisymmetricSymplecticTensors`. -/
theorem antisymmetricSymplecticTensors_def :
    antisymmetricSymplecticTensors k n = Module.End.eigenspace (symplecticFlip k n) (-1) := (rfl)

/-- Membership criterion for `antisymmetricSymplecticTensors k n`. -/
@[simp, grind =]
theorem mem_antisymmetricSymplecticTensors_iff {x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)} :
    x ∈ antisymmetricSymplecticTensors k n ↔ symplecticFlip k n x = -x := by
  rw [antisymmetricSymplecticTensors_def, Module.End.mem_eigenspace_iff, neg_one_smul]

/-- Symmetric and antisymmetric symplectic two-strand submodules are complementary (`2 ∈ kˣ`). -/
theorem isCompl_symmetricSymplecticTensors_antisymmetricSymplecticTensors [Invertible (2 : k)] :
    IsCompl (symmetricSymplecticTensors k n) (antisymmetricSymplecticTensors k n) :=
  isCompl_eqLocus_eigenspace_involution (symplecticFlip_mul_self k n)

/-- Symmetric two-strand subrepresentation of `(stdSymplecticRep k n).tensorPower 2`. -/
noncomputable def symmetricSymplecticSubrep :
    Subrepresentation ((stdSymplecticRep k n).tensorPower 2) where
  toSubmodule := symmetricSymplecticTensors k n
  apply_mem_toSubmodule g x hx := by
    rw [mem_symmetricSymplecticTensors_iff] at hx ⊢
    have hc := LinearMap.congr_fun (commute_symplecticFlip_tensorPower k n g) x
    rwa [mul_apply_eq_comp, mul_apply_eq_comp, hx] at hc

/-- Underlying submodule of `symmetricSymplecticSubrep k n`. -/
@[simp]
theorem symmetricSymplecticSubrep_toSubmodule :
    (symmetricSymplecticSubrep k n).toSubmodule = symmetricSymplecticTensors k n := (rfl)

/-- Membership criterion for `symmetricSymplecticSubrep k n`. -/
@[simp, grind =]
theorem mem_symmetricSymplecticSubrep_iff {x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)} :
    x ∈ symmetricSymplecticSubrep k n ↔ symplecticFlip k n x = x := Iff.rfl

/-- Antisymmetric two-strand subrepresentation of `(stdSymplecticRep k n).tensorPower 2`. -/
noncomputable def antisymmetricSymplecticSubrep :
    Subrepresentation ((stdSymplecticRep k n).tensorPower 2) where
  toSubmodule := antisymmetricSymplecticTensors k n
  apply_mem_toSubmodule g x hx := by
    rw [mem_antisymmetricSymplecticTensors_iff] at hx ⊢
    have hc := LinearMap.congr_fun (commute_symplecticFlip_tensorPower k n g) x
    rwa [mul_apply_eq_comp, mul_apply_eq_comp, hx, map_neg] at hc

/-- Underlying submodule of `antisymmetricSymplecticSubrep k n`. -/
@[simp]
theorem antisymmetricSymplecticSubrep_toSubmodule :
    (antisymmetricSymplecticSubrep k n).toSubmodule = antisymmetricSymplecticTensors k n := (rfl)

/-- Membership criterion for `antisymmetricSymplecticSubrep k n`. -/
@[simp, grind =]
theorem mem_antisymmetricSymplecticSubrep_iff {x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)} :
    x ∈ antisymmetricSymplecticSubrep k n ↔ symplecticFlip k n x = -x := by
  rw [← Subrepresentation.mem_toSubmodule, antisymmetricSymplecticSubrep_toSubmodule,
    mem_antisymmetricSymplecticTensors_iff]

/-- Traceless exterior symplectic submodule `symplecticHarmonic ⊓ antisymmetricTensors`. -/
noncomputable def tracelessExteriorSymplecticTensors :
    Submodule k (⨂[k]^2 ((Fin n ⊕ Fin n) → k)) :=
  symplecticHarmonicTensors k n 2 ⊓ antisymmetricSymplecticTensors k n

/-- Explicit formula for `tracelessExteriorSymplecticTensors`. -/
theorem tracelessExteriorSymplecticTensors_def :
    tracelessExteriorSymplecticTensors k n =
      symplecticHarmonicTensors k n 2 ⊓ antisymmetricSymplecticTensors k n := (rfl)

/-- Membership criterion for `tracelessExteriorSymplecticTensors k n`. -/
@[grind =]
theorem mem_tracelessExteriorSymplecticTensors_iff {x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)} :
    x ∈ tracelessExteriorSymplecticTensors k n ↔
      x ∈ symplecticHarmonicTensors k n 2 ∧ symplecticFlip k n x = -x := by
  rw [tracelessExteriorSymplecticTensors_def, Submodule.mem_inf,
    mem_antisymmetricSymplecticTensors_iff]

/-- Traceless exterior symplectic subrepresentation `symplecticHarmonic ⊓ antisymmetricSubrep`. -/
noncomputable def tracelessExteriorSymplecticSubrep :
    Subrepresentation ((stdSymplecticRep k n).tensorPower 2) :=
  symplecticHarmonicTensorsSubrep k n 2 ⊓ antisymmetricSymplecticSubrep k n

/-- Explicit formula for `tracelessExteriorSymplecticSubrep`. -/
theorem tracelessExteriorSymplecticSubrep_def :
    tracelessExteriorSymplecticSubrep k n =
      symplecticHarmonicTensorsSubrep k n 2 ⊓ antisymmetricSymplecticSubrep k n := (rfl)

/-- Underlying submodule of `tracelessExteriorSymplecticSubrep k n`. -/
@[simp]
theorem tracelessExteriorSymplecticSubrep_toSubmodule :
    (tracelessExteriorSymplecticSubrep k n).toSubmodule =
      tracelessExteriorSymplecticTensors k n := by
  rw [tracelessExteriorSymplecticSubrep_def, Subrepresentation.toSubmodule_inf,
    symplecticHarmonicTensorsSubrep_toSubmodule, antisymmetricSymplecticSubrep_toSubmodule,
    tracelessExteriorSymplecticTensors_def]

/-- Membership criterion for `tracelessExteriorSymplecticSubrep k n`. -/
@[grind =]
theorem mem_tracelessExteriorSymplecticSubrep_iff {x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)} :
    x ∈ tracelessExteriorSymplecticSubrep k n ↔
      x ∈ symplecticHarmonicTensors k n 2 ∧ symplecticFlip k n x = -x := by
  rw [← Subrepresentation.mem_toSubmodule, tracelessExteriorSymplecticSubrep_toSubmodule,
    mem_tracelessExteriorSymplecticTensors_iff]

/-- Every tensor in `symplecticTraceLine k n` is antisymmetric under `symplecticFlip k n`. -/
theorem symplecticTraceLine_le_antisymmetricSymplecticSubrep :
    symplecticTraceLine k n ≤ antisymmetricSymplecticSubrep k n := by
  rw [← Subrepresentation.toSubmodule_le_toSubmodule, symplecticTraceLine_toSubmodule,
    antisymmetricSymplecticSubrep_toSubmodule]
  rintro _ ⟨c, rfl⟩
  rw [mem_antisymmetricSymplecticTensors_iff]
  exact LinearMap.congr_fun (symplecticFlip_comp_symplecticCup k n) c

/-- Inclusion `symmetricSymplecticTensors k n ≤ symplecticHarmonicTensors k n 2` (`2 ∈ kˣ`). -/
theorem symmetricSymplecticTensors_le_symplecticHarmonicTensors [Invertible (2 : k)] :
    symmetricSymplecticTensors k n ≤ symplecticHarmonicTensors k n 2 := by
  rw [symplecticHarmonicTensors_two_eq_ker_symplecticCap]
  intro x hx
  rw [mem_symmetricSymplecticTensors_iff] at hx
  rw [LinearMap.mem_ker]
  have hanti := LinearMap.congr_fun (symplecticCap_comp_symplecticFlip k n) x
  rw [LinearMap.comp_apply, LinearMap.neg_apply, hx] at hanti
  have h2 : (2 : k) • symplecticCap k n x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [hanti]
    exact neg_add_cancel _
  rw [← invOf_smul_smul (2 : k) (symplecticCap k n x), h2, smul_zero]

/-- Inclusion `symmetricSymplecticSubrep k n ≤ symplecticHarmonicTensorsSubrep k n 2` (`2 ∈ kˣ`). -/
theorem symmetricSymplecticSubrep_le_symplecticHarmonicTensorsSubrep [Invertible (2 : k)] :
    symmetricSymplecticSubrep k n ≤ symplecticHarmonicTensorsSubrep k n 2 := by
  rw [← Subrepresentation.toSubmodule_le_toSubmodule, symmetricSymplecticSubrep_toSubmodule,
    symplecticHarmonicTensorsSubrep_toSubmodule]
  exact symmetricSymplecticTensors_le_symplecticHarmonicTensors k n

/-- Disjointness of `symmetricSymplecticSubrep` and `tracelessExteriorSymplecticSubrep`. -/
theorem disjoint_symmetric_tracelessExterior_symplectic [Invertible (2 : k)] :
    Disjoint (symmetricSymplecticSubrep k n) (tracelessExteriorSymplecticSubrep k n) := by
  rw [disjoint_iff, ← Subrepresentation.toSubmodule_injective.eq_iff,
    Subrepresentation.toSubmodule_inf, Subrepresentation.toSubmodule_bot,
    symmetricSymplecticSubrep_toSubmodule, tracelessExteriorSymplecticSubrep_toSubmodule]
  exact ((isCompl_symmetricSymplecticTensors_antisymmetricSymplecticTensors k n).disjoint.mono_right
    inf_le_right).eq_bot

private theorem symplecticFlip_symplecticFlip (x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) :
    symplecticFlip k n (symplecticFlip k n x) = x := by
  simpa only [mul_apply_eq_comp, one_apply_eq_self] using
    LinearMap.congr_fun (symplecticFlip_mul_self k n) x

private theorem symplecticFlip_mem_harmonic_two {x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)}
    (hx : x ∈ symplecticHarmonicTensors k n 2) :
    symplecticFlip k n x ∈ symplecticHarmonicTensors k n 2 := by
  rw [symplecticHarmonicTensors_two_eq_ker_symplecticCap, LinearMap.mem_ker] at hx ⊢
  have hanti := LinearMap.congr_fun (symplecticCap_comp_symplecticFlip k n) x
  rwa [LinearMap.comp_apply, LinearMap.neg_apply, hx, neg_zero] at hanti

private theorem half_add_symplecticFlip_mem_symmetric [Invertible (2 : k)]
    (x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) :
    ⅟(2 : k) • (x + symplecticFlip k n x) ∈ symmetricSymplecticTensors k n := by
  rw [mem_symmetricSymplecticTensors_iff, map_smul, map_add, symplecticFlip_symplecticFlip,
    add_comm]

private theorem half_sub_symplecticFlip_mem_tracelessExterior [Invertible (2 : k)]
    {x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)} (hx : x ∈ symplecticHarmonicTensors k n 2) :
    ⅟(2 : k) • (x - symplecticFlip k n x) ∈ tracelessExteriorSymplecticTensors k n :=
  (mem_tracelessExteriorSymplecticTensors_iff k n).mpr
    ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ hx (symplecticFlip_mem_harmonic_two k n hx)), by
      rw [map_smul, map_sub, symplecticFlip_symplecticFlip, smul_sub, smul_sub, neg_sub]⟩

private theorem half_add_symplecticFlip_add_half_sub [Invertible (2 : k)]
    (x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) :
    ⅟(2 : k) • (x + symplecticFlip k n x) + ⅟(2 : k) • (x - symplecticFlip k n x) = x := by
  rw [← smul_add, add_add_sub_cancel, ← two_smul k x, invOf_smul_smul]

/-- Join identity `symmetricSymplecticSubrep k n ⊔ tracelessExteriorSymplecticSubrep k n =
symplecticHarmonicTensorsSubrep k n 2` when `2` is invertible in `k`. -/
theorem symmetric_sup_tracelessExterior_eq_symplecticHarmonicTensorsSubrep [Invertible (2 : k)] :
    symmetricSymplecticSubrep k n ⊔ tracelessExteriorSymplecticSubrep k n =
      symplecticHarmonicTensorsSubrep k n 2 := by
  apply Subrepresentation.toSubmodule_injective
  rw [Subrepresentation.toSubmodule_sup, symmetricSymplecticSubrep_toSubmodule,
    tracelessExteriorSymplecticSubrep_toSubmodule, symplecticHarmonicTensorsSubrep_toSubmodule]
  refine le_antisymm
    (sup_le (symmetricSymplecticTensors_le_symplecticHarmonicTensors k n) inf_le_left) fun x hx ↦ ?_
  exact (half_add_symplecticFlip_add_half_sub k n x) ▸
    Submodule.add_mem_sup (half_add_symplecticFlip_mem_symmetric k n x)
      (half_sub_symplecticFlip_mem_tracelessExterior k n hx)

/-- Pullbacks of `symmetricSymplecticSubrep k n` and `tracelessExteriorSymplecticSubrep k n` are
complementary in `(symplecticHarmonicTensorsSubrep k n 2).toRepresentation` when `2` is a unit. -/
theorem isCompl_comap_harmonicSymplecticTwo [Invertible (2 : k)] :
    IsCompl
      (subrepComap (symplecticHarmonicTensorsSubrep k n 2) (symmetricSymplecticSubrep k n))
      (subrepComap (symplecticHarmonicTensorsSubrep k n 2)
        (tracelessExteriorSymplecticSubrep k n)) :=
  isCompl_subrepComap_of_disjoint_of_sup_eq
    (disjoint_symmetric_tracelessExterior_symplectic k n)
    (symmetric_sup_tracelessExterior_eq_symplecticHarmonicTensorsSubrep k n)

private noncomputable def subrepComapEquiv {R G W : Type u} [Semiring R] [Monoid G]
    [AddCommMonoid W] [Module R W] {ρ : Representation R G W} {H A : Subrepresentation ρ}
    (hle : A ≤ H) : (subrepComap H A).toRepresentation.Equiv A.toRepresentation :=
  .mk
    ⟨⟨⟨fun x ↦ ⟨x.1.1, mem_subrepComap_iff.mp x.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      fun y ↦ ⟨⟨y.1, Subrepresentation.toSubmodule_le_toSubmodule.mpr hle y.2⟩,
        mem_subrepComap_iff.mpr y.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    fun _ ↦ rfl

private theorem subrepComapEquiv_symm_coe {R G W : Type u} [Semiring R] [Monoid G]
    [AddCommMonoid W] [Module R W] {ρ : Representation R G W} {H A : Subrepresentation ρ}
    (hle : A ≤ H) (y : A.toSubmodule) :
    (((subrepComapEquiv hle).symm y : (subrepComap H A).toSubmodule) : W) = (y : W) :=
  rfl

/-- Equivariant splitting of `(symplecticHarmonicTensorsSubrep k n 2).toRepresentation` into
symmetric and traceless exterior summands when `2` is invertible in `k`. -/
noncomputable def harmonicSymplecticTwoEquiv [Invertible (2 : k)] :
    (symplecticHarmonicTensorsSubrep k n 2).toRepresentation.Equiv
      ((symmetricSymplecticSubrep k n).toRepresentation.prod
        (tracelessExteriorSymplecticSubrep k n).toRepresentation) :=
  let hsup := symmetric_sup_tracelessExterior_eq_symplecticHarmonicTensorsSubrep k n
  (Subrepresentation.equivProdOfIsCompl (isCompl_comap_harmonicSymplecticTwo k n)).trans
    (repEquivProdCongr (subrepComapEquiv (hsup ▸ le_sup_left))
      (subrepComapEquiv (hsup ▸ le_sup_right)))

private theorem repEquivProdCongr_symm_apply {R G V₁ V₂ W₁ W₂ : Type*} [Semiring R] [Monoid G]
    [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
    [AddCommMonoid W₁] [Module R W₁] [AddCommMonoid W₂] [Module R W₂]
    {ρ₁ : Representation R G V₁} {ρ₂ : Representation R G V₂}
    {σ₁ : Representation R G W₁} {σ₂ : Representation R G W₂}
    (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) (x : W₁ × W₂) :
    (repEquivProdCongr e₁ e₂).symm x = (e₁.symm x.1, e₂.symm x.2) := by
  apply (repEquivProdCongr e₁ e₂).toLinearEquiv.injective
  have hl := (repEquivProdCongr e₁ e₂).apply_symm_apply x
  have hr : repEquivProdCongr e₁ e₂ (e₁.symm x.1, e₂.symm x.2) = x := by
    rw [repEquivProdCongr_apply, e₁.apply_symm_apply, e₂.apply_symm_apply]
  exact hl.trans hr.symm

private theorem repEquivProdAssoc_symm_apply {R G V₁ V₂ V₃ : Type*} [Semiring R] [Monoid G]
    [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
    [AddCommMonoid V₃] [Module R V₃]
    (ρ₁ : Representation R G V₁) (ρ₂ : Representation R G V₂) (ρ₃ : Representation R G V₃)
    (x : V₁ × (V₂ × V₃)) :
    (repEquivProdAssoc ρ₁ ρ₂ ρ₃).symm x = ((x.1, x.2.1), x.2.2) := by
  apply (repEquivProdAssoc ρ₁ ρ₂ ρ₃).toLinearEquiv.injective
  have hl := (repEquivProdAssoc ρ₁ ρ₂ ρ₃).apply_symm_apply x
  have hr : repEquivProdAssoc ρ₁ ρ₂ ρ₃ ((x.1, x.2.1), x.2.2) = x := by
    rw [repEquivProdAssoc_apply]
  exact hl.trans hr.symm

/-- Inverse evaluation of `harmonicSymplecticTwoEquiv k n` adds the symmetric and traceless
exterior components inside `⨂[k]^2 ((Fin n ⊕ Fin n) → k)`. -/
@[simp, grind =]
theorem harmonicSymplecticTwoEquiv_symm_apply [Invertible (2 : k)]
    (p : (symmetricSymplecticSubrep k n).toSubmodule ×
      (tracelessExteriorSymplecticSubrep k n).toSubmodule) :
    (((harmonicSymplecticTwoEquiv k n).symm p :
      (symplecticHarmonicTensorsSubrep k n 2).toSubmodule) :
        ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) =
      (p.1 : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) + (p.2 : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) := by
  let hsup := symmetric_sup_tracelessExterior_eq_symplecticHarmonicTensorsSubrep k n
  let e₁ := subrepComapEquiv (hsup ▸ le_sup_left)
  let e₂ := subrepComapEquiv (hsup ▸ le_sup_right)
  have hcoe : ((harmonicSymplecticTwoEquiv k n).symm p :
      (symplecticHarmonicTensorsSubrep k n 2).toSubmodule) =
      (Subrepresentation.equivProdOfIsCompl
        (isCompl_comap_harmonicSymplecticTwo k n)).symm (e₁.symm p.1, e₂.symm p.2) := by
    change (Subrepresentation.equivProdOfIsCompl
      (isCompl_comap_harmonicSymplecticTwo k n)).symm ((repEquivProdCongr e₁ e₂).symm p) = _
    rw [repEquivProdCongr_symm_apply]
  rw [hcoe, Subrepresentation.equivProdOfIsCompl_symm_apply, Submodule.coe_add]
  exact congrArg₂ (· + ·) (subrepComapEquiv_symm_coe _ p.1) (subrepComapEquiv_symm_coe _ p.2)

private theorem harmonicSymplecticTwoEquiv_eq_half [Invertible (2 : k)]
    (x : (symplecticHarmonicTensorsSubrep k n 2).toSubmodule) :
    harmonicSymplecticTwoEquiv k n x =
      (⟨⅟(2 : k) • ((x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) + symplecticFlip k n x),
          by rw [symmetricSymplecticSubrep_toSubmodule]
             exact half_add_symplecticFlip_mem_symmetric k n x⟩,
       ⟨⅟(2 : k) • ((x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) - symplecticFlip k n x),
          by rw [tracelessExteriorSymplecticSubrep_toSubmodule]
             exact half_sub_symplecticFlip_mem_tracelessExterior k n
               (symplecticHarmonicTensorsSubrep_toSubmodule k n 2 ▸ x.2)⟩) := by
  let y : (symmetricSymplecticSubrep k n).toSubmodule ×
      (tracelessExteriorSymplecticSubrep k n).toSubmodule :=
    (⟨⅟(2 : k) • ((x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) + symplecticFlip k n x),
        by rw [symmetricSymplecticSubrep_toSubmodule]
           exact half_add_symplecticFlip_mem_symmetric k n x⟩,
     ⟨⅟(2 : k) • ((x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) - symplecticFlip k n x),
        by rw [tracelessExteriorSymplecticSubrep_toSubmodule]
           exact half_sub_symplecticFlip_mem_tracelessExterior k n
             (symplecticHarmonicTensorsSubrep_toSubmodule k n 2 ▸ x.2)⟩)
  change harmonicSymplecticTwoEquiv k n x = y
  apply (harmonicSymplecticTwoEquiv k n).symm.toLinearEquiv.injective
  apply Subtype.ext
  have hl : (((harmonicSymplecticTwoEquiv k n).symm.toLinearEquiv
      ((harmonicSymplecticTwoEquiv k n) x) :
      (symplecticHarmonicTensorsSubrep k n 2).toSubmodule) : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) = x :=
    congrArg Subtype.val ((harmonicSymplecticTwoEquiv k n).symm_apply_apply x)
  have hr : (((harmonicSymplecticTwoEquiv k n).symm.toLinearEquiv y :
      (symplecticHarmonicTensorsSubrep k n 2).toSubmodule) : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) = x := by
    have hsym : (((harmonicSymplecticTwoEquiv k n).symm y :
        (symplecticHarmonicTensorsSubrep k n 2).toSubmodule) :
          ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) = x := by
      rw [harmonicSymplecticTwoEquiv_symm_apply]
      exact half_add_symplecticFlip_add_half_sub k n x
    exact hsym
  exact hl.trans hr.symm

/-- Reconstructing a harmonic two-tensor as the sum of its `harmonicSymplecticTwoEquiv`
components. -/
theorem harmonicSymplecticTwoEquiv_apply_add [Invertible (2 : k)]
    (x : (symplecticHarmonicTensorsSubrep k n 2).toSubmodule) :
    ((harmonicSymplecticTwoEquiv k n x).1 : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) +
      ((harmonicSymplecticTwoEquiv k n x).2 : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) = x := by
  rw [← harmonicSymplecticTwoEquiv_symm_apply, Representation.Equiv.symm_apply_apply]

/-- First component of `harmonicSymplecticTwoEquiv k n` is the symmetrizer
`⅟2 • (x + symplecticFlip k n x)`. -/
theorem coe_harmonicSymplecticTwoEquiv_apply_fst [Invertible (2 : k)]
    (x : (symplecticHarmonicTensorsSubrep k n 2).toSubmodule) :
    ((harmonicSymplecticTwoEquiv k n x).1 : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) =
      ⅟(2 : k) • ((x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) + symplecticFlip k n x) :=
  congrArg (fun p ↦ (p.1 : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)))
    (harmonicSymplecticTwoEquiv_eq_half k n x)

/-- Second component of `harmonicSymplecticTwoEquiv k n` is the antisymmetrizer
`⅟2 • (x - symplecticFlip k n x)`. -/
theorem coe_harmonicSymplecticTwoEquiv_apply_snd [Invertible (2 : k)]
    (x : (symplecticHarmonicTensorsSubrep k n 2).toSubmodule) :
    ((harmonicSymplecticTwoEquiv k n x).2 : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) =
      ⅟(2 : k) • ((x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) - symplecticFlip k n x) :=
  congrArg (fun p ↦ (p.2 : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)))
    (harmonicSymplecticTwoEquiv_eq_half k n x)

/-- When `2 * n` is a unit in `k`, `tracelessExteriorSymplecticSubrep k n` and
`symplecticTraceLine k n` are disjoint with join `antisymmetricSymplecticSubrep k n`. -/
theorem tracelessExterior_sup_symplecticTraceLine_eq_antisymmetric
    (hn : IsUnit (2 * n : k)) :
    tracelessExteriorSymplecticSubrep k n ⊔ symplecticTraceLine k n =
      antisymmetricSymplecticSubrep k n ∧
    Disjoint (tracelessExteriorSymplecticSubrep k n) (symplecticTraceLine k n) :=
  sup_inf_traceLine_eq_of_isCompl
    (isCompl_symplecticHarmonicTensorsSubrep_symplecticTraceLine k n hn)
    (symplecticTraceLine_le_antisymmetricSymplecticSubrep k n)

end Symplectic

/-! ### Symplectic `SymmetricPower` three-summand decomposition (`k : Type`) -/

section SymplecticSymmetricPower

variable (k : Type) [CommRing k] [Invertible (2 : k)] (n : ℕ)

omit [Invertible (2 : k)] in
private theorem symplecticFlip_eq_tensorSwap :
    symplecticFlip k n = (tensorSwap k ((Fin n ⊕ Fin n) → k)).toLinearMap := by
  apply PiTensorProduct.ext
  ext v
  simp only [LinearMap.compMultilinearMap_apply, symplecticFlip_tprod, LinearEquiv.coe_coe,
    tensorSwap_tprod]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Linear equivalence `symmetricSymplecticTensors k n ≃ₗ[k] Sym[k]^2 ((Fin n ⊕ Fin n) → k)`. -/
noncomputable def symmetricSymplecticLinearEquiv :
    symmetricSymplecticTensors k n ≃ₗ[k] Sym[k]^2 ((Fin n ⊕ Fin n) → k) :=
  LinearEquiv.ofLinearMap
    ((SymmetricPower.mk k (Fin 2) ((Fin n ⊕ Fin n) → k)).comp
      (symmetricSymplecticTensors k n).subtype)
    (LinearMap.codRestrict (symmetricSymplecticTensors k n)
      (SymmetricPower.toTensorSquare k ((Fin n ⊕ Fin n) → k)) fun w ↦ by
        rw [mem_symmetricSymplecticTensors_iff, symplecticFlip_eq_tensorSwap]
        exact LinearMap.congr_fun
          (tensorSwap_comp_symmetricPower_toTensorSquare k ((Fin n ⊕ Fin n) → k)) w)
    (SymmetricPower.mk_comp_toTensorSquare k ((Fin n ⊕ Fin n) → k))
    (LinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.subtype_apply,
        LinearMap.id_apply]
      have hz_swap : tensorSwap k ((Fin n ⊕ Fin n) → k) z = z := by
        simpa only [← LinearEquiv.coe_toLinearMap, ← symplecticFlip_eq_tensorSwap] using
          (mem_symmetricSymplecticTensors_iff k n).mp hz
      exact symmetricPower_toTensorSquare_mk_of_tensorSwap_eq k ((Fin n ⊕ Fin n) → k) hz_swap)

/-- Forward evaluation of `symmetricSymplecticLinearEquiv k n` projects via `SymmetricPower.mk`. -/
@[simp, grind =]
theorem symmetricSymplecticLinearEquiv_apply (z : symmetricSymplecticTensors k n) :
    symmetricSymplecticLinearEquiv k n z =
      SymmetricPower.mk k (Fin 2) ((Fin n ⊕ Fin n) → k)
        (z : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) := (rfl)

/-- Inverse evaluation of `symmetricSymplecticLinearEquiv k n` embeds via
`SymmetricPower.toTensorSquare`. -/
@[simp, grind =]
theorem coe_symmetricSymplecticLinearEquiv_symm_apply
    (w : SymmetricPower k (Fin 2) ((Fin n ⊕ Fin n) → k)) :
    ((symmetricSymplecticLinearEquiv k n).symm w : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) =
      SymmetricPower.toTensorSquare k ((Fin n ⊕ Fin n) → k) w := (rfl)

/-- Equivariant equivalence identifying `(symmetricSymplecticSubrep k n).toRepresentation` with
`(stdSymplecticRep k n).symmetricPower 2` when `2` is invertible in `k`. -/
noncomputable def symmetricSymplecticSubrepEquiv :
    (symmetricSymplecticSubrep k n).toRepresentation.Equiv
      ((stdSymplecticRep k n).symmetricPower 2) :=
  .mk (symmetricSymplecticLinearEquiv k n) fun g ↦
    LinearMap.ext fun z ↦ by
      let z1 : symmetricSymplecticTensors k n := z
      let gz1 : symmetricSymplecticTensors k n :=
        (symmetricSymplecticSubrep k n).toRepresentation g z
      change symmetricSymplecticLinearEquiv k n gz1 =
        ((stdSymplecticRep k n).symmetricPower 2 g) (symmetricSymplecticLinearEquiv k n z1)
      have hact : (gz1 : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) =
          (PiTensorProduct.map fun _ : Fin 2 ↦ stdSymplecticRep k n g) z1 := by
        change ((symmetricSymplecticSubrep k n).toRepresentation g z :
          ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) = _
        rw [Subrepresentation.toRepresentation_apply, LinearMap.coe_restrict_apply,
          Representation.tensorPower_apply]
      rw [symmetricSymplecticLinearEquiv_apply, symmetricSymplecticLinearEquiv_apply,
        hact, Representation.symmetricPower_apply, SymmetricPower.map_mk]

/-- Forward evaluation of `symmetricSymplecticSubrepEquiv k n` projects via `SymmetricPower.mk`. -/
@[simp, grind =]
theorem symmetricSymplecticSubrepEquiv_apply
    (z : (symmetricSymplecticSubrep k n).toSubmodule) :
    symmetricSymplecticSubrepEquiv k n z =
      SymmetricPower.mk k (Fin 2) ((Fin n ⊕ Fin n) → k)
        (z : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) := (rfl)

/-- Inverse evaluation of `symmetricSymplecticSubrepEquiv k n` embeds via
`SymmetricPower.toTensorSquare`. -/
@[simp, grind =]
theorem coe_symmetricSymplecticSubrepEquiv_symm_apply
    (w : SymmetricPower k (Fin 2) ((Fin n ⊕ Fin n) → k)) :
    ((symmetricSymplecticSubrepEquiv k n).symm w : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) =
      SymmetricPower.toTensorSquare k ((Fin n ⊕ Fin n) → k) w := (rfl)

/-- Three-summand `Sp_{2n}(k)`-decomposition of `(stdSymplecticRep k n).tensorPower 2` into
symmetric square, traceless exterior tensors, and trace line when `2` and `2 * n` are units. -/
noncomputable def stdSymplecticRepTensorSquareThreeSummandEquiv (hn : IsUnit (2 * n : k)) :
    ((stdSymplecticRep k n).tensorPower 2).Equiv
      (((stdSymplecticRep k n).symmetricPower 2).prod
        ((tracelessExteriorSymplecticSubrep k n).toRepresentation.prod
          (symplecticTraceLine k n).toRepresentation)) :=
  let htrace := Subrepresentation.equivProdOfIsCompl
    (isCompl_symplecticHarmonicTensorsSubrep_symplecticTraceLine k n hn)
  let e_sym := (harmonicSymplecticTwoEquiv k n).trans
    (repEquivProdCongr (symmetricSymplecticSubrepEquiv k n) (.refl _))
  (htrace.trans (repEquivProdCongr e_sym (.refl _))).trans (repEquivProdAssoc _ _ _)

/-- Inverse evaluation of `stdSymplecticRepTensorSquareThreeSummandEquiv` sums the symmetric
embedding, the traceless exterior summand, and the trace-line summand in `⨂[k]^2 V`. -/
@[simp, grind =]
theorem stdSymplecticRepTensorSquareThreeSummandEquiv_symm_apply (hn : IsUnit (2 * n : k))
    (t : SymmetricPower k (Fin 2) ((Fin n ⊕ Fin n) → k) ×
      ((tracelessExteriorSymplecticSubrep k n).toSubmodule ×
        (symplecticTraceLine k n).toSubmodule)) :
    (stdSymplecticRepTensorSquareThreeSummandEquiv k n hn).symm t =
      SymmetricPower.toTensorSquare k ((Fin n ⊕ Fin n) → k) t.1 +
        (t.2.1 : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) +
        (t.2.2 : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) := by
  let htrace := Subrepresentation.equivProdOfIsCompl
    (isCompl_symplecticHarmonicTensorsSubrep_symplecticTraceLine k n hn)
  let e_sym := (harmonicSymplecticTwoEquiv k n).trans
    (repEquivProdCongr (symmetricSymplecticSubrepEquiv k n) (.refl _))
  have hes : e_sym.symm (t.1, t.2.1) =
      (harmonicSymplecticTwoEquiv k n).symm
        ((symmetricSymplecticSubrepEquiv k n).symm t.1, t.2.1) := by
    change (harmonicSymplecticTwoEquiv k n).symm
      ((repEquivProdCongr (symmetricSymplecticSubrepEquiv k n) (.refl _)).symm (t.1, t.2.1)) = _
    rw [repEquivProdCongr_symm_apply]
    rfl
  change htrace.symm ((repEquivProdCongr e_sym (.refl _)).symm
    ((repEquivProdAssoc _ _ _).symm t)) = _
  rw [repEquivProdAssoc_symm_apply, repEquivProdCongr_symm_apply, hes]
  change htrace.symm
    ((harmonicSymplecticTwoEquiv k n).symm
      ((symmetricSymplecticSubrepEquiv k n).symm t.1, t.2.1), t.2.2) = _
  rw [Subrepresentation.equivProdOfIsCompl_symm_apply, harmonicSymplecticTwoEquiv_symm_apply,
    coe_symmetricSymplecticSubrepEquiv_symm_apply]

/-- Reconstructing a tensor in `⨂[k]^2 ((Fin n ⊕ Fin n) → k)` by summing the three components
produced by `stdSymplecticRepTensorSquareThreeSummandEquiv`. -/
theorem stdSymplecticRepTensorSquareThreeSummandEquiv_apply_sum (hn : IsUnit (2 * n : k))
    (x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) :
    SymmetricPower.toTensorSquare k ((Fin n ⊕ Fin n) → k)
        (stdSymplecticRepTensorSquareThreeSummandEquiv k n hn x).1 +
      ((stdSymplecticRepTensorSquareThreeSummandEquiv k n hn x).2.1 :
        ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) +
      ((stdSymplecticRepTensorSquareThreeSummandEquiv k n hn x).2.2 :
        ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) = x := by
  rw [← stdSymplecticRepTensorSquareThreeSummandEquiv_symm_apply k n hn,
    Representation.Equiv.symm_apply_apply]

end SymplecticSymmetricPower

/-! ### Symplectic dimension formulas over fields away from characteristic `2` -/

section DimensionFormulas

variable (K : Type u) [Field K] (n : ℕ)

private theorem finrank_symplecticTensorSquare :
    Module.finrank K (⨂[K]^2 ((Fin n ⊕ Fin n) → K)) = (2 * n) ^ 2 := by
  rw [Module.finrank_eq_card_basis
    (Basis.piTensorProduct fun _ : Fin 2 ↦ Pi.basisFun K (Fin n ⊕ Fin n)),
    Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  ring

private theorem symplecticFlip_eq_reindex :
    symplecticFlip K n =
      (PiTensorProduct.reindex K (fun _ : Fin 2 ↦ (Fin n ⊕ Fin n) → K)
        (Equiv.swap 0 1)).toLinearMap := by
  apply PiTensorProduct.ext
  ext v
  simp only [LinearMap.compMultilinearMap_apply, symplecticFlip_tprod, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod, Equiv.symm_swap]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem finrank_antisymmetricSymplecticTensors (h2 : (2 : K) ≠ 0) :
    Module.finrank K (antisymmetricSymplecticTensors K n) = n * (2 * n - 1) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  have hflip := symplecticFlip_eq_reindex K n
  let e : antisymmetricSymplecticTensors K n ≃ₗ[K] ⋀[K]^2 ((Fin n ⊕ Fin n) → K) :=
    LinearEquiv.ofLinearMap
      ((exteriorPower.fromTensorPower K ((Fin n ⊕ Fin n) → K) 2).comp
        (antisymmetricSymplecticTensors K n).subtype)
      (LinearMap.codRestrict (antisymmetricSymplecticTensors K n)
        (⅟(2 : K) • exteriorPower.toTensorPower K ((Fin n ⊕ Fin n) → K) 2) fun w ↦ by
          rw [mem_antisymmetricSymplecticTensors_iff, LinearMap.smul_apply, map_smul, hflip,
            LinearEquiv.coe_coe, swap_comp_exteriorPower_toTensorPower, smul_neg])
      (LinearMap.ext fun w ↦ exteriorPower_fromTensorPower_half_toTensorPower w)
      (LinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext <| by
        simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.subtype_apply,
          LinearMap.id_apply]
        exact half_exteriorPower_toTensorPower_fromTensorPower (by
          simpa only [hflip, LinearEquiv.coe_coe] using
            (mem_antisymmetricSymplecticTensors_iff K n).mp hz))
  have hcard : Module.finrank K ((Fin n ⊕ Fin n) → K) = 2 * n := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun K (Fin n ⊕ Fin n)), Fintype.card_sum,
      Fintype.card_fin]
    omega
  rw [e.finrank_eq, exteriorPower.finrank_eq, hcard, Nat.choose_two_right]
  have hdiv : 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
  rw [hdiv, Nat.mul_div_right _ (by omega)]

private theorem two_mul_add_one_add_sub_one (m : ℕ) :
    m * (2 * m + 1) + m * (2 * m - 1) = (2 * m) ^ 2 := by
  rcases m with _ | d
  · rfl
  · have hsub : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
    rw [hsub]
    ring

/-- Dimension formula `Module.finrank K (symmetricSymplecticTensors K n) = n * (2 * n + 1)`. -/
theorem finrank_symmetricSymplecticTensors (h2 : (2 : K) ≠ 0) :
    Module.finrank K (symmetricSymplecticTensors K n) = n * (2 * n + 1) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  have hcompl := Submodule.finrank_add_eq_of_isCompl
    (isCompl_symmetricSymplecticTensors_antisymmetricSymplecticTensors K n)
  rw [finrank_symplecticTensorSquare, finrank_antisymmetricSymplecticTensors K n h2] at hcompl
  have hid := two_mul_add_one_add_sub_one n
  omega

/-- Dimension formula `finrank K (tracelessExteriorSymplecticTensors K n) + 1 = n * (2 * n - 1)`. -/
theorem finrank_tracelessExteriorSymplecticTensors_add_one [NeZero n] (h2 : (2 : K) ≠ 0) :
    Module.finrank K (tracelessExteriorSymplecticTensors K n) + 1 = n * (2 * n - 1) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  have hcodim : Module.finrank K (symplecticHarmonicTensors K n 2) + 1 = (2 * n) ^ 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker (symplecticCap K n)
    rw [LinearMap.range_eq_top.mpr (symplecticCap_surjective K n), finrank_top,
      Module.finrank_self, finrank_symplecticTensorSquare,
      ← symplecticHarmonicTensors_two_eq_ker_symplecticCap] at h
    omega
  have hsup : symmetricSymplecticTensors K n ⊔ tracelessExteriorSymplecticTensors K n =
      symplecticHarmonicTensors K n 2 := by
    simpa only [Subrepresentation.toSubmodule_sup, symmetricSymplecticSubrep_toSubmodule,
      tracelessExteriorSymplecticSubrep_toSubmodule,
      symplecticHarmonicTensorsSubrep_toSubmodule] using
      congrArg Subrepresentation.toSubmodule
        (symmetric_sup_tracelessExterior_eq_symplecticHarmonicTensorsSubrep K n)
  have hinf : symmetricSymplecticTensors K n ⊓ tracelessExteriorSymplecticTensors K n = ⊥ :=
    ((isCompl_symmetricSymplecticTensors_antisymmetricSymplecticTensors K n).disjoint.mono_right
      inf_le_right).eq_bot
  have hharm := Submodule.finrank_sup_add_finrank_inf_eq
    (symmetricSymplecticTensors K n) (tracelessExteriorSymplecticTensors K n)
  rw [hsup, hinf, finrank_bot, add_zero, finrank_symmetricSymplecticTensors K n h2] at hharm
  have hid := two_mul_add_one_add_sub_one n
  omega

end DimensionFormulas

example :
    Module.finrank ℚ (symmetricSymplecticTensors ℚ 2) = 10 ∧
      Module.finrank ℚ (tracelessExteriorSymplecticTensors ℚ 2) = 5 ∧
      Nonempty (((stdSymplecticRep ℚ 2).tensorPower 2).Equiv
        (((stdSymplecticRep ℚ 2).symmetricPower 2).prod
          ((tracelessExteriorSymplecticSubrep ℚ 2).toRepresentation.prod
            (symplecticTraceLine ℚ 2).toRepresentation))) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have hs := finrank_symmetricSymplecticTensors ℚ 2 (by norm_num)
  have ha := finrank_tracelessExteriorSymplecticTensors_add_one ℚ 2 (by norm_num)
  refine ⟨by omega, by omega, ⟨stdSymplecticRepTensorSquareThreeSummandEquiv ℚ 2 ?_⟩⟩
  norm_num

end PaperLib.ClassicalGroups.BrauerTwoStrand

end
