module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic
public import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Finite Hermitian Geometry, Isotropic Counts, and Unitary Orbit Transitivity

This module develops the finite Hermitian geometry of coordinate spaces `Fin n → E` over a finite
field `E` equipped with a quadratic involution `σ : E →+* E` (`FiniteField.IsQuadraticInvolution σ`,
with fixed subfield `K := σ.eqLocusField (RingHom.id E)` of cardinality `q = Nat.card K` and
`Nat.card E = q ^ 2`) with respect to the canonical `σ`-sesquilinear form `σ.sesquilinearForm`:

1. **Hermitian relative-norm form and Galois-dual geometry**:
   defines `PaperLib.QuantumCoding.hermitianNorm` (`∑ j, σ.relNorm hσ (u j)` valued in `K`),
   connects it to `RingHom.sesquilinearForm` and `RingEquiv.galoisDual`, proves the Witt-index
   dimension bound `Module.finrank E M ≤ n / 2` for totally isotropic subspaces
   `M ≤ σ_equiv.galoisDual M`, and characterizes isotropic vectors in `σ_equiv.galoisDual M` at
   maximal dimension `n / 2` (`(v ∈ σ_equiv.galoisDual M ∧ σ.sesquilinearForm v v = 0) ↔ v ∈ M`).
2. **Scale-invariant projective subsets and isotropic projective points**:
   establishes the general unit-fiber formula
   `Nat.card {v : V // v ≠ 0 ∧ P v} = Nat.card {p : ℙ E V // P p.rep} * (Nat.card E - 1)` for
   scale-invariant predicates on `V`, introduces `PaperLib.QuantumCoding.IsIsotropicProj`, and
   computes the projective point count of any linear subspace `M ≤ Fin n → E`.
3. **Exact isotropic vector and projective counts over finite fields**:
   establishes constancy of nonzero `hermitianNorm` fibers via `relNorm_surjective`, derives the
   recurrence `a_{n + 1} = (q + 1) * q ^ (2 * n) - q * a_n` for zero-norm vector counts, and proves
   the closed-form formulas for isotropic and nonzero isotropic vectors
   `((q : ℤ) ^ n - (-1) ^ n) * ((q : ℤ) ^ (n - 1) + (-1) ^ n)` as well as for isotropic and
   non-isotropic points of `ℙ E (Fin n → E)` (both uniformly over `ℤ` and in even/odd `ℕ` forms).
4. **Unitary reflections and unitary transitivity**:
   defines `PaperLib.QuantumCoding.IsHermitianUnitary` and explicit involutive reflections
   `PaperLib.QuantumCoding.hermitianReflection`, proves covariance of `RingEquiv.galoisDual` under
   unitary equivalences, and establishes unitary transitivity on nonzero vectors of equal Hermitian
   norm (`PaperLib.QuantumCoding.exists_hermitianUnitary_map_eq`) and on both the isotropic and
   non-isotropic loci in `ℙ E (Fin n → E)`.
5. **Maximal totally isotropic subspaces and concrete `GaloisField 2 2` witnesses**:
   constructs explicit `(n / 2)`-dimensional totally isotropic subspaces by coordinate pairing via
   an element of relative norm `-1` (`PaperLib.QuantumCoding.exists_maximal_isotropic_subspace`),
   and verifies concrete isotropic counts on `GaloisField 2 2`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `PaperLib.QuantumCoding.hermitianNorm`, `PaperLib.QuantumCoding.IsIsotropicProj`.
* `PaperLib.QuantumCoding.finrank_le_half_of_le_galoisDual`,
  `PaperLib.QuantumCoding.mem_galoisDual_and_sesquilinearForm_self_eq_zero_iff`.
* `PaperLib.QuantumCoding.intCast_natCard_sesquilinearForm_self_eq_zero`,
  `PaperLib.QuantumCoding.intCast_natCard_nonzero_isotropic_vectors`,
  `PaperLib.QuantumCoding.natCard_isotropicProj_mul_of_even`,
  `PaperLib.QuantumCoding.natCard_isotropicProj_mul_of_odd`,
  `PaperLib.QuantumCoding.natCard_nonisotropicProj_mul_of_even`,
  `PaperLib.QuantumCoding.natCard_nonisotropicProj_mul_of_odd`.
* `PaperLib.QuantumCoding.IsHermitianUnitary`, `PaperLib.QuantumCoding.hermitianReflection`,
  `PaperLib.QuantumCoding.exists_hermitianUnitary_map_eq`,
  `PaperLib.QuantumCoding.exists_hermitianUnitary_projectivization_map_eq_of_isotropic`,
  `PaperLib.QuantumCoding.exists_hermitianUnitary_projectivization_map_eq_of_nonisotropic`.
* `PaperLib.QuantumCoding.exists_maximal_isotropic_subspace`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace PaperLib.QuantumCoding

/-! ### 1. Hermitian Norm and Maximal Isotropic Radical Geometry -/

section HermitianInner

variable {E ι : Type*}

/-- The Hermitian norm `∑ j, σ.relNorm hσ (u j)` of `u : ι → E`, valued in the fixed subfield
`σ.eqLocusField (RingHom.id E)`. -/
def hermitianNorm [Field E] [Fintype ι] (σ : E →+* E) (hσ : Function.Involutive σ)
    (u : ι → E) : σ.eqLocusField (RingHom.id E) :=
  ∑ j : ι, σ.relNorm hσ (u j)

/-- Definitional formula for `PaperLib.QuantumCoding.hermitianNorm`. -/
theorem hermitianNorm_def [Field E] [Fintype ι] (σ : E →+* E) (hσ : Function.Involutive σ)
    (u : ι → E) :
    hermitianNorm σ hσ u = ∑ j : ι, σ.relNorm hσ (u j) := by rfl

@[simp, grind =]
theorem coe_hermitianNorm [Field E] [Fintype ι] (σ : E →+* E) (hσ : Function.Involutive σ)
    (u : ι → E) :
    (hermitianNorm σ hσ u : E) = σ.sesquilinearForm u u := by
  simp [hermitianNorm_def]

@[simp]
theorem hermitianNorm_zero [Field E] [Fintype ι] (σ : E →+* E) (hσ : Function.Involutive σ) :
    hermitianNorm σ hσ (0 : ι → E) = 0 := by
  simp [hermitianNorm_def]

@[simp]
theorem hermitianNorm_eq_zero_iff [Field E] [Fintype ι] (σ : E →+* E)
    (hσ : Function.Involutive σ) (u : ι → E) :
    hermitianNorm σ hσ u = 0 ↔ σ.sesquilinearForm u u = 0 := by
  rw [← ZeroMemClass.coe_eq_zero, coe_hermitianNorm]

theorem hermitianNorm_smul [Field E] [Fintype ι] (σ : E →+* E) (hσ : Function.Involutive σ)
    (c : E) (u : ι → E) :
    hermitianNorm σ hσ (c • u) = σ.relNorm hσ c * hermitianNorm σ hσ u := by
  ext
  rw [Subfield.coe_mul, coe_hermitianNorm, RingHom.coe_relNorm_apply, coe_hermitianNorm]
  simp only [map_smul, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul]
  ring

theorem le_galoisDual_eqLocusFieldAlgEquiv_comm [Field E] [Fintype ι] {σ : E →+* E}
    (hσ : Function.Involutive σ) {C D : Submodule E (ι → E)} :
    C ≤ (σ.eqLocusFieldAlgEquiv hσ : E ≃+* E).galoisDual D ↔
      D ≤ (σ.eqLocusFieldAlgEquiv hσ : E ≃+* E).galoisDual C := by
  let σ' : E ≃+* E := σ.eqLocusFieldAlgEquiv hσ
  exact ⟨fun h ↦ (σ'.le_galoisDual_galoisDual hσ D).trans (σ'.galoisDual_antitone h),
    fun h ↦ (σ'.le_galoisDual_galoisDual hσ C).trans (σ'.galoisDual_antitone h)⟩

/-- Witt-index upper bound: every Hermitian self-orthogonal (`M ≤ M^{\perp_h}`) subspace of
`Fin n → E` has `E`-dimension at most `n / 2`. -/
theorem finrank_le_half_of_le_galoisDual [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {n : ℕ} (M : Submodule E (Fin n → E))
    (hM : M ≤ (σ.eqLocusFieldAlgEquiv hσ : E ≃+* E).galoisDual M) :
    Module.finrank E M ≤ n / 2 := by
  have hsum := RingEquiv.finrank_add_finrank_galoisDual
    (σ.eqLocusFieldAlgEquiv hσ : E ≃+* E) M
  rw [Fintype.card_fin] at hsum
  have hle : Module.finrank E M ≤
      Module.finrank E ((σ.eqLocusFieldAlgEquiv hσ : E ≃+* E).galoisDual M) :=
    Submodule.finrank_mono hM
  omega

/-- When `n` is even, any `(n / 2)`-dimensional totally isotropic subspace `M ≤ Fin n → E` is
Hermitian self-dual (`M^{\perp_h} = M`). -/
theorem galoisDual_eq_self_of_even_of_finrank_eq_half [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {n : ℕ} (hn : Even n) (M : Submodule E (Fin n → E))
    (hM : M ≤ (σ.eqLocusFieldAlgEquiv hσ : E ≃+* E).galoisDual M)
    (hdim : Module.finrank E M = n / 2) :
    (σ.eqLocusFieldAlgEquiv hσ : E ≃+* E).galoisDual M = M := by
  have hsum := RingEquiv.finrank_add_finrank_galoisDual
    (σ.eqLocusFieldAlgEquiv hσ : E ≃+* E) M
  rw [Fintype.card_fin] at hsum
  obtain ⟨m, rfl⟩ := hn
  have h2m : (m + m) / 2 = m := by omega
  refine (Submodule.eq_of_le_of_finrank_eq hM ?_).symm
  omega

/-- For any `(n / 2)`-dimensional totally isotropic subspace `M ≤ Fin n → E` (whether `n` is even
or odd), the isotropic vectors inside `M^{\perp_h}` are precisely the elements of `M`. -/
theorem mem_galoisDual_and_sesquilinearForm_self_eq_zero_iff [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {n : ℕ} (M : Submodule E (Fin n → E))
    (hM : M ≤ (σ.eqLocusFieldAlgEquiv hσ : E ≃+* E).galoisDual M)
    (hdim : Module.finrank E M = n / 2) (v : Fin n → E) :
    (v ∈ (σ.eqLocusFieldAlgEquiv hσ : E ≃+* E).galoisDual M ∧ σ.sesquilinearForm v v = 0) ↔
      v ∈ M := by
  refine ⟨fun ⟨hv_orth, hv_iso⟩ ↦ ?_, fun hv ↦ ⟨hM hv, ?_⟩⟩
  · by_contra hv_notMem
    let M' : Submodule E (Fin n → E) := M ⊔ Submodule.span E {v}
    have hv_ne : v ≠ 0 := fun h0 ↦ hv_notMem (h0 ▸ M.zero_mem)
    have hdisj : Disjoint M (Submodule.span E {v}) := by
      rw [Submodule.disjoint_def]
      intro x hxM hxspan
      rw [Submodule.mem_span_singleton] at hxspan
      obtain ⟨c, rfl⟩ := hxspan
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · exact False.elim (hv_notMem ((Submodule.smul_mem_iff M hc).mp hxM))
    have hdim_M' : Module.finrank E M' = n / 2 + 1 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq M (Submodule.span E {v})
      rw [hdisj.eq_bot, finrank_bot, add_zero, hdim, finrank_span_singleton hv_ne] at hsup
      exact hsup
    have hM'_iso : M' ≤ (σ.eqLocusFieldAlgEquiv hσ : E ≃+* E).galoisDual M' := by
      rw [RingEquiv.galoisDual_sup]
      have hv_span : Submodule.span E {v} ≤
          (σ.eqLocusFieldAlgEquiv hσ : E ≃+* E).galoisDual M :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_orth)
      refine sup_le (le_inf hM ((le_galoisDual_eqLocusFieldAlgEquiv_comm hσ).mpr hv_span))
        (le_inf hv_span (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
      rw [SetLike.mem_coe, RingEquiv.galoisDual_def, Submodule.mem_orthogonalBilin_span]
      rintro _ rfl
      exact hv_iso
    have hle := finrank_le_half_of_le_galoisDual hσ M' hM'_iso
    omega
  · have hv_mem := hM hv
    rw [RingEquiv.galoisDual_def, Submodule.mem_orthogonalBilin] at hv_mem
    exact hv_mem v hv

end HermitianInner

/-! ### 2. Scale-Invariant Subsets of Projective Space and Isotropic Projective Points -/

section ProjectiveFibers

private lemma projectivization_mk_congr {E V : Type*} [DivisionRing E] [AddCommGroup V]
    [Module E V] {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) (h : u = v) :
    Projectivization.mk E u hu = Projectivization.mk E v hv := by
  subst h
  rfl

/-- A scale-invariant predicate on `V` agrees on any nonzero vector and its canonical projective
representative. -/
theorem scaleInvariant_rep_iff {E V : Type*} [DivisionRing E] [AddCommGroup V] [Module E V]
    {P : V → Prop} (hP : ∀ (a : Eˣ) (v : V), P ((a : E) • v) ↔ P v) {v : V} (hv : v ≠ 0) :
    P (Projectivization.mk E v hv).rep ↔ P v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E v hv
  rw [← ha, Units.smul_def]
  exact hP a v

/-- Unit-fiber cardinality formula for scale-invariant subsets of `V \ {0}` over a finite field:
nonzero vectors satisfying `P` partition into fibers of size `|E| - 1` over
`{p : ℙ E V // P p.rep}`. -/
theorem natCard_ne_zero_and_eq_mul_projectivization {E V : Type*} [Field E] [Finite E]
    [AddCommGroup V] [Module E V] {P : V → Prop}
    (hP : ∀ (a : Eˣ) (v : V), P ((a : E) • v) ↔ P v) :
    Nat.card {v : V // v ≠ 0 ∧ P v} =
      Nat.card {p : ℙ E V // P p.rep} * (Nat.card E - 1) := by
  let f : {p : ℙ E V // P p.rep} × Eˣ → {v : V // v ≠ 0 ∧ P v} :=
    fun ⟨⟨p, hp⟩, a⟩ ↦
      ⟨(a : E) • p.rep, smul_ne_zero a.ne_zero p.rep_ne_zero, (hP a p.rep).mpr hp⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨p₁, hp₁⟩, a₁⟩ ⟨⟨p₂, hp₂⟩, a₂⟩ heq
      have hval : (a₁ : E) • p₁.rep = (a₂ : E) • p₂.rep := congrArg Subtype.val heq
      have hmk₁ : Projectivization.mk E ((a₁ : E) • p₁.rep)
          (smul_ne_zero a₁.ne_zero p₁.rep_ne_zero) = p₁ := by
        rw [← Projectivization.mk_rep p₁, Projectivization.mk_eq_mk_iff']
        exact ⟨(a₁ : E), by simp [Projectivization.mk_rep]⟩
      have hmk₂ : Projectivization.mk E ((a₂ : E) • p₂.rep)
          (smul_ne_zero a₂.ne_zero p₂.rep_ne_zero) = p₂ := by
        rw [← Projectivization.mk_rep p₂, Projectivization.mk_eq_mk_iff']
        exact ⟨(a₂ : E), by simp [Projectivization.mk_rep]⟩
      have hp_eq : p₁ = p₂ := by
        rw [← hmk₁, ← hmk₂]
        exact projectivization_mk_congr _ _ hval
      subst hp_eq
      have ha_eq : (a₁ : E) = (a₂ : E) := smul_left_injective E p₁.rep_ne_zero hval
      exact Prod.ext rfl (Units.ext ha_eq)
    · rintro ⟨v, hv, hpv⟩
      let p : ℙ E V := Projectivization.mk E v hv
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep E v hv
      have hp : P p.rep := by
        change P (Projectivization.mk E v hv).rep
        rw [← hu, Units.smul_def]
        exact (hP u v).mpr hpv
      refine ⟨(⟨p, hp⟩, u⁻¹), Subtype.ext ?_⟩
      change (↑u⁻¹ : E) • (Projectivization.mk E v hv).rep = v
      rw [← hu, Units.smul_def, Units.val_inv_eq_inv_val, inv_smul_smul₀ u.ne_zero]
  classical
  let _ := Fintype.ofFinite E
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod]
  congr 1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]

/-- Projective point cardinality of any `E`-subspace `M ≤ Fin n → E`. -/
theorem natCard_projectivization_mem_submodule_mul {E : Type*} [Field E] [Finite E] {n : ℕ}
    (M : Submodule E (Fin n → E)) :
    Nat.card {p : ℙ E (Fin n → E) // p.rep ∈ M} * (Nat.card E - 1) =
      Nat.card E ^ Module.finrank E M - 1 := by
  have hscale : ∀ (a : Eˣ) (v : Fin n → E), (a : E) • v ∈ M ↔ v ∈ M :=
    fun a v ↦ M.smul_mem_iff a.ne_zero
  rw [← natCard_ne_zero_and_eq_mul_projectivization hscale]
  have heq : {v : Fin n → E // v ≠ 0 ∧ v ∈ M} ≃ {x : M // x ≠ 0} :=
    { toFun := fun ⟨v, hv, hm⟩ ↦ ⟨⟨v, hm⟩, fun h0 ↦ hv (congrArg Subtype.val h0)⟩
      invFun := fun ⟨⟨v, hm⟩, hv⟩ ↦ ⟨v, fun h0 ↦ hv (Subtype.ext h0), hm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  classical
  let _ := Fintype.ofFinite M
  have hcardM : Fintype.card {x : M // x ≠ 0} = Fintype.card M - 1 := by simp
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, hcardM,
    ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := E) (V := M)]

/-- Predicate characterizing Hermitian-isotropic projective points `[v] ∈ ℙ E (ι → E)`. -/
def IsIsotropicProj {E ι : Type*} [Field E] [Fintype ι] (σ : E →+* E)
    (p : ℙ E (ι → E)) : Prop :=
  σ.sesquilinearForm p.rep p.rep = 0

/-- Definitional formula for `PaperLib.QuantumCoding.IsIsotropicProj`. -/
theorem isIsotropicProj_def {E ι : Type*} [Field E] [Fintype ι] (σ : E →+* E)
    (p : ℙ E (ι → E)) :
    IsIsotropicProj σ p ↔ σ.sesquilinearForm p.rep p.rep = 0 := by rfl

@[simp, grind =]
theorem isIsotropicProj_mk {E ι : Type*} [Field E] [Fintype ι] (σ : E →+* E)
    {v : ι → E} (hv : v ≠ 0) :
    IsIsotropicProj σ (Projectivization.mk E v hv) ↔ σ.sesquilinearForm v v = 0 := by
  refine scaleInvariant_rep_iff (P := fun w ↦ σ.sesquilinearForm w w = 0) ?_ hv
  intro a w
  simp only [map_smul, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul, ← mul_assoc]
  have hne : σ (a : E) * (a : E) ≠ 0 :=
    mul_ne_zero ((map_ne_zero σ).mpr a.ne_zero) a.ne_zero
  exact mul_eq_zero_iff_left hne

end ProjectiveFibers

/-! ### 3. Exact Isotropic Vector and Projective Point Counts over Finite Fields -/

section IsotropicCounts

variable {E : Type*} [Field E] [Finite E] {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ]

/-- Every nonzero `hermitianNorm` fiber in `Fin n → E` has the same cardinality as the unit-norm
fiber `{v : Fin n → E // hermitianNorm σ hσ.involutive v = 1}`. -/
theorem natCard_hermitianNorm_fiber_eq_of_ne_zero (n : ℕ)
    {c : σ.eqLocusField (RingHom.id E)} (hc : c ≠ 0) :
    Nat.card {v : Fin n → E // hermitianNorm σ hσ.involutive v = c} =
      Nat.card {v : Fin n → E // hermitianNorm σ hσ.involutive v = 1} := by
  obtain ⟨a, ha⟩ := FiniteField.IsQuadraticInvolution.relNorm_surjective (σ := σ) c
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha
    exact hc ha.symm
  refine (Nat.card_congr
    { toFun := fun ⟨v, hv⟩ ↦ ⟨a • v, by rw [hermitianNorm_smul, ha, hv, mul_one]⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨a⁻¹ • w, by
        rw [hermitianNorm_smul, map_inv₀, ha, hw, inv_mul_cancel₀ hc]⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (inv_smul_smul₀ ha_ne v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (smul_inv_smul₀ ha_ne w) }).symm

private lemma natCard_hermitianNorm_zero_add_mul (n : ℕ) :
    let q := Nat.card (σ.eqLocusField (RingHom.id E))
    Nat.card {v : Fin n → E // hermitianNorm σ hσ.involutive v = 0} +
      (q - 1) * Nat.card {v : Fin n → E // hermitianNorm σ hσ.involutive v = 1} =
      q ^ (2 * n) := by
  dsimp only
  classical
  let K := σ.eqLocusField (RingHom.id E)
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite E
  let a₀ := Nat.card {v : Fin n → E // hermitianNorm σ hσ.involutive v = 0}
  let b₀ := Nat.card {v : Fin n → E // hermitianNorm σ hσ.involutive v = 1}
  have htot : Fintype.card (Fin n → E) = Nat.card K ^ (2 * n) := by
    rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ), ← pow_mul]
  have hpart : Fintype.card (Fin n → E) =
      ∑ c : K, Fintype.card {v : Fin n → E // hermitianNorm σ hσ.involutive v = c} := by
    simpa [Fintype.card_subtype] using
      (Finset.card_eq_sum_card_fiberwise
        (f := fun v : Fin n → E ↦ hermitianNorm σ hσ.involutive v)
        (s := Finset.univ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))] at hpart
  have ha₀ : Fintype.card {v : Fin n → E // hermitianNorm σ hσ.involutive v = 0} = a₀ :=
    (Nat.card_eq_fintype_card).symm
  have herase : ∑ c ∈ (Finset.univ : Finset K).erase 0,
      Fintype.card {v : Fin n → E // hermitianNorm σ hσ.involutive v = c} =
      (Nat.card K - 1) * b₀ := by
    have hcongr : ∀ c ∈ (Finset.univ : Finset K).erase 0,
        Fintype.card {v : Fin n → E // hermitianNorm σ hσ.involutive v = c} = b₀ := by
      intro c hc
      rw [← Nat.card_eq_fintype_card]
      exact natCard_hermitianNorm_fiber_eq_of_ne_zero n (Finset.ne_of_mem_erase hc)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  rw [ha₀, herase] at hpart
  exact hpart.symm.trans htot

private lemma intCast_natCard_hermitianNorm_zero_succ (n : ℕ) :
    let q : ℤ := Nat.card (σ.eqLocusField (RingHom.id E))
    (Nat.card {v : Fin (n + 1) → E // hermitianNorm σ hσ.involutive v = 0} : ℤ) =
      (q + 1) * q ^ (2 * n) -
        q * (Nat.card {v : Fin n → E // hermitianNorm σ hσ.involutive v = 0} : ℤ) := by
  dsimp only
  classical
  let K := σ.eqLocusField (RingHom.id E)
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite E
  set qN := Nat.card K
  set a_n := Nat.card {v : Fin n → E // hermitianNorm σ hσ.involutive v = 0}
  set b_n := Nat.card {v : Fin n → E // hermitianNorm σ hσ.involutive v = 1}
  have hcons_norm : ∀ (x : E) (w : Fin n → E),
      hermitianNorm σ hσ.involutive (Fin.cons x w) =
        σ.relNorm hσ.involutive x + hermitianNorm σ hσ.involutive w := by
    intro x w
    simp [hermitianNorm_def, Fin.sum_univ_succ]
  let e₁ : {v : Fin (n + 1) → E // hermitianNorm σ hσ.involutive v = 0} ≃
      {p : E × (Fin n → E) //
        hermitianNorm σ hσ.involutive p.2 = -σ.relNorm hσ.involutive p.1} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨(v 0, Fin.tail v), by
        have hv' : σ.relNorm hσ.involutive (v 0) +
            hermitianNorm σ hσ.involutive (Fin.tail v) = 0 := by
          rw [← hcons_norm, Fin.cons_self_tail]
          exact hv
        exact eq_neg_of_add_eq_zero_right hv'⟩
      invFun := fun ⟨⟨x, w⟩, hw⟩ ↦ ⟨Fin.cons x w, by
        rw [hcons_norm, hw, add_neg_cancel]⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (Fin.cons_self_tail v)
      right_inv := fun ⟨⟨x, w⟩, _⟩ ↦ by
        apply Subtype.ext
        apply Prod.ext
        · simp
        · ext i; simp }
  let e₂ := e₁.trans (Equiv.subtypeProdEquivSigmaSubtype
    (fun (x : E) (w : Fin n → E) ↦
      hermitianNorm σ hσ.involutive w = -σ.relNorm hσ.involutive x))
  have hstep : Nat.card {v : Fin (n + 1) → E // hermitianNorm σ hσ.involutive v = 0} =
      a_n + (qN ^ 2 - 1) * b_n := by
    rw [Nat.card_congr e₂, Nat.card_eq_fintype_card, Fintype.card_sigma,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : E))]
    have h0 : Fintype.card {w : Fin n → E //
        hermitianNorm σ hσ.involutive w = -σ.relNorm hσ.involutive 0} = a_n := by
      simp [a_n, Nat.card_eq_fintype_card]
    have hne : ∑ x ∈ (Finset.univ : Finset E).erase 0,
        Fintype.card {w : Fin n → E //
          hermitianNorm σ hσ.involutive w = -σ.relNorm hσ.involutive x} =
        (qN ^ 2 - 1) * b_n := by
      have hcongr : ∀ x ∈ (Finset.univ : Finset E).erase 0,
          Fintype.card {w : Fin n → E //
            hermitianNorm σ hσ.involutive w = -σ.relNorm hσ.involutive x} = b_n := by
        intro x hx
        have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
        have hnx : -σ.relNorm hσ.involutive x ≠ 0 :=
          neg_ne_zero.mpr ((RingHom.relNorm_eq_zero_iff σ hσ.involutive).not.mpr hx0)
        rw [← Nat.card_eq_fintype_card]
        exact natCard_hermitianNorm_fiber_eq_of_ne_zero n hnx
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card,
        FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ),
        smul_eq_mul]
    rw [h0, hne]
  have hpart := natCard_hermitianNorm_zero_add_mul (σ := σ) n
  change a_n + (qN - 1) * b_n = qN ^ (2 * n) at hpart
  have hq : 1 < qN := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  have hpartZ : (a_n : ℤ) + ((qN : ℤ) - 1) * (b_n : ℤ) = (qN : ℤ) ^ (2 * n) := by
    zify [show 1 ≤ qN by omega] at hpart
    exact hpart
  have hstepZ : (Nat.card {v : Fin (n + 1) → E // hermitianNorm σ hσ.involutive v = 0} : ℤ) =
      (a_n : ℤ) + ((qN : ℤ) ^ 2 - 1) * (b_n : ℤ) := by
    zify [show 1 ≤ qN ^ 2 by nlinarith] at hstep
    exact hstep
  rw [hstepZ]
  linear_combination ((qN : ℤ) + 1) * hpartZ

/-- Closed-form count of Hermitian-isotropic vectors
`{v : Fin n → E // σ.sesquilinearForm v v = 0}` for `n ≥ 1`, valued in `ℤ`. -/
theorem intCast_natCard_sesquilinearForm_self_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    let q : ℤ := Nat.card (σ.eqLocusField (RingHom.id E))
    (Nat.card {v : Fin n → E // σ.sesquilinearForm v v = 0} : ℤ) =
      q ^ (2 * n - 1) + (-1 : ℤ) ^ n * (q - 1) * q ^ (n - 1) := by
  dsimp only
  have heq : ∀ m, Nat.card {v : Fin m → E // σ.sesquilinearForm v v = 0} =
      Nat.card {v : Fin m → E // hermitianNorm σ hσ.involutive v = 0} := fun m ↦
    Nat.card_congr
      (Equiv.subtypeEquivRight fun v ↦ (hermitianNorm_eq_zero_iff σ hσ.involutive v).symm)
  rw [heq]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    have ha0 : Nat.card {v : Fin 0 → E // hermitianNorm σ hσ.involutive v = 0} = 1 := by
      have : Unique {v : Fin 0 → E // hermitianNorm σ hσ.involutive v = 0} :=
        { default := ⟨0, hermitianNorm_zero σ hσ.involutive⟩
          uniq := fun ⟨v, _⟩ ↦ Subtype.ext (Subsingleton.elim v 0) }
      exact Nat.card_unique
    have hrec := intCast_natCard_hermitianNorm_zero_succ (σ := σ) 0
    dsimp only at hrec
    rw [ha0] at hrec
    set q : ℤ := (Nat.card (σ.eqLocusField (RingHom.id E)) : ℤ)
    calc (Nat.card {v : Fin 1 → E // hermitianNorm σ hσ.involutive v = 0} : ℤ)
        = (q + 1) * q ^ (2 * 0) - q * (1 : ℕ) := hrec
      _ = q ^ (2 * (0 + 1) - 1) + (-1 : ℤ) ^ (0 + 1) * (q - 1) * q ^ (0 + 1 - 1) := by
          norm_num
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have ih' := ih hm1
    have hrec := intCast_natCard_hermitianNorm_zero_succ (σ := σ) (m + 1)
    dsimp only at hrec
    set q : ℤ := (Nat.card (σ.eqLocusField (RingHom.id E)) : ℤ)
    rw [hrec, ih']
    have h1 : 2 * (m + 1) = (2 * (m + 1) - 1) + 1 := by omega
    have h2 : 2 * (m + 2) - 1 = 2 * (m + 1) + 1 := by omega
    have h3 : (m + 1 - 1) + 1 = m + 1 := by omega
    have h4 : m + 2 - 1 = m + 1 := by omega
    rw [h2, h4]
    calc (q + 1) * q ^ (2 * (m + 1)) -
          q * (q ^ (2 * (m + 1) - 1) + (-1) ^ (m + 1) * (q - 1) * q ^ (m + 1 - 1))
        = (q + 1) * q ^ (2 * (m + 1)) - q ^ ((2 * (m + 1) - 1) + 1) -
            (-1) ^ (m + 1) * (q - 1) * q ^ ((m + 1 - 1) + 1) := by
          simp only [pow_succ]
          ring
      _ = q ^ (2 * (m + 1) + 1) + (-1) ^ (m + 2) * (q - 1) * q ^ (m + 1) := by
          rw [← h1, h3, pow_succ q (2 * (m + 1)), pow_succ (-1 : ℤ) (m + 1)]
          ring

/-- Exact count of nonzero Hermitian-isotropic vectors in `Fin n → E` (`n ≥ 1`):
`I_1(n) = (q ^ n - (-1) ^ n) * (q ^ (n - 1) + (-1) ^ n)`. -/
theorem intCast_natCard_nonzero_isotropic_vectors {n : ℕ} (hn : 1 ≤ n) :
    let q : ℤ := Nat.card (σ.eqLocusField (RingHom.id E))
    (Nat.card {v : Fin n → E // v ≠ 0 ∧ σ.sesquilinearForm v v = 0} : ℤ) =
      (q ^ n - (-1 : ℤ) ^ n) * (q ^ (n - 1) + (-1 : ℤ) ^ n) := by
  dsimp only
  classical
  let _ := Fintype.ofFinite E
  have hsub : Nat.card {v : Fin n → E // σ.sesquilinearForm v v = 0} =
      Nat.card {v : Fin n → E // v ≠ 0 ∧ σ.sesquilinearForm v v = 0} + 1 := by
    let S := (Finset.univ : Finset (Fin n → E)).filter fun v ↦ σ.sesquilinearForm v v = 0
    have h0 : (0 : Fin n → E) ∈ S := by simp [S]
    have hcardS : S.card = Nat.card {v : Fin n → E // σ.sesquilinearForm v v = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcardErase : (S.erase 0).card =
        Nat.card {v : Fin n → E // v ≠ 0 ∧ σ.sesquilinearForm v v = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext v
      simp [S, and_comm]
    have her := Finset.card_erase_add_one h0
    omega
  have htot := intCast_natCard_sesquilinearForm_self_eq_zero (σ := σ) hn
  dsimp only at htot
  set q : ℤ := (Nat.card (σ.eqLocusField (RingHom.id E)) : ℤ)
  have hcast : (Nat.card {v : Fin n → E // v ≠ 0 ∧ σ.sesquilinearForm v v = 0} : ℤ) =
      (Nat.card {v : Fin n → E // σ.sesquilinearForm v v = 0} : ℤ) - 1 := by omega
  rw [hcast, htot]
  have hn1 : (n - 1) + 1 = n := by omega
  have hn2 : n + (n - 1) = 2 * n - 1 := by omega
  have hsign : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
  calc q ^ (2 * n - 1) + (-1 : ℤ) ^ n * (q - 1) * q ^ (n - 1) - 1
      = q ^ (n + (n - 1)) + (-1 : ℤ) ^ n * q ^ ((n - 1) + 1) -
          (-1 : ℤ) ^ n * q ^ (n - 1) - (-1 : ℤ) ^ n * (-1 : ℤ) ^ n := by
        rw [hn2, hsign, pow_succ q (n - 1)]
        ring
    _ = (q ^ n - (-1 : ℤ) ^ n) * (q ^ (n - 1) + (-1 : ℤ) ^ n) := by
        rw [hn1, pow_add]
        ring

/-- Product formula in `ℤ` for the cardinality of the Hermitian-isotropic projective quadric
`{p : ℙ E (Fin n → E) // IsIsotropicProj σ p}` (`n ≥ 1`). -/
theorem intCast_natCard_isotropicProj_mul {n : ℕ} (hn : 1 ≤ n) :
    let q : ℤ := Nat.card (σ.eqLocusField (RingHom.id E))
    (Nat.card {p : ℙ E (Fin n → E) // IsIsotropicProj σ p} : ℤ) * (q ^ 2 - 1) =
      (q ^ n - (-1 : ℤ) ^ n) * (q ^ (n - 1) + (-1 : ℤ) ^ n) := by
  dsimp only
  have hscale : ∀ (a : Eˣ) (v : Fin n → E),
      σ.sesquilinearForm ((a : E) • v) ((a : E) • v) = 0 ↔ σ.sesquilinearForm v v = 0 := by
    intro a v
    simp only [map_smul, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul, ← mul_assoc]
    exact mul_eq_zero_iff_left (mul_ne_zero ((map_ne_zero σ).mpr a.ne_zero) a.ne_zero)
  have hfib := natCard_ne_zero_and_eq_mul_projectivization
    (P := fun v : Fin n → E ↦ σ.sesquilinearForm v v = 0) hscale
  rw [FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ)] at hfib
  have hq : 1 < Nat.card (σ.eqLocusField (RingHom.id E)) :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  have hfibZ : (Nat.card {v : Fin n → E // v ≠ 0 ∧ σ.sesquilinearForm v v = 0} : ℤ) =
      (Nat.card {p : ℙ E (Fin n → E) // IsIsotropicProj σ p} : ℤ) *
        ((Nat.card (σ.eqLocusField (RingHom.id E)) : ℤ) ^ 2 - 1) := by
    change _ = (Nat.card {p : ℙ E (Fin n → E) // σ.sesquilinearForm p.rep p.rep = 0} : ℤ) * _
    zify [show 1 ≤ Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 by nlinarith] at hfib
    exact hfib
  rw [← hfibZ]
  exact intCast_natCard_nonzero_isotropic_vectors (σ := σ) hn

/-- Product formula in `ℤ` for the cardinality of the non-isotropic projective complement
`{p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p}` (`n ≥ 1`). -/
theorem intCast_natCard_nonisotropicProj_mul {n : ℕ} (hn : 1 ≤ n) :
    let q : ℤ := Nat.card (σ.eqLocusField (RingHom.id E))
    (Nat.card {p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p} : ℤ) * (q + 1) =
      q ^ (n - 1) * (q ^ n - (-1 : ℤ) ^ n) := by
  dsimp only
  classical
  let _ := Fintype.ofFinite (ℙ E (Fin n → E))
  set qN := Nat.card (σ.eqLocusField (RingHom.id E))
  have hqN : 1 < qN := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  have hq : (1 : ℤ) < (qN : ℤ) := Nat.one_lt_cast.mpr hqN
  have hcomp : Nat.card {p : ℙ E (Fin n → E) // IsIsotropicProj σ p} +
      Nat.card {p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p} =
      Nat.card (ℙ E (Fin n → E)) := by
    simp only [Nat.card_eq_fintype_card]
    have hc := Fintype.card_subtype_compl (fun p : ℙ E (Fin n → E) ↦ IsIsotropicProj σ p)
    have hle := Fintype.card_subtype_le (fun p : ℙ E (Fin n → E) ↦ IsIsotropicProj σ p)
    change Fintype.card {p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p} = _ at hc
    omega
  have hPcard := Projectivization.card E (Fin n → E)
  rw [Nat.card_fun, Nat.card_fin,
    FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ),
    ← pow_mul] at hPcard
  have hPcardZ : (Nat.card (ℙ E (Fin n → E)) : ℤ) * ((qN : ℤ) ^ 2 - 1) =
      (qN : ℤ) ^ (2 * n) - 1 := by
    have h1 : 1 ≤ qN ^ 2 := by nlinarith
    have h2 : 1 ≤ qN ^ (2 * n) := Nat.one_le_pow _ _ (by omega)
    have hz := hPcard.symm
    change Nat.card (ℙ E (Fin n → E)) * (qN ^ 2 - 1) = qN ^ (2 * n) - 1 at hz
    zify [h1, h2] at hz
    exact hz
  have hisoZ := intCast_natCard_isotropicProj_mul (σ := σ) hn
  dsimp only at hisoZ
  change (Nat.card {p : ℙ E (Fin n → E) // IsIsotropicProj σ p} : ℤ) * ((qN : ℤ) ^ 2 - 1) =
    ((qN : ℤ) ^ n - (-1 : ℤ) ^ n) * ((qN : ℤ) ^ (n - 1) + (-1 : ℤ) ^ n) at hisoZ
  set q : ℤ := (qN : ℤ)
  have hnonZ : (Nat.card {p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p} : ℤ) * (q ^ 2 - 1) =
      (q - 1) * (q ^ (n - 1) * (q ^ n - (-1 : ℤ) ^ n)) := by
    have hcompZ : (Nat.card (ℙ E (Fin n → E)) : ℤ) =
        (Nat.card {p : ℙ E (Fin n → E) // IsIsotropicProj σ p} : ℤ) +
          (Nat.card {p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p} : ℤ) := by
      exact_mod_cast hcomp.symm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h2m : 2 * (m + 1) = (m + 1) + m + 1 := by omega
    have hm1 : m + 1 - 1 = m := by omega
    set s : ℤ := (-1 : ℤ) ^ (m + 1)
    have hsign : s * s = 1 := by
      simp only [s, ← mul_pow, mul_neg_one, neg_neg, one_pow]
    have hident : (q ^ (2 * (m + 1)) - 1) -
        (q ^ (m + 1) - s) * (q ^ (m + 1 - 1) + s) =
        (q - 1) * (q ^ (m + 1 - 1) * (q ^ (m + 1) - s)) := by
      rw [h2m, hm1, pow_succ, pow_add, pow_succ q m]
      linear_combination hsign
    calc (Nat.card {p : ℙ E (Fin (m + 1) → E) // ¬ IsIsotropicProj σ p} : ℤ) * (q ^ 2 - 1)
        = (Nat.card (ℙ E (Fin (m + 1) → E)) : ℤ) * (q ^ 2 - 1) -
            (Nat.card {p : ℙ E (Fin (m + 1) → E) // IsIsotropicProj σ p} : ℤ) * (q ^ 2 - 1) := by
          rw [hcompZ]; ring
      _ = (q ^ (2 * (m + 1)) - 1) -
            (q ^ (m + 1) - s) * (q ^ (m + 1 - 1) + s) := by
          rw [hPcardZ, hisoZ]
      _ = (q - 1) * (q ^ (m + 1 - 1) * (q ^ (m + 1) - s)) := hident
  have hfac : (Nat.card {p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p} : ℤ) * (q + 1) * (q - 1) =
      q ^ (n - 1) * (q ^ n - (-1 : ℤ) ^ n) * (q - 1) := by
    calc (Nat.card {p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p} : ℤ) * (q + 1) * (q - 1)
        = (Nat.card {p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p} : ℤ) * (q ^ 2 - 1) := by ring
      _ = (q - 1) * (q ^ (n - 1) * (q ^ n - (-1 : ℤ) ^ n)) := hnonZ
      _ = q ^ (n - 1) * (q ^ n - (-1 : ℤ) ^ n) * (q - 1) := by ring
  exact mul_right_cancel₀ (by linarith) hfac

/-- Exact `ℕ` product formula for `|{p : ℙ E (Fin n → E) // IsIsotropicProj σ p}|` when `n` is
even (`n ≥ 1`). -/
theorem natCard_isotropicProj_mul_of_even {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    let q := Nat.card (σ.eqLocusField (RingHom.id E))
    Nat.card {p : ℙ E (Fin n → E) // IsIsotropicProj σ p} * (q ^ 2 - 1) =
      (q ^ n - 1) * (q ^ (n - 1) + 1) := by
  dsimp only
  have hZ := intCast_natCard_isotropicProj_mul (σ := σ) hn
  dsimp only at hZ
  rw [heven.neg_one_pow] at hZ
  set q := Nat.card (σ.eqLocusField (RingHom.id E))
  have hq : 1 < q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  zify [show 1 ≤ q ^ 2 by nlinarith, show 1 ≤ q ^ n by exact Nat.one_le_pow _ _ (by omega)]
  exact hZ

/-- Exact `ℕ` product formula for `|{p : ℙ E (Fin n → E) // IsIsotropicProj σ p}|` when `n` is
odd. -/
theorem natCard_isotropicProj_mul_of_odd {n : ℕ} (hodd : Odd n) :
    let q := Nat.card (σ.eqLocusField (RingHom.id E))
    Nat.card {p : ℙ E (Fin n → E) // IsIsotropicProj σ p} * (q ^ 2 - 1) =
      (q ^ n + 1) * (q ^ (n - 1) - 1) := by
  dsimp only
  have hn : 1 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
  have hZ := intCast_natCard_isotropicProj_mul (σ := σ) hn
  dsimp only at hZ
  rw [hodd.neg_one_pow] at hZ
  set q := Nat.card (σ.eqLocusField (RingHom.id E))
  have hq : 1 < q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  zify [show 1 ≤ q ^ 2 by nlinarith, show 1 ≤ q ^ (n - 1) by exact Nat.one_le_pow _ _ (by omega)]
  simpa [sub_neg_eq_add, sub_eq_add_neg] using hZ

/-- Exact `ℕ` product formula for `|{p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p}|` when `n` is
even (`n ≥ 1`). -/
theorem natCard_nonisotropicProj_mul_of_even {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    let q := Nat.card (σ.eqLocusField (RingHom.id E))
    Nat.card {p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p} * (q + 1) =
      q ^ (n - 1) * (q ^ n - 1) := by
  dsimp only
  have hZ := intCast_natCard_nonisotropicProj_mul (σ := σ) hn
  dsimp only at hZ
  rw [heven.neg_one_pow] at hZ
  set q := Nat.card (σ.eqLocusField (RingHom.id E))
  have hq : 1 < q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  zify [show 1 ≤ q ^ n by exact Nat.one_le_pow _ _ (by omega)]
  exact hZ

/-- Exact `ℕ` product formula for `|{p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p}|` when `n` is
odd. -/
theorem natCard_nonisotropicProj_mul_of_odd {n : ℕ} (hodd : Odd n) :
    let q := Nat.card (σ.eqLocusField (RingHom.id E))
    Nat.card {p : ℙ E (Fin n → E) // ¬ IsIsotropicProj σ p} * (q + 1) =
      q ^ (n - 1) * (q ^ n + 1) := by
  dsimp only
  have hn : 1 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
  have hZ := intCast_natCard_nonisotropicProj_mul (σ := σ) hn
  dsimp only at hZ
  rw [hodd.neg_one_pow] at hZ
  zify
  simpa [sub_neg_eq_add] using hZ

end IsotropicCounts

/-! ### 4. Unitary Reflections, Unitary Equivalence Action, and Orbit Transitivity -/

section UnitaryTransitivity

/-- Predicate stating that an `E`-linear equivalence `T : (ι → E) ≃ₗ[E] (ι → E)` preserves the
`σ`-Hermitian sesquilinear form `σ.sesquilinearForm`. -/
def IsHermitianUnitary {E ι : Type*} [CommSemiring E] [Fintype ι] (σ : E →+* E)
    (T : (ι → E) ≃ₗ[E] (ι → E)) : Prop :=
  ∀ u v : ι → E, σ.sesquilinearForm (T u) (T v) = σ.sesquilinearForm u v

/-- Definitional formula for `PaperLib.QuantumCoding.IsHermitianUnitary`. -/
theorem isHermitianUnitary_def {E ι : Type*} [CommSemiring E] [Fintype ι] (σ : E →+* E)
    (T : (ι → E) ≃ₗ[E] (ι → E)) :
    IsHermitianUnitary σ T ↔
      ∀ u v : ι → E, σ.sesquilinearForm (T u) (T v) = σ.sesquilinearForm u v := by rfl

@[simp]
theorem isHermitianUnitary_refl {E ι : Type*} [CommSemiring E] [Fintype ι] (σ : E →+* E) :
    IsHermitianUnitary σ (LinearEquiv.refl E (ι → E)) := by
  intro _ _
  rfl

theorem IsHermitianUnitary.trans {E ι : Type*} [CommSemiring E] [Fintype ι] {σ : E →+* E}
    {T₁ T₂ : (ι → E) ≃ₗ[E] (ι → E)} (h₁ : IsHermitianUnitary σ T₁)
    (h₂ : IsHermitianUnitary σ T₂) :
    IsHermitianUnitary σ (T₁.trans T₂) := by
  intro u v
  exact (h₂ (T₁ u) (T₁ v)).trans (h₁ u v)

theorem IsHermitianUnitary.symm {E ι : Type*} [CommSemiring E] [Fintype ι] {σ : E →+* E}
    {T : (ι → E) ≃ₗ[E] (ι → E)} (hT : IsHermitianUnitary σ T) :
    IsHermitianUnitary σ T.symm := by
  intro u v
  simpa using (hT (T.symm u) (T.symm v)).symm

/-- A Hermitian-unitary equivalence commutes with the Hermitian Galois dual
`(T M)^{\perp_h} = T (M^{\perp_h})`. -/
theorem IsHermitianUnitary.galoisDual_map {E ι : Type*} [Field E] [Fintype ι] {σ : E →+* E}
    (hσ : Function.Involutive σ) {T : (ι → E) ≃ₗ[E] (ι → E)} (hT : IsHermitianUnitary σ T)
    (M : Submodule E (ι → E)) :
    (σ.eqLocusFieldAlgEquiv hσ : E ≃+* E).galoisDual (M.map T.toLinearMap) =
      ((σ.eqLocusFieldAlgEquiv hσ : E ≃+* E).galoisDual M).map T.toLinearMap := by
  ext y
  simp only [RingEquiv.galoisDual_def, Submodule.mem_orthogonalBilin, Submodule.mem_map]
  refine ⟨fun hy ↦ ⟨T.symm y, fun x hx ↦ ?_, T.apply_symm_apply y⟩, ?_⟩
  · change σ.sesquilinearForm x (T.symm y) = 0
    rw [← hT x (T.symm y), T.apply_symm_apply]
    exact hy (T x) ⟨x, hx, rfl⟩
  · rintro ⟨w, hw, rfl⟩ x ⟨u, hu, rfl⟩
    change σ.sesquilinearForm (T u) (T w) = 0
    rw [hT u w]
    exact hw u hu

/-- A Hermitian-unitary equivalence preserves `IsIsotropicProj` on `ℙ E (ι → E)`. -/
theorem IsHermitianUnitary.isIsotropicProj_map_iff {E ι : Type*} [Field E] [Fintype ι]
    {σ : E →+* E} {T : (ι → E) ≃ₗ[E] (ι → E)} (hT : IsHermitianUnitary σ T)
    (p : ℙ E (ι → E)) :
    IsIsotropicProj σ (Projectivization.map T.toLinearMap T.injective p) ↔
      IsIsotropicProj σ p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.map_mk, isIsotropicProj_mk, isIsotropicProj_mk,
      LinearEquiv.coe_coe, hT v v]

/-- Unitary reflection `R_{u, c}(z) = z - (c * ⟪z, u⟫_h) • u` associated to `u : ι → E` and `c : E`
satisfying `c + σ c = (c * σ c) * ⟪u, u⟫_h`, with explicit inverse `R_{u, σ c}`. -/
noncomputable def hermitianReflection {E ι : Type*} [CommRing E] [Fintype ι] (σ : E →+* E)
    (u : ι → E) (c : E) (hc : c + σ c = c * σ c * σ.sesquilinearForm u u) :
    (ι → E) ≃ₗ[E] (ι → E) where
  toFun z := z - (c * σ.sesquilinearForm z u) • u
  map_add' z₁ z₂ := by
    rw [map_add, LinearMap.add_apply, mul_add, add_smul]
    abel
  map_smul' a z := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring
  invFun z := z - (σ c * σ.sesquilinearForm z u) • u
  left_inv z := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_sub]
    have hcoeff : c * σ.sesquilinearForm z u +
        σ c * (σ.sesquilinearForm z u - c * σ.sesquilinearForm z u * σ.sesquilinearForm u u) =
        0 := by
      linear_combination σ.sesquilinearForm z u * hc
    rw [← add_smul, hcoeff, zero_smul, sub_zero]
  right_inv z := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_sub]
    have hcoeff : σ c * σ.sesquilinearForm z u +
        c * (σ.sesquilinearForm z u - σ c * σ.sesquilinearForm z u * σ.sesquilinearForm u u) =
        0 := by
      linear_combination σ.sesquilinearForm z u * hc
    rw [← add_smul, hcoeff, zero_smul, sub_zero]

/-- Definitional formula for `PaperLib.QuantumCoding.hermitianReflection`. -/
theorem hermitianReflection_def {E ι : Type*} [CommRing E] [Fintype ι] (σ : E →+* E) (u : ι → E)
    (c : E) (hc : c + σ c = c * σ c * σ.sesquilinearForm u u) (z : ι → E) :
    hermitianReflection σ u c hc z = z - (c * σ.sesquilinearForm z u) • u := by rfl

@[simp, grind =]
theorem hermitianReflection_apply {E ι : Type*} [CommRing E] [Fintype ι] (σ : E →+* E) (u : ι → E)
    (c : E) (hc : c + σ c = c * σ c * σ.sesquilinearForm u u) (z : ι → E) :
    hermitianReflection σ u c hc z = z - (c * σ.sesquilinearForm z u) • u := by rfl

/-- Every reflection `PaperLib.QuantumCoding.hermitianReflection` preserves
`σ.sesquilinearForm`. -/
theorem isHermitianUnitary_hermitianReflection {E ι : Type*} [CommRing E] [Fintype ι]
    {σ : E →+* E} (hσ : Function.Involutive σ) (u : ι → E) (c : E)
    (hc : c + σ c = c * σ c * σ.sesquilinearForm u u) :
    IsHermitianUnitary σ (hermitianReflection σ u c hc) := by
  intro z w
  simp only [hermitianReflection_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul, map_mul]
  rw [σ.sesquilinearForm_swap hσ w u]
  linear_combination -σ.sesquilinearForm z u * σ (σ.sesquilinearForm w u) * hc

/-- Single-reflection step: whenever `⟪x, x⟫_h = ⟪y, y⟫_h` and `⟪x, x - y⟫_h ≠ 0`, a single
unitary reflection maps `x` to `y`. -/
private lemma exists_hermitianUnitary_of_inner_sub_ne_zero {E ι : Type*} [Field E] [Fintype ι]
    {σ : E →+* E} (hσ : Function.Involutive σ) {x y : ι → E}
    (hnorm : σ.sesquilinearForm x x = σ.sesquilinearForm y y)
    (hsub : σ.sesquilinearForm x (x - y) ≠ 0) :
    ∃ T : (ι → E) ≃ₗ[E] (ι → E), IsHermitianUnitary σ T ∧ T x = y := by
  let u := x - y
  let a := σ.sesquilinearForm x u
  have ha : a ≠ 0 := hsub
  have huu : σ.sesquilinearForm u u = a + σ a := by
    have h1 : σ.sesquilinearForm u u = σ.sesquilinearForm x x - σ.sesquilinearForm x y -
        σ.sesquilinearForm y x + σ.sesquilinearForm y y := by
      simp only [u, map_sub, LinearMap.sub_apply]
      ring
    have h2 : a = σ.sesquilinearForm x x - σ.sesquilinearForm x y := by
      simp only [a, u, map_sub]
    have h3 : σ a = σ.sesquilinearForm x x - σ.sesquilinearForm y x := by
      rw [h2, map_sub, ← σ.sesquilinearForm_swap hσ x x, ← σ.sesquilinearForm_swap hσ x y]
    linear_combination h1 - h2 - h3 - hnorm
  have hσa : σ a ≠ 0 := (map_ne_zero σ).mpr ha
  have hc : a⁻¹ + σ a⁻¹ = a⁻¹ * σ a⁻¹ * σ.sesquilinearForm u u := by
    rw [huu, map_inv₀]
    field_simp [ha, hσa]
    ring
  refine ⟨hermitianReflection σ u a⁻¹ hc, isHermitianUnitary_hermitianReflection hσ u a⁻¹ hc, ?_⟩
  rw [hermitianReflection_apply, inv_mul_cancel₀ ha, one_smul]
  simp [u]

/-- Helper for Subcase B: given two nonzero vectors `x, y : Fin n → E`, there exists `w` pairing
nontrivially with both `x` and `y` under `σ.sesquilinearForm`. -/
private lemma exists_sesquilinearForm_ne_zero_pair {E : Type*} [Field E] {σ : E →+* E}
    (hne : σ ≠ RingHom.id E) {n : ℕ} {x y : Fin n → E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ w : Fin n → E, σ.sesquilinearForm x w ≠ 0 ∧ σ.sesquilinearForm y w ≠ 0 := by
  have hex : ∀ v : Fin n → E, v ≠ 0 → ∃ u : Fin n → E, σ.sesquilinearForm v u ≠ 0 := by
    intro v hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    change v i ≠ 0 at hi
    refine ⟨Pi.single i 1, ?_⟩
    rw [RingHom.sesquilinearForm_apply, Finset.sum_eq_single i]
    · simpa using hi
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro hi'
      exact False.elim (hi' (Finset.mem_univ i))
  obtain ⟨u₁, hu₁⟩ := hex x hx
  by_cases hy₁ : σ.sesquilinearForm y u₁ ≠ 0
  · exact ⟨u₁, hu₁, hy₁⟩
  push Not at hy₁
  obtain ⟨u₂, hu₂⟩ := hex y hy
  by_cases hx₂ : σ.sesquilinearForm x (u₁ + u₂) ≠ 0
  · refine ⟨u₁ + u₂, hx₂, ?_⟩
    rw [map_add, hy₁, zero_add]
    exact hu₂
  push Not at hx₂
  obtain ⟨θ, hθ⟩ := RingHom.exists_notMem_eqLocusField hne
  have hθ_ne : σ θ ≠ θ := fun hfix ↦ hθ (RingHom.mem_eqLocusField.mpr hfix)
  have hθ0 : θ ≠ 0 := fun h0 ↦ hθ_ne (by simp [h0])
  have hθ1 : σ θ ≠ 1 := fun h1 ↦ by
    have h1' : θ = 1 := σ.injective (by simp [h1])
    exact hθ_ne (by simp [h1'])
  refine ⟨u₁ + θ • u₂, ?_, ?_⟩
  · intro hzero
    rw [map_add, map_smulₛₗ, smul_eq_mul] at hzero
    rw [map_add] at hx₂
    have hdiff : (σ θ - 1) * σ.sesquilinearForm x u₂ = 0 := by linear_combination hzero - hx₂
    have hu₂x : σ.sesquilinearForm x u₂ = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hθ1)
    rw [hu₂x, add_zero] at hx₂
    exact hu₁ hx₂
  · rw [map_add, map_smulₛₗ, smul_eq_mul, hy₁, zero_add]
    exact mul_ne_zero ((map_ne_zero σ).mpr hθ0) hu₂

/-- **Unitary transitivity on nonzero equal-norm vectors**: over a finite field `E` with a
quadratic involution `σ`, any two nonzero vectors `x, y : Fin n → E` satisfying
`σ.sesquilinearForm x x = σ.sesquilinearForm y y` lie in the same orbit of the Hermitian unitary
group (`IsHermitianUnitary σ`). -/
theorem exists_hermitianUnitary_map_eq {E : Type*} [Field E] [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} {x y : Fin n → E}
    (hx : x ≠ 0) (hy : y ≠ 0) (hnorm : σ.sesquilinearForm x x = σ.sesquilinearForm y y) :
    ∃ T : (Fin n → E) ≃ₗ[E] (Fin n → E), IsHermitianUnitary σ T ∧ T x = y := by
  by_cases hxy : x = y
  · exact ⟨LinearEquiv.refl E _, isHermitianUnitary_refl σ, hxy⟩
  by_cases hsub : σ.sesquilinearForm x (x - y) ≠ 0
  · exact exists_hermitianUnitary_of_inner_sub_ne_zero hσ.involutive hnorm hsub
  push Not at hsub
  have hxy_inner : σ.sesquilinearForm x y = σ.sesquilinearForm x x := by
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub.symm
  by_cases hxx : σ.sesquilinearForm x x ≠ 0
  · obtain ⟨α, hα_norm, hα_ne⟩ :=
      FiniteField.IsQuadraticInvolution.exists_relNorm_eq_one_and_map_ne_self (σ := σ)
    have hα_mul : α * σ α = 1 := by
      have hval := congrArg Subtype.val hα_norm
      simpa only [RingHom.coe_relNorm_apply, OneMemClass.coe_one] using hval
    have hα_ne_one : α ≠ 1 := fun h1 ↦ hα_ne (by simp [h1])
    have hσα_ne_one : σ α ≠ 1 := fun h1 ↦ hα_ne_one (by
      have := congrArg σ h1
      simpa [hσ.involutive α] using this)
    let z := α • x
    have hzz : σ.sesquilinearForm z z = σ.sesquilinearForm x x := by
      simp only [z, map_smul, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul]
      rw [← mul_assoc, mul_comm (σ α) α, hα_mul, one_mul]
    have hxz : σ.sesquilinearForm x (x - z) ≠ 0 := by
      have : σ.sesquilinearForm x (x - z) = (1 - σ α) * σ.sesquilinearForm x x := by
        simp only [z, map_sub, map_smulₛₗ, smul_eq_mul]
        ring
      rw [this]
      exact mul_ne_zero (sub_ne_zero.mpr hσα_ne_one.symm) hxx
    have hzy : σ.sesquilinearForm z (z - y) ≠ 0 := by
      have : σ.sesquilinearForm z (z - y) = (1 - α) * σ.sesquilinearForm x x := by
        calc σ.sesquilinearForm z (z - y)
            = σ.sesquilinearForm z z - σ.sesquilinearForm (α • x) y :=
              map_sub (σ.sesquilinearForm z) z y
          _ = σ.sesquilinearForm x x - α * σ.sesquilinearForm x x := by
              rw [hzz, map_smul, LinearMap.smul_apply, smul_eq_mul, hxy_inner]
          _ = (1 - α) * σ.sesquilinearForm x x := by ring
      rw [this]
      exact mul_ne_zero (sub_ne_zero.mpr hα_ne_one.symm) hxx
    obtain ⟨T₁, hT₁, hxT₁⟩ :=
      exists_hermitianUnitary_of_inner_sub_ne_zero hσ.involutive hzz.symm hxz
    obtain ⟨T₂, hT₂, hzT₂⟩ := exists_hermitianUnitary_of_inner_sub_ne_zero hσ.involutive
      (hzz.trans hnorm) hzy
    exact ⟨T₁.trans T₂, hT₁.trans hT₂, by simp [hxT₁, hzT₂]⟩
  · push Not at hxx
    have hyy : σ.sesquilinearForm y y = 0 := hnorm.symm.trans hxx
    have hxy0 : σ.sesquilinearForm x y = 0 := hxy_inner.trans hxx
    obtain ⟨w, hxw, hyw⟩ := exists_sesquilinearForm_ne_zero_pair hσ.ne_id hx hy
    have hwy : σ.sesquilinearForm w y ≠ 0 := fun h0 ↦
      hyw (by rw [σ.sesquilinearForm_swap hσ.involutive w y, h0, map_zero])
    suffices ∃ z : Fin n → E, σ.sesquilinearForm z z = 0 ∧
        σ.sesquilinearForm x (x - z) ≠ 0 ∧ σ.sesquilinearForm z (z - y) ≠ 0 by
      obtain ⟨z, hzz, hxz, hzy⟩ := this
      obtain ⟨T₁, hT₁, hxT₁⟩ := exists_hermitianUnitary_of_inner_sub_ne_zero hσ.involutive
        (hxx.trans hzz.symm) hxz
      obtain ⟨T₂, hT₂, hzT₂⟩ := exists_hermitianUnitary_of_inner_sub_ne_zero hσ.involutive
        (hzz.trans hyy.symm) hzy
      exact ⟨T₁.trans T₂, hT₁.trans hT₂, by simp [hxT₁, hzT₂]⟩
    by_cases hww : σ.sesquilinearForm w w = 0
    · refine ⟨w, hww, ?_, ?_⟩
      · rw [map_sub, hxx, zero_sub, neg_ne_zero]
        exact hxw
      · rw [map_sub, hww, zero_sub, neg_ne_zero]
        exact hwy
    · have hwwK : -hermitianNorm σ hσ.involutive w ≠ 0 :=
        neg_ne_zero.mpr ((hermitianNorm_eq_zero_iff σ hσ.involutive w).not.mpr hww)
      obtain ⟨b, hb⟩ := FiniteField.IsQuadraticInvolution.relTrace_surjective (σ := σ)
        (-hermitianNorm σ hσ.involutive w)
      have hb_ne : b ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hb
        exact hwwK hb.symm
      have hσb_ne : σ b ≠ 0 := (map_ne_zero σ).mpr hb_ne
      have hb_eq : b + σ b = -σ.sesquilinearForm w w := by
        have hval := congrArg Subtype.val hb
        simpa only [RingHom.coe_relTrace_apply, Subfield.coe_neg, coe_hermitianNorm] using hval
      let c₀ := b⁻¹ * σ.sesquilinearForm x w
      have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (inv_ne_zero hb_ne) hxw
      let z := x + c₀ • w
      have hzz : σ.sesquilinearForm z z = 0 := by
        have hwx : σ.sesquilinearForm w x = σ (σ.sesquilinearForm x w) :=
          σ.sesquilinearForm_swap hσ.involutive x w
        simp only [z, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          map_smulₛₗ, smul_eq_mul, hxx, hwx, zero_add]
        simp only [c₀, map_mul, map_inv₀]
        field_simp [hb_ne, hσb_ne]
        linear_combination σ.sesquilinearForm x w * σ (σ.sesquilinearForm x w) * hb_eq
      refine ⟨z, hzz, ?_, ?_⟩
      · have hsub_eq : x - z = -(c₀ • w) := by simp [z]
        rw [hsub_eq, map_neg, map_smulₛₗ, smul_eq_mul, neg_ne_zero]
        exact mul_ne_zero ((map_ne_zero σ).mpr hc₀_ne) hxw
      · rw [map_sub, hzz, zero_sub, neg_ne_zero]
        simp only [z, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hxy0, zero_add]
        exact mul_ne_zero hc₀_ne hwy

/-- **Unitary transitivity on isotropic projective points**: any two isotropic points in
`ℙ E (Fin n → E)` are related by a Hermitian-unitary equivalence. -/
theorem exists_hermitianUnitary_projectivization_map_eq_of_isotropic {E : Type*} [Field E]
    [Finite E] {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ}
    {p₁ p₂ : ℙ E (Fin n → E)} (hp₁ : IsIsotropicProj σ p₁) (hp₂ : IsIsotropicProj σ p₂) :
    ∃ T : (Fin n → E) ≃ₗ[E] (Fin n → E),
      IsHermitianUnitary σ T ∧ Projectivization.map T.toLinearMap T.injective p₁ = p₂ := by
  obtain ⟨T, hT, hrep⟩ := exists_hermitianUnitary_map_eq p₁.rep_ne_zero p₂.rep_ne_zero
    (hp₁.trans hp₂.symm)
  refine ⟨T, hT, ?_⟩
  rw [← Projectivization.mk_rep p₁, ← Projectivization.mk_rep p₂, Projectivization.map_mk]
  exact projectivization_mk_congr _ _ hrep

/-- **Unitary transitivity on non-isotropic projective points**: any two non-isotropic points in
`ℙ E (Fin n → E)` are related by a Hermitian-unitary equivalence. -/
theorem exists_hermitianUnitary_projectivization_map_eq_of_nonisotropic {E : Type*} [Field E]
    [Finite E] {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ}
    {p₁ p₂ : ℙ E (Fin n → E)} (hp₁ : ¬ IsIsotropicProj σ p₁) (hp₂ : ¬ IsIsotropicProj σ p₂) :
    ∃ T : (Fin n → E) ≃ₗ[E] (Fin n → E),
      IsHermitianUnitary σ T ∧ Projectivization.map T.toLinearMap T.injective p₁ = p₂ := by
  have hn₁ : hermitianNorm σ hσ.involutive p₁.rep ≠ 0 :=
    (hermitianNorm_eq_zero_iff σ hσ.involutive p₁.rep).not.mpr hp₁
  have hn₂ : hermitianNorm σ hσ.involutive p₂.rep ≠ 0 :=
    (hermitianNorm_eq_zero_iff σ hσ.involutive p₂.rep).not.mpr hp₂
  obtain ⟨a, ha⟩ := FiniteField.IsQuadraticInvolution.relNorm_surjective (σ := σ)
    (hermitianNorm σ hσ.involutive p₂.rep * (hermitianNorm σ hσ.involutive p₁.rep)⁻¹)
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha
    exact mul_ne_zero hn₂ (inv_ne_zero hn₁) ha.symm
  have hnorm_eq : σ.sesquilinearForm (a • p₁.rep) (a • p₁.rep) =
      σ.sesquilinearForm p₂.rep p₂.rep := by
    rw [← coe_hermitianNorm σ hσ.involutive, ← coe_hermitianNorm σ hσ.involutive]
    congr 1
    rw [hermitianNorm_smul, ha, inv_mul_cancel_right₀ hn₁]
  obtain ⟨T, hT, hrep⟩ := exists_hermitianUnitary_map_eq
    (smul_ne_zero ha_ne p₁.rep_ne_zero) p₂.rep_ne_zero hnorm_eq
  refine ⟨T, hT, ?_⟩
  have hmk : Projectivization.mk E (a • p₁.rep) (smul_ne_zero ha_ne p₁.rep_ne_zero) = p₁ := by
    rw [← Projectivization.mk_rep p₁, Projectivization.mk_eq_mk_iff']
    exact ⟨a, by simp [Projectivization.mk_rep]⟩
  rw [← hmk, ← Projectivization.mk_rep p₂, Projectivization.map_mk]
  exact projectivization_mk_congr _ _ hrep

end UnitaryTransitivity

/-! ### 5. Maximal Totally Isotropic Subspaces and Concrete `GaloisField 2 2` Witnesses -/

section MaximalIsotropic

/-- **Existence of maximal totally isotropic subspaces**: for every `n : ℕ` and every finite field
`E` with a quadratic involution `σ`, `Fin n → E` admits a totally isotropic `E`-subspace
`M ≤ M^{\perp_h}` of maximal dimension `n / 2`. -/
theorem exists_maximal_isotropic_subspace {E : Type*} [Field E] [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] (n : ℕ) :
    ∃ M : Submodule E (Fin n → E),
      M ≤ (σ.eqLocusFieldAlgEquiv hσ.involutive : E ≃+* E).galoisDual M ∧
        Module.finrank E M = n / 2 := by
  obtain ⟨α, hα⟩ := FiniteField.IsQuadraticInvolution.relNorm_surjective (σ := σ) (-1)
  have hα_mul : α * σ α = -1 := by
    have hval := congrArg Subtype.val hα
    simpa only [RingHom.coe_relNorm_apply, Subfield.coe_neg, OneMemClass.coe_one] using hval
  let idx₀ : Fin (n / 2) → Fin n := fun j ↦ ⟨2 * j.1, by omega⟩
  let idx₁ : Fin (n / 2) → Fin n := fun j ↦ ⟨2 * j.1 + 1, by omega⟩
  have h01_ne : ∀ j k : Fin (n / 2), idx₀ j ≠ idx₁ k := by
    intro j k heq
    have hval := congrArg Fin.val heq
    dsimp [idx₀, idx₁] at hval
    omega
  have h00_inj : ∀ {j k : Fin (n / 2)}, idx₀ j = idx₀ k → j = k := by
    intro j k heq
    have hval := congrArg Fin.val heq
    dsimp [idx₀] at hval
    ext
    omega
  have h11_inj : ∀ {j k : Fin (n / 2)}, idx₁ j = idx₁ k → j = k := by
    intro j k heq
    have hval := congrArg Fin.val heq
    dsimp [idx₁] at hval
    ext
    omega
  let b : Fin (n / 2) → (Fin n → E) := fun j ↦ Pi.single (idx₀ j) 1 + Pi.single (idx₁ j) α
  have hli : LinearIndependent E b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have heval := congrFun hc (idx₀ j)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, b, Pi.add_apply]
      at heval
    rw [Finset.sum_eq_single j] at heval
    · simpa [Pi.single_eq_same, Pi.single_eq_of_ne (h01_ne j j)] using heval
    · intro k _ hkj
      have h00 : idx₀ j ≠ idx₀ k := fun heq ↦ hkj (h00_inj heq).symm
      simp [Pi.single_eq_of_ne h00, Pi.single_eq_of_ne (h01_ne j k)]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have horth : ∀ j k : Fin (n / 2), σ.sesquilinearForm (b j) (b k) = 0 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      have hne : idx₀ j ≠ idx₁ j := h01_ne j j
      simp only [b, map_add, LinearMap.add_apply]
      have h00 : σ.sesquilinearForm (Pi.single (idx₀ j) 1) (Pi.single (idx₀ j) 1) = 1 := by
        rw [RingHom.sesquilinearForm_apply, Finset.sum_eq_single (idx₀ j)]
        · simp
        · intro m _ hm; simp [Pi.single_eq_of_ne hm]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have h11 : σ.sesquilinearForm (Pi.single (idx₁ j) α) (Pi.single (idx₁ j) α) = -1 := by
        rw [RingHom.sesquilinearForm_apply, Finset.sum_eq_single (idx₁ j)]
        · simp [hα_mul]
        · intro m _ hm; simp [Pi.single_eq_of_ne hm]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have h01 : σ.sesquilinearForm (Pi.single (idx₀ j) 1) (Pi.single (idx₁ j) α) = 0 := by
        rw [RingHom.sesquilinearForm_apply]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hm : m = idx₀ j
        · subst hm; simp [Pi.single_eq_of_ne hne]
        · simp [Pi.single_eq_of_ne hm]
      have h10 : σ.sesquilinearForm (Pi.single (idx₁ j) α) (Pi.single (idx₀ j) 1) = 0 := by
        rw [RingHom.sesquilinearForm_apply]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hm : m = idx₁ j
        · subst hm; simp [Pi.single_eq_of_ne hne.symm]
        · simp [Pi.single_eq_of_ne hm]
      rw [h00, h11, h01, h10]
      ring
    · rw [RingHom.sesquilinearForm_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : m = idx₀ j ∨ m = idx₁ j
      · have hmk₀ : m ≠ idx₀ k := by
          rcases hm with rfl | rfl
          · exact fun heq ↦ hjk (h00_inj heq)
          · exact fun heq ↦ h01_ne k j heq.symm
        have hmk₁ : m ≠ idx₁ k := by
          rcases hm with rfl | rfl
          · exact h01_ne j k
          · exact fun heq ↦ hjk (h11_inj heq)
        simp [b, Pi.single_eq_of_ne hmk₀, Pi.single_eq_of_ne hmk₁]
      · push Not at hm
        simp [b, Pi.single_eq_of_ne hm.1, Pi.single_eq_of_ne hm.2]
  let M := Submodule.span E (Set.range b)
  refine ⟨M, ?_, ?_⟩
  · rw [RingEquiv.galoisDual_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonalBilin_span]
    rintro _ ⟨k, rfl⟩
    exact horth k j
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

private lemma natCard_eqLocusField_gf4 :
    Nat.card ((iterateFrobenius (GaloisField 2 2) 2 1).eqLocusField
      (RingHom.id (GaloisField 2 2))) = 2 := by
  have hsq := FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq
    (σ := iterateFrobenius (GaloisField 2 2) 2 1)
  rw [GaloisField.card 2 2 two_ne_zero] at hsq
  nlinarith [FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
    (σ := iterateFrobenius (GaloisField 2 2) 2 1)]

/-- Concrete witness on `Fin 2 → GaloisField 2 2`: there are exactly `9` nonzero Hermitian-isotropic
vectors (`(2^2 - 1) * (2^1 + 1) = 9`). -/
theorem natCard_nonzero_isotropic_gf4_two :
    Nat.card {v : Fin 2 → GaloisField 2 2 //
      v ≠ 0 ∧ (iterateFrobenius (GaloisField 2 2) 2 1).sesquilinearForm v v = 0} = 9 := by
  have hZ := intCast_natCard_nonzero_isotropic_vectors
    (σ := iterateFrobenius (GaloisField 2 2) 2 1) (n := 2) (by decide)
  simp only [natCard_eqLocusField_gf4] at hZ
  omega

/-- Concrete witness on `ℙ (GaloisField 2 2) (Fin 3 → GaloisField 2 2)`: the `21` projective points
partition into `9` Hermitian-isotropic points and `12` non-isotropic points. -/
theorem natCard_isotropicProj_gf4_three :
    Nat.card {p : ℙ (GaloisField 2 2) (Fin 3 → GaloisField 2 2) //
        IsIsotropicProj (iterateFrobenius (GaloisField 2 2) 2 1) p} = 9 ∧
      Nat.card {p : ℙ (GaloisField 2 2) (Fin 3 → GaloisField 2 2) //
        ¬ IsIsotropicProj (iterateFrobenius (GaloisField 2 2) 2 1) p} = 12 := by
  have hiso := natCard_isotropicProj_mul_of_odd
    (σ := iterateFrobenius (GaloisField 2 2) 2 1) (n := 3) ⟨1, rfl⟩
  have hnon := natCard_nonisotropicProj_mul_of_odd
    (σ := iterateFrobenius (GaloisField 2 2) 2 1) (n := 3) ⟨1, rfl⟩
  simp only [natCard_eqLocusField_gf4] at hiso hnon
  omega

end MaximalIsotropic

end PaperLib.QuantumCoding
