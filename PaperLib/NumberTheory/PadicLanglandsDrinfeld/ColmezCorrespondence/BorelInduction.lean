/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularityLifting.AdmissibleBanach
public import PaperLib.NumberTheory.ModularityLifting.BigImage
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ArtinMap
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift

import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix

/-!
# Local Reciprocity, Iwasawa Decomposition, and Continuous Borel Parabolic Induction

Foundations (under standard Lean axioms) for Colmez's $p$-adic local Langlands correspondence and
Breuil--Colmez
unitary Banach completions of locally algebraic Steinberg representations on
$\mathrm{GL}_2(\mathbb{Q}_p)$:

* **Local reciprocity and $2$-dimensional Galois representations**: `gl2DetHom`,
  `norm_eq_one_of_continuousMonoidHom_compact`, `recGeom`,
  `abelianizedLocalCyclotomicCharacter_recGeom_padic`, `padicCyclotomicChar`,
  `galoisCharToLocal`, `norm_galoisCharToLocal_eq_one`, `galoisDetCentralChar`,
  `AbsIrredPadicGaloisRep`, `IsConjGaloisRep`, `galoisRepToRep`, `twistGaloisRep`,
  `isAbsIrreducibleOnSubgroup_twistGaloisRep`, `twistAbsIrred`,
  `galoisDetCentralChar_twistGaloisRep`.
* **$\mathrm{GL}_2(\mathbb{Z}_p)$, Iwasawa decomposition, and continuous Borel parabolic
  induction**: `gl2PadicIntOpenSubgroup`, `compactSpace_gl2PadicIntOpenSubgroup`,
  `lowerUnipGL2`, `weylLowerGL2`, `lowerUnipGL2_mem_padicInt`, `weylLowerGL2_mem_padicInt`,
  `iwasawaK`, `iwasawaB`, `iwasawa_mul`, `exists_borel_mul_padicInt`, `isOpen_norm10_le_norm11`,
  `ContBorelIndSubmodule`, `ContBorelIndCarrier`, `isClosed_contBorelIndSubmodule`,
  `contBorelParabolicInd`, `isBanachNormUnitary_contBorelParabolicInd`,
  `isAdmissibleBanach_of_padicInt_isometry`, `isAdmissibleBanach_contBorelParabolicInd`.

## Main declarations

* `PadicLanglands.gl2DetHom`, `PadicLanglands.recGeom`,
  `PadicLanglands.abelianizedLocalCyclotomicCharacter_recGeom_padic`,
  `PadicLanglands.padicCyclotomicChar`,
  `PadicLanglands.galoisCharToLocal`, `PadicLanglands.norm_eq_one_of_continuousMonoidHom_compact`,
  `PadicLanglands.norm_galoisCharToLocal_eq_one`, `PadicLanglands.galoisDetCentralChar`,
  `PadicLanglands.AbsIrredPadicGaloisRep`, `PadicLanglands.IsConjGaloisRep`,
  `PadicLanglands.galoisRepToRep`, `PadicLanglands.twistGaloisRep`,
  `PadicLanglands.twistAbsIrred`, `PadicLanglands.galoisDetCentralChar_twistGaloisRep`.
* `PadicLanglands.gl2PadicIntOpenSubgroup`, `PadicLanglands.compactSpace_gl2PadicIntOpenSubgroup`,
  `PadicLanglands.lowerUnipGL2`, `PadicLanglands.weylLowerGL2`,
  `PadicLanglands.lowerUnipGL2_mem_padicInt`, `PadicLanglands.weylLowerGL2_mem_padicInt`,
  `PadicLanglands.iwasawaK`, `PadicLanglands.iwasawaB`, `PadicLanglands.iwasawa_mul`,
  `PadicLanglands.exists_borel_mul_padicInt`, `PadicLanglands.isOpen_norm10_le_norm11`,
  `PadicLanglands.ContBorelIndSubmodule`, `PadicLanglands.ContBorelIndCarrier`,
  `PadicLanglands.isClosed_contBorelIndSubmodule`, `PadicLanglands.contBorelParabolicInd`,
  `PadicLanglands.isBanachNormUnitary_contBorelParabolicInd`,
  `PadicLanglands.isAdmissibleBanach_of_padicInt_isometry`,
  `PadicLanglands.isAdmissibleBanach_contBorelParabolicInd`.
-/

public section

open scoped Topology MatrixGroups Matrix TensorProduct

namespace PadicLanglands

/-! ### Private topological helpers -/

section Helpers

private lemma continuous_units_map {M N : Type*} [Monoid M] [Monoid N] [TopologicalSpace M]
    [TopologicalSpace N] {f : M →* N} (hf : Continuous f) : Continuous (Units.map f) :=
  Units.continuous_iff.mpr ⟨hf.comp Units.continuous_val, hf.comp Units.continuous_coe_inv⟩

private lemma continuous_to_units_of_val {X F : Type*} [TopologicalSpace X] [NormedField F]
    {f : X → Fˣ} (hf : Continuous fun x ↦ (f x : F)) : Continuous f :=
  Units.continuous_iff.mpr
    ⟨hf, (hf.inv₀ fun x ↦ Units.ne_zero (f x)).congr fun x ↦ (Units.val_inv_eq_inv_val (f x)).symm⟩

private lemma continuous_gl2_det (L : Type*) [CommRing L] [TopologicalSpace L]
    [IsTopologicalRing L] : Continuous (Matrix.GeneralLinearGroup.det : GL (Fin 2) L →* Lˣ) :=
  Units.continuous_iff.mpr ⟨continuous_id.matrix_det.comp Units.continuous_val,
    (continuous_id.matrix_det.comp Units.continuous_coe_inv).congr fun g ↦ by
      rw [← map_inv]; rfl⟩

private lemma continuous_gl2_scalar (L : Type*) [CommRing L] [TopologicalSpace L] :
    Continuous (Units.map (Matrix.scalar (Fin 2)).toMonoidHom : Lˣ →* GL (Fin 2) L) :=
  continuous_units_map <| continuous_matrix fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact continuous_id.congr fun x ↦ by simp [Matrix.scalar_apply]
    · exact (continuous_const (y := (0 : L))).congr fun x ↦ by simp [Matrix.scalar_apply, hij]

/-- Bundled continuous determinant homomorphism `GL (Fin 2) L →ₜ* Lˣ`. -/
def gl2DetHom (L : Type*) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L] :
    GL (Fin 2) L →ₜ* Lˣ := ⟨Matrix.GeneralLinearGroup.det, continuous_gl2_det L⟩

/-- Evaluation formula for `gl2DetHom`. -/
@[simp, grind =] theorem gl2DetHom_apply {L : Type*} [CommRing L] [TopologicalSpace L]
    [IsTopologicalRing L] (g : GL (Fin 2) L) :
    gl2DetHom L g = Matrix.GeneralLinearGroup.det g := by rw [gl2DetHom]; rfl

private lemma scalar_units_comm {R : Type*} [CommRing R] (u : Rˣ) (g : GL (Fin 2) R) :
    Units.map (Matrix.scalar (Fin 2)).toMonoidHom u * g =
      g * Units.map (Matrix.scalar (Fin 2)).toMonoidHom u := by
  ext i j; exact congrFun (congrFun (Matrix.scalar_commute (u : R) (fun _ ↦ Commute.all _ _)
    (g : Matrix (Fin 2) (Fin 2) R)) i) j

private lemma det_scalar_units {R : Type*} [CommRing R] (u : Rˣ) :
    Matrix.GeneralLinearGroup.det (Units.map (Matrix.scalar (Fin 2)).toMonoidHom u) = u ^ 2 := by
  ext; change (Matrix.scalar (Fin 2) (u : R)).det = (u : R) ^ 2
  rw [Matrix.scalar_apply, Matrix.det_diagonal]; simp [sq]

end Helpers

/-! ### 1. Local Reciprocity, Steinberg Representations, and 2-Dim Galois Representations -/

/-- Every continuous character `η : G →ₜ* Lˣ` of a compact group into `Lˣ` is norm-unitary. -/
theorem norm_eq_one_of_continuousMonoidHom_compact {G L : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [NormedField L] (η : G →ₜ* Lˣ) (g : G) : ‖(η g : L)‖ = 1 := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image
    (continuous_norm.comp (Units.continuous_val.comp η.continuous))).bddAbove
  have hle : ∀ x : G, ‖(η x : L)‖ ≤ 1 := fun x ↦ by
    by_contra hgt; obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (not_le.mp hgt)
    have hpow : ‖(η x : L)‖ ^ n ≤ C :=
      (by rw [map_pow, Units.val_pow_eq_pow_val, norm_pow] :
        ‖(η (x ^ n) : L)‖ = ‖(η x : L)‖ ^ n) ▸ hC ⟨x ^ n, Set.mem_univ _, rfl⟩
    linarith
  have hpos : 0 < ‖(η g : L)‖ := norm_pos_iff.mpr (Units.ne_zero (η g))
  have h1 := mul_le_mul_of_nonneg_left
    ((by rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] :
      ‖(η g⁻¹ : L)‖ = ‖(η g : L)‖⁻¹) ▸ hle g⁻¹) hpos.le
  rw [mul_inv_cancel₀ hpos.ne', mul_one] at h1; exact le_antisymm (hle g) h1

section LocalReciprocity
variable (p : ℕ) [hp : Fact p.Prime]

/-- Continuous geometric-Frobenius local Artin reciprocity `ℚ_[p]ˣ →ₜ* G_{ℚ_p}^{ab}`. -/
noncomputable def recGeom : ℚ_[p]ˣ →ₜ* Field.absoluteGaloisGroupAbelianization ℚ_[p] :=
  ⟨(MulEquiv.inv (Field.absoluteGaloisGroupAbelianization ℚ_[p])).toMonoidHom.comp
      (TauCeti.ClassFieldTheory.artinMap ℚ_[p]),
    continuous_inv.comp (TauCeti.ClassFieldTheory.continuous_artinMap ℚ_[p])⟩

/-- Evaluation formula for geometric Artin reciprocity `recGeom`. -/
@[simp, grind =] theorem recGeom_apply (x : ℚ_[p]ˣ) :
    recGeom p x = (TauCeti.ClassFieldTheory.artinMap ℚ_[p] x)⁻¹ := by rw [recGeom]; rfl

/-- **Base-case witness (cyclotomic reciprocity)**: `χ_cyc (recGeom p (p^k u)) = u`. -/
theorem abelianizedLocalCyclotomicCharacter_recGeom_padic {x : ℚ_[p]ˣ} {k : ℤ} {u : ℤ_[p]ˣ}
    (hx : (x : ℚ_[p]) = (p : ℚ_[p]) ^ k * (u : ℤ_[p])) :
    TauCeti.abelianizedLocalCyclotomicCharacter p ℚ_[p] (recGeom p x) = u := by
  rw [recGeom_apply, map_inv,
    TauCeti.ClassFieldTheory.abelianizedLocalCyclotomicCharacter_artinMap_padic p hx, inv_inv]

section PadicChars
variable (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]

/-- The $p$-adic cyclotomic character of `G_{ℚ_p}` valued in `Lˣ`. -/
noncomputable def padicCyclotomicChar : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ :=
  (⟨Units.map ((algebraMap ℚ_[p] L).toMonoidHom.comp (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom),
    continuous_units_map
      ((continuous_algebraMap ℚ_[p] L).comp PadicInt.isOpenEmbedding_coe.continuous)⟩ :
      ℤ_[p]ˣ →ₜ* Lˣ).comp (TauCeti.continuousLocalCyclotomicCharacter p ℚ_[p])

/-- Evaluation formula for the $p$-adic cyclotomic character `padicCyclotomicChar`. -/
@[simp, grind =] theorem padicCyclotomicChar_apply (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    ((padicCyclotomicChar p L σ : Lˣ) : L) =
      algebraMap ℚ_[p] L ((TauCeti.localCyclotomicCharacter p ℚ_[p] σ : ℤ_[p]ˣ) : ℚ_[p]) := by
  rw [padicCyclotomicChar, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    TauCeti.continuousLocalCyclotomicCharacter_apply]; rfl
end PadicChars

variable {L : Type} [NormedField L]

/-- Pullback of `η : G_{ℚ_p} →ₜ* Lˣ` to `ℚ_[p]ˣ →ₜ* Lˣ` via abelianization and `recGeom p`. -/
noncomputable def galoisCharToLocal (η : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ) : ℚ_[p]ˣ →ₜ* Lˣ :=
  (TopologicalAbelianization.lift η).comp (recGeom p)

/-- Definitional unfolding of `galoisCharToLocal`. -/
theorem galoisCharToLocal_def (η : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ) :
    galoisCharToLocal p η = (TopologicalAbelianization.lift η).comp (recGeom p) := by
  rw [galoisCharToLocal]

/-- Evaluation formula for `galoisCharToLocal`. -/
@[simp, grind =] theorem galoisCharToLocal_apply (η : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ)
    (x : ℚ_[p]ˣ) : galoisCharToLocal p η x = TopologicalAbelianization.lift η (recGeom p x) := by
  rw [galoisCharToLocal_def]; rfl

private lemma galoisCharToLocal_mul (η₁ η₂ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ) :
    galoisCharToLocal p (η₁ * η₂) = galoisCharToLocal p η₁ * galoisCharToLocal p η₂ := by
  have hlift : TopologicalAbelianization.lift (η₁ * η₂) =
      TopologicalAbelianization.lift η₁ * TopologicalAbelianization.lift η₂ :=
    (TopologicalAbelianization.lift_unique (η₁ * η₂) _ fun σ ↦ by simp).symm
  ext x : 1; simp [galoisCharToLocal_apply, hlift]

/-- **Base-case witness (automatic unitarity)**: every `galoisCharToLocal p η` is norm-unitary. -/
theorem norm_galoisCharToLocal_eq_one (η : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ) (x : ℚ_[p]ˣ) :
    ‖(galoisCharToLocal p η x : L)‖ = 1 := by
  have : CompactSpace (Field.absoluteGaloisGroupAbelianization ℚ_[p]) :=
    isCompact_univ_iff.mp <| by
      simpa [(QuotientGroup.mk_surjective (s := _)).range_eq] using isCompact_univ.image
        (continuous_quotient_mk' : Continuous (QuotientGroup.mk :
          Field.absoluteGaloisGroup ℚ_[p] → Field.absoluteGaloisGroupAbelianization ℚ_[p]))
  rw [galoisCharToLocal_apply]
  exact norm_eq_one_of_continuousMonoidHom_compact (TopologicalAbelianization.lift η) (recGeom p x)

/-- Colmez central character `(\det \rho \cdot \chi_{\mathrm{cyc}}^{-1}) \circ \mathrm{rec}`. -/
noncomputable def galoisDetCentralChar [NormedAlgebra ℚ_[p] L]
    (ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L) : ℚ_[p]ˣ →ₜ* Lˣ :=
  galoisCharToLocal p ((gl2DetHom L).comp ρ * (padicCyclotomicChar p L)⁻¹)

/-- Definitional unfolding of `galoisDetCentralChar`. -/
theorem galoisDetCentralChar_def [NormedAlgebra ℚ_[p] L]
    (ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L) : galoisDetCentralChar p ρ =
      galoisCharToLocal p ((gl2DetHom L).comp ρ * (padicCyclotomicChar p L)⁻¹) := by
  rw [galoisDetCentralChar]

/-- Evaluation formula for `galoisDetCentralChar`. -/
@[simp, grind =] theorem galoisDetCentralChar_apply [NormedAlgebra ℚ_[p] L]
    (ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L) (x : ℚ_[p]ˣ) :
    galoisDetCentralChar p ρ x = TopologicalAbelianization.lift
      ((gl2DetHom L).comp ρ * (padicCyclotomicChar p L)⁻¹) (recGeom p x) := by
  rw [galoisDetCentralChar_def, galoisCharToLocal_apply]
end LocalReciprocity

/-- Subtype of continuous absolutely irreducible $2$-dimensional $p$-adic Galois representations. -/
@[expose] def AbsIrredPadicGaloisRep (p : ℕ) [Fact p.Prime] (L : Type) [NormedField L] : Type :=
  {ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L //
    Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ.toMonoidHom}

section GaloisReps
variable {p : ℕ} [Fact p.Prime] {L : Type} [NormedField L]

/-- Conjugacy of continuous $2$-dimensional $p$-adic Galois representations in `GL (Fin 2) L`. -/
@[expose] def IsConjGaloisRep (ρ₁ ρ₂ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L) : Prop :=
  ∃ g : GL (Fin 2) L, ∀ σ, ρ₂ σ = g * ρ₁ σ * g⁻¹

/-- Unfolding characterization of `IsConjGaloisRep`. -/
@[simp, grind =] theorem isConjGaloisRep_iff
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L} :
    IsConjGaloisRep ρ₁ ρ₂ ↔ ∃ g : GL (Fin 2) L, ∀ σ, ρ₂ σ = g * ρ₁ σ * g⁻¹ := Iff.rfl

/-- Reflexivity of `IsConjGaloisRep`. -/
theorem IsConjGaloisRep.refl (ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L) :
    IsConjGaloisRep ρ ρ := ⟨1, fun σ ↦ by simp⟩

/-- Symmetry of `IsConjGaloisRep`. -/
theorem IsConjGaloisRep.symm {ρ₁ ρ₂ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L}
    (h : IsConjGaloisRep ρ₁ ρ₂) : IsConjGaloisRep ρ₂ ρ₁ :=
  let ⟨g, hg⟩ := h; ⟨g⁻¹, fun σ ↦ by rw [hg σ]; group⟩

/-- Transitivity of `IsConjGaloisRep`. -/
theorem IsConjGaloisRep.trans {ρ₁ ρ₂ ρ₃ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L}
    (h₁₂ : IsConjGaloisRep ρ₁ ρ₂) (h₂₃ : IsConjGaloisRep ρ₂ ρ₃) : IsConjGaloisRep ρ₁ ρ₃ :=
  let ⟨g₁, hg₁⟩ := h₁₂; let ⟨g₂, hg₂⟩ := h₂₃; ⟨g₂ * g₁, fun σ ↦ by rw [hg₂ σ, hg₁ σ]; group⟩

/-- Conjugate Galois representations have identical Colmez central characters. -/
theorem galoisDetCentralChar_eq_of_isConj [NormedAlgebra ℚ_[p] L]
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L} (h : IsConjGaloisRep ρ₁ ρ₂) :
    galoisDetCentralChar p ρ₁ = galoisDetCentralChar p ρ₂ := by
  obtain ⟨g, hg⟩ := h
  have hdet : (gl2DetHom L).comp ρ₁ = (gl2DetHom L).comp ρ₂ := by
    ext σ : 1; simp [hg σ, mul_comm (Matrix.GeneralLinearGroup.det g), mul_assoc]
  rw [galoisDetCentralChar_def, galoisDetCentralChar_def, hdet]

/-- Matrix-vector `L`-linear representation of `G_{ℚ_p}` on `Fin 2 → L` associated to `ρ`. -/
def galoisRepToRep (ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L) :
    Representation L (Field.absoluteGaloisGroup ℚ_[p]) (Fin 2 → L) where
  toFun σ := Matrix.toLin' (ρ σ : Matrix (Fin 2) (Fin 2) L)
  map_one' := by ext v i; simp
  map_mul' σ τ := by ext v i; simp [Matrix.toLin'_mul]

/-- Evaluation formula for `galoisRepToRep`. -/
@[simp, grind =] theorem galoisRepToRep_apply (ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L)
    (σ : Field.absoluteGaloisGroup ℚ_[p]) (v : Fin 2 → L) :
    galoisRepToRep ρ σ v = (ρ σ : Matrix (Fin 2) (Fin 2) L) *ᵥ v := by rw [galoisRepToRep]; rfl

/-- Scalar-character twist `ρ ⊗ η` of `ρ : G_{ℚ_p} →ₜ* GL (Fin 2) L` by `η : G_{ℚ_p} →ₜ* Lˣ`. -/
def twistGaloisRep (ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L)
    (η : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ) :
    Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L where
  toFun σ := Units.map (Matrix.scalar (Fin 2)).toMonoidHom (η σ) * ρ σ
  map_one' := by simp
  map_mul' σ τ := by
    simp only [map_mul, mul_assoc]
    rw [← mul_assoc (Units.map (Matrix.scalar (Fin 2)).toMonoidHom (η τ)),
      scalar_units_comm (η τ) (ρ σ), mul_assoc]
  continuous_toFun := ((continuous_gl2_scalar L).comp η.continuous).mul ρ.continuous

/-- Definitional unfolding of `twistGaloisRep`. -/
theorem twistGaloisRep_def (ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L)
    (η : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ) (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    twistGaloisRep ρ η σ = Units.map (Matrix.scalar (Fin 2)).toMonoidHom (η σ) * ρ σ := by
  rw [twistGaloisRep]; rfl

/-- Matrix-entry formula for `twistGaloisRep ρ η`. -/
@[simp, grind =] theorem twistGaloisRep_apply (ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L)
    (η : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ) (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    ((twistGaloisRep ρ η σ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) =
      (η σ : L) • (ρ σ : Matrix (Fin 2) (Fin 2) L) := by
  rw [twistGaloisRep_def]; ext i j
  change (Matrix.scalar (Fin 2) (η σ : L) * (ρ σ : Matrix (Fin 2) (Fin 2) L)) i j = _
  simp [Matrix.scalar_apply, Matrix.diagonal_mul]

/-- Twisting by a continuous character preserves absolute irreducibility. -/
theorem isAbsIrreducibleOnSubgroup_twistGaloisRep
    {ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L}
    (hρ : Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ.toMonoidHom)
    (η : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ) :
    Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ (twistGaloisRep ρ η).toMonoidHom := by
  intro k' _ _ W hW hinv; refine hρ k' W hW fun σ hσ v hv ↦ ?_
  have hmap : (((twistGaloisRep ρ η σ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L).map
      (algebraMap L k')) *ᵥ v = algebraMap L k' (η σ : L) •
        (((ρ σ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L).map (algebraMap L k') *ᵥ v) := by
    ext i; simp [Matrix.mulVec, dotProduct, mul_assoc]; ring
  have h1 : algebraMap L k' (η σ : L) •
      (((ρ σ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L).map (algebraMap L k') *ᵥ v) ∈ W :=
    hmap ▸ hinv σ hσ v hv
  have h2 := W.smul_mem (algebraMap L k' ((η σ)⁻¹ : L)) h1
  rwa [smul_smul, ← map_mul, inv_mul_cancel₀ (Units.ne_zero (η σ)), map_one, one_smul] at h2

/-- Scalar-character twist on `AbsIrredPadicGaloisRep p L`. -/
def twistAbsIrred (ρ : AbsIrredPadicGaloisRep p L) (η : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ) :
    AbsIrredPadicGaloisRep p L :=
  ⟨twistGaloisRep ρ.1 η, isAbsIrreducibleOnSubgroup_twistGaloisRep ρ.2 η⟩

/-- Underlying Galois homomorphism of `twistAbsIrred ρ η`. -/
@[simp, grind =] theorem twistAbsIrred_val (ρ : AbsIrredPadicGaloisRep p L)
    (η : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ) :
    (twistAbsIrred ρ η).1 = twistGaloisRep ρ.1 η := by rw [twistAbsIrred]
end GaloisReps

/-- Twisting `ρ` by `η` multiplies its Colmez central character by `(galoisCharToLocal p η) ^ 2`. -/
theorem galoisDetCentralChar_twistGaloisRep (p : ℕ) [Fact p.Prime] {L : Type} [NormedField L]
    [NormedAlgebra ℚ_[p] L] (ρ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* GL (Fin 2) L)
    (η : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ) :
    galoisDetCentralChar p (twistGaloisRep ρ η) =
      galoisDetCentralChar p ρ * (galoisCharToLocal p η) ^ 2 := by
  have hdet : (gl2DetHom L).comp (twistGaloisRep ρ η) = (gl2DetHom L).comp ρ * η ^ 2 := by
    ext σ : 1
    rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, gl2DetHom_apply, twistGaloisRep_def,
      map_mul, det_scalar_units, mul_comm]; simp
  rw [galoisDetCentralChar_def, galoisDetCentralChar_def, hdet, mul_right_comm,
    galoisCharToLocal_mul, sq, sq]; congr 1; exact galoisCharToLocal_mul p η η

/-! ### 2. `GL₂(ℤ_[p])`, Iwasawa Decomposition, and Continuous Borel Parabolic Induction -/

section IwasawaAndBorelInd
variable (p : ℕ) [hp : Fact p.Prime]

private lemma norm_matrix_mul_le_one {A B : Matrix (Fin 2) (Fin 2) ℚ_[p]}
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) (i j : Fin 2) : ‖(A * B) i j‖ ≤ 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have step : ∀ k : Fin 2, ‖A i k * B k j‖ ≤ 1 := fun k ↦ (norm_mul _ _).le.trans
    ((mul_le_mul (hA i k) (hB k j) (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (step 0) (step 1))

private lemma isOpen_setOf_norm_entries_le_one
    {f : GL (Fin 2) ℚ_[p] → Matrix (Fin 2) (Fin 2) ℚ_[p]} (hf : Continuous f) :
    IsOpen {g : GL (Fin 2) ℚ_[p] | ∀ i j, ‖f g i j‖ ≤ 1} := by
  rw [show {g : GL (Fin 2) ℚ_[p] | ∀ i j, ‖f g i j‖ ≤ 1} =
      ⋂ i : Fin 2, ⋂ j : Fin 2, (fun g ↦ f g i j) ⁻¹' Metric.closedBall (0 : ℚ_[p]) 1 from by
    ext g; simp [Metric.mem_closedBall, dist_zero_right]]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero).preimage
      ((continuous_id.matrix_elem i j).comp hf)

/-- The maximal compact open subgroup `GL₂(ℤ_[p])` inside `GL (Fin 2) ℚ_[p]`. -/
def gl2PadicIntOpenSubgroup : OpenSubgroup (GL (Fin 2) ℚ_[p]) where
  carrier := {g : GL (Fin 2) ℚ_[p] | (∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1) ∧
    (∀ i j, ‖((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1)}
  one_mem' := ⟨fun i j ↦ by by_cases hij : i = j <;> simp [hij],
    fun i j ↦ by by_cases hij : i = j <;> simp [hij]⟩
  mul_mem' {a b} ha hb := ⟨norm_matrix_mul_le_one p ha.1 hb.1, fun i j ↦ by
    rw [mul_inv_rev, Units.val_mul]; exact norm_matrix_mul_le_one p hb.2 ha.2 i j⟩
  inv_mem' {a} ha := ⟨ha.2, by simpa using ha.1⟩
  isOpen' := (isOpen_setOf_norm_entries_le_one p
      (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) ℚ_[p]))).inter
    (isOpen_setOf_norm_entries_le_one p
      (Units.continuous_coe_inv (M := Matrix (Fin 2) (Fin 2) ℚ_[p])))

/-- Membership characterization for the compact open subgroup `gl2PadicIntOpenSubgroup p`. -/
@[simp, grind =] theorem mem_gl2PadicIntOpenSubgroup_iff {g : GL (Fin 2) ℚ_[p]} :
    g ∈ gl2PadicIntOpenSubgroup p ↔ (∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1) ∧
      (∀ i j, ‖((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1) := by
  change g ∈ (gl2PadicIntOpenSubgroup p : Set (GL (Fin 2) ℚ_[p])) ↔ _
  rw [gl2PadicIntOpenSubgroup]; rfl

/-- The open subgroup `gl2PadicIntOpenSubgroup p` (`GL₂(ℤ_[p])`) is compact. -/
instance compactSpace_gl2PadicIntOpenSubgroup : CompactSpace (gl2PadicIntOpenSubgroup p) := by
  refine isCompact_iff_compactSpace.mp ?_
  let K : Set (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℚ_[p]) 1
  have hK : IsCompact K :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℚ_[p]) 1
  have hKmem : ∀ A : Matrix (Fin 2) (Fin 2) ℚ_[p], A ∈ K ↔ ∀ i j, ‖A i j‖ ≤ 1 := fun A ↦
    ⟨fun h i j ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using h i trivial j trivial,
     fun h i _ j _ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using h i j⟩
  let φ := ((Homeomorph.refl (Matrix (Fin 2) (Fin 2) ℚ_[p])).prodCongr
      MulOpposite.opHomeomorph.symm) ∘ Units.embedProduct (Matrix (Fin 2) (Fin 2) ℚ_[p])
  have hφ : Topology.IsClosedEmbedding φ :=
    ((Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
      Units.isClosedEmbedding_embedProduct
  rw [show (gl2PadicIntOpenSubgroup p : Set (GL (Fin 2) ℚ_[p])) = φ ⁻¹' (K ×ˢ K) from by
    ext g; simp [φ, Set.mem_prod, hKmem, mem_gl2PadicIntOpenSubgroup_iff]]
  exact hφ.isCompact_preimage (hK.prod hK)

private lemma isOpen_preimage_div_open {X : Type*} [TopologicalSpace X] {f₁ f₂ : X → ℚ_[p]}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) {U : Set ℚ_[p]} (hU : IsOpen U) :
    IsOpen {x | f₂ x ≠ 0 ∧ f₁ x / f₂ x ∈ U} := by
  rw [isOpen_iff_mem_nhds]; intro x ⟨hx2, hxU⟩
  filter_upwards [(isOpen_ne.preimage hf₂).mem_nhds hx2,
    (hf₁.continuousAt.div hf₂.continuousAt hx2).preimage_mem_nhds (hU.mem_nhds hxU)]
    with y hy1 hy2 using ⟨hy1, hy2⟩

/-- Explicit lower-unipotent matrix `!![1, 0; t, 1]` in `GL (Fin 2) ℚ_[p]`. -/
noncomputable def lowerUnipGL2 (t : ℚ_[p]) : GL (Fin 2) ℚ_[p] :=
  ⟨!![1, 0; t, 1], !![1, 0; -t, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Underlying matrix of `lowerUnipGL2 p t`. -/
@[simp, grind =] theorem lowerUnipGL2_val (t : ℚ_[p]) :
    (lowerUnipGL2 p t : Matrix (Fin 2) (Fin 2) ℚ_[p]) = !![1, 0; t, 1] := by
  rw [lowerUnipGL2]

/-- Explicit Weyl-shifted lower matrix `!![0, 1; 1, s]` in `GL (Fin 2) ℚ_[p]`. -/
noncomputable def weylLowerGL2 (s : ℚ_[p]) : GL (Fin 2) ℚ_[p] :=
  ⟨!![0, 1; 1, s], !![-s, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Underlying matrix of `weylLowerGL2 p s`. -/
@[simp, grind =] theorem weylLowerGL2_val (s : ℚ_[p]) :
    (weylLowerGL2 p s : Matrix (Fin 2) (Fin 2) ℚ_[p]) = !![0, 1; 1, s] := by
  rw [weylLowerGL2]

/-- If `‖t‖ ≤ 1`, then `lowerUnipGL2 p t` lies in `gl2PadicIntOpenSubgroup p`. -/
theorem lowerUnipGL2_mem_padicInt {t : ℚ_[p]} (ht : ‖t‖ ≤ 1) :
    lowerUnipGL2 p t ∈ gl2PadicIntOpenSubgroup p :=
  (mem_gl2PadicIntOpenSubgroup_iff p).mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [lowerUnipGL2, ht],
     fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [lowerUnipGL2, ht]⟩

/-- If `‖s‖ ≤ 1`, then `weylLowerGL2 p s` lies in `gl2PadicIntOpenSubgroup p`. -/
theorem weylLowerGL2_mem_padicInt {s : ℚ_[p]} (hs : ‖s‖ ≤ 1) :
    weylLowerGL2 p s ∈ gl2PadicIntOpenSubgroup p :=
  (mem_gl2PadicIntOpenSubgroup_iff p).mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [weylLowerGL2, hs],
     fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [weylLowerGL2, hs]⟩

private lemma bottom_row_ne_zero (g : GL (Fin 2) ℚ_[p]) :
    (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 ≠ 0 ∨ (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 ≠ 0 := by
  by_contra h; push Not at h
  exact Units.ne_zero (Matrix.GeneralLinearGroup.det g)
    (by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h.1, h.2]; ring)

private lemma entry11_ne_zero_of_norm_le {g : GL (Fin 2) ℚ_[p]}
    (h : ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ≤ ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖) :
    (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 ≠ 0 := fun hd0 ↦ by
  rcases bottom_row_ne_zero p g with hc | hd
  · exact hc (norm_eq_zero.mp (le_antisymm (by simpa [hd0] using h) (norm_nonneg _)))
  · exact hd hd0

/-- Explicit compact-subgroup factor `k ∈ GL₂(ℤ_[p])` in the Iwasawa decomposition. -/
noncomputable def iwasawaK (g : GL (Fin 2) ℚ_[p]) : gl2PadicIntOpenSubgroup p :=
  if h : ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ≤ ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖ then
    ⟨lowerUnipGL2 p ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 /
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1), lowerUnipGL2_mem_padicInt p <| by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr (entry11_ne_zero_of_norm_le p h))).mpr h⟩
  else
    ⟨weylLowerGL2 p ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 /
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0), weylLowerGL2_mem_padicInt p <| by
      have hlt := lt_of_not_ge h
      rw [norm_div]; exact (div_le_one (lt_of_le_of_lt (norm_nonneg _) hlt)).mpr hlt.le⟩

/-- Explicit Borel factor `b ∈ B(ℚ_[p])` in the Iwasawa decomposition `g = b * k`. -/
noncomputable def iwasawaB (g : GL (Fin 2) ℚ_[p]) : TauCeti.GL2Borel ℚ_[p] :=
  ⟨g * (iwasawaK p g).1⁻¹, TauCeti.GL2Borel.mem_iff.mpr <| by
    rw [iwasawaK]; split_ifs with h
    · have hd := entry11_ne_zero_of_norm_le p h
      change ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) * !![1, 0;
        -((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 /
          (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1), 1]) 1 0 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_neg, mul_div_cancel₀ _ hd, add_neg_cancel]
    · have hc : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 ≠ 0 := fun hc0 ↦ h (by simp [hc0])
      change ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) * !![-((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 /
        (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0), 1; 1, 0]) 1 0 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_neg, mul_div_cancel₀ _ hc, neg_add_cancel]⟩

/-- The explicit Iwasawa factorization `g = iwasawaB p g * iwasawaK p g`. -/
theorem iwasawa_mul (g : GL (Fin 2) ℚ_[p]) : g = (iwasawaB p g).1 * (iwasawaK p g).1 := by
  change g = (g * (iwasawaK p g).1⁻¹) * (iwasawaK p g).1; simp

/-- **Iwasawa decomposition on `GL (Fin 2) ℚ_[p]`**: `GL₂(ℚ_[p]) = B(ℚ_[p]) · GL₂(ℤ_[p])`. -/
theorem exists_borel_mul_padicInt (g : GL (Fin 2) ℚ_[p]) :
    ∃ (b : TauCeti.GL2Borel ℚ_[p]) (k : gl2PadicIntOpenSubgroup p), g = b.1 * k.1 :=
  ⟨iwasawaB p g, iwasawaK p g, iwasawa_mul p g⟩

/-- The Iwasawa lower-unipotent chart `{g ∈ GL₂(ℚ_[p]) | ‖g₁₀‖ ≤ ‖g₁₁‖}` is open. -/
theorem isOpen_norm10_le_norm11 : IsOpen {g : GL (Fin 2) ℚ_[p] |
    ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ≤ ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖} := by
  rw [show {g : GL (Fin 2) ℚ_[p] | ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ≤
      ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖} = {g : GL (Fin 2) ℚ_[p] |
        (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 ≠ 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 /
          (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 ∈ Metric.closedBall 0 1} from by
    ext g; refine ⟨fun h ↦ ⟨entry11_ne_zero_of_norm_le p h, ?_⟩, fun ⟨hd, h⟩ ↦ ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_div]
      exact (div_le_one (norm_pos_iff.mpr (entry11_ne_zero_of_norm_le p h))).mpr h
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_div] at h
      exact (div_le_one (norm_pos_iff.mpr hd)).mp h]
  exact isOpen_preimage_div_open p ((continuous_id.matrix_elem 1 0).comp Units.continuous_val)
    ((continuous_id.matrix_elem 1 1).comp Units.continuous_val)
    (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero)

private lemma continuous_iwasawaK : Continuous (iwasawaK p) := by
  have hc10 : Continuous fun g : GL (Fin 2) ℚ_[p] ↦ (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 :=
    (continuous_id.matrix_elem 1 0).comp Units.continuous_val
  have hc11 : Continuous fun g : GL (Fin 2) ℚ_[p] ↦ (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 :=
    (continuous_id.matrix_elem 1 1).comp Units.continuous_val
  have hcl : Continuous (lowerUnipGL2 p) := Units.continuous_iff.mpr <| by
    constructor <;> exact continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [lowerUnipGL2] <;> fun_prop
  have hcw : Continuous (weylLowerGL2 p) := Units.continuous_iff.mpr <| by
    constructor <;> exact continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [weylLowerGL2] <;> fun_prop
  rw [Topology.IsInducing.subtypeVal.continuous_iff, continuous_iff_continuousAt]; intro g
  by_cases hg : ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ≤ ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖
  · refine (hcl.continuousAt.comp
      (hc10.continuousAt.div hc11.continuousAt (entry11_ne_zero_of_norm_le p hg))).congr ?_
    filter_upwards [(isOpen_norm10_le_norm11 p).mem_nhds hg] with x hx
    simp [Function.comp_apply, iwasawaK, hx]
  · refine (hcw.continuousAt.comp (hc11.continuousAt.div hc10.continuousAt
      fun hc0 ↦ hg (by simp [hc0]))).congr ?_
    filter_upwards [(isOpen_lt (continuous_norm.comp hc11) (continuous_norm.comp hc10)).mem_nhds
      (lt_of_not_ge hg)] with x hx
    simp [Function.comp_apply, iwasawaK, not_le.mpr (by exact hx :
      ‖(x : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖ < ‖(x : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖)]

private lemma continuous_iwasawaB : Continuous (iwasawaB p) :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr <| continuous_id.mul
    (continuous_inv.comp (continuous_subtype_val.comp (continuous_iwasawaK p)))

private noncomputable def borelCharVal {L : Type} [NormedField L] (χ₁ χ₂ : ℚ_[p]ˣ →ₜ* Lˣ)
    (b : TauCeti.GL2Borel ℚ_[p]) : L :=
  (χ₁ (TauCeti.GL2Borel.diag b).1 : L) * (χ₂ (TauCeti.GL2Borel.diag b).2 : L)

private lemma continuous_borelCharVal {L : Type} [NormedField L] (χ₁ χ₂ : ℚ_[p]ˣ →ₜ* Lˣ) :
    Continuous (borelCharVal p χ₁ χ₂) :=
  (Units.continuous_val.comp (χ₁.continuous.comp <| continuous_to_units_of_val <|
      ((continuous_id.matrix_elem 0 0).comp
        (Units.continuous_val.comp continuous_subtype_val)).congr
        fun b ↦ (TauCeti.GL2Borel.diag_fst_val b).symm)).mul
    (Units.continuous_val.comp (χ₂.continuous.comp <| continuous_to_units_of_val <|
      ((continuous_id.matrix_elem 1 1).comp
        (Units.continuous_val.comp continuous_subtype_val)).congr
        fun b ↦ (TauCeti.GL2Borel.diag_snd_val b).symm))

section ContBorel
variable (L : Type) [NormedField L] (χ₁ χ₂ : ℚ_[p]ˣ →ₜ* Lˣ)

/-- Closed `L`-submodule of `C(GL₂(ℤ_[p]), L)` consisting of `(χ₁, χ₂)`-equivariant continuous
functions (isometric to continuous Borel parabolic induction on `GL₂(ℚ_[p])` via Iwasawa). -/
@[expose] def ContBorelIndSubmodule : Submodule L C(gl2PadicIntOpenSubgroup p, L) where
  carrier := {f : C(gl2PadicIntOpenSubgroup p, L) |
    ∀ (b : TauCeti.GL2Borel ℚ_[p]) (k : gl2PadicIntOpenSubgroup p)
      (hk : b.1 * k.1 ∈ gl2PadicIntOpenSubgroup p), f ⟨b.1 * k.1, hk⟩ =
        (χ₁ (TauCeti.GL2Borel.diag b).1 : L) * (χ₂ (TauCeti.GL2Borel.diag b).2 : L) * f k}
  zero_mem' _ _ _ := by simp
  add_mem' {f₁ f₂} h₁ h₂ b k hk := by simp [h₁ b k hk, h₂ b k hk, mul_add]
  smul_mem' c {f} hf b k hk := by simp [hf b k hk]; ring

/-- Membership characterization for `ContBorelIndSubmodule p L χ₁ χ₂`. -/
@[simp, grind =] theorem mem_contBorelIndSubmodule_iff {f : C(gl2PadicIntOpenSubgroup p, L)} :
    f ∈ ContBorelIndSubmodule p L χ₁ χ₂ ↔
      ∀ (b : TauCeti.GL2Borel ℚ_[p]) (k : gl2PadicIntOpenSubgroup p)
        (hk : b.1 * k.1 ∈ gl2PadicIntOpenSubgroup p), f ⟨b.1 * k.1, hk⟩ =
          (χ₁ (TauCeti.GL2Borel.diag b).1 : L) * (χ₂ (TauCeti.GL2Borel.diag b).2 : L) * f k :=
  Iff.rfl

/-- Banach carrier of continuous unitary Borel parabolic induction `Ind_B^{GL₂(ℚ_[p])}(χ₁ ⊗ χ₂)`. -/
abbrev ContBorelIndCarrier : Type := ↥(ContBorelIndSubmodule p L χ₁ χ₂)

/-- `ContBorelIndSubmodule p L χ₁ χ₂` is closed in `C(gl2PadicIntOpenSubgroup p, L)`. -/
theorem isClosed_contBorelIndSubmodule :
    IsClosed (ContBorelIndSubmodule p L χ₁ χ₂ : Set C(gl2PadicIntOpenSubgroup p, L)) := by
  rw [show (ContBorelIndSubmodule p L χ₁ χ₂ : Set C(gl2PadicIntOpenSubgroup p, L)) =
      ⋂ b : TauCeti.GL2Borel ℚ_[p], ⋂ k : gl2PadicIntOpenSubgroup p,
        ⋂ hk : b.1 * k.1 ∈ gl2PadicIntOpenSubgroup p,
          {f | f ⟨b.1 * k.1, hk⟩ = borelCharVal p χ₁ χ₂ b * f k} from by
    ext f; simp [borelCharVal]]
  exact isClosed_iInter fun b ↦ isClosed_iInter fun k ↦ isClosed_iInter fun hk ↦
    isClosed_eq (continuous_eval_const (⟨b.1 * k.1, hk⟩ : gl2PadicIntOpenSubgroup p))
      (continuous_const.mul (continuous_eval_const k))

variable {L χ₁ χ₂}

private noncomputable def contBorelExt (f : ContBorelIndCarrier p L χ₁ χ₂)
    (g : GL (Fin 2) ℚ_[p]) : L :=
  borelCharVal p χ₁ χ₂ (iwasawaB p g) * f.1 (iwasawaK p g)

private lemma contBorelExt_mul_borel (f : ContBorelIndCarrier p L χ₁ χ₂)
    (b : TauCeti.GL2Borel ℚ_[p]) (g : GL (Fin 2) ℚ_[p]) :
    contBorelExt p f (b.1 * g) = borelCharVal p χ₁ χ₂ b * contBorelExt p f g := by
  let b₀ := iwasawaB p g; let k₀ := iwasawaK p g
  let b₁ := iwasawaB p (b.1 * g); let k₁ := iwasawaK p (b.1 * g)
  let b₂ : TauCeti.GL2Borel ℚ_[p] := b₁⁻¹ * (b * b₀)
  have hmul : b₂.1 * k₀.1 = k₁.1 := by
    have h1 : b₁.1 * k₁.1 = b.1 * (b₀.1 * k₀.1) := by
      rw [← iwasawa_mul p (b.1 * g), ← iwasawa_mul p g]
    simpa [b₂, mul_assoc] using (show k₁.1 = b₁.1⁻¹ * (b.1 * b₀.1) * k₀.1 by
      rw [mul_assoc, mul_assoc, ← h1, inv_mul_cancel_left]).symm
  have hf := f.2 b₂ k₀ (hmul ▸ k₁.2)
  rw [show (⟨b₂.1 * k₀.1, hmul ▸ k₁.2⟩ : gl2PadicIntOpenSubgroup p) = k₁ from
    Subtype.ext hmul] at hf
  have hcmul : ∀ x y : TauCeti.GL2Borel ℚ_[p],
      borelCharVal p χ₁ χ₂ (x * y) = borelCharVal p χ₁ χ₂ x * borelCharVal p χ₁ χ₂ y :=
    fun x y ↦ by simp only [borelCharVal, map_mul, Prod.fst_mul, Prod.snd_mul, Units.val_mul]; ring
  change borelCharVal p χ₁ χ₂ b₁ * f.1 k₁ =
    borelCharVal p χ₁ χ₂ b * (borelCharVal p χ₁ χ₂ b₀ * f.1 k₀)
  change f.1 k₁ = borelCharVal p χ₁ χ₂ b₂ * f.1 k₀ at hf
  rw [hf, ← mul_assoc, ← hcmul, show b₁ * b₂ = b * b₀ from by simp [b₂], hcmul, mul_assoc]

private lemma contBorelExt_coe_padicInt (f : ContBorelIndCarrier p L χ₁ χ₂)
    (k : gl2PadicIntOpenSubgroup p) : contBorelExt p f k.1 = f.1 k := by
  let b := iwasawaB p k.1; let k₀ := iwasawaK p k.1
  have hmul : b⁻¹.1 * k.1 = k₀.1 := by
    change b.1⁻¹ * k.1 = k₀.1; rw [iwasawa_mul p k.1, inv_mul_cancel_left]
  have hf := f.2 b⁻¹ k (hmul ▸ k₀.2)
  rw [show (⟨b⁻¹.1 * k.1, hmul ▸ k₀.2⟩ : gl2PadicIntOpenSubgroup p) = k₀ from
    Subtype.ext hmul] at hf
  change borelCharVal p χ₁ χ₂ b * f.1 k₀ = f.1 k
  rw [hf, borelCharVal]; simp only [map_inv, Prod.fst_inv, Prod.snd_inv, Units.val_inv_eq_inv_val]
  have h1ne : (χ₁ (TauCeti.GL2Borel.diag b).1 : L) ≠ 0 := Units.ne_zero _
  have h2ne : (χ₂ (TauCeti.GL2Borel.diag b).2 : L) ≠ 0 := Units.ne_zero _
  field_simp [h1ne, h2ne]

private noncomputable def contBorelShiftMap (g : GL (Fin 2) ℚ_[p])
    (f : ContBorelIndCarrier p L χ₁ χ₂) : ContBorelIndCarrier p L χ₁ χ₂ :=
  ⟨⟨fun k ↦ contBorelExt p f (k.1 * g),
      ((continuous_borelCharVal p χ₁ χ₂).comp ((continuous_iwasawaB p).comp
        (continuous_subtype_val.mul continuous_const))).mul
      (f.1.continuous.comp ((continuous_iwasawaK p).comp
        (continuous_subtype_val.mul continuous_const)))⟩,
    fun b k hk ↦ by
      change contBorelExt p f ((b.1 * k.1) * g) = borelCharVal p χ₁ χ₂ b * _
      rw [mul_assoc, contBorelExt_mul_borel]; rfl⟩

private lemma norm_contBorelShiftMap_le (hχ₁ : ∀ x, ‖(χ₁ x : L)‖ = 1)
    (hχ₂ : ∀ x, ‖(χ₂ x : L)‖ = 1) (g : GL (Fin 2) ℚ_[p])
    (f : ContBorelIndCarrier p L χ₁ χ₂) : ‖contBorelShiftMap p g f‖ ≤ ‖f‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe (s := ContBorelIndSubmodule p L χ₁ χ₂) f]
  refine (ContinuousMap.norm_le _ (norm_nonneg f.1)).mpr fun k ↦ ?_
  change ‖borelCharVal p χ₁ χ₂ (iwasawaB p (k.1 * g)) * f.1 (iwasawaK p (k.1 * g))‖ ≤ ‖f.1‖
  rw [norm_mul, borelCharVal, norm_mul, hχ₁, hχ₂, one_mul, one_mul]
  exact f.1.norm_coe_le_norm _

variable (L χ₁ χ₂)

/-- Continuous unitary Borel parabolic induction `Ind_B^{GL₂(ℚ_[p])}(χ₁ ⊗ χ₂)^cont` on
`ContBorelIndCarrier p L χ₁ χ₂` for continuous unitary characters `χ₁, χ₂ : ℚ_[p]ˣ →ₜ* Lˣ`. -/
noncomputable def contBorelParabolicInd (hχ₁ : ∀ x, ‖(χ₁ x : L)‖ = 1)
    (hχ₂ : ∀ x, ‖(χ₂ x : L)‖ = 1) :
    ContRepresentation L (GL (Fin 2) ℚ_[p]) (ContBorelIndCarrier p L χ₁ χ₂) :=
  .ofMonoidHom
    { toFun g := ({ toFun := contBorelShiftMap p g
                    map_add' f₁ f₂ := Subtype.ext <| ContinuousMap.ext fun k ↦ by
                      change contBorelExt p (f₁ + f₂) (k.1 * g) =
                        contBorelExt p f₁ (k.1 * g) + contBorelExt p f₂ (k.1 * g)
                      simp [contBorelExt, mul_add]
                    map_smul' c f := Subtype.ext <| ContinuousMap.ext fun k ↦ by
                      change contBorelExt p (c • f) (k.1 * g) = c * contBorelExt p f (k.1 * g)
                      simp [contBorelExt]; ring } :
          ContBorelIndCarrier p L χ₁ χ₂ →ₗ[L] ContBorelIndCarrier p L χ₁ χ₂).mkContinuous 1
          fun f ↦ by rw [one_mul]; exact norm_contBorelShiftMap_le p hχ₁ hχ₂ g f
      map_one' := ContinuousLinearMap.ext fun f ↦ Subtype.ext <| ContinuousMap.ext fun k ↦ by
        change contBorelExt p f (k.1 * 1) = f.1 k; rw [mul_one, contBorelExt_coe_padicInt]
      map_mul' g₁ g₂ := ContinuousLinearMap.ext fun f ↦ Subtype.ext <| ContinuousMap.ext fun k ↦ by
        have hshift : ∀ x, contBorelExt p (contBorelShiftMap p g₂ f) x =
            contBorelExt p f (x * g₂) := fun x ↦ by
          change borelCharVal p χ₁ χ₂ (iwasawaB p x) * contBorelExt p f ((iwasawaK p x).1 * g₂) = _
          rw [← contBorelExt_mul_borel, ← mul_assoc, ← iwasawa_mul p x]
        change contBorelExt p f (k.1 * (g₁ * g₂)) =
          contBorelExt p (contBorelShiftMap p g₂ f) (k.1 * g₁)
        rw [hshift, mul_assoc] }

/-- Evaluation of the continuous Borel parabolic induction action at `x ∈ GL₂(ℤ_[p])`. -/
@[simp, grind =] theorem contBorelParabolicInd_apply (hχ₁ : ∀ x, ‖(χ₁ x : L)‖ = 1)
    (hχ₂ : ∀ x, ‖(χ₂ x : L)‖ = 1) (g : GL (Fin 2) ℚ_[p])
    (f : ContBorelIndCarrier p L χ₁ χ₂) (x : gl2PadicIntOpenSubgroup p) :
    (contBorelParabolicInd p L χ₁ χ₂ hχ₁ hχ₂ g f).1 x =
      (χ₁ (TauCeti.GL2Borel.diag (iwasawaB p (x.1 * g))).1 : L) *
        (χ₂ (TauCeti.GL2Borel.diag (iwasawaB p (x.1 * g))).2 : L) *
          f.1 (iwasawaK p (x.1 * g)) := by rw [contBorelParabolicInd]; rfl

/-- Right-translation formula for `contBorelParabolicInd` restricted to `k ∈ GL₂(ℤ_[p])`. -/
theorem contBorelParabolicInd_apply_padicInt (hχ₁ : ∀ x, ‖(χ₁ x : L)‖ = 1)
    (hχ₂ : ∀ x, ‖(χ₂ x : L)‖ = 1) (k : gl2PadicIntOpenSubgroup p)
    (f : ContBorelIndCarrier p L χ₁ χ₂) (x : gl2PadicIntOpenSubgroup p) :
    (contBorelParabolicInd p L χ₁ χ₂ hχ₁ hχ₂ k.1 f).1 x = f.1 (x * k) := by
  rw [contBorelParabolicInd]; exact contBorelExt_coe_padicInt p f (x * k)

private lemma continuous_action_contBorelParabolicInd (hχ₁ : ∀ x, ‖(χ₁ x : L)‖ = 1)
    (hχ₂ : ∀ x, ‖(χ₂ x : L)‖ = 1) :
    Continuous (fun q : GL (Fin 2) ℚ_[p] × ContBorelIndCarrier p L χ₁ χ₂ ↦
      contBorelParabolicInd p L χ₁ χ₂ hχ₁ hχ₂ q.1 q.2) := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hprod : Continuous (fun q : (GL (Fin 2) ℚ_[p] × ContBorelIndCarrier p L χ₁ χ₂) ×
      gl2PadicIntOpenSubgroup p ↦ q.2.1 * q.1.1) :=
    (continuous_subtype_val.comp continuous_snd).mul (continuous_fst.comp continuous_fst)
  exact ((continuous_borelCharVal p χ₁ χ₂).comp ((continuous_iwasawaB p).comp hprod)).mul
    (continuous_eval.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
      ((continuous_iwasawaK p).comp hprod)))

/-- Every continuous unitary Borel parabolic induction over a complete field is norm-unitary. -/
theorem isBanachNormUnitary_contBorelParabolicInd [CompleteSpace L] (hχ₁ : ∀ x, ‖(χ₁ x : L)‖ = 1)
    (hχ₂ : ∀ x, ‖(χ₂ x : L)‖ = 1) :
    (contBorelParabolicInd p L χ₁ χ₂ hχ₁ hχ₂).IsBanachNormUnitary := by
  refine ⟨(isClosed_contBorelIndSubmodule p L χ₁ χ₂).completeSpace_coe,
    continuous_action_contBorelParabolicInd p L χ₁ χ₂ hχ₁ hχ₂, fun g f ↦
      le_antisymm (norm_contBorelShiftMap_le p hχ₁ hχ₂ g f) ?_⟩
  have hinv := norm_contBorelShiftMap_le p hχ₁ hχ₂ g⁻¹ (contBorelParabolicInd p L χ₁ χ₂ hχ₁ hχ₂ g f)
  change ‖((contBorelParabolicInd p L χ₁ χ₂ hχ₁ hχ₂ g⁻¹ *
      contBorelParabolicInd p L χ₁ χ₂ hχ₁ hχ₂ g) f)‖ ≤ _ at hinv
  rwa [← map_mul, inv_mul_cancel, map_one] at hinv
end ContBorel

/-- A continuous `GL₂(ℚ_[p])`-representation on a complete Banach space admitting a
`GL₂(ℤ_[p])`-equivariant linear isometry into `Fin 1 → C(GL₂(ℤ_[p]), L)` is admissible Banach. -/
theorem isAdmissibleBanach_of_padicInt_isometry {L B : Type} [NormedField L]
    [NormedAddCommGroup B] [NormedSpace L B] [CompleteSpace B]
    {π : ContRepresentation L (GL (Fin 2) ℚ_[p]) B}
    (hcont : Continuous fun q : GL (Fin 2) ℚ_[p] × B ↦ π q.1 q.2)
    (jLin : B →ₗ[L] (Fin 1 → C(gl2PadicIntOpenSubgroup p, L))) (hjnorm : ∀ v, ‖jLin v‖ = ‖v‖)
    (hjequiv : ∀ (k : gl2PadicIntOpenSubgroup p) (v : B) (i : Fin 1)
      (x : gl2PadicIntOpenSubgroup p), jLin (π k.1 v) i x = jLin v i (x * k)) :
    π.IsAdmissibleBanach := by
  let j := jLin.mkContinuous 1 fun v ↦ by rw [hjnorm, one_mul]
  have hj_iso : Isometry j := AddMonoidHomClass.isometry_of_norm j.toLinearMap hjnorm
  exact ⟨inferInstance, hcont, gl2PadicIntOpenSubgroup p, inferInstance, 1, j,
    ⟨hj_iso.isEmbedding, hj_iso.isUniformInducing.isComplete_range.isClosed⟩,
    fun k v ↦ by ext i x; exact hjequiv k v i x⟩

/-- Every continuous unitary Borel parabolic induction over a complete field is admissible. -/
theorem isAdmissibleBanach_contBorelParabolicInd (L : Type) [NormedField L] [CompleteSpace L]
    (χ₁ χ₂ : ℚ_[p]ˣ →ₜ* Lˣ) (hχ₁ : ∀ x, ‖(χ₁ x : L)‖ = 1) (hχ₂ : ∀ x, ‖(χ₂ x : L)‖ = 1) :
    (contBorelParabolicInd p L χ₁ χ₂ hχ₁ hχ₂).IsAdmissibleBanach := by
  have : CompleteSpace (ContBorelIndCarrier p L χ₁ χ₂) :=
    (isClosed_contBorelIndSubmodule p L χ₁ χ₂).completeSpace_coe
  exact isAdmissibleBanach_of_padicInt_isometry p
    (continuous_action_contBorelParabolicInd p L χ₁ χ₂ hχ₁ hχ₂)
    ⟨⟨fun f _ ↦ f.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    (fun f ↦ le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun _ ↦ le_rfl)
      (norm_le_pi_norm (fun _ : Fin 1 ↦ f.1) 0))
    (fun k f _ x ↦ contBorelParabolicInd_apply_padicInt p L χ₁ χ₂ hχ₁ hχ₂ k f x)

end IwasawaAndBorelInd

end PadicLanglands
