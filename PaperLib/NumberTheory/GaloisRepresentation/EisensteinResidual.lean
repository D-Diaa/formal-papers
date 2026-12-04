module

public import PaperLib.NumberTheory.GaloisRepresentation.TateTwist
public import PaperLib.NumberTheory.GaloisDeformation.ModularGaloisRep
public import TauCeti.NumberTheory.Padics.RingHoms

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SemidirectProduct
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational

/-!
# Residual Eisenstein Galois Representations and Non-Split Extensions

This module formalizes mod-$p$ cyclotomic characters $\omega_{p, K, F} : G_K \to F^\times$,
two-dimensional semisimplification, upper-triangular and reducible extensions, non-split extensions,
Eisenstein residual representations $\bar{\rho} : G_{\mathbb{Q}} \to \mathrm{GL}_2(F)$, and
$G$-fixed subspaces $H^0(G, \rho)$ over arbitrary fields $F$:

1. **Mod-$p$ cyclotomic character**: `GaloisRepresentation.modPCyclotomicChar` (`_def`, `_apply`,
   `coe_modPCyclotomicChar_apply`, `modPCyclotomicChar_pow_sub_one`,
   `modPCyclotomicChar_comp_map`, `modPCyclotomicChar_ne_one_rat`).
2. **Semisimplification, reducible, non-split, and Eisenstein predicates**:
   `GaloisRepresentation.IsSemisimplificationTwo`, `GaloisRepresentation.IsUpperTriangularRep`,
   `GaloisRepresentation.IsReducibleExtension`, `GaloisRepresentation.IsNonSplitExtension`, and
   `GaloisRepresentation.IsEisensteinResidual` with `@[simp]`/`_def` unfolding, symmetry,
   conjugation invariance, and pullback APIs.
3. **$G$-fixed subspaces and vanishing of $H^0(G, \rho)$**:
   `GaloisRepresentation.fixedSubspace`, `fixedSubspace_conjRep_eq_bot_iff`,
   `IsNonSplitExtension.fixedSubspace_eq_bot`, and
   `IsSemisimplificationTwo.fixedSubspace_eq_bot_of_ne_one`.
4. **Concrete positive and negative witnesses (under standard Lean axioms)**:
   `unipotentExtensionRep`, `isNonSplitExtension_unipotentExtensionRep`,
   `not_isNonSplitExtension_diagRep_one`, `exists_isNonSplitExtension_fixedSubspace_eq_bot`,
   `isEisensteinResidual_diagRep_one_modPCyclotomicChar`, and
   `not_isEisensteinResidual_diagRep_one_one`.
-/

@[expose] public section

open Matrix Matrix.GeneralLinearGroup PaperLib.Matrix.GeneralLinearGroup

namespace GaloisRepresentation

/-! ### 1. The mod-`p` cyclotomic character -/

section ModPCyclotomicChar

variable (p : ℕ) [Fact p.Prime] (K F : Type*) [Field K] [Field F] [CharP F p]

/-- The mod-$p$ cyclotomic character $\omega_{p, K, F} : G_K \to F^\times$ over a field $F$ of
characteristic $p$, obtained by reducing `TauCeti.localCyclotomicCharacter p K` modulo $p$ and
mapping into $F^\times$. -/
noncomputable def modPCyclotomicChar : Field.absoluteGaloisGroup K →* Fˣ :=
  (Units.map ((ZMod.castHom dvd_rfl F).comp PadicInt.toZMod).toMonoidHom).comp
    (TauCeti.localCyclotomicCharacter p K)

/-- Definitional unfolding of `GaloisRepresentation.modPCyclotomicChar`. -/
theorem modPCyclotomicChar_def :
    modPCyclotomicChar p K F =
      (Units.map ((ZMod.castHom dvd_rfl F).comp PadicInt.toZMod).toMonoidHom).comp
        (TauCeti.localCyclotomicCharacter p K) :=
  rfl

/-- Evaluation of `GaloisRepresentation.modPCyclotomicChar p K F` at `σ : G_K` in `Fˣ`. -/
@[simp, grind =]
theorem modPCyclotomicChar_apply (σ : Field.absoluteGaloisGroup K) :
    modPCyclotomicChar p K F σ =
      Units.map ((ZMod.castHom dvd_rfl F).comp PadicInt.toZMod).toMonoidHom
        (TauCeti.localCyclotomicCharacter p K σ) :=
  rfl

/-- Underlying scalar value of `GaloisRepresentation.modPCyclotomicChar p K F σ` in `F`. -/
@[grind =]
theorem coe_modPCyclotomicChar_apply (σ : Field.absoluteGaloisGroup K) :
    (modPCyclotomicChar p K F σ : F) =
      ZMod.castHom dvd_rfl F
        (PadicInt.toZMod (TauCeti.localCyclotomicCharacter p K σ : ℤ_[p])) :=
  rfl

/-- Since $\omega_{p, K, F}$ factors through $\mathbb{F}_p^\times$, we have
$\omega_{p, K, F}^{p - 1} = 1$. -/
@[simp, grind =]
theorem modPCyclotomicChar_pow_sub_one : modPCyclotomicChar p K F ^ (p - 1) = 1 := by
  ext σ
  change (((modPCyclotomicChar p K F σ) ^ (p - 1) : Fˣ) : F) = ((1 : Fˣ) : F)
  rw [Units.val_pow_eq_pow_val, Units.val_one, coe_modPCyclotomicChar_apply, ← map_pow]
  have hu : (Units.map (PadicInt.toZMod (p := p)).toMonoidHom
      (TauCeti.localCyclotomicCharacter p K σ)) ^ (p - 1) = 1 :=
    ZMod.units_pow_card_sub_one_eq_one p _
  have hu' : (PadicInt.toZMod (TauCeti.localCyclotomicCharacter p K σ : ℤ_[p])) ^ (p - 1) = 1 :=
    congrArg Units.val hu
  rw [hu', map_one]

/-- Naturality of `GaloisRepresentation.modPCyclotomicChar` along a field embedding
$\psi : K \to L$: restricting $\omega_{p, K, F}$ along `Field.absoluteGaloisGroup.map ψ` yields
$\omega_{p, L, F}$. -/
@[simp, grind =]
theorem modPCyclotomicChar_comp_map {L : Type*} [Field L] (ψ : K →+* L) :
    (modPCyclotomicChar p K F).comp (Field.absoluteGaloisGroup.map ψ) =
      modPCyclotomicChar p L F := by
  ext τ
  change (((modPCyclotomicChar p K F (Field.absoluteGaloisGroup.map ψ τ) : Fˣ) : F)) =
    ((modPCyclotomicChar p L F τ : Fˣ) : F)
  rw [coe_modPCyclotomicChar_apply, coe_modPCyclotomicChar_apply,
    TauCeti.localCyclotomicCharacter_map]

/-- For every odd prime $p > 2$ and every field $F$ of characteristic $p$, the rational mod-$p$
cyclotomic character $\omega_{p, \mathbb{Q}, F} : G_{\mathbb{Q}} \to F^\times$ is nontrivial. -/
theorem modPCyclotomicChar_ne_one_rat (hp2 : 2 < p) :
    modPCyclotomicChar p ℚ F ≠ 1 := by
  have hcard : 1 < Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]
    omega
  obtain ⟨u0, u1, hu⟩ := Fintype.one_lt_card_iff_nontrivial.mp hcard
  have hex : ∃ u : (ZMod p)ˣ, u ≠ 1 := by
    by_cases h1 : u0 = 1
    · exact ⟨u1, h1 ▸ hu.symm⟩
    · exact ⟨u0, h1⟩
  rcases hex with ⟨u, hu1⟩
  have hdiv : p ∣ p ^ 1 := dvd_pow_self p Nat.one_ne_zero
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hdiv u
  obtain ⟨w, hw⟩ := PadicInt.unitsToZModPow_surjective (p := p) 1 v
  obtain ⟨σ, hσ⟩ := TauCeti.surjective_localCyclotomicCharacter_rat p w
  intro htriv
  have hval : (modPCyclotomicChar p ℚ F σ : F) = 1 := by
    rw [htriv, MonoidHom.one_apply, Units.val_one]
  rw [coe_modPCyclotomicChar_apply, hσ,
    ← PadicInt.cast_toZModPow_eq_toZMod Nat.one_ne_zero (w : ℤ_[p]),
    ← PadicInt.coe_unitsToZModPow_apply 1 w, hw, ← ZMod.unitsMap_val hdiv v, hv] at hval
  have hinj := ZMod.castHom_injective (n := p) F
  have hu_eq : (u : ZMod p) = 1 := hinj (hval.trans (map_one _).symm)
  exact hu1 (Units.ext hu_eq)

end ModPCyclotomicChar

/-! ### 2. Semisimplification, upper-triangular, non-split, and Eisenstein predicates -/

section RepPredicates

variable {G F : Type*} [Group G] [Field F]

/-- Two-dimensional representation $\rho : G \to \mathrm{GL}_2(F)$ has semisimplification
$\varphi \oplus \psi$ if $\mathrm{tr}\,\rho(g) = \varphi(g) + \psi(g)$ and
$\det \rho(g) = \varphi(g)\psi(g)$ for all $g \in G$. -/
def IsSemisimplificationTwo (ρ : G →* GL (Fin 2) F) (φ ψ : G →* Fˣ) : Prop :=
  ∀ g : G,
    (ρ g : Matrix (Fin 2) (Fin 2) F).trace = (φ g : F) + (ψ g : F) ∧
      (ρ g : Matrix (Fin 2) (Fin 2) F).det = (φ g : F) * (ψ g : F)

/-- Definitional unfolding of `GaloisRepresentation.IsSemisimplificationTwo`. -/
theorem isSemisimplificationTwo_def (ρ : G →* GL (Fin 2) F) (φ ψ : G →* Fˣ) :
    IsSemisimplificationTwo ρ φ ψ =
      ∀ g : G,
        (ρ g : Matrix (Fin 2) (Fin 2) F).trace = (φ g : F) + (ψ g : F) ∧
          (ρ g : Matrix (Fin 2) (Fin 2) F).det = (φ g : F) * (ψ g : F) :=
  rfl

/-- Equivalence characterization of `GaloisRepresentation.IsSemisimplificationTwo`. -/
@[simp, grind =]
theorem isSemisimplificationTwo_iff {ρ : G →* GL (Fin 2) F} {φ ψ : G →* Fˣ} :
    IsSemisimplificationTwo ρ φ ψ ↔
      ∀ g : G,
        (ρ g : Matrix (Fin 2) (Fin 2) F).trace = (φ g : F) + (ψ g : F) ∧
          (ρ g : Matrix (Fin 2) (Fin 2) F).det = (φ g : F) * (ψ g : F) :=
  Iff.rfl

/-- Symmetry of the characters $(\varphi, \psi)$ in `IsSemisimplificationTwo`. -/
theorem IsSemisimplificationTwo.symm {ρ : G →* GL (Fin 2) F} {φ ψ : G →* Fˣ}
    (h : IsSemisimplificationTwo ρ φ ψ) : IsSemisimplificationTwo ρ ψ φ := fun g ↦
  ⟨(h g).1.trans (add_comm _ _), (h g).2.trans (mul_comm _ _)⟩

/-- `IsSemisimplificationTwo` is invariant under conjugation by any $P \in \mathrm{GL}_2(F)$. -/
@[grind =]
theorem isSemisimplificationTwo_conjRep (P : GL (Fin 2) F) (ρ : G →* GL (Fin 2) F)
    (φ ψ : G →* Fˣ) :
    IsSemisimplificationTwo (conjRep P ρ) φ ψ ↔ IsSemisimplificationTwo ρ φ ψ := by
  simp only [isSemisimplificationTwo_iff, trace_conjRep_apply, det_conjRep_apply]

/-- The diagonal representation `diagRep φ ψ` has semisimplification $\varphi \oplus \psi$. -/
theorem isSemisimplificationTwo_diagRep (φ ψ : G →* Fˣ) :
    IsSemisimplificationTwo (diagRep φ ψ) φ ψ := fun g ↦
  ⟨trace_diagRep_apply φ ψ g, det_diagRep_apply φ ψ g⟩

/-- Pullback of `IsSemisimplificationTwo` along a group homomorphism $f : H \to G$. -/
theorem IsSemisimplificationTwo.comp {H : Type*} [Group H] {ρ : G →* GL (Fin 2) F}
    {φ ψ : G →* Fˣ} (h : IsSemisimplificationTwo ρ φ ψ) (f : H →* G) :
    IsSemisimplificationTwo (ρ.comp f) (φ.comp f) (ψ.comp f) := fun x ↦
  h (f x)

/-- Representation $\rho : G \to \mathrm{GL}_2(F)$ is upper-triangular with diagonal characters
$\varphi$ and $\psi$ if $\rho(g)_{0,0} = \varphi(g)$, $\rho(g)_{1,0} = 0$, and
$\rho(g)_{1,1} = \psi(g)$ for all $g \in G$. -/
def IsUpperTriangularRep (ρ : G →* GL (Fin 2) F) (φ ψ : G →* Fˣ) : Prop :=
  ∀ g : G,
    (ρ g : Matrix (Fin 2) (Fin 2) F) 0 0 = (φ g : F) ∧
      (ρ g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
      (ρ g : Matrix (Fin 2) (Fin 2) F) 1 1 = (ψ g : F)

/-- Definitional unfolding of `GaloisRepresentation.IsUpperTriangularRep`. -/
theorem isUpperTriangularRep_def (ρ : G →* GL (Fin 2) F) (φ ψ : G →* Fˣ) :
    IsUpperTriangularRep ρ φ ψ =
      ∀ g : G,
        (ρ g : Matrix (Fin 2) (Fin 2) F) 0 0 = (φ g : F) ∧
          (ρ g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
          (ρ g : Matrix (Fin 2) (Fin 2) F) 1 1 = (ψ g : F) :=
  rfl

/-- Equivalence characterization of `GaloisRepresentation.IsUpperTriangularRep`. -/
@[simp, grind =]
theorem isUpperTriangularRep_iff {ρ : G →* GL (Fin 2) F} {φ ψ : G →* Fˣ} :
    IsUpperTriangularRep ρ φ ψ ↔
      ∀ g : G,
        (ρ g : Matrix (Fin 2) (Fin 2) F) 0 0 = (φ g : F) ∧
          (ρ g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
          (ρ g : Matrix (Fin 2) (Fin 2) F) 1 1 = (ψ g : F) :=
  Iff.rfl

/-- Pullback of `IsUpperTriangularRep` along a group homomorphism $f : H \to G$. -/
theorem IsUpperTriangularRep.comp {H : Type*} [Group H] {ρ : G →* GL (Fin 2) F}
    {φ ψ : G →* Fˣ} (h : IsUpperTriangularRep ρ φ ψ) (f : H →* G) :
    IsUpperTriangularRep (ρ.comp f) (φ.comp f) (ψ.comp f) := fun x ↦
  h (f x)

/-- Representation $\rho : G \to \mathrm{GL}_2(F)$ is a reducible extension of $\psi$ by
$\varphi$ if some $\mathrm{GL}_2(F)$-conjugate of $\rho$ is upper-triangular with diagonal
characters $\varphi$ and $\psi$. -/
def IsReducibleExtension (ρ : G →* GL (Fin 2) F) (φ ψ : G →* Fˣ) : Prop :=
  ∃ P : GL (Fin 2) F, IsUpperTriangularRep (conjRep P ρ) φ ψ

/-- Definitional unfolding of `GaloisRepresentation.IsReducibleExtension`. -/
theorem isReducibleExtension_def (ρ : G →* GL (Fin 2) F) (φ ψ : G →* Fˣ) :
    IsReducibleExtension ρ φ ψ =
      ∃ P : GL (Fin 2) F, IsUpperTriangularRep (conjRep P ρ) φ ψ :=
  rfl

/-- Equivalence characterization of `GaloisRepresentation.IsReducibleExtension`. -/
@[simp, grind =]
theorem isReducibleExtension_iff {ρ : G →* GL (Fin 2) F} {φ ψ : G →* Fˣ} :
    IsReducibleExtension ρ φ ψ ↔
      ∃ P : GL (Fin 2) F, IsUpperTriangularRep (conjRep P ρ) φ ψ :=
  Iff.rfl

/-- Conjugating $\rho$ preserves `IsReducibleExtension`. -/
@[grind =]
theorem isReducibleExtension_conjRep (P : GL (Fin 2) F) (ρ : G →* GL (Fin 2) F)
    (φ ψ : G →* Fˣ) :
    IsReducibleExtension (conjRep P ρ) φ ψ ↔ IsReducibleExtension ρ φ ψ := by
  refine ⟨fun ⟨Q, hQ⟩ ↦ ⟨Q * P, ?_⟩, fun ⟨Q, hQ⟩ ↦ ⟨Q * P⁻¹, ?_⟩⟩
  · rwa [conjRep_mul]
  · rwa [conjRep_mul, ← conjRep_mul P⁻¹ P, inv_mul_cancel, conjRep_one]

/-- Pullback of `IsReducibleExtension` along a group homomorphism $f : H \to G$. -/
theorem IsReducibleExtension.comp {H : Type*} [Group H] {ρ : G →* GL (Fin 2) F}
    {φ ψ : G →* Fˣ} (h : IsReducibleExtension ρ φ ψ) (f : H →* G) :
    IsReducibleExtension (ρ.comp f) (φ.comp f) (ψ.comp f) := by
  rcases h with ⟨P, hP⟩
  refine ⟨P, fun x ↦ ?_⟩
  simpa [conjRep_apply] using hP (f x)

/-- Representation $\rho : G \to \mathrm{GL}_2(F)$ is a non-split extension of $\psi$ by
$\varphi$ if it is a reducible extension with diagonal characters $\varphi, \psi$ and is not
$\mathrm{GL}_2(F)$-conjugate to `diagRep φ ψ`. -/
def IsNonSplitExtension (ρ : G →* GL (Fin 2) F) (φ ψ : G →* Fˣ) : Prop :=
  IsReducibleExtension ρ φ ψ ∧ ∀ P : GL (Fin 2) F, conjRep P ρ ≠ diagRep φ ψ

/-- Definitional unfolding of `GaloisRepresentation.IsNonSplitExtension`. -/
theorem isNonSplitExtension_def (ρ : G →* GL (Fin 2) F) (φ ψ : G →* Fˣ) :
    IsNonSplitExtension ρ φ ψ =
      (IsReducibleExtension ρ φ ψ ∧ ∀ P : GL (Fin 2) F, conjRep P ρ ≠ diagRep φ ψ) :=
  rfl

/-- Equivalence characterization of `GaloisRepresentation.IsNonSplitExtension`. -/
@[simp, grind =]
theorem isNonSplitExtension_iff {ρ : G →* GL (Fin 2) F} {φ ψ : G →* Fˣ} :
    IsNonSplitExtension ρ φ ψ ↔
      IsReducibleExtension ρ φ ψ ∧ ∀ P : GL (Fin 2) F, conjRep P ρ ≠ diagRep φ ψ :=
  Iff.rfl

/-- Conjugating $\rho$ preserves `IsNonSplitExtension`. -/
@[grind =]
theorem isNonSplitExtension_conjRep (P : GL (Fin 2) F) (ρ : G →* GL (Fin 2) F)
    (φ ψ : G →* Fˣ) :
    IsNonSplitExtension (conjRep P ρ) φ ψ ↔ IsNonSplitExtension ρ φ ψ := by
  rw [isNonSplitExtension_iff, isNonSplitExtension_iff, isReducibleExtension_conjRep]
  refine and_congr_right fun _ ↦ ⟨fun h Q hQ ↦ ?_, fun h Q hQ ↦ ?_⟩
  · exact h (Q * P⁻¹) (by rw [conjRep_mul, ← conjRep_mul P⁻¹ P, inv_mul_cancel, conjRep_one, hQ])
  · exact h (Q * P) (by rw [conjRep_mul, hQ])

end RepPredicates

section EisensteinResidual

/-- A residual representation $\rho : G_{\mathbb{Q}} \to \mathrm{GL}_2(F)$ over a field $F$ of
characteristic $p$ is *Eisenstein* with characters $(\varphi, \psi)$ if its semisimplification is
$\varphi \oplus \psi$ and $\varphi \psi = \omega_{p, \mathbb{Q}, F}$. -/
def IsEisensteinResidual (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p]
    (ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 2) F)
    (φ ψ : Field.absoluteGaloisGroup ℚ →* Fˣ) : Prop :=
  IsSemisimplificationTwo ρ φ ψ ∧ φ * ψ = modPCyclotomicChar p ℚ F

/-- Definitional unfolding of `GaloisRepresentation.IsEisensteinResidual`. -/
theorem isEisensteinResidual_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p]
    (ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 2) F)
    (φ ψ : Field.absoluteGaloisGroup ℚ →* Fˣ) :
    IsEisensteinResidual p F ρ φ ψ =
      (IsSemisimplificationTwo ρ φ ψ ∧ φ * ψ = modPCyclotomicChar p ℚ F) :=
  rfl

/-- Equivalence characterization of `GaloisRepresentation.IsEisensteinResidual`. -/
@[simp, grind =]
theorem isEisensteinResidual_iff (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p]
    {ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 2) F}
    {φ ψ : Field.absoluteGaloisGroup ℚ →* Fˣ} :
    IsEisensteinResidual p F ρ φ ψ ↔
      IsSemisimplificationTwo ρ φ ψ ∧ φ * ψ = modPCyclotomicChar p ℚ F :=
  Iff.rfl

/-- Symmetry of the characters $(\varphi, \psi)$ in `IsEisensteinResidual`. -/
theorem IsEisensteinResidual.symm {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [CharP F p]
    {ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 2) F}
    {φ ψ : Field.absoluteGaloisGroup ℚ →* Fˣ} (h : IsEisensteinResidual p F ρ φ ψ) :
    IsEisensteinResidual p F ρ ψ φ :=
  ⟨h.1.symm, (mul_comm ψ φ).trans h.2⟩

/-- Conjugating $\rho$ preserves `IsEisensteinResidual`. -/
@[grind =]
theorem isEisensteinResidual_conjRep (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p]
    (P : GL (Fin 2) F) (ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 2) F)
    (φ ψ : Field.absoluteGaloisGroup ℚ →* Fˣ) :
    IsEisensteinResidual p F (conjRep P ρ) φ ψ ↔ IsEisensteinResidual p F ρ φ ψ := by
  simp only [isEisensteinResidual_iff, isSemisimplificationTwo_conjRep]

end EisensteinResidual

/-! ### 3. Fixed subspace and vanishing of `H^0` for non-split extensions -/

section FixedSubspace

variable {G F : Type*} [Group G] [Field F]

/-- The $G$-fixed subspace $H^0(G, \rho) \subseteq F^2$ of a representation
$\rho : G \to \mathrm{GL}_2(F)$. -/
def fixedSubspace (ρ : G →* GL (Fin 2) F) : Submodule F (Fin 2 → F) where
  carrier := {v | ∀ g : G, (ρ g : Matrix (Fin 2) (Fin 2) F).mulVec v = v}
  zero_mem' g := Matrix.mulVec_zero _
  add_mem' {u v} hu hv g := by rw [Matrix.mulVec_add, hu g, hv g]
  smul_mem' c {v} hv g := by rw [Matrix.mulVec_smul, hv g]

/-- Definitional unfolding of `GaloisRepresentation.fixedSubspace`. -/
theorem fixedSubspace_def (ρ : G →* GL (Fin 2) F) :
    (fixedSubspace ρ : Set (Fin 2 → F)) =
      {v | ∀ g : G, (ρ g : Matrix (Fin 2) (Fin 2) F).mulVec v = v} :=
  rfl

/-- Membership characterization for `GaloisRepresentation.fixedSubspace`. -/
@[simp, grind =]
theorem mem_fixedSubspace_iff {ρ : G →* GL (Fin 2) F} {v : Fin 2 → F} :
    v ∈ fixedSubspace ρ ↔ ∀ g : G, (ρ g : Matrix (Fin 2) (Fin 2) F).mulVec v = v :=
  Iff.rfl

private theorem mulVec_conjRep_eq (P : GL (Fin 2) F) (ρ : G →* GL (Fin 2) F) (g : G)
    (v : Fin 2 → F) :
    ((conjRep P ρ g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec
        ((P : Matrix (Fin 2) (Fin 2) F).mulVec v) =
      (P : Matrix (Fin 2) (Fin 2) F).mulVec
        ((ρ g : Matrix (Fin 2) (Fin 2) F).mulVec v) := by
  rw [conjRep_apply, Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

/-- Conjugating $\rho$ preserves triviality of the $G$-fixed subspace $H^0(G, \rho) = 0$. -/
@[simp, grind =]
theorem fixedSubspace_conjRep_eq_bot_iff (P : GL (Fin 2) F) (ρ : G →* GL (Fin 2) F) :
    fixedSubspace (conjRep P ρ) = ⊥ ↔ fixedSubspace ρ = ⊥ := by
  simp only [Submodule.eq_bot_iff, mem_fixedSubspace_iff]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · have hPv : (P : Matrix (Fin 2) (Fin 2) F).mulVec v = 0 :=
      h _ fun g ↦ by rw [mulVec_conjRep_eq, hv g]
    have hinv := congrArg ((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec hPv
    rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  · have hPinv : ((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec v = 0 := by
      refine h _ fun g ↦ ?_
      have h1 := congrArg ((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec (hv g)
      have h2 :
          ((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec
            (((conjRep P ρ g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec v) =
          ((ρ g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec
            (((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec v) := by
        rw [conjRep_apply, Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul,
          Matrix.one_mul]
      exact h2.symm.trans h1
    have hmul := congrArg (P : Matrix (Fin 2) (Fin 2) F).mulVec hPinv
    rwa [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul

/-- An upper-triangular representation with diagonal characters $\varphi, \psi$ has
semisimplification $\varphi \oplus \psi$. -/
theorem IsUpperTriangularRep.isSemisimplificationTwo {ρ : G →* GL (Fin 2) F} {φ ψ : G →* Fˣ}
    (h : IsUpperTriangularRep ρ φ ψ) : IsSemisimplificationTwo ρ φ ψ := by
  intro g
  rcases h g with ⟨h00, h10, h11⟩
  rw [Matrix.trace_fin_two, Matrix.det_fin_two, h00, h10, h11]
  exact ⟨rfl, by ring⟩

/-- A reducible extension of $\psi$ by $\varphi$ has semisimplification $\varphi \oplus \psi$. -/
theorem IsReducibleExtension.isSemisimplificationTwo {ρ : G →* GL (Fin 2) F} {φ ψ : G →* Fˣ}
    (h : IsReducibleExtension ρ φ ψ) : IsSemisimplificationTwo ρ φ ψ := by
  rcases h with ⟨P, hP⟩
  exact (isSemisimplificationTwo_conjRep P ρ φ ψ).mp hP.isSemisimplificationTwo

/-- Every diagonal representation `diagRep φ ψ` is a reducible extension of $\psi$ by $\varphi$.
-/
theorem isReducibleExtension_diagRep (φ ψ : G →* Fˣ) :
    IsReducibleExtension (diagRep φ ψ) φ ψ :=
  ⟨1, fun g ↦ by rw [conjRep_one, diagRep_apply]; simp⟩

/-- No diagonal representation `diagRep φ ψ` is a non-split extension. -/
theorem not_isNonSplitExtension_diagRep (φ ψ : G →* Fˣ) :
    ¬ IsNonSplitExtension (diagRep φ ψ) φ ψ :=
  fun h ↦ h.2 1 (conjRep_one (diagRep φ ψ))

private def upperTriangularConjGL2 (v0 v1 : F) (hv1 : v1 ≠ 0) : GL (Fin 2) F where
  val := Matrix.of ![![1, v0], ![0, v1]]
  inv := Matrix.of ![![1, -v0 * v1⁻¹], ![0, v1⁻¹]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv1]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv1]

private theorem conjRep_inv_upperTriangularConjGL2_eq_diag {ρ : G →* GL (Fin 2) F}
    {φ ψ : G →* Fˣ} (hP : IsUpperTriangularRep ρ φ ψ)
    {v : Fin 2 → F} (hv : ∀ g : G, (ρ g : Matrix (Fin 2) (Fin 2) F).mulVec v = v)
    (hv1 : v 1 ≠ 0) :
    conjRep (upperTriangularConjGL2 (v 0) (v 1) hv1)⁻¹ ρ = diagRep φ 1 := by
  let Q : GL (Fin 2) F := upperTriangularConjGL2 (v 0) (v 1) hv1
  have hQ_eq : (Q : Matrix (Fin 2) (Fin 2) F) = Matrix.of ![![1, v 0], ![0, v 1]] := rfl
  ext g i j
  have hmul :
      ((Q : Matrix (Fin 2) (Fin 2) F) *
        ((conjRep Q⁻¹ ρ g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) i j =
      (((ρ g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        (Q : Matrix (Fin 2) (Fin 2) F)) i j := by
    rw [conjRep_apply, inv_inv, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rcases hP g with ⟨h00, h10, _⟩
  have hg0 : (ρ g : Matrix (Fin 2) (Fin 2) F) 0 0 * v 0 +
      (ρ g : Matrix (Fin 2) (Fin 2) F) 0 1 * v 1 = v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun (hv g) 0
  have hg1 : (ρ g : Matrix (Fin 2) (Fin 2) F) 1 0 * v 0 +
      (ρ g : Matrix (Fin 2) (Fin 2) F) 1 1 * v 1 = v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun (hv g) 1
  have hmul10 :
      ((Q : Matrix (Fin 2) (Fin 2) F) *
        ((conjRep Q⁻¹ ρ g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) 1 0 =
      (((ρ g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        (Q : Matrix (Fin 2) (Fin 2) F)) 1 0 := by
    rw [conjRep_apply, inv_inv, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hQ_eq, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, h10, zero_mul, zero_add, mul_zero] at hmul10
  have hM10 : ((conjRep Q⁻¹ ρ g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 :=
    (mul_eq_zero.mp hmul10).resolve_left hv1
  have hmul11 :
      ((Q : Matrix (Fin 2) (Fin 2) F) *
        ((conjRep Q⁻¹ ρ g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) 1 1 =
      (((ρ g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        (Q : Matrix (Fin 2) (Fin 2) F)) 1 1 := by
    rw [conjRep_apply, inv_inv, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hQ_eq, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add] at hmul11
  have hM11 : ((conjRep Q⁻¹ ρ g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := by
    have hmul' : v 1 * ((conjRep Q⁻¹ ρ g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 = v 1 :=
      hmul11.trans hg1
    exact mul_left_cancel₀ hv1 (hmul'.trans (mul_one (v 1)).symm)
  rw [diagRep_apply]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two, hQ_eq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hM10, mul_zero, add_zero, one_mul, h00] at hmul
    simpa [Q] using hmul
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, hQ_eq,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, hM11, mul_one] at hmul
    have h01 : ((conjRep Q⁻¹ ρ g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 + v 0 = v 0 :=
      hmul.trans hg0
    simpa [Q] using add_right_cancel (h01.trans (zero_add (v 0)).symm)
  · simpa [Q] using hM10
  · simpa [Q] using hM11

/-- **Vanishing of $H^0(G, \rho)$ for non-split extensions**: if
$\rho : G \to \mathrm{GL}_2(F)$ is a non-split extension of $\psi$ by $\varphi$ with
$\varphi \ne 1$, then $H^0(G, \rho) = 0$. -/
theorem IsNonSplitExtension.fixedSubspace_eq_bot
    {ρ : G →* GL (Fin 2) F} {φ ψ : G →* Fˣ}
    (hns : IsNonSplitExtension ρ φ ψ) (hφ : φ ≠ 1) :
    fixedSubspace ρ = ⊥ := by
  rcases hns with ⟨⟨P, hP⟩, hnot_diag⟩
  rw [← fixedSubspace_conjRep_eq_bot_iff P ρ, Submodule.eq_bot_iff]
  intro v hv
  rw [mem_fixedSubspace_iff] at hv
  by_cases hv1 : v 1 = 0
  · by_cases hv0 : v 0 = 0
    · ext i; fin_cases i <;> simp [hv0, hv1]
    · exfalso
      apply hφ
      ext g
      have hgv := congr_fun (hv g) 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, (hP g).1, hv1, mul_zero, add_zero] at hgv
      exact mul_right_cancel₀ hv0 (hgv.trans (one_mul (v 0)).symm)
  · exfalso
    let Q : GL (Fin 2) F := upperTriangularConjGL2 (v 0) (v 1) hv1
    have hconj := conjRep_inv_upperTriangularConjGL2_eq_diag hP hv hv1
    have hψ : ψ = 1 := by
      ext g
      have hgv := congr_fun (hv g) 1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, (hP g).2.1, (hP g).2.2,
        zero_mul, zero_add] at hgv
      exact mul_right_cancel₀ hv1 (hgv.trans (one_mul (v 1)).symm)
    exact hnot_diag (Q⁻¹ * P) (by rw [conjRep_mul, hconj, hψ])

/-- **Vanishing of $H^0(G, \rho)$ for reducible representations with nontrivial characters**: if
$\rho : G \to \mathrm{GL}_2(F)$ is a reducible extension of $\psi$ by $\varphi$ with
$\varphi \ne 1$ and $\psi \ne 1$, then $H^0(G, \rho) = 0$. -/
theorem IsSemisimplificationTwo.fixedSubspace_eq_bot_of_ne_one
    {ρ : G →* GL (Fin 2) F} {φ ψ : G →* Fˣ}
    (hred : IsReducibleExtension ρ φ ψ) (hφ : φ ≠ 1) (hψ : ψ ≠ 1) :
    fixedSubspace ρ = ⊥ := by
  by_cases hsplit : ∃ P : GL (Fin 2) F, conjRep P ρ = diagRep φ ψ
  · rcases hsplit with ⟨P, hP⟩
    rw [← fixedSubspace_conjRep_eq_bot_iff P ρ, hP, Submodule.eq_bot_iff]
    intro v hv
    rw [mem_fixedSubspace_iff] at hv
    obtain ⟨g0, hg0⟩ : ∃ g0 : G, φ g0 ≠ 1 := by
      by_contra! hall
      exact hφ (MonoidHom.ext hall)
    obtain ⟨g1, hg1⟩ : ∃ g1 : G, ψ g1 ≠ 1 := by
      by_contra! hall
      exact hψ (MonoidHom.ext hall)
    have h0 : v 0 = 0 := by
      have h := congr_fun (hv g0) 0
      rw [diagRep_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, add_zero] at h
      by_contra hv0
      exact hg0 (Units.ext (mul_right_cancel₀ hv0 (h.trans (one_mul (v 0)).symm)))
    have h1 : v 1 = 0 := by
      have h := congr_fun (hv g1) 1
      rw [diagRep_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, zero_add] at h
      by_contra hv1
      exact hg1 (Units.ext (mul_right_cancel₀ hv1 (h.trans (one_mul (v 1)).symm)))
    ext i; fin_cases i <;> simp [h0, h1]
  · push Not at hsplit
    exact IsNonSplitExtension.fixedSubspace_eq_bot ⟨hred, hsplit⟩ hφ

end FixedSubspace

/-! ### 4. Concrete positive and negative witnesses (under standard Lean axioms) -/

section Witnesses

private theorem not_conjRep_eq_diag_of_unipotent {G F : Type*} [Group G] [Field F]
    {ρ : G →* GL (Fin 2) F} {φ ψ : G →* Fˣ} (g : G)
    (hdiag : ((diagRep φ ψ g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1)
    (hne : (ρ g : Matrix (Fin 2) (Fin 2) F) 0 1 ≠ 0) :
    ∀ P : GL (Fin 2) F, conjRep P ρ ≠ diagRep φ ψ := by
  intro P hP
  have h1 := DFunLike.congr_fun hP g
  rw [conjRep_apply] at h1
  have hconj1 : P * ρ g * P⁻¹ = 1 := by
    ext i j
    have hij := congr_fun
      (congr_fun (congrArg (Units.val : GL (Fin 2) F → Matrix (Fin 2) (Fin 2) F) h1) i) j
    simpa [hdiag] using hij
  have hg1 : ρ g = 1 := by
    calc
      ρ g = P⁻¹ * (P * ρ g * P⁻¹) * P := by simp [mul_assoc]
      _ = P⁻¹ * 1 * P := by rw [hconj1]
      _ = 1 := by simp
  have h01 := congr_fun
    (congr_fun (congrArg (Units.val : GL (Fin 2) F → Matrix (Fin 2) (Fin 2) F) hg1) 0) 1
  have hone01 : ((1 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by simp
  exact hne (h01.trans hone01)

/-- The unipotent upper-triangular representation `Multiplicative F →* GL (Fin 2) F` sending
`Multiplicative.ofAdd x` to `![![1, x], ![0, 1]]`. -/
def unipotentExtensionRep (F : Type*) [Field F] : Multiplicative F →* GL (Fin 2) F where
  toFun x :=
    { val := Matrix.of ![![1, Multiplicative.toAdd x], ![0, 1]]
      inv := Matrix.of ![![1, -Multiplicative.toAdd x], ![0, 1]]
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Definitional unfolding of `GaloisRepresentation.unipotentExtensionRep`. -/
theorem unipotentExtensionRep_def (F : Type*) [Field F] (x : Multiplicative F) :
    (unipotentExtensionRep F x : Matrix (Fin 2) (Fin 2) F) =
      Matrix.of ![![1, Multiplicative.toAdd x], ![0, 1]] :=
  rfl

/-- Matrix entry evaluation for `GaloisRepresentation.unipotentExtensionRep`. -/
@[simp, grind =]
theorem unipotentExtensionRep_apply (F : Type*) [Field F] (x : Multiplicative F) :
    ((unipotentExtensionRep F x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      Matrix.of ![![1, Multiplicative.toAdd x], ![0, 1]] :=
  rfl

/-- **Positive witness for `IsNonSplitExtension`**: over any field $F$, `unipotentExtensionRep F`
is a non-split extension of `1` by `1`. -/
theorem isNonSplitExtension_unipotentExtensionRep (F : Type*) [Field F] :
    IsNonSplitExtension (unipotentExtensionRep F) 1 1 := by
  refine ⟨⟨1, fun x ↦ ?_⟩, not_conjRep_eq_diag_of_unipotent (Multiplicative.ofAdd (1 : F)) ?_ ?_⟩
  · rw [conjRep_one, unipotentExtensionRep_apply]
    simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [diagRep_apply]
  · simp [unipotentExtensionRep_apply]

/-- **Negative witness for `IsNonSplitExtension`**: the trivial diagonal representation
`diagRep 1 1 : Multiplicative F →* GL (Fin 2) F` is not a non-split extension. -/
theorem not_isNonSplitExtension_diagRep_one (F : Type*) [Field F] :
    ¬ IsNonSplitExtension (diagRep (1 : Multiplicative F →* Fˣ) 1) 1 1 :=
  not_isNonSplitExtension_diagRep 1 1

private def affineUnitAction (F : Type*) [Field F] : Fˣ →* MulAut (Multiplicative F) where
  toFun u :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((u : F) * Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd (((u⁻¹ : Fˣ) : F) * Multiplicative.toAdd x)
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_mul' := fun x y ↦ by simp [mul_add] }
  map_one' := by ext x; simp
  map_mul' u v := by ext x; simp [mul_assoc]

private def affineUpperRep (F : Type*) [Field F] :
    (Multiplicative F ⋊[affineUnitAction F] Fˣ) →* GL (Fin 2) F where
  toFun g :=
    { val := Matrix.of ![![(g.right : F), Multiplicative.toAdd g.left], ![0, 1]]
      inv := Matrix.of
        ![![((g.right⁻¹ : Fˣ) : F), -((g.right⁻¹ : Fˣ) : F) * Multiplicative.toAdd g.left],
          ![0, 1]]
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    rw [SemidirectProduct.mul_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, affineUnitAction, add_comm]

/-- **Witness for `IsNonSplitExtension.fixedSubspace_eq_bot`**: over any field $F$ with $|F| > 2$
(for instance $F = \mathbb{F}_p$ for an odd prime $p$ or $F = \mathbb{Q}$), there exist a group $G$,
a nontrivial character $\varphi : G \to F^\times$, and a representation
$\rho : G \to \mathrm{GL}_2(F)$ satisfying `IsNonSplitExtension ρ φ 1` and
`fixedSubspace ρ = ⊥`. -/
theorem exists_isNonSplitExtension_fixedSubspace_eq_bot.{u} (F : Type u) [Field F]
    (hF : ∃ u : Fˣ, u ≠ 1) :
    ∃ (G : Type u) (_ : Group G) (ρ : G →* GL (Fin 2) F) (φ : G →* Fˣ),
      φ ≠ 1 ∧ IsNonSplitExtension ρ φ 1 ∧ fixedSubspace ρ = ⊥ := by
  rcases hF with ⟨u, hu⟩
  have hφ : (SemidirectProduct.rightHom : Multiplicative F ⋊[affineUnitAction F] Fˣ →* Fˣ) ≠ 1 :=
    fun h1 ↦ hu (DFunLike.congr_fun h1 (SemidirectProduct.inr u))
  have hns : IsNonSplitExtension (affineUpperRep F) SemidirectProduct.rightHom 1 := by
    refine ⟨⟨1, fun g ↦ ?_⟩,
      not_conjRep_eq_diag_of_unipotent (SemidirectProduct.inl (Multiplicative.ofAdd (1 : F)))
        ?_ ?_⟩
    · rw [conjRep_one]
      exact ⟨rfl, rfl, rfl⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [diagRep_apply]
    · simp [affineUpperRep]
  exact ⟨Multiplicative F ⋊[affineUnitAction F] Fˣ, inferInstance, affineUpperRep F,
    SemidirectProduct.rightHom, hφ, hns, IsNonSplitExtension.fixedSubspace_eq_bot hns hφ⟩

/-- **Positive witness for `IsEisensteinResidual`**: for every prime $p$, the diagonal cyclotomic
representation `diagRep 1 (modPCyclotomicChar p ℚ (ZMod p))` is an Eisenstein residual Galois
representation with characters `(1, modPCyclotomicChar p ℚ (ZMod p))`. -/
theorem isEisensteinResidual_diagRep_one_modPCyclotomicChar (p : ℕ) [Fact p.Prime] :
    IsEisensteinResidual p (ZMod p)
      (diagRep 1 (modPCyclotomicChar p ℚ (ZMod p)))
      1 (modPCyclotomicChar p ℚ (ZMod p)) := by
  refine ⟨isSemisimplificationTwo_diagRep _ _, one_mul _⟩

/-- **Negative witness for `IsEisensteinResidual`**: for every odd prime $p > 2$, the trivial
representation `diagRep 1 1` is not an Eisenstein residual Galois representation with characters
`(1, 1)`. -/
theorem not_isEisensteinResidual_diagRep_one_one (p : ℕ) [Fact p.Prime] (hp2 : 2 < p) :
    ¬ IsEisensteinResidual p (ZMod p)
      (diagRep (1 : Field.absoluteGaloisGroup ℚ →* (ZMod p)ˣ) 1) 1 1 := by
  intro h
  have hdet := h.2
  rw [one_mul] at hdet
  exact modPCyclotomicChar_ne_one_rat p (ZMod p) hp2 hdet.symm

end Witnesses

end GaloisRepresentation

end
