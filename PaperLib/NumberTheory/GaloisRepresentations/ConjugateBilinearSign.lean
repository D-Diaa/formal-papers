module

public import PaperLib.NumberTheory.GaloisRepresentations.CrystallineWeightRecipe
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Dual
public import TauCeti.RepresentationTheory.InvariantForm

import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polarization Signs of Conjugate Self-Dual Representations

Algebraic theory of Bellaïche–Chenevier polarization signs for conjugate self-dual representations
of a normal subgroup $G_E \trianglelefteq G_F$, following J. Bellaïche and G. Chenevier (2011),
*Compos. Math.* 147, 1337–1352, and M. Harris and R. Taylor (2001), *The Geometry and Cohomology of
Some Simple Shimura Varieties*, Annals of Mathematics Studies 151, Ch. VII: outer conjugation
$\rho^c$, multiplier-twisted contragredients $\rho^\vee(\mu)$, $(c, \mu)$-invariant bilinear forms,
the twisted transpose involution $\mathcal{T}_c$, Schur rigidity, Lemma 2.1 coset invariance of
$\epsilon \in \{\pm 1\}$, involution ($c^2 = 1$) parity dichotomy, odd-rank sign theorem, monoidal
and character-twist functoriality, rational ground polarizations, and reducible sharpness.

## Main declarations

- `NumberTheory.GaloisRepresentations.ConjugateBilinearSign.outerConj`, `twistedDual`,
  `IsConjInvariantForm`, `ConjugatePolarization`, `conjInvariantFormsEquivIntertwining`.
- `NumberTheory.GaloisRepresentations.ConjugateBilinearSign.bcTranspose`, `IsSchurIrreducible`,
  `ConjugatePolarization.sign`, `ConjugatePolarization.sign_eq_sign`, `cosetTransport`.
- `NumberTheory.GaloisRepresentations.ConjugateBilinearSign.det_eq_zero_of_transpose_eq_neg_odd`,
  `ConjugatePolarization.sign_tprod`, `polarized_crystalline_sign_and_weights`,
  `cmCharPolarization`, `dihedralSymplecticPolarization`, `dihedralOrthogonalPolarization`,
  `reducible_simultaneous_opposite_signs`.
-/

@[expose] public section

private instance bilinFormAddCommGroupInst {R₀ M₀ : Type*} [CommRing R₀] [AddCommGroup M₀]
    [Module R₀ M₀] : AddCommGroup (LinearMap.BilinForm R₀ M₀) :=
  let _ : AddCommGroup (M₀ →ₗ[R₀] R₀) := inferInstance
  inferInstance

private instance bilinFormModuleInst {R₀ M₀ : Type*} [CommRing R₀] [AddCommGroup M₀]
    [Module R₀ M₀] : Module R₀ (LinearMap.BilinForm R₀ M₀) :=
  let _ : AddCommGroup (M₀ →ₗ[R₀] R₀) := inferInstance
  let _ : Module R₀ (M₀ →ₗ[R₀] R₀) := inferInstance
  inferInstance

open scoped TensorProduct
open LinearMap (BilinForm)

namespace NumberTheory.GaloisRepresentations.ConjugateBilinearSign

/-! ### 1. Normal-Subgroup Outer Conjugation and Multiplier-Twisted Contragredients -/

section
variable {K G_F V : Type*} [CommRing K] [Group G_F] [AddCommGroup V] [Module K V]
  (G_E : Subgroup G_F) [G_E.Normal]
/-- Outer-conjugate representation $\rho^c(g) = \rho(c g c^{-1})$ of $G_E \trianglelefteq G_F$. -/
def outerConj (c : G_F) (ρ : Representation K G_E V) : Representation K G_E V :=
  ρ.comp (MulAut.conjNormal c).toMonoidHom
@[scoped simp] theorem outerConj_apply (c : G_F) (ρ : Representation K G_E V) (g : G_E) :
    outerConj G_E c ρ g = ρ (MulAut.conjNormal c g) := rfl
@[scoped simp] theorem outerConj_one (ρ : Representation K G_E V) :
    outerConj G_E (1 : G_F) ρ = ρ :=
  MonoidHom.ext fun _ => LinearMap.ext fun _ => by simp [outerConj]
theorem outerConj_mul (c₁ c₂ : G_F) (ρ : Representation K G_E V) :
    outerConj G_E (c₁ * c₂) ρ = outerConj G_E c₂ (outerConj G_E c₁ ρ) :=
  MonoidHom.ext fun _ => LinearMap.ext fun _ => by simp [outerConj, map_mul, MulAut.mul_def]
theorem mul_conj_sq_mem {c : G_F} (hc : c * c ∈ G_E) (g₀ : G_E) :
    ((g₀ : G_F) * c) * ((g₀ : G_F) * c) ∈ G_E := by
  have hconj : c * (g₀ : G_F) * c⁻¹ ∈ G_E := by
    simpa [MulAut.conjNormal_apply] using (MulAut.conjNormal c g₀).2
  have heq : ((g₀ : G_F) * c) * ((g₀ : G_F) * c) =
      (g₀ : G_F) * (c * (g₀ : G_F) * c⁻¹) * (c * c) := by group
  exact heq ▸ G_E.mul_mem (G_E.mul_mem g₀.2 hconj) hc
/-- Coset-representative equivalence $\rho^c \xrightarrow{\sim} \rho^{g_0 c}$ via $\rho(g_0)$. -/
noncomputable def outerConjCosetEquiv (c : G_F) (ρ : Representation K G_E V) (g₀ : G_E) :
    (outerConj G_E c ρ).Equiv (outerConj G_E ((g₀ : G_F) * c) ρ) :=
  Representation.Equiv.mk
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g₀)) fun g => by
      have hgrp : g₀ * MulAut.conjNormal c g = MulAut.conjNormal ((g₀ : G_F) * c) g * g₀ :=
        Subtype.ext <| by
          simp only [Subgroup.coe_mul, MulAut.conjNormal_apply]
          group
      ext v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
        Representation.asGroupHom_apply, outerConj_apply]
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← ρ.map_mul, hgrp, ρ.map_mul,
        Module.End.mul_eq_comp, LinearMap.comp_apply]
@[scoped simp] theorem outerConjCosetEquiv_apply (c : G_F) (ρ : Representation K G_E V)
    (g₀ : G_E) (v : V) : outerConjCosetEquiv G_E c ρ g₀ v = ρ g₀ v := rfl
/-- Double-conjugation equivalence $(\rho^c)^c \xrightarrow{\sim} \rho$ via $\rho(c^2)^{-1}$. -/
noncomputable def outerConjSqEquiv (c : G_F) (hc : c * c ∈ G_E) (ρ : Representation K G_E V) :
    (outerConj G_E c (outerConj G_E c ρ)).Equiv ρ :=
  Representation.Equiv.mk
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom (⟨c * c, hc⟩ : G_E)⁻¹))
    fun g => by
      have hgrp : (⟨c * c, hc⟩ : G_E)⁻¹ * MulAut.conjNormal c (MulAut.conjNormal c g) =
          g * (⟨c * c, hc⟩ : G_E)⁻¹ := Subtype.ext <| by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
        group
      ext v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
        Representation.asGroupHom_apply, outerConj_apply]
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← ρ.map_mul, hgrp, ρ.map_mul,
        Module.End.mul_eq_comp, LinearMap.comp_apply]
@[scoped simp] theorem outerConjSqEquiv_apply (c : G_F) (hc : c * c ∈ G_E)
    (ρ : Representation K G_E V) (v : V) :
    outerConjSqEquiv G_E c hc ρ v = ρ (⟨c * c, hc⟩ : G_E)⁻¹ v := rfl
@[scoped simp] theorem dual_outerConj (c : G_F) (ρ : Representation K G_E V) :
    (outerConj G_E c ρ).dual = outerConj G_E c ρ.dual :=
  Representation.dual_comp ρ (MulAut.conjNormal c).toMonoidHom
theorem multiplier_conjNormal_eq (c : G_F) (μ : G_F →* Kˣ) (g : G_E) :
    μ ((MulAut.conjNormal c g : G_E) : G_F) = μ (g : G_F) := by
  rw [MulAut.conjNormal_apply, map_mul, map_mul, map_inv,
    mul_comm (μ c) (μ (g : G_F)), mul_assoc, mul_inv_cancel, mul_one]
theorem outerConj_charTwist_ambient (c : G_F) (μ : G_F →* Kˣ) (ρ : Representation K G_E V) :
    outerConj G_E c (ρ.charTwist (μ.comp G_E.subtype)) =
      (outerConj G_E c ρ).charTwist (μ.comp G_E.subtype) :=
  MonoidHom.ext fun _ => LinearMap.ext fun _ => by
    simp [outerConj_apply, Representation.charTwist_apply]
theorem outerConj_charTwist (c : G_F) (χ : G_E →* Kˣ) (ρ : Representation K G_E V) :
    outerConj G_E c (ρ.charTwist χ) =
      (outerConj G_E c ρ).charTwist (χ.comp (MulAut.conjNormal c).toMonoidHom) :=
  MonoidHom.ext fun _ => LinearMap.ext fun _ => by
    simp [outerConj_apply, Representation.charTwist_apply]
theorem outerConj_tprod {W : Type*} [AddCommGroup W] [Module K W] (c : G_F)
    (ρ₁ : Representation K G_E V) (ρ₂ : Representation K G_E W) :
    outerConj G_E c (ρ₁.tprod ρ₂) = (outerConj G_E c ρ₁).tprod (outerConj G_E c ρ₂) := by
  refine MonoidHom.ext fun _ => LinearMap.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hx hy => simp only [map_add, hx, hy]
theorem trace_outerConj_apply (c : G_F) (ρ : Representation K G_E V) (g : G_E) :
    LinearMap.trace K V (outerConj G_E c ρ g) = LinearMap.trace K V (ρ (MulAut.conjNormal c g)) :=
  rfl
theorem det_outerConj_apply (c : G_F) (ρ : Representation K G_E V) (g : G_E) :
    LinearMap.det (outerConj G_E c ρ g) = LinearMap.det (ρ (MulAut.conjNormal c g)) := rfl
theorem trace_outerConj_restrict_eq (c : G_F) (σ : Representation K G_F V) (g : G_E) :
    LinearMap.trace K V (outerConj G_E c (σ.comp G_E.subtype) g) =
      LinearMap.trace K V (σ (g : G_F)) := by
  let ec := LinearMap.GeneralLinearGroup.generalLinearEquiv K V (σ.asGroupHom c)
  have hconj : σ ((MulAut.conjNormal c g : G_E) : G_F) = ec.conj (σ (g : G_F)) := LinearMap.ext
    fun v => by
      have hsymm : ec.symm v = σ c⁻¹ v := by
        rw [LinearEquiv.symm_eq_inv, ← map_inv, ← map_inv]
        rfl
      rw [MulAut.conjNormal_apply, σ.map_mul, σ.map_mul, Module.End.mul_eq_comp,
        Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.conj_apply]
      change σ c (σ (g : G_F) (σ c⁻¹ v)) = σ c (σ (g : G_F) (ec.symm v))
      rw [hsymm]
  change LinearMap.trace K V (σ ((MulAut.conjNormal c g : G_E) : G_F)) =
    LinearMap.trace K V (σ (g : G_F))
  rw [hconj, LinearMap.trace_conj']
theorem det_outerConj_restrict_eq (c : G_F) (σ : Representation K G_F V) (g : G_E) :
    LinearMap.det (outerConj G_E c (σ.comp G_E.subtype) g) = LinearMap.det (σ (g : G_F)) := by
  change LinearMap.det (σ ((MulAut.conjNormal c g : G_E) : G_F)) = LinearMap.det (σ (g : G_F))
  rw [MulAut.conjNormal_apply, σ.map_mul, σ.map_mul, LinearMap.det.map_mul, LinearMap.det.map_mul,
    mul_comm (LinearMap.det (σ c)) (LinearMap.det (σ (g : G_F))), mul_assoc,
    ← LinearMap.det.map_mul, ← σ.map_mul, mul_inv_cancel, σ.map_one, LinearMap.det.map_one, mul_one]
end
section
variable {K G_F V : Type*} [CommRing K] [Group G_F] [AddCommGroup V] [Module K V]
/-- Multiplier-twisted contragredient $\rho^\vee(\mu) = \rho^\vee \otimes \mu|_{G_E}$. -/
def twistedDual (G_E : Subgroup G_F) (μ : G_F →* Kˣ)
    (ρ : Representation K G_E V) : Representation K G_E (Module.Dual K V) :=
  Representation.charTwist (μ.comp G_E.subtype) ρ.dual
@[scoped simp] theorem twistedDual_apply (G_E : Subgroup G_F) (μ : G_F →* Kˣ)
    (ρ : Representation K G_E V) (g : G_E) :
    twistedDual G_E μ ρ g = (μ (g : G_F) : K) • ρ.dual g :=
  Representation.charTwist_apply (μ.comp G_E.subtype) ρ.dual g
theorem twistedDual_apply_apply (G_E : Subgroup G_F) (μ : G_F →* Kˣ)
    (ρ : Representation K G_E V) (g : G_E) (φ : Module.Dual K V) (v : V) :
    twistedDual G_E μ ρ g φ v = (μ (g : G_F) : K) * φ (ρ g⁻¹ v) := by
  rw [twistedDual_apply, Representation.dual_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    Module.Dual.transpose_apply, LinearMap.comp_apply, smul_eq_mul]
/-- Rank-$n$ cyclotomic multiplier $\varepsilon^{1 - n} : G_F \to^* K^\times$. -/
def cyclotomicMultiplier (ε : G_F →* Kˣ) (n : ℕ) : G_F →* Kˣ := ε ^ (1 - (n : ℤ))
@[scoped simp] theorem cyclotomicMultiplier_apply (ε : G_F →* Kˣ) (n : ℕ) (g : G_F) :
    cyclotomicMultiplier ε n g = ε g ^ (1 - (n : ℤ)) := rfl
end
theorem character_outerConj_apply {K G_F V : Type*} [Field K] [Group G_F]
    [AddCommGroup V] [Module K V] (G_E : Subgroup G_F) [G_E.Normal] (c : G_F)
    (ρ : Representation K G_E V) (g : G_E) :
    (outerConj G_E c ρ).character g = ρ.character (MulAut.conjNormal c g) := by
  simp only [Representation.character, outerConj_apply]

/-! ### 2. $(c, \mu)$-Conjugate-Invariant Bilinear Pairings and Contragredient Intertwining -/

section
variable {K G_F V : Type*} [CommRing K] [Group G_F] [AddCommGroup V] [Module K V]
  (G_E : Subgroup G_F) [G_E.Normal] (c : G_F) (μ : G_F →* Kˣ) (ρ : Representation K G_E V)
/-- Predicate $B(\rho(g) v, \rho^c(g) w) = \mu(g) B(v, w)$ for $(c, \mu)$-invariant forms. -/
def IsConjInvariantForm (B : BilinForm K V) : Prop :=
  ∀ (g : G_E) (v w : V), B (ρ g v) (outerConj G_E c ρ g w) = (μ (g : G_F) : K) * B v w
/-- The $K$-submodule $\mathcal{B}_{c, \mu}(\rho)$ of $(c, \mu)$-conjugate-invariant pairings. -/
def conjInvariantForms : Submodule K (BilinForm K V) where
  carrier := {B | IsConjInvariantForm G_E c μ ρ B}
  zero_mem' := fun _ _ _ => by simp
  add_mem' := fun h₁ h₂ g v w => by simp only [LinearMap.add_apply, h₁ g v w, h₂ g v w, mul_add]
  smul_mem' := fun a _ h g v w => by
    simp only [LinearMap.smul_apply, smul_eq_mul, h g v w]
    ring
/-- Nondegenerate $(c, \mu)$-conjugate-invariant bilinear form bundled with $c^2 \in G_E$. -/
structure ConjugatePolarization where
  /-- Underlying $K$-bilinear pairing on $V$. -/
  form : BilinForm K V
  /-- Closure condition $c^2 \in G_E$ on the coset representative $c \in G_F$. -/
  conj_sq_mem : c * c ∈ G_E
  /-- $(c, \mu)$-conjugate invariance of `form`. -/
  isConjInvariant : IsConjInvariantForm G_E c μ ρ form
  /-- Two-sided nondegeneracy of `form`. -/
  nondegenerate : form.Nondegenerate
end
section
variable {K G_F V : Type*} [CommRing K] [Group G_F] [AddCommGroup V] [Module K V]
  {G_E : Subgroup G_F} [G_E.Normal] {c : G_F} {μ : G_F →* Kˣ} {ρ : Representation K G_E V}
@[scoped simp] theorem mem_conjInvariantForms {B : BilinForm K V} :
    B ∈ conjInvariantForms G_E c μ ρ ↔ IsConjInvariantForm G_E c μ ρ B := Iff.rfl
theorem IsConjInvariantForm.smul (a : K) {B : BilinForm K V}
    (hB : IsConjInvariantForm G_E c μ ρ B) : IsConjInvariantForm G_E c μ ρ (a • B) :=
  (conjInvariantForms G_E c μ ρ).smul_mem a hB
/-- Rescaling a `ConjugatePolarization` by a unit $u \in K^\times$. -/
def ConjugatePolarization.smul (u : Kˣ) (P : ConjugatePolarization G_E c μ ρ) :
    ConjugatePolarization G_E c μ ρ where
  form := (u : K) • P.form
  conj_sq_mem := P.conj_sq_mem
  isConjInvariant := P.isConjInvariant.smul (u : K)
  nondegenerate := (TauCeti.BilinForm.nondegenerate_smul_iff u.isRegular).mpr P.nondegenerate
@[scoped simp] theorem ConjugatePolarization.smul_form (u : Kˣ)
    (P : ConjugatePolarization G_E c μ ρ) : (P.smul u).form = (u : K) • P.form := rfl
theorem IsConjInvariantForm.apply_right_eq {B : BilinForm K V}
    (hB : IsConjInvariantForm G_E c μ ρ B) (g : G_E) (v w : V) :
    B v (outerConj G_E c ρ g w) = (μ (g : G_F) : K) * B (ρ g⁻¹ v) w := by
  conv_lhs => rw [← Representation.self_inv_apply ρ g v]
  exact hB g (ρ g⁻¹ v) w
theorem IsConjInvariantForm.apply_left_eq {B : BilinForm K V}
    (hB : IsConjInvariantForm G_E c μ ρ B) (g : G_E) (v w : V) :
    B (ρ g v) w = (μ (g : G_F) : K) * B v (outerConj G_E c ρ g⁻¹ w) := by
  conv_lhs => rw [← Representation.self_inv_apply (outerConj G_E c ρ) g w]
  exact hB g v (outerConj G_E c ρ g⁻¹ w)
/-- $B$ is $(c, \mu)$-invariant iff $B^{\mathrm{flip}}$ is $G_E$-equivariant. -/
theorem isConjInvariantForm_iff_flip_intertwining (G_E : Subgroup G_F) [G_E.Normal] (c : G_F)
    (μ : G_F →* Kˣ) (ρ : Representation K G_E V) (B : BilinForm K V) :
    IsConjInvariantForm G_E c μ ρ B ↔
      Representation.IsIntertwiningMap (outerConj G_E c ρ) (twistedDual G_E μ ρ) B.flip := by
  refine ⟨fun hB => ⟨fun g w => LinearMap.ext fun v => ?_⟩, fun hInt g v w => ?_⟩
  · change B v (outerConj G_E c ρ g w) = twistedDual G_E μ ρ g (B.flip w) v
    rw [twistedDual_apply_apply]
    exact hB.apply_right_eq g v w
  · have h := DFunLike.congr_fun (hInt.isIntertwining g w) (ρ g v)
    change B (ρ g v) (outerConj G_E c ρ g w) = twistedDual G_E μ ρ g (B.flip w) (ρ g v) at h
    have hginv : ρ g⁻¹ (ρ g v) = v := by simp
    rwa [twistedDual_apply_apply, hginv] at h
/-- $K$-linear equivalence between $\mathcal{B}_{c, \mu}(\rho)$ and intertwiners. -/
def conjInvariantFormsEquivIntertwining (G_E : Subgroup G_F) [G_E.Normal] (c : G_F)
    (μ : G_F →* Kˣ) (ρ : Representation K G_E V) :
    conjInvariantForms G_E c μ ρ ≃ₗ[K]
      (outerConj G_E c ρ).IntertwiningMap (twistedDual G_E μ ρ) where
  toFun B := B.1.flip.intertwiningMap_of_isIntertwiningMap (outerConj G_E c ρ) (twistedDual G_E μ ρ)
    ((isConjInvariantForm_iff_flip_intertwining G_E c μ ρ B.1).mp B.2).isIntertwining
  map_add' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext₂ fun _ _ => rfl)
  map_smul' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext₂ fun _ _ => rfl)
  invFun f := ⟨f.toLinearMap.flip,
    (isConjInvariantForm_iff_flip_intertwining G_E c μ ρ f.toLinearMap.flip).mpr
      ⟨fun g w => LinearMap.congr_fun (f.isIntertwining' g) w⟩⟩
  left_inv _ := Subtype.ext (LinearMap.ext₂ fun _ _ => rfl)
  right_inv _ := Representation.IntertwiningMap.ext (LinearMap.ext₂ fun _ _ => rfl)
end
section
variable {K G_F V : Type*} [Field K] [Group G_F] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {G_E : Subgroup G_F} [G_E.Normal] {c : G_F} {μ : G_F →* Kˣ}
  {ρ : Representation K G_E V}
/-- Equivariant isomorphism $\rho^c \xrightarrow{\sim} \rho^\vee(\mu)$ induced by $P$. -/
noncomputable def ConjugatePolarization.equivTwistedDual (P : ConjugatePolarization G_E c μ ρ) :
    (outerConj G_E c ρ).Equiv (twistedDual G_E μ ρ) :=
  Representation.Equiv.mk (P.form.flip.toDual P.nondegenerate.flip) fun g =>
    LinearMap.ext fun w => ((isConjInvariantForm_iff_flip_intertwining G_E c μ ρ P.form).mp
      P.isConjInvariant).isIntertwining g w
/-- Inverse construction of a `ConjugatePolarization` from $e : \rho^c \simeq \rho^\vee(\mu)$. -/
def ConjugatePolarization.ofEquivTwistedDual (hc : c * c ∈ G_E)
    (e : (outerConj G_E c ρ).Equiv (twistedDual G_E μ ρ)) : ConjugatePolarization G_E c μ ρ where
  form := e.toLinearMap.flip
  conj_sq_mem := hc
  isConjInvariant := (isConjInvariantForm_iff_flip_intertwining G_E c μ ρ e.toLinearMap.flip).mpr
    ⟨fun g w => LinearMap.congr_fun (e.isIntertwining' g) w⟩
  nondegenerate := LinearMap.BilinForm.nondegenerate_flip_iff.mpr
    (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
      (LinearMap.separatingLeft_iff_ker_eq_bot.mpr
        (LinearMap.ker_eq_bot.mpr e.toLinearEquiv.injective)))
/-- Polarizability of $\rho$ is equivalent to $\rho^c \simeq \rho^\vee(\mu)$. -/
theorem nonempty_conjugatePolarization_iff_nonempty_equiv (hc : c * c ∈ G_E)
    (μ : G_F →* Kˣ) (ρ : Representation K G_E V) :
    Nonempty (ConjugatePolarization G_E c μ ρ) ↔
      Nonempty ((outerConj G_E c ρ).Equiv (twistedDual G_E μ ρ)) :=
  ⟨fun ⟨P⟩ => ⟨P.equivTwistedDual⟩, fun ⟨e⟩ => ⟨ConjugatePolarization.ofEquivTwistedDual hc e⟩⟩
end

/-! ### 3. The Bellaïche–Chenevier Transpose Operator and Involutive Law -/

section
variable {K G_F V : Type*} [CommRing K] [Group G_F] [AddCommGroup V] [Module K V]
  (G_E : Subgroup G_F) (c : G_F) (hc : c * c ∈ G_E)
  (μ : G_F →* Kˣ) (ρ : Representation K G_E V)
/-- The Bellaïche–Chenevier twisted transpose $\mathcal{T}_c(B)(v, w) =
\mu(c)^{-1} B(w, \rho(c^2) v)$ for $c^2 \in G_E$, as a $K$-linear equivalence. -/
def bcTranspose : BilinForm K V ≃ₗ[K] BilinForm K V where
  toFun B := (((μ c)⁻¹ : Kˣ) : K) • (B.compl₁₂ LinearMap.id (ρ ⟨c * c, hc⟩)).flip
  map_add' B₁ B₂ := LinearMap.ext₂ fun v w => by
    change (((μ c)⁻¹ : Kˣ) : K) * (B₁ w (ρ ⟨c * c, hc⟩ v) + B₂ w (ρ ⟨c * c, hc⟩ v)) =
      (((μ c)⁻¹ : Kˣ) : K) * B₁ w (ρ ⟨c * c, hc⟩ v) + (((μ c)⁻¹ : Kˣ) : K) * B₂ w (ρ ⟨c * c, hc⟩ v)
    ring
  map_smul' a B := LinearMap.ext₂ fun v w => by
    change (((μ c)⁻¹ : Kˣ) : K) * (a * B w (ρ ⟨c * c, hc⟩ v)) =
      a * ((((μ c)⁻¹ : Kˣ) : K) * B w (ρ ⟨c * c, hc⟩ v))
    ring
  invFun B := (μ c : K) • (B.flip.compl₁₂ LinearMap.id (ρ (⟨c * c, hc⟩ : G_E)⁻¹))
  left_inv B := LinearMap.ext₂ fun v w => by
    change (μ c : K) * ((((μ c)⁻¹ : Kˣ) : K) *
      B v (ρ ⟨c * c, hc⟩ (ρ (⟨c * c, hc⟩ : G_E)⁻¹ w))) = B v w
    rw [Representation.self_inv_apply, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul]
  right_inv B := LinearMap.ext₂ fun v w => by
    change (((μ c)⁻¹ : Kˣ) : K) * ((μ c : K) *
      B (ρ (⟨c * c, hc⟩ : G_E)⁻¹ (ρ ⟨c * c, hc⟩ v)) w) = B v w
    have hcan : ρ (⟨c * c, hc⟩ : G_E)⁻¹ (ρ ⟨c * c, hc⟩ v) = v := by simp
    rw [hcan, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
@[scoped simp] theorem bcTranspose_apply (B : BilinForm K V) (v w : V) :
    bcTranspose G_E c hc μ ρ B v w = (((μ c)⁻¹ : Kˣ) : K) * B w (ρ ⟨c * c, hc⟩ v) := rfl
theorem bcTranspose_nondegenerate_iff (B : BilinForm K V) :
    (bcTranspose G_E c hc μ ρ B).Nondegenerate ↔ B.Nondegenerate := by
  refine ⟨fun hT => ⟨fun v hv => hT.2 v (fun u => ?_), fun w hw => ?_⟩,
    fun hB => ⟨fun v hv => ?_, fun w hw => hB.1 w (fun u => ?_)⟩⟩
  · rw [bcTranspose_apply, hv (ρ ⟨c * c, hc⟩ u), mul_zero]
  · have hw' : ρ (⟨c * c, hc⟩ : G_E)⁻¹ w = 0 := hT.1 (ρ (⟨c * c, hc⟩ : G_E)⁻¹ w) fun u => by
      rw [bcTranspose_apply, Representation.self_inv_apply, hw u, mul_zero]
    rw [← Representation.self_inv_apply ρ ⟨c * c, hc⟩ w, hw', map_zero]
  · have hv' : ρ ⟨c * c, hc⟩ v = 0 := hB.2 (ρ ⟨c * c, hc⟩ v) fun u => by
      have hu := hv u
      rw [bcTranspose_apply] at hu
      exact (μ c)⁻¹.isRegular.left (by simpa using hu)
    have hrec : ρ (⟨c * c, hc⟩ : G_E)⁻¹ (ρ ⟨c * c, hc⟩ v) = v := by simp
    rw [← hrec, hv', map_zero]
  · have hu := hw (ρ (⟨c * c, hc⟩ : G_E)⁻¹ u)
    rw [bcTranspose_apply, Representation.self_inv_apply] at hu
    exact (μ c)⁻¹.isRegular.left (by simpa using hu)
end
section
variable {K G_F V : Type*} [CommRing K] [Group G_F] [AddCommGroup V] [Module K V]
/-- Stability of $(c, \mu)$-conjugate invariance under $\mathcal{T}_c$. -/
theorem IsConjInvariantForm.bcTranspose {G_E : Subgroup G_F} [G_E.Normal] {c : G_F}
    (hc : c * c ∈ G_E) {μ : G_F →* Kˣ} {ρ : Representation K G_E V} {B : BilinForm K V}
    (hB : IsConjInvariantForm G_E c μ ρ B) :
    IsConjInvariantForm G_E c μ ρ (ConjugateBilinearSign.bcTranspose G_E c hc μ ρ B) := by
  intro g v w
  rw [bcTranspose_apply, bcTranspose_apply]
  have hcomm : (⟨c * c, hc⟩ : G_E) * g =
      MulAut.conjNormal c (MulAut.conjNormal c g) * ⟨c * c, hc⟩ := Subtype.ext <| by
    simp only [Subgroup.coe_mul, MulAut.conjNormal_apply]
    group
  have hvec : ρ ⟨c * c, hc⟩ (ρ g v) =
      outerConj G_E c ρ (MulAut.conjNormal c g) (ρ ⟨c * c, hc⟩ v) := by
    rw [outerConj_apply, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← ρ.map_mul, hcomm,
      ρ.map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
  rw [outerConj_apply, hvec, hB (MulAut.conjNormal c g) w (ρ ⟨c * c, hc⟩ v),
    multiplier_conjNormal_eq]
  ring
/-- Involutive law $\mathcal{T}_c(\mathcal{T}_c(B)) = B$ on $\mathcal{B}_{c, \mu}(\rho)$. -/
theorem IsConjInvariantForm.bcTranspose_bcTranspose {G_E : Subgroup G_F} [G_E.Normal] {c : G_F}
    (hc : c * c ∈ G_E) {μ : G_F →* Kˣ} {ρ : Representation K G_E V} {B : BilinForm K V}
    (hB : IsConjInvariantForm G_E c μ ρ B) :
    ConjugateBilinearSign.bcTranspose G_E c hc μ ρ
      (ConjugateBilinearSign.bcTranspose G_E c hc μ ρ B) = B := by
  ext v w
  rw [bcTranspose_apply, bcTranspose_apply]
  have hc_fix : MulAut.conjNormal c (⟨c * c, hc⟩ : G_E) = ⟨c * c, hc⟩ := Subtype.ext <| by
    simp only [MulAut.conjNormal_apply]
    group
  have hinv_c2 : B (ρ ⟨c * c, hc⟩ v) (ρ ⟨c * c, hc⟩ w) = (μ (c * c) : K) * B v w := by
    have hstep := hB ⟨c * c, hc⟩ v w
    rwa [outerConj_apply, hc_fix] at hstep
  rw [hinv_c2, map_mul, Units.val_mul]
  have hunit : (((μ c)⁻¹ : Kˣ) : K) * ((((μ c)⁻¹ : Kˣ) : K) * (((μ c : K) * (μ c : K)) * B v w)) =
      ((((μ c)⁻¹ * μ c : Kˣ) : K) * (((μ c)⁻¹ * μ c : Kˣ) : K)) * B v w := by
    simp only [Units.val_mul]
    ring
  rw [hunit, inv_mul_cancel, Units.val_one, one_mul, one_mul]
/-- Unconditional involutive law $\mathcal{T}_c(\mathcal{T}_c(B)) = B$ when $c^2 = 1$. -/
theorem bcTranspose_bcTranspose_of_sq_eq_one (G_E : Subgroup G_F) (c : G_F) (hc : c * c ∈ G_E)
    (hc1 : c * c = 1) (μ : G_F →* Kˣ) (ρ : Representation K G_E V) (B : BilinForm K V) :
    bcTranspose G_E c hc μ ρ (bcTranspose G_E c hc μ ρ B) = B := by
  ext v w
  rw [bcTranspose_apply, bcTranspose_apply, show (⟨c * c, hc⟩ : G_E) = 1 from Subtype.ext hc1,
    ρ.map_one, one_apply_eq_self, one_apply_eq_self, ← mul_assoc, ← Units.val_mul,
    ← mul_inv_rev, ← map_mul, hc1, map_one, inv_one, Units.val_one, one_mul]
/-- Restriction of $\mathcal{T}_c$ to a $K$-linear involution on $\mathcal{B}_{c, \mu}(\rho)$. -/
def bcTransposeSubmoduleEquiv (G_E : Subgroup G_F) [G_E.Normal] (c : G_F) (hc : c * c ∈ G_E)
    (μ : G_F →* Kˣ) (ρ : Representation K G_E V) :
    conjInvariantForms G_E c μ ρ ≃ₗ[K] conjInvariantForms G_E c μ ρ where
  toFun B := ⟨bcTranspose G_E c hc μ ρ B.1, B.2.bcTranspose hc⟩
  map_add' B₁ B₂ := Subtype.ext ((bcTranspose G_E c hc μ ρ).map_add B₁.1 B₂.1)
  map_smul' a B := Subtype.ext ((bcTranspose G_E c hc μ ρ).map_smul a B.1)
  invFun B := ⟨bcTranspose G_E c hc μ ρ B.1, B.2.bcTranspose hc⟩
  left_inv B := Subtype.ext (B.2.bcTranspose_bcTranspose hc)
  right_inv B := Subtype.ext (B.2.bcTranspose_bcTranspose hc)
/-- Action of $\mathcal{T}_c$ on bundled `ConjugatePolarization`s. -/
def ConjugatePolarization.bcTranspose {G_E : Subgroup G_F} [G_E.Normal] {c : G_F}
    {μ : G_F →* Kˣ} {ρ : Representation K G_E V} (P : ConjugatePolarization G_E c μ ρ) :
    ConjugatePolarization G_E c μ ρ where
  form := ConjugateBilinearSign.bcTranspose G_E c P.conj_sq_mem μ ρ P.form
  conj_sq_mem := P.conj_sq_mem
  isConjInvariant := P.isConjInvariant.bcTranspose P.conj_sq_mem
  nondegenerate :=
    (bcTranspose_nondegenerate_iff G_E c P.conj_sq_mem μ ρ P.form).mpr P.nondegenerate
end

/-! ### 4. Schur Rigidity, the Intrinsic Polarization Sign, and Coset Invariance -/

section
variable {K G G_F V : Type*} [Field K] [Monoid G] [Group G_F] [AddCommGroup V] [Module K V]
/-- A representation $\rho$ over a field $K$ is **Schur-irreducible** if it is irreducible and
every equivariant endomorphism in $\mathrm{End}_{K[G]}(V)$ is a scalar multiple of `id`. -/
structure IsSchurIrreducible (ρ : Representation K G V) : Prop where
  /-- Irreducibility of $\rho$. -/
  isIrreducible : ρ.IsIrreducible
  /-- Scalar-endomorphism rigidity $\mathrm{End}_{K[G]}(V) = K \cdot \mathrm{id}_V$. -/
  eq_smul_id : ∀ f : ρ.IntertwiningMap ρ, ∃ a : K, f.toLinearMap = a • LinearMap.id
theorem IsSchurIrreducible.nontrivial {ρ : Representation K G V} (hS : IsSchurIrreducible ρ) :
    Nontrivial V := hS.isIrreducible.nontrivial
theorem IsSchurIrreducible.of_isAlgClosed [IsAlgClosed K] [FiniteDimensional K V]
    (ρ : Representation K G V) [hI : ρ.IsIrreducible] : IsSchurIrreducible ρ where
  isIrreducible := hI
  eq_smul_id f := by
    obtain ⟨a, ha⟩ :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
        (ρ := ρ)).2 f
    exact ⟨a, LinearMap.ext fun v => by
      simpa using (congrArg (fun φ : ρ.IntertwiningMap ρ => φ v) ha).symm⟩
theorem IsSchurIrreducible.of_finrank_eq_one [FiniteDimensional K V]
    (ρ : Representation K G V) (hdim : Module.finrank K V = 1) : IsSchurIrreducible ρ where
  isIrreducible := Representation.isIrreducible_of_finrank_eq_one ρ hdim
  eq_smul_id f := by
    let b : Module.Basis (Fin 1) K V := (Module.finBasis K V).reindex (finCongr hdim)
    refine ⟨b.repr (f (b 0)) 0, LinearMap.ext fun v => ?_⟩
    have hv : v = b.repr v 0 • b 0 := by
      conv_lhs => rw [← b.sum_repr v]
      simp
    have hfb0 : f.toLinearMap (b 0) = b.repr (f (b 0)) 0 • b 0 := by
      conv_lhs => rw [← b.sum_repr (f.toLinearMap (b 0))]
      simp
    rw [hv, map_smul, hfb0, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]
theorem IsSchurIrreducible.outerConj {G_E : Subgroup G_F} [G_E.Normal] (c : G_F)
    {ρ : Representation K G_E V} (hS : IsSchurIrreducible ρ) :
    IsSchurIrreducible (ConjugateBilinearSign.outerConj G_E c ρ) where
  isIrreducible := by
    have hI := hS.isIrreducible
    have hnt : Nontrivial V := hI.nontrivial
    refine ⟨fun σ => ?_⟩
    let σ' : Subrepresentation ρ := ⟨σ.toSubmodule, fun g v hv => by
      simpa [ConjugateBilinearSign.outerConj] using
        σ.apply_mem_toSubmodule ((MulAut.conjNormal c).symm g) hv⟩
    rcases eq_bot_or_eq_top σ' with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        (by simpa using congrArg Subrepresentation.toSubmodule h))
    · exact Or.inr (Subrepresentation.toSubmodule_injective
        (by simpa using congrArg Subrepresentation.toSubmodule h))
  eq_smul_id f :=
    hS.eq_smul_id (f.toLinearMap.intertwiningMap_of_isIntertwiningMap ρ ρ fun g v => by
      simpa [ConjugateBilinearSign.outerConj] using
        LinearMap.congr_fun (f.isIntertwining' ((MulAut.conjNormal c).symm g)) v)
theorem IsSchurIrreducible.charTwist (χ : G →* Kˣ) {ρ : Representation K G V}
    (hS : IsSchurIrreducible ρ) : IsSchurIrreducible (ρ.charTwist χ) where
  isIrreducible := (Representation.isIrreducible_charTwist_iff χ ρ).mpr hS.isIrreducible
  eq_smul_id f :=
    hS.eq_smul_id (f.toLinearMap.intertwiningMap_of_isIntertwiningMap ρ ρ fun g v => by
      have h := LinearMap.congr_fun (f.isIntertwining' g) v
      simp only [LinearMap.comp_apply, Representation.charTwist_apply_apply, map_smul] at h
      simpa [smul_smul] using congrArg (fun x : V => ((χ g)⁻¹ : Kˣ) • x) h)
end
section
variable {K G_F V : Type*} [Field K] [Group G_F] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {G_E : Subgroup G_F} [G_E.Normal] {c : G_F} {μ : G_F →* Kˣ}
  {ρ : Representation K G_E V}
/-- Scalar-uniqueness of $(c, \mu)$-invariant forms under centralizer rigidity. -/
theorem IsConjInvariantForm.exists_eq_smul_of_scalar_end {B C : BilinForm K V}
    (hEnd : ∀ f : ρ.IntertwiningMap ρ, ∃ a : K, f.toLinearMap = a • LinearMap.id)
    (hB : IsConjInvariantForm G_E c μ ρ B) (hBnd : B.Nondegenerate)
    (hC : IsConjInvariantForm G_E c μ ρ C) : ∃ a : K, C = a • B := by
  set φ : V →ₗ[K] V := C.symmCompOfNondegenerate B hBnd
  have hφB : ∀ v w : V, B (φ v) w = C v w :=
    fun v w => C.symmCompOfNondegenerate_left_apply hBnd w v
  have hφ_inter : ∀ (g : G_E) (v : V), φ (ρ g v) = ρ g (φ v) := fun g v =>
    sub_eq_zero.mp (hBnd.1 (φ (ρ g v) - ρ g (φ v)) fun w => by
      rw [map_sub, LinearMap.sub_apply, hφB, hC.apply_left_eq g v w,
        hB.apply_left_eq g (φ v) w, hφB, sub_self])
  obtain ⟨a, ha⟩ := hEnd (φ.intertwiningMap_of_isIntertwiningMap ρ ρ hφ_inter)
  have haφ : φ = a • LinearMap.id := ha
  refine ⟨a, LinearMap.ext₂ fun v w => ?_⟩
  have h := hφB v w
  rw [haφ, LinearMap.smul_apply, LinearMap.id_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul] at h
  simpa [smul_eq_mul] using h.symm
theorem IsConjInvariantForm.nondegenerate_of_ne_zero [ρ.IsIrreducible]
    {B : BilinForm K V} (hB : IsConjInvariantForm G_E c μ ρ B) (hB0 : B ≠ 0) : B.Nondegenerate := by
  let Ksub : Subrepresentation ρ := ⟨LinearMap.ker B, fun g v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    ext w
    have hvw : B v (outerConj G_E c ρ g⁻¹ w) = 0 := by
      simpa using LinearMap.congr_fun hv (outerConj G_E c ρ g⁻¹ w)
    rw [LinearMap.zero_apply, hB.apply_left_eq g v w, hvw, mul_zero]⟩
  rcases eq_bot_or_eq_top Ksub with hbot | htop
  · exact LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
      (LinearMap.separatingLeft_iff_ker_eq_bot.mpr (congrArg Subrepresentation.toSubmodule hbot))
  · exact absurd (LinearMap.ker_eq_top.mp (congrArg Subrepresentation.toSubmodule htop)) hB0
theorem ConjugatePolarization.conjInvariantForms_eq_span
    (P : ConjugatePolarization G_E c μ ρ) (hS : IsSchurIrreducible ρ) :
    conjInvariantForms G_E c μ ρ = K ∙ P.form := by
  refine le_antisymm (fun C hC => ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr P.isConjInvariant))
  obtain ⟨a, rfl⟩ :=
    P.isConjInvariant.exists_eq_smul_of_scalar_end hS.eq_smul_id P.nondegenerate hC
  exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self P.form)
private lemma finrank_conjInvariantForms_eq_one_of_ne_zero {B : BilinForm K V}
    (hB : IsConjInvariantForm G_E c μ ρ B) (hBnd : B.Nondegenerate) (hB0 : B ≠ 0)
    (hS : IsSchurIrreducible ρ) : Module.finrank K (conjInvariantForms G_E c μ ρ) = 1 := by
  have hspan : conjInvariantForms G_E c μ ρ = K ∙ B := by
    refine le_antisymm (fun C hC => ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hB))
    obtain ⟨a, rfl⟩ := hB.exists_eq_smul_of_scalar_end hS.eq_smul_id hBnd hC
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self B)
  rw [hspan, finrank_span_singleton hB0]
theorem ConjugatePolarization.finrank_conjInvariantForms_eq_one
    (P : ConjugatePolarization G_E c μ ρ) (hS : IsSchurIrreducible ρ) :
    Module.finrank K (conjInvariantForms G_E c μ ρ) = 1 := by
  have hnt : Nontrivial V := hS.nontrivial
  exact finrank_conjInvariantForms_eq_one_of_ne_zero P.isConjInvariant P.nondegenerate
    P.nondegenerate.ne_zero hS
theorem IsSchurIrreducible.finrank_conjInvariantForms_le_one (c : G_F) (μ : G_F →* Kˣ)
    (hS : IsSchurIrreducible ρ) : Module.finrank K (conjInvariantForms G_E c μ ρ) ≤ 1 := by
  by_cases hbot : conjInvariantForms G_E c μ ρ = ⊥
  · rw [hbot, finrank_bot]
    exact Nat.zero_le 1
  · obtain ⟨B, hBmem, hB0⟩ := (Submodule.ne_bot_iff _).mp hbot
    have hI : ρ.IsIrreducible := hS.isIrreducible
    exact le_of_eq (finrank_conjInvariantForms_eq_one_of_ne_zero hBmem
      (hBmem.nondegenerate_of_ne_zero hB0) hB0 hS)
/-- The Bellaïche–Chenevier polarization sign $\epsilon(P) \in K$ satisfying
$\mathcal{T}_c(P) = \epsilon(P) \cdot P$. -/
noncomputable def ConjugatePolarization.sign
    (P : ConjugatePolarization G_E c μ ρ) (hS : IsSchurIrreducible ρ) : K :=
  Classical.choose (P.isConjInvariant.exists_eq_smul_of_scalar_end hS.eq_smul_id
    P.nondegenerate (P.isConjInvariant.bcTranspose P.conj_sq_mem))
@[scoped simp] theorem ConjugatePolarization.bcTranspose_form_eq_sign_smul
    (P : ConjugatePolarization G_E c μ ρ) (hS : IsSchurIrreducible ρ) :
    ConjugateBilinearSign.bcTranspose G_E c P.conj_sq_mem μ ρ P.form = P.sign hS • P.form :=
  Classical.choose_spec (P.isConjInvariant.exists_eq_smul_of_scalar_end hS.eq_smul_id
    P.nondegenerate (P.isConjInvariant.bcTranspose P.conj_sq_mem))
theorem ConjugatePolarization.eq_sign_of_bcTranspose_eq_smul
    (P : ConjugatePolarization G_E c μ ρ) (hS : IsSchurIrreducible ρ) {ε : K}
    (hε : ConjugateBilinearSign.bcTranspose G_E c P.conj_sq_mem μ ρ P.form = ε • P.form) :
    ε = P.sign hS := by
  have hnt : Nontrivial V := hS.nontrivial
  have hdiff : (ε - P.sign hS) • P.form = 0 := by
    rw [sub_smul, ← hε, P.bcTranspose_form_eq_sign_smul hS, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right P.nondegenerate.ne_zero)
@[scoped simp] theorem ConjugatePolarization.sign_mul_self
    (P : ConjugatePolarization G_E c μ ρ) (hS : IsSchurIrreducible ρ) :
    P.sign hS * P.sign hS = 1 := by
  have hnt : Nontrivial V := hS.nontrivial
  have hinv := P.isConjInvariant.bcTranspose_bcTranspose P.conj_sq_mem
  rw [P.bcTranspose_form_eq_sign_smul hS, map_smul, P.bcTranspose_form_eq_sign_smul hS,
    smul_smul] at hinv
  have hdiff : (P.sign hS * P.sign hS - 1) • P.form = 0 := by
    rw [sub_smul, one_smul, hinv, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right P.nondegenerate.ne_zero)
theorem ConjugatePolarization.sign_eq_one_or_neg_one
    (P : ConjugatePolarization G_E c μ ρ) (hS : IsSchurIrreducible ρ) :
    P.sign hS = 1 ∨ P.sign hS = -1 := mul_self_eq_one_iff.mp (P.sign_mul_self hS)
/-- Any two $(c, \mu)$-conjugate polarizations of $\rho$ have the exact same sign. -/
theorem ConjugatePolarization.sign_eq_sign
    (P₁ P₂ : ConjugatePolarization G_E c μ ρ) (hS : IsSchurIrreducible ρ) :
    P₁.sign hS = P₂.sign hS := by
  obtain ⟨a, ha⟩ := P₁.isConjInvariant.exists_eq_smul_of_scalar_end hS.eq_smul_id
    P₁.nondegenerate P₂.isConjInvariant
  refine P₂.eq_sign_of_bcTranspose_eq_smul hS ?_
  rw [ha, map_smul, P₁.bcTranspose_form_eq_sign_smul hS, smul_comm]
@[scoped simp] theorem ConjugatePolarization.sign_smul (u : Kˣ)
    (P : ConjugatePolarization G_E c μ ρ) (hS : IsSchurIrreducible ρ) :
    (P.smul u).sign hS = P.sign hS := ConjugatePolarization.sign_eq_sign (P.smul u) P hS
end
section
variable {K G_F V : Type*} [CommRing K] [Group G_F] [AddCommGroup V] [Module K V]
/-- Coset transport $\tau_{g_0}(B)(v, w) = B(v, \rho(g_0^{-1}) w)$ along $c \mapsto g_0 c$. -/
def cosetTransport {G_E : Subgroup G_F} (ρ : Representation K G_E V) (g₀ : G_E)
    (B : BilinForm K V) : BilinForm K V := B.compl₁₂ LinearMap.id (ρ g₀⁻¹)
@[scoped simp] theorem cosetTransport_apply {G_E : Subgroup G_F} (ρ : Representation K G_E V)
    (g₀ : G_E) (B : BilinForm K V) (v w : V) :
    cosetTransport ρ g₀ B v w = B v (ρ g₀⁻¹ w) := rfl
theorem IsConjInvariantForm.cosetTransport {G_E : Subgroup G_F} [G_E.Normal] {c : G_F}
    {μ : G_F →* Kˣ} {ρ : Representation K G_E V} {B : BilinForm K V}
    (hB : IsConjInvariantForm G_E c μ ρ B) (g₀ : G_E) :
    IsConjInvariantForm G_E ((g₀ : G_F) * c) μ ρ
      (ConjugateBilinearSign.cosetTransport ρ g₀ B) := by
  intro g v w
  rw [cosetTransport_apply, cosetTransport_apply, outerConj_apply]
  have hgrp : g₀⁻¹ * MulAut.conjNormal ((g₀ : G_F) * c) g = MulAut.conjNormal c g * g₀⁻¹ :=
    Subtype.ext <| by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
      group
  have hvec : ρ g₀⁻¹ (ρ (MulAut.conjNormal ((g₀ : G_F) * c) g) w) =
      outerConj G_E c ρ g (ρ g₀⁻¹ w) := by
    rw [outerConj_apply, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← ρ.map_mul, hgrp,
      ρ.map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
  rw [hvec]
  exact hB g v (ρ g₀⁻¹ w)
theorem cosetTransport_nondegenerate_iff {G_E : Subgroup G_F} (ρ : Representation K G_E V)
    (g₀ : G_E) (B : BilinForm K V) : (cosetTransport ρ g₀ B).Nondegenerate ↔ B.Nondegenerate := by
  refine ⟨fun hT => ⟨fun v hv => hT.1 v (fun w => hv (ρ g₀⁻¹ w)), fun w hw => ?_⟩,
    fun hB => ⟨fun v hv => hB.1 v (fun u => ?_), fun w hw => ?_⟩⟩
  · have hgw : ρ g₀ w = 0 := hT.2 (ρ g₀ w) fun v => by
      have hcan : ρ g₀⁻¹ (ρ g₀ w) = w := by simp
      rw [cosetTransport_apply, hcan]
      exact hw v
    have hrec : ρ g₀⁻¹ (ρ g₀ w) = w := by simp
    rw [← hrec, hgw, map_zero]
  · have hu := hv (ρ g₀ u)
    have hcan : ρ g₀⁻¹ (ρ g₀ u) = u := by simp
    rwa [cosetTransport_apply, hcan] at hu
  · have hgw : ρ g₀⁻¹ w = 0 := hB.2 (ρ g₀⁻¹ w) fun v => hw v
    rw [← Representation.self_inv_apply ρ g₀ w, hgw, map_zero]
theorem bcTranspose_cosetTransport {G_E : Subgroup G_F} [G_E.Normal] {c : G_F}
    (hc : c * c ∈ G_E) {μ : G_F →* Kˣ} {ρ : Representation K G_E V} {B : BilinForm K V}
    (hB : IsConjInvariantForm G_E c μ ρ B) (g₀ : G_E) :
    bcTranspose G_E ((g₀ : G_F) * c) (mul_conj_sq_mem G_E hc g₀) μ ρ (cosetTransport ρ g₀ B) =
      cosetTransport ρ g₀ (bcTranspose G_E c hc μ ρ B) := by
  ext v w
  rw [bcTranspose_apply, cosetTransport_apply, cosetTransport_apply, bcTranspose_apply]
  have hgrp : g₀⁻¹ * ⟨((g₀ : G_F) * c) * ((g₀ : G_F) * c), mul_conj_sq_mem G_E hc g₀⟩ =
      MulAut.conjNormal c g₀ * ⟨c * c, hc⟩ := Subtype.ext <| by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
    group
  have hvec : ρ g₀⁻¹ (ρ ⟨((g₀ : G_F) * c) * ((g₀ : G_F) * c), mul_conj_sq_mem G_E hc g₀⟩ v) =
      outerConj G_E c ρ g₀ (ρ ⟨c * c, hc⟩ v) := by
    rw [outerConj_apply, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← ρ.map_mul, hgrp,
      ρ.map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
  rw [hvec]
  conv_lhs => rw [← Representation.self_inv_apply ρ g₀ w]
  rw [hB g₀ (ρ g₀⁻¹ w) (ρ ⟨c * c, hc⟩ v), map_mul, mul_inv_rev, Units.val_mul]
  have hcancel : (((μ c)⁻¹ : Kˣ) : K) * (((μ (g₀ : G_F))⁻¹ : Kˣ) : K) *
      ((μ (g₀ : G_F) : K) * B (ρ g₀⁻¹ w) (ρ ⟨c * c, hc⟩ v)) =
      (((μ c)⁻¹ : Kˣ) : K) * ((((μ (g₀ : G_F))⁻¹ * μ (g₀ : G_F) : Kˣ) : K) *
        B (ρ g₀⁻¹ w) (ρ ⟨c * c, hc⟩ v)) := by
    simp only [Units.val_mul]
    ring
  rw [hcancel, inv_mul_cancel, Units.val_one, one_mul]
/-- Coset transport of a `ConjugatePolarization` along $c \mapsto g_0 c$ ($g_0 \in G_E$). -/
def ConjugatePolarization.cosetTransport {G_E : Subgroup G_F} [G_E.Normal] {c : G_F}
    {μ : G_F →* Kˣ} {ρ : Representation K G_E V} (g₀ : G_E)
    (P : ConjugatePolarization G_E c μ ρ) : ConjugatePolarization G_E ((g₀ : G_F) * c) μ ρ where
  form := ConjugateBilinearSign.cosetTransport ρ g₀ P.form
  conj_sq_mem := mul_conj_sq_mem G_E P.conj_sq_mem g₀
  isConjInvariant := P.isConjInvariant.cosetTransport g₀
  nondegenerate := (cosetTransport_nondegenerate_iff ρ g₀ P.form).mpr P.nondegenerate
end
section
variable {K G_F V : Type*} [Field K] [Group G_F] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {G_E : Subgroup G_F} [G_E.Normal]
/-- **Bellaïche–Chenevier Lemma 2.1**: coset transport preserves $\epsilon(P)$. -/
@[scoped simp] theorem ConjugatePolarization.sign_cosetTransport {c : G_F} {μ : G_F →* Kˣ}
    {ρ : Representation K G_E V} (g₀ : G_E)
    (P : ConjugatePolarization G_E c μ ρ) (hS : IsSchurIrreducible ρ) :
    (P.cosetTransport g₀).sign hS = P.sign hS := by
  symm
  refine (P.cosetTransport g₀).eq_sign_of_bcTranspose_eq_smul hS ?_
  change ConjugateBilinearSign.bcTranspose G_E ((g₀ : G_F) * c)
    (mul_conj_sq_mem G_E P.conj_sq_mem g₀) μ ρ (ConjugateBilinearSign.cosetTransport ρ g₀ P.form) =
    P.sign hS • ConjugateBilinearSign.cosetTransport ρ g₀ P.form
  rw [bcTranspose_cosetTransport P.conj_sq_mem P.isConjInvariant g₀,
    P.bcTranspose_form_eq_sign_smul hS]
  ext v w
  rfl
private theorem sign_eq_of_conj_eq {c₁ c₂ : G_F} (hc : c₁ = c₂) {μ : G_F →* Kˣ}
    {ρ : Representation K G_E V}
    (P₁ : ConjugatePolarization G_E c₁ μ ρ) (P₂ : ConjugatePolarization G_E c₂ μ ρ)
    (hS : IsSchurIrreducible ρ) : P₁.sign hS = P₂.sign hS := by
  subst hc
  exact ConjugatePolarization.sign_eq_sign P₁ P₂ hS
theorem ConjugatePolarization.sign_eq_of_same_rightCoset {c₁ c₂ : G_F}
    (hcoset : c₂ * c₁⁻¹ ∈ G_E) {μ : G_F →* Kˣ} {ρ : Representation K G_E V}
    (P₁ : ConjugatePolarization G_E c₁ μ ρ) (P₂ : ConjugatePolarization G_E c₂ μ ρ)
    (hS : IsSchurIrreducible ρ) : P₁.sign hS = P₂.sign hS := by
  let g₀ : G_E := ⟨c₂ * c₁⁻¹, hcoset⟩
  rw [← P₁.sign_cosetTransport g₀ hS]
  exact sign_eq_of_conj_eq (inv_mul_cancel_right c₂ c₁) (P₁.cosetTransport g₀) P₂ hS
end

/-! ### 5. Complex-Conjugation Parity Dichotomy, Odd-Rank Sign Theorem, and Monoidal Laws -/

section
theorem bcTranspose_eq_smul_apply_of_sq_eq_one {K G_F V : Type*} [CommRing K] [Group G_F]
    [AddCommGroup V] [Module K V] {G_E : Subgroup G_F} {c : G_F}
    (hc : c * c ∈ G_E) (hc1 : c * c = 1) {μ : G_F →* Kˣ} {ρ : Representation K G_E V}
    {B : BilinForm K V} {ε : K} (hε : bcTranspose G_E c hc μ ρ B = ε • B) (v w : V) :
    B w v = (ε * (μ c : K)) * B v w := by
  have hpt := LinearMap.congr_fun (LinearMap.congr_fun hε v) w
  rw [bcTranspose_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at hpt
  have hc_one : (⟨c * c, hc⟩ : G_E) = 1 := Subtype.ext hc1
  rw [hc_one, ρ.map_one, one_apply_eq_self] at hpt
  have hmul := congrArg (fun x : K => (μ c : K) * x) hpt
  have hlhs : (μ c : K) * ((((μ c)⁻¹ : Kˣ) : K) * B w v) = B w v := by
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rw [hlhs] at hmul
  linear_combination hmul
/-- **Odd-rank skew-symmetric determinant obstruction**: if $n$ is odd and $2$ is regular in $K$,
every $A \in \mathrm{Mat}_n(K)$ with $A^{\mathsf{T}} = -A$ has $\det(A) = 0$. -/
theorem det_eq_zero_of_transpose_eq_neg_odd {K : Type*} [CommRing K] {n : ℕ}
    (hodd : Odd n) (h2 : IsRegular (2 : K)) {A : Matrix (Fin n) (Fin n) K}
    (hskew : A.transpose = -A) : A.det = 0 := by
  have hdet : A.det = -A.det := calc
    A.det = A.transpose.det := (Matrix.det_transpose A).symm
    _ = (-A).det := congrArg Matrix.det hskew
    _ = (-1 : K) ^ n * A.det := by rw [Matrix.det_neg, Fintype.card_fin]
    _ = -A.det := by rw [hodd.neg_one_pow, neg_one_mul]
  exact h2.left (show (2 : K) * A.det = (2 : K) * 0 by linear_combination hdet)
end
section
variable {K G_F V : Type*} [Field K] [Group G_F] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {G_E : Subgroup G_F} [G_E.Normal]
theorem multiplier_eq_one_or_neg_one_of_sq_eq_one {c : G_F} (hc1 : c * c = 1) (μ : G_F →* Kˣ) :
    (μ c : K) = 1 ∨ (μ c : K) = -1 :=
  mul_self_eq_one_iff.mp (by rw [← Units.val_mul, ← map_mul, hc1, map_one, Units.val_one])
theorem ConjugatePolarization.form_swap_of_sq_eq_one {c : G_F} (hc1 : c * c = 1)
    {μ : G_F →* Kˣ} {ρ : Representation K G_E V}
    (P : ConjugatePolarization G_E c μ ρ) (hS : IsSchurIrreducible ρ) (v w : V) :
    P.form w v = (P.sign hS * (μ c : K)) * P.form v w :=
  bcTranspose_eq_smul_apply_of_sq_eq_one P.conj_sq_mem hc1
    (P.bcTranspose_form_eq_sign_smul hS) v w
theorem ConjugatePolarization.isSymm_iff_sign_mul_eq_one {c : G_F} (hc1 : c * c = 1)
    {μ : G_F →* Kˣ} {ρ : Representation K G_E V}
    (P : ConjugatePolarization G_E c μ ρ) (hS : IsSchurIrreducible ρ) :
    P.form.IsSymm ↔ P.sign hS * (μ c : K) = 1 := by
  refine ⟨fun hSymm => ?_, fun hprod => ⟨fun v w => ?_⟩⟩
  · have hnt : Nontrivial V := hS.nontrivial
    have hdiff : (P.sign hS * (μ c : K) - 1) • P.form = 0 := LinearMap.ext₂ fun v w => by
      simp only [LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, sub_mul, one_mul]
      rw [← P.form_swap_of_sq_eq_one hc1 hS v w, hSymm.eq w v, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right P.nondegenerate.ne_zero)
  · rw [P.form_swap_of_sq_eq_one hc1 hS w v, hprod, one_mul]
theorem ConjugatePolarization.isAlt_iff_sign_mul_eq_neg_one {c : G_F} (hc1 : c * c = 1)
    (h2 : (2 : K) ≠ 0) {μ : G_F →* Kˣ} {ρ : Representation K G_E V}
    (P : ConjugatePolarization G_E c μ ρ) (hS : IsSchurIrreducible ρ) :
    P.form.IsAlt ↔ P.sign hS * (μ c : K) = -1 := by
  refine ⟨fun hAlt => ?_, fun hprod v => ?_⟩
  · have hnt : Nontrivial V := hS.nontrivial
    have hdiff : (P.sign hS * (μ c : K) + 1) • P.form = 0 := LinearMap.ext₂ fun v w => by
      simp only [LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, add_mul, one_mul]
      have h := hAlt (v + w)
      simp only [map_add, LinearMap.add_apply, hAlt v, hAlt w, zero_add, add_zero] at h
      rw [← P.form_swap_of_sq_eq_one hc1 hS v w]
      linear_combination h
    exact eq_neg_of_add_eq_zero_left
      ((smul_eq_zero.mp hdiff).resolve_right P.nondegenerate.ne_zero)
  · have hself := P.form_swap_of_sq_eq_one hc1 hS v v
    rw [hprod, neg_one_mul] at hself
    exact (mul_eq_zero.mp (show (2 : K) * P.form v v = 0 by linear_combination hself)).resolve_left
      h2
theorem not_nondegenerate_of_flip_eq_neg_odd_finrank (h2 : (2 : K) ≠ 0)
    (hodd : Odd (Module.finrank K V)) {B : BilinForm K V} (hskew : B.flip = -B) :
    ¬ B.Nondegenerate := by
  intro hnd
  let b := Module.finBasis K V
  let A := LinearMap.BilinForm.toMatrix b B
  have hA_skew : A.transpose = -A := Matrix.ext fun i j => by
    simpa [A, LinearMap.BilinForm.toMatrix_apply, Matrix.transpose_apply] using
      LinearMap.congr_fun (LinearMap.congr_fun hskew (b i)) (b j)
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hnd
    (det_eq_zero_of_transpose_eq_neg_odd hodd (IsRegular.of_ne_zero h2) hA_skew)
theorem not_nondegenerate_of_isAlt_odd_finrank (h2 : (2 : K) ≠ 0)
    (hodd : Odd (Module.finrank K V)) {B : BilinForm K V} (hAlt : B.IsAlt) : ¬ B.Nondegenerate := by
  refine not_nondegenerate_of_flip_eq_neg_odd_finrank h2 hodd (LinearMap.ext₂ fun v w => ?_)
  have h := hAlt (v + w)
  simp only [map_add, LinearMap.add_apply, hAlt v, hAlt w, zero_add, add_zero] at h
  change B w v = -B v w
  linear_combination h
/-- **Bellaïche–Chenevier Odd-Rank Sign Theorem**: when $\dim_K V$ is odd,
$\mathrm{char}(K) \neq 2$, and $c^2 = 1$, every polarization satisfies $\epsilon(P) = \mu(c)$. -/
theorem ConjugatePolarization.sign_eq_multiplier_of_odd_finrank {c : G_F}
    (hc1 : c * c = 1) (h2 : (2 : K) ≠ 0) (hodd : Odd (Module.finrank K V))
    {μ : G_F →* Kˣ} {ρ : Representation K G_E V}
    (P : ConjugatePolarization G_E c μ ρ) (hS : IsSchurIrreducible ρ) :
    P.sign hS = (μ c : K) := by
  have hε2 := P.sign_mul_self hS
  have hμ2 : (μ c : K) * (μ c : K) = 1 := by
    rw [← Units.val_mul, ← map_mul, hc1, map_one, Units.val_one]
  have hprod_sq : (P.sign hS * (μ c : K)) * (P.sign hS * (μ c : K)) = 1 := by
    linear_combination (μ c : K) * (μ c : K) * hε2 + hμ2
  rcases mul_self_eq_one_iff.mp hprod_sq with hplus | hminus
  · linear_combination (μ c : K) * hplus - P.sign hS * hμ2
  · exact absurd P.nondegenerate (not_nondegenerate_of_isAlt_odd_finrank h2 hodd
      ((P.isAlt_iff_sign_mul_eq_neg_one hc1 h2 hS).mpr hminus))
theorem ConjugatePolarization.isSymm_of_odd_finrank {c : G_F}
    (hc1 : c * c = 1) (h2 : (2 : K) ≠ 0) (hodd : Odd (Module.finrank K V))
    {μ : G_F →* Kˣ} {ρ : Representation K G_E V}
    (P : ConjugatePolarization G_E c μ ρ) (hS : IsSchurIrreducible ρ) : P.form.IsSymm := by
  refine (P.isSymm_iff_sign_mul_eq_one hc1 hS).mpr ?_
  rw [P.sign_eq_multiplier_of_odd_finrank hc1 h2 hodd hS, ← Units.val_mul, ← map_mul, hc1,
    map_one, Units.val_one]
theorem cyclotomicMultiplier_at_involution_of_odd {ε : G_F →* Kˣ} {c : G_F}
    (hεc : (ε c : K) = -1) {n : ℕ} (hodd : Odd n) : (cyclotomicMultiplier ε n c : K) = 1 := by
  obtain ⟨k, rfl⟩ := hodd
  rw [cyclotomicMultiplier_apply, Units.val_zpow_eq_zpow_val, hεc]
  have hexp : (1 - ((2 * k + 1 : ℕ) : ℤ)) = -(2 * (k : ℤ)) := by omega
  rw [hexp, zpow_neg, zpow_mul]
  norm_num
theorem cyclotomicMultiplier_at_involution_of_even {ε : G_F →* Kˣ} {c : G_F}
    (hεc : (ε c : K) = -1) {n : ℕ} (heven : Even n) : (cyclotomicMultiplier ε n c : K) = -1 := by
  obtain ⟨k, rfl⟩ := heven
  rw [cyclotomicMultiplier_apply, Units.val_zpow_eq_zpow_val, hεc]
  have hexp : (1 - ((k + k : ℕ) : ℤ)) = 1 - 2 * (k : ℤ) := by omega
  rw [hexp, zpow_sub₀ (by norm_num : (-1 : K) ≠ 0), zpow_one, zpow_mul]
  norm_num
/-- **Unconditional $+1$ Sign Theorem in Odd Rank**: for $\mu = \varepsilon^{1 - n}$ with
$\varepsilon(c) = -1$ at $c^2 = 1$ and $n = \dim_K V$ odd, $\epsilon(P) = +1$. -/
theorem ConjugatePolarization.sign_cyclotomic_eq_one_of_odd_finrank {c : G_F}
    (hc1 : c * c = 1) (h2 : (2 : K) ≠ 0) (hodd : Odd (Module.finrank K V))
    {ε : G_F →* Kˣ} (hεc : (ε c : K) = -1) {ρ : Representation K G_E V}
    (P : ConjugatePolarization G_E c (cyclotomicMultiplier ε (Module.finrank K V)) ρ)
    (hS : IsSchurIrreducible ρ) : P.sign hS = 1 := by
  rw [P.sign_eq_multiplier_of_odd_finrank hc1 h2 hodd hS]
  exact cyclotomicMultiplier_at_involution_of_odd hεc hodd
/-- **Even-Rank Symplectic–Orthogonal Dichotomy**: for $\mu = \varepsilon^{1 - n}$ with
$\varepsilon(c) = -1$ at $c^2 = 1$ and $n = \dim_K V$ even, $\epsilon = +1 \iff P.\mathrm{IsAlt}$
and $\epsilon = -1 \iff P.\mathrm{IsSymm}$. -/
theorem ConjugatePolarization.cyclotomic_even_finrank_dichotomy {c : G_F}
    (hc1 : c * c = 1) (h2 : (2 : K) ≠ 0) (heven : Even (Module.finrank K V))
    {ε : G_F →* Kˣ} (hεc : (ε c : K) = -1) {ρ : Representation K G_E V}
    (P : ConjugatePolarization G_E c (cyclotomicMultiplier ε (Module.finrank K V)) ρ)
    (hS : IsSchurIrreducible ρ) :
    (P.sign hS = 1 ↔ P.form.IsAlt) ∧ (P.sign hS = -1 ↔ P.form.IsSymm) := by
  have hμc : (cyclotomicMultiplier ε (Module.finrank K V) c : K) = -1 :=
    cyclotomicMultiplier_at_involution_of_even hεc heven
  refine ⟨?_, ?_⟩
  · rw [P.isAlt_iff_sign_mul_eq_neg_one hc1 h2 hS, hμc]
    exact ⟨fun hs => by rw [hs, one_mul], fun hs => by linear_combination -hs⟩
  · rw [P.isSymm_iff_sign_mul_eq_one hc1 hS, hμc]
    exact ⟨fun hs => by rw [hs, neg_mul_neg, one_mul], fun hs => by linear_combination -hs⟩
end

section
variable {K G_F V₁ V₂ V : Type*} [CommRing K] [Group G_F]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup V] [Module K V]
theorem IsConjInvariantForm.tmul {G_E : Subgroup G_F} [G_E.Normal] {c : G_F} {μ₁ μ₂ : G_F →* Kˣ}
    {ρ₁ : Representation K G_E V₁} {ρ₂ : Representation K G_E V₂}
    {B₁ : BilinForm K V₁} {B₂ : BilinForm K V₂}
    (h₁ : IsConjInvariantForm G_E c μ₁ ρ₁ B₁) (h₂ : IsConjInvariantForm G_E c μ₂ ρ₂ B₂) :
    IsConjInvariantForm G_E c (μ₁ * μ₂) (ρ₁.tprod ρ₂) (B₁.tmul B₂) := by
  intro g x y
  induction x using TensorProduct.inductionOn with
  | tmul v₁ v₂ =>
    induction y using TensorProduct.inductionOn with
    | tmul w₁ w₂ =>
      rw [outerConj_tprod, Representation.tprod_apply, Representation.tprod_apply,
        TensorProduct.map_tmul, TensorProduct.map_tmul, BilinForm.tensorDistrib_tmul,
        BilinForm.tensorDistrib_tmul, h₁ g v₁ w₁, h₂ g v₂ w₂, MonoidHom.mul_apply,
        Units.val_mul, smul_eq_mul, smul_eq_mul]
      ring
    | add _ _ hy₁ hy₂ => simp only [map_add, hy₁, hy₂, mul_add]
  | add _ _ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂, mul_add]
theorem bcTranspose_tmul (G_E : Subgroup G_F) (c : G_F) (hc : c * c ∈ G_E)
    (μ₁ μ₂ : G_F →* Kˣ) (ρ₁ : Representation K G_E V₁) (ρ₂ : Representation K G_E V₂)
    (B₁ : BilinForm K V₁) (B₂ : BilinForm K V₂) :
    bcTranspose G_E c hc (μ₁ * μ₂) (ρ₁.tprod ρ₂) (B₁.tmul B₂) =
      (bcTranspose G_E c hc μ₁ ρ₁ B₁).tmul (bcTranspose G_E c hc μ₂ ρ₂ B₂) := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul v₁ v₂ =>
    refine LinearMap.ext fun y => ?_
    induction y using TensorProduct.inductionOn with
    | tmul w₁ w₂ =>
      rw [bcTranspose_apply, Representation.tprod_apply, TensorProduct.map_tmul,
        BilinForm.tensorDistrib_tmul, BilinForm.tensorDistrib_tmul, bcTranspose_apply,
        bcTranspose_apply, MonoidHom.mul_apply, mul_inv_rev, Units.val_mul, smul_eq_mul,
        smul_eq_mul]
      ring
    | add _ _ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
  | add _ _ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
theorem IsConjInvariantForm.charTwist_ambient {G_E : Subgroup G_F} [G_E.Normal] {c : G_F}
    {μ : G_F →* Kˣ} {ρ : Representation K G_E V} {B : BilinForm K V}
    (χ : G_F →* Kˣ) (hB : IsConjInvariantForm G_E c μ ρ B) :
    IsConjInvariantForm G_E c (χ ^ 2 * μ) (ρ.charTwist (χ.comp G_E.subtype)) B := by
  intro g v w
  rw [outerConj_charTwist_ambient, Representation.charTwist_apply_apply,
    Representation.charTwist_apply_apply, map_smul, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, hB g v w]
  simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.comp_apply,
    Subgroup.coe_subtype, Units.val_mul, Units.val_pow_eq_pow_val]
  ring
@[scoped simp] theorem bcTranspose_charTwist_ambient (G_E : Subgroup G_F) (c : G_F)
    (hc : c * c ∈ G_E) (μ χ : G_F →* Kˣ) (ρ : Representation K G_E V) (B : BilinForm K V) :
    bcTranspose G_E c hc (χ ^ 2 * μ) (ρ.charTwist (χ.comp G_E.subtype)) B =
      bcTranspose G_E c hc μ ρ B := by
  ext v w
  rw [bcTranspose_apply, bcTranspose_apply, Representation.charTwist_apply_apply, map_smul,
    smul_eq_mul]
  have hu : (((χ ^ 2 * μ) c)⁻¹ : Kˣ) * (χ (c * c) : Kˣ) = (μ c)⁻¹ := by
    simp only [MonoidHom.mul_apply, map_mul, sq]
    group
  have hval : (((((χ ^ 2 * μ) c)⁻¹ : Kˣ) : K)) *
      ((χ.comp G_E.subtype ⟨c * c, hc⟩ : K) * B w (ρ ⟨c * c, hc⟩ v)) =
      (((((χ ^ 2 * μ) c)⁻¹ * χ (c * c) : Kˣ) : K)) * B w (ρ ⟨c * c, hc⟩ v) := by
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, Units.val_mul]
    ring
  rw [hval, hu]
/-- Ambient character / Tate-power twist of a `ConjugatePolarization`. -/
def ConjugatePolarization.charTwistAmbient {G_E : Subgroup G_F} [G_E.Normal] {c : G_F}
    {μ : G_F →* Kˣ} {ρ : Representation K G_E V} (χ : G_F →* Kˣ)
    (P : ConjugatePolarization G_E c μ ρ) :
    ConjugatePolarization G_E c (χ ^ 2 * μ) (ρ.charTwist (χ.comp G_E.subtype)) where
  form := P.form
  conj_sq_mem := P.conj_sq_mem
  isConjInvariant := P.isConjInvariant.charTwist_ambient χ
  nondegenerate := P.nondegenerate
end

section
variable {K G_F V₁ V₂ V : Type*} [Field K] [Group G_F]
  [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {G_E : Subgroup G_F} [G_E.Normal] {c : G_F} {μ₁ μ₂ μ : G_F →* Kˣ}
  {ρ₁ : Representation K G_E V₁} {ρ₂ : Representation K G_E V₂} {ρ : Representation K G_E V}
theorem nondegenerate_tmul {B₁ : BilinForm K V₁} {B₂ : BilinForm K V₂}
    (h₁ : B₁.Nondegenerate) (h₂ : B₂.Nondegenerate) : (B₁.tmul B₂).Nondegenerate := by
  refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun x hx => ?_
  let b₁ := Module.finBasis K V₁
  let b₂ := Module.finBasis K V₂
  let d := (B₁.dualBasis h₁ b₁).tensorProduct (B₂.dualBasis h₂ b₂)
  refine d.ext_elem fun ij => ?_
  rw [map_zero, Finsupp.zero_apply]
  have hpair := hx (b₁ ij.1 ⊗ₜ[K] b₂ ij.2)
  conv_lhs at hpair => rw [← d.sum_repr x]
  rw [map_sum, LinearMap.sum_apply] at hpair
  have hterm : ∀ pq : (Fin (Module.finrank K V₁)) × (Fin (Module.finrank K V₂)),
      (B₁.tmul B₂) (d.repr x pq • d pq) (b₁ ij.1 ⊗ₜ[K] b₂ ij.2) =
        if pq = ij then d.repr x ij else 0 := fun pq => by
    rw [map_smul, LinearMap.smul_apply, Module.Basis.tensorProduct_apply',
      BilinForm.tensorDistrib_tmul, B₁.apply_dualBasis_left h₁ b₁ pq.1 ij.1,
      B₂.apply_dualBasis_left h₂ b₂ pq.2 ij.2, smul_eq_mul, smul_eq_mul]
    by_cases hpq : pq = ij
    · subst hpq
      simp
    · by_cases h2eq : ij.2 = pq.2
      · simp [h2eq, show ij.1 ≠ pq.1 from fun h1 => hpq (Prod.ext h1.symm h2eq.symm), hpq]
      · simp [h2eq, hpq]
  simp_rw [hterm] at hpair
  simpa using hpair
/-- Tensor product of two `ConjugatePolarization`s over a field in finite dimension. -/
def ConjugatePolarization.tprod
    (P₁ : ConjugatePolarization G_E c μ₁ ρ₁) (P₂ : ConjugatePolarization G_E c μ₂ ρ₂) :
    ConjugatePolarization G_E c (μ₁ * μ₂) (ρ₁.tprod ρ₂) where
  form := P₁.form.tmul P₂.form
  conj_sq_mem := P₁.conj_sq_mem
  isConjInvariant := P₁.isConjInvariant.tmul P₂.isConjInvariant
  nondegenerate := nondegenerate_tmul P₁.nondegenerate P₂.nondegenerate
theorem ConjugatePolarization.bcTranspose_tprod_form
    (P₁ : ConjugatePolarization G_E c μ₁ ρ₁) (P₂ : ConjugatePolarization G_E c μ₂ ρ₂)
    (hS₁ : IsSchurIrreducible ρ₁) (hS₂ : IsSchurIrreducible ρ₂) :
    ConjugateBilinearSign.bcTranspose G_E c (P₁.tprod P₂).conj_sq_mem (μ₁ * μ₂)
      (ρ₁.tprod ρ₂) (P₁.tprod P₂).form = (P₁.sign hS₁ * P₂.sign hS₂) • (P₁.tprod P₂).form := by
  change ConjugateBilinearSign.bcTranspose G_E c P₁.conj_sq_mem (μ₁ * μ₂)
    (ρ₁.tprod ρ₂) (P₁.form.tmul P₂.form) = (P₁.sign hS₁ * P₂.sign hS₂) • (P₁.form.tmul P₂.form)
  rw [bcTranspose_tmul G_E c P₁.conj_sq_mem μ₁ μ₂ ρ₁ ρ₂ P₁.form P₂.form,
    P₁.bcTranspose_form_eq_sign_smul hS₁, P₂.bcTranspose_form_eq_sign_smul hS₂]
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul v₁ v₂ =>
    refine LinearMap.ext fun y => ?_
    induction y using TensorProduct.inductionOn with
    | tmul w₁ w₂ =>
      simp only [BilinForm.tensorDistrib_tmul, LinearMap.smul_apply, smul_eq_mul]
      ring
    | add _ _ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
  | add _ _ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
/-- **Tensor-Product Sign Multiplicativity**: $\epsilon(P_1 \otimes P_2) =
\epsilon(P_1) \epsilon(P_2)$. -/
theorem ConjugatePolarization.sign_tprod
    (P₁ : ConjugatePolarization G_E c μ₁ ρ₁) (P₂ : ConjugatePolarization G_E c μ₂ ρ₂)
    (hS₁ : IsSchurIrreducible ρ₁) (hS₂ : IsSchurIrreducible ρ₂)
    (hS₁₂ : IsSchurIrreducible (ρ₁.tprod ρ₂)) :
    (P₁.tprod P₂).sign hS₁₂ = P₁.sign hS₁ * P₂.sign hS₂ :=
  ((P₁.tprod P₂).eq_sign_of_bcTranspose_eq_smul hS₁₂ (P₁.bcTranspose_tprod_form P₂ hS₁ hS₂)).symm
/-- **Character-Twist Sign Invariance**: twisting $\rho$ by $\chi$ preserves $\epsilon(P)$. -/
@[scoped simp] theorem ConjugatePolarization.sign_charTwistAmbient (χ : G_F →* Kˣ)
    (P : ConjugatePolarization G_E c μ ρ) (hS : IsSchurIrreducible ρ) :
    (P.charTwistAmbient χ).sign (hS.charTwist (χ.comp G_E.subtype)) = P.sign hS := by
  symm
  refine (P.charTwistAmbient χ).eq_sign_of_bcTranspose_eq_smul
    (hS.charTwist (χ.comp G_E.subtype)) ?_
  change ConjugateBilinearSign.bcTranspose G_E c P.conj_sq_mem (χ ^ 2 * μ)
    (ρ.charTwist (χ.comp G_E.subtype)) P.form = P.sign hS • P.form
  rw [bcTranspose_charTwist_ambient]
  exact P.bcTranspose_form_eq_sign_smul hS
/-- **Polarized Crystalline Sign and Weight Synthesis**: for a Schur-irreducible representation
$\rho$ on $V$ polarized by $P$ for $\mu = \varepsilon^{1 - \dim_K V}$ at an involution $c^2 = 1$
with $\varepsilon(c) = -1$ and a pure weight-$0$ conjugate self-dual family $a$ across a CM
involution $C$ on $(I, \sigma)$, the crystalline realization is globally Hodge–Tate regular with
reflected jump sets $\mathrm{HT}_{c(\tau)} = \mathrm{HT}_{(M^\vee)[1-n], \tau}$ and pair endpoint
sum $n(n - 1)$, while $\epsilon(P) = +1$ unconditionally when $\dim_K V$ is odd. -/
theorem polarized_crystalline_sign_and_weights {I : Type*} {sigma : Equiv.Perm I}
    {C : CrystallineWeightRecipe.CMInvolution I sigma}
    {a : I → Fin (Module.finrank K V) → ℤ}
    (hcsd : CrystallineWeightRecipe.IsPureConjugateSelfDual (Module.finrank K V) C a)
    {c : G_F} (hc1 : c * c = 1) (h2 : (2 : K) ≠ 0) {ε : G_F →* Kˣ} (hεc : (ε c : K) = -1)
    (P : ConjugatePolarization G_E c (cyclotomicMultiplier ε (Module.finrank K V)) ρ)
    (hS : IsSchurIrreducible ρ) :
    (CrystallineWeightRecipe.realizeHarishChandraRecipe K
        (Module.finrank K V) I sigma a).IsHodgeTateRegular ∧
      (∀ τ : I,
        (CrystallineWeightRecipe.realizeHarishChandraRecipe K
            (Module.finrank K V) I sigma a).hodgeTateJumpSet (C.conj τ) =
          ((CrystallineWeightRecipe.realizeHarishChandraRecipe K
              (Module.finrank K V) I sigma a).dualShift
            (Module.finrank K V)).hodgeTateJumpSet τ) ∧
      (∀ τ : I,
        (CrystallineWeightRecipe.realizeHarishChandraRecipe K
            (Module.finrank K V) I sigma a).hodgeEndpoint (C.conj τ) +
          (CrystallineWeightRecipe.realizeHarishChandraRecipe K
              (Module.finrank K V) I sigma a).hodgeEndpoint τ =
          (Module.finrank K V : ℤ) * ((Module.finrank K V : ℤ) - 1)) ∧
      (Odd (Module.finrank K V) → P.sign hS = 1 ∧ P.form.IsSymm) ∧
      (Even (Module.finrank K V) →
        (P.sign hS = 1 ↔ P.form.IsAlt) ∧ (P.sign hS = -1 ↔ P.form.IsSymm)) :=
  ⟨CrystallineWeightRecipe.isHodgeTateRegular_realizeHarishChandraRecipe K
      (Module.finrank K V) I sigma hcsd.antitone,
    fun τ => (CrystallineWeightRecipe.hodgeTateJumpSet_conj_eq_dualShift_iff_pureWeightZero
      (Module.finrank K V) sigma C hcsd.antitone τ).mpr (hcsd.conj_add_rev_eq_zero τ),
    fun τ => hcsd.hodgeEndpoint_conj_add τ,
    fun hodd => ⟨P.sign_cyclotomic_eq_one_of_odd_finrank hc1 h2 hodd hεc hS,
      P.isSymm_of_odd_finrank hc1 h2 hodd hS⟩,
    fun heven => P.cyclotomic_even_finrank_dichotomy hc1 h2 heven hεc hS⟩
end

/-! ### 6. Rational Ground Realizations and Reducible Non-Uniqueness Counterexample -/

section
/-- Infinite-order rational character $r_m \mapsto 2^m \in \mathbb{Q}^\times$ on $D_\infty$. -/
noncomputable def cmDihedralChar : TauCeti.dihedralRotations 0 →* ℚˣ where
  toFun g := (Units.mk0 (2 : ℚ) two_ne_zero) ^
    (ZMod.castHom (dvd_zero 0) ℤ (Multiplicative.toAdd (TauCeti.dihedralRotationsMulEquiv 0 g)))
  map_one' := by rw [map_one, toAdd_one, map_zero, zpow_zero]
  map_mul' x y := by rw [map_mul, toAdd_mul, map_add, zpow_add]
/-- One-dimensional rational CM-type character representation on $\mathbb{Q}$. -/
noncomputable def cmCharRep : Representation ℚ (TauCeti.dihedralRotations 0) ℚ :=
  Representation.ofLinearCharacter cmDihedralChar
theorem isSchurIrreducible_cmCharRep : IsSchurIrreducible cmCharRep :=
  IsSchurIrreducible.of_finrank_eq_one cmCharRep (Module.finrank_self ℚ)
theorem not_nonempty_outerConj_equiv_cmCharRep :
    ¬ Nonempty
      ((outerConj (TauCeti.dihedralRotations 0) (DihedralGroup.sr 0) cmCharRep).Equiv
        cmCharRep) := by
  rintro ⟨e⟩
  let r₁ : TauCeti.dihedralRotations 0 :=
    ⟨DihedralGroup.r (1 : ZMod 0), TauCeti.r_mem_dihedralRotations 1⟩
  have he1 : e 1 ≠ 0 :=
    fun h0 => one_ne_zero (e.toLinearEquiv.injective (h0.trans (map_zero e).symm))
  have hinter := LinearMap.congr_fun (e.isIntertwining' r₁) (1 : ℚ)
  simp only [LinearMap.comp_apply, outerConj_apply,
    TauCeti.conjNormal_eq_inv_of_notMem_dihedralRotations
      (TauCeti.sr_notMem_dihedralRotations 0) r₁] at hinter
  have hr1_val : cmDihedralChar r₁ = Units.mk0 (2 : ℚ) two_ne_zero := by simp [cmDihedralChar, r₁]
  have hr1_act : cmCharRep r₁ (e 1) = 2 * e 1 := by
    simp [cmCharRep, Representation.ofLinearCharacter_apply, hr1_val]
  have hr1_inv_act : e (cmCharRep r₁⁻¹ 1) = (2 : ℚ)⁻¹ * e 1 := by
    have hr1_inv : cmDihedralChar r₁⁻¹ = (Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ := by
      rw [map_inv, hr1_val]
    have hval : cmCharRep r₁⁻¹ 1 = ((2 : ℚ)⁻¹ : ℚ) • (1 : ℚ) := by
      rw [cmCharRep, Representation.ofLinearCharacter_apply, hr1_inv, Units.val_inv_eq_inv_val,
        Units.val_mk0, smul_eq_mul]
    rw [hval, map_smul, smul_eq_mul]
  change e (cmCharRep r₁⁻¹ 1) = cmCharRep r₁ (e 1) at hinter
  rw [hr1_inv_act, hr1_act] at hinter
  exact he1 ((mul_eq_zero.mp (show ((2 : ℚ)⁻¹ - 2) * e 1 = 0 by
    linear_combination hinter)).resolve_left (by norm_num))
/-- Ground Producer 1: $(s_0, 1)$-conjugate polarization of `cmCharRep` over $\mathbb{Q}$. -/
noncomputable def cmCharPolarization :
    ConjugatePolarization (TauCeti.dihedralRotations 0) (DihedralGroup.sr 0) 1 cmCharRep where
  form := LinearMap.mul ℚ ℚ
  conj_sq_mem := by
    rw [DihedralGroup.sr_mul_sr, sub_self]
    exact TauCeti.r_mem_dihedralRotations 0
  isConjInvariant := fun g v w => by
    rw [outerConj_apply, TauCeti.conjNormal_eq_inv_of_notMem_dihedralRotations
      (TauCeti.sr_notMem_dihedralRotations 0) g]
    simp only [LinearMap.mul_apply', cmCharRep, Representation.ofLinearCharacter_apply,
      MonoidHom.one_apply, Units.val_one, one_mul]
    rw [cmDihedralChar.map_inv]
    have hcan : (cmDihedralChar g : ℚ) * (((cmDihedralChar g)⁻¹ : ℚˣ) : ℚ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      ((cmDihedralChar g : ℚ) * v) * ((((cmDihedralChar g)⁻¹ : ℚˣ) : ℚ) * w) =
          ((cmDihedralChar g : ℚ) * (((cmDihedralChar g)⁻¹ : ℚˣ) : ℚ)) * (v * w) := by ring
      _ = v * w := by rw [hcan, one_mul]
  nondegenerate := ⟨fun _ hx => by simpa using hx 1, fun _ hy => by simpa using hy 1⟩
theorem isConjInvariantForm_cmCharPolarization :
    IsConjInvariantForm (TauCeti.dihedralRotations 0) (DihedralGroup.sr 0) 1 cmCharRep
      (LinearMap.mul ℚ ℚ) :=
  cmCharPolarization.isConjInvariant
theorem sign_cmCharPolarization : cmCharPolarization.sign isSchurIrreducible_cmCharRep = 1 := by
  have hc1 : DihedralGroup.sr (0 : ZMod 0) * DihedralGroup.sr 0 = 1 := by
    rw [DihedralGroup.sr_mul_sr, sub_self]
    rfl
  exact cmCharPolarization.sign_eq_multiplier_of_odd_finrank hc1 (by norm_num)
    ((Module.finrank_self ℚ).symm ▸ odd_one) isSchurIrreducible_cmCharRep
/-- Reflection $(x_0, x_1) \mapsto (x_0, -x_1)$ on $\mathbb{Q}^2$. -/
def planeReflect : Module.End ℚ (Fin 2 → ℚ) where
  toFun v | ⟨0, _⟩ => v 0 | ⟨1, _⟩ => -v 1
  map_add' u v := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => neg_add (u 1) (v 1)
  map_smul' a v := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => (mul_neg a (v 1)).symm
/-- Coordinate swap $(x_0, x_1) \mapsto (x_1, x_0)$ on $\mathbb{Q}^2$. -/
def planeSwap : Module.End ℚ (Fin 2 → ℚ) where
  toFun v | ⟨0, _⟩ => v 1 | ⟨1, _⟩ => v 0
  map_add' _ _ := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  map_smul' _ _ := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
theorem planeReflect_sq : planeReflect * planeReflect = 1 :=
  LinearMap.ext fun v => funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => neg_neg (v 1)
theorem planeSwap_sq : planeSwap * planeSwap = 1 :=
  LinearMap.ext fun _ => funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
theorem planeReflectSwap_pow_four : (planeReflect * planeSwap) ^ 4 = 1 :=
  LinearMap.ext fun v => funext fun | ⟨0, _⟩ => neg_neg (v 0) | ⟨1, _⟩ => neg_neg (v 1)
/-- Faithful two-dimensional representation of $D_4$ on $\mathbb{Q}^2$. -/
def dihedralPlaneRep : Representation ℚ (DihedralGroup 4) (Fin 2 → ℚ) :=
  TauCeti.dihedralHom planeReflect_sq planeSwap_sq planeReflectSwap_pow_four
/-- Index-$2$ normal subgroup $D_4 \times \{1\} \trianglelefteq D_4 \times \mathbb{Z}^\times$. -/
abbrev dihedralNormalSubgroup : Subgroup (DihedralGroup 4 × ℤˣ) :=
  (MonoidHom.snd (DihedralGroup 4) ℤˣ).ker
/-- Central coset involution $c = (1, -1) \in D_4 \times \mathbb{Z}^\times$. -/
def dihedralConjElem : DihedralGroup 4 × ℤˣ := (1, -1)
/-- Restriction of `dihedralPlaneRep` to `dihedralNormalSubgroup`. -/
def dihedralSubgroupRep : Representation ℚ dihedralNormalSubgroup (Fin 2 → ℚ) :=
  dihedralPlaneRep.comp ((MonoidHom.fst (DihedralGroup 4) ℤˣ).comp dihedralNormalSubgroup.subtype)
private lemma dihedralPlaneRep_sr_zero : dihedralPlaneRep (DihedralGroup.sr 0) = planeReflect := by
  rw [dihedralPlaneRep, TauCeti.dihedralHom_sr_units]
  have hz : (ZMod.cast (0 : ZMod 4) : ℤ) = 0 := rfl
  rw [hz, zpow_zero, Units.val_one, mul_one]
private lemma dihedralPlaneRep_sr_one : dihedralPlaneRep (DihedralGroup.sr 1) = planeSwap := by
  rw [dihedralPlaneRep, TauCeti.dihedralHom_sr_units]
  have hz : (ZMod.cast (1 : ZMod 4) : ℤ) = 1 := rfl
  rw [hz, zpow_one, Units.val_mul, ← mul_assoc, planeReflect_sq, one_mul]
private def stdBasis0 : Fin 2 → ℚ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
private def stdBasis1 : Fin 2 → ℚ | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
private lemma fin2_ext {u v : Fin 2 → ℚ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
  funext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1
private lemma vec_eq_stdBasis_comb (v : Fin 2 → ℚ) : v = v 0 • stdBasis0 + v 1 • stdBasis1 :=
  fin2_ext (by
    change v 0 = v 0 * 1 + v 1 * 0
    ring) (by
    change v 1 = v 0 * 0 + v 1 * 1
    ring)
theorem isSchurIrreducible_dihedralSubgroupRep : IsSchurIrreducible dihedralSubgroupRep where
  isIrreducible := by
    have hnt : Nontrivial (Fin 2 → ℚ) :=
      ⟨fun _ => 0, fun _ => 1, fun h => zero_ne_one (congrFun h 0)⟩
    refine ⟨fun W => ?_⟩
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · refine Or.inr (Subrepresentation.toSubmodule_injective ?_)
      rw [Subrepresentation.toSubmodule_top, eq_top_iff]
      obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W.toSubmodule).mp
        fun h => hbot (Subrepresentation.toSubmodule_injective h)
      let gs : dihedralNormalSubgroup := ⟨(DihedralGroup.sr 0, 1), rfl⟩
      let gt : dihedralNormalSubgroup := ⟨(DihedralGroup.sr 1, 1), rfl⟩
      have hgs : planeReflect v ∈ W.toSubmodule := by
        have h := W.apply_mem_toSubmodule gs hvW
        rwa [show dihedralSubgroupRep gs v = planeReflect v from
          congrFun (congrArg DFunLike.coe dihedralPlaneRep_sr_zero) v] at h
      have hgt_mem : ∀ u ∈ W.toSubmodule, planeSwap u ∈ W.toSubmodule := fun u hu => by
        have h := W.apply_mem_toSubmodule gt hu
        rwa [show dihedralSubgroupRep gt u = planeSwap u from
          congrFun (congrArg DFunLike.coe dihedralPlaneRep_sr_one) u] at h
      have hte0 : planeSwap stdBasis0 = stdBasis1 := fin2_ext rfl rfl
      have hte1 : planeSwap stdBasis1 = stdBasis0 := fin2_ext rfl rfl
      have he01 : stdBasis0 ∈ W.toSubmodule ∧ stdBasis1 ∈ W.toSubmodule := by
        by_cases hv00 : v 0 ≠ 0
        · have hsum : (2 * v 0)⁻¹ • (v + planeReflect v) = stdBasis0 := fin2_ext (by
            change (2 * v 0)⁻¹ * (v 0 + v 0) = 1
            field_simp [hv00]
            ring) (by
            change (2 * v 0)⁻¹ * (v 1 + -v 1) = 0
            ring)
          have he0 := hsum ▸ W.toSubmodule.smul_mem (2 * v 0)⁻¹ (W.toSubmodule.add_mem hvW hgs)
          exact ⟨he0, hte0 ▸ hgt_mem stdBasis0 he0⟩
        · rw [not_not] at hv00
          have hv10 : v 1 ≠ 0 := fun hv10 => hv0 (fin2_ext hv00 hv10)
          have hdiff : (2 * v 1)⁻¹ • (v - planeReflect v) = stdBasis1 := fin2_ext (by
            change (2 * v 1)⁻¹ * (v 0 - v 0) = 0
            ring) (by
            change (2 * v 1)⁻¹ * (v 1 - -v 1) = 1
            field_simp [hv10]
            ring)
          have he1 := hdiff ▸ W.toSubmodule.smul_mem (2 * v 1)⁻¹ (W.toSubmodule.sub_mem hvW hgs)
          exact ⟨hte1 ▸ hgt_mem stdBasis1 he1, he1⟩
      intro u _
      rw [vec_eq_stdBasis_comb u]
      exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem (u 0) he01.1)
        (W.toSubmodule.smul_mem (u 1) he01.2)
  eq_smul_id f := by
    let gs : dihedralNormalSubgroup := ⟨(DihedralGroup.sr 0, 1), rfl⟩
    let gt : dihedralNormalSubgroup := ⟨(DihedralGroup.sr 1, 1), rfl⟩
    have hse0 : planeReflect stdBasis0 = stdBasis0 := fin2_ext rfl neg_zero
    have hte0 : planeSwap stdBasis0 = stdBasis1 := fin2_ext rfl rfl
    have hfs : f.toLinearMap stdBasis0 = planeReflect (f.toLinearMap stdBasis0) := by
      have h := LinearMap.congr_fun (f.isIntertwining' gs) stdBasis0
      simp only [LinearMap.comp_apply] at h
      rwa [show dihedralSubgroupRep gs = planeReflect from dihedralPlaneRep_sr_zero, hse0] at h
    have hft : f.toLinearMap stdBasis1 = planeSwap (f.toLinearMap stdBasis0) := by
      have h := LinearMap.congr_fun (f.isIntertwining' gt) stdBasis0
      simp only [LinearMap.comp_apply] at h
      rwa [show dihedralSubgroupRep gt = planeSwap from dihedralPlaneRep_sr_one, hte0] at h
    have hf01 : f.toLinearMap stdBasis0 1 = 0 := by
      linarith [show f.toLinearMap stdBasis0 1 = -(f.toLinearMap stdBasis0 1) from congrFun hfs 1]
    refine ⟨f.toLinearMap stdBasis0 0, LinearMap.ext fun v => ?_⟩
    conv_lhs => rw [vec_eq_stdBasis_comb v]
    rw [map_add, map_smul, map_smul, hft]
    refine fin2_ext ?_ ?_
    · change v 0 * f.toLinearMap stdBasis0 0 + v 1 * f.toLinearMap stdBasis0 1 =
        f.toLinearMap stdBasis0 0 * v 0
      rw [hf01]
      ring
    · change v 0 * f.toLinearMap stdBasis0 1 + v 1 * f.toLinearMap stdBasis0 0 =
        f.toLinearMap stdBasis0 0 * v 1
      rw [hf01]
      ring
/-- Canonical embedding $\mathbb{Z}^\times \to^* \mathbb{Q}^\times$. -/
def intUnitToRatUnit : ℤˣ →* ℚˣ := Units.map (Int.castRingHom ℚ).toMonoidHom
/-- Reflection-parity character $\delta : D_4 \to^* \mathbb{Q}^\times$. -/
def dihedralParityChar : DihedralGroup 4 →* ℚˣ where
  toFun | DihedralGroup.r _ => 1 | DihedralGroup.sr _ => -1
  map_one' := rfl
  map_mul' | .r _, .r _ | .r _, .sr _ | .sr _, .r _ | .sr _, .sr _ => by simp
/-- Symplectic ambient multiplier $\mu_{\mathrm{symp}}(h, u) = \delta(h) u$. -/
def dihedralSympMultiplier : DihedralGroup 4 × ℤˣ →* ℚˣ :=
  (dihedralParityChar.comp (MonoidHom.fst (DihedralGroup 4) ℤˣ)) *
    (intUnitToRatUnit.comp (MonoidHom.snd (DihedralGroup 4) ℤˣ))
/-- Orthogonal ambient multiplier $\mu_{\mathrm{orth}}(h, u) = u$. -/
def dihedralOrthMultiplier : DihedralGroup 4 × ℤˣ →* ℚˣ :=
  intUnitToRatUnit.comp (MonoidHom.snd (DihedralGroup 4) ℤˣ)
/-- Standard symplectic bilinear form $J(v, w) = v_0 w_1 - v_1 w_0$ on $\mathbb{Q}^2$. -/
def symplecticPlaneForm : BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.BilinForm.linMulLin (LinearMap.proj 0) (LinearMap.proj 1) -
    LinearMap.BilinForm.linMulLin (LinearMap.proj 1) (LinearMap.proj 0)
/-- Standard Euclidean symmetric bilinear form $I(v, w) = v_0 w_0 + v_1 w_1$ on $\mathbb{Q}^2$. -/
def orthogonalPlaneForm : BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.BilinForm.linMulLin (LinearMap.proj 0) (LinearMap.proj 0) +
    LinearMap.BilinForm.linMulLin (LinearMap.proj 1) (LinearMap.proj 1)
private lemma fin2_eq_zero {u : Fin 2 → ℚ} (h0 : u 0 = 0) (h1 : u 1 = 0) : u = 0 := fin2_ext h0 h1
theorem nondegenerate_symplecticPlaneForm : symplecticPlaneForm.Nondegenerate :=
  ⟨fun v hv => fin2_eq_zero
    (by linarith [show v 0 * 1 - v 1 * 0 = 0 from hv stdBasis1])
    (by linarith [show v 0 * -(0 : ℚ) - v 1 * -(1 : ℚ) = 0 from hv (-stdBasis0)]),
   fun w hw => fin2_eq_zero
    (by linarith [show -(0 : ℚ) * w 1 - -(1 : ℚ) * w 0 = 0 from hw (-stdBasis1)])
    (by linarith [show 1 * w 1 - 0 * w 0 = 0 from hw stdBasis0])⟩
theorem nondegenerate_orthogonalPlaneForm : orthogonalPlaneForm.Nondegenerate :=
  ⟨fun v hv => fin2_eq_zero
    (by linarith [show v 0 * 1 + v 1 * 0 = 0 from hv stdBasis0])
    (by linarith [show v 0 * 0 + v 1 * 1 = 0 from hv stdBasis1]),
   fun w hw => fin2_eq_zero
    (by linarith [show 1 * w 0 + 0 * w 1 = 0 from hw stdBasis0])
    (by linarith [show 0 * w 0 + 1 * w 1 = 0 from hw stdBasis1])⟩
private lemma dihedral_bilin_scale (B : BilinForm ℚ (Fin 2 → ℚ)) (χ : DihedralGroup 4 →* ℚˣ)
    (hs0 : ∀ x y, B (planeReflect x) (planeReflect y) = (χ (DihedralGroup.sr 0) : ℚ) * B x y)
    (hs1 : ∀ x y, B (planeSwap x) (planeSwap y) = (χ (DihedralGroup.sr 1) : ℚ) * B x y)
    (h : DihedralGroup 4) (v w : Fin 2 → ℚ) :
    B (dihedralPlaneRep h v) (dihedralPlaneRep h w) = (χ h : ℚ) * B v w := by
  let Hsub : Subgroup (DihedralGroup 4) :=
    { carrier := {k | ∀ x y, B (dihedralPlaneRep k x) (dihedralPlaneRep k y) = (χ k : ℚ) * B x y}
      one_mem' := fun x y => by
        rw [dihedralPlaneRep.map_one, χ.map_one, one_apply_eq_self, one_apply_eq_self,
          Units.val_one, one_mul]
      mul_mem' := fun {a b} ha hb x y => by
        rw [dihedralPlaneRep.map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
          LinearMap.comp_apply, ha, hb, χ.map_mul, Units.val_mul, mul_assoc]
      inv_mem' := fun {a} ha x y => by
        have hxy := ha (dihedralPlaneRep a⁻¹ x) (dihedralPlaneRep a⁻¹ y)
        rw [Representation.self_inv_apply, Representation.self_inv_apply] at hxy
        rw [χ.map_inv]
        have hmul : (((χ a)⁻¹ : ℚˣ) : ℚ) * B x y =
            (((χ a)⁻¹ : ℚˣ) : ℚ) *
              ((χ a : ℚ) * B (dihedralPlaneRep a⁻¹ x) (dihedralPlaneRep a⁻¹ y)) :=
          congrArg (fun q : ℚ => (((χ a)⁻¹ : ℚˣ) : ℚ) * q) hxy
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hmul
        exact hmul.symm }
  have hsr0 : DihedralGroup.sr (0 : ZMod 4) ∈ Hsub :=
    fun x y => dihedralPlaneRep_sr_zero.symm ▸ hs0 x y
  have hsr1 : DihedralGroup.sr (1 : ZMod 4) ∈ Hsub :=
    fun x y => dihedralPlaneRep_sr_one.symm ▸ hs1 x y
  have hr1 : DihedralGroup.r (1 : ZMod 4) ∈ Hsub :=
    (show DihedralGroup.r (1 : ZMod 4) = DihedralGroup.sr 0 * DihedralGroup.sr 1 by
      rw [DihedralGroup.sr_mul_sr, sub_zero]) ▸ Hsub.mul_mem hsr0 hsr1
  have hr_all : ∀ i : ZMod 4, DihedralGroup.r i ∈ Hsub := fun i => by
    fin_cases i
    · exact Hsub.one_mem
    · exact hr1
    · exact (DihedralGroup.r_mul_r 1 1).symm ▸ Hsub.mul_mem hr1 hr1
    · exact (DihedralGroup.inv_r 1).symm ▸ Hsub.inv_mem hr1
  have hmem : h ∈ Hsub := by
    rcases h with i | i
    · exact hr_all i
    · exact (show DihedralGroup.sr i = DihedralGroup.sr 0 * DihedralGroup.r i by
        rw [DihedralGroup.sr_mul_r, zero_add]) ▸ Hsub.mul_mem hsr0 (hr_all i)
  exact hmem v w
private lemma conjNormal_dihedralConjElem (g : dihedralNormalSubgroup) :
    MulAut.conjNormal dihedralConjElem g = g :=
  Subtype.ext (Prod.ext (by simp [MulAut.conjNormal_apply, dihedralConjElem])
    (by simp [MulAut.conjNormal_apply, dihedralConjElem]))
private lemma dihedralConjElem_sq : dihedralConjElem * dihedralConjElem = 1 :=
  Prod.ext rfl (by decide)
/-- Ground Producer 2: 2D Schur-irreducible symplectic dihedral polarization over $\mathbb{Q}$. -/
def dihedralSymplecticPolarization :
    ConjugatePolarization dihedralNormalSubgroup dihedralConjElem
      dihedralSympMultiplier dihedralSubgroupRep where
  form := symplecticPlaneForm
  conj_sq_mem := (Prod.ext rfl (by decide) : dihedralConjElem * dihedralConjElem = 1).symm ▸
    dihedralNormalSubgroup.one_mem
  isConjInvariant := fun g v w => by
    rw [outerConj_apply, conjNormal_dihedralConjElem,
      show (dihedralSympMultiplier g.1 : ℚ) = (dihedralParityChar g.1.1 : ℚ) by
        simp [dihedralSympMultiplier, show g.1.2 = 1 from g.2]]
    exact dihedral_bilin_scale symplecticPlaneForm dihedralParityChar
      (fun x y => by
        change x 0 * (-y 1) - (-x 1) * y 0 = (-1 : ℚ) * (x 0 * y 1 - x 1 * y 0)
        ring) (fun x y => by
        change x 1 * y 0 - x 0 * y 1 = (-1 : ℚ) * (x 0 * y 1 - x 1 * y 0)
        ring) g.1.1 v w
  nondegenerate := nondegenerate_symplecticPlaneForm
theorem isConjInvariantForm_symplecticPlaneForm :
    IsConjInvariantForm dihedralNormalSubgroup dihedralConjElem dihedralSympMultiplier
      dihedralSubgroupRep symplecticPlaneForm :=
  dihedralSymplecticPolarization.isConjInvariant
theorem isAlt_dihedralSymplecticPolarization : dihedralSymplecticPolarization.form.IsAlt :=
  fun v => sub_eq_zero.mpr (mul_comm (v 0) (v 1))
theorem sign_dihedralSymplecticPolarization :
    dihedralSymplecticPolarization.sign isSchurIrreducible_dihedralSubgroupRep = 1 := by
  have hμc : (dihedralSympMultiplier dihedralConjElem : ℚ) = -1 := by
    simp [dihedralSympMultiplier, dihedralConjElem, dihedralParityChar, intUnitToRatUnit]
  have hprod := (dihedralSymplecticPolarization.isAlt_iff_sign_mul_eq_neg_one dihedralConjElem_sq
    (by norm_num) isSchurIrreducible_dihedralSubgroupRep).mp isAlt_dihedralSymplecticPolarization
  rw [hμc] at hprod
  linear_combination -hprod
/-- Ground Producer 3: 2D Schur-irreducible orthogonal dihedral polarization over $\mathbb{Q}$. -/
def dihedralOrthogonalPolarization :
    ConjugatePolarization dihedralNormalSubgroup dihedralConjElem
      dihedralOrthMultiplier dihedralSubgroupRep where
  form := orthogonalPlaneForm
  conj_sq_mem := (Prod.ext rfl (by decide) : dihedralConjElem * dihedralConjElem = 1).symm ▸
    dihedralNormalSubgroup.one_mem
  isConjInvariant := fun g v w => by
    rw [outerConj_apply, conjNormal_dihedralConjElem,
      show (dihedralOrthMultiplier g.1 : ℚ) = ((1 : DihedralGroup 4 →* ℚˣ) g.1.1 : ℚ) by
        simp [dihedralOrthMultiplier, show g.1.2 = 1 from g.2]]
    exact dihedral_bilin_scale orthogonalPlaneForm 1
      (fun x y => by
        change x 0 * y 0 + (-x 1) * (-y 1) = (1 : ℚ) * (x 0 * y 0 + x 1 * y 1)
        ring) (fun x y => by
        change x 1 * y 1 + x 0 * y 0 = (1 : ℚ) * (x 0 * y 0 + x 1 * y 1)
        ring) g.1.1 v w
  nondegenerate := nondegenerate_orthogonalPlaneForm
theorem isSymm_dihedralOrthogonalPolarization : dihedralOrthogonalPolarization.form.IsSymm :=
  ⟨fun v w => congrArg₂ (· + ·) (mul_comm (v 0) (w 0)) (mul_comm (v 1) (w 1))⟩
theorem sign_dihedralOrthogonalPolarization :
    dihedralOrthogonalPolarization.sign isSchurIrreducible_dihedralSubgroupRep = -1 := by
  have hμc : (dihedralOrthMultiplier dihedralConjElem : ℚ) = -1 := by
    simp [dihedralOrthMultiplier, dihedralConjElem, intUnitToRatUnit]
  have hprod := (dihedralOrthogonalPolarization.isSymm_iff_sign_mul_eq_one dihedralConjElem_sq
    isSchurIrreducible_dihedralSubgroupRep).mp isSymm_dihedralOrthogonalPolarization
  rw [hμc] at hprod
  linear_combination -hprod
/-- Reducible two-dimensional trivial representation of $\{1\} \trianglelefteq \mathbb{Z}^\times$
on $\mathbb{Q}^2$. -/
def reduciblePlaneRep : Representation ℚ (⊥ : Subgroup ℤˣ) (Fin 2 → ℚ) :=
  Representation.trivial ℚ (⊥ : Subgroup ℤˣ) (Fin 2 → ℚ)
theorem not_isSchurIrreducible_reduciblePlaneRep : ¬ IsSchurIrreducible reduciblePlaneRep := by
  intro hS
  let f : reduciblePlaneRep.IntertwiningMap reduciblePlaneRep :=
    planeReflect.intertwiningMap_of_isIntertwiningMap reduciblePlaneRep reduciblePlaneRep
      fun _ _ => by simp [reduciblePlaneRep]
  obtain ⟨a, ha⟩ := hS.eq_smul_id f
  have h0 := congrFun (LinearMap.congr_fun ha fun _ => 1) 0
  have h1 := congrFun (LinearMap.congr_fun ha fun _ => 1) 1
  change (1 : ℚ) = a * 1 at h0
  change (-1 : ℚ) = a * 1 at h1
  linarith
/-- Symplectic $(-1, \mu)$-conjugate polarization on `reduciblePlaneRep`. -/
def reducibleSympPolarization :
    ConjugatePolarization (⊥ : Subgroup ℤˣ) (-1 : ℤˣ) intUnitToRatUnit reduciblePlaneRep where
  form := symplecticPlaneForm
  conj_sq_mem := (show (-1 : ℤˣ) * (-1 : ℤˣ) = 1 by decide) ▸ Subgroup.one_mem ⊥
  isConjInvariant := fun g _ _ => by
    simp [reduciblePlaneRep, outerConj_apply, Subgroup.mem_bot.mp g.2]
  nondegenerate := nondegenerate_symplecticPlaneForm
/-- Orthogonal $(-1, \mu)$-conjugate polarization on `reduciblePlaneRep`. -/
def reducibleOrthPolarization :
    ConjugatePolarization (⊥ : Subgroup ℤˣ) (-1 : ℤˣ) intUnitToRatUnit reduciblePlaneRep where
  form := orthogonalPlaneForm
  conj_sq_mem := (show (-1 : ℤˣ) * (-1 : ℤˣ) = 1 by decide) ▸ Subgroup.one_mem ⊥
  isConjInvariant := fun g _ _ => by
    simp [reduciblePlaneRep, outerConj_apply, Subgroup.mem_bot.mp g.2]
  nondegenerate := nondegenerate_orthogonalPlaneForm
/-- **Sharpness Counterexample**: without `IsSchurIrreducible`, `reduciblePlaneRep` simultaneously
admits nondegenerate conjugate polarizations with opposite eigenvalues $+1$ and $-1$. -/
theorem reducible_simultaneous_opposite_signs :
    bcTranspose (⊥ : Subgroup ℤˣ) (-1 : ℤˣ) reducibleSympPolarization.conj_sq_mem
      intUnitToRatUnit reduciblePlaneRep reducibleSympPolarization.form =
      (1 : ℚ) • reducibleSympPolarization.form ∧
    bcTranspose (⊥ : Subgroup ℤˣ) (-1 : ℤˣ) reducibleOrthPolarization.conj_sq_mem
      intUnitToRatUnit reduciblePlaneRep reducibleOrthPolarization.form =
      (-1 : ℚ) • reducibleOrthPolarization.form := by
  have hc_one : ∀ h, (⟨(-1 : ℤˣ) * (-1 : ℤˣ), h⟩ : (⊥ : Subgroup ℤˣ)) = 1 :=
    fun _ => Subtype.ext (show (-1 : ℤˣ) * (-1 : ℤˣ) = 1 by decide)
  have hμinv : (((intUnitToRatUnit (-1 : ℤˣ))⁻¹ : ℚˣ) : ℚ) = -1 := by simp [intUnitToRatUnit]
  refine ⟨LinearMap.ext₂ fun v w => ?_, LinearMap.ext₂ fun v w => ?_⟩
  · rw [bcTranspose_apply, hc_one, reduciblePlaneRep.map_one, one_apply_eq_self, hμinv]
    change (-1 : ℚ) * (w 0 * v 1 - w 1 * v 0) = (1 : ℚ) * (v 0 * w 1 - v 1 * w 0)
    ring
  · rw [bcTranspose_apply, hc_one, reduciblePlaneRep.map_one, one_apply_eq_self, hμinv]
    change (-1 : ℚ) * (w 0 * v 0 + w 1 * v 1) = (-1 : ℚ) * (v 0 * w 0 + v 1 * w 1)
    ring
end

end NumberTheory.GaloisRepresentations.ConjugateBilinearSign
