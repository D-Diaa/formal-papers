/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.GeneralizedComplex.Linear
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Linear Dirac Structures

Pointwise (linear) theory of Dirac structures on a real vector space `V` (Courant 1990;
Courant--Weinstein 1988; Gualtieri 2011), built on `PaperLib.generalizedPairing` and
`PaperLib.linearBFieldGauge` from `PaperLib.Geometry.Complex.GeneralizedComplex.Linear`.

A real linear subspace `D ≤ V × Module.Dual ℝ V` is *linearly isotropic* (or *power-conserving*)
if `e f = 0` for every `(f, e) ∈ D`, equivalently if `generalizedPairing` vanishes identically on
`D × D` (`D ≤ LinearMap.BilinForm.orthogonal generalizedPairing D`). When `V` is
finite-dimensional, every linearly isotropic subspace satisfies
`Module.finrank ℝ D ≤ Module.finrank ℝ V`, and a *linear Dirac structure* is a linearly isotropic
subspace achieving equality `Module.finrank ℝ D = Module.finrank ℝ V`, equivalently a maximally
isotropic subspace `D = LinearMap.BilinForm.orthogonal generalizedPairing D`.

## Main definitions

* `PaperLib.DiracGeometry.IsLinearIsotropic`: linearly isotropic (power-conserving) subspaces of
  `V × Module.Dual ℝ V`.
* `PaperLib.DiracGeometry.IsLinearDiracStructure`: predicate for linearly isotropic subspaces of
  maximal dimension `Module.finrank ℝ V`.
* `PaperLib.DiracGeometry.LinearDiracStructure`: bundled linear Dirac structure with constructions
  `ofSubmodule`, `ofSkewDual`, `ofSkewPrimal`, `ofAltBilinForm`, `bFieldTransform`,
  `ofContinuousSkewDual`, and `ofContinuousSkewPrimal`.
* `PaperLib.DiracGeometry.strongDualEquivDual`: canonical linear equivalence between
  `StrongDual ℝ V` and `Module.Dual ℝ V` in finite dimension.
* Standard `EuclideanSpace ℝ (Fin 2)` examples: `PaperLib.DiracGeometry.stdSymplecticBilinFin2`,
  `PaperLib.DiracGeometry.stdSymplecticDiracFin2`, `PaperLib.DiracGeometry.stdSymplecticOpFin2`,
  `PaperLib.DiracGeometry.stdSymplecticContinuousDiracFin2`,
  `PaperLib.DiracGeometry.stdPoissonOpFin2`, `PaperLib.DiracGeometry.stdPoissonDiracFin2`.

## Main results

* `PaperLib.DiracGeometry.isLinearIsotropic_iff_generalizedPairing`,
  `PaperLib.DiracGeometry.isLinearIsotropic_iff_le_orthogonal`,
  `PaperLib.DiracGeometry.finrank_le_of_isLinearIsotropic`: polarization and dimension bound for
  linearly isotropic subspaces.
* `PaperLib.DiracGeometry.isLinearDiracStructure_iff_eq_orthogonal`,
  `PaperLib.DiracGeometry.LinearDiracStructure.eq_orthogonal`,
  `PaperLib.DiracGeometry.LinearDiracStructure.pairing_eq_zero`: maximal-isotropy characterization.
* `PaperLib.DiracGeometry.LinearDiracStructure.bFieldTransform_zero`,
  `PaperLib.DiracGeometry.LinearDiracStructure.bFieldTransform_bFieldTransform`,
  `PaperLib.DiracGeometry.LinearDiracStructure.bFieldTransform_ofAltBilinForm`: $B$-field gauge
  group action on linear Dirac structures.
* `PaperLib.DiracGeometry.not_isLinearDiracStructure_bot`,
  `PaperLib.DiracGeometry.not_isLinearDiracStructure_oneDimIsotropic`,
  `PaperLib.DiracGeometry.not_isLinearDiracStructure_nonIsotropic`: sharpness non-examples on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* T. J. Courant, *Dirac manifolds*, Trans. Amer. Math. Soc. 319 (1990), 631--661,
  doi:10.1090/s0002-9947-1990-0998124-1.
* T. J. Courant and A. Weinstein, *Beyond Poisson structures*, Actions hamiltoniennes de groupes.
  Troisième théorème de Lie (Lyon, 1986), Travaux en Cours 27, Hermann, Paris, 1988, 39--49.
* M. Gualtieri, *Generalized complex geometry*, Ann. of Math. (2) 174 (2011), 75--123,
  doi:10.4007/annals.2011.174.1.3.
-/

public section

namespace PaperLib.DiracGeometry

open TauCeti

section LinearDiracPredicate

/-- A real subspace `D ≤ V × Module.Dual ℝ V` is *linearly isotropic* (or *power-conserving*)
if `u.2 u.1 = 0` for every `u ∈ D`. -/
@[expose] def IsLinearIsotropic (V : Type*) [AddCommGroup V] [Module ℝ V]
    (D : Submodule ℝ (V × Module.Dual ℝ V)) : Prop :=
  ∀ u ∈ D, u.2 u.1 = 0

@[grind =] theorem isLinearIsotropic_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Submodule ℝ (V × Module.Dual ℝ V)) :
    IsLinearIsotropic V D ↔ ∀ u ∈ D, u.2 u.1 = 0 :=
  Iff.rfl

/-- A subspace `D ≤ V × Module.Dual ℝ V` is linearly isotropic if and only if `generalizedPairing`
vanishes identically on `D × D`. -/
theorem isLinearIsotropic_iff_generalizedPairing {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Submodule ℝ (V × Module.Dual ℝ V)) :
    IsLinearIsotropic V D ↔ ∀ u ∈ D, ∀ v ∈ D, generalizedPairing u v = 0 := by
  refine ⟨fun h u hu v hv ↦ ?_, fun h u hu ↦ ?_⟩
  · have huv := h (u + v) (D.add_mem hu hv)
    have huu := h u hu
    have hvv := h v hv
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add] at huv
    rw [generalizedPairing_apply]
    linarith
  · have huu := h u hu u hu
    rw [generalizedPairing_self] at huu
    linarith

/-- A subspace `D ≤ V × Module.Dual ℝ V` is linearly isotropic if and only if `D` is contained in
its orthogonal complement under `generalizedPairing`. -/
theorem isLinearIsotropic_iff_le_orthogonal {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Submodule ℝ (V × Module.Dual ℝ V)) :
    IsLinearIsotropic V D ↔ D ≤ LinearMap.BilinForm.orthogonal generalizedPairing D := by
  rw [isLinearIsotropic_iff_generalizedPairing]
  exact ⟨fun h u hu v hv ↦ h v hv u hu, fun h u hu v hv ↦ h hv u hu⟩

/-- Every linearly isotropic subspace of `V × Module.Dual ℝ V` has real dimension at most
`Module.finrank ℝ V`. -/
theorem finrank_le_of_isLinearIsotropic {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {D : Submodule ℝ (V × Module.Dual ℝ V)}
    (hD : IsLinearIsotropic V D) : Module.finrank ℝ D ≤ Module.finrank ℝ V := by
  have hle : D ≤ LinearMap.BilinForm.orthogonal generalizedPairing D :=
    (isLinearIsotropic_iff_le_orthogonal D).mp hD
  have hmono :
      Module.finrank ℝ D ≤
        Module.finrank ℝ (LinearMap.BilinForm.orthogonal generalizedPairing D) :=
    Submodule.finrank_mono hle
  have horth := LinearMap.BilinForm.finrank_orthogonal
    (nondegenerate_generalizedPairing (V := V)) D
  rw [Module.finrank_prod, Subspace.dual_finrank_eq (K := ℝ) (V := V)] at horth
  omega

/-- A real subspace `D ≤ V × Module.Dual ℝ V` of a finite-dimensional real vector space `V`
is a *linear Dirac structure* if it is linearly isotropic and has real dimension equal to
`Module.finrank ℝ V`. -/
@[expose] def IsLinearDiracStructure (V : Type*) [AddCommGroup V] [Module ℝ V]
    (D : Submodule ℝ (V × Module.Dual ℝ V)) : Prop :=
  IsLinearIsotropic V D ∧ Module.finrank ℝ D = Module.finrank ℝ V

@[grind =] theorem isLinearDiracStructure_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Submodule ℝ (V × Module.Dual ℝ V)) :
    IsLinearDiracStructure V D ↔
      IsLinearIsotropic V D ∧ Module.finrank ℝ D = Module.finrank ℝ V :=
  Iff.rfl

/-- In finite dimension, a subspace `D ≤ V × Module.Dual ℝ V` is a linear Dirac structure if and
only if it is maximally isotropic (`D = LinearMap.BilinForm.orthogonal generalizedPairing D`). -/
theorem isLinearDiracStructure_iff_eq_orthogonal {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : Submodule ℝ (V × Module.Dual ℝ V)) :
    IsLinearDiracStructure V D ↔ D = LinearMap.BilinForm.orthogonal generalizedPairing D := by
  have horth := LinearMap.BilinForm.finrank_orthogonal
    (nondegenerate_generalizedPairing (V := V)) D
  rw [Module.finrank_prod, Subspace.dual_finrank_eq (K := ℝ) (V := V)] at horth
  refine ⟨fun ⟨hiso, hfin⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have hle : D ≤ LinearMap.BilinForm.orthogonal generalizedPairing D :=
      (isLinearIsotropic_iff_le_orthogonal D).mp hiso
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  · have hiso : IsLinearIsotropic V D :=
      (isLinearIsotropic_iff_le_orthogonal D).mpr (le_of_eq heq)
    have hfin_orth :
        Module.finrank ℝ D =
          Module.finrank ℝ (LinearMap.BilinForm.orthogonal generalizedPairing D) :=
      congrArg (fun S : Submodule ℝ (V × Module.Dual ℝ V) ↦ Module.finrank ℝ S) heq
    exact ⟨hiso, by omega⟩

end LinearDiracPredicate

/-- A bundled linear Dirac structure on a finite-dimensional real vector space `V`, consisting of
a power-conserving subspace `D ≤ V × Module.Dual ℝ V` of dimension `Module.finrank ℝ V`. -/
structure LinearDiracStructure (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] where
  /-- The underlying real subspace of `V × Module.Dual ℝ V`. -/
  toSubmodule : Submodule ℝ (V × Module.Dual ℝ V)
  /-- Power conservation: `u.2 u.1 = 0` for every `u ∈ toSubmodule`. -/
  power_conserving : ∀ u ∈ toSubmodule, u.2 u.1 = 0
  /-- Dimension equality: `Module.finrank ℝ toSubmodule = Module.finrank ℝ V`. -/
  finrank_eq : Module.finrank ℝ toSubmodule = Module.finrank ℝ V

namespace LinearDiracStructure

section Basic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The underlying submodule determines a `LinearDiracStructure`. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule :
      LinearDiracStructure V → Submodule ℝ (V × Module.Dual ℝ V)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; subst h; rfl

/-- `SetLike` instance viewing a `LinearDiracStructure V` as a subset of `V × Module.Dual ℝ V`. -/
instance : SetLike (LinearDiracStructure V) (V × Module.Dual ℝ V) where
  coe D := D.toSubmodule
  coe_injective _ _ h := toSubmodule_injective (SetLike.coe_injective h)

@[simp] lemma mem_toSubmodule {D : LinearDiracStructure V} {u : V × Module.Dual ℝ V} :
    u ∈ D.toSubmodule ↔ u ∈ D := Iff.rfl

@[ext] theorem ext {D₁ D₂ : LinearDiracStructure V} (h : ∀ u, u ∈ D₁ ↔ u ∈ D₂) :
    D₁ = D₂ := SetLike.ext h

/-- The zero vector `(0, 0)` belongs to every linear Dirac structure. -/
@[simp] lemma zero_mem (D : LinearDiracStructure V) : (0 : V × Module.Dual ℝ V) ∈ D :=
  D.toSubmodule.zero_mem

/-- Every linear Dirac structure is closed under addition. -/
lemma add_mem {D : LinearDiracStructure V} {u v : V × Module.Dual ℝ V}
    (hu : u ∈ D) (hv : v ∈ D) : u + v ∈ D :=
  D.toSubmodule.add_mem hu hv

/-- Every linear Dirac structure is closed under real scalar multiplication. -/
lemma smul_mem (D : LinearDiracStructure V) (c : ℝ) {u : V × Module.Dual ℝ V}
    (hu : u ∈ D) : c • u ∈ D :=
  D.toSubmodule.smul_mem c hu

/-- The underlying submodule of a `LinearDiracStructure` is linearly isotropic. -/
theorem isLinearIsotropic (D : LinearDiracStructure V) : IsLinearIsotropic V D.toSubmodule :=
  D.power_conserving

/-- The underlying submodule of a `LinearDiracStructure` satisfies `IsLinearDiracStructure`. -/
theorem isLinearDiracStructure (D : LinearDiracStructure V) :
    IsLinearDiracStructure V D.toSubmodule :=
  ⟨D.power_conserving, D.finrank_eq⟩

/-- A linear Dirac structure equals its orthogonal complement under `generalizedPairing`. -/
theorem eq_orthogonal (D : LinearDiracStructure V) :
    D.toSubmodule = LinearMap.BilinForm.orthogonal generalizedPairing D.toSubmodule :=
  (isLinearDiracStructure_iff_eq_orthogonal D.toSubmodule).mp D.isLinearDiracStructure

/-- Any two elements of a linear Dirac structure pair to zero under `generalizedPairing`. -/
theorem pairing_eq_zero (D : LinearDiracStructure V) {u v : V × Module.Dual ℝ V}
    (hu : u ∈ D) (hv : v ∈ D) : generalizedPairing u v = 0 :=
  (isLinearIsotropic_iff_generalizedPairing D.toSubmodule).mp D.isLinearIsotropic u hu v hv

/-- Construct a `LinearDiracStructure V` from a subspace satisfying `IsLinearDiracStructure V`. -/
@[expose] def ofSubmodule {D : Submodule ℝ (V × Module.Dual ℝ V)}
    (hD : IsLinearDiracStructure V D) : LinearDiracStructure V where
  toSubmodule := D
  power_conserving := hD.1
  finrank_eq := hD.2

@[simp] lemma mem_ofSubmodule_iff {D : Submodule ℝ (V × Module.Dual ℝ V)}
    (hD : IsLinearDiracStructure V D) (u : V × Module.Dual ℝ V) :
    u ∈ ofSubmodule hD ↔ u ∈ D := Iff.rfl

end Basic

section Constructions

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The flow-to-effort graph linear Dirac structure `{(f, e) | e = L f}` associated with a
skew-symmetric linear map `L : V →ₗ[ℝ] Module.Dual ℝ V` (`∀ x y, L x y = -L y x`). -/
@[expose] def ofSkewDual (L : V →ₗ[ℝ] Module.Dual ℝ V) (hL : ∀ x y, L x y = -L y x) :
    LinearDiracStructure V :=
  let S : Submodule ℝ (V × Module.Dual ℝ V) :=
    { carrier := {u | u.2 = L u.1}
      add_mem' := fun {u v} hu hv ↦ by
        simp only [Set.mem_ofPred_eq] at hu hv ⊢
        simp [hu, hv]
      zero_mem' := by simp
      smul_mem' := fun c {u} hu ↦ by
        simp only [Set.mem_ofPred_eq] at hu ⊢
        simp [hu] }
  let e : V ≃ₗ[ℝ] S :=
    { toFun := fun f ↦ ⟨(f, L f), rfl⟩
      map_add' := fun x y ↦ Subtype.ext (Prod.ext rfl (by simp))
      map_smul' := fun c x ↦ Subtype.ext (Prod.ext rfl (by simp))
      invFun := fun u ↦ u.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ Subtype.ext (Prod.ext rfl u.2.symm) }
  { toSubmodule := S
    power_conserving := fun u hu ↦ by
      change u.2 = L u.1 at hu
      rw [hu]
      have hself := hL u.1 u.1
      linarith
    finrank_eq := e.finrank_eq.symm }

@[simp] lemma mem_ofSkewDual_iff (L : V →ₗ[ℝ] Module.Dual ℝ V)
    (hL : ∀ x y, L x y = -L y x) (u : V × Module.Dual ℝ V) :
    u ∈ ofSkewDual L hL ↔ u.2 = L u.1 := Iff.rfl

/-- The effort-to-flow graph linear Dirac structure `{(f, e) | f = K e}` associated with a
skew-symmetric linear map `K : Module.Dual ℝ V →ₗ[ℝ] V`
(`∀ α β : Module.Dual ℝ V, α (K β) = -β (K α)`). -/
@[expose] def ofSkewPrimal (K : Module.Dual ℝ V →ₗ[ℝ] V)
    (hK : ∀ α β : Module.Dual ℝ V, α (K β) = -β (K α)) : LinearDiracStructure V :=
  let S : Submodule ℝ (V × Module.Dual ℝ V) :=
    { carrier := {u | u.1 = K u.2}
      add_mem' := fun {u v} hu hv ↦ by
        simp only [Set.mem_ofPred_eq] at hu hv ⊢
        simp [hu, hv]
      zero_mem' := by simp
      smul_mem' := fun c {u} hu ↦ by
        simp only [Set.mem_ofPred_eq] at hu ⊢
        simp [hu] }
  let e : Module.Dual ℝ V ≃ₗ[ℝ] S :=
    { toFun := fun α ↦ ⟨(K α, α), rfl⟩
      map_add' := fun α β ↦ Subtype.ext (Prod.ext (by simp) rfl)
      map_smul' := fun c α ↦ Subtype.ext (Prod.ext (by simp) rfl)
      invFun := fun u ↦ u.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ Subtype.ext (Prod.ext u.2.symm rfl) }
  { toSubmodule := S
    power_conserving := fun u hu ↦ by
      change u.1 = K u.2 at hu
      rw [hu]
      have hself := hK u.2 u.2
      linarith
    finrank_eq := e.finrank_eq.symm.trans (Subspace.dual_finrank_eq (K := ℝ) (V := V)) }

@[simp] lemma mem_ofSkewPrimal_iff (K : Module.Dual ℝ V →ₗ[ℝ] V)
    (hK : ∀ α β : Module.Dual ℝ V, α (K β) = -β (K α)) (u : V × Module.Dual ℝ V) :
    u ∈ ofSkewPrimal K hK ↔ u.1 = K u.2 := Iff.rfl

/-- The presymplectic graph linear Dirac structure `{(f, ω f) | f ∈ V}` induced by an
alternating bilinear form `ω : LinearMap.BilinForm ℝ V`. -/
@[expose] def ofAltBilinForm (ω : LinearMap.BilinForm ℝ V) (hω : ω.IsAlt) :
    LinearDiracStructure V :=
  ofSkewDual ω fun x y ↦ (hω.neg_eq y x).symm

@[simp] lemma mem_ofAltBilinForm_iff (ω : LinearMap.BilinForm ℝ V) (hω : ω.IsAlt)
    (u : V × Module.Dual ℝ V) :
    u ∈ ofAltBilinForm ω hω ↔ u.2 = ω u.1 := Iff.rfl

/-- The $B$-field gauge transform `e^B(D) = {(f, e + B(f, ·)) | (f, e) ∈ D}` of a linear
Dirac structure `D` by an alternating bilinear form `B`. -/
@[expose] def bFieldTransform (D : LinearDiracStructure V) (B : LinearMap.BilinForm ℝ V)
    (hB : B.IsAlt) : LinearDiracStructure V where
  toSubmodule := D.toSubmodule.map (linearBFieldGauge B)
  power_conserving w hw := by
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    simp only [linearBFieldGauge_apply, LinearMap.add_apply, D.power_conserving u hu,
      hB u.1, add_zero]
  finrank_eq := by
    change Module.finrank ℝ (D.toSubmodule.map (linearBFieldGaugeEquiv B).toLinearMap) =
      Module.finrank ℝ V
    rw [(linearBFieldGaugeEquiv B).finrank_map_eq D.toSubmodule, D.finrank_eq]

lemma bFieldTransform_toSubmodule (D : LinearDiracStructure V) (B : LinearMap.BilinForm ℝ V)
    (hB : B.IsAlt) :
    (D.bFieldTransform B hB).toSubmodule = D.toSubmodule.map (linearBFieldGauge B) := rfl

@[simp] lemma mem_bFieldTransform_iff (D : LinearDiracStructure V)
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsAlt) (u : V × Module.Dual ℝ V) :
    u ∈ D.bFieldTransform B hB ↔ linearBFieldGauge (-B) u ∈ D := by
  rw [← mem_toSubmodule, bFieldTransform_toSubmodule, Submodule.mem_map]
  refine ⟨?_, fun h ↦ ⟨linearBFieldGauge (-B) u, h, by simp⟩⟩
  rintro ⟨v, hv, rfl⟩
  have hinv : linearBFieldGauge (-B) (linearBFieldGauge B v) = v := by
    ext x <;> simp
  rwa [hinv]

@[simp] lemma bFieldTransform_zero (D : LinearDiracStructure V) :
    D.bFieldTransform 0 LinearMap.BilinForm.isAlt_zero = D :=
  ext fun u ↦ by simp

/-- Composition of consecutive alternating $B$-field gauge transforms on a linear Dirac
structure. -/
theorem bFieldTransform_bFieldTransform (D : LinearDiracStructure V)
    (B₁ B₂ : LinearMap.BilinForm ℝ V) (hB₁ : B₁.IsAlt) (hB₂ : B₂.IsAlt) :
    (D.bFieldTransform B₂ hB₂).bFieldTransform B₁ hB₁ =
      D.bFieldTransform (B₁ + B₂) fun x ↦ by simp [hB₁ x, hB₂ x] := by
  have hB : (B₁ + B₂).IsAlt := fun x ↦ by simp [hB₁ x, hB₂ x]
  ext u
  rw [mem_bFieldTransform_iff, mem_bFieldTransform_iff]
  have h : linearBFieldGauge (-B₂) (linearBFieldGauge (-B₁) u) =
      linearBFieldGauge (-(B₁ + B₂)) u := by
    ext x <;> simp [add_assoc, add_comm]
  rw [h, ← mem_bFieldTransform_iff D (B₁ + B₂) hB]

/-- The $B$-field gauge transform of the presymplectic graph `ofAltBilinForm ω hω` is the
presymplectic graph `ofAltBilinForm (ω + B)`. -/
theorem bFieldTransform_ofAltBilinForm (ω B : LinearMap.BilinForm ℝ V)
    (hω : ω.IsAlt) (hB : B.IsAlt) :
    (ofAltBilinForm ω hω).bFieldTransform B hB =
      ofAltBilinForm (ω + B) fun x ↦ by simp [hω x, hB x] := by
  ext u
  simp only [mem_bFieldTransform_iff, mem_ofAltBilinForm_iff, linearBFieldGauge_apply,
    LinearMap.neg_apply]
  exact add_neg_eq_iff_eq_add

end Constructions

end LinearDiracStructure

section NormedDualBridge

/-- In finite dimension, the strong dual `StrongDual ℝ V` is canonically linearly equivalent to
the algebraic dual `Module.Dual ℝ V`. -/
@[expose] noncomputable def strongDualEquivDual (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    StrongDual ℝ V ≃ₗ[ℝ] Module.Dual ℝ V where
  toFun := ContinuousLinearMap.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := LinearMap.toContinuousLinearMap
  left_inv _ := ContinuousLinearMap.ext fun _ ↦ rfl
  right_inv _ := LinearMap.ext fun _ ↦ rfl

@[simp] lemma strongDualEquivDual_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (α : StrongDual ℝ V) :
    strongDualEquivDual V α = α.toLinearMap := rfl

@[simp] lemma strongDualEquivDual_symm_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (α : Module.Dual ℝ V) :
    (strongDualEquivDual V).symm α = α.toContinuousLinearMap := rfl

namespace LinearDiracStructure

/-- The linear Dirac structure induced by a skew-symmetric continuous linear map
`L : V →L[ℝ] StrongDual ℝ V` on a finite-dimensional real normed space `V`. -/
@[expose] noncomputable def ofContinuousSkewDual {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (L : V →L[ℝ] StrongDual ℝ V)
    (hL : ∀ x y, L x y = -L y x) : LinearDiracStructure V :=
  ofSkewDual ((strongDualEquivDual V).toLinearMap.comp L.toLinearMap) fun x y ↦ hL x y

@[simp] lemma mem_ofContinuousSkewDual_iff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (L : V →L[ℝ] StrongDual ℝ V)
    (hL : ∀ x y, L x y = -L y x) (f : V) (e : StrongDual ℝ V) :
    (f, e.toLinearMap) ∈ ofContinuousSkewDual L hL ↔ e = L f := by
  have h : (f, e.toLinearMap) ∈ ofContinuousSkewDual L hL ↔
      e.toLinearMap = (L f).toLinearMap := Iff.rfl
  rw [h]
  exact ⟨fun he ↦ ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun he x,
    fun he ↦ he ▸ rfl⟩

/-- The linear Dirac structure induced by a skew-symmetric continuous linear map
`K : StrongDual ℝ V →L[ℝ] V` on a finite-dimensional real normed space `V`. -/
@[expose] noncomputable def ofContinuousSkewPrimal {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (K : StrongDual ℝ V →L[ℝ] V)
    (hK : ∀ α β : StrongDual ℝ V, α (K β) = -β (K α)) : LinearDiracStructure V :=
  ofSkewPrimal (K.toLinearMap.comp (strongDualEquivDual V).symm.toLinearMap) fun α β ↦
    by simpa using hK α.toContinuousLinearMap β.toContinuousLinearMap

@[simp] lemma mem_ofContinuousSkewPrimal_iff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (K : StrongDual ℝ V →L[ℝ] V)
    (hK : ∀ α β : StrongDual ℝ V, α (K β) = -β (K α)) (f : V) (e : StrongDual ℝ V) :
    (f, e.toLinearMap) ∈ ofContinuousSkewPrimal K hK ↔ f = K e := by
  have h : (f, e.toLinearMap) ∈ ofContinuousSkewPrimal K hK ↔
      f = K e.toLinearMap.toContinuousLinearMap := Iff.rfl
  have he : e.toLinearMap.toContinuousLinearMap = e := ContinuousLinearMap.ext fun _ ↦ rfl
  rw [h, he]

end LinearDiracStructure

end NormedDualBridge

section Witnesses

/-- The standard symplectic bilinear form `ω₀(x, y) = x 0 * y 1 - x 1 * y 0` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def stdSymplecticBilinFin2 : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.mk₂ ℝ (fun x y : EuclideanSpace ℝ (Fin 2) ↦ x 0 * y 1 - x 1 * y 0)
    (fun x y z ↦ by simp only [PiLp.add_apply]; ring)
    (fun r x y ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    (fun x y z ↦ by simp only [PiLp.add_apply]; ring)
    (fun r x y ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)

@[simp] lemma stdSymplecticBilinFin2_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    stdSymplecticBilinFin2 x y = x 0 * y 1 - x 1 * y 0 := rfl

/-- `stdSymplecticBilinFin2` is alternating. -/
theorem isAlt_stdSymplecticBilinFin2 : stdSymplecticBilinFin2.IsAlt := by
  intro x
  simp only [stdSymplecticBilinFin2_apply]
  ring

/-- `stdSymplecticBilinFin2` is nondegenerate on `EuclideanSpace ℝ (Fin 2)`. -/
theorem nondegenerate_stdSymplecticBilinFin2 : stdSymplecticBilinFin2.Nondegenerate := by
  refine (LinearMap.IsAlt.isRefl isAlt_stdSymplecticBilinFin2).nondegenerate_iff_separatingLeft.mpr
    fun x hx ↦ ?_
  have h0 : x.ofLp 1 = 0 := by simpa using hx !₂[(1 : ℝ), 0]
  have h1 : x.ofLp 0 = 0 := by simpa using hx !₂[0, (1 : ℝ)]
  refine PiLp.ext fun i ↦ ?_
  rcases i with ⟨_ | _ | _, hi⟩
  · simpa using h1
  · simpa using h0
  · omega

/-- The standard symplectic linear Dirac structure on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def stdSymplecticDiracFin2 : LinearDiracStructure (EuclideanSpace ℝ (Fin 2)) :=
  LinearDiracStructure.ofAltBilinForm stdSymplecticBilinFin2 isAlt_stdSymplecticBilinFin2

@[simp] lemma mem_stdSymplecticDiracFin2_iff
    (u : EuclideanSpace ℝ (Fin 2) × Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) :
    u ∈ stdSymplecticDiracFin2 ↔ u.2 = stdSymplecticBilinFin2 u.1 := Iff.rfl

/-- The underlying subspace of `stdSymplecticDiracFin2` satisfies `IsLinearDiracStructure`
and has real dimension `2`. -/
theorem isLinearDiracStructure_stdSymplecticDiracFin2 :
    IsLinearDiracStructure (EuclideanSpace ℝ (Fin 2)) stdSymplecticDiracFin2.toSubmodule ∧
      Module.finrank ℝ stdSymplecticDiracFin2.toSubmodule = 2 :=
  ⟨stdSymplecticDiracFin2.isLinearDiracStructure,
    stdSymplecticDiracFin2.finrank_eq.trans (by simp)⟩

/-- The standard symplectic continuous operator `EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ
(EuclideanSpace ℝ (Fin 2))`. -/
@[expose] noncomputable def stdSymplecticOpFin2 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (stdSymplecticBilinFin2 x).toContinuousLinearMap
      map_add' := fun x y ↦ ContinuousLinearMap.ext fun z ↦ by simp
      map_smul' := fun c x ↦ ContinuousLinearMap.ext fun z ↦ by simp }

@[simp] lemma stdSymplecticOpFin2_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    stdSymplecticOpFin2 x y = stdSymplecticBilinFin2 x y := rfl

/-- The standard symplectic continuous-operator Dirac structure on `EuclideanSpace ℝ (Fin 2)`,
constructed via `LinearDiracStructure.ofContinuousSkewDual`. -/
@[expose] noncomputable def stdSymplecticContinuousDiracFin2 :
    LinearDiracStructure (EuclideanSpace ℝ (Fin 2)) :=
  LinearDiracStructure.ofContinuousSkewDual stdSymplecticOpFin2 fun x y ↦
    (isAlt_stdSymplecticBilinFin2.neg_eq y x).symm

/-- The standard Poisson continuous operator `StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ]
EuclideanSpace ℝ (Fin 2)` sending `α ↦ (-α e₁, α e₀)`. -/
@[expose] noncomputable def stdPoissonOpFin2 :
    StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun α ↦ !₂[-α !₂[0, 1], α !₂[1, 0]]
      map_add' := fun α β ↦ PiLp.ext fun i ↦ by
        rcases i with ⟨_ | _ | _, hi⟩
        · simp [add_comm]
        · simp
        · omega
      map_smul' := fun c α ↦ PiLp.ext fun i ↦ by
        rcases i with ⟨_ | _ | _, hi⟩
        · simp [smul_eq_mul]
        · simp [smul_eq_mul]
        · omega }

@[simp] lemma stdPoissonOpFin2_apply (α : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :
    stdPoissonOpFin2 α = !₂[-α !₂[0, 1], α !₂[1, 0]] := rfl

private lemma euclideanFin2_decomp (y : EuclideanSpace ℝ (Fin 2)) :
    y = y 0 • !₂[(1 : ℝ), 0] + y 1 • !₂[0, (1 : ℝ)] :=
  PiLp.ext fun i ↦ by
    rcases i with ⟨_ | _ | _, hi⟩
    · simp
    · simp
    · omega

private lemma strongDual_euclideanFin2_apply (α : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
    (y : EuclideanSpace ℝ (Fin 2)) :
    α y = y 0 * α !₂[(1 : ℝ), 0] + y 1 * α !₂[0, (1 : ℝ)] := by
  conv_lhs => rw [euclideanFin2_decomp y]
  simp [map_add, map_smul, smul_eq_mul]

/-- The standard Poisson linear Dirac structure on `EuclideanSpace ℝ (Fin 2)`, constructed via
`LinearDiracStructure.ofContinuousSkewPrimal`. -/
@[expose] noncomputable def stdPoissonDiracFin2 :
    LinearDiracStructure (EuclideanSpace ℝ (Fin 2)) :=
  LinearDiracStructure.ofContinuousSkewPrimal stdPoissonOpFin2 fun α β ↦ by
    rw [strongDual_euclideanFin2_apply α (stdPoissonOpFin2 β),
      strongDual_euclideanFin2_apply β (stdPoissonOpFin2 α)]
    simp only [stdPoissonOpFin2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- The trivial zero subspace `⊥` of `EuclideanSpace ℝ (Fin 2) × Module.Dual ℝ _` is linearly
isotropic, yet fails `IsLinearDiracStructure` because its dimension is `0 ≠ 2`. -/
theorem not_isLinearDiracStructure_bot :
    IsLinearIsotropic (EuclideanSpace ℝ (Fin 2)) ⊥ ∧
      ¬ IsLinearDiracStructure (EuclideanSpace ℝ (Fin 2)) ⊥ := by
  refine ⟨fun u hu ↦ ?_, fun ⟨_, hfin⟩ ↦ ?_⟩
  · rw [Submodule.mem_bot] at hu
    simp [hu]
  · simp at hfin

/-- A 1-dimensional isotropic subspace of `EuclideanSpace ℝ (Fin 2) × Module.Dual ℝ _`,
demonstrating that `IsLinearIsotropic` is strictly weaker than `IsLinearDiracStructure`. -/
@[expose] def oneDimIsotropicSubspaceFin2 :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) × Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) :=
  Submodule.span ℝ {(!₂[(1 : ℝ), 0], (0 : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))))}

/-- `oneDimIsotropicSubspaceFin2` is linearly isotropic, has dimension `1`, and fails
`IsLinearDiracStructure`. -/
theorem not_isLinearDiracStructure_oneDimIsotropic :
    IsLinearIsotropic (EuclideanSpace ℝ (Fin 2)) oneDimIsotropicSubspaceFin2 ∧
      Module.finrank ℝ oneDimIsotropicSubspaceFin2 = 1 ∧
      ¬ IsLinearDiracStructure (EuclideanSpace ℝ (Fin 2)) oneDimIsotropicSubspaceFin2 := by
  have hiso : IsLinearIsotropic (EuclideanSpace ℝ (Fin 2)) oneDimIsotropicSubspaceFin2 := by
    intro u hu
    rw [oneDimIsotropicSubspaceFin2, Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    simp
  have hne : (!₂[(1 : ℝ), 0], (0 : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)))) ≠ 0 := by
    intro h
    have h0 := congrArg (fun p ↦ p.1 0) h
    simp at h0
  have hfin : Module.finrank ℝ oneDimIsotropicSubspaceFin2 = 1 :=
    finrank_span_singleton hne
  refine ⟨hiso, hfin, fun ⟨_, hdim⟩ ↦ ?_⟩
  simp only [finrank_euclideanSpace_fin] at hdim
  omega

/-- First coordinate linear functional `x ↦ x 0` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def coordEvalZeroFin2 : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun x := x 0
  map_add' x y := by simp
  map_smul' c x := by simp

/-- A 1-dimensional subspace spanned by `(!₂[1, 0], coordEvalZeroFin2)`, where the power pairing
evaluates to `1 ≠ 0`. -/
@[expose] def nonIsotropicSubspaceFin2 :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) × Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) :=
  Submodule.span ℝ {(!₂[(1 : ℝ), 0], coordEvalZeroFin2)}

/-- `nonIsotropicSubspaceFin2` fails both `IsLinearIsotropic` and `IsLinearDiracStructure`. -/
theorem not_isLinearDiracStructure_nonIsotropic :
    ¬ IsLinearIsotropic (EuclideanSpace ℝ (Fin 2)) nonIsotropicSubspaceFin2 ∧
      ¬ IsLinearDiracStructure (EuclideanSpace ℝ (Fin 2)) nonIsotropicSubspaceFin2 := by
  have hnot : ¬ IsLinearIsotropic (EuclideanSpace ℝ (Fin 2)) nonIsotropicSubspaceFin2 := by
    intro hiso
    have hmem : (!₂[(1 : ℝ), 0], coordEvalZeroFin2) ∈ nonIsotropicSubspaceFin2 :=
      Submodule.subset_span (Set.mem_singleton _)
    have hzero := hiso _ hmem
    simp [coordEvalZeroFin2] at hzero
  exact ⟨hnot, fun hdir ↦ hnot hdir.1⟩

end Witnesses

end PaperLib.DiracGeometry
