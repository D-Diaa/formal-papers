/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Selmer.Duality
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Perfect

import PaperLib.NumberTheory.GaloisCohomology.LocalField
import PaperLib.NumberTheory.Selmer.EulerCharacteristic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.Algebra.Module.ZMod.Extend
import TauCeti.Algebra.Module.ZMod.Injective
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.RootsOfUnity
import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Graded.Comm

/-!
# Local Tate Orthogonal Selmer Conditions, Poitou–Tate Reciprocity, and Singular Annihilation

Under standard Lean axioms alone, this module develops the local-orthogonal and global-reciprocity
duality theory of Milne (*Arithmetic Duality Theorems*, 2nd ed., 2006, Ch. I) and Rubin (*Euler
Systems*, 2000, §§1.4, 1.7, 2.2) on top of `PaperLib.NumberTheory.Selmer.Duality` and
`TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Perfect`.

## Main declarations

* `Iwasawa.IsAlternatingLocalPairing`, `Iwasawa.IsSkewSymmetricLocalPairing`,
  `Iwasawa.symplecticLocalPairing`, `Iwasawa.singularResidueMap`, `Iwasawa.singularLocalPairing`,
  `Iwasawa.semiLocalSingularPairing`, `Iwasawa.dualSelmerStructure_replace`.
* `Iwasawa.localTateBilinPairing`, `Iwasawa.selfTateBilinPairing`,
  `Iwasawa.double_orthogonal_and_natCard_of_perfect_zmod`,
  `Iwasawa.separating_and_bijective_localTateBilinPairing`,
  `Iwasawa.orthogonalBilin_localTateBilinPairing`, `Iwasawa.selfTateBilinPairing_swap`.
* `Iwasawa.poitouTateCokerPairing`, `Iwasawa.sum_localPairing_eq_zero_of_orthogonal_outside`,
  `Iwasawa.greenbergWiles_natCard_relax_zmod`, `Iwasawa.greenbergWiles_natCard_comparison_zmod`,
  `Iwasawa.greenbergWiles_finrank_relax`, `Iwasawa.SpansSingularQuotientAt`,
  `Iwasawa.locDual_eq_zero_of_kolyvagin_chain`,
  `Iwasawa.selmerModule_dual_eq_bot_of_chebotarev_spanning`,
  `Iwasawa.single_place_nonorthogonal_counterexample`,
  `Iwasawa.joint_poitouTate_greenbergWiles_chebotarev_zmod`.
-/

public section

open CategoryTheory NumberTheory

namespace PaperLib.Iwasawa

/-! ### 1. Alternating Local Pairings, Singular Quotients, and Replacement Duality -/

section AlternatingSemiring
variable {R V D : Type*} [CommSemiring R] [AddCommMonoid D] [Module R D]
  {Hloc : V → Type*} [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]

/-- A family of local $R$-bilinear self-pairings $B_v$ is alternating if $B_v(x, x) = 0$. -/
def IsAlternatingLocalPairing (B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D) : Prop :=
  ∀ (v : V) (x : Hloc v), B v x x = 0

/-- Definitional unfolding of `Iwasawa.IsAlternatingLocalPairing`. -/
theorem isAlternatingLocalPairing_def (B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D) :
    IsAlternatingLocalPairing B ↔ ∀ (v : V) (x : Hloc v), B v x x = 0 := by rfl

/-- Pointwise characterization of `IsAlternatingLocalPairing`. -/
@[grind =]
theorem isAlternatingLocalPairing_iff {B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D} :
    IsAlternatingLocalPairing B ↔ ∀ (v : V) (x : Hloc v), B v x x = 0 := by rfl

/-- Cyclic local conditions $v \mapsto R \cdot z_v$ are self-orthogonal under alternating $B$. -/
theorem isSelfOrthogonal_span_singleton_of_isAlternating {B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D}
    (halt : IsAlternatingLocalPairing B) (z : ∀ v : V, Hloc v) :
    (⟨fun v ↦ R ∙ z v⟩ : LinearSelmerStructure R Hloc).IsSelfOrthogonal B := by
  refine LinearSelmerStructure.isSelfOrthogonal_iff.mpr fun v x hx y hy ↦ ?_
  rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
  rw [map_smul, LinearMap.map_smul₂, halt v (z v), smul_zero, smul_zero]
end AlternatingSemiring

section SkewCommRing
variable {R V D : Type*} [CommRing R] [AddCommGroup D] [Module R D]
  {Hloc : V → Type*} [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]

/-- Local $R$-bilinear self-pairings $B_v$ are skew-symmetric if $B_v(y, x) = -B_v(x, y)$. -/
def IsSkewSymmetricLocalPairing (B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D) : Prop :=
  ∀ (v : V) (x y : Hloc v), B v y x = -B v x y

/-- Definitional unfolding of `Iwasawa.IsSkewSymmetricLocalPairing`. -/
theorem isSkewSymmetricLocalPairing_def (B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D) :
    IsSkewSymmetricLocalPairing B ↔ ∀ (v : V) (x y : Hloc v), B v y x = -B v x y := by rfl

/-- Pointwise characterization of `IsSkewSymmetricLocalPairing`. -/
@[grind =]
theorem isSkewSymmetricLocalPairing_iff {B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D} :
    IsSkewSymmetricLocalPairing B ↔ ∀ (v : V) (x y : Hloc v), B v y x = -B v x y := by rfl

/-- Every alternating local bilinear pairing family is skew-symmetric. -/
theorem isSkewSymmetricLocalPairing_of_isAlternating {B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D}
    (halt : IsAlternatingLocalPairing B) : IsSkewSymmetricLocalPairing B := fun v x y ↦ by
  have hsum : B v (x + y) (x + y) = 0 := halt v (x + y)
  rw [map_add, LinearMap.map_add₂, LinearMap.map_add₂, halt v x, halt v y, zero_add, add_zero]
    at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- When $2 \in R^\times$, every skew-symmetric local bilinear pairing family is alternating. -/
theorem isAlternatingLocalPairing_of_isSkewSymmetric_of_isUnit_two
    {B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D} (hskew : IsSkewSymmetricLocalPairing B)
    (h2 : IsUnit (2 : R)) : IsAlternatingLocalPairing B := fun v x ↦ by
  obtain ⟨u, hu⟩ := h2
  have htwo : (u : R) • B v x x = 0 := by
    rw [hu, two_smul]
    exact add_eq_zero_iff_eq_neg.mpr (hskew v x x)
  have hinv := congrArg ((↑u⁻¹ : R) • ·) htwo
  rwa [smul_smul, Units.inv_mul, one_smul, smul_zero] at hinv

/-- Antisymmetrizing $v \mapsto B_v - B_v^{\mathrm{flip}}$ yields an alternating family. -/
theorem isAlternatingLocalPairing_sub_flip (B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D) :
    IsAlternatingLocalPairing (fun v ↦ B v - (B v).flip) := fun _ _ ↦ by simp

/-- Antisymmetrizing $v \mapsto B_v - B_v^{\mathrm{flip}}$ yields a skew-symmetric family. -/
theorem isSkewSymmetricLocalPairing_sub_flip (B : ∀ v : V, Hloc v →ₗ[R] Hloc v →ₗ[R] D) :
    IsSkewSymmetricLocalPairing (fun v ↦ B v - (B v).flip) :=
  isSkewSymmetricLocalPairing_of_isAlternating (isAlternatingLocalPairing_sub_flip B)
end SkewCommRing

section Symplectic
variable {R V : Type*} [CommRing R]

/-- The $\varepsilon$-weighted $2 \times 2$ hyperbolic symplectic pairing on $R \times R$. -/
def symplecticLocalPairing (ε : V → R) (v : V) : (R × R) →ₗ[R] (R × R) →ₗ[R] R :=
  ε v • (((LinearMap.lsmul R R).comp (LinearMap.fst R R R)).compl₂ (LinearMap.snd R R R) -
    ((LinearMap.lsmul R R).comp (LinearMap.snd R R R)).compl₂ (LinearMap.fst R R R))

/-- Definitional equation for `Iwasawa.symplecticLocalPairing`. -/
theorem symplecticLocalPairing_def (ε : V → R) (v : V) :
    symplecticLocalPairing ε v =
      ε v • (((LinearMap.lsmul R R).comp (LinearMap.fst R R R)).compl₂ (LinearMap.snd R R R) -
        ((LinearMap.lsmul R R).comp (LinearMap.snd R R R)).compl₂ (LinearMap.fst R R R)) := by rfl

@[simp, grind =]
theorem symplecticLocalPairing_apply (ε : V → R) (v : V) (x y : R × R) :
    symplecticLocalPairing ε v x y = ε v * (x.1 * y.2 - x.2 * y.1) := by
  simp [symplecticLocalPairing, smul_eq_mul]

/-- For any weight $\varepsilon : V \to R$, `symplecticLocalPairing ε` is alternating. -/
theorem isAlternatingLocalPairing_symplecticLocalPairing (ε : V → R) :
    IsAlternatingLocalPairing (symplecticLocalPairing ε) := fun _ _ ↦ by simp [mul_comm]

/-- For any weight $\varepsilon : V \to R$, `symplecticLocalPairing ε` is skew-symmetric. -/
theorem isSkewSymmetricLocalPairing_symplecticLocalPairing (ε : V → R) :
    IsSkewSymmetricLocalPairing (symplecticLocalPairing ε) :=
  isSkewSymmetricLocalPairing_of_isAlternating (isAlternatingLocalPairing_symplecticLocalPairing ε)

/-- When $\varepsilon(v) \in R^\times$, `symplecticLocalPairing ε v` is left-separating. -/
theorem separatingLeft_symplecticLocalPairing {ε : V → R} {v : V} (hε : IsUnit (ε v)) :
    (symplecticLocalPairing ε v).SeparatingLeft := by
  rintro ⟨x₁, x₂⟩ hx
  obtain ⟨u, hu⟩ := hε
  have h01 := hx (0, 1)
  have h10 := hx (1, 0)
  simp only [symplecticLocalPairing_apply, mul_one, mul_zero, sub_zero, zero_sub, mul_neg,
    neg_eq_zero, ← hu] at h01 h10
  exact Prod.ext (by simpa [← mul_assoc] using congrArg ((↑u⁻¹ : R) * ·) h01)
    (by simpa [← mul_assoc] using congrArg ((↑u⁻¹ : R) * ·) h10)

/-- When $\varepsilon(v) \in R^\times$, `symplecticLocalPairing ε v` is right-separating. -/
theorem separatingRight_symplecticLocalPairing {ε : V → R} {v : V} (hε : IsUnit (ε v)) :
    (symplecticLocalPairing ε v).SeparatingRight := by
  rintro ⟨y₁, y₂⟩ hy
  obtain ⟨u, hu⟩ := hε
  have h01 := hy (0, 1)
  have h10 := hy (1, 0)
  simp only [symplecticLocalPairing_apply, one_mul, zero_mul, sub_zero, zero_sub, mul_neg,
    neg_eq_zero, ← hu] at h01 h10
  exact Prod.ext (by simpa [← mul_assoc] using congrArg ((↑u⁻¹ : R) * ·) h01)
    (by simpa [← mul_assoc] using congrArg ((↑u⁻¹ : R) * ·) h10)
end Symplectic

/-- Over a field $K$, $1$-dimensional local conditions in $2$-dimensional alternating
right-separating spaces are Lagrangian ($\mathcal{F} = \mathcal{F}^*$). -/
theorem isLagrangian_of_finrank_two_of_isAlternating
    {K V D : Type*} [Field K] [AddCommGroup D] [Module K D]
    {Hloc : V → Type*} [∀ v, AddCommGroup (Hloc v)] [∀ v, Module K (Hloc v)]
    {B : ∀ v : V, Hloc v →ₗ[K] Hloc v →ₗ[K] D}
    (halt : IsAlternatingLocalPairing B) (hsep : ∀ v : V, (B v).SeparatingRight)
    (hdim2 : ∀ v : V, Module.finrank K (Hloc v) = 2) {F : LinearSelmerStructure K Hloc}
    (hdim1 : ∀ v : V, Module.finrank K (F.localCond v) = 1) : F.IsLagrangian B := by
  have hskew := isSkewSymmetricLocalPairing_of_isAlternating halt
  refine LinearSelmerStructure.isLagrangian_iff.mpr (LinearSelmerStructure.ext (funext fun v ↦ ?_))
  have hv2 := hdim2 v
  have hv1 := hdim1 v
  have : Module.Finite K (Hloc v) := Module.finite_of_finrank_pos (by omega)
  have hpos1 : 0 < Module.finrank K (F.localCond v) := by omega
  have : Nontrivial (F.localCond v) := Module.nontrivial_of_finrank_pos hpos1
  obtain ⟨⟨z, hzF⟩, hz_ne⟩ := exists_ne (0 : F.localCond v)
  have hspan : F.localCond v = K ∙ z := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzF))
    have htop : (K ∙ (⟨z, hzF⟩ : F.localCond v)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hz_ne, hv1])
    rcases Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top :
      (⟨x, hx⟩ : F.localCond v) ∈ _) with ⟨c, hc⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  have hle : F.localCond v ≤ (dualSelmerStructure B F).localCond v := fun x hx ↦
    (mem_dualSelmerStructure_localCond_iff B F v).mpr fun w hw ↦ by
      rcases Submodule.mem_span_singleton.mp (hspan ▸ hw) with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp (hspan ▸ hx) with ⟨b, rfl⟩
      rw [map_smul, LinearMap.map_smul₂, halt v z, smul_zero, smul_zero]
  have hne_top : (dualSelmerStructure B F).localCond v ≠ ⊤ := fun htop ↦
    hz_ne (Subtype.ext (hsep v z fun y ↦ by
      have hy : y ∈ (dualSelmerStructure B F).localCond v := htop.symm ▸ Submodule.mem_top
      rw [hskew v z y, (mem_dualSelmerStructure_localCond_iff B F v).mp hy z hzF, neg_zero]))
  have hlt2 : Module.finrank K ((dualSelmerStructure B F).localCond v) < 2 :=
    hv2 ▸ Submodule.finrank_lt hne_top
  have hge1 : 1 ≤ Module.finrank K ((dualSelmerStructure B F).localCond v) :=
    hv1 ▸ Submodule.finrank_mono hle
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

section SingularResidue
variable {R V Hglob : Type*} {Hloc : V → Type*} [Ring R]
  [AddCommGroup Hglob] [Module R Hglob] [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (F : LinearSelmerStructure R Hloc)

/-- The singular residue map $\partial_v \circ \mathrm{loc}_v$. -/
def singularResidueMap (v : V) : Hglob →ₗ[R] Hloc v ⧸ F.localCond v :=
  (F.localCond v).mkQ.comp (loc v)

/-- Definitional equation for `Iwasawa.singularResidueMap`. -/
theorem singularResidueMap_def (v : V) :
    singularResidueMap loc F v = (F.localCond v).mkQ.comp (loc v) := by rfl

@[simp, grind =]
theorem singularResidueMap_apply (v : V) (κ : Hglob) :
    singularResidueMap loc F v κ = Submodule.Quotient.mk (loc v κ) := by rfl

/-- `singularResidueMap loc F v κ` vanishes iff `loc v κ ∈ F.localCond v`. -/
theorem singularResidueMap_eq_zero_iff (v : V) (κ : Hglob) :
    singularResidueMap loc F v κ = 0 ↔ loc v κ ∈ F.localCond v :=
  Submodule.Quotient.mk_eq_zero (F.localCond v)

/-- Membership in `selmerModule loc F` iff `singularResidueMap` vanishes at every place. -/
theorem mem_selmerModule_iff_forall_singularResidueMap_eq_zero (κ : Hglob) :
    κ ∈ selmerModule loc F ↔ ∀ v : V, singularResidueMap loc F v κ = 0 := by simp

/-- Membership in `selmerModule loc (F.relax C)` iff `singularResidueMap` vanishes off $C$. -/
theorem mem_relax_iff_forall_notMem_singularResidueMap_eq_zero (C : Set V) (κ : Hglob) :
    κ ∈ selmerModule loc (F.relax C) ↔ ∀ v ∉ C, singularResidueMap loc F v κ = 0 := by simp

/-- On `canonicalSelmerStructure`, the singular residue map vanishes identically. -/
theorem singularResidueMap_canonicalSelmerStructure (v : V) (κ : Hglob) :
    singularResidueMap loc canonicalSelmerStructure v κ = 0 :=
  (singularResidueMap_eq_zero_iff loc canonicalSelmerStructure v κ).mpr Submodule.mem_top

/-- On `strictSelmerStructure`, `singularResidueMap` is nonzero whenever `loc v κ ≠ 0`. -/
theorem singularResidueMap_strict_ne_zero {v : V} {κ : Hglob} (hκ : loc v κ ≠ 0) :
    singularResidueMap loc strictSelmerStructure v κ ≠ 0 := by
  rwa [Ne, singularResidueMap_eq_zero_iff, strictSelmerStructure_localCond, Submodule.mem_bot]
end SingularResidue

section SingularPairings
variable {R V D : Type*} {Hloc HlocDual : V → Type*}
  [CommRing R] [AddCommGroup D] [Module R D]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]

/-- The local singular-to-dual $R$-bilinear pairing on $(H_{\mathrm{loc}}(v) / \mathcal{F}(v))$. -/
noncomputable def singularLocalPairing (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) (v : V) :
    (Hloc v ⧸ F.localCond v) →ₗ[R] (dualSelmerStructure B F).localCond v →ₗ[R] D :=
  (F.localCond v).liftQ (((B v).flip.comp ((dualSelmerStructure B F).localCond v).subtype).flip)
    (fun x hx ↦ LinearMap.mem_ker.mpr
      (LinearMap.ext fun y ↦ (mem_dualSelmerStructure_localCond_iff B F v).mp y.2 x hx))

/-- Definitional equation for `Iwasawa.singularLocalPairing`. -/
theorem singularLocalPairing_def (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) (v : V) :
    singularLocalPairing B F v =
      (F.localCond v).liftQ (((B v).flip.comp ((dualSelmerStructure B F).localCond v).subtype).flip)
        (fun x hx ↦ LinearMap.mem_ker.mpr
          (LinearMap.ext fun y ↦ (mem_dualSelmerStructure_localCond_iff B F v).mp y.2 x hx)) := by
  rfl

@[simp, grind =]
theorem singularLocalPairing_apply_mk (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) (v : V) (x : Hloc v)
    (y : (dualSelmerStructure B F).localCond v) :
    singularLocalPairing B F v (Submodule.Quotient.mk x) y = B v x y.1 := by rfl

/-- The semi-local singular-to-dual $R$-bilinear pairing across a finite set $S$ of places. -/
noncomputable def semiLocalSingularPairing (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) (S : Finset V) :
    (∀ v : S, Hloc v.1 ⧸ F.localCond v.1) →ₗ[R]
      (∀ v : S, (dualSelmerStructure B F).localCond v.1) →ₗ[R] D :=
  ∑ v ∈ S.attach, ((singularLocalPairing B F v.1).comp (LinearMap.proj v)).compl₂ (LinearMap.proj v)

/-- Definitional equation for `Iwasawa.semiLocalSingularPairing`. -/
theorem semiLocalSingularPairing_def (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) (S : Finset V) :
    semiLocalSingularPairing B F S = ∑ v ∈ S.attach,
      ((singularLocalPairing B F v.1).comp (LinearMap.proj v)).compl₂ (LinearMap.proj v) := by rfl

/-- Evaluation of `semiLocalSingularPairing` on coset representatives. -/
theorem semiLocalSingularPairing_apply_mk (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) (S : Finset V)
    (z : ∀ v : S, Hloc v.1) (y : ∀ v : S, (dualSelmerStructure B F).localCond v.1) :
    semiLocalSingularPairing B F S (fun v ↦ Submodule.Quotient.mk (z v)) y =
      ∑ v ∈ S.attach, B v.1 (z v) (y v).1 := by simp [semiLocalSingularPairing_def]

/-- Whenever $B_v$ is right-separating, `singularLocalPairing B F v` is right-separating. -/
theorem separatingRight_singularLocalPairing {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    (F : LinearSelmerStructure R Hloc) {v : V} (hsep : (B v).SeparatingRight) :
    (singularLocalPairing B F v).SeparatingRight :=
  fun y hy ↦ Subtype.ext (hsep y.1 fun x ↦ hy (Submodule.Quotient.mk x))

/-- `singularLocalPairing B F v` is left-separating iff $\mathcal{F}(v)$ contains its double
orthogonal complement relative to $(B_v, B_v^{\mathrm{flip}})$. -/
theorem separatingLeft_singularLocalPairing_iff (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F : LinearSelmerStructure R Hloc) (v : V) :
    (singularLocalPairing B F v).SeparatingLeft ↔
      (dualSelmerStructure (fun w ↦ (B w).flip) (dualSelmerStructure B F)).localCond v ≤
        F.localCond v := by
  refine ⟨fun hsep x hx ↦ ?_, fun hclosed q hq ↦ ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero]
    exact hsep (Submodule.Quotient.mk x) fun y ↦
      (mem_dualSelmerStructure_localCond_iff (fun w ↦ (B w).flip)
        (dualSelmerStructure B F) v).mp hx y.1 y.2
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    exact hclosed ((mem_dualSelmerStructure_localCond_iff _ _ v).mpr fun y hy ↦ hq ⟨y, hy⟩)

/-- If $B_v$ is right-separating for all $v \in S$, `semiLocalSingularPairing B F S` is
right-separating. -/
theorem separatingRight_semiLocalSingularPairing {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    (F : LinearSelmerStructure R Hloc) {S : Finset V} (hsep : ∀ v ∈ S, (B v).SeparatingRight) :
    (semiLocalSingularPairing B F S).SeparatingRight := by
  classical
  refine fun y hy ↦ funext fun v₀ ↦ separatingRight_singularLocalPairing F (hsep v₀.1 v₀.2)
    (y v₀) fun q ↦ ?_
  have hsingle := hy (Pi.single v₀ q)
  rw [semiLocalSingularPairing_def] at hsingle
  simp only [LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearMap.proj_apply] at hsingle
  rw [Finset.sum_eq_single v₀ (fun v _ hv ↦ by
    rw [Pi.single_eq_of_ne hv, map_zero, LinearMap.zero_apply])
    (fun hv₀ ↦ absurd (Finset.mem_attach S v₀) hv₀)] at hsingle
  simpa using hsingle

/-- If double-orthogonal closure holds for all $v \in S$, `semiLocalSingularPairing B F S` is
left-separating. -/
theorem separatingLeft_semiLocalSingularPairing {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    (F : LinearSelmerStructure R Hloc) {S : Finset V}
    (hclosed : ∀ v ∈ S,
      (dualSelmerStructure (fun w ↦ (B w).flip) (dualSelmerStructure B F)).localCond v ≤
        F.localCond v) : (semiLocalSingularPairing B F S).SeparatingLeft := by
  classical
  refine fun z hz ↦ funext fun v₀ ↦ (separatingLeft_singularLocalPairing_iff B F v₀.1).mpr
    (hclosed v₀.1 v₀.2) (z v₀) fun y₀ ↦ ?_
  have hsingle := hz (Pi.single v₀ y₀)
  rw [semiLocalSingularPairing_def] at hsingle
  simp only [LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearMap.proj_apply] at hsingle
  rw [Finset.sum_eq_single v₀ (fun v _ hv ↦ by rw [Pi.single_eq_of_ne hv, map_zero])
    (fun hv₀ ↦ absurd (Finset.mem_attach S v₀) hv₀)] at hsingle
  simpa using hsingle

/-- Compatibility between `semiLocalSingularPairing` and `NumberTheory.poitouTatePairing`. -/
theorem semiLocalSingularPairing_strictifyEvalMap_eq_poitouTatePairing
    {HglobDual : Type*} [AddCommGroup HglobDual] [Module R HglobDual]
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D) (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Finset V) (z : ∀ v : S, Hloc v.1 ⧸ F.localCond v.1)
    (s : selmerModule locDual (dualSelmerStructure B F)) :
    semiLocalSingularPairing B F S z
        (strictifyEvalMap locDual (dualSelmerStructure B F) (S : Set V) s) =
      poitouTatePairing B locDual F S z (Submodule.Quotient.mk s) := by
  rw [semiLocalSingularPairing_def, poitouTatePairing_def]
  simp only [LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (z v)
  rw [← hx, singularLocalPairing_apply_mk, poitouTateLocalPairing_apply_mk]
  rfl
end SingularPairings

/-- Local replacement duality: dualizing `F.replace C L` replaces along `C` by `L`'s dual. -/
theorem dualSelmerStructure_replace {R V D : Type*} {Hloc HlocDual : V → Type*}
    [CommSemiring R] [AddCommMonoid D] [Module R D]
    [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]
    [∀ v, AddCommMonoid (HlocDual v)] [∀ v, Module R (HlocDual v)]
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (F L : LinearSelmerStructure R Hloc) (C : Set V) :
    dualSelmerStructure B (F.replace C L) =
      (dualSelmerStructure B F).replace C (dualSelmerStructure B L) := by
  refine LinearSelmerStructure.ext (funext fun v ↦ ?_)
  by_cases hv : v ∈ C
  · rw [dualSelmerStructure_localCond, LinearSelmerStructure.replace_localCond_of_mem hv,
      LinearSelmerStructure.replace_localCond_of_mem hv, dualSelmerStructure_localCond]
  · rw [dualSelmerStructure_localCond, LinearSelmerStructure.replace_localCond_of_notMem hv,
      LinearSelmerStructure.replace_localCond_of_notMem hv, dualSelmerStructure_localCond]

/-! ### 2. Local Tate Duality and Orthogonal Submodules over Nonarchimedean Local Fields -/

section LocalTateFieldDuality
open TauCeti.ClassFieldTheory
universe u

section GeneralField
variable {n : ℕ} {F : Type u} [Field F]

/-- Upgraded $(\mathbb{Z}/n\mathbb{Z})$-bilinear local Tate pairing in degree $1$. -/
noncomputable def localTateBilinPairing (A : GalRep n F) [DiscreteTopology A.V]
    (tr : _root_.continuousCohomology.{0, u, u} 2 (muNRep n F) ≃+ ZMod n) :
    _root_.continuousCohomology.{0, u, u} 1 (tateDual A) →ₗ[ZMod n]
      _root_.continuousCohomology.{0, u, u} 1 A →ₗ[ZMod n] ZMod n :=
  AddMonoidHom.toZModLinearMap n
    { toFun := fun x ↦ AddMonoidHom.toZModLinearMap n
        { toFun := fun y ↦ tateDualityPairing A tr 1 1 rfl x y
          map_zero' := tateDualityPairing_zero_right A tr 1 1 rfl x
          map_add' := tateDualityPairing_add_right A tr 1 1 rfl x }
      map_zero' := LinearMap.ext fun y ↦ tateDualityPairing_zero_left A tr 1 1 rfl y
      map_add' := fun x x' ↦ LinearMap.ext fun y ↦
        tateDualityPairing_add_left A tr 1 1 rfl x x' y }

/-- Definitional unfolding of `Iwasawa.localTateBilinPairing`. -/
theorem localTateBilinPairing_def (A : GalRep n F) [DiscreteTopology A.V]
    (tr : _root_.continuousCohomology.{0, u, u} 2 (muNRep n F) ≃+ ZMod n)
    (x : _root_.continuousCohomology.{0, u, u} 1 (tateDual A))
    (y : _root_.continuousCohomology.{0, u, u} 1 A) :
    localTateBilinPairing A tr x y = tateDualityPairing A tr 1 1 rfl x y := by rfl

@[simp, grind =] theorem localTateBilinPairing_apply (A : GalRep n F) [DiscreteTopology A.V]
    (tr : _root_.continuousCohomology.{0, u, u} 2 (muNRep n F) ≃+ ZMod n)
    (x : _root_.continuousCohomology.{0, u, u} 1 (tateDual A))
    (y : _root_.continuousCohomology.{0, u, u} 1 A) :
    localTateBilinPairing A tr x y = tateDualityPairing A tr 1 1 rfl x y := by rfl

/-- Cup-product $(\mathbb{Z}/n\mathbb{Z})$-bilinear self-duality pairing on $H^1(G_F, A)$. -/
noncomputable def selfTateBilinPairing {A : GalRep n F} (P : TauCeti.TopPairing A A (muNRep n F))
    (tr : _root_.continuousCohomology.{0, u, u} 2 (muNRep n F) ≃+ ZMod n) :
    _root_.continuousCohomology.{0, u, u} 1 A →ₗ[ZMod n]
      _root_.continuousCohomology.{0, u, u} 1 A →ₗ[ZMod n] ZMod n :=
  (TauCeti.TopPairing.cup P 1 1).compr₂ (AddMonoidHom.toZModLinearMap n tr.toAddMonoidHom)

/-- Definitional equation for `Iwasawa.selfTateBilinPairing`. -/
theorem selfTateBilinPairing_def {A : GalRep n F} (P : TauCeti.TopPairing A A (muNRep n F))
    (tr : _root_.continuousCohomology.{0, u, u} 2 (muNRep n F) ≃+ ZMod n) :
    selfTateBilinPairing P tr =
      (TauCeti.TopPairing.cup P 1 1).compr₂ (AddMonoidHom.toZModLinearMap n tr.toAddMonoidHom) := by
  rfl

@[simp, grind =] theorem selfTateBilinPairing_apply {A : GalRep n F}
    (P : TauCeti.TopPairing A A (muNRep n F))
    (tr : _root_.continuousCohomology.{0, u, u} 2 (muNRep n F) ≃+ ZMod n)
    (x y : _root_.continuousCohomology.{0, u, u} 1 A) :
    selfTateBilinPairing P tr x y = tr (TauCeti.TopPairing.cup P 1 1 x y) := by rfl

/-- Transport compatibility between `selfTateBilinPairing` and `localTateBilinPairing`. -/
theorem selfTateBilinPairing_eq_localTateBilinPairing {A : GalRep n F} [DiscreteTopology A.V]
    (P : TauCeti.TopPairing A A (muNRep n F))
    (tr : _root_.continuousCohomology.{0, u, u} 2 (muNRep n F) ≃+ ZMod n)
    (x y : _root_.continuousCohomology.{0, u, u} 1 A) :
    selfTateBilinPairing P tr x y =
      localTateBilinPairing A tr
        ((TauCeti.ContinuousCohomology.coeffMap (pairingToTateDual P) 1).hom x) y :=
  (tateDualityPairing_pairingToTateDual P tr 1 1 rfl x y).symm

/-- **Graded-commutative sign reversal for `selfTateBilinPairing` in degree $(1, 1)$.** -/
theorem selfTateBilinPairing_swap {A : GalRep n F} (P : TauCeti.TopPairing A A (muNRep n F))
    (tr : _root_.continuousCohomology.{0, u, u} 2 (muNRep n F) ≃+ ZMod n)
    (x y : _root_.continuousCohomology.{0, u, u} 1 A) :
    selfTateBilinPairing P tr y x = -selfTateBilinPairing P.flip tr x y := by
  rw [selfTateBilinPairing_apply, selfTateBilinPairing_apply]
  have hcomm := P.cup_gradedComm 1 1 y x
  rw [Nat.mul_one, pow_one, TauCeti.ContinuousCohomology.degreeCast_rfl, Iso.refl_hom,
    ConcreteCategory.id_apply, neg_one_smul] at hcomm
  rw [hcomm, map_neg]

/-- Symmetric coefficient pairings induce skew-symmetric `selfTateBilinPairing` on $H^1$. -/
theorem selfTateBilinPairing_skewSymmetric_of_symm {A : GalRep n F}
    (P : TauCeti.TopPairing A A (muNRep n F)) (hsym : ∀ a b : A.V, P.bil a b = P.bil b a)
    (tr : _root_.continuousCohomology.{0, u, u} 2 (muNRep n F) ≃+ ZMod n)
    (x y : _root_.continuousCohomology.{0, u, u} 1 A) :
    selfTateBilinPairing P tr y x = -selfTateBilinPairing P tr x y := by
  have hflip : P.flip = P := TauCeti.TopPairing.ext (LinearMap.ext₂ fun a b ↦ by
    rw [TauCeti.TopPairing.flip_bil]
    exact hsym b a)
  rw [selfTateBilinPairing_swap, hflip]

/-- Skew-symmetric coefficient pairings induce symmetric `selfTateBilinPairing` on $H^1$. -/
theorem selfTateBilinPairing_symm_of_skew {A : GalRep n F}
    (P : TauCeti.TopPairing A A (muNRep n F)) (hskew : ∀ a b : A.V, P.bil b a = -P.bil a b)
    (tr : _root_.continuousCohomology.{0, u, u} 2 (muNRep n F) ≃+ ZMod n)
    (x y : _root_.continuousCohomology.{0, u, u} 1 A) :
    selfTateBilinPairing P tr y x = selfTateBilinPairing P tr x y := by
  obtain ⟨a, rfl⟩ := (TopRep.homogeneousCochains A).homologyπ_surjective 1 x
  obtain ⟨b, rfl⟩ := (TopRep.homogeneousCochains A).homologyπ_surjective 1 y
  have hcocy : P.flip.cupCocycles 1 1 a b = -P.cupCocycles 1 1 a b := by
    apply (TopRep.homogeneousCochains (muNRep n F)).iCycles_injective (1 + 1)
    rw [map_neg, P.flip.iCycles_cupCocycles, P.iCycles_cupCocycles]
    apply Subtype.ext
    rw [Submodule.coe_neg]
    ext g₀ g₁ g₂
    simp only [ContinuousMap.neg_apply]
    rw [P.flip.cupCochain_one_one_apply, P.cupCochain_one_one_apply, TauCeti.TopPairing.flip_bil]
    exact hskew _ _
  rw [selfTateBilinPairing_swap, selfTateBilinPairing_apply, selfTateBilinPairing_apply]
  change -tr (P.flip.cup 1 1 (_root_.ContinuousCohomology.π A 1 a)
      (_root_.ContinuousCohomology.π A 1 b)) =
    tr (P.cup 1 1 (_root_.ContinuousCohomology.π A 1 a) (_root_.ContinuousCohomology.π A 1 b))
  rw [P.flip.cup_π, P.cup_π, hcocy, map_neg, map_neg, neg_neg]
end GeneralField

/-- **Pontryagin orthogonal duality over $\mathbb{Z}/n\mathbb{Z}$.** -/
theorem double_orthogonal_and_natCard_of_perfect_zmod
    {n : ℕ} [NeZero n] {M M' : Type*} [AddCommGroup M] [Module (ZMod n) M]
    [AddCommGroup M'] [Module (ZMod n) M']
    (B : M →ₗ[ZMod n] M' →ₗ[ZMod n] ZMod n)
    (hbij : Function.Bijective B.flip) (L : Submodule (ZMod n) M) :
    (L.orthogonalBilin B).orthogonalBilin B.flip = L ∧
      Nat.card L * Nat.card (L.orthogonalBilin B) = Nat.card M' ∧ Nat.card M' = Nat.card M := by
  have hcard_eq : Nat.card M' = Nat.card M := by
    rw [Nat.card_congr (Equiv.ofBijective B.flip hbij),
      (AddEquiv.refl (ZMod n)).natCard_linearMap_zmod]
  let resL : M' →ₗ[ZMod n] (L →ₗ[ZMod n] ZMod n) :=
    { toFun := fun y ↦ (B.flip y).comp L.subtype
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun x ↦ map_add (B x.1) y₁ y₂
      map_smul' := fun c y ↦ LinearMap.ext fun x ↦ map_smul (B x.1) c y }
  have hker : LinearMap.ker resL = L.orthogonalBilin B := by
    ext y
    simp only [resL, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.ext_iff,
      LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.flip_apply, LinearMap.zero_apply,
      Submodule.mem_orthogonalBilin]
    exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h x ↦ h x.1 x.2⟩
  have hsurj : Function.Surjective resL := fun ψ ↦ by
    obtain ⟨φ, hφ⟩ := (Module.Baer.zmod_self n).extension_property L.subtype L.injective_subtype ψ
    obtain ⟨y, hy⟩ := hbij.2 φ
    exact ⟨y, by simpa [resL, hy] using hφ⟩
  have hcard_mul : Nat.card L * Nat.card (L.orthogonalBilin B) = Nat.card M' := by
    have hex := NumberTheory.natCard_eq_mul_of_exact
      (LinearMap.ker resL).injective_subtype (LinearMap.exact_subtype_ker_map resL) hsurj
    rw [hker, (AddEquiv.refl (ZMod n)).natCard_linearMap_zmod, mul_comm] at hex
    exact hex.symm
  refine ⟨le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ Submodule.mem_orthogonalBilin.mpr
    fun y hy ↦ Submodule.mem_orthogonalBilin.mp hy x hx), hcard_mul, hcard_eq⟩
  by_contra hxL
  have hmk_ne : (Submodule.Quotient.mk x : M ⧸ L) ≠ 0 := by rwa [Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨f, hf⟩ := TauCeti.exists_addMonoidHom_zmod_apply_ne_zero (n := n)
    (ZModModule.char_nsmul_eq_zero n) hmk_ne
  let φ : M →ₗ[ZMod n] ZMod n := (f.toZModLinearMap n).comp L.mkQ
  obtain ⟨y, hy⟩ := hbij.2 φ
  have hyL : y ∈ L.orthogonalBilin B := Submodule.mem_orthogonalBilin.mpr fun w hw ↦ by
    have hbw : B w y = φ w := LinearMap.congr_fun hy w
    rw [hbw]
    change f (Submodule.Quotient.mk w) = 0
    rw [(Submodule.Quotient.mk_eq_zero L).mpr hw, map_zero]
  have hxy : B x y = φ x := LinearMap.congr_fun hy x
  exact hf (hxy ▸ Submodule.mem_orthogonalBilin.mp hx y hyL)

/-- **Local Tate duality on `localTateBilinPairing` (Milne 2006, Ch. I, Theorem 2.1).** -/
theorem separating_and_bijective_localTateBilinPairing
    {n : ℕ} {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (hn : IsUnit (n : F)) (A : GalRep n F)
    [DiscreteTopology A.V] [Finite A.V] [Fact (TauCeti.IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n) :
    (localTateBilinPairing A tr).SeparatingLeft ∧
      (localTateBilinPairing A tr).SeparatingRight ∧
      Function.Bijective (localTateBilinPairing A tr) ∧
      Function.Bijective (localTateBilinPairing A tr).flip := by
  obtain ⟨hsepL, hrepL⟩ := tateDualityPairing_perfect hn A tr 1 1 rfl
  obtain ⟨hsepR, hrepR⟩ := tateDualityPairing_flip_perfect hn A tr 1 1 rfl
  have hL : (localTateBilinPairing A tr).SeparatingLeft := fun x hx ↦ hsepL x hx
  have hR : (localTateBilinPairing A tr).SeparatingRight := fun y hy ↦ hsepR y hy
  refine ⟨hL, hR, ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦
    hL x fun y ↦ LinearMap.congr_fun hx y, fun φ ↦ ?_⟩,
    ⟨(injective_iff_map_eq_zero _).mpr fun y hy ↦
      hR y fun x ↦ LinearMap.congr_fun hy x, fun ψ ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hrepL φ.toAddMonoidHom
    exact ⟨x, LinearMap.ext hx⟩
  · obtain ⟨y, hy⟩ := hrepR ψ.toAddMonoidHom
    exact ⟨y, LinearMap.ext hy⟩

/-- **Local Tate double-orthogonal closure and order formula for Selmer conditions.** -/
theorem orthogonalBilin_localTateBilinPairing
    {n : ℕ} {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (hn : IsUnit (n : F)) (A : GalRep n F)
    [DiscreteTopology A.V] [Finite A.V] [Fact (TauCeti.IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (L : Submodule (ZMod n) (continuousCohomology 1 (tateDual A))) :
    (L.orthogonalBilin (localTateBilinPairing A tr)).orthogonalBilin
        (localTateBilinPairing A tr).flip = L ∧
      Nat.card L * Nat.card (L.orthogonalBilin (localTateBilinPairing A tr)) =
        Nat.card (continuousCohomology 1 A) := by
  have : NeZero (n : F) := ⟨hn.ne_zero⟩
  have : NeZero n := NeZero.of_neZero_natCast F
  obtain ⟨-, -, -, hbijR⟩ := separating_and_bijective_localTateBilinPairing hn A tr
  obtain ⟨hdbl, hcard, -⟩ :=
    double_orthogonal_and_natCard_of_perfect_zmod (localTateBilinPairing A tr) hbijR L
  exact ⟨hdbl, hcard⟩

/-- Concrete nontrivial $\mathbb{Q}_p$-realization of `localTateBilinPairing` on $\mathbb{F}_p$. -/
theorem padic_localTateBilinPairing_trivialFp (p : ℕ) [hp : Fact p.Prime] :
    ∃ tr : continuousCohomology 2 (muNRep p ℚ_[p]) ≃+ ZMod p,
      (localTateBilinPairing (TauCeti.trivialFp p
          (Field.absoluteGaloisGroup ℚ_[p])) tr).SeparatingLeft ∧
        (localTateBilinPairing (TauCeti.trivialFp p
          (Field.absoluteGaloisGroup ℚ_[p])) tr).SeparatingRight ∧
        Nontrivial (continuousCohomology 1
          (TauCeti.trivialFp p (Field.absoluteGaloisGroup ℚ_[p]))) := by
  have hp_unit : IsUnit (p : ℚ_[p]) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
  let A := TauCeti.trivialFp p (Field.absoluteGaloisGroup ℚ_[p])
  have : Fact (TauCeti.IsSmoothDiscrete (ZMod p) A) :=
    ⟨TauCeti.isSmoothDiscrete_trivialFp p (Field.absoluteGaloisGroup ℚ_[p])⟩
  let tr := h2MuEquivZMod ℚ_[p] hp_unit
  obtain ⟨hL, hR, -, -⟩ := separating_and_bijective_localTateBilinPairing hp_unit A tr
  have hcard := GaloisCohomology.natCast_finrank_continuousCohomology_one_galRep_fp A
  rw [GaloisCohomology.expectedContLocalH1Dim_apply, CommSemiring.finrank_self,
    (TauCeti.trivialFpEquiv p (Field.absoluteGaloisGroup ℚ_[p])).finrank_eq,
    CommSemiring.finrank_self] at hcard
  simp only [Nat.cast_one, mul_one] at hcard
  have hpos : 0 < Module.finrank (ZMod p) (continuousCohomology 1 A) := by omega
  exact ⟨tr, hL, hR, Module.nontrivial_of_finrank_pos hpos⟩

/-- Concrete nontrivial $\mathbb{Q}_p$-realization of `localTateBilinPairing` on $\mu_p$. -/
theorem padic_localTateBilinPairing_muNRep (p : ℕ) [hp : Fact p.Prime] :
    ∃ tr : continuousCohomology 2 (muNRep p ℚ_[p]) ≃+ ZMod p,
      (localTateBilinPairing (muNRep p ℚ_[p]) tr).SeparatingLeft ∧
        (localTateBilinPairing (muNRep p ℚ_[p]) tr).SeparatingRight ∧
        Nontrivial (continuousCohomology 1 (muNRep p ℚ_[p])) := by
  have hp_unit : IsUnit (p : ℚ_[p]) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let A := muNRep p ℚ_[p]
  let eA : A.V ≃+ ZMod p :=
    (kummerCoeffEquivMuNRep p ℚ_[p]).symm.trans (TauCeti.kummerCoeffAddEquivZMod hp_unit)
  have : DiscreteTopology A.V := (isSmoothDiscrete_muNRep p ℚ_[p]).discreteTopology
  have : Finite A.V := Finite.of_equiv (ZMod p) eA.symm.toEquiv
  have : Fact (TauCeti.IsSmoothDiscrete (ZMod p) A) := ⟨isSmoothDiscrete_muNRep p ℚ_[p]⟩
  let tr := h2MuEquivZMod ℚ_[p] hp_unit
  obtain ⟨hL, hR, -, -⟩ := separating_and_bijective_localTateBilinPairing hp_unit A tr
  have hcard := GaloisCohomology.natCast_finrank_continuousCohomology_one_galRep_fp A
  have : Module.Finite (ZMod p) A.V := Module.Finite.of_finite
  have hpow := Module.natCard_eq_pow_finrank (K := ZMod p) (V := A.V)
  rw [Nat.card_congr eA.toEquiv, Nat.card_zmod] at hpow
  have hpow1 : p ^ 1 = p ^ Module.finrank (ZMod p) A.V := by
    rw [pow_one]
    exact hpow
  have hdimA := (Nat.pow_right_injective hp.out.two_le hpow1).symm
  rw [GaloisCohomology.expectedContLocalH1Dim_apply, CommSemiring.finrank_self, hdimA] at hcard
  simp only [Nat.cast_one, mul_one] at hcard
  have hpos : 0 < Module.finrank (ZMod p) (continuousCohomology 1 A) := by omega
  exact ⟨tr, hL, hR, Module.nontrivial_of_finrank_pos hpos⟩
end LocalTateFieldDuality

/-! ### 3. Poitou–Tate Global Reciprocity Sum and the Greenberg–Wiles Formula -/

/-- **Finite-set reciprocity sum under off-$S$ local orthogonality (Rubin 2000, Prop. 1.7.2).** -/
theorem sum_localPairing_eq_zero_of_orthogonal_outside
    {R V D Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
    [CommSemiring R] [AddCommMonoid D] [Module R D]
    [AddCommMonoid Hglob] [Module R Hglob] [AddCommMonoid HglobDual] [Module R HglobDual]
    [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]
    [∀ v, AddCommMonoid (HlocDual v)] [∀ v, Module R (HlocDual v)]
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual} (S : Finset V)
    (horth : ∀ v ∉ S, ∀ x ∈ F.localCond v, ∀ y ∈ G.localCond v, B v x y = 0)
    {κ : Hglob} (hκ : κ ∈ selmerModule loc F) {s : HglobDual} (hs : s ∈ selmerModule locDual G) :
    ∑ v ∈ S, B v (loc v κ) (locDual v s) = 0 := by
  have hsupp : Function.support (fun v : V ↦ B v (loc v κ) (locDual v s)) ⊆ (S : Set V) := by
    intro v hv
    by_contra hvS
    exact hv (horth v hvS (loc v κ) (mem_selmerModule_iff.mp hκ v)
      (locDual v s) (mem_selmerModule_iff.mp hs v))
  rw [← finsum_eq_sum_of_support_subset _ hsupp, hrec.finsum_eq_zero κ s]

section ReciprocityAndCoker
variable {R V D Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
  [CommRing R] [AddCommGroup D] [Module R D]
  [AddCommGroup Hglob] [Module R Hglob] [AddCommGroup HglobDual] [Module R HglobDual]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]
  {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
  {loc : ∀ v : V, Hglob →ₗ[R] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}

/-- **Singular-residue reciprocity sum over $S$.** -/
theorem sum_singularLocalPairing_eq_zero_of_mem_relax
    (hrec : SatisfiesGlobalReciprocity B loc locDual) {F : LinearSelmerStructure R Hloc}
    (S : Finset V) {κ : Hglob} (hκ : κ ∈ selmerModule loc (F.relax (S : Set V)))
    {s : HglobDual} (hs : s ∈ selmerModule locDual (dualSelmerStructure B F)) :
    ∑ v ∈ S.attach, singularLocalPairing B F v.1 (singularResidueMap loc F v.1 κ)
      ⟨locDual v.1 s, mem_selmerModule_iff.mp hs v.1⟩ = 0 := by
  have hsum := Finset.sum_attach S fun v ↦ B v (loc v κ) (locDual v s)
  simpa [singularLocalPairing_apply_mk, singularResidueMap_apply, hsum] using
    finsum_subset_sum_eq_zero_of_mem_relax_selmerModule hrec S hκ hs

/-- **Single-prime Rubin reciprocity law**: for $\kappa \in \mathrm{Sel}_{\mathcal{F}^{\{q\}}}$ and
$s \in \mathrm{Sel}_{\mathcal{F}^*}$, the singular pairing at $q$ vanishes. -/
theorem singularLocalPairing_eq_zero_of_mem_relax_singleton
    (hrec : SatisfiesGlobalReciprocity B loc locDual) {F : LinearSelmerStructure R Hloc} (q : V)
    {κ : Hglob} (hκ : κ ∈ selmerModule loc (F.relax {q}))
    {s : HglobDual} (hs : s ∈ selmerModule locDual (dualSelmerStructure B F)) :
    singularLocalPairing B F q (singularResidueMap loc F q κ)
      ⟨locDual q s, mem_selmerModule_iff.mp hs q⟩ = 0 :=
  localPairing_eq_zero_of_mem_relax_singleton hrec q hκ hs

/-- **Two-prime Kolyvagin–Rubin reciprocity law** for $p \ne q$. -/
theorem singularLocalPairing_eq_neg_of_mem_relax_pair
    (hrec : SatisfiesGlobalReciprocity B loc locDual) {F : LinearSelmerStructure R Hloc}
    {p q : V} (hpq : p ≠ q) {κ : Hglob} (hκ : κ ∈ selmerModule loc (F.relax ({p, q} : Set V)))
    {s : HglobDual} (hs : s ∈ selmerModule locDual (dualSelmerStructure B F)) :
    singularLocalPairing B F q (singularResidueMap loc F q κ)
        ⟨locDual q s, mem_selmerModule_iff.mp hs q⟩ =
      -singularLocalPairing B F p (singularResidueMap loc F p κ)
        ⟨locDual p s, mem_selmerModule_iff.mp hs p⟩ := by
  classical
  have hpair : (({p, q} : Finset V) : Set V) = ({p, q} : Set V) := by simp
  have hsum := finsum_subset_sum_eq_zero_of_mem_relax_selmerModule hrec ({p, q} : Finset V)
    (by rwa [hpair]) hs
  rw [Finset.sum_pair hpq, add_comm] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Descended Poitou–Tate cokernel pairing on $\mathrm{coker}(\mathrm{relaxObstructionMap}) \times
(\mathrm{Sel}_{\mathcal{F}^*} / \mathrm{Sel}_{\mathcal{F}^*_S}) \to D$. -/
noncomputable def poitouTateCokerPairing (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (F : LinearSelmerStructure R Hloc) (S : Finset V) :
    ((∀ v : S, Hloc v.1 ⧸ F.localCond v.1) ⧸
      LinearMap.range (relaxObstructionMap loc F (S : Set V))) →ₗ[R]
      (selmerModule locDual (dualSelmerStructure B F) ⧸
        (selmerModule locDual ((dualSelmerStructure B F).strictify (S : Set V))).comap
          (selmerModule locDual (dualSelmerStructure B F)).subtype) →ₗ[R] D :=
  (LinearMap.range (relaxObstructionMap loc F (S : Set V))).liftQ (poitouTatePairing B locDual F S)
    (range_relaxObstructionMap_le_ker_poitouTatePairing hrec F S)

/-- Definitional equation for `Iwasawa.poitouTateCokerPairing`. -/
theorem poitouTateCokerPairing_def (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (F : LinearSelmerStructure R Hloc) (S : Finset V) :
    poitouTateCokerPairing hrec F S =
      (LinearMap.range (relaxObstructionMap loc F (S : Set V))).liftQ
        (poitouTatePairing B locDual F S)
        (range_relaxObstructionMap_le_ker_poitouTatePairing hrec F S) := by rfl

@[simp, grind =]
theorem poitouTateCokerPairing_apply_mk (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (F : LinearSelmerStructure R Hloc) (S : Finset V) (z : ∀ v : S, Hloc v.1 ⧸ F.localCond v.1)
    (ybar : selmerModule locDual (dualSelmerStructure B F) ⧸
      (selmerModule locDual ((dualSelmerStructure B F).strictify (S : Set V))).comap
        (selmerModule locDual (dualSelmerStructure B F)).subtype) :
    poitouTateCokerPairing hrec F S (Submodule.Quotient.mk z) ybar =
      poitouTatePairing B locDual F S z ybar := by rfl

/-- Right-separability of `poitouTateCokerPairing` when $B_v$ is right-separating for $v \in S$. -/
theorem separatingRight_poitouTateCokerPairing (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (F : LinearSelmerStructure R Hloc) {S : Finset V} (hsep : ∀ v ∈ S, (B v).SeparatingRight) :
    (poitouTateCokerPairing hrec F S).SeparatingRight := by
  intro ybar hy
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ ybar
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
    mem_selmerModule_strictify_iff]
  refine ⟨y.2, fun v hv ↦ ?_⟩
  have hevalZero : strictifyEvalMap locDual (dualSelmerStructure B F) (S : Set V) y = 0 := by
    refine separatingRight_semiLocalSingularPairing F hsep _ fun z ↦ ?_
    rw [semiLocalSingularPairing_strictifyEvalMap_eq_poitouTatePairing]
    exact hy (Submodule.Quotient.mk z)
  exact congrArg Subtype.val (congrFun hevalZero ⟨v, hv⟩)

/-- `poitouTateCokerPairing` is left-separating iff Poitou–Tate middle exactness holds on $S$. -/
theorem separatingLeft_poitouTateCokerPairing_iff (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (F : LinearSelmerStructure R Hloc) (S : Finset V) :
    (poitouTateCokerPairing hrec F S).SeparatingLeft ↔
      LinearMap.ker (poitouTatePairing B locDual F S) ≤
        LinearMap.range (relaxObstructionMap loc F (S : Set V)) := by
  refine ⟨fun hsep z hz ↦ ?_, fun hex q hq ↦ ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero]
    refine hsep (Submodule.Quotient.mk z) fun ybar ↦ ?_
    rw [poitouTateCokerPairing_apply_mk, LinearMap.mem_ker.mp hz, LinearMap.zero_apply]
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    exact hex (LinearMap.mem_ker.mpr (LinearMap.ext hq))
end ReciprocityAndCoker

section GreenbergWilesFormulas
private def comapSubtypeEquiv {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A B : Submodule R M} (h : A ≤ B) : A ≃ₗ[R] A.comap B.subtype :=
  { toFun := fun x ↦ ⟨⟨x.1, h x.2⟩, x.2⟩
    invFun := fun y ↦ ⟨y.1.1, y.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private lemma natCard_eq_of_separating_zmod {n : ℕ} [NeZero n] {U W : Type*}
    [AddCommGroup U] [Module (ZMod n) U] [Finite U] [AddCommGroup W] [Module (ZMod n) W] [Finite W]
    (P : U →ₗ[ZMod n] W →ₗ[ZMod n] ZMod n) (hL : P.SeparatingLeft) (hR : P.SeparatingRight) :
    Nat.card U = Nat.card W := by
  have : Finite (W → ZMod n) := Pi.finite
  have : Finite (W →ₗ[ZMod n] ZMod n) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite (U → ZMod n) := Pi.finite
  have : Finite (U →ₗ[ZMod n] ZMod n) := Finite.of_injective _ DFunLike.coe_injective
  refine le_antisymm ?_ ?_
  · rw [← (AddEquiv.refl (ZMod n)).natCard_linearMap_zmod (M := W)]
    exact Nat.card_le_card_of_injective P
      ((injective_iff_map_eq_zero P).mpr fun u hu ↦ hL u fun w ↦ LinearMap.congr_fun hu w)
  · rw [← (AddEquiv.refl (ZMod n)).natCard_linearMap_zmod (M := U)]
    exact Nat.card_le_card_of_injective P.flip
      ((injective_iff_map_eq_zero P.flip).mpr fun w hw ↦ hR w fun u ↦ LinearMap.congr_fun hw u)

private lemma natCard_selmer_relax_eq_mul {R V Hglob : Type*} {Hloc : V → Type*} [Ring R]
    [AddCommGroup Hglob] [Module R Hglob] [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (F : LinearSelmerStructure R Hloc) (C : Set V) :
    Nat.card (selmerModule loc (F.relax C)) =
      Nat.card (selmerModule loc F) * Nat.card (LinearMap.range (relaxObstructionMap loc F C)) := by
  let obs := relaxObstructionMap loc F C
  have hcard := NumberTheory.natCard_eq_mul_of_exact
    (LinearMap.ker obs.rangeRestrict).injective_subtype
    (LinearMap.exact_subtype_ker_map obs.rangeRestrict) obs.surjective_rangeRestrict
  have hkerR : LinearMap.ker obs.rangeRestrict = LinearMap.ker obs :=
    Submodule.ext fun _ ↦ Subtype.ext_iff
  rwa [hkerR, ker_relaxObstructionMap loc F C,
    ← Nat.card_congr (comapSubtypeEquiv (selmerModule_le_relax loc F C)).toEquiv] at hcard

section ZModGreenbergWiles
variable {n : ℕ} [NeZero n] {V Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
  [AddCommGroup Hglob] [Module (ZMod n) Hglob] [AddCommGroup HglobDual] [Module (ZMod n) HglobDual]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module (ZMod n) (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module (ZMod n) (HlocDual v)]
  {B : ∀ v : V, Hloc v →ₗ[ZMod n] HlocDual v →ₗ[ZMod n] ZMod n}
  {loc : ∀ v : V, Hglob →ₗ[ZMod n] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[ZMod n] HlocDual v}

/-- **Greenberg–Wiles $S$-relaxation cardinality formula over $\mathbb{Z}/n\mathbb{Z}$
(Rubin 2000, Theorem 1.7.3).** -/
theorem greenbergWiles_natCard_relax_zmod
    (hrec : SatisfiesGlobalReciprocity B loc locDual) (F : LinearSelmerStructure (ZMod n) Hloc)
    (S : Finset V) (hsep : ∀ v ∈ S, (B v).SeparatingRight)
    (hexact : LinearMap.ker (poitouTatePairing B locDual F S) ≤
      LinearMap.range (relaxObstructionMap loc F (S : Set V)))
    [∀ v : S, Finite (Hloc v.1 ⧸ F.localCond v.1)]
    [Finite (selmerModule locDual (dualSelmerStructure B F))] :
    Nat.card (selmerModule loc (F.relax (S : Set V))) *
        Nat.card (selmerModule locDual (dualSelmerStructure B F)) =
      Nat.card (selmerModule loc F) *
        Nat.card (selmerModule locDual ((dualSelmerStructure B F).strictify (S : Set V))) *
        ∏ v ∈ S.attach, Nat.card (Hloc v.1 ⧸ F.localCond v.1) := by
  let Q := ∀ v : S, Hloc v.1 ⧸ F.localCond v.1
  let Im : Submodule (ZMod n) Q := LinearMap.range (relaxObstructionMap loc F (S : Set V))
  let SD := selmerModule locDual (dualSelmerStructure B F)
  let SDStr := (selmerModule locDual ((dualSelmerStructure B F).strictify (S : Set V))).comap
    SD.subtype
  have : Finite Q := Pi.finite
  have : Finite (Q ⧸ Im) := Finite.of_surjective _ Im.mkQ_surjective
  have : Finite (SD ⧸ SDStr) := Finite.of_surjective _ SDStr.mkQ_surjective
  have hUW : Nat.card (Q ⧸ Im) = Nat.card (SD ⧸ SDStr) :=
    natCard_eq_of_separating_zmod (poitouTateCokerPairing hrec F S)
      ((separatingLeft_poitouTateCokerPairing_iff hrec F S).mpr hexact)
      (separatingRight_poitouTateCokerPairing hrec F hsep)
  have hQ : Nat.card Q = Nat.card Im * Nat.card (Q ⧸ Im) :=
    Submodule.card_eq_card_quotient_mul_card Im
  have hSD := Submodule.card_eq_card_quotient_mul_card SDStr
  have hSDStr : Nat.card SDStr =
      Nat.card (selmerModule locDual ((dualSelmerStructure B F).strictify (S : Set V))) :=
    Nat.card_congr
      (comapSubtypeEquiv (selmerModule_strictify_le locDual _ (S : Set V))).symm.toEquiv
  have hQ_prod : Nat.card Q = ∏ v ∈ S.attach, Nat.card (Hloc v.1 ⧸ F.localCond v.1) := by
    rw [Nat.card_pi, Finset.univ_eq_attach]
  rw [natCard_selmer_relax_eq_mul loc F (S : Set V), hSD, ← hUW, ← hSDStr, ← hQ_prod]
  change (Nat.card (selmerModule loc F) * Nat.card Im) * (Nat.card SDStr * Nat.card (Q ⧸ Im)) = _
  calc
    (Nat.card (selmerModule loc F) * Nat.card Im) * (Nat.card SDStr * Nat.card (Q ⧸ Im))
      = Nat.card (selmerModule loc F) * Nat.card SDStr * (Nat.card Im * Nat.card (Q ⧸ Im)) := by
          ring
    _ = Nat.card (selmerModule loc F) * Nat.card SDStr * Nat.card Q := by rw [← hQ]

/-- **Symmetric two-structure Greenberg–Wiles cardinality comparison over $\mathbb{Z}/n\mathbb{Z}$
(Wiles 1995, Proposition 1.6 and Rubin 2000, Theorem 1.7.3).** -/
theorem greenbergWiles_natCard_comparison_zmod
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F G : LinearSelmerStructure (ZMod n) Hloc} (S : Finset V)
    (hagree : ∀ v ∉ S, F.localCond v = G.localCond v) (hsep : ∀ v ∈ S, (B v).SeparatingRight)
    (hexactF : LinearMap.ker (poitouTatePairing B locDual F S) ≤
      LinearMap.range (relaxObstructionMap loc F (S : Set V)))
    (hexactG : LinearMap.ker (poitouTatePairing B locDual G S) ≤
      LinearMap.range (relaxObstructionMap loc G (S : Set V)))
    [∀ v : S, Finite (Hloc v.1)] [Finite (selmerModule loc (F.relax (S : Set V)))]
    [Finite (selmerModule locDual (dualSelmerStructure B F))]
    [Finite (selmerModule locDual (dualSelmerStructure B G))] :
    Nat.card (selmerModule loc F) *
        Nat.card (selmerModule locDual (dualSelmerStructure B G)) *
        (∏ v ∈ S.attach, Nat.card (G.localCond v.1)) =
      Nat.card (selmerModule loc G) *
        Nat.card (selmerModule locDual (dualSelmerStructure B F)) *
        (∏ v ∈ S.attach, Nat.card (F.localCond v.1)) := by
  have hFG_relax : F.relax (S : Set V) = G.relax (S : Set V) :=
    LinearSelmerStructure.ext (funext fun v ↦ by
      by_cases hv : v ∈ (S : Set V)
      · rw [LinearSelmerStructure.relax_localCond_of_mem hv,
          LinearSelmerStructure.relax_localCond_of_mem hv]
      · rw [LinearSelmerStructure.relax_localCond_of_notMem hv,
          LinearSelmerStructure.relax_localCond_of_notMem hv, hagree v hv])
  have hFG_str : (dualSelmerStructure B F).strictify (S : Set V) =
      (dualSelmerStructure B G).strictify (S : Set V) :=
    LinearSelmerStructure.ext (funext fun v ↦ by
      by_cases hv : v ∈ (S : Set V)
      · rw [LinearSelmerStructure.strictify_localCond_of_mem hv,
          LinearSelmerStructure.strictify_localCond_of_mem hv]
      · rw [LinearSelmerStructure.strictify_localCond_of_notMem hv,
          LinearSelmerStructure.strictify_localCond_of_notMem hv,
          dualSelmerStructure_localCond, dualSelmerStructure_localCond, hagree v hv])
  have : ∀ v : S, Finite (Hloc v.1 ⧸ F.localCond v.1) :=
    fun v ↦ Finite.of_surjective _ (F.localCond v.1).mkQ_surjective
  have : ∀ v : S, Finite (Hloc v.1 ⧸ G.localCond v.1) :=
    fun v ↦ Finite.of_surjective _ (G.localCond v.1).mkQ_surjective
  have hF := greenbergWiles_natCard_relax_zmod hrec F S hsep hexactF
  have hG := greenbergWiles_natCard_relax_zmod hrec G S hsep hexactG
  rw [← hFG_relax, ← hFG_str] at hG
  have hprod : ∀ L : LinearSelmerStructure (ZMod n) Hloc,
      (∏ v ∈ S.attach, Nat.card (Hloc v.1 ⧸ L.localCond v.1)) *
        (∏ v ∈ S.attach, Nat.card (L.localCond v.1)) = ∏ v ∈ S.attach, Nat.card (Hloc v.1) :=
    fun L ↦ (Finset.prod_mul_distrib.symm).trans (Finset.prod_congr rfl fun v _ ↦
      (mul_comm _ _).trans (Submodule.card_eq_card_quotient_mul_card (L.localCond v.1)).symm)
  let cR := Nat.card (selmerModule loc (F.relax (S : Set V)))
  let cS := Nat.card (selmerModule locDual ((dualSelmerStructure B F).strictify (S : Set V)))
  apply mul_left_cancel₀ (Nat.card_pos (α := selmerModule loc (F.relax (S : Set V)))).ne'
  calc
    cR * (Nat.card (selmerModule loc F) *
        Nat.card (selmerModule locDual (dualSelmerStructure B G)) *
        ∏ v ∈ S.attach, Nat.card (G.localCond v.1))
      = Nat.card (selmerModule loc F) * (cR * Nat.card (selmerModule locDual
          (dualSelmerStructure B G))) * ∏ v ∈ S.attach, Nat.card (G.localCond v.1) := by ring
    _ = Nat.card (selmerModule loc F) * Nat.card (selmerModule loc G) * cS *
          ((∏ v ∈ S.attach, Nat.card (Hloc v.1 ⧸ G.localCond v.1)) *
            ∏ v ∈ S.attach, Nat.card (G.localCond v.1)) := by
          rw [hG]
          ring
    _ = Nat.card (selmerModule loc G) * (Nat.card (selmerModule loc F) * cS *
          ∏ v ∈ S.attach, Nat.card (Hloc v.1 ⧸ F.localCond v.1)) *
          ∏ v ∈ S.attach, Nat.card (F.localCond v.1) := by
          rw [hprod G, ← hprod F]
          ring
    _ = cR * (Nat.card (selmerModule loc G) *
          Nat.card (selmerModule locDual (dualSelmerStructure B F)) *
          ∏ v ∈ S.attach, Nat.card (F.localCond v.1)) := by
          rw [← hF]
          ring
end ZModGreenbergWiles

universe u in
/-- **Greenberg–Wiles dimension formula over a field $K$.** -/
theorem greenbergWiles_finrank_relax
    {K V Hglob HglobDual : Type u} {Hloc HlocDual : V → Type u} [Field K]
    [AddCommGroup Hglob] [Module K Hglob] [AddCommGroup HglobDual] [Module K HglobDual]
    [∀ v, AddCommGroup (Hloc v)] [∀ v, Module K (Hloc v)]
    [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module K (HlocDual v)]
    {B : ∀ v : V, Hloc v →ₗ[K] HlocDual v →ₗ[K] K}
    {loc : ∀ v : V, Hglob →ₗ[K] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[K] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (F : LinearSelmerStructure K Hloc) (S : Finset V) (hsep : ∀ v ∈ S, (B v).SeparatingRight)
    (hexact : LinearMap.ker (poitouTatePairing B locDual F S) ≤
      LinearMap.range (relaxObstructionMap loc F (S : Set V)))
    [∀ v : S, Module.Finite K (Hloc v.1 ⧸ F.localCond v.1)]
    [Module.Finite K (selmerModule loc (F.relax (S : Set V)))]
    [Module.Finite K (selmerModule locDual (dualSelmerStructure B F))] :
    Module.finrank K (selmerModule loc (F.relax (S : Set V))) +
        Module.finrank K (selmerModule locDual (dualSelmerStructure B F)) =
      Module.finrank K (selmerModule loc F) +
        Module.finrank K (selmerModule locDual ((dualSelmerStructure B F).strictify (S : Set V))) +
        ∑ v ∈ S.attach, Module.finrank K (Hloc v.1 ⧸ F.localCond v.1) := by
  let Q := ∀ v : S, Hloc v.1 ⧸ F.localCond v.1
  let obs := relaxObstructionMap loc F (S : Set V)
  let Im : Submodule K Q := LinearMap.range obs
  let SD := selmerModule locDual (dualSelmerStructure B F)
  let SDStr := (selmerModule locDual ((dualSelmerStructure B F).strictify (S : Set V))).comap
    SD.subtype
  have : Module.Finite K (Q ⧸ Im) := inferInstance
  have : Module.Finite K (SD ⧸ SDStr) := inferInstance
  let P := poitouTateCokerPairing hrec F S
  have hsepL : P.SeparatingLeft := (separatingLeft_poitouTateCokerPairing_iff hrec F S).mpr hexact
  have hsepR : P.SeparatingRight := separatingRight_poitouTateCokerPairing hrec F hsep
  have hinjL :=
    (injective_iff_map_eq_zero P).mpr fun u hu ↦ hsepL u fun w ↦ LinearMap.congr_fun hu w
  have hinjR :=
    (injective_iff_map_eq_zero P.flip).mpr fun w hw ↦ hsepR w fun u ↦ LinearMap.congr_fun hw u
  have hUW : Module.finrank K (Q ⧸ Im) = Module.finrank K (SD ⧸ SDStr) := by
    refine le_antisymm ?_ ?_
    · have h1 := LinearMap.finrank_le_finrank_of_injective hinjL
      rwa [Subspace.dual_finrank_eq] at h1
    · have h2 := LinearMap.finrank_le_finrank_of_injective hinjR
      rwa [Subspace.dual_finrank_eq] at h2
  have hobs : Module.finrank K Im + Module.finrank K (LinearMap.ker obs) =
      Module.finrank K (selmerModule loc (F.relax (S : Set V))) :=
    LinearMap.finrank_range_add_finrank_ker obs
  have hker_dim : Module.finrank K (LinearMap.ker obs) = Module.finrank K (selmerModule loc F) :=
    (ker_relaxObstructionMap loc F (S : Set V)).symm ▸
      (comapSubtypeEquiv (selmerModule_le_relax loc F (S : Set V))).symm.finrank_eq
  have hstr_dim : Module.finrank K SDStr =
      Module.finrank K (selmerModule locDual ((dualSelmerStructure B F).strictify (S : Set V))) :=
    (comapSubtypeEquiv (selmerModule_strictify_le locDual _ (S : Set V))).symm.finrank_eq
  have hQ_dim : Module.finrank K (Q ⧸ Im) + Module.finrank K Im = Module.finrank K Q :=
    Submodule.finrank_quotient_add_finrank Im
  have hSD_dim : Module.finrank K (SD ⧸ SDStr) + Module.finrank K SDStr = Module.finrank K SD :=
    Submodule.finrank_quotient_add_finrank SDStr
  have hQ_sum : Module.finrank K Q =
      ∑ v ∈ S.attach, Module.finrank K (Hloc v.1 ⧸ F.localCond v.1) := by
    rw [Module.finrank_pi_fintype, Finset.univ_eq_attach]
  linarith
end GreenbergWilesFormulas

/-! ### 4. Singular-Residue Annihilation and Dual Selmer Vanishing at Chebotarev Primes -/

section SpanningDefs
variable {R V Hglob : Type*} {Hloc : V → Type*} [Ring R]
  [AddCommGroup Hglob] [Module R Hglob] [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]

/-- $E \subseteq H_{\mathrm{glob}}$ spans $H_{\mathrm{loc}}(q) / \mathcal{F}(q)$ at $q \in V$. -/
def SpansSingularQuotientAt (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (E : Set Hglob) (q : V) : Prop :=
  Submodule.span R (singularResidueMap loc F q '' E) = ⊤

/-- Definitional unfolding of `Iwasawa.SpansSingularQuotientAt`. -/
theorem spansSingularQuotientAt_def (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (E : Set Hglob) (q : V) :
    SpansSingularQuotientAt loc F E q ↔
      Submodule.span R (singularResidueMap loc F q '' E) = ⊤ := by rfl

@[simp, grind =] theorem spansSingularQuotientAt_iff {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {F : LinearSelmerStructure R Hloc} {E : Set Hglob} {q : V} :
    SpansSingularQuotientAt loc F E q ↔
      Submodule.span R (singularResidueMap loc F q '' E) = ⊤ := by rfl

/-- Singleton spanning criterion at $q$: $R \cdot (\partial_q (\mathrm{loc}_q(\kappa))) = \top$. -/
theorem spansSingularQuotientAt_singleton_iff (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) (κ : Hglob) (q : V) :
    SpansSingularQuotientAt loc F {κ} q ↔ (R ∙ singularResidueMap loc F q κ) = ⊤ := by
  simp [SpansSingularQuotientAt]

/-- Whenever $\mathrm{span}_R(\mathrm{loc}_q(E)) = \top$, $E$ spans the singular quotient at $q$. -/
theorem spansSingularQuotientAt_of_span_loc_eq_top (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) {E : Set Hglob} {q : V}
    (hspan : Submodule.span R (loc q '' E) = ⊤) : SpansSingularQuotientAt loc F E q := by
  rw [SpansSingularQuotientAt, singularResidueMap_def, LinearMap.coe_comp, Set.image_comp,
    ← Submodule.map_span, hspan, Submodule.map_top,
    LinearMap.range_eq_top.mpr (F.localCond q).mkQ_surjective]
end SpanningDefs

/-- Over a field $K$, if $\dim_K(H_{\mathrm{loc}}(q) / \mathcal{F}(q)) = 1$, $\mathrm{loc}_q(\kappa)
\notin \mathcal{F}(q)$ spans the singular quotient at $q$. -/
theorem spansSingularQuotientAt_of_finrank_eq_one
    {K V Hglob : Type*} {Hloc : V → Type*} [Field K] [AddCommGroup Hglob] [Module K Hglob]
    [∀ v, AddCommGroup (Hloc v)] [∀ v, Module K (Hloc v)]
    (loc : ∀ v : V, Hglob →ₗ[K] Hloc v) (F : LinearSelmerStructure K Hloc)
    {q : V} (hdim : Module.finrank K (Hloc q ⧸ F.localCond q) = 1)
    {κ : Hglob} (hκ : loc q κ ∉ F.localCond q) : SpansSingularQuotientAt loc F {κ} q := by
  have : Module.Finite K (Hloc q ⧸ F.localCond q) := Module.finite_of_finrank_pos (by omega)
  have hne : singularResidueMap loc F q κ ≠ 0 := by rwa [Ne, singularResidueMap_eq_zero_iff]
  exact (spansSingularQuotientAt_singleton_iff loc F κ q).mpr
    (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hne, hdim]))

section AnnihilationTheorems
variable {R V D Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
  [CommRing R] [AddCommGroup D] [Module R D]
  [AddCommGroup Hglob] [Module R Hglob] [AddCommGroup HglobDual] [Module R HglobDual]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]
  {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
  {loc : ∀ v : V, Hglob →ₗ[R] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}

/-- **Relative $(A \cup \{q\})$-annihilation.** -/
theorem locDual_eq_zero_of_spansSingularQuotientAt_insert
    (hrec : SatisfiesGlobalReciprocity B loc locDual) {F : LinearSelmerStructure R Hloc}
    (A : Finset V) {q : V} (hsep : (B q).SeparatingRight) {E : Set Hglob}
    (hE : E ⊆ (selmerModule loc (F.relax (insert q (A : Set V))) : Set Hglob))
    (hspan : SpansSingularQuotientAt loc F E q) {s : HglobDual}
    (hs : s ∈ selmerModule locDual ((dualSelmerStructure B F).strictify (A : Set V))) :
    locDual q s = 0 := by
  classical
  rcases mem_selmerModule_strictify_iff.mp hs with ⟨hsF, hsA⟩
  by_cases hqA : q ∈ A
  · exact hsA q hqA
  · let sq : (dualSelmerStructure B F).localCond q := ⟨locDual q s, mem_selmerModule_iff.mp hsF q⟩
    have hker_top : LinearMap.ker ((singularLocalPairing B F q).flip sq) = ⊤ := by
      rw [← top_le_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨κ, hκE, rfl⟩
      have hκ_mem : κ ∈ selmerModule loc (F.relax ((insert q A : Finset V) : Set V)) := by
        simpa using hE hκE
      have hsum := finsum_subset_sum_eq_zero_of_mem_relax_selmerModule hrec (insert q A) hκ_mem hsF
      have hrest : ∑ v ∈ A, B v (loc v κ) (locDual v s) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by rw [hsA v hv, map_zero]
      rw [Finset.sum_insert hqA, hrest, add_zero] at hsum
      exact LinearMap.mem_ker.mpr hsum
    refine congrArg Subtype.val (separatingRight_singularLocalPairing F hsep sq fun w ↦ ?_)
    have hw : w ∈ LinearMap.ker ((singularLocalPairing B F q).flip sq) := by
      rw [hker_top]
      trivial
    exact hw

/-- **Single-prime local annihilation (Rubin 2000, §1.7).** -/
theorem locDual_eq_zero_of_spansSingularQuotientAt
    (hrec : SatisfiesGlobalReciprocity B loc locDual) {F : LinearSelmerStructure R Hloc} {q : V}
    (hsep : (B q).SeparatingRight) {E : Set Hglob}
    (hE : E ⊆ (selmerModule loc (F.relax {q}) : Set Hglob))
    (hspan : SpansSingularQuotientAt loc F E q)
    {s : HglobDual} (hs : s ∈ selmerModule locDual (dualSelmerStructure B F)) : locDual q s = 0 :=
  locDual_eq_zero_of_spansSingularQuotientAt_insert hrec ∅ hsep (by simpa using hE) hspan
    (by simpa using hs)

/-- Under `locDual_eq_zero_of_spansSingularQuotientAt`, $\mathrm{Sel}_{\mathcal{F}^*}$ equals its
strictification at $q$. -/
theorem selmerModule_dual_eq_strictify_of_spansSingularQuotientAt
    (hrec : SatisfiesGlobalReciprocity B loc locDual) {F : LinearSelmerStructure R Hloc} {q : V}
    (hsep : (B q).SeparatingRight) {E : Set Hglob}
    (hE : E ⊆ (selmerModule loc (F.relax {q}) : Set Hglob))
    (hspan : SpansSingularQuotientAt loc F E q) :
    selmerModule locDual (dualSelmerStructure B F) =
      selmerModule locDual ((dualSelmerStructure B F).strictify {q}) :=
  le_antisymm (fun _ hs ↦ mem_selmerModule_strictify_iff.mpr ⟨hs, fun _ hv ↦
    (Set.mem_singleton_iff.mp hv).symm ▸
      locDual_eq_zero_of_spansSingularQuotientAt hrec hsep hE hspan hs⟩)
    (selmerModule_strictify_le locDual (dualSelmerStructure B F) {q})

/-- **Inductive Kolyvagin chain annihilation (Rubin 2000, Theorem 2.2.2).** -/
theorem locDual_eq_zero_of_kolyvagin_chain
    (hrec : SatisfiesGlobalReciprocity B loc locDual) {F : LinearSelmerStructure R Hloc} {m : ℕ}
    (q : Fin m → V) (E : Fin m → Set Hglob) (hsep : ∀ i : Fin m, (B (q i)).SeparatingRight)
    (hE : ∀ i : Fin m, E i ⊆
      (selmerModule loc (F.relax (q '' {j : Fin m | j ≤ i})) : Set Hglob))
    (hspan : ∀ i : Fin m, SpansSingularQuotientAt loc F (E i) (q i))
    {s : HglobDual} (hs : s ∈ selmerModule locDual (dualSelmerStructure B F)) (i : Fin m) :
    locDual (q i) s = 0 := by
  classical
  obtain ⟨k, hk⟩ := i
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let idx : Fin m := ⟨k, hk⟩
    let A : Finset V := (Finset.univ.filter fun j : Fin m ↦ j.1 < k).image q
    have hsA : s ∈ selmerModule locDual ((dualSelmerStructure B F).strictify (A : Set V)) :=
      mem_selmerModule_strictify_iff.mpr ⟨hs, fun v hv ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, hj, rfl⟩
        exact ih j.1 (Finset.mem_filter.mp hj).2 j.2⟩
    have hset : q '' {j : Fin m | j ≤ idx} = insert (q idx) (A : Set V) := by
      ext v
      simp only [Set.mem_image, Set.mem_insert_iff, Finset.coe_image, Finset.coe_filter,
        Finset.mem_univ, true_and, A]
      refine ⟨fun ⟨j, (hjle : j ≤ idx), hv⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_lt_of_le (Fin.le_def.mp hjle) with hjk | hjlt
        · exact Or.inl (hv.symm.trans (congrArg q (Fin.ext hjk)))
        · exact Or.inr ⟨j, hjlt, hv⟩
      · rcases h with rfl | ⟨j, hjlt, rfl⟩
        · exact ⟨idx, show idx ≤ idx from le_rfl, rfl⟩
        · exact ⟨j, Fin.le_def.mpr hjlt.le, rfl⟩
    exact locDual_eq_zero_of_spansSingularQuotientAt_insert hrec A (hsep idx)
      (hset ▸ hE idx) (hspan idx) hsA

/-- **Dual Selmer vanishing from Euler-system spanning at Chebotarev primes.** -/
theorem selmerModule_dual_eq_bot_of_chebotarev_spanning
    (hrec : SatisfiesGlobalReciprocity B loc locDual) {F : LinearSelmerStructure R Hloc}
    {P : Set V} (hsep : ∀ q ∈ P, (B q).SeparatingRight)
    (hspan : ∀ q ∈ P, ∃ E ⊆ (selmerModule loc (F.relax {q}) : Set Hglob),
      SpansSingularQuotientAt loc F E q)
    (hdetect : ∀ s ∈ selmerModule locDual (dualSelmerStructure B F),
      (∀ q ∈ P, locDual q s = 0) → s = 0) :
    selmerModule locDual (dualSelmerStructure B F) = ⊥ := by
  rw [eq_bot_iff]
  intro s hs
  rw [Submodule.mem_bot]
  refine hdetect s hs fun q hq ↦ ?_
  rcases hspan q hq with ⟨E, hE, hEq⟩
  exact locDual_eq_zero_of_spansSingularQuotientAt hrec (hsep q hq) hE hEq hs

/-- **Two-stage $(p, \mathcal{P})$ Euler-system dual Selmer vanishing.** -/
theorem selmerModule_dual_eq_bot_of_base_and_chebotarev_spanning
    (hrec : SatisfiesGlobalReciprocity B loc locDual) {F : LinearSelmerStructure R Hloc}
    {p : V} {P : Set V} (hsep_p : (B p).SeparatingRight) {Ep : Set Hglob}
    (hEp : Ep ⊆ (selmerModule loc (F.relax {p}) : Set Hglob))
    (hspan_p : SpansSingularQuotientAt loc F Ep p) (hsep : ∀ q ∈ P, (B q).SeparatingRight)
    (hspan : ∀ q ∈ P, ∃ Eq ⊆ (selmerModule loc (F.relax ({p, q} : Set V)) : Set Hglob),
      SpansSingularQuotientAt loc F Eq q)
    (hdetect : ∀ s ∈ selmerModule locDual ((dualSelmerStructure B F).strictify {p}),
      (∀ q ∈ P, locDual q s = 0) → s = 0) :
    selmerModule locDual (dualSelmerStructure B F) = ⊥ := by
  rw [eq_bot_iff]
  intro s hs
  rw [Submodule.mem_bot]
  have hsp : s ∈ selmerModule locDual ((dualSelmerStructure B F).strictify {p}) := by
    rwa [← selmerModule_dual_eq_strictify_of_spansSingularQuotientAt hrec hsep_p hEp hspan_p]
  refine hdetect s hsp fun q hq ↦ ?_
  rcases hspan q hq with ⟨Eq, hEq, hspan_q⟩
  have hpair_eq : insert q (({p} : Finset V) : Set V) = ({p, q} : Set V) := by
    ext v
    simp [or_comm]
  exact locDual_eq_zero_of_spansSingularQuotientAt_insert hrec {p} (hsep q hq)
    (by rwa [hpair_eq]) hspan_q (by simpa using hsp)

/-- **Class-by-class Kolyvagin-chain dual Selmer vanishing.** -/
theorem selmerModule_dual_eq_bot_of_kolyvagin_chains
    (hrec : SatisfiesGlobalReciprocity B loc locDual) {F : LinearSelmerStructure R Hloc}
    (hchains : ∀ s ∈ selmerModule locDual (dualSelmerStructure B F), s ≠ 0 →
      ∃ (m : ℕ) (hm : 0 < m) (q : Fin m → V) (E : Fin m → Set Hglob),
        (∀ i : Fin m, (B (q i)).SeparatingRight) ∧
        (∀ i : Fin m, E i ⊆
          (selmerModule loc (F.relax (q '' {j : Fin m | j ≤ i})) : Set Hglob)) ∧
        (∀ i : Fin m, SpansSingularQuotientAt loc F (E i) (q i)) ∧
        locDual (q ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) s ≠ 0) :
    selmerModule locDual (dualSelmerStructure B F) = ⊥ := by
  rw [eq_bot_iff]
  intro s hs
  rw [Submodule.mem_bot]
  by_contra hs0
  rcases hchains s hs hs0 with ⟨m, hm, q, E, hsep, hE, hspan, hne⟩
  exact hne (locDual_eq_zero_of_kolyvagin_chain hrec q E hsep hE hspan hs
    ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
end AnnihilationTheorems

/-! ### 5. Sharpness Counterexample at a Single Non-Orthogonal Place and Joint Benchmarks -/

section SharpnessAndBenchmarks
private def threePlaceLocPrimal (R : Type*) [CommRing R] : ∀ _ : Fin 3, (R × R) →ₗ[R] (R × R)
  | 0 => LinearMap.prod (LinearMap.fst R R R) 0
  | 1 => LinearMap.prod 0 (LinearMap.snd R R R)
  | 2 => LinearMap.prod (LinearMap.snd R R R) (LinearMap.fst R R R)

private def threePlaceLocDual (R : Type*) [CommRing R] : ∀ _ : Fin 3, R →ₗ[R] (R × R)
  | 0 => LinearMap.prod 0 LinearMap.id
  | 1 => LinearMap.prod LinearMap.id 0
  | 2 => LinearMap.prod LinearMap.id LinearMap.id

private def threePlaceSelmerF (R : Type*) [CommRing R] :
    LinearSelmerStructure R (fun _ : Fin 3 ↦ R × R) where
  localCond
    | 0 => LinearMap.ker (LinearMap.fst R R R)
    | 1 => LinearMap.ker (LinearMap.snd R R R)
    | 2 => LinearMap.ker (LinearMap.fst R R R)

private def threePlaceSelmerG (R : Type*) [CommRing R] :
    LinearSelmerStructure R (fun _ : Fin 3 ↦ R × R) where
  localCond
    | 0 => LinearMap.ker (LinearMap.fst R R R)
    | 1 => LinearMap.ker (LinearMap.snd R R R)
    | 2 => R ∙ ((1 : R), (1 : R))

private lemma ker_fst_orthogonal_symplectic (R : Type*) [CommRing R] (v : Fin 3) :
    (LinearMap.ker (LinearMap.fst R R R)).orthogonalBilin
      (symplecticLocalPairing (fun _ : Fin 3 ↦ (1 : R)) v) =
      LinearMap.ker (LinearMap.fst R R R) := by
  ext ⟨y₁, y₂⟩
  refine ⟨fun hy ↦ by simpa using Submodule.mem_orthogonalBilin.mp hy (0, 1) rfl, fun hy ↦
    Submodule.mem_orthogonalBilin.mpr fun ⟨x₁, x₂⟩ hx ↦ ?_⟩
  rw [show x₁ = 0 from hx, show y₁ = 0 from hy]
  simp

private lemma ker_snd_orthogonal_symplectic (R : Type*) [CommRing R] (v : Fin 3) :
    (LinearMap.ker (LinearMap.snd R R R)).orthogonalBilin
      (symplecticLocalPairing (fun _ : Fin 3 ↦ (1 : R)) v) =
      LinearMap.ker (LinearMap.snd R R R) := by
  ext ⟨y₁, y₂⟩
  refine ⟨fun hy ↦ by simpa using Submodule.mem_orthogonalBilin.mp hy (1, 0) rfl, fun hy ↦
    Submodule.mem_orthogonalBilin.mpr fun ⟨x₁, x₂⟩ hx ↦ ?_⟩
  rw [show x₂ = 0 from hx, show y₂ = 0 from hy]
  simp

private lemma isLagrangian_threePlaceSelmerF (R : Type*) [CommRing R] :
    (threePlaceSelmerF R).IsLagrangian (symplecticLocalPairing (fun _ : Fin 3 ↦ (1 : R))) := by
  refine LinearSelmerStructure.isLagrangian_iff.mpr (LinearSelmerStructure.ext (funext fun v ↦ ?_))
  fin_cases v
  · exact (ker_fst_orthogonal_symplectic R 0).symm
  · exact (ker_snd_orthogonal_symplectic R 1).symm
  · exact (ker_fst_orthogonal_symplectic R 2).symm

private lemma isLagrangian_threePlaceSelmerG (R : Type*) [CommRing R] :
    (threePlaceSelmerG R).IsLagrangian (symplecticLocalPairing (fun _ : Fin 3 ↦ (1 : R))) := by
  refine LinearSelmerStructure.isLagrangian_iff.mpr (LinearSelmerStructure.ext (funext fun v ↦ ?_))
  fin_cases v
  · exact (ker_fst_orthogonal_symplectic R 0).symm
  · exact (ker_snd_orthogonal_symplectic R 1).symm
  · ext ⟨y₁, y₂⟩
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · rcases Submodule.mem_span_singleton.mp hy with ⟨c, hc⟩
      rw [← hc, mem_dualSelmerStructure_localCond_iff]
      rintro ⟨x₁, x₂⟩ hx
      rcases Submodule.mem_span_singleton.mp hx with ⟨a, ha⟩
      rw [← ha]
      simp [mul_comm]
    · have h11 := (mem_dualSelmerStructure_localCond_iff _ _ (2 : Fin 3)).mp hy (1, 1)
        (Submodule.mem_span_singleton_self _)
      simp only [symplecticLocalPairing_apply, one_mul, sub_eq_zero] at h11
      exact Submodule.mem_span_singleton.mpr ⟨y₁, by simp [h11]⟩

private lemma spans_threePlaceSelmerF_zero {R Hglob : Type*} [CommRing R]
    [AddCommGroup Hglob] [Module R Hglob] (loc : ∀ _ : Fin 3, Hglob →ₗ[R] (R × R))
    (κ : Hglob) (hκ : (loc 0 κ).1 = 1) :
    SpansSingularQuotientAt loc (threePlaceSelmerF R) {κ} 0 := by
  refine (spansSingularQuotientAt_singleton_iff _ _ _ _).mpr (eq_top_iff.mpr fun q _ ↦ ?_)
  obtain ⟨⟨a, b⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
  rw [singularResidueMap_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  change a * (loc 0 κ).1 - a = 0
  rw [hκ, mul_one, sub_self]

/-- **Sharpness counterexample when local orthogonality fails at a single place.** -/
theorem single_place_nonorthogonal_counterexample (R : Type*) [CommRing R] [Nontrivial R] :
    let B := symplecticLocalPairing (fun _ : Fin 3 ↦ (1 : R))
    ∃ (loc : ∀ _ : Fin 3, (R × R) →ₗ[R] (R × R)) (locDual : ∀ _ : Fin 3, R →ₗ[R] (R × R))
      (F G : LinearSelmerStructure R (fun _ : Fin 3 ↦ R × R)) (κ : R × R) (s : R),
      (SatisfiesGlobalReciprocity B loc locDual ∧ F.IsLagrangian B ∧ G.IsLagrangian B) ∧
      ((∀ v : Fin 3, v ≠ 2 → G.localCond v = (dualSelmerStructure B F).localCond v) ∧
        G.localCond 2 ≠ (dualSelmerStructure B F).localCond 2) ∧
      (κ ∈ selmerModule loc (F.relax {0}) ∧ SpansSingularQuotientAt loc F {κ} 0 ∧
        Function.Injective (locDual 0)) ∧
      (s ∈ selmerModule locDual G ∧ s ≠ 0 ∧ locDual 0 s ≠ 0 ∧ B 0 (loc 0 κ) (locDual 0 s) = 1) := by
  let B := symplecticLocalPairing (fun _ : Fin 3 ↦ (1 : R))
  refine ⟨threePlaceLocPrimal R, threePlaceLocDual R, threePlaceSelmerF R, threePlaceSelmerG R,
    (1, 0), 1, ⟨fun ⟨u, w⟩ r ↦ ⟨Set.toFinite _, ?_⟩, isLagrangian_threePlaceSelmerF R,
      isLagrangian_threePlaceSelmerG R⟩, ⟨?_, ?_⟩, ⟨mem_selmerModule_relax_iff.mpr fun v hv ↦ ?_,
      spans_threePlaceSelmerF_zero _ _ rfl, fun _ _ h ↦ by simpa [threePlaceLocDual] using h⟩,
    ⟨mem_selmerModule_iff.mpr fun v ↦ ?_, one_ne_zero,
      fun h0 ↦ one_ne_zero (congrArg Prod.snd h0),
      by simp [threePlaceLocPrimal, threePlaceLocDual]⟩⟩
  · rw [finsum_eq_sum_of_fintype, Fin.sum_univ_three]
    simp [threePlaceLocPrimal, threePlaceLocDual]
    ring
  · intro v hv
    rw [← (isLagrangian_threePlaceSelmerF R : threePlaceSelmerF R = dualSelmerStructure B _)]
    fin_cases v
    · rfl
    · rfl
    · exact absurd rfl hv
  · rw [← (isLagrangian_threePlaceSelmerF R : threePlaceSelmerF R = dualSelmerStructure B _)]
    intro heq
    have hmem : ((1 : R), (1 : R)) ∈ (threePlaceSelmerG R).localCond 2 :=
      Submodule.mem_span_singleton_self ((1 : R), (1 : R))
    rw [heq] at hmem
    exact one_ne_zero hmem
  · fin_cases v
    · exact absurd (Set.mem_singleton (0 : Fin 3)) hv
    · rfl
    · rfl
  · fin_cases v
    · rfl
    · rfl
    · exact Submodule.mem_span_singleton_self ((1 : R), (1 : R))

/-- Specialization of `single_place_nonorthogonal_counterexample` over $\mathbb{Z}/p\mathbb{Z}$. -/
theorem single_place_nonorthogonal_counterexample_zmod (p : ℕ) [Fact p.Prime] :
    let B := symplecticLocalPairing (fun _ : Fin 3 ↦ (1 : ZMod p))
    ∃ (loc : ∀ _ : Fin 3, (ZMod p × ZMod p) →ₗ[ZMod p] (ZMod p × ZMod p))
      (locDual : ∀ _ : Fin 3, ZMod p →ₗ[ZMod p] (ZMod p × ZMod p))
      (F G : LinearSelmerStructure (ZMod p) (fun _ : Fin 3 ↦ ZMod p × ZMod p))
      (κ : ZMod p × ZMod p) (s : ZMod p),
      SatisfiesGlobalReciprocity B loc locDual ∧
        (∀ v : Fin 3, v ≠ 2 → G.localCond v = (dualSelmerStructure B F).localCond v) ∧
        κ ∈ selmerModule loc (F.relax {0}) ∧ SpansSingularQuotientAt loc F {κ} 0 ∧
        s ∈ selmerModule locDual G ∧ s ≠ 0 ∧ B 0 (loc 0 κ) (locDual 0 s) ≠ 0 := by
  obtain ⟨loc, locDual, F, G, κ, s, ⟨hrec, _, _⟩, ⟨horth, _⟩, ⟨hκ, hspan, _⟩, ⟨hs, hs0, _, hB1⟩⟩ :=
    single_place_nonorthogonal_counterexample (ZMod p)
  exact ⟨loc, locDual, F, G, κ, s, hrec, horth, hκ, hspan, hs, hs0, hB1.symm ▸ one_ne_zero⟩

/-- Specialization of `single_place_nonorthogonal_counterexample` over $\mathbb{Z}$. -/
theorem single_place_nonorthogonal_counterexample_int :
    let B := symplecticLocalPairing (fun _ : Fin 3 ↦ (1 : ℤ))
    ∃ (loc : ∀ _ : Fin 3, (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) (locDual : ∀ _ : Fin 3, ℤ →ₗ[ℤ] (ℤ × ℤ))
      (F G : LinearSelmerStructure ℤ (fun _ : Fin 3 ↦ ℤ × ℤ)) (κ : ℤ × ℤ) (s : ℤ),
      SatisfiesGlobalReciprocity B loc locDual ∧
        (∀ v : Fin 3, v ≠ 2 → G.localCond v = (dualSelmerStructure B F).localCond v) ∧
        κ ∈ selmerModule loc (F.relax {0}) ∧ SpansSingularQuotientAt loc F {κ} 0 ∧
        s ∈ selmerModule locDual G ∧ s ≠ 0 ∧ B 0 (loc 0 κ) (locDual 0 s) = 1 := by
  obtain ⟨loc, locDual, F, G, κ, s, ⟨hrec, _, _⟩, ⟨horth, _⟩, ⟨hκ, hspan, _⟩, ⟨hs, hs0, _, hB1⟩⟩ :=
    single_place_nonorthogonal_counterexample ℤ
  exact ⟨loc, locDual, F, G, κ, s, hrec, horth, hκ, hspan, hs, hs0, hB1⟩

private def benchmarkLocPrimal (p : ℕ) : ∀ _ : Fin 3, ZMod p →ₗ[ZMod p] (ZMod p × ZMod p)
  | 0 => LinearMap.prod LinearMap.id 0
  | 1 => 0
  | 2 => LinearMap.prod 0 LinearMap.id

private def benchmarkLocDual (p : ℕ) : ∀ _ : Fin 3, ZMod p →ₗ[ZMod p] (ZMod p × ZMod p)
  | 0 => LinearMap.prod 0 LinearMap.id
  | 1 => 0
  | 2 => LinearMap.prod LinearMap.id 0

/-- **Concrete joint non-vacuity benchmark over $\mathbb{Z}/p\mathbb{Z}$.** -/
theorem joint_poitouTate_greenbergWiles_chebotarev_zmod (p : ℕ) [hp : Fact p.Prime] :
    let B := symplecticLocalPairing (fun _ : Fin 3 ↦ (1 : ZMod p))
    let S0 : Finset (Fin 3) := {0}
    ∃ (loc locDual : ∀ _ : Fin 3, ZMod p →ₗ[ZMod p] (ZMod p × ZMod p))
      (F : LinearSelmerStructure (ZMod p) (fun _ : Fin 3 ↦ ZMod p × ZMod p)) (κ : ZMod p),
      SatisfiesGlobalReciprocity B loc locDual ∧ F.IsLagrangian B ∧
        LinearMap.ker (poitouTatePairing B locDual F S0) ≤
          LinearMap.range (relaxObstructionMap loc F (S0 : Set (Fin 3))) ∧
        Nat.card (selmerModule loc (F.relax (S0 : Set (Fin 3)))) = p ∧
        SpansSingularQuotientAt loc F {κ} 0 ∧
        selmerModule locDual (dualSelmerStructure B F) = ⊥ := by
  let B := symplecticLocalPairing (fun _ : Fin 3 ↦ (1 : ZMod p))
  let S0 : Finset (Fin 3) := {0}
  let loc := benchmarkLocPrimal p
  let locDual := benchmarkLocDual p
  let F := threePlaceSelmerF (ZMod p)
  have hrec : SatisfiesGlobalReciprocity B loc locDual := fun u s ↦ ⟨Set.toFinite _, by
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_three]
    simp [B, loc, locDual, benchmarkLocPrimal, benchmarkLocDual]⟩
  have hrelax_top : selmerModule loc (F.relax (S0 : Set (Fin 3))) = ⊤ := by
    refine eq_top_iff.mpr fun u _ ↦ mem_selmerModule_relax_iff.mpr fun v hv ↦ ?_
    fin_cases v
    · exact absurd (Finset.mem_coe.mpr (Finset.mem_singleton_self (0 : Fin 3))) hv
    · rfl
    · rfl
  have hexact : LinearMap.ker (poitouTatePairing B locDual F S0) ≤
      LinearMap.range (relaxObstructionMap loc F (S0 : Set (Fin 3))) := fun z _ ↦ by
    obtain ⟨⟨a, b⟩, ha⟩ := Submodule.Quotient.mk_surjective _ (z ⟨0, Finset.mem_singleton_self 0⟩)
    refine ⟨⟨a, hrelax_top.symm ▸ Submodule.mem_top⟩, funext fun v ↦ ?_⟩
    have hv : v = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext (Finset.mem_singleton.mp v.2)
    rw [hv, ← ha]
    exact (Submodule.Quotient.eq (F.localCond 0)).mpr (sub_self a)
  have hcard : Nat.card (selmerModule loc (F.relax (S0 : Set (Fin 3)))) = p := by
    rw [hrelax_top, Nat.card_congr (Submodule.topEquiv (R := ZMod p) (M := ZMod p)).toEquiv,
      Nat.card_zmod]
  have hspan := spans_threePlaceSelmerF_zero loc (1 : ZMod p) rfl
  have hbot : selmerModule locDual (dualSelmerStructure B F) = ⊥ := by
    refine selmerModule_dual_eq_bot_of_chebotarev_spanning (P := (S0 : Set (Fin 3))) hrec
      (fun _ _ ↦ separatingRight_symplecticLocalPairing isUnit_one) (fun q hq ↦ ?_)
      (fun s _ hs0 ↦ by simpa [locDual, benchmarkLocDual] using hs0 0 (Finset.mem_singleton_self 0))
    rw [Finset.mem_singleton.mp hq]
    have hS0 : ({0} : Set (Fin 3)) = (S0 : Set (Fin 3)) := by simp [S0]
    exact ⟨{(1 : ZMod p)}, hS0.symm ▸ hrelax_top.symm ▸ Set.subset_univ _, hspan⟩
  exact ⟨loc, locDual, F, 1, hrec, isLagrangian_threePlaceSelmerF (ZMod p), hexact, hcard, hspan,
    hbot⟩
end SharpnessAndBenchmarks

end PaperLib.Iwasawa
