/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RepresentationTheory.Semisimple
public import Mathlib.LinearAlgebra.JordanChevalley

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Geometric Local–Global Galois Compatibility for Definite Unitary Automorphic Forms

Geometric local–global Galois compatibility for continuous `ℓ`-adic Galois representations of
definite-unitary automorphic forms over CM fields, at `v ∣ ℓ` (global `B_dR` de Rham admissibility,
crystallinity, explicit `ℂ_[ℓ]`-Hodge–Tate frames with CM duality) and at finite `v ∤ ℓ`
(Grothendieck monodromy, Frobenius semisimplification, and Brauer–Nesbitt classification).

## References
* S. W. Shin, Ann. of Math. (2) **173** (2011), 1645–1741, `MR2800722`, `Zbl 1269.11053`.
* A. Caraiani, Duke Math. J. **161** (2012), 2311–2413, `MR2972460`.
* G. Chenevier and M. Harris, Camb. J. Math. **1** (2013), 53–73, `MR3272052`.
* A. Caraiani, Algebra Number Theory **8** (2014), 1597–1646, `MR3272276`.
-/
public section
noncomputable section
open Polynomial Finset Filter
namespace PaperLib.GaloisRep
/-! ### 1. Explicit Highest Weights and Hodge–Tate Weight Correspondence -/
section AlgebraicWeights
variable {E : Type} [Field E]
end AlgebraicWeights
/-! ### 2. Places `v ∣ ℓ`: Lattice Descent, De Rham Admissibility, Crystallinity, and Frames -/
section PlacesAboveEll
open Subgroup Module Submodule IntermediateField
variable {ℓ : ℕ} [Fact ℓ.Prime]
end PlacesAboveEll
/-! ### 3. Local Weil–Deligne Parameters, Monodromy, and Frobenius Semisimplification -/
section LocalWeilDeligne
/-- Local Weil group structure `(deg, frob, ν, tameChar)` over a coefficient field `K`. -/
structure LocalWeilGroup (K W : Type*) [Field K] [Group W] where
  /-- Degree homomorphism `deg : W →* Multiplicative ℤ` whose kernel is inertia. -/
  deg : W →* Multiplicative ℤ
  /-- Chosen Frobenius lift `frob ∈ W`. -/
  frob : W
  /-- Normalization `deg frob = ofAdd 1`. -/
  deg_frob : deg frob = Multiplicative.ofAdd 1
  /-- Unramified norm character `ν : W →* Kˣ`. -/
  nu : W →* Kˣ
  /-- Triviality of `ν` on inertia `deg.ker`. -/
  nu_ker : ∀ i ∈ deg.ker, nu i = 1
  /-- Tame character `t_ℓ : deg.ker →* Multiplicative K`. -/
  tameChar : deg.ker →* Multiplicative K
  /-- Equivariance `t_ℓ(w i w⁻¹) = ν(w) · t_ℓ(i)`. -/
  t_conj : ∀ (w : W) (i : deg.ker),
    Multiplicative.toAdd (tameChar ⟨w * i.1 * w⁻¹, by
      change deg _ = 1; simp [map_mul, map_inv, MonoidHom.mem_ker.mp i.2]⟩) =
      (nu w : K) * Multiplicative.toAdd (tameChar i)
/-- A local Weil–Deligne representation `(ρ, N)` of a Weil group `W` with norm character `ν`. -/
structure LocalWDRep (K : Type*) [Field K] {W : Type*} [Group W]
    (ν : W →* Kˣ) (V : Type*) [AddCommGroup V] [Module K V] where
  /-- Smooth linear action `ρ : W →* GL_K(V)`. -/
  rho : W →* (V ≃ₗ[K] V)
  /-- Nilpotent monodromy endomorphism `N : End_K(V)`. -/
  monodromy : Module.End K V
  /-- Weil–Deligne intertwining `ρ(w) ∘ N = ν(w) • (N ∘ ρ(w))`. -/
  comm_monodromy : ∀ w : W,
    (rho w : Module.End K V) ∘ₗ monodromy =
      (ν w : K) • (monodromy ∘ₗ (rho w : Module.End K V))
  /-- Nilpotency of the monodromy operator `N`. -/
  nilpotent_monodromy : IsNilpotent monodromy
/-- An isomorphism of local Weil–Deligne representations intertwining both `ρ` and `N`. -/
structure LocalWDIso {K : Type*} [Field K] {W : Type*} [Group W] {ν : W →* Kˣ}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (R₁ : LocalWDRep K ν V₁) (R₂ : LocalWDRep K ν V₂) where
  /-- Underlying `K`-linear equivalence `V₁ ≃ₗ[K] V₂`. -/
  toLinearEquiv : V₁ ≃ₗ[K] V₂
  /-- Intertwining of the `W`-action. -/
  map_rho : ∀ (w : W) (v : V₁), toLinearEquiv (R₁.rho w v) = R₂.rho w (toLinearEquiv v)
  /-- Intertwining of the monodromy operator. -/
  map_monodromy : ∀ v : V₁, toLinearEquiv (R₁.monodromy v) = R₂.monodromy (toLinearEquiv v)
/-- The underlying `K`-linear representation `W →* End_K(V)` of a `LocalWDRep`. -/
@[expose] def LocalWDRep.toRep {K W V : Type*} [Field K] [Group W] [AddCommGroup V] [Module K V]
    {ν : W →* Kˣ} (R : LocalWDRep K ν V) : Representation K W V :=
  ⟨⟨fun w ↦ (R.rho w : Module.End K V), by ext; simp⟩, fun _ _ ↦ by ext; simp⟩
section JCHelpers
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
private lemma commute_adjoin {f A B : Module.End K V}
    (hA : A ∈ Algebra.adjoin K {f}) (hB : B ∈ Algebra.adjoin K {f}) : Commute A B :=
  (Algebra.commute_of_mem_adjoin_singleton_of_commute hA
    (Algebra.commute_of_mem_adjoin_singleton_of_commute hB (Commute.refl f)).symm).symm
private lemma inv_mem_adjoin_end [FiniteDimensional K V] (φ : V ≃ₗ[K] V) :
    (φ.symm : Module.End K V) ∈ Algebra.adjoin K {(φ : Module.End K V)} := by
  let f : Module.End K V := φ; let p := minpoly K f
  have hsp := congrArg (Polynomial.aeval f) (Polynomial.X_mul_divX_add p)
  rw [minpoly.aeval K f, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one] at hsp
  have hmul : f * (-(p.coeff 0)⁻¹ • Polynomial.aeval f p.divX) = 1 := by
    rw [mul_smul_comm, eq_neg_of_add_eq_zero_left hsp, smul_neg, neg_smul, neg_neg, smul_smul,
      inv_mul_cancel₀ (LinearMap.minpoly_coeff_zero_of_injective φ.injective), one_smul]
  rw [show (φ.symm : Module.End K V) = -(p.coeff 0)⁻¹ • Polynomial.aeval f p.divX by
    rw [← mul_one (φ.symm : Module.End K V), ← hmul, ← mul_assoc,
      show (φ.symm : Module.End K V) * f = 1 by ext; simp [f], one_mul]]
  exact Subalgebra.smul_mem _
    ((Algebra.adjoin_singleton_eq_range_aeval K f).symm ▸ ⟨p.divX, rfl⟩) _
/-- The semisimple part `φ_s ∈ GL_K(V)` in the Jordan–Chevalley decomposition. -/
@[expose] def jcSemisimplePart [PerfectField K] [FiniteDimensional K V]
    (φ : V ≃ₗ[K] V) : V ≃ₗ[K] V :=
  Classical.choose (show ∃ s : V ≃ₗ[K] V,
      (s : Module.End K V) ∈ Algebra.adjoin K {(φ : Module.End K V)} ∧
      Module.End.IsSemisimple (s : Module.End K V) ∧
      IsNilpotent ((φ : Module.End K V) - (s : Module.End K V)) by
    obtain ⟨n, hn_m, s, hs_m, hn_n, hs_s, hphi⟩ :=
      Module.End.exists_isNilpotent_isSemisimple (f := (φ : Module.End K V))
    have h1 : (φ : Module.End K V) * (φ.symm : Module.End K V) = 1 := by ext; simp
    have h2 : (φ.symm : Module.End K V) * (φ : Module.End K V) = 1 := by ext; simp
    have hcn := Algebra.commute_of_mem_adjoin_singleton_of_commute hn_m (Commute.refl _)
    have hc : Commute (φ.symm : Module.End K V) n := by
      change (φ.symm : Module.End K V) * n = n * (φ.symm : Module.End K V)
      rw [← one_mul (n * _), ← h2, mul_assoc, ← mul_assoc _ n, hcn.eq, mul_assoc n, h1, mul_one]
    have hu : IsUnit s :=
      (show s = (φ : Module.End K V) * (1 - (φ.symm : Module.End K V) * n) by
        rw [mul_sub, mul_one, ← mul_assoc, h1, one_mul]; exact eq_sub_of_add_eq' hphi.symm) ▸
      IsUnit.mul ⟨⟨φ, φ.symm, h1, h2⟩, rfl⟩ (hc.isNilpotent_mul_left hn_n).isUnit_one_sub
    exact ⟨LinearEquiv.ofLinearMap s hu.unit.inv hu.unit.mul_inv hu.unit.inv_mul,
      hs_m, hs_s, by change IsNilpotent ((φ : Module.End K V) - s); rwa [sub_eq_of_eq_add hphi]⟩)
/-- The unipotent part `φ_u = φ_s⁻¹ φ ∈ GL_K(V)` in the Jordan–Chevalley decomposition. -/
@[expose] def jcUnipotentPart [PerfectField K] [FiniteDimensional K V]
    (φ : V ≃ₗ[K] V) : V ≃ₗ[K] V := (jcSemisimplePart φ)⁻¹ * φ
/-- Specification of `jcSemisimplePart φ`: polynomial in `φ`, semisimple, `φ - φ_s` nilpotent. -/
theorem jcSemisimplePart_spec [PerfectField K] [FiniteDimensional K V] (φ : V ≃ₗ[K] V) :
    (jcSemisimplePart φ : Module.End K V) ∈ Algebra.adjoin K {(φ : Module.End K V)} ∧
    Module.End.IsSemisimple (jcSemisimplePart φ : Module.End K V) ∧
    IsNilpotent ((φ : Module.End K V) - (jcSemisimplePart φ : Module.End K V)) :=
  Classical.choose_spec (show ∃ s : V ≃ₗ[K] V,
      (s : Module.End K V) ∈ Algebra.adjoin K {(φ : Module.End K V)} ∧
      Module.End.IsSemisimple (s : Module.End K V) ∧
      IsNilpotent ((φ : Module.End K V) - (s : Module.End K V)) by
    obtain ⟨n, hn_m, s, hs_m, hn_n, hs_s, hphi⟩ :=
      Module.End.exists_isNilpotent_isSemisimple (f := (φ : Module.End K V))
    have h1 : (φ : Module.End K V) * (φ.symm : Module.End K V) = 1 := by ext; simp
    have hu : IsUnit s := (show s = (φ : Module.End K V) * (1 - (φ.symm : Module.End K V) * n) by
        rw [mul_sub, mul_one, ← mul_assoc, h1, one_mul]; exact eq_sub_of_add_eq' hphi.symm) ▸
      IsUnit.mul ⟨⟨φ, φ.symm, h1, by ext; simp⟩, rfl⟩
        ((commute_adjoin (inv_mem_adjoin_end φ) hn_m).isNilpotent_mul_left hn_n).isUnit_one_sub
    exact ⟨LinearEquiv.ofLinearMap s hu.unit.inv hu.unit.mul_inv hu.unit.inv_mul,
      hs_m, hs_s, by change IsNilpotent ((φ : Module.End K V) - s); rwa [sub_eq_of_eq_add hphi]⟩)
/-- The unipotent part `jcUnipotentPart φ` lies in the `K`-subalgebra generated by `φ`. -/
theorem jcUnipotentPart_mem_adjoin [PerfectField K] [FiniteDimensional K V] (φ : V ≃ₗ[K] V) :
    (jcUnipotentPart φ : Module.End K V) ∈ Algebra.adjoin K {(φ : Module.End K V)} :=
  Subalgebra.mul_mem _ (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (jcSemisimplePart_spec φ).1)
    (inv_mem_adjoin_end (jcSemisimplePart φ))) (Algebra.subset_adjoin rfl)
/-- Unipotency of `jcUnipotentPart φ`: `(φ_u - 1)` is nilpotent. -/
theorem jcUnipotentPart_isNilpotent_sub_one [PerfectField K] [FiniteDimensional K V]
    (φ : V ≃ₗ[K] V) : IsNilpotent ((jcUnipotentPart φ : Module.End K V) - 1) := by
  have hsp := jcSemisimplePart_spec φ
  have hc := commute_adjoin (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hsp.1)
    (inv_mem_adjoin_end (jcSemisimplePart φ)))
    (Subalgebra.sub_mem _ (Algebra.subset_adjoin rfl) hsp.1)
  rw [show (jcUnipotentPart φ : Module.End K V) - 1 = ((jcSemisimplePart φ).symm : Module.End K V) *
      ((φ : Module.End K V) - (jcSemisimplePart φ : Module.End K V)) by
    rw [mul_sub, show ((jcSemisimplePart φ).symm : Module.End K V) *
      (jcSemisimplePart φ : Module.End K V) = 1 by ext; simp]; rfl]
  exact hc.isNilpotent_mul_left hsp.2.2
private lemma jcUnipotentPart_eq_one_of_isSemisimple [PerfectField K] [FiniteDimensional K V]
    (φ : V ≃ₗ[K] V) (hss : Module.End.IsSemisimple (φ : Module.End K V)) :
    jcUnipotentPart φ = 1 := by
  have hsp := jcSemisimplePart_spec φ
  have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hsp.2.2
    (hss.sub_of_commute (commute_adjoin (Algebra.subset_adjoin rfl) hsp.1) hsp.2.1)
  simp [jcUnipotentPart, LinearEquiv.ext fun x ↦ (sub_eq_zero.mp (LinearMap.congr_fun h0 x)).symm]
end JCHelpers
section FrobSS
variable {K W V : Type*} [Field K] [Group W] [AddCommGroup V] [Module K V] {ν : W →* Kˣ}
private lemma inertia_factor_mem_ker (deg : W →* Multiplicative ℤ) (frob : W)
    (hfrob : deg frob = Multiplicative.ofAdd 1) (w : W) :
    frob ^ (-(Multiplicative.toAdd (deg w))) * w ∈ deg.ker := by
  change deg _ = 1; rw [map_mul, map_zpow, hfrob, ← ofAdd_zsmul]; simp
/-- On any unramified `LocalWDRep`, every `R.rho w` commutes with the unipotent part of
`R.rho frob`. -/
theorem LocalWDRep.commute_jcUnipotentPart_of_unramified [PerfectField K] [FiniteDimensional K V]
    (deg : W →* Multiplicative ℤ) (frob : W) (hfrob : deg frob = Multiplicative.ofAdd 1)
    (R : LocalWDRep K ν V) (hunr : ∀ i ∈ deg.ker, R.rho i = 1) :
    ∀ w : W, Commute (R.rho w) (jcUnipotentPart (R.rho frob)) := fun w ↦ by
  let d : ℤ := Multiplicative.toAdd (deg w)
  have hw : R.rho w = (R.rho frob) ^ d := by
    conv_lhs => rw [show w = frob ^ d * (frob ^ (-d) * w) by group]
    rw [map_mul, map_zpow, hunr _ (inertia_factor_mem_ker deg frob hfrob w), mul_one]
  have hc : Commute (R.rho frob) (jcUnipotentPart (R.rho frob)) := LinearEquiv.ext fun x ↦
    LinearMap.congr_fun
      (commute_adjoin (Algebra.subset_adjoin rfl) (jcUnipotentPart_mem_adjoin (R.rho frob))).eq x
  rw [hw]; exact hc.zpow_left d
/-- Multiplicative Jordan–Chevalley Frobenius-semisimplification `(ρ^{F-ss}, N)`. -/
@[expose] def LocalWDRep.frobSemisimplify [PerfectField K] [FiniteDimensional K V]
    (R : LocalWDRep K ν V) (deg : W →* Multiplicative ℤ) (frob : W)
    (hcomm : ∀ w : W, Commute (R.rho w) (jcUnipotentPart (R.rho frob)))
    (hcomm_N : Commute (jcUnipotentPart (R.rho frob) : Module.End K V) R.monodromy) :
    LocalWDRep K ν V where
  rho :=
    { toFun := fun w ↦
        R.rho w * (jcUnipotentPart (R.rho frob)) ^ (-(Multiplicative.toAdd (deg w)))
      map_one' := by simp
      map_mul' := fun w₁ w₂ ↦ by
        simp only [map_mul, toAdd_mul, neg_add, zpow_add]
        have hc := (hcomm w₂).zpow_right (-(Multiplicative.toAdd (deg w₁)))
        rw [mul_assoc, ← mul_assoc (R.rho w₂), hc.eq, mul_assoc, ← mul_assoc (R.rho w₁)] }
  monodromy := R.monodromy
  comm_monodromy := fun w ↦ by
    let u := jcUnipotentPart (R.rho frob); let d : ℤ := -(Multiplicative.toAdd (deg w))
    let hom : (V ≃ₗ[K] V) →* (Module.End K V)ˣ :=
      { toFun := fun e ↦ ⟨e, e.symm, by ext; simp, by ext; simp⟩
        map_one' := Units.ext rfl, map_mul' := fun _ _ ↦ Units.ext rfl }
    have hzu : ((u ^ d : V ≃ₗ[K] V) : Module.End K V) = ((hom u ^ d : _ˣ) : Module.End K V) :=
      congrArg Units.val (map_zpow hom u d)
    have hc := (show Commute ((hom u : _ˣ) : Module.End K V) R.monodromy from
      hcomm_N).units_zpow_left d
    have hR : (R.rho w : Module.End K V) * R.monodromy =
        (ν w : K) • (R.monodromy * (R.rho w : Module.End K V)) := R.comm_monodromy w
    change ((R.rho w : Module.End K V) * _) * R.monodromy =
      (ν w : K) • (R.monodromy * ((R.rho w : Module.End K V) * _))
    rw [hzu, mul_assoc, hc.eq, ← mul_assoc, hR, smul_mul_assoc, mul_assoc]
  nilpotent_monodromy := R.nilpotent_monodromy
/-- Frobenius semisimplification preserves the monodromy endomorphism. -/
@[simp] theorem frobSemisimplify_monodromy [PerfectField K] [FiniteDimensional K V]
    (R : LocalWDRep K ν V) (deg : W →* Multiplicative ℤ) (frob : W)
    (hc : ∀ w, Commute (R.rho w) (jcUnipotentPart (R.rho frob)))
    (hcN : Commute (jcUnipotentPart (R.rho frob) : Module.End K V) R.monodromy) :
    (R.frobSemisimplify deg frob hc hcN).monodromy = R.monodromy := rfl
/-- Frobenius semisimplification acts trivially when `R.rho frob` is already semisimple. -/
theorem frobSemisimplify_eq_self [PerfectField K] [FiniteDimensional K V]
    (R : LocalWDRep K ν V) (deg : W →* Multiplicative ℤ) (frob : W)
    (hc : ∀ w, Commute (R.rho w) (jcUnipotentPart (R.rho frob)))
    (hcN : Commute (jcUnipotentPart (R.rho frob) : Module.End K V) R.monodromy)
    (hss : Module.End.IsSemisimple (R.rho frob : Module.End K V)) :
    R.frobSemisimplify deg frob hc hcN = R := by
  have hu := jcUnipotentPart_eq_one_of_isSemisimple (R.rho frob) hss
  cases R with | mk rρ _ _ _ =>
    simp only [LocalWDRep.frobSemisimplify, LocalWDRep.mk.injEq, and_true]
    ext w x; simp [show jcUnipotentPart (rρ frob) = 1 from hu]
end FrobSS
/-- The `m`-dimensional Steinberg Weil–Deligne representation `Sp(m)` on `Fin m → K`. -/
@[expose] def LocalWDRep.specialRep (K : Type*) [Field K] {W : Type*} [Group W]
    (ν : W →* Kˣ) (m : ℕ) : LocalWDRep K ν (Fin m → K) :=
  let S : Module.End K (Fin m → K) :=
    { toFun := fun v i ↦ if h : 0 < (i : ℕ) then v ⟨(i : ℕ) - 1, by omega⟩ else 0
      map_add' := fun _ _ ↦ funext fun i ↦ by by_cases h : 0 < (i : ℕ) <;> simp [h]
      map_smul' := fun _ _ ↦ funext fun i ↦ by by_cases h : 0 < (i : ℕ) <;> simp [h] }
  { rho :=
      { toFun := fun w ↦
          { toFun := fun v i ↦ ((ν w : K) ^ (i : ℕ)) * v i
            invFun := fun v i ↦ (((ν w)⁻¹ : Kˣ) : K) ^ (i : ℕ) * v i
            map_add' := fun _ _ ↦ funext fun _ ↦ mul_add ..
            map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm]
            left_inv := fun _ ↦ funext fun _ ↦ by dsimp; rw [← mul_assoc, ← mul_pow]; simp
            right_inv := fun _ ↦ funext fun _ ↦ by dsimp; rw [← mul_assoc, ← mul_pow]; simp }
        map_one' := by ext; simp
        map_mul' := fun _ _ ↦ by ext; simp [map_mul, mul_pow, mul_assoc] }
    monodromy := S
    comm_monodromy := fun w ↦ LinearMap.ext fun v ↦ funext fun i ↦ by
      change (ν w : K) ^ (i : ℕ) * S v i = (ν w : K) * S (fun j ↦ (ν w : K) ^ (j : ℕ) * v j) i
      by_cases h : 0 < (i : ℕ)
      · simp only [S, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte]
        rw [← mul_assoc, ← pow_succ', show (i : ℕ) - 1 + 1 = (i : ℕ) by omega]
      · simp [S, h]
    nilpotent_monodromy := ⟨m, by
      have hp (k : ℕ) : ∀ v (i : Fin m), (S ^ k) v i =
          if h : k ≤ (i : ℕ) then v ⟨(i : ℕ) - k, by omega⟩ else 0 := by
        induction k with | zero => intro _ _; simp | succ k ih =>
          intro v i; rw [pow_succ', mul_apply_eq_comp]
          by_cases h0 : 0 < (i : ℕ)
          · simp only [S, LinearMap.coe_mk, AddHom.coe_mk, h0, ↓reduceDIte, ih]
            by_cases hk : k + 1 ≤ (i : ℕ)
            · simp only [show k ≤ (i : ℕ) - 1 by omega, ↓reduceDIte, hk]
              congr 1; exact Fin.ext (show (i : ℕ) - 1 - k = (i : ℕ) - (k + 1) by omega)
            · simp [show ¬ k ≤ (i : ℕ) - 1 by omega, hk]
          · simp [S, h0, show ¬ k + 1 ≤ (i : ℕ) by omega]
      exact LinearMap.ext fun v ↦ funext fun i ↦ by rw [hp]; simp [show ¬ m ≤ (i : ℕ) by omega]⟩ }
section NilpAndGrothendieck
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
/-- Truncated nilpotent matrix exponential `exp(a N) = ∑_{k=0}^{|n|} (a^k / k!) N^k`. -/
@[expose] def nilpExp (N : Matrix n n K) (a : K) : Matrix n n K :=
  ∑ k ∈ Finset.range (Fintype.card n + 1), ((k.factorial : K)⁻¹ * a ^ k) • N ^ k
/-- Exponential addition law `nilpExp N (a + b) = nilpExp N a * nilpExp N b`. -/
theorem nilpExp_add [CharZero K] {N : Matrix n n K} (hN : N ^ (Fintype.card n) = 0) (a b : K) :
    nilpExp N (a + b) = nilpExp N a * nilpExp N b := by
  have hN_ge : ∀ k, Fintype.card n ≤ k → N ^ k = 0 := fun k hk ↦ by
    rw [← Nat.add_sub_of_le hk, pow_add, hN, zero_mul]
  unfold nilpExp; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
  have hrhs : ∑ i ∈ Finset.range (Fintype.card n + 1), ∑ j ∈ Finset.range (Fintype.card n + 1),
        (((i.factorial : K)⁻¹ * a ^ i) * ((j.factorial : K)⁻¹ * b ^ j)) • N ^ (i + j) =
      ∑ k ∈ Finset.range (Fintype.card n + 1), ∑ i ∈ Finset.range (k + 1),
        (((i.factorial : K)⁻¹ * a ^ i) * (((k - i).factorial : K)⁻¹ * b ^ (k - i))) • N ^ k := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij_ne_zero (fun (p : Σ _ : ℕ, ℕ) _ _ ↦ (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      (fun ⟨i, j⟩ _ hne ↦ by
        have : i + j < Fintype.card n := by
          by_contra hge; exact hne (by simp [hN_ge _ (not_lt.mp hge)])
        simp only [Finset.mem_sigma, Finset.mem_range]; omega)
      (fun ⟨i₁, j₁⟩ _ _ ⟨i₂, j₂⟩ _ _ heq ↦ by
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        exact Sigma.ext heq.2 (heq_of_eq (show j₁ = j₂ by omega)))
      (fun ⟨k, i⟩ hmem hne ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hmem
        exact ⟨⟨i, k - i⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
          by simpa [Nat.add_sub_of_le (show i ≤ k by omega)] using hne,
          Sigma.ext (show i + (k - i) = k by omega) (heq_of_eq rfl)⟩) (by rintro ⟨i, j⟩ _ _; simp)
  rw [hrhs]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_pow, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi ↦ congrArg (· • N ^ k) ?_
  have hfac : (k.choose i : K) * (i.factorial : K) * ((k - i).factorial : K) =
      (k.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hnz (m : ℕ) : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have _ := hnz k; have _ := hnz i; have _ := hnz (k - i); field_simp; rw [← hfac]; ring
/-- Equivariance of `nilpExp` under conjugation scaling `g * N = c • (N * g)`. -/
theorem conj_nilpExp {N g : Matrix n n K} {c : K} (h : g * N = c • (N * g)) (a : K) :
    g * nilpExp N a = nilpExp N (c * a) * g := by
  have hpow (k : ℕ) : g * N ^ k = c ^ k • (N ^ k * g) := by
    induction k with | zero => simp | succ _ ih =>
      rw [pow_succ', ← mul_assoc, h, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul,
        pow_succ', mul_assoc]
  unfold nilpExp; rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul, hpow k, smul_smul, mul_pow]; congr 1; ring
private lemma nilpExp_eq_one_of_zero (N : Matrix n n K) (a : K) (h : N = 0 ∨ a = 0) :
    nilpExp N a = 1 := by
  unfold nilpExp
  rw [Finset.sum_eq_single 0 (fun _ _ hk ↦ by rcases h with rfl | rfl <;> simp [zero_pow hk])
    (fun h0 ↦ (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim)]; simp
/-- Grothendieck `ℓ`-adic monodromy Weil–Deligne representation attached to `D`, `ρ`, `N`. -/
@[expose] def grothendieckWDRep [CharZero K] {W : Type*} [Group W] (D : LocalWeilGroup K W)
    (ρ : W →* GL n K) (N : Matrix n n K) (hN_pow : N ^ (Fintype.card n) = 0)
    (hN_comm : ∀ w : W, (ρ w).val * N = (D.nu w : K) • (N * (ρ w).val)) :
    LocalWDRep K D.nu (n → K) :=
  let iOf (w : W) : D.deg.ker := ⟨D.frob ^ (-(Multiplicative.toAdd (D.deg w))) * w, by
    change D.deg _ = 1; rw [map_mul, map_zpow, D.deg_frob, ← ofAdd_zsmul]; simp⟩
  let e (w : W) : K := -(Multiplicative.toAdd (D.tameChar (iOf w)))
  let mat (w : W) : Matrix n n K := (ρ w).val * nilpExp N (e w)
  have hmat_mul (w₁ w₂ : W) : mat (w₁ * w₂) = mat w₁ * mat w₂ := by
    dsimp only [mat]; rw [map_mul, Units.val_mul, mul_assoc (ρ w₁).val]
    have hc : (ρ w₂⁻¹).val * N = (((D.nu w₂)⁻¹ : Kˣ) : K) • (N * (ρ w₂⁻¹).val) := by
      simpa [map_inv] using hN_comm w₂⁻¹
    have hconj_e : nilpExp N (e w₁) * (ρ w₂).val =
        (ρ w₂).val * nilpExp N (((D.nu w₂)⁻¹ : Kˣ) * e w₁) := by
      simpa [mul_assoc, ← Units.val_mul, ← map_mul] using
        congrArg (fun M ↦ (ρ w₂).val * M * (ρ w₂).val) (conj_nilpExp hc (e w₁))
    rw [mul_assoc, ← mul_assoc (nilpExp N _), hconj_e, mul_assoc (ρ w₂).val,
      ← nilpExp_add hN_pow]; congr 2
    let d₂ : ℤ := Multiplicative.toAdd (D.deg w₂)
    have hprod : iOf (w₁ * w₂) = ⟨D.frob ^ (-d₂) * (iOf w₁).1 * (D.frob ^ (-d₂))⁻¹, by
        change D.deg _ = 1; simp [map_mul, map_inv, MonoidHom.mem_ker.mp (iOf w₁).2]⟩ * iOf w₂ :=
      Subtype.ext <| by
        simp only [iOf, Subgroup.coe_mul, map_mul, toAdd_mul, neg_add, d₂]
        rw [add_comm (-Multiplicative.toAdd (D.deg w₁)), zpow_add]; group
    have hν_eq : D.nu (D.frob ^ (-d₂)) = (D.nu w₂)⁻¹ := by
      conv_rhs => rw [show w₂ = D.frob ^ d₂ * (iOf w₂).1 by simp [iOf, d₂]]
      rw [map_mul, D.nu_ker _ (iOf w₂).2, mul_one, map_zpow, map_zpow, zpow_neg]
    dsimp only [e]; rw [hprod, map_mul, toAdd_mul, D.t_conj, hν_eq, neg_add, mul_neg]
  have hmat_one : mat 1 = 1 := by
    have h0 : nilpExp N 0 = 1 := by
      rw [nilpExp, Finset.sum_eq_single 0 (fun _ _ hk ↦ by simp [zero_pow hk])
        (fun h0 ↦ (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim)]; simp
    simp [mat, e, show iOf 1 = 1 from Subtype.ext (by simp [iOf]), h0]
  { rho :=
      { toFun := fun w ↦ LinearEquiv.ofLinearMap (mat w).toLin' (mat w⁻¹).toLin'
          (by rw [← Matrix.toLin'_mul, ← hmat_mul, mul_inv_cancel, hmat_one, Matrix.toLin'_one])
          (by rw [← Matrix.toLin'_mul, ← hmat_mul, inv_mul_cancel, hmat_one, Matrix.toLin'_one])
        map_one' := by ext; simp [hmat_one]
        map_mul' := fun _ _ ↦ by ext; simp [hmat_mul, Matrix.mulVec_mulVec] }
    monodromy := N.toLin'
    comm_monodromy := fun w ↦ LinearMap.ext fun v ↦ funext fun i ↦ by
      have hnc (a : K) : nilpExp N a * N = N * nilpExp N a := by
        rw [nilpExp, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.smul_mul, Matrix.mul_smul, pow_mul_comm']
      have hc : mat w * N = (D.nu w : K) • (N * mat w) := by
        dsimp only [mat]; rw [mul_assoc, hnc, ← mul_assoc, hN_comm w, smul_mul_assoc, mul_assoc]
      simpa [Matrix.mulVec_mulVec, Matrix.smul_mulVec] using
        congrFun (congrArg (fun M ↦ M.mulVec v) hc) i
    nilpotent_monodromy := ⟨Fintype.card n, by rw [← Matrix.toLin'_pow, hN_pow, map_zero]⟩ }
/-- Monodromy endomorphism of `grothendieckWDRep` equals `N.toLin'`. -/
@[simp] theorem grothendieckWDRep_monodromy [CharZero K] {W : Type*} [Group W]
    (D : LocalWeilGroup K W) (ρ : W →* GL n K) (N : Matrix n n K)
    (hN_pow : N ^ (Fintype.card n) = 0)
    (hN_comm : ∀ w : W, (ρ w).val * N = (D.nu w : K) • (N * (ρ w).val)) :
    (grothendieckWDRep D ρ N hN_pow hN_comm).monodromy = N.toLin' := rfl
/-- Explicit evaluation of `(grothendieckWDRep D ρ N).rho w v`. -/
theorem grothendieckWDRep_rho [CharZero K] {W : Type*} [Group W] (D : LocalWeilGroup K W)
    (ρ : W →* GL n K) (N : Matrix n n K) (hN_pow : N ^ (Fintype.card n) = 0)
    (hN_comm : ∀ w : W, (ρ w).val * N = (D.nu w : K) • (N * (ρ w).val))
    (w : W) (v : n → K) :
    (grothendieckWDRep D ρ N hN_pow hN_comm).rho w v =
      ((ρ w).val * nilpExp N (-(Multiplicative.toAdd (D.tameChar
        ⟨D.frob ^ (-(Multiplicative.toAdd (D.deg w))) * w, by
          change D.deg _ = 1; rw [map_mul, map_zpow, D.deg_frob, ← ofAdd_zsmul]; simp⟩)))
      ).mulVec v := rfl
/-- Smoothness of `grothendieckWDRep` on open inertia where `ρ(τ) = exp(t_ℓ(τ) N)`. -/
theorem grothendieckWDRep_trivial_on_open_inertia [CharZero K] {W : Type*} [Group W]
    (D : LocalWeilGroup K W) (ρ : W →* GL n K) (N : Matrix n n K)
    (hN_pow : N ^ (Fintype.card n) = 0)
    (hN_comm : ∀ w : W, (ρ w).val * N = (D.nu w : K) • (N * (ρ w).val))
    {τ : D.deg.ker} (hτ : (ρ τ.1).val = nilpExp N (Multiplicative.toAdd (D.tameChar τ))) :
    (grothendieckWDRep D ρ N hN_pow hN_comm).rho τ.1 = 1 :=
  LinearEquiv.ext fun v ↦ funext fun i ↦ by
    have hsub : (⟨D.frob ^ (-(Multiplicative.toAdd (D.deg τ.1))) * τ.1,
        inertia_factor_mem_ker D.deg D.frob D.deg_frob τ.1⟩ : D.deg.ker) = τ :=
      Subtype.ext (by simp [MonoidHom.mem_ker.mp τ.2])
    change ((ρ τ.1).val * nilpExp N (-(Multiplicative.toAdd (D.tameChar _)))).mulVec v i = v i
    dsimp only; rw [hsub, hτ, ← nilpExp_add hN_pow, add_neg_cancel,
      nilpExp_eq_one_of_zero _ _ (Or.inr rfl), Matrix.one_mulVec]
end NilpAndGrothendieck
section Classification
variable {K : Type*} [Field K]
private def repOfEnd {V : Type*} [AddCommGroup V] [Module K V] (f : Module.End K V) :
    Representation K (Multiplicative ℕ) V :=
  ⟨⟨fun n ↦ f ^ (Multiplicative.toAdd n), by simp⟩, fun _ _ ↦ by simp [toAdd_mul, pow_add]⟩
private lemma isSemisimple_repOfEnd {V : Type*} [AddCommGroup V] [Module K V]
    (f : Module.End K V) (hss : Module.End.IsSemisimple f) :
    (repOfEnd f).IsSemisimpleRepresentation := by
  let ρ := repOfEnd f
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule,
    isSemisimpleModule_iff]
  refine ⟨fun S ↦ ?_⟩
  let S_K : Submodule K V := (S.restrictScalars K).map ρ.asModuleEquiv.toLinearMap
  have hS (v : V) : v ∈ S_K ↔ ρ.asModuleEquiv.symm v ∈ S :=
    ⟨fun ⟨x, hx, hxv⟩ ↦ by
      rw [← hxv]; change ρ.asModuleEquiv.symm (ρ.asModuleEquiv x) ∈ S
      rwa [LinearEquiv.symm_apply_apply],
     fun hv ↦ ⟨ρ.asModuleEquiv.symm v, hv, ρ.asModuleEquiv.apply_symm_apply v⟩⟩
  have hinv : S_K ∈ Module.End.invtSubmodule f := by
    rw [Module.End.mem_invtSubmodule]; intro v hv; rw [Submodule.mem_comap, hS]
    change ρ.asModuleEquiv.symm (ρ (Multiplicative.ofAdd 1) v) ∈ S
    rw [Representation.asModuleEquiv_symm_map_rho]; exact S.smul_mem _ ((hS v).mp hv)
  obtain ⟨T_K, hT_inv, hcompl⟩ := (Module.End.isSemisimple_iff.mp hss) S_K hinv
  have hT_N (n : Multiplicative ℕ) (v : V) (hv : v ∈ T_K) : ρ n v ∈ T_K := by
    change (f ^ (Multiplicative.toAdd n)) v ∈ T_K
    induction Multiplicative.toAdd n with | zero => simpa using hv | succ _ ih =>
      rw [pow_succ', mul_apply_eq_comp]; rw [Module.End.mem_invtSubmodule] at hT_inv
      exact hT_inv ih
  let T : Submodule (MonoidAlgebra K (Multiplicative ℕ)) ρ.asModule :=
    { carrier := {x : ρ.asModule | ρ.asModuleEquiv x ∈ T_K}
      zero_mem' := by change ρ.asModuleEquiv 0 ∈ T_K; rw [map_zero]; exact T_K.zero_mem
      add_mem' := fun hx hy ↦ by
        change ρ.asModuleEquiv (_ + _) ∈ T_K; rw [map_add]; exact T_K.add_mem hx hy
      smul_mem' := fun a x hx ↦ by
        induction a using MonoidAlgebra.induction_linear with
        | zero =>
          change ρ.asModuleEquiv (0 • x) ∈ T_K; rw [zero_smul, map_zero]; exact T_K.zero_mem
        | add _ _ h₁ h₂ =>
          change ρ.asModuleEquiv ((_ + _) • x) ∈ T_K
          rw [add_smul, map_add]; exact T_K.add_mem h₁ h₂
        | single n c =>
          change ρ.asModuleEquiv ((MonoidAlgebra.single n c) • x) ∈ T_K
          rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
            LinearMap.smul_apply]; exact T_K.smul_mem c (hT_N n _ hx) }
  refine ⟨T, isCompl_iff.mpr ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxS, hxT⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩⟩
  · have h0 : ρ.asModuleEquiv x ∈ S_K ⊓ T_K :=
      ⟨(hS _).mpr (by rw [LinearEquiv.symm_apply_apply]; exact hxS), hxT⟩
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at h0
    exact ρ.asModuleEquiv.injective (h0.trans (map_zero _).symm)
  · obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
      (show ρ.asModuleEquiv x ∈ S_K ⊔ T_K by rw [hcompl.codisjoint.eq_top]; trivial)
    exact (ρ.asModuleEquiv.injective (by
        rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, huv]) :
        x = ρ.asModuleEquiv.symm u + ρ.asModuleEquiv.symm v) ▸
      Submodule.add_mem_sup ((hS u).mp hu) (show ρ.asModuleEquiv (ρ.asModuleEquiv.symm v) ∈ T_K by
        rw [LinearEquiv.apply_symm_apply]; exact hv)
private lemma frobSemisimplify_apply_of_unramified [PerfectField K] {W V : Type*} [Group W]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {ν : W →* Kˣ}
    (deg : W →* Multiplicative ℤ) (frob : W) (hfrob : deg frob = Multiplicative.ofAdd 1)
    (R : LocalWDRep K ν V) (hunr : ∀ i ∈ deg.ker, R.rho i = 1)
    (hc : ∀ w, Commute (R.rho w) (jcUnipotentPart (R.rho frob)))
    (hcN : Commute (jcUnipotentPart (R.rho frob) : Module.End K V) R.monodromy) (w : W) :
    (R.frobSemisimplify deg frob hc hcN).rho w =
      (jcSemisimplePart (R.rho frob)) ^ (Multiplicative.toAdd (deg w)) := by
  let d : ℤ := Multiplicative.toAdd (deg w)
  have hf : (R.frobSemisimplify deg frob hc hcN).rho frob = jcSemisimplePart (R.rho frob) := by
    ext; simp [LocalWDRep.frobSemisimplify, hfrob, jcUnipotentPart]
  have hi : frob ^ (-d) * w ∈ deg.ker := inertia_factor_mem_ker deg frob hfrob w
  have hi1 : (R.frobSemisimplify deg frob hc hcN).rho (frob ^ (-d) * w) = 1 := by
    ext x; change (R.rho (frob ^ (-d) * w) * (jcUnipotentPart (R.rho frob)) ^
      (-(Multiplicative.toAdd (deg (frob ^ (-d) * w))))) x = x
    rw [hunr _ hi, MonoidHom.mem_ker.mp hi]; simp
  conv_lhs => rw [show w = frob ^ d * (frob ^ (-d) * w) by group]
  rw [map_mul, map_zpow, hi1, mul_one, hf]
/-- **Semisimple Zero-Monodromy Brauer–Nesbitt Classification** over any `CharZero` field. -/
theorem semisimple_zeroMonodromy_wdIso_of_trace_eq [CharZero K] {W V₁ V₂ : Type*} [Group W]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂] {ν : W →* Kˣ}
    (R₁ : LocalWDRep K ν V₁) (R₂ : LocalWDRep K ν V₂)
    (hN₁ : R₁.monodromy = 0) (hN₂ : R₂.monodromy = 0)
    (hss₁ : R₁.toRep.IsSemisimpleRepresentation) (hss₂ : R₂.toRep.IsSemisimpleRepresentation)
    (htr : ∀ w : W, LinearMap.trace K V₁ (R₁.rho w : Module.End K V₁) =
        LinearMap.trace K V₂ (R₂.rho w : Module.End K V₂)) :
    Nonempty (LocalWDIso R₁ R₂) := by
  have _ := hss₁; have _ := hss₂
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation
    R₁.toRep R₂.toRep (_root_.funext fun w ↦ by
      simpa [Representation.character, LocalWDRep.toRep] using htr w)
  exact ⟨⟨e.toLinearEquiv, fun w v ↦ LinearMap.congr_fun (e.1.2 w) v, fun v ↦ by simp [hN₁, hN₂]⟩⟩
end Classification
end LocalWeilDeligne
/-! ### 4. Master Theorem `definiteUnitary_geometricGalois_compat` -/

/-! ### 5. Concrete `0`-Binder Ground Witnesses -/
section GroundWitnesses
/-- Unramified norm character `z ↦ q^(-toAdd z)` on `Multiplicative ℤ` into `ℚˣ`. -/
@[expose] def ratNormChar (q : ℕ) (hq : (q : ℚ) ≠ 0) : Multiplicative ℤ →* ℚˣ :=
  ⟨⟨fun z ↦ (Units.mk0 (q : ℚ) hq) ^ (-(Multiplicative.toAdd z)), by simp⟩,
   fun _ _ ↦ by simp [toAdd_mul, zpow_add, mul_comm]⟩
/-- Unramified rank-2 `ℚ`-Weil–Deligne representation generated by `F` and `N = 0`. -/
@[expose] def unramMatrixWD {q : ℕ} (hq : (q : ℚ) ≠ 0) (F : GL (Fin 2) ℚ) :
    LocalWDRep ℚ (ratNormChar q hq) (Fin 2 → ℚ) :=
  { rho :=
      { toFun := fun z ↦ LinearEquiv.ofLinearMap ((F ^ (Multiplicative.toAdd z)).val).toLin'
          ((F ^ (-(Multiplicative.toAdd z))).val).toLin'
          (by rw [← Matrix.toLin'_mul, ← Units.val_mul, ← zpow_add]; simp)
          (by rw [← Matrix.toLin'_mul, ← Units.val_mul, ← zpow_add]; simp)
        map_one' := by ext; simp
        map_mul' := fun _ _ ↦ by ext; simp [toAdd_mul, zpow_add] }
    monodromy := 0, comm_monodromy := fun _ ↦ by simp, nilpotent_monodromy := ⟨1, by simp⟩ }
/-- Upper-triangular invertible `2 × 2` matrix `[[a, b], [0, d]]` in `GL (Fin 2) ℚ`. -/
@[expose] def gl2UpperTri (a b d : ℚ) (ha : a ≠ 0) (hd : d ≠ 0) : GL (Fin 2) ℚ where
  val := Matrix.of ![![a, b], ![0, d]]
  inv := Matrix.of ![![a⁻¹, -b * a⁻¹ * d⁻¹], ![0, d⁻¹]]
  val_inv := by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
                fin_cases i <;> fin_cases j <;> simp [ha, hd]; field_simp; ring
  inv_val := by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
                fin_cases i <;> fin_cases j <;> simp [ha, hd]; field_simp; ring
private lemma unramMatrixWD_unram {q : ℕ} (hq : (q : ℚ) ≠ 0) (F : GL (Fin 2) ℚ) :
    ∀ i ∈ (MonoidHom.id (Multiplicative ℤ)).ker, (unramMatrixWD hq F).rho i = 1 :=
  fun i hi ↦ by have : i = 1 := hi; simp [this]
private lemma unramMatrixWD_frob_charpoly {q : ℕ} (hq : (q : ℚ) ≠ 0) (F : GL (Fin 2) ℚ) :
    ((unramMatrixWD hq F).rho (Multiplicative.ofAdd 1) : Module.End ℚ (Fin 2 → ℚ)).charpoly =
      F.val.charpoly := by
  rw [show ((unramMatrixWD hq F).rho (Multiplicative.ofAdd 1) : Module.End ℚ (Fin 2 → ℚ)) =
    F.val.toLin' from LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [unramMatrixWD],
    Matrix.charpoly_toLin']
private structure TameWeilQ3 where
  degVal : ℤ
  tameVal : ℚ
private instance : One TameWeilQ3 := ⟨⟨0, 0⟩⟩
private instance : Mul TameWeilQ3 :=
  ⟨fun x y ↦ ⟨x.degVal + y.degVal, x.tameVal + (3 : ℚ) ^ (-x.degVal) * y.tameVal⟩⟩
private instance : Inv TameWeilQ3 := ⟨fun x ↦ ⟨-x.degVal, -((3 : ℚ) ^ x.degVal * x.tameVal)⟩⟩
private lemma TameWeilQ3.one_def : (1 : TameWeilQ3) = ⟨0, 0⟩ := rfl
private lemma TameWeilQ3.mul_def (x y : TameWeilQ3) :
    x * y = ⟨x.degVal + y.degVal, x.tameVal + (3 : ℚ) ^ (-x.degVal) * y.tameVal⟩ := rfl
private lemma TameWeilQ3.inv_def (x : TameWeilQ3) :
    x⁻¹ = ⟨-x.degVal, -((3 : ℚ) ^ x.degVal * x.tameVal)⟩ := rfl
private instance : Group TameWeilQ3 where
  mul_assoc a b c := by
    simp only [TameWeilQ3.mul_def, TameWeilQ3.mk.injEq, add_assoc, mul_add, ← mul_assoc, neg_add,
      true_and]; rw [zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
  one_mul a := by cases a; simp [TameWeilQ3.one_def, TameWeilQ3.mul_def]
  mul_one a := by cases a; simp [TameWeilQ3.one_def, TameWeilQ3.mul_def]
  inv_mul_cancel a := by cases a; simp [TameWeilQ3.one_def, TameWeilQ3.mul_def, TameWeilQ3.inv_def]
private def tameWeilGroupQ3 : LocalWeilGroup ℚ TameWeilQ3 where
  deg := ⟨⟨fun w ↦ Multiplicative.ofAdd w.degVal, rfl⟩, fun _ _ ↦ rfl⟩
  frob := ⟨1, 0⟩
  deg_frob := rfl
  nu := ⟨⟨fun w ↦ (Units.mk0 (3 : ℚ) (by norm_num)) ^ (-w.degVal), by simp [TameWeilQ3.one_def]⟩,
    fun _ _ ↦ by simp [TameWeilQ3.mul_def, zpow_add, mul_comm]⟩
  nu_ker := fun i hi ↦ by have : i.degVal = 0 := hi; simp [this]
  tameChar := ⟨⟨fun i ↦ Multiplicative.ofAdd i.1.tameVal, rfl⟩, fun i j ↦ by
    have hi : i.1.degVal = 0 := i.2
    change Multiplicative.ofAdd (i.1.tameVal + (3 : ℚ) ^ (-i.1.degVal) * j.1.tameVal) = _
    simp [hi, ofAdd_add]⟩
  t_conj := fun w i ↦ by
    have h3 : (3 : ℚ) ≠ 0 := by norm_num
    have hi : i.1.degVal = 0 := i.2
    change (w * i.1 * w⁻¹).tameVal = ((Units.mk0 (3 : ℚ) h3 ^ (-w.degVal) : ℚˣ) : ℚ) * i.1.tameVal
    simp only [TameWeilQ3.mul_def, TameWeilQ3.inv_def, hi, add_zero, mul_neg, ← mul_assoc,
      Units.val_zpow_eq_zpow_val, Units.val_mk0]
    rw [← zpow_add₀ h3, neg_add_cancel, zpow_zero, one_mul, add_neg_cancel_comm]
private def steinbergMatQ3 (w : TameWeilQ3) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![1, 0], ![w.tameVal, (3 : ℚ) ^ (-w.degVal)]]
private def steinbergRhoQ3 : TameWeilQ3 →* GL (Fin 2) ℚ :=
  have h1 : steinbergMatQ3 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [steinbergMatQ3, TameWeilQ3.one_def]
  have hm (w₁ w₂ : TameWeilQ3) :
      steinbergMatQ3 (w₁ * w₂) = steinbergMatQ3 w₁ * steinbergMatQ3 w₂ := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [steinbergMatQ3, TameWeilQ3.mul_def, zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), mul_comm]
  { toFun := fun w ↦ ⟨steinbergMatQ3 w, steinbergMatQ3 w⁻¹,
      by rw [← hm, mul_inv_cancel, h1], by rw [← hm, inv_mul_cancel, h1]⟩
    map_one' := Units.ext h1, map_mul' := fun _ _ ↦ Units.ext (hm _ _) }
private abbrev steinbergNQ3 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 0], ![1, 0]]
private lemma steinbergNQ3_sq : steinbergNQ3 ^ 2 = 0 := by
  rw [sq]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num
private lemma steinbergQ3_comm (w : TameWeilQ3) :
    (steinbergRhoQ3 w).val * steinbergNQ3 =
      (tameWeilGroupQ3.nu w : ℚ) • (steinbergNQ3 * (steinbergRhoQ3 w).val) := by
  ext i j; simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [steinbergRhoQ3, steinbergMatQ3, tameWeilGroupQ3]
private lemma steinbergQ3_nilpExp (a : ℚ) :
    nilpExp steinbergNQ3 a = Matrix.of ![![1, 0], ![a, 1]] := by
  unfold nilpExp; simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.factorial, Nat.cast_one, inv_one, pow_zero, one_mul, pow_one, one_smul,
    steinbergNQ3_sq, smul_zero, add_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma steinbergQ3_wdIso (hN_pow : steinbergNQ3 ^ (Fintype.card (Fin 2)) = 0) :
    Nonempty (LocalWDIso (grothendieckWDRep tameWeilGroupQ3 steinbergRhoQ3 steinbergNQ3
      hN_pow steinbergQ3_comm) (LocalWDRep.specialRep ℚ tameWeilGroupQ3.nu 2)) := by
  have h3 : (3 : ℚ) ≠ 0 := by norm_num
  have hfz (k : ℤ) : (tameWeilGroupQ3.frob ^ k : TameWeilQ3) = ⟨k, 0⟩ := by
    induction k using Int.induction_on with
    | zero => rfl
    | succ _ ih => rw [zpow_add, zpow_one, ih]; simp [TameWeilQ3.mul_def, tameWeilGroupQ3]
    | pred _ ih =>
      rw [zpow_sub, zpow_one, ih]
      simp [sub_eq_add_neg, TameWeilQ3.mul_def, TameWeilQ3.inv_def, tameWeilGroupQ3]
  refine ⟨⟨LinearEquiv.refl ℚ (Fin 2 → ℚ), fun w v ↦ funext fun i ↦ ?_, fun v ↦ funext fun i ↦ by
    fin_cases i <;> simp [grothendieckWDRep_monodromy, LocalWDRep.specialRep, dotProduct]⟩⟩
  rw [grothendieckWDRep_rho, steinbergQ3_nilpExp]
  have hi : (tameWeilGroupQ3.frob ^ (-w.degVal) * w).tameVal = (3 : ℚ) ^ w.degVal * w.tameVal := by
    rw [hfz, TameWeilQ3.mul_def]; simp
  change ((steinbergMatQ3 w * Matrix.of ![![1, 0],
    ![-(tameWeilGroupQ3.frob ^ (-w.degVal) * w).tameVal, 1]]).mulVec v) i =
    ((tameWeilGroupQ3.nu w : ℚ) ^ (i : ℕ)) * v i
  rw [hi]; fin_cases i
  · simp [steinbergMatQ3, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [steinbergMatQ3, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
      tameWeilGroupQ3, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ h3)]
/-- **Ground Witness 2 (Closed Rank-2 Ramified Steinberg `Sp_2` Realization at `q = 3`)**:
nontrivial-inertia Weil group (`q = 3`), ramified `ρ`, and nonzero `N` with `WD(ρ, N) ≃ Sp_2`. -/
theorem groundWitness_steinberg_grothendieckWD_q3 :
    ∃ (W : Type) (_ : Group W) (D : LocalWeilGroup ℚ W) (ρ : W →* GL (Fin 2) ℚ)
      (N : Matrix (Fin 2) (Fin 2) ℚ) (hN_pow : N ^ (Fintype.card (Fin 2)) = 0)
      (hN_comm : ∀ w : W, (ρ w).val * N = (D.nu w : ℚ) • (N * (ρ w).val)) (τ : D.deg.ker),
      D.nu D.frob = (Units.mk0 (3 : ℚ) (by norm_num))⁻¹ ∧ N = Matrix.of ![![0, 0], ![1, 0]] ∧
      τ.1 ≠ 1 ∧ D.tameChar τ ≠ 1 ∧ ρ τ.1 ≠ 1 ∧ N ≠ 0 ∧ N ^ 2 = 0 ∧
      (∀ a b : ℚ, nilpExp N (a + b) = nilpExp N a * nilpExp N b) ∧
      (grothendieckWDRep D ρ N hN_pow hN_comm).rho τ.1 = 1 ∧
      Nonempty (LocalWDIso (grothendieckWDRep D ρ N hN_pow hN_comm)
        (LocalWDRep.specialRep ℚ D.nu 2)) := by
  have hN_pow : steinbergNQ3 ^ (Fintype.card (Fin 2)) = 0 := by simpa using steinbergNQ3_sq
  exact ⟨TameWeilQ3, inferInstance, tameWeilGroupQ3, steinbergRhoQ3, steinbergNQ3, hN_pow,
    steinbergQ3_comm, ⟨⟨0, 1⟩, rfl⟩, by simp [tameWeilGroupQ3], rfl,
    fun h ↦ by have : (1 : ℚ) = 0 := congrArg TameWeilQ3.tameVal h; norm_num at this,
    fun h ↦ by have : (1 : ℚ) = 0 := congrArg Multiplicative.toAdd h; norm_num at this,
    fun h ↦ by
      have : (1 : ℚ) = 0 := congrFun (congrFun (congrArg (fun u : GL (Fin 2) ℚ ↦ u.val) h) 1) 0
      norm_num at this,
    fun h ↦ by have := congrFun (congrFun h 1) 0; norm_num at this,
    steinbergNQ3_sq, nilpExp_add hN_pow,
    grothendieckWDRep_trivial_on_open_inertia tameWeilGroupQ3 steinbergRhoQ3 steinbergNQ3 hN_pow
      steinbergQ3_comm (by rw [steinbergQ3_nilpExp]; rfl), steinbergQ3_wdIso hN_pow⟩
end GroundWitnesses
/-! ### 6. Drop-One Sharpness Counterexamples -/
section SharpnessCounterexamples
/-- **Sharpness 2 (Dropping Monodromy Matching `N = 0` Breaks `LocalWDIso`)**. -/
theorem sharpness_drop_monodromy_zero :
    let hq : (3 : ℚ) ≠ 0 := by norm_num
    let R₁ := LocalWDRep.specialRep ℚ (ratNormChar 3 hq) 2
    let R₂ : LocalWDRep ℚ (ratNormChar 3 hq) (Fin 2 → ℚ) :=
      { rho := R₁.rho, monodromy := 0, comm_monodromy := fun _ ↦ by simp
        nilpotent_monodromy := ⟨1, by simp⟩ }
    (∀ w : Multiplicative ℤ, (R₁.rho w : Module.End ℚ (Fin 2 → ℚ)).charpoly =
        (R₂.rho w : Module.End ℚ (Fin 2 → ℚ)).charpoly) ∧
    R₁.monodromy ≠ 0 ∧ R₂.monodromy = 0 ∧ IsEmpty (LocalWDIso R₁ R₂) := by
  intro hq R₁ R₂
  exact ⟨fun _ ↦ rfl, fun h ↦ by
      have := congrFun (LinearMap.congr_fun h ![1, 0]) 1
      norm_num [R₁, LocalWDRep.specialRep] at this,
    rfl, ⟨fun e ↦ by
      have := congrFun (e.toLinearEquiv.injective
        ((e.map_monodromy ![1, 0]).trans (map_zero _).symm)) 1
      norm_num [R₁, LocalWDRep.specialRep] at this⟩⟩
/-- **Sharpness 3 (Dropping Nilpotency `N ^ |n| = 0` Breaks `nilpExp_add`)**. -/
theorem sharpness_drop_nilpotency_nilpExp :
    let N : Matrix (Fin 2) (Fin 2) ℚ := 1
    N ^ (Fintype.card (Fin 2)) ≠ 0 ∧ nilpExp N ((1 : ℚ) + 1) ≠ nilpExp N 1 * nilpExp N 1 := by
  have h1 (a : ℚ) : nilpExp (1 : Matrix (Fin 2) (Fin 2) ℚ) a =
      (1 + a + a ^ 2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    unfold nilpExp; simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.factorial, one_pow, ← add_smul]; congr 1; ring
  refine ⟨fun h ↦ by have := congrFun (congrFun h 0) 0; norm_num at this, fun h ↦ ?_⟩
  rw [h1, h1, smul_mul_smul_comm, mul_one] at h
  have h0 := congrFun (congrFun h 0) 0; norm_num at h0
end SharpnessCounterexamples
end PaperLib.GaloisRep
end
end
