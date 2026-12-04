/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenBrumerBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGaloisBase

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Length
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Basic
import TauCeti.RingTheory.FittingIdeal.Determinant

/-!
# Inflation–Restriction & Coinvariants/Invariants Galois Co-Descent

Completes Galois co-descent from a prime-to-$\ell$ cyclotomic field $\mathbb{Q}(\zeta_{M_0})$
(extracted by `KlingenGaloisBase`) down to any abelian CM subfield $E \subseteq
\mathbb{Q}(\zeta_{M_0})$:

1. **Unique Inflation of Odd Characters** (`galDescentInflateChar`,
   `galDescent_inflateChar_unique_odd`): for a surjection $\pi : G_{\mathrm{big}} \twoheadrightarrow
   G$ sending $c_{\mathrm{big}} \mapsto c$, $\psi \mapsto \psi \circ \pi$ bijects odd characters of
   $G$ onto odd characters of $G_{\mathrm{big}}$ trivial on $K = \ker \pi$.
2. **$K$-Coinvariants, $K$-Invariants, and Exact Base Change** (`galDescentCoinvariants`,
   `galDescentInvariants`, `galDescentBaseChangeCoinvEquiv`): endows $(M_{\mathrm{big}})_K$ and
   $M_{\mathrm{big}}^K$ with canonical $\mathcal{O}[G]$-module structures and proves
   $\mathcal{O} \otimes_{\mathcal{O}[G], \psi} (M_{\mathrm{big}})_K \simeq_{\mathcal{O}}
   \mathcal{O} \otimes_{\mathcal{O}[G_{\mathrm{big}}], \psi \circ \pi} M_{\mathrm{big}}$
   without requiring $\ell \nmid |K|$.
3. **DVR Subquotient & Galois Co-Descent of Fitting Ideals**
   (`galDescent_dvr_fitting_of_subquotient`, `galDescent_fitting_descent_of_coinv_surj`,
   `galDescent_fitting_descent_isotypic_of_coinv_surj`, `galDescent_fitting_descent_of_inv_inj`,
   `galDescent_equivariant_higherTheta_descent`): descends Fitting-ideal inclusions along either
   a $G$-equivariant surjection $(M_{\mathrm{big}})_K \twoheadrightarrow M_{\mathrm{small}}$ or
   injection $M_{\mathrm{small}} \hookrightarrow M_{\mathrm{big}}^K$, preserving strict finiteness
   `Module.length < ⊤` and cardinality divisibility.
4. **Ground Realization & Sharpness** (`galDescent_ground_zmod4_to_zmod2_padic11`,
   `galDescent_sharpness_prime_dvd_ker_breaks_exactness`): 0-hypothesis co-descent on
   $\mathbb{Z}/4\mathbb{Z} \twoheadrightarrow \mathbb{Z}/2\mathbb{Z}$ over $\mathbb{Z}_{11}$, plus
   a unipotent counterexample at $\ell = 11$ with $11 \mid |K|$ proving failure of
   invariants-to-coinvariants comparison and Fitting descent without coinvariant surjectivity.

## References

* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  **323**, Springer, 2008, Chapters I, VIII.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapter 10.
* A. Wiles, *The Iwasawa conjecture for totally real fields*, Ann. of Math. (2) **131** (1990),
  493–540.
-/

public section

noncomputable section

open IsDiscreteValuationRing
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
open scoped BigOperators TensorProduct

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Unique Inflation of Odd Characters -/

section CharacterInflation

variable {G_big G 𝒪 : Type*} [CommGroup G_big] [CommGroup G] [CommRing 𝒪]

/-- Inflation of a character $\psi : G \to^\times \mathcal{O}^\times$ along
$\pi : G_{\mathrm{big}} \to^\times G$. -/
@[expose]
def galDescentInflateChar (π : G_big →* G) (ψ : G →* 𝒪ˣ) : G_big →* 𝒪ˣ :=
  ψ.comp π

/-- **Unique Inflation of Odd Characters**:
for any surjection $\pi : G_{\mathrm{big}} \twoheadrightarrow G$ sending $c_{\mathrm{big}} \mapsto
c$, inflation $\psi \mapsto \psi \circ \pi$ is injective, preserves oddness, and induces a
bijection between odd characters of $G$ and odd characters of $G_{\mathrm{big}}$ trivial on
$K = \ker \pi$. -/
theorem galDescent_inflateChar_unique_odd (π : G_big →* G) (hπ : Function.Surjective π)
    {c_big : G_big} {c : G} (hc : π c_big = c) :
    Function.Injective (galDescentInflateChar (𝒪 := 𝒪) π) ∧
      (∀ ψ : G →* 𝒪ˣ, ψ c = -1 ↔ galDescentInflateChar π ψ c_big = -1) ∧
      ∀ χ : G_big →* 𝒪ˣ,
        (χ c_big = -1 ∧ ∀ k ∈ π.ker, χ k = 1) ↔
          ∃! ψ : G →* 𝒪ˣ, ψ c = -1 ∧ galDescentInflateChar π ψ = χ := by
  have hinj : Function.Injective (galDescentInflateChar (𝒪 := 𝒪) π) := by
    intro ψ₁ ψ₂ h
    apply DFunLike.ext
    intro g
    obtain ⟨g_big, rfl⟩ := hπ g
    exact DFunLike.congr_fun h g_big
  have hodd : ∀ ψ : G →* 𝒪ˣ, ψ c = -1 ↔ galDescentInflateChar π ψ c_big = -1 := by
    intro ψ; simp [galDescentInflateChar, hc]
  refine ⟨hinj, hodd, fun χ ↦ ⟨fun ⟨hχ_odd, hχ_ker⟩ ↦ ?_, ?_⟩⟩
  · let eQ := QuotientGroup.quotientKerEquivOfSurjective π hπ
    have hle : π.ker ≤ χ.ker := fun k hk ↦ MonoidHom.mem_ker.mpr (hχ_ker k hk)
    let ψ : G →* 𝒪ˣ := (QuotientGroup.lift π.ker χ hle).comp eQ.symm.toMonoidHom
    have hcomp : galDescentInflateChar π ψ = χ := by
      apply DFunLike.ext
      intro g_big
      dsimp only [galDescentInflateChar, ψ, MonoidHom.comp_apply]
      have hmk : eQ.symm (π g_big) = QuotientGroup.mk g_big :=
        eQ.injective (by rw [eQ.apply_symm_apply]; rfl)
      rw [MulEquiv.coe_toMonoidHom, hmk, QuotientGroup.lift_mk]
    refine ⟨ψ, ⟨(hodd ψ).mpr (by rw [hcomp, hχ_odd]), hcomp⟩, ?_⟩
    rintro ψ' ⟨_, hψ'⟩
    exact hinj (hψ'.trans hcomp.symm)
  · rintro ⟨ψ, ⟨hψ_odd, rfl⟩, _⟩
    exact ⟨(hodd ψ).mp hψ_odd, fun k hk ↦ by
      simp [galDescentInflateChar, MonoidHom.mem_ker.mp hk]⟩

end CharacterInflation

/-! ### 2. $K$-Coinvariants, $K$-Invariants, and Exact Base Change -/

section CoinvariantsAndInvariants

variable {G_big G 𝒪 : Type*} [CommGroup G_big] [CommGroup G] [CommRing 𝒪]

/-- Augmentation submodule $I_K M_{\mathrm{big}} = \mathrm{span}\{k \cdot x - x \mid k \in \ker \pi,
x \in M_{\mathrm{big}}\}$. -/
@[expose]
def galDescentAugSubmodule (π : G_big →* G) (M_big : Type*) [AddCommGroup M_big]
    [Module (MonoidAlgebra 𝒪 G_big) M_big] : Submodule (MonoidAlgebra 𝒪 G_big) M_big :=
  Submodule.span (MonoidAlgebra 𝒪 G_big)
    {z | ∃ k ∈ π.ker, ∃ x : M_big, MonoidAlgebra.single k (1 : 𝒪) • x - x = z}

/-- $K$-coinvariants $(M_{\mathrm{big}})_K = M_{\mathrm{big}} / I_K M_{\mathrm{big}}$ for
$K = \ker \pi$. -/
abbrev galDescentCoinvariants (π : G_big →* G) (M_big : Type*) [AddCommGroup M_big]
    [Module (MonoidAlgebra 𝒪 G_big) M_big] : Type _ :=
  M_big ⧸ galDescentAugSubmodule (𝒪 := 𝒪) π M_big

/-- $K$-invariants submodule $M_{\mathrm{big}}^K = \{x \in M_{\mathrm{big}} \mid
\forall k \in \ker \pi,\ k \cdot x = x\}$. -/
@[expose]
def galDescentInvariants (π : G_big →* G) (M_big : Type*) [AddCommGroup M_big]
    [Module (MonoidAlgebra 𝒪 G_big) M_big] [Module 𝒪 M_big]
    [IsScalarTower 𝒪 (MonoidAlgebra 𝒪 G_big) M_big] : Submodule 𝒪 M_big where
  carrier := {x | ∀ k ∈ π.ker, MonoidAlgebra.single k (1 : 𝒪) • x = x}
  add_mem' hx hy k hk := by rw [smul_add, hx k hk, hy k hk]
  zero_mem' k _ := smul_zero _
  smul_mem' r x hx k hk := by
    rw [← algebraMap_smul (MonoidAlgebra 𝒪 G_big) r x, smul_smul, mul_comm, ← smul_smul,
      hx k hk, algebraMap_smul]

variable {M_big : Type*} [AddCommGroup M_big] [Module (MonoidAlgebra 𝒪 G_big) M_big]
  [Module 𝒪 M_big] [IsScalarTower 𝒪 (MonoidAlgebra 𝒪 G_big) M_big]

private lemma galDescent_mapDomain_single (π : G_big →* G) (g : G_big) (r : 𝒪) :
    MonoidAlgebra.mapDomainAlgHom 𝒪 𝒪 π (MonoidAlgebra.single g r) =
      MonoidAlgebra.single (π g) r := by
  rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]

private lemma galDescent_mapDomain_surj (π : G_big →* G) (hπ : Function.Surjective π) :
    Function.Surjective (MonoidAlgebra.mapDomainAlgHom 𝒪 𝒪 π) := by
  intro y
  induction y using MonoidAlgebra.induction_on with
  | of g =>
    obtain ⟨gb, rfl⟩ := hπ g
    exact ⟨MonoidAlgebra.single gb (1 : 𝒪), by
      rw [galDescent_mapDomain_single, MonoidAlgebra.of_apply]⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨a₁, rfl⟩ := h₁; obtain ⟨a₂, rfl⟩ := h₂; exact ⟨a₁ + a₂, map_add _ _ _⟩
  | smul s _ h₁ =>
    obtain ⟨a₁, rfl⟩ := h₁; exact ⟨s • a₁, map_smul _ _ _⟩

/-- Canonical `MonoidAlgebra 𝒪 G`-module structure on $K$-coinvariants $(M_{\mathrm{big}})_K$
for a surjective homomorphism $\pi : G_{\mathrm{big}} \twoheadrightarrow G$. -/
@[expose, instance_reducible]
def galDescentCoinvModule (π : G_big →* G) (hπ : Function.Surjective π) :
    Module (MonoidAlgebra 𝒪 G) (galDescentCoinvariants (𝒪 := 𝒪) π M_big) := by
  let I := galDescentAugSubmodule (𝒪 := 𝒪) π M_big
  have hker_act : ∀ k ∈ π.ker, ∀ q : M_big ⧸ I,
      MonoidAlgebra.single k (1 : 𝒪) • q = q := by
    intro k hk q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    exact Submodule.subset_span ⟨k, hk, x, rfl⟩
  have hlift_eq : ∀ {g₁ g₂ : G_big}, π g₁ = π g₂ → ∀ q : M_big ⧸ I,
      MonoidAlgebra.single g₁ (1 : 𝒪) • q = MonoidAlgebra.single g₂ (1 : 𝒪) • q := by
    intro g₁ g₂ hpi q
    have hk : g₁ * g₂⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hpi, mul_inv_cancel]
    calc MonoidAlgebra.single g₁ (1 : 𝒪) • q
        = (MonoidAlgebra.single (g₁ * g₂⁻¹) (1 : 𝒪) *
            MonoidAlgebra.single g₂ (1 : 𝒪)) • q := by
            rw [MonoidAlgebra.single_mul_single, one_mul, inv_mul_cancel_right]
      _ = MonoidAlgebra.single (g₁ * g₂⁻¹) (1 : 𝒪) •
            (MonoidAlgebra.single g₂ (1 : 𝒪) • q) := mul_smul _ _ _
      _ = MonoidAlgebra.single g₂ (1 : 𝒪) • q := hker_act _ hk _
  let ρ : G →* Module.End 𝒪 (M_big ⧸ I) :=
    { toFun := fun g ↦
        { toFun := fun q ↦ MonoidAlgebra.single (Function.surjInv hπ g) (1 : 𝒪) • q
          map_add' := fun q₁ q₂ ↦ smul_add _ q₁ q₂
          map_smul' := fun r q ↦ by
            simp only [RingHom.id_apply]
            rw [← algebraMap_smul (MonoidAlgebra 𝒪 G_big) r q,
              ← algebraMap_smul (MonoidAlgebra 𝒪 G_big) r
                (MonoidAlgebra.single (Function.surjInv hπ g) (1 : 𝒪) • q),
              smul_smul, smul_smul, mul_comm] }
      map_one' := LinearMap.ext fun q ↦ by
        change MonoidAlgebra.single (Function.surjInv hπ 1) (1 : 𝒪) • q = q
        rw [hlift_eq (g₂ := 1) (by rw [Function.surjInv_eq hπ, map_one]) q,
          ← MonoidAlgebra.one_def, one_smul]
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun q ↦ by
        change MonoidAlgebra.single (Function.surjInv hπ (g₁ * g₂)) (1 : 𝒪) • q =
          MonoidAlgebra.single (Function.surjInv hπ g₁) (1 : 𝒪) •
            (MonoidAlgebra.single (Function.surjInv hπ g₂) (1 : 𝒪) • q)
        have hpi : π (Function.surjInv hπ (g₁ * g₂)) =
            π (Function.surjInv hπ g₁ * Function.surjInv hπ g₂) := by
          rw [Function.surjInv_eq hπ, map_mul, Function.surjInv_eq hπ, Function.surjInv_eq hπ]
        rw [hlift_eq hpi q, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul] }
  let hom : MonoidAlgebra 𝒪 G →+* Module.End 𝒪 (M_big ⧸ I) :=
    MonoidAlgebra.liftNCRingHom (algebraMap 𝒪 (Module.End 𝒪 (M_big ⧸ I))) ρ
      (fun r g ↦ Algebra.commute_algebraMap_left r (ρ g))
  exact Module.compHom (M_big ⧸ I) hom

/-- Action of `MonoidAlgebra.single (π g) 1` on `galDescentCoinvariants` matches the action of
`MonoidAlgebra.single g 1` on `M_big`, and `IsScalarTower 𝒪 (MonoidAlgebra 𝒪 G) _` holds. -/
theorem galDescent_coinv_smul_and_tower (π : G_big →* G) (hπ : Function.Surjective π) :
    let _ : Module (MonoidAlgebra 𝒪 G) (galDescentCoinvariants (𝒪 := 𝒪) π M_big) :=
      galDescentCoinvModule π hπ
    IsScalarTower 𝒪 (MonoidAlgebra 𝒪 G) (galDescentCoinvariants (𝒪 := 𝒪) π M_big) ∧
      ∀ (g : G_big) (x : M_big),
        MonoidAlgebra.single (π g) (1 : 𝒪) •
            Submodule.Quotient.mk (p := galDescentAugSubmodule (𝒪 := 𝒪) π M_big) x =
          Submodule.Quotient.mk (MonoidAlgebra.single g (1 : 𝒪) • x) := by
  let _ : Module (MonoidAlgebra 𝒪 G) (galDescentCoinvariants (𝒪 := 𝒪) π M_big) :=
    galDescentCoinvModule π hπ
  have hsingle : ∀ (g : G_big) (q : galDescentCoinvariants (𝒪 := 𝒪) π M_big),
      MonoidAlgebra.single (π g) (1 : 𝒪) • q = MonoidAlgebra.single g (1 : 𝒪) • q := by
    intro g q
    change ((MonoidAlgebra.liftNCRingHom
      (R := Module.End 𝒪 (galDescentCoinvariants (𝒪 := 𝒪) π M_big)) _ _
        (fun r g' ↦ Algebra.commute_algebraMap_left r _))
        (MonoidAlgebra.single (π g) (1 : 𝒪))) q = _
    rw [MonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
    change MonoidAlgebra.single (Function.surjInv hπ (π g)) (1 : 𝒪) • q =
      MonoidAlgebra.single g (1 : 𝒪) • q
    have hk : Function.surjInv hπ (π g) * g⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, Function.surjInv_eq hπ, mul_inv_cancel]
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    calc MonoidAlgebra.single (Function.surjInv hπ (π g)) (1 : 𝒪) • Submodule.Quotient.mk x
        = MonoidAlgebra.single (Function.surjInv hπ (π g) * g⁻¹) (1 : 𝒪) •
            (MonoidAlgebra.single g (1 : 𝒪) • Submodule.Quotient.mk x) := by
              rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul, inv_mul_cancel_right]
      _ = MonoidAlgebra.single g (1 : 𝒪) • Submodule.Quotient.mk x := by
            rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
              Submodule.Quotient.eq]
            exact Submodule.subset_span ⟨_, hk, MonoidAlgebra.single g (1 : 𝒪) • x, rfl⟩
  refine ⟨⟨fun r a q ↦ ?_⟩, fun g x ↦ by rw [hsingle g]; rfl⟩
  change ((MonoidAlgebra.liftNCRingHom
    (R := Module.End 𝒪 (galDescentCoinvariants (𝒪 := 𝒪) π M_big)) _ _
      (fun r' g' ↦ Algebra.commute_algebraMap_left r' _)) (r • a)) q =
    r • ((MonoidAlgebra.liftNCRingHom
      (R := Module.End 𝒪 (galDescentCoinvariants (𝒪 := 𝒪) π M_big)) _ _
        (fun r' g' ↦ Algebra.commute_algebraMap_left r' _)) a) q
  rw [← algebraMap_smul (MonoidAlgebra 𝒪 G) r a, smul_eq_mul, map_mul,
    show algebraMap 𝒪 (MonoidAlgebra 𝒪 G) r = MonoidAlgebra.single (1 : G) r from rfl,
    MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]
  rfl

/-- Compatibility of `MonoidAlgebra.mapDomainAlgHom 𝒪 𝒪 π` with `galDescentCoinvModule`. -/
theorem galDescent_coinv_mapDomain_smul (π : G_big →* G) (hπ : Function.Surjective π)
    (a : MonoidAlgebra 𝒪 G_big) (q : galDescentCoinvariants (𝒪 := 𝒪) π M_big) :
    let _ : Module (MonoidAlgebra 𝒪 G) (galDescentCoinvariants (𝒪 := 𝒪) π M_big) :=
      galDescentCoinvModule π hπ
    MonoidAlgebra.mapDomainAlgHom 𝒪 𝒪 π a • q = a • q := by
  dsimp only
  let _ : Module (MonoidAlgebra 𝒪 G) (galDescentCoinvariants (𝒪 := 𝒪) π M_big) :=
    galDescentCoinvModule (𝒪 := 𝒪) (M_big := M_big) π hπ
  have _ := (galDescent_coinv_smul_and_tower (𝒪 := 𝒪) (M_big := M_big) π hπ).1
  have hsingle := (galDescent_coinv_smul_and_tower (𝒪 := 𝒪) (M_big := M_big) π hπ).2
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [MonoidAlgebra.of_apply, galDescent_mapDomain_single]
    exact hsingle g x
  | add f₁ f₂ h₁ h₂ => rw [map_add, add_smul, add_smul, h₁, h₂]
  | smul r f hf => rw [map_smul, smul_assoc, smul_assoc, hf]

/-- Finite generation of $K$-coinvariants $(M_{\mathrm{big}})_K$ over $\mathcal{O}[G]$. -/
theorem galDescent_coinv_moduleFinite (π : G_big →* G) (hπ : Function.Surjective π)
    [Module.Finite (MonoidAlgebra 𝒪 G_big) M_big] :
    let _ : Module (MonoidAlgebra 𝒪 G) (galDescentCoinvariants (𝒪 := 𝒪) π M_big) :=
      galDescentCoinvModule π hπ
    Module.Finite (MonoidAlgebra 𝒪 G) (galDescentCoinvariants (𝒪 := 𝒪) π M_big) := by
  classical
  dsimp only
  let _ : Module (MonoidAlgebra 𝒪 G) (galDescentCoinvariants (𝒪 := 𝒪) π M_big) :=
    galDescentCoinvModule (𝒪 := 𝒪) (M_big := M_big) π hπ
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := MonoidAlgebra 𝒪 G_big) (M := M_big)
  let mkQ : M_big → galDescentCoinvariants (𝒪 := 𝒪) π M_big := Submodule.Quotient.mk
  refine ⟨⟨S.image mkQ, ?_⟩⟩
  rw [eq_top_iff]
  intro q _
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hx : x ∈ Submodule.span (MonoidAlgebra 𝒪 G_big) (S : Set M_big) := hS.symm ▸ trivial
  refine Submodule.span_induction
    (fun y hy ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem mkQ hy)))
    (Submodule.zero_mem _) (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
    (fun a y _ hy ↦ ?_) hx
  change Submodule.Quotient.mk (a • y) ∈ _
  rw [Submodule.Quotient.mk_smul, ← galDescent_coinv_mapDomain_smul π hπ a]
  exact Submodule.smul_mem _ _ hy

/-- Canonical `MonoidAlgebra 𝒪 G`-module structure on $K$-invariants $M_{\mathrm{big}}^K$. -/
@[expose, instance_reducible]
def galDescentInvModule (π : G_big →* G) (hπ : Function.Surjective π) :
    Module (MonoidAlgebra 𝒪 G) (galDescentInvariants (𝒪 := 𝒪) π M_big) := by
  let Inv := galDescentInvariants (𝒪 := 𝒪) π M_big
  have hlift : ∀ {g₁ g₂ : G_big}, π g₁ = π g₂ → ∀ x : Inv,
      MonoidAlgebra.single g₁ (1 : 𝒪) • x.1 = MonoidAlgebra.single g₂ (1 : 𝒪) • x.1 := by
    intro g₁ g₂ hpi x
    have hk : g₁ * g₂⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hpi, mul_inv_cancel]
    calc MonoidAlgebra.single g₁ (1 : 𝒪) • x.1
        = MonoidAlgebra.single g₂ (1 : 𝒪) •
            (MonoidAlgebra.single (g₁ * g₂⁻¹) (1 : 𝒪) • x.1) := by
            rw [smul_smul, MonoidAlgebra.single_mul_single, mul_one, mul_comm g₂,
              inv_mul_cancel_right]
      _ = MonoidAlgebra.single g₂ (1 : 𝒪) • x.1 := by rw [x.2 _ hk]
  let ρ : G →* Module.End 𝒪 Inv :=
    { toFun := fun g ↦
        { toFun := fun x ↦ ⟨MonoidAlgebra.single (Function.surjInv hπ g) (1 : 𝒪) • x.1,
            fun k hk ↦ by rw [smul_smul, mul_comm, ← smul_smul, x.2 k hk]⟩
          map_add' := fun x₁ x₂ ↦ Subtype.ext (smul_add _ x₁.1 x₂.1)
          map_smul' := fun r x ↦ Subtype.ext (by
            simp only [RingHom.id_apply]
            change MonoidAlgebra.single (Function.surjInv hπ g) (1 : 𝒪) • (r • x.1) =
              r • (MonoidAlgebra.single (Function.surjInv hπ g) (1 : 𝒪) • x.1)
            rw [← algebraMap_smul (MonoidAlgebra 𝒪 G_big) r x.1,
              ← algebraMap_smul (MonoidAlgebra 𝒪 G_big) r
                (MonoidAlgebra.single (Function.surjInv hπ g) (1 : 𝒪) • x.1),
              smul_smul, smul_smul, mul_comm]) }
      map_one' := by
        ext x
        change MonoidAlgebra.single (Function.surjInv hπ 1) (1 : 𝒪) • x.1 = x.1
        rw [hlift (g₂ := 1) (by rw [Function.surjInv_eq hπ, map_one]) x,
          ← MonoidAlgebra.one_def, one_smul]
      map_mul' := fun g₁ g₂ ↦ by
        ext x
        change MonoidAlgebra.single (Function.surjInv hπ (g₁ * g₂)) (1 : 𝒪) • x.1 =
          MonoidAlgebra.single (Function.surjInv hπ g₁) (1 : 𝒪) •
            (MonoidAlgebra.single (Function.surjInv hπ g₂) (1 : 𝒪) • x.1)
        have hpi : π (Function.surjInv hπ (g₁ * g₂)) =
            π (Function.surjInv hπ g₁ * Function.surjInv hπ g₂) := by
          rw [Function.surjInv_eq hπ, map_mul, Function.surjInv_eq hπ, Function.surjInv_eq hπ]
        rw [hlift hpi x, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul] }
  let hom : MonoidAlgebra 𝒪 G →+* Module.End 𝒪 Inv :=
    MonoidAlgebra.liftNCRingHom (algebraMap 𝒪 (Module.End 𝒪 Inv)) ρ
      (fun r g ↦ Algebra.commute_algebraMap_left r (ρ g))
  exact Module.compHom Inv hom

/-- Action of `MonoidAlgebra.single (π g) 1` on $K$-invariants matches `MonoidAlgebra.single g 1`
on `M_big`, and `IsScalarTower 𝒪 (MonoidAlgebra 𝒪 G) _` holds. -/
theorem galDescent_inv_smul_and_tower (π : G_big →* G) (hπ : Function.Surjective π) :
    let _ : Module (MonoidAlgebra 𝒪 G) (galDescentInvariants (𝒪 := 𝒪) π M_big) :=
      galDescentInvModule π hπ
    IsScalarTower 𝒪 (MonoidAlgebra 𝒪 G) (galDescentInvariants (𝒪 := 𝒪) π M_big) ∧
      ∀ (g : G_big) (x : galDescentInvariants (𝒪 := 𝒪) π M_big),
        (MonoidAlgebra.single (π g) (1 : 𝒪) • x).1 =
          MonoidAlgebra.single g (1 : 𝒪) • x.1 := by
  let _ : Module (MonoidAlgebra 𝒪 G) (galDescentInvariants (𝒪 := 𝒪) π M_big) :=
    galDescentInvModule π hπ
  refine ⟨⟨fun r a x ↦ ?_⟩, fun g x ↦ ?_⟩
  · change ((MonoidAlgebra.liftNCRingHom
      (R := Module.End 𝒪 (galDescentInvariants (𝒪 := 𝒪) π M_big)) _ _
        (fun r' g' ↦ Algebra.commute_algebraMap_left r' _)) (r • a)) x =
      r • ((MonoidAlgebra.liftNCRingHom
        (R := Module.End 𝒪 (galDescentInvariants (𝒪 := 𝒪) π M_big)) _ _
          (fun r' g' ↦ Algebra.commute_algebraMap_left r' _)) a) x
    rw [← algebraMap_smul (MonoidAlgebra 𝒪 G) r a, smul_eq_mul, map_mul,
      show algebraMap 𝒪 (MonoidAlgebra 𝒪 G) r = MonoidAlgebra.single (1 : G) r from rfl,
      MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]
    rfl
  · change (((MonoidAlgebra.liftNCRingHom
      (R := Module.End 𝒪 (galDescentInvariants (𝒪 := 𝒪) π M_big)) _ _
        (fun r' g' ↦ Algebra.commute_algebraMap_left r' _))
        (MonoidAlgebra.single (π g) (1 : 𝒪))) x).1 = _
    rw [MonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
    change MonoidAlgebra.single (Function.surjInv hπ (π g)) (1 : 𝒪) • x.1 =
      MonoidAlgebra.single g (1 : 𝒪) • x.1
    have hk : Function.surjInv hπ (π g) * g⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, Function.surjInv_eq hπ, mul_inv_cancel]
    calc MonoidAlgebra.single (Function.surjInv hπ (π g)) (1 : 𝒪) • x.1
        = MonoidAlgebra.single g (1 : 𝒪) •
            (MonoidAlgebra.single (Function.surjInv hπ (π g) * g⁻¹) (1 : 𝒪) • x.1) := by
              rw [smul_smul, MonoidAlgebra.single_mul_single, mul_one, mul_comm g,
                inv_mul_cancel_right]
      _ = MonoidAlgebra.single g (1 : 𝒪) • x.1 := by rw [x.2 _ hk]

/-- Character algebra homomorphisms commute with `MonoidAlgebra.mapDomainAlgHom 𝒪 𝒪 π`. -/
@[simp]
theorem galDescent_charAlgHom_comp_mapDomain (π : G_big →* G) (ψ : G →* 𝒪ˣ) :
    (brumerSinnottCharAlgHom ψ).comp (MonoidAlgebra.mapDomainAlgHom 𝒪 𝒪 π) =
      brumerSinnottCharAlgHom (galDescentInflateChar π ψ) := by
  ext g
  simp [brumerSinnott_charAlgHom_single, galDescentInflateChar]

/-- **Exact Character-Coinvariants Base-Change Isomorphism (No $\ell \nmid |K|$ Needed)**:
for every surjective homomorphism $\pi : G_{\mathrm{big}} \twoheadrightarrow G$ and character
$\psi : G \to^\times \mathcal{O}^\times$,
$\mathcal{O} \otimes_{\mathcal{O}[G], \psi} (M_{\mathrm{big}})_K \simeq_{\mathcal{O}}
\mathcal{O} \otimes_{\mathcal{O}[G_{\mathrm{big}}], \psi \circ \pi} M_{\mathrm{big}}$. -/
def galDescentBaseChangeCoinvEquiv (π : G_big →* G) (hπ : Function.Surjective π)
    (ψ : G →* 𝒪ˣ) :
    let _ : Module (MonoidAlgebra 𝒪 G) (galDescentCoinvariants (𝒪 := 𝒪) π M_big) :=
      galDescentCoinvModule π hπ
    let _ : Algebra (MonoidAlgebra 𝒪 G) 𝒪 := (brumerSinnottCharAlgHom ψ).toRingHom.toAlgebra
    let _ : Algebra (MonoidAlgebra 𝒪 G_big) 𝒪 :=
      (brumerSinnottCharAlgHom (galDescentInflateChar π ψ)).toRingHom.toAlgebra
    (𝒪 ⊗[MonoidAlgebra 𝒪 G] galDescentCoinvariants (𝒪 := 𝒪) π M_big) ≃ₗ[𝒪]
      (𝒪 ⊗[MonoidAlgebra 𝒪 G_big] M_big) := by
  let _ : Module (MonoidAlgebra 𝒪 G) (galDescentCoinvariants (𝒪 := 𝒪) π M_big) :=
    galDescentCoinvModule (𝒪 := 𝒪) (M_big := M_big) π hπ
  have _ := (galDescent_coinv_smul_and_tower (𝒪 := 𝒪) (M_big := M_big) π hπ).1
  let _ : Algebra (MonoidAlgebra 𝒪 G) 𝒪 := (brumerSinnottCharAlgHom ψ).toRingHom.toAlgebra
  let _ : Algebra (MonoidAlgebra 𝒪 G_big) 𝒪 :=
    (brumerSinnottCharAlgHom (galDescentInflateChar π ψ)).toRingHom.toAlgebra
  have _ : SMulCommClass (MonoidAlgebra 𝒪 G_big) (MonoidAlgebra 𝒪 G) 𝒪 :=
    ⟨fun ab a r ↦ by
      change brumerSinnottCharAlgHom (galDescentInflateChar π ψ) ab *
          (brumerSinnottCharAlgHom ψ a * r) =
        brumerSinnottCharAlgHom ψ a *
          (brumerSinnottCharAlgHom (galDescentInflateChar π ψ) ab * r)
      ring⟩
  let I := galDescentAugSubmodule (𝒪 := 𝒪) π M_big
  have hkill : ∀ z ∈ I, (1 : 𝒪) ⊗ₜ[MonoidAlgebra 𝒪 G_big] z =
      (0 : 𝒪 ⊗[MonoidAlgebra 𝒪 G_big] M_big) := by
    intro z hz
    refine Submodule.span_induction ?_ (TensorProduct.tmul_zero _ _)
      (fun u v _ _ hu hv ↦ by rw [TensorProduct.tmul_add, hu, hv, add_zero])
      (fun a u _ hu ↦ ?_) hz
    · rintro _ ⟨k, hk, x, rfl⟩
      rw [TensorProduct.tmul_sub, ← TensorProduct.smul_tmul]
      change (brumerSinnottCharAlgHom (galDescentInflateChar π ψ)
          (MonoidAlgebra.single k (1 : 𝒪)) * (1 : 𝒪)) ⊗ₜ[MonoidAlgebra 𝒪 G_big] x -
        (1 : 𝒪) ⊗ₜ[MonoidAlgebra 𝒪 G_big] x = 0
      rw [brumerSinnott_charAlgHom_single_one, galDescentInflateChar, MonoidHom.comp_apply,
        MonoidHom.mem_ker.mp hk, map_one, Units.val_one, one_mul, sub_self]
    · have hsc : (1 : 𝒪) ⊗ₜ[MonoidAlgebra 𝒪 G_big] u = 0 := hu
      rw [← TensorProduct.smul_tmul]
      change (brumerSinnottCharAlgHom (galDescentInflateChar π ψ) a * (1 : 𝒪))
        ⊗ₜ[MonoidAlgebra 𝒪 G_big] u = 0
      rw [← smul_eq_mul, ← TensorProduct.smul_tmul', hsc, smul_zero]
  let rawMap (r : 𝒪) : M_big →ₗ[MonoidAlgebra 𝒪 G_big] (𝒪 ⊗[MonoidAlgebra 𝒪 G_big] M_big) :=
    { toFun := fun x ↦ r ⊗ₜ[MonoidAlgebra 𝒪 G_big] x
      map_add' := fun x₁ x₂ ↦ TensorProduct.tmul_add r x₁ x₂
      map_smul' := fun ab x ↦ by
        change r ⊗ₜ[MonoidAlgebra 𝒪 G_big] (ab • x) =
          (brumerSinnottCharAlgHom (galDescentInflateChar π ψ) ab) •
            (r ⊗ₜ[MonoidAlgebra 𝒪 G_big] x)
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul]; rfl }
  let quotBig (r : 𝒪) : (M_big ⧸ I) →ₗ[MonoidAlgebra 𝒪 G_big]
      (𝒪 ⊗[MonoidAlgebra 𝒪 G_big] M_big) :=
    Submodule.liftQ I (rawMap r) (fun z hz ↦ by
      rw [LinearMap.mem_ker]
      change r ⊗ₜ[MonoidAlgebra 𝒪 G_big] z = 0
      simpa [TensorProduct.smul_tmul'] using congrArg (r • ·) (hkill z hz))
  let quotMap (r : 𝒪) : (M_big ⧸ I) →ₗ[MonoidAlgebra 𝒪 G] (𝒪 ⊗[MonoidAlgebra 𝒪 G_big] M_big) :=
    { toFun := quotBig r
      map_add' := (quotBig r).map_add
      map_smul' := fun a q ↦ by
        obtain ⟨ab, rfl⟩ := galDescent_mapDomain_surj (𝒪 := 𝒪) π hπ a
        rw [galDescent_coinv_mapDomain_smul π hπ ab, (quotBig r).map_smul ab q]
        change (brumerSinnottCharAlgHom (galDescentInflateChar π ψ) ab) • quotBig r q =
          (brumerSinnottCharAlgHom ψ (MonoidAlgebra.mapDomainAlgHom 𝒪 𝒪 π ab)) • quotBig r q
        rw [← AlgHom.comp_apply, galDescent_charAlgHom_comp_mapDomain] }
  let bilFwd : 𝒪 →ₗ[MonoidAlgebra 𝒪 G]
      ((M_big ⧸ I) →ₗ[MonoidAlgebra 𝒪 G] (𝒪 ⊗[MonoidAlgebra 𝒪 G_big] M_big)) :=
    { toFun := quotMap
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I q
        exact TensorProduct.add_tmul r₁ r₂ x
      map_smul' := fun a r ↦ LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I q
        change (brumerSinnottCharAlgHom ψ a * r) ⊗ₜ[MonoidAlgebra 𝒪 G_big] x =
          (brumerSinnottCharAlgHom ψ a) • (r ⊗ₜ[MonoidAlgebra 𝒪 G_big] x)
        rw [TensorProduct.smul_tmul', smul_eq_mul] }
  let fwd : (𝒪 ⊗[MonoidAlgebra 𝒪 G] (M_big ⧸ I)) →ₗ[𝒪] (𝒪 ⊗[MonoidAlgebra 𝒪 G_big] M_big) :=
    { toFun := TensorProduct.lift bilFwd
      map_add' := (TensorProduct.lift bilFwd).map_add
      map_smul' := fun s t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul r q =>
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I q
          change (s * r) ⊗ₜ[MonoidAlgebra 𝒪 G_big] x = s • (r ⊗ₜ[MonoidAlgebra 𝒪 G_big] x)
          rw [TensorProduct.smul_tmul', smul_eq_mul]
        | add t₁ t₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add] }
  let bilBwd : 𝒪 →ₗ[MonoidAlgebra 𝒪 G_big]
      (M_big →ₗ[MonoidAlgebra 𝒪 G_big] (𝒪 ⊗[MonoidAlgebra 𝒪 G] (M_big ⧸ I))) :=
    { toFun := fun r ↦
        { toFun := fun x ↦ r ⊗ₜ[MonoidAlgebra 𝒪 G] Submodule.Quotient.mk x
          map_add' := fun x₁ x₂ ↦ by rw [Submodule.Quotient.mk_add, TensorProduct.tmul_add]
          map_smul' := fun ab x ↦ by
            change r ⊗ₜ[MonoidAlgebra 𝒪 G] Submodule.Quotient.mk (ab • x) =
              (brumerSinnottCharAlgHom (galDescentInflateChar π ψ) ab) •
                (r ⊗ₜ[MonoidAlgebra 𝒪 G] Submodule.Quotient.mk x)
            rw [Submodule.Quotient.mk_smul, ← galDescent_coinv_mapDomain_smul π hπ ab,
              ← TensorProduct.smul_tmul, ← galDescent_charAlgHom_comp_mapDomain π ψ,
              AlgHom.comp_apply, TensorProduct.smul_tmul', smul_eq_mul]
            rfl }
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun x ↦ TensorProduct.add_tmul r₁ r₂ _
      map_smul' := fun ab r ↦ LinearMap.ext fun x ↦ by
        change (brumerSinnottCharAlgHom (galDescentInflateChar π ψ) ab * r)
            ⊗ₜ[MonoidAlgebra 𝒪 G] Submodule.Quotient.mk x =
          (brumerSinnottCharAlgHom (galDescentInflateChar π ψ) ab) •
            (r ⊗ₜ[MonoidAlgebra 𝒪 G] Submodule.Quotient.mk x)
        rw [TensorProduct.smul_tmul', smul_eq_mul] }
  let bwd : (𝒪 ⊗[MonoidAlgebra 𝒪 G_big] M_big) →ₗ[𝒪] (𝒪 ⊗[MonoidAlgebra 𝒪 G] (M_big ⧸ I)) :=
    { toFun := TensorProduct.lift bilBwd
      map_add' := (TensorProduct.lift bilBwd).map_add
      map_smul' := fun s t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul r x =>
          change (s * r) ⊗ₜ[MonoidAlgebra 𝒪 G] Submodule.Quotient.mk x =
            s • (r ⊗ₜ[MonoidAlgebra 𝒪 G] Submodule.Quotient.mk x)
          rw [TensorProduct.smul_tmul', smul_eq_mul]
        | add t₁ t₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add] }
  exact LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul r x => rfl
      | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂])
    (LinearMap.ext fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul r q =>
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I q
        rfl
      | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂])

end CoinvariantsAndInvariants

/-! ### 3. DVR Subquotient Monotonicity & Galois Co-Descent of Fitting Ideals -/

section DvrFittingSubquotientDescent

variable {𝒪 A B : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [AddCommGroup A] [Module 𝒪 A] [Module.Finite 𝒪 A]
  [AddCommGroup B] [Module 𝒪 B] [Module.Finite 𝒪 B]

/-- **DVR Fitting-Ideal Monotonicity on Injective Maps**:
over a DVR $\mathcal{O}$, any injective $\mathcal{O}$-linear map $A \hookrightarrow B$ reverses
the zeroth Fitting ideal: $\mathrm{Fitt}_0^{\mathcal{O}}(B) \le
\mathrm{Fitt}_0^{\mathcal{O}}(A)$. -/
theorem galDescent_dvr_fitting_of_injective (f : A →ₗ[𝒪] B) (hf : Function.Injective f) :
    TauCeti.fittingIdeal 𝒪 B 0 ≤ TauCeti.fittingIdeal 𝒪 A 0 := by
  by_cases hB : Module.length 𝒪 B < ⊤
  · have hA_le : Module.length 𝒪 A ≤ Module.length 𝒪 B :=
      Module.length_le_of_injective f hf
    have hA : Module.length 𝒪 A < ⊤ := lt_of_le_of_lt hA_le hB
    rw [brumerSinnott_dvr_fittingIdeal_zero_eq_maximalIdeal_pow hB,
      brumerSinnott_dvr_fittingIdeal_zero_eq_maximalIdeal_pow hA]
    have hnat : ENat.toNat (Module.length 𝒪 A) ≤ ENat.toNat (Module.length 𝒪 B) := by
      rw [← ENat.natCast_toNat hA.ne, ← ENat.natCast_toNat hB.ne,
        ENat.natCast_le_natCast] at hA_le
      exact hA_le
    exact Ideal.pow_le_pow_right hnat
  · have hbot : TauCeti.fittingIdeal 𝒪 B 0 = ⊥ := by
      by_contra hne
      exact hB (brumerSinnott_dvr_length_lt_top_of_ne_bot_le_annihilator hne
        TauCeti.fittingIdeal_zero_le_annihilator)
    rw [hbot]; exact bot_le

/-- **DVR Subquotient Fitting-Ideal Descent**:
if $A$ is a subquotient of $B$ over a DVR $\mathcal{O}$ ($S \le B$ with $S \twoheadrightarrow A$),
then $\mathrm{Fitt}_0^{\mathcal{O}}(B) \le \mathrm{Fitt}_0^{\mathcal{O}}(A)$, and every bound
$(\eta) \le \mathrm{Fitt}_0^{\mathcal{O}}(B)$ descends unconditionally to $A$ with
$\mathrm{length}_{\mathcal{O}}(A) \le \mathrm{length}_{\mathcal{O}}(B) \le
\mathrm{length}_{\mathcal{O}}(\mathcal{O}/(\eta))$ and strict finiteness $< \infty$ whenever
$\eta \ne 0$. -/
theorem galDescent_dvr_fitting_of_subquotient {S : Submodule 𝒪 B} (q : S →ₗ[𝒪] A)
    (hq : Function.Surjective q) {η : 𝒪}
    (hfit : Ideal.span {η} ≤ TauCeti.fittingIdeal 𝒪 B 0) :
    TauCeti.fittingIdeal 𝒪 B 0 ≤ TauCeti.fittingIdeal 𝒪 A 0 ∧
      Ideal.span {η} ≤ TauCeti.fittingIdeal 𝒪 A 0 ∧
      Module.length 𝒪 A ≤ Module.length 𝒪 B ∧
      Module.length 𝒪 A ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) ∧
      (η ≠ 0 → Module.length 𝒪 A < ⊤) := by
  have _ : Module.Finite 𝒪 S := inferInstance
  have hfit_sub : TauCeti.fittingIdeal 𝒪 B 0 ≤ TauCeti.fittingIdeal 𝒪 A 0 :=
    (galDescent_dvr_fitting_of_injective S.subtype S.injective_subtype).trans
      (TauCeti.fittingIdeal_le_of_surjective hq 0)
  have hfitA : Ideal.span {η} ≤ TauCeti.fittingIdeal 𝒪 A 0 := hfit.trans hfit_sub
  have hlen_le : Module.length 𝒪 A ≤ Module.length 𝒪 B :=
    (Module.length_le_of_surjective q hq).trans
      (Module.length_le_of_injective S.subtype S.injective_subtype)
  obtain ⟨hlen_quot, hlt⟩ := brumerSinnott_dvr_length_le_quot_of_le_fittingIdeal hfitA
  exact ⟨hfit_sub, hfitA, hlen_le, hlen_quot,
    fun hη ↦ hlt (mt Ideal.span_singleton_eq_bot.mp hη)⟩

end DvrFittingSubquotientDescent

section MainCoDescentTheorems

variable {G_big G 𝒪 M_big M_small : Type*} [CommGroup G_big] [Fintype G_big]
  [CommGroup G] [Fintype G] [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [AddCommGroup M_big] [Module (MonoidAlgebra 𝒪 G_big) M_big]
  [Module 𝒪 M_big] [IsScalarTower 𝒪 (MonoidAlgebra 𝒪 G_big) M_big]
  [AddCommGroup M_small] [Module (MonoidAlgebra 𝒪 G) M_small]
  [Module 𝒪 M_small] [IsScalarTower 𝒪 (MonoidAlgebra 𝒪 G) M_small]

omit [Fintype G_big] in
/-- **Galois Co-Descent along a Coinvariants Surjection $(M_{\mathrm{big}})_K \twoheadrightarrow
M_{\mathrm{small}}$**:
for $|G| \in \mathcal{O}^\times$ and any $G$-equivariant surjection
$(M_{\mathrm{big}})_K \twoheadrightarrow M_{\mathrm{small}}$, every Fitting-ideal inclusion
$(\eta) \le \mathrm{Fitt}_0^{\mathcal{O}}(\mathcal{O} \otimes_{\mathcal{O}[G_{\mathrm{big}}],
\psi \circ \pi} M_{\mathrm{big}})$ descends unconditionally to $(M_{\mathrm{small}})_\psi$
with strict finiteness $< \infty$ whenever $\eta \ne 0$ (no assumption on $|K|$ needed!). -/
theorem galDescent_fitting_descent_of_coinv_surj [Module.Finite (MonoidAlgebra 𝒪 G_big) M_big]
    (π : G_big →* G) (hπ : Function.Surjective π) (hG : IsUnit (Fintype.card G : 𝒪))
    (f : let _ := galDescentCoinvModule (𝒪 := 𝒪) (M_big := M_big) π hπ
         galDescentCoinvariants (𝒪 := 𝒪) π M_big →ₗ[MonoidAlgebra 𝒪 G] M_small)
    (hf : Function.Surjective f) (ψ : G →* 𝒪ˣ) {η : 𝒪}
    (hfit : let _ : Algebra (MonoidAlgebra 𝒪 G_big) 𝒪 :=
              (brumerSinnottCharAlgHom (galDescentInflateChar π ψ)).toRingHom.toAlgebra
            Ideal.span {η} ≤
              TauCeti.fittingIdeal 𝒪 (𝒪 ⊗[MonoidAlgebra 𝒪 G_big] M_big) 0) :
    let _ : Module.Finite (MonoidAlgebra 𝒪 G) M_small :=
      let _ := galDescentCoinvModule (𝒪 := 𝒪) (M_big := M_big) π hπ
      let _ := galDescent_coinv_moduleFinite (𝒪 := 𝒪) (M_big := M_big) π hπ
      Module.Finite.of_surjective f hf
    let H_ψ := charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 M_small) ψ
    let _ : Module.Finite 𝒪 H_ψ := brumerSinnott_moduleFinite_isotypic hG ψ
    Ideal.span {η} ≤ TauCeti.fittingIdeal 𝒪 H_ψ 0 ∧
      Module.length 𝒪 H_ψ ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) ∧
      (η ≠ 0 → Module.length 𝒪 H_ψ < ⊤) := by
  dsimp only
  let _ := galDescentCoinvModule (𝒪 := 𝒪) (M_big := M_big) π hπ
  have _ := galDescent_coinv_moduleFinite (𝒪 := 𝒪) (M_big := M_big) π hπ
  have _ : Module.Finite (MonoidAlgebra 𝒪 G) M_small := Module.Finite.of_surjective f hf
  let H_ψ := charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 M_small) ψ
  have _ : Module.Finite 𝒪 H_ψ := brumerSinnott_moduleFinite_isotypic hG ψ
  let _ : Algebra (MonoidAlgebra 𝒪 G) 𝒪 := (brumerSinnottCharAlgHom ψ).toRingHom.toAlgebra
  let _ : Algebra (MonoidAlgebra 𝒪 G_big) 𝒪 :=
    (brumerSinnottCharAlgHom (galDescentInflateChar π ψ)).toRingHom.toAlgebra
  let eSmall := brumerSinnottBaseChangeEquivIsotypic (H := M_small) hG ψ
  let eCoinv := galDescentBaseChangeCoinvEquiv (𝒪 := 𝒪) (M_big := M_big) π hπ ψ
  let q : (𝒪 ⊗[MonoidAlgebra 𝒪 G_big] M_big) →ₗ[𝒪] H_ψ :=
    eSmall.toLinearMap.comp ((f.baseChange 𝒪).comp eCoinv.symm.toLinearMap)
  have hq : Function.Surjective q :=
    eSmall.surjective.comp ((LinearMap.baseChange_surjective 𝒪 hf).comp eCoinv.symm.surjective)
  have hfit_H : Ideal.span {η} ≤ TauCeti.fittingIdeal 𝒪 H_ψ 0 :=
    hfit.trans (TauCeti.fittingIdeal_le_of_surjective hq 0)
  obtain ⟨hlen_le, hlt⟩ := brumerSinnott_dvr_length_le_quot_of_le_fittingIdeal hfit_H
  exact ⟨hfit_H, hlen_le, fun hη ↦ hlt (mt Ideal.span_singleton_eq_bot.mp hη)⟩

/-- **Coprime-Order Coinvariants Galois Co-Descent between Isotypic Submodules**:
when $|G_{\mathrm{big}}| \in \mathcal{O}^\times$, any Fitting-ideal inclusion
$(\eta) \le \mathrm{Fitt}_0^{\mathcal{O}}((M_{\mathrm{big}})_{\psi \circ \pi})$ descends along
$(M_{\mathrm{big}})_K \twoheadrightarrow M_{\mathrm{small}}$ to $(M_{\mathrm{small}})_\psi$ with
strict finiteness $< \infty$ whenever $\eta \ne 0$. -/
theorem galDescent_fitting_descent_isotypic_of_coinv_surj
    [Module.Finite (MonoidAlgebra 𝒪 G_big) M_big]
    [Module.Finite (MonoidAlgebra 𝒪 G) M_small]
    (π : G_big →* G) (hπ : Function.Surjective π)
    (hG_big : IsUnit (Fintype.card G_big : 𝒪)) (hG : IsUnit (Fintype.card G : 𝒪))
    (f : let _ := galDescentCoinvModule (𝒪 := 𝒪) (M_big := M_big) π hπ
         galDescentCoinvariants (𝒪 := 𝒪) π M_big →ₗ[MonoidAlgebra 𝒪 G] M_small)
    (hf : Function.Surjective f) (ψ : G →* 𝒪ˣ) {η : 𝒪}
    (hfit : let H_big := charIsotypicSubmodule
              (brumerSinnottRepOfGroupRingModule G_big 𝒪 M_big) (galDescentInflateChar π ψ)
            let _ : Module.Finite 𝒪 H_big :=
              brumerSinnott_moduleFinite_isotypic hG_big (galDescentInflateChar π ψ)
            Ideal.span {η} ≤ TauCeti.fittingIdeal 𝒪 H_big 0) :
    let H_ψ := charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 M_small) ψ
    let _ : Module.Finite 𝒪 H_ψ := brumerSinnott_moduleFinite_isotypic hG ψ
    Ideal.span {η} ≤ TauCeti.fittingIdeal 𝒪 H_ψ 0 ∧
      Module.length 𝒪 H_ψ ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) ∧
      (η ≠ 0 → Module.length 𝒪 H_ψ < ⊤) := by
  dsimp only
  let _ : Algebra (MonoidAlgebra 𝒪 G_big) 𝒪 :=
    (brumerSinnottCharAlgHom (galDescentInflateChar π ψ)).toRingHom.toAlgebra
  let eBig := brumerSinnottBaseChangeEquivIsotypic (H := M_big) hG_big
    (galDescentInflateChar π ψ)
  have _ : Module.Finite 𝒪
      (charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G_big 𝒪 M_big)
        (galDescentInflateChar π ψ)) :=
    brumerSinnott_moduleFinite_isotypic hG_big (galDescentInflateChar π ψ)
  have hfit_bc : Ideal.span {η} ≤
      TauCeti.fittingIdeal 𝒪 (𝒪 ⊗[MonoidAlgebra 𝒪 G_big] M_big) 0 := by
    rwa [TauCeti.fittingIdeal_congr eBig 0]
  exact galDescent_fitting_descent_of_coinv_surj π hπ hG f hf ψ hfit_bc

/-- **Galois Co-Descent along an Invariants Injection $M_{\mathrm{small}} \hookrightarrow
M_{\mathrm{big}}^K$**:
if $|G_{\mathrm{big}}| \in \mathcal{O}^\times$ and $\iota : M_{\mathrm{small}} \hookrightarrow
M_{\mathrm{big}}^K$ is a $G$-equivariant injection, then $(M_{\mathrm{small}})_\psi$ embeds
$\mathcal{O}$-linearly into $(M_{\mathrm{big}})_{\psi \circ \pi}$, descending any Fitting-ideal
inclusion unconditionally to $(M_{\mathrm{small}})_\psi$ with strict finiteness $< \infty$
whenever $\eta \ne 0$. -/
theorem galDescent_fitting_descent_of_inv_inj
    [Module.Finite (MonoidAlgebra 𝒪 G_big) M_big] [Module.Finite (MonoidAlgebra 𝒪 G) M_small]
    (π : G_big →* G) (hπ : Function.Surjective π)
    (hG_big : IsUnit (Fintype.card G_big : 𝒪)) (hG : IsUnit (Fintype.card G : 𝒪))
    (ι : let _ := galDescentInvModule (𝒪 := 𝒪) (M_big := M_big) π hπ
         M_small →ₗ[MonoidAlgebra 𝒪 G] galDescentInvariants (𝒪 := 𝒪) π M_big)
    (hι : Function.Injective ι) (ψ : G →* 𝒪ˣ) {η : 𝒪}
    (hfit : let H_big := charIsotypicSubmodule
              (brumerSinnottRepOfGroupRingModule G_big 𝒪 M_big) (galDescentInflateChar π ψ)
            let _ : Module.Finite 𝒪 H_big :=
              brumerSinnott_moduleFinite_isotypic hG_big (galDescentInflateChar π ψ)
            Ideal.span {η} ≤ TauCeti.fittingIdeal 𝒪 H_big 0) :
    let H_ψ := charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 M_small) ψ
    let _ : Module.Finite 𝒪 H_ψ := brumerSinnott_moduleFinite_isotypic hG ψ
    Ideal.span {η} ≤ TauCeti.fittingIdeal 𝒪 H_ψ 0 ∧
      Module.length 𝒪 H_ψ ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) ∧
      (η ≠ 0 → Module.length 𝒪 H_ψ < ⊤) := by
  dsimp only
  let _ := galDescentInvModule (𝒪 := 𝒪) (M_big := M_big) π hπ
  obtain ⟨hinv_tower, hinv_smul⟩ :=
    galDescent_inv_smul_and_tower (𝒪 := 𝒪) (M_big := M_big) π hπ
  have _ := hinv_tower
  let ρ_small := brumerSinnottRepOfGroupRingModule G 𝒪 M_small
  let ρ_big := brumerSinnottRepOfGroupRingModule G_big 𝒪 M_big
  let H_ψ := charIsotypicSubmodule ρ_small ψ
  let H_big := charIsotypicSubmodule ρ_big (galDescentInflateChar π ψ)
  have _ : Module.Finite 𝒪 H_ψ := brumerSinnott_moduleFinite_isotypic hG ψ
  have _ : Module.Finite 𝒪 H_big :=
    brumerSinnott_moduleFinite_isotypic hG_big (galDescentInflateChar π ψ)
  have himg : ∀ y : H_ψ, (ι y.1).1 ∈ H_big := fun y ↦ by
    have heig : ∀ g : G, MonoidAlgebra.single g (1 : 𝒪) • y.1 = (ψ g : 𝒪) • y.1 := fun g ↦ by
      obtain ⟨z, hz⟩ := y.2; rw [← hz]
      exact (unscaledCharSum_equivariant_and_sum_eq ρ_small).1 ψ g z
    have hsmul_all : ∀ a : MonoidAlgebra 𝒪 G_big,
        a • (ι y.1).1 = brumerSinnottCharAlgHom (galDescentInflateChar π ψ) a • (ι y.1).1 := by
      intro a
      induction a using MonoidAlgebra.induction_on with
      | of g =>
        rw [MonoidAlgebra.of_apply, brumerSinnott_charAlgHom_single_one,
          ← hinv_smul g (ι y.1), ← map_smul, heig (π g)]
        rw [← algebraMap_smul (MonoidAlgebra 𝒪 G) (ψ (π g) : 𝒪) y.1, map_smul, algebraMap_smul]
        rfl
      | add f₁ f₂ h₁ h₂ => rw [add_smul, map_add, add_smul, h₁, h₂]
      | smul r f hf => rw [smul_assoc, map_smul, smul_assoc, hf]
    have hsmul_big :
        brumerSinnottCharIdempotent hG_big (galDescentInflateChar π ψ) • (ι y.1).1 =
          (ι y.1).1 := by
      rw [hsmul_all, brumerSinnott_charAlgHom_charIdempotent_self, one_smul]
    rw [← hsmul_big]
    exact brumerSinnott_charIdempotent_smul_mem hG_big (galDescentInflateChar π ψ) (ι y.1).1
  let j : H_ψ →ₗ[𝒪] H_big :=
    { toFun := fun y ↦ ⟨(ι y.1).1, himg y⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (by
        change (ι (y₁.1 + y₂.1)).1 = (ι y₁.1).1 + (ι y₂.1).1; rw [map_add]; rfl)
      map_smul' := fun r y ↦ Subtype.ext (by
        change (ι (r • y.1)).1 = r • (ι y.1).1
        rw [← algebraMap_smul (MonoidAlgebra 𝒪 G) r y.1, map_smul, algebraMap_smul]; rfl) }
  have hj_inj : Function.Injective j := fun y₁ y₂ h ↦
    Subtype.ext <| hι (Subtype.ext (congrArg (Subtype.val : H_big → M_big) h))
  have hfit_H : Ideal.span {η} ≤ TauCeti.fittingIdeal 𝒪 H_ψ 0 :=
    hfit.trans (galDescent_dvr_fitting_of_injective j hj_inj)
  obtain ⟨hlen_le, hlt⟩ := brumerSinnott_dvr_length_le_quot_of_le_fittingIdeal hfit_H
  exact ⟨hfit_H, hlen_le, fun hη ↦ hlt (mt Ideal.span_singleton_eq_bot.mp hη)⟩

/-- **Combined Equivariant Brumer–Stickelberger Co-Descent**:
if `brumerSinnottHigherTheta c_big h2 hG_big b ∈ Fitt_0^{𝒪[G_big]}(M_big)` and
$(M_{\mathrm{big}})_K \twoheadrightarrow M_{\mathrm{small}}$, then simultaneously for EVERY odd
character $\psi : G \to^\times \mathcal{O}^\times$ ($\psi(c) = -1$),
`Ideal.span {b (ψ ∘ π)} ≤ Fitt_0^𝒪((M_small)_ψ)` with DVR colength bound and strict finiteness
`< ⊤` whenever $b(\psi \circ \pi) \ne 0$. -/
theorem galDescent_equivariant_higherTheta_descent
    [Module.Finite (MonoidAlgebra 𝒪 G_big) M_big]
    [Module.Finite (MonoidAlgebra 𝒪 G) M_small]
    (π : G_big →* G) (hπ : Function.Surjective π)
    {c_big : G_big} {c : G} (hc : π c_big = c)
    (h2 : IsUnit (2 : 𝒪)) (hG_big : IsUnit (Fintype.card G_big : 𝒪))
    (hG : IsUnit (Fintype.card G : 𝒪)) {b : (G_big →* 𝒪ˣ) → 𝒪}
    (hmem : brumerSinnottHigherTheta c_big h2 hG_big b ∈
      TauCeti.fittingIdeal (MonoidAlgebra 𝒪 G_big) M_big 0)
    (f : let _ := galDescentCoinvModule (𝒪 := 𝒪) (M_big := M_big) π hπ
         galDescentCoinvariants (𝒪 := 𝒪) π M_big →ₗ[MonoidAlgebra 𝒪 G] M_small)
    (hf : Function.Surjective f) {ψ : G →* 𝒪ˣ} (hodd : ψ c = -1) :
    let H_ψ := charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G 𝒪 M_small) ψ
    let _ : Module.Finite 𝒪 H_ψ := brumerSinnott_moduleFinite_isotypic hG ψ
    Ideal.span {b (galDescentInflateChar π ψ)} ≤ TauCeti.fittingIdeal 𝒪 H_ψ 0 ∧
      Module.length 𝒪 H_ψ ≤
        Module.length 𝒪 (𝒪 ⧸ Ideal.span {b (galDescentInflateChar π ψ)}) ∧
      (b (galDescentInflateChar π ψ) ≠ 0 → Module.length 𝒪 H_ψ < ⊤) := by
  dsimp only
  have hodd_big : galDescentInflateChar π ψ c_big = -1 :=
    ((galDescent_inflateChar_unique_odd π hπ hc).2.1 ψ).mp hodd
  let _ : Algebra (MonoidAlgebra 𝒪 G_big) 𝒪 :=
    (brumerSinnottCharAlgHom (galDescentInflateChar π ψ)).toRingHom.toAlgebra
  have hfit_big : Ideal.span {b (galDescentInflateChar π ψ)} ≤
      TauCeti.fittingIdeal 𝒪 (𝒪 ⊗[MonoidAlgebra 𝒪 G_big] M_big) 0 := by
    rw [TauCeti.fittingIdeal_baseChange, Ideal.span_singleton_le_iff_mem]
    have hmap := Ideal.mem_map_of_mem
      (brumerSinnottCharAlgHom (galDescentInflateChar π ψ)).toRingHom hmem
    rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      brumerSinnott_charAlgHom_higherTheta_odd h2 hG_big b hodd_big] at hmap
  exact galDescent_fitting_descent_of_coinv_surj π hπ hG f hf ψ hfit_big

end MainCoDescentTheorems

/-! ### 4. Ground Realization & Sharpness -/

section GroundRealizationsAndSharpness

/-- Canonical surjection $\mathbb{Z}/4\mathbb{Z} \twoheadrightarrow \mathbb{Z}/2\mathbb{Z}$
(multiplicative notation) for ground Galois co-descent verification. -/
@[expose]
def galDescentZmod4To2 : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2))

private theorem galDescent_zmod4To2_surj : Function.Surjective galDescentZmod4To2 := by
  intro g
  refine ⟨Multiplicative.ofAdd ((Multiplicative.toAdd g).val : ZMod 4), ?_⟩
  change Multiplicative.ofAdd (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)
    ((Multiplicative.toAdd g).val : ZMod 4)) = g
  rw [map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]

private def galDescentSignChar {R : Type*} [CommRing R] :
    Multiplicative (ZMod 2) →* Rˣ where
  toFun g := (-1 : Rˣ) ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' g₁ g₂ := by
    change (-1 : Rˣ) ^ ((Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ : ZMod 2).val) =
      (-1 : Rˣ) ^ (Multiplicative.toAdd g₁).val * (-1 : Rˣ) ^ (Multiplicative.toAdd g₂).val
    rw [← pow_add, ZMod.val_add]
    have hdiv := (Nat.div_add_mod ((Multiplicative.toAdd g₁).val +
      (Multiplicative.toAdd g₂).val) 2).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Ground Realization (Galois Co-Descent on $\mathbb{Z}/4\mathbb{Z} \twoheadrightarrow
\mathbb{Z}/2\mathbb{Z}$ over $\mathbb{Z}_{11}$)**:
0-hypothesis verification of odd-character inflation, Fitting-ideal co-descent along
$(M_{\mathrm{big}})_K \twoheadrightarrow M_{\mathrm{small}}$, strict finiteness,
$\mathrm{length}_{\mathbb{Z}_{11}}((M_{\mathrm{small}})_\psi) \le 1$, and
$\mathrm{card}((M_{\mathrm{small}})_\psi) \mid 11$. -/
theorem galDescent_ground_zmod4_to_zmod2_padic11 :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    Function.Surjective galDescentZmod4To2 ∧
      ∃ (ψ : Multiplicative (ZMod 2) →* ℤ_[11]ˣ)
        (hG : IsUnit (Fintype.card (Multiplicative (ZMod 2)) : ℤ_[11])),
        ψ (Multiplicative.ofAdd (1 : ZMod 2)) = -1 ∧
        galDescentInflateChar galDescentZmod4To2 ψ
            (Multiplicative.ofAdd (1 : ZMod 4)) = -1 ∧
        galDescentInflateChar galDescentZmod4To2 ψ
            (Multiplicative.ofAdd (2 : ZMod 4)) = 1 ∧
        (let R := MonoidAlgebra ℤ_[11] (Multiplicative (ZMod 2))
         let M_small := R ⧸ Ideal.span {(11 : R)}
         let H_ψ := charIsotypicSubmodule
           (brumerSinnottRepOfGroupRingModule (Multiplicative (ZMod 2)) ℤ_[11] M_small) ψ
         let _ : Module.Finite ℤ_[11] H_ψ := brumerSinnott_moduleFinite_isotypic hG ψ
         Ideal.span {(11 : ℤ_[11])} ≤ TauCeti.fittingIdeal ℤ_[11] H_ψ 0 ∧
         Finite H_ψ ∧
         Module.length ℤ_[11] H_ψ ≤ 1 ∧
         Nat.card H_ψ ∣ 11) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨_, hG⟩ := brumerSinnott_isUnit_two_and_card_of_not_dvd (ℓ := 11)
    (G := Multiplicative (ZMod 2)) (𝒪 := ℤ_[11])
    (by rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card 2]; norm_num)
  let ψ : Multiplicative (ZMod 2) →* ℤ_[11]ˣ := galDescentSignChar
  have hψ1 : ψ (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
    change (-1 : ℤ_[11]ˣ) ^ (1 : ZMod 2).val = -1
    rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]
  have hinf1 : galDescentInflateChar galDescentZmod4To2 ψ
      (Multiplicative.ofAdd (1 : ZMod 4)) = -1 := by
    change ψ (Multiplicative.ofAdd (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)
      (1 : ZMod 4))) = -1
    rw [map_one]; exact hψ1
  have hinf2 : galDescentInflateChar galDescentZmod4To2 ψ
      (Multiplicative.ofAdd (2 : ZMod 4)) = 1 := by
    change ψ (Multiplicative.ofAdd (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)
      (2 : ZMod 4))) = 1
    rw [show ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (2 : ZMod 4) = 0 by decide]
    exact map_one ψ
  refine ⟨galDescent_zmod4To2_surj, ψ, hG, hψ1, hinf1, hinf2, ?_⟩
  dsimp only
  let R_big := MonoidAlgebra ℤ_[11] (Multiplicative (ZMod 4))
  let R := MonoidAlgebra ℤ_[11] (Multiplicative (ZMod 2))
  let M_big := R_big ⧸ Ideal.span {(11 : R_big)}
  let M_small := R ⧸ Ideal.span {(11 : R)}
  let _ := galDescentCoinvModule (𝒪 := ℤ_[11]) (M_big := M_big)
    galDescentZmod4To2 galDescent_zmod4To2_surj
  let πAlg := MonoidAlgebra.mapDomainAlgHom ℤ_[11] ℤ_[11] galDescentZmod4To2
  have hmap_surj : Function.Surjective πAlg :=
    galDescent_mapDomain_surj (𝒪 := ℤ_[11]) galDescentZmod4To2 galDescent_zmod4To2_surj
  let _ : Module R_big M_small := Module.compHom M_small πAlg.toRingHom
  let raw : M_big →ₗ[R_big] M_small :=
    Submodule.liftQ (Ideal.span {(11 : R_big)})
      { toFun := fun a ↦ Ideal.Quotient.mk (Ideal.span {(11 : R)}) (πAlg a)
        map_add' := fun a₁ a₂ ↦ by rw [map_add, map_add]
        map_smul' := fun a b ↦ by
          change Ideal.Quotient.mk (Ideal.span {(11 : R)}) (πAlg (a * b)) =
            (πAlg a) • Ideal.Quotient.mk (Ideal.span {(11 : R)}) (πAlg b)
          rw [map_mul]; rfl }
      (by
        rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
        change Ideal.Quotient.mk (Ideal.span {(11 : R)}) (πAlg (11 : R_big)) = 0
        rw [map_ofNat, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _)
  let fBig : galDescentCoinvariants (𝒪 := ℤ_[11]) galDescentZmod4To2 M_big →ₗ[R_big] M_small :=
    Submodule.liftQ (galDescentAugSubmodule (𝒪 := ℤ_[11]) galDescentZmod4To2 M_big) raw
      (Submodule.span_le.mpr (by
        rintro _ ⟨k, hk, x, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span {(11 : R)})
            (πAlg (MonoidAlgebra.single k (1 : ℤ_[11]) * a)) -
          Ideal.Quotient.mk (Ideal.span {(11 : R)}) (πAlg a) = 0
        rw [map_mul, galDescent_mapDomain_single, MonoidHom.mem_ker.mp hk,
          ← MonoidAlgebra.one_def, one_mul, sub_self]))
  let f : galDescentCoinvariants (𝒪 := ℤ_[11]) galDescentZmod4To2 M_big →ₗ[R] M_small :=
    { toFun := fBig
      map_add' := fBig.map_add
      map_smul' := fun r q ↦ by
        obtain ⟨ab, rfl⟩ := hmap_surj r
        rw [galDescent_coinv_mapDomain_smul galDescentZmod4To2 galDescent_zmod4To2_surj ab]
        exact fBig.map_smul ab q }
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨ab, rfl⟩ := hmap_surj r
    exact ⟨Submodule.Quotient.mk (Ideal.Quotient.mk _ ab), rfl⟩
  let _ : Algebra R_big ℤ_[11] :=
    (brumerSinnottCharAlgHom (galDescentInflateChar galDescentZmod4To2 ψ)).toRingHom.toAlgebra
  have hfit_big : Ideal.span {(11 : ℤ_[11])} ≤
      TauCeti.fittingIdeal ℤ_[11] (ℤ_[11] ⊗[R_big] M_big) 0 := by
    rw [TauCeti.fittingIdeal_baseChange, TauCeti.fittingIdeal_quotient_zero,
      Ideal.span_singleton_le_iff_mem]
    change (11 : ℤ_[11]) ∈ Ideal.map
      (brumerSinnottCharAlgHom (galDescentInflateChar galDescentZmod4To2 ψ)).toRingHom
      (Ideal.span {(11 : R_big)})
    have hm := Ideal.mem_map_of_mem
      (brumerSinnottCharAlgHom (galDescentInflateChar galDescentZmod4To2 ψ)).toRingHom
      (Ideal.mem_span_singleton_self (11 : R_big))
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_ofNat] using hm
  obtain ⟨hfit_H, hlen_le, _⟩ :=
    galDescent_fitting_descent_of_coinv_surj galDescentZmod4To2 galDescent_zmod4To2_surj
      hG f hf_surj ψ hfit_big
  have hmax11 : Ideal.span {(11 : ℤ_[11])} = IsLocalRing.maximalIdeal ℤ_[11] :=
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer (11 : ℤ_[11])).mp
      PadicInt.irreducible_p).symm
  have hres_equiv : (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11])}) ≃+* ZMod 11 :=
    (Ideal.quotEquivOfEq (hmax11.trans PadicInt.ker_toZMod.symm)).trans
      (RingHom.quotientKerEquivOfSurjective
        (fun y : ZMod 11 ↦ ⟨(y.val : ℤ_[11]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩))
  have _ : Finite (ℤ_[11] ⧸ IsLocalRing.maximalIdeal ℤ_[11]) := by
    rw [← hmax11]; exact Finite.of_equiv (ZMod 11) hres_equiv.symm.toEquiv
  have _ : Module.Finite ℤ_[11] (charIsotypicSubmodule
      (brumerSinnottRepOfGroupRingModule (Multiplicative (ZMod 2)) ℤ_[11] M_small) ψ) :=
    brumerSinnott_moduleFinite_isotypic hG ψ
  have h11_ne : (11 : ℤ_[11]) ≠ 0 := by simp
  obtain ⟨hfin, _, hdvd, _⟩ :=
    brumerSinnott_dvr_finite_and_natCard_dvd_of_span_le_fittingIdeal h11_ne hfit_H
  rw [hmax11, dvr_length_quot_maximalIdeal] at hlen_le
  rw [Nat.card_congr hres_equiv.toEquiv, Nat.card_zmod] at hdvd
  exact ⟨hfit_H, hfin, hlen_le, hdvd⟩

private def galDescentSharpnessBigHom (h11 : Fact (Nat.Prime 11)) :
    let _ := h11
    let _ : Module ℤ_[11] (ZMod 11) :=
      Module.compHom (ZMod 11) (PadicInt.toZMod : ℤ_[11] →+* ZMod 11)
    MonoidAlgebra ℤ_[11] (Multiplicative (ZMod 2) × Multiplicative (ZMod 11)) →+*
      Module.End ℤ_[11] (ZMod 11 × ZMod 11) :=
  let _ := h11
  let _ : Module ℤ_[11] (ZMod 11) :=
    Module.compHom (ZMod 11) (PadicInt.toZMod : ℤ_[11] →+* ZMod 11)
  let sign2 : Multiplicative (ZMod 2) →* (ZMod 11)ˣ := galDescentSignChar
  let ρ_big : (Multiplicative (ZMod 2) × Multiplicative (ZMod 11)) →*
      Module.End ℤ_[11] (ZMod 11 × ZMod 11) :=
    { toFun := fun g ↦
        { toFun := fun p ↦ ((sign2 g.1 : ZMod 11) * (p.1 + Multiplicative.toAdd g.2 * p.2),
            (sign2 g.1 : ZMod 11) * p.2)
          map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ Prod.ext
            (by rw [Prod.fst_add, Prod.snd_add]; change _ = _ + _; ring)
            (by rw [Prod.snd_add]; change _ = _ + _; ring)
          map_smul' := fun r ⟨x, y⟩ ↦ Prod.ext (by
            change (sign2 g.1 : ZMod 11) *
                (PadicInt.toZMod r * x + Multiplicative.toAdd g.2 * (PadicInt.toZMod r * y)) =
              PadicInt.toZMod r * ((sign2 g.1 : ZMod 11) * (x + Multiplicative.toAdd g.2 * y))
            ring) (by
            change (sign2 g.1 : ZMod 11) * (PadicInt.toZMod r * y) =
              PadicInt.toZMod r * ((sign2 g.1 : ZMod 11) * y); ring) }
      map_one' := LinearMap.ext fun ⟨x, y⟩ ↦ by simp [sign2]
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext (by
        change (sign2 (g₁.1 * g₂.1) : ZMod 11) *
            (x + (Multiplicative.toAdd g₁.2 + Multiplicative.toAdd g₂.2) * y) =
          (sign2 g₁.1 : ZMod 11) * ((sign2 g₂.1 : ZMod 11) *
            (x + Multiplicative.toAdd g₂.2 * y) +
            Multiplicative.toAdd g₁.2 * ((sign2 g₂.1 : ZMod 11) * y))
        rw [map_mul, Units.val_mul]; ring) (by
        change (sign2 (g₁.1 * g₂.1) : ZMod 11) * y =
          (sign2 g₁.1 : ZMod 11) * ((sign2 g₂.1 : ZMod 11) * y)
        rw [map_mul, Units.val_mul]; ring) }
  MonoidAlgebra.liftNCRingHom
    (algebraMap ℤ_[11] (Module.End ℤ_[11] (ZMod 11 × ZMod 11))) ρ_big
    (fun r g ↦ Algebra.commute_algebraMap_left r (ρ_big g))

private def galDescentSharpnessSmallHom (h11 : Fact (Nat.Prime 11)) :
    let _ := h11
    let _ : Module ℤ_[11] (ZMod 11) :=
      Module.compHom (ZMod 11) (PadicInt.toZMod : ℤ_[11] →+* ZMod 11)
    MonoidAlgebra ℤ_[11] (Multiplicative (ZMod 2)) →+*
      Module.End ℤ_[11] (ZMod 11 × ZMod 11) :=
  let _ := h11
  let _ : Module ℤ_[11] (ZMod 11) :=
    Module.compHom (ZMod 11) (PadicInt.toZMod : ℤ_[11] →+* ZMod 11)
  let sign2 : Multiplicative (ZMod 2) →* (ZMod 11)ˣ := galDescentSignChar
  let ρ_small : Multiplicative (ZMod 2) →* Module.End ℤ_[11] (ZMod 11 × ZMod 11) :=
    { toFun := fun g ↦
        { toFun := fun p ↦ ((sign2 g : ZMod 11) * p.1, (sign2 g : ZMod 11) * p.2)
          map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ Prod.ext
            (by rw [Prod.fst_add]; change _ = _ + _; ring)
            (by rw [Prod.snd_add]; change _ = _ + _; ring)
          map_smul' := fun r ⟨x, y⟩ ↦ Prod.ext (by
            change (sign2 g : ZMod 11) * (PadicInt.toZMod r * x) =
              PadicInt.toZMod r * ((sign2 g : ZMod 11) * x); ring) (by
            change (sign2 g : ZMod 11) * (PadicInt.toZMod r * y) =
              PadicInt.toZMod r * ((sign2 g : ZMod 11) * y); ring) }
      map_one' := LinearMap.ext fun ⟨x, y⟩ ↦ by simp [sign2]
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext (by
        change (sign2 (g₁ * g₂) : ZMod 11) * x = (sign2 g₁ : ZMod 11) * ((sign2 g₂ : ZMod 11) * x)
        rw [map_mul, Units.val_mul]; ring) (by
        change (sign2 (g₁ * g₂) : ZMod 11) * y = (sign2 g₁ : ZMod 11) * ((sign2 g₂ : ZMod 11) * y)
        rw [map_mul, Units.val_mul]; ring) }
  MonoidAlgebra.liftNCRingHom
    (algebraMap ℤ_[11] (Module.End ℤ_[11] (ZMod 11 × ZMod 11))) ρ_small
    (fun r g ↦ Algebra.commute_algebraMap_left r (ρ_small g))

private lemma galDescent_sharpnessBigHom_single (h11 : Fact (Nat.Prime 11))
    (g : Multiplicative (ZMod 2) × Multiplicative (ZMod 11)) (p : ZMod 11 × ZMod 11) :
    galDescentSharpnessBigHom h11 (MonoidAlgebra.single g (1 : ℤ_[11])) p =
      ((galDescentSignChar (R := ZMod 11) g.1 : ZMod 11) * (p.1 + Multiplicative.toAdd g.2 * p.2),
        (galDescentSignChar (R := ZMod 11) g.1 : ZMod 11) * p.2) := by
  let _ := h11
  dsimp only [galDescentSharpnessBigHom]
  rw [MonoidAlgebra.liftNCRingHom_single, map_one, one_mul]; rfl

private lemma galDescent_sharpnessSmallHom_single (h11 : Fact (Nat.Prime 11))
    (g : Multiplicative (ZMod 2)) (p : ZMod 11 × ZMod 11) :
    galDescentSharpnessSmallHom h11 (MonoidAlgebra.single g (1 : ℤ_[11])) p =
      ((galDescentSignChar (R := ZMod 11) g : ZMod 11) * p.1,
        (galDescentSignChar (R := ZMod 11) g : ZMod 11) * p.2) := by
  let _ := h11
  dsimp only [galDescentSharpnessSmallHom]
  rw [MonoidAlgebra.liftNCRingHom_single, map_one, one_mul]; rfl

/-- **Sharpness ($\ell \mid |K|$ Breaks Invariants/Coinvariants Exactness and Unconditional
Fitting Descent)**:
at $\ell = 11$ with $\pi : \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/11\mathbb{Z}
\twoheadrightarrow \mathbb{Z}/2\mathbb{Z}$ ($11 \mid |K|$, $11 \nmid |G|$) and the unipotent
module $M_{\mathrm{big}} = \mathbb{Z}/11\mathbb{Z} \times \mathbb{Z}/11\mathbb{Z}$ acted on by
$(a, b) \cdot (x, y) = (-1)^a (x + b y, y)$:
1. $M_{\mathrm{big}}^K$ and $(M_{\mathrm{big}})_K$ both have cardinality $11$, yet the canonical
   map $M_{\mathrm{big}}^K \to (M_{\mathrm{big}})_K$ is the **ZERO** map;
2. $\mathbb{Z}_{11} \otimes_{\mathbb{Z}_{11}[G_{\mathrm{big}}], \psi \circ \pi} M_{\mathrm{big}}$
   satisfies $(11) \le \mathrm{Fitt}_0^{\mathbb{Z}_{11}}$, yet without coinvariant surjectivity
   the diagonal odd $G$-module $M_{\mathrm{small}} = \mathbb{Z}/11\mathbb{Z} \times
   \mathbb{Z}/11\mathbb{Z}$ has length $2$ and **FAILS** $(11) \le
   \mathrm{Fitt}_0^{\mathbb{Z}_{11}}((M_{\mathrm{small}})_\psi)$. -/
theorem galDescent_sharpness_prime_dvd_ker_breaks_exactness :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let G_big := Multiplicative (ZMod 2) × Multiplicative (ZMod 11)
    let G := Multiplicative (ZMod 2)
    let π : G_big →* G := MonoidHom.fst _ _
    Function.Surjective π ∧ (11 ∣ Nat.card π.ker) ∧ ¬ (11 ∣ Fintype.card G) ∧
      ∃ (M_big : Type) (_ : AddCommGroup M_big) (_ : Module (MonoidAlgebra ℤ_[11] G_big) M_big)
        (_ : Module ℤ_[11] M_big) (_ : IsScalarTower ℤ_[11] (MonoidAlgebra ℤ_[11] G_big) M_big)
        (_ : Module.Finite (MonoidAlgebra ℤ_[11] G_big) M_big)
        (M_small : Type) (_ : AddCommGroup M_small) (_ : Module (MonoidAlgebra ℤ_[11] G) M_small)
        (_ : Module ℤ_[11] M_small) (_ : IsScalarTower ℤ_[11] (MonoidAlgebra ℤ_[11] G) M_small)
        (_ : Module.Finite (MonoidAlgebra ℤ_[11] G) M_small)
        (ψ : G →* ℤ_[11]ˣ) (hG : IsUnit (Fintype.card G : ℤ_[11])),
        ψ (Multiplicative.ofAdd (1 : ZMod 2)) = -1 ∧
        Nat.card (galDescentInvariants (𝒪 := ℤ_[11]) π M_big) = 11 ∧
        Nat.card (galDescentCoinvariants (𝒪 := ℤ_[11]) π M_big) = 11 ∧
        (∀ x : galDescentInvariants (𝒪 := ℤ_[11]) π M_big,
          Submodule.Quotient.mk (p := galDescentAugSubmodule (𝒪 := ℤ_[11]) π M_big) x.1 = 0) ∧
        (let _ : Algebra (MonoidAlgebra ℤ_[11] G_big) ℤ_[11] :=
           (brumerSinnottCharAlgHom (galDescentInflateChar π ψ)).toRingHom.toAlgebra
         Ideal.span {(11 : ℤ_[11])} ≤ TauCeti.fittingIdeal ℤ_[11]
           (ℤ_[11] ⊗[MonoidAlgebra ℤ_[11] G_big] M_big) 0) ∧
        (let H_ψ := charIsotypicSubmodule (brumerSinnottRepOfGroupRingModule G ℤ_[11] M_small) ψ
         let _ : Module.Finite ℤ_[11] H_ψ := brumerSinnott_moduleFinite_isotypic hG ψ
         Module.length ℤ_[11] H_ψ = 2 ∧
         ¬ (Ideal.span {(11 : ℤ_[11])} ≤ TauCeti.fittingIdeal ℤ_[11] H_ψ 0)) := by
  let h11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ := h11
  let G_big := Multiplicative (ZMod 2) × Multiplicative (ZMod 11)
  let G := Multiplicative (ZMod 2)
  let π : G_big →* G := MonoidHom.fst _ _
  have hcardG : Fintype.card G = 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card 2]
  have hcardK : Nat.card π.ker = 11 := by
    let eK : Multiplicative (ZMod 11) ≃ π.ker :=
      { toFun := fun b ↦ ⟨(1, b), rfl⟩
        invFun := fun x ↦ x.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext h.symm rfl) }
    rw [← Nat.card_congr eK, Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd,
      ZMod.card 11]
  refine ⟨fun g ↦ ⟨(g, 1), rfl⟩, by rw [hcardK], by rw [hcardG]; norm_num, ?_⟩
  let _ : Module ℤ_[11] (ZMod 11) :=
    Module.compHom (ZMod 11) (PadicInt.toZMod : ℤ_[11] →+* ZMod 11)
  let mod_big : Module (MonoidAlgebra ℤ_[11] G_big) (ZMod 11 × ZMod 11) :=
    Module.compHom (ZMod 11 × ZMod 11) (galDescentSharpnessBigHom h11)
  have hbig_tower : @IsScalarTower ℤ_[11] (MonoidAlgebra ℤ_[11] G_big) (ZMod 11 × ZMod 11)
      _ mod_big.toSMul _ :=
    ⟨fun r a p ↦ by
      change (galDescentSharpnessBigHom h11 (r • a)) p = r • (galDescentSharpnessBigHom h11 a) p
      rw [← algebraMap_smul (MonoidAlgebra ℤ_[11] G_big) r a, smul_eq_mul, map_mul,
        show algebraMap ℤ_[11] (MonoidAlgebra ℤ_[11] G_big) r = MonoidAlgebra.single (1 : G_big) r
          from rfl]
      dsimp only [galDescentSharpnessBigHom]
      rw [MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]; rfl⟩
  have hbig_fin : @Module.Finite (MonoidAlgebra ℤ_[11] G_big) (ZMod 11 × ZMod 11) _ _ mod_big := by
    let _ := mod_big; exact Module.Finite.of_finite
  let mod_small : Module (MonoidAlgebra ℤ_[11] G) (ZMod 11 × ZMod 11) :=
    Module.compHom (ZMod 11 × ZMod 11) (galDescentSharpnessSmallHom h11)
  have hsmall_tower : @IsScalarTower ℤ_[11] (MonoidAlgebra ℤ_[11] G) (ZMod 11 × ZMod 11)
      _ mod_small.toSMul _ :=
    ⟨fun r a p ↦ by
      change (galDescentSharpnessSmallHom h11 (r • a)) p =
        r • (galDescentSharpnessSmallHom h11 a) p
      rw [← algebraMap_smul (MonoidAlgebra ℤ_[11] G) r a, smul_eq_mul, map_mul,
        show algebraMap ℤ_[11] (MonoidAlgebra ℤ_[11] G) r = MonoidAlgebra.single (1 : G) r from rfl]
      dsimp only [galDescentSharpnessSmallHom]
      rw [MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]; rfl⟩
  have hsmall_fin : @Module.Finite (MonoidAlgebra ℤ_[11] G) (ZMod 11 × ZMod 11) _ _ mod_small := by
    let _ := mod_small; exact Module.Finite.of_finite
  obtain ⟨_, hG⟩ := brumerSinnott_isUnit_two_and_card_of_not_dvd (ℓ := 11)
    (G := G) (𝒪 := ℤ_[11]) (by rw [hcardG]; norm_num)
  let ψ : G →* ℤ_[11]ˣ := galDescentSignChar
  have hψ1 : ψ (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
    change (-1 : ℤ_[11]ˣ) ^ (1 : ZMod 2).val = -1
    rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]
  refine ⟨ZMod 11 × ZMod 11, inferInstance, mod_big, inferInstance, hbig_tower, hbig_fin,
    ZMod 11 × ZMod 11, inferInstance, mod_small, inferInstance, hsmall_tower, hsmall_fin,
    ψ, hG, hψ1, ?_, ?_, ?_, ?_, ?_⟩
  · let _ := mod_big
    let _ := hbig_tower
    have hinv_eq : ∀ p : ZMod 11 × ZMod 11,
        p ∈ galDescentInvariants (𝒪 := ℤ_[11]) π (ZMod 11 × ZMod 11) ↔ p.2 = 0 := by
      intro ⟨x, y⟩
      refine ⟨fun hp ↦ ?_, fun hy k hk ↦ ?_⟩
      · have h1 := hp ((1 : G), Multiplicative.ofAdd (1 : ZMod 11)) rfl
        change galDescentSharpnessBigHom h11 _ (x, y) = (x, y) at h1
        rw [galDescent_sharpnessBigHom_single h11, map_one, Units.val_one, toAdd_ofAdd,
          one_mul, one_mul] at h1
        simpa using congrArg Prod.fst h1
      · dsimp only at hy; subst hy
        have hk1 : k.1 = 1 := hk
        change galDescentSharpnessBigHom h11 _ (x, 0) = (x, 0)
        rw [galDescent_sharpnessBigHom_single h11, hk1, map_one, Units.val_one]
        ext <;> simp
    let eI : ZMod 11 ≃ galDescentInvariants (𝒪 := ℤ_[11]) π (ZMod 11 × ZMod 11) :=
      { toFun := fun x ↦ ⟨(x, 0), (hinv_eq (x, 0)).mpr rfl⟩
        invFun := fun p ↦ p.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨x, y⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl ((hinv_eq (x, y)).mp h).symm) }
    rw [← Nat.card_congr eI, Nat.card_zmod]
  · let _ := mod_big
    let _ := hbig_tower
    have hsmul_x : ∀ x : ZMod 11,
        algebraMap ℤ_[11] (MonoidAlgebra ℤ_[11] G_big) (x.val : ℤ_[11]) •
          ((1 : ZMod 11), (0 : ZMod 11)) = (x, 0) :=
      fun x ↦ by
        rw [algebraMap_smul]
        change (PadicInt.toZMod (x.val : ℤ_[11]) * 1, PadicInt.toZMod (x.val : ℤ_[11]) * 0) = _
        rw [map_natCast, ZMod.natCast_zmod_val, mul_one, mul_zero]
    have haug_eq : galDescentAugSubmodule (𝒪 := ℤ_[11]) π (ZMod 11 × ZMod 11) =
        Submodule.span (MonoidAlgebra ℤ_[11] G_big) {((1 : ZMod 11), (0 : ZMod 11))} := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨k, hk, ⟨x, y⟩, rfl⟩
        have hk1 : k.1 = 1 := hk
        have hsub : MonoidAlgebra.single k (1 : ℤ_[11]) • (x, y) - (x, y) =
            (Multiplicative.toAdd k.2 * y, 0) := by
          change galDescentSharpnessBigHom h11 _ (x, y) - (x, y) = _
          rw [galDescent_sharpnessBigHom_single h11, hk1, map_one, Units.val_one]
          ext <;> change _ - _ = _ <;> ring
        rw [hsub, ← hsmul_x (Multiplicative.toAdd k.2 * y)]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rintro _ rfl
        refine Submodule.subset_span ⟨((1 : G), Multiplicative.ofAdd (1 : ZMod 11)), rfl,
          (0, 1), ?_⟩
        change galDescentSharpnessBigHom h11 _ (0, 1) - (0, 1) = (1, 0)
        rw [galDescent_sharpnessBigHom_single h11, map_one, Units.val_one, toAdd_ofAdd]
        ext <;> change _ - _ = _ <;> ring
    have hmem_aug : ∀ p : ZMod 11 × ZMod 11,
        p ∈ galDescentAugSubmodule (𝒪 := ℤ_[11]) π (ZMod 11 × ZMod 11) ↔ p.2 = 0 := by
      intro ⟨x, y⟩
      refine ⟨fun hp ↦ ?_, fun hy ↦ ?_⟩
      · rw [haug_eq] at hp
        refine Submodule.span_induction (fun _ hz ↦ by rcases hz with rfl; rfl) rfl
          (fun u v _ _ hu hv ↦ by change u.2 + v.2 = 0; rw [hu, hv, add_zero])
          (fun a u _ hu ↦ ?_) hp
        induction a using MonoidAlgebra.induction_on with
        | of g =>
          rw [MonoidAlgebra.of_apply]
          change (galDescentSharpnessBigHom h11 (MonoidAlgebra.single g (1 : ℤ_[11])) u).2 = 0
          rw [galDescent_sharpnessBigHom_single h11]
          change (galDescentSignChar (R := ZMod 11) g.1 : ZMod 11) * u.2 = 0
          rw [hu, mul_zero]
        | add f₁ f₂ h₁ h₂ =>
          rw [add_smul]; change (f₁ • u).2 + (f₂ • u).2 = 0; rw [h₁, h₂, add_zero]
        | smul r f hf =>
          rw [smul_assoc]; change PadicInt.toZMod r * (f • u).2 = 0; rw [hf, mul_zero]
      · dsimp only at hy; subst hy
        rw [haug_eq, ← hsmul_x x]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    let qSnd : galDescentCoinvariants (𝒪 := ℤ_[11]) π (ZMod 11 × ZMod 11) →ₗ[ℤ_[11]] ZMod 11 :=
      Submodule.liftQ
        ((galDescentAugSubmodule (𝒪 := ℤ_[11]) π (ZMod 11 × ZMod 11)).restrictScalars ℤ_[11])
        (LinearMap.snd ℤ_[11] (ZMod 11) (ZMod 11))
        (fun p hp ↦ (hmem_aug p).mp hp)
    let eC : galDescentCoinvariants (𝒪 := ℤ_[11]) π (ZMod 11 × ZMod 11) ≃ ZMod 11 :=
      { toFun := qSnd
        invFun := fun y ↦ Submodule.Quotient.mk (0, y)
        left_inv := fun q ↦ by
          obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          exact (Submodule.Quotient.eq _).mpr ((hmem_aug _).mpr (by
            change qSnd (Submodule.Quotient.mk (x, y)) - y = 0
            change (LinearMap.snd ℤ_[11] (ZMod 11) (ZMod 11) (x, y)) - y = 0
            simp))
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eC, Nat.card_zmod]
  · let _ := mod_big
    let _ := hbig_tower
    intro ⟨⟨x, y⟩, hinv⟩
    have hy : y = 0 := by
      have h1 := hinv ((1 : G), Multiplicative.ofAdd (1 : ZMod 11)) rfl
      change galDescentSharpnessBigHom h11 _ (x, y) = (x, y) at h1
      rw [galDescent_sharpnessBigHom_single h11, map_one, Units.val_one, toAdd_ofAdd,
        one_mul, one_mul] at h1
      simpa using congrArg Prod.fst h1
    rw [Submodule.Quotient.mk_eq_zero]
    change (x, y) ∈ galDescentAugSubmodule (𝒪 := ℤ_[11]) π (ZMod 11 × ZMod 11)
    have hgen : ((1 : ZMod 11), (0 : ZMod 11)) ∈
        galDescentAugSubmodule (𝒪 := ℤ_[11]) π (ZMod 11 × ZMod 11) :=
      Submodule.subset_span ⟨((1 : G), Multiplicative.ofAdd (1 : ZMod 11)), rfl, (0, 1), by
        change galDescentSharpnessBigHom h11 _ (0, 1) - (0, 1) = (1, 0)
        rw [galDescent_sharpnessBigHom_single h11, map_one, Units.val_one, toAdd_ofAdd]
        ext <;> change _ - _ = _ <;> ring⟩
    have hsmul : algebraMap ℤ_[11] (MonoidAlgebra ℤ_[11] G_big) (x.val : ℤ_[11]) •
        ((1 : ZMod 11), (0 : ZMod 11)) = (x, y) := by
      rw [hy, algebraMap_smul]
      change (PadicInt.toZMod (x.val : ℤ_[11]) * 1, PadicInt.toZMod (x.val : ℤ_[11]) * 0) = _
      rw [map_natCast, ZMod.natCast_zmod_val, mul_one, mul_zero]
    rw [← hsmul]; exact Submodule.smul_mem _ _ hgen
  · let _ := mod_big
    let _ := hbig_tower
    let R_big := MonoidAlgebra ℤ_[11] G_big
    let _ : Algebra R_big ℤ_[11] :=
      (brumerSinnottCharAlgHom (galDescentInflateChar π ψ)).toRingHom.toAlgebra
    have htmul_scalar : ∀ (s : ℤ_[11]) (p : ZMod 11 × ZMod 11),
        s • ((1 : ℤ_[11]) ⊗ₜ[R_big] p) = (1 : ℤ_[11]) ⊗ₜ[R_big] (s • p) := fun s p ↦ by
      have hs1 : algebraMap ℤ_[11] R_big s • (1 : ℤ_[11]) = s • (1 : ℤ_[11]) := by
        change brumerSinnottCharAlgHom (galDescentInflateChar π ψ)
            (algebraMap ℤ_[11] R_big s) * 1 = s * 1
        rw [AlgHom.commutes]; rfl
      calc s • ((1 : ℤ_[11]) ⊗ₜ[R_big] p)
          = (s • (1 : ℤ_[11])) ⊗ₜ[R_big] p := (TensorProduct.smul_tmul' s (1 : ℤ_[11]) p).symm
        _ = (algebraMap ℤ_[11] R_big s • (1 : ℤ_[11])) ⊗ₜ[R_big] p := by rw [hs1]
        _ = (1 : ℤ_[11]) ⊗ₜ[R_big] (algebraMap ℤ_[11] R_big s • p) := TensorProduct.smul_tmul _ _ _
        _ = (1 : ℤ_[11]) ⊗ₜ[R_big] (s • p) := by rw [algebraMap_smul]
    let surj : (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11])}) →ₗ[ℤ_[11]]
        (ℤ_[11] ⊗[R_big] (ZMod 11 × ZMod 11)) :=
      Submodule.liftQ (Ideal.span {(11 : ℤ_[11])})
        (LinearMap.toSpanSingleton ℤ_[11] _
          ((1 : ℤ_[11]) ⊗ₜ[R_big] ((0 : ZMod 11), (1 : ZMod 11))))
        (by
          rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
            htmul_scalar]
          change (1 : ℤ_[11]) ⊗ₜ[R_big]
            (PadicInt.toZMod (11 : ℤ_[11]) * 0, PadicInt.toZMod (11 : ℤ_[11]) * 1) = 0
          have h11z : PadicInt.toZMod (11 : ℤ_[11]) = 0 := by rw [map_ofNat]; decide
          rw [h11z, zero_mul, zero_mul]; exact TensorProduct.tmul_zero _ _)
    have hsurj : Function.Surjective surj := fun t ↦ by
      have hzero_x : ∀ x : ZMod 11, (1 : ℤ_[11]) ⊗ₜ[R_big] (x, (0 : ZMod 11)) = 0 := fun x ↦ by
        let k1 : G_big := ((1 : G), Multiplicative.ofAdd (1 : ZMod 11))
        have hstep : MonoidAlgebra.single k1 (1 : ℤ_[11]) •
            ((0 : ZMod 11), x) - ((0 : ZMod 11), x) = (x, (0 : ZMod 11)) := by
          change galDescentSharpnessBigHom h11 (MonoidAlgebra.single k1 (1 : ℤ_[11])) (0, x) -
            (0, x) = (x, 0)
          rw [galDescent_sharpnessBigHom_single h11, map_one, Units.val_one, toAdd_ofAdd]
          ext <;> change _ - _ = _ <;> ring
        rw [← hstep, TensorProduct.tmul_sub, ← TensorProduct.smul_tmul]
        change (brumerSinnottCharAlgHom (galDescentInflateChar π ψ)
            (MonoidAlgebra.single k1 (1 : ℤ_[11])) * (1 : ℤ_[11])) ⊗ₜ[R_big] ((0 : ZMod 11), x) -
          (1 : ℤ_[11]) ⊗ₜ[R_big] ((0 : ZMod 11), x) = 0
        rw [brumerSinnott_charAlgHom_single_one, galDescentInflateChar, MonoidHom.comp_apply]
        change ((ψ 1 : ℤ_[11]) * (1 : ℤ_[11])) ⊗ₜ[R_big] ((0 : ZMod 11), x) -
          (1 : ℤ_[11]) ⊗ₜ[R_big] ((0 : ZMod 11), x) = 0
        rw [map_one, Units.val_one, one_mul, sub_self]
      induction t using TensorProduct.inductionOn with
      | tmul r p =>
        refine ⟨Ideal.Quotient.mk _ (r * (p.2.val : ℤ_[11])), ?_⟩
        change (r * (p.2.val : ℤ_[11])) •
            ((1 : ℤ_[11]) ⊗ₜ[R_big] ((0 : ZMod 11), (1 : ZMod 11))) = r ⊗ₜ[R_big] p
        rw [mul_smul, htmul_scalar]
        have h1 : (p.2.val : ℤ_[11]) • ((0 : ZMod 11), (1 : ZMod 11)) = ((0 : ZMod 11), p.2) := by
          change (PadicInt.toZMod (p.2.val : ℤ_[11]) * 0,
            PadicInt.toZMod (p.2.val : ℤ_[11]) * 1) = _
          rw [map_natCast, ZMod.natCast_zmod_val, mul_zero, mul_one]
        rw [h1, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have hsplit : p = (p.1, (0 : ZMod 11)) + ((0 : ZMod 11), p.2) := by ext <;> simp
        conv_rhs => rw [hsplit, TensorProduct.tmul_add]
        have hrx : r ⊗ₜ[R_big] (p.1, (0 : ZMod 11)) = 0 := by
          simpa [TensorProduct.smul_tmul'] using congrArg (r • ·) (hzero_x p.1)
        rw [hrx, zero_add]
      | add _ _ h₁ h₂ =>
        obtain ⟨q₁, rfl⟩ := h₁; obtain ⟨q₂, rfl⟩ := h₂; exact ⟨q₁ + q₂, map_add surj q₁ q₂⟩
    have hfit := TauCeti.fittingIdeal_le_of_surjective hsurj 0
    rwa [TauCeti.fittingIdeal_quotient_zero] at hfit
  · let _ := mod_small
    let _ := hsmall_tower
    dsimp only
    let H_ψ := charIsotypicSubmodule
      (brumerSinnottRepOfGroupRingModule G ℤ_[11] (ZMod 11 × ZMod 11)) ψ
    have _ : Module.Finite ℤ_[11] H_ψ := brumerSinnott_moduleFinite_isotypic hG ψ
    have hH_top : H_ψ = ⊤ := by
      rw [eq_top_iff]
      intro p _
      have hall : ∀ a : MonoidAlgebra ℤ_[11] G, a • p = brumerSinnottCharAlgHom ψ a • p := by
        intro a
        induction a using MonoidAlgebra.induction_on with
        | of g =>
          rw [MonoidAlgebra.of_apply, brumerSinnott_charAlgHom_single_one]
          change galDescentSharpnessSmallHom h11 (MonoidAlgebra.single g (1 : ℤ_[11])) p =
            (PadicInt.toZMod (ψ g : ℤ_[11]) * p.1, PadicInt.toZMod (ψ g : ℤ_[11]) * p.2)
          rw [galDescent_sharpnessSmallHom_single h11]
          have hsign : (galDescentSignChar (R := ZMod 11) g : ZMod 11) =
              PadicInt.toZMod (ψ g : ℤ_[11]) := by
            change (((-1 : (ZMod 11)ˣ) ^ (Multiplicative.toAdd g).val) : ZMod 11) =
              PadicInt.toZMod (((-1 : ℤ_[11]ˣ) ^ (Multiplicative.toAdd g).val) : ℤ_[11])
            rw [Units.val_neg, Units.val_one, Units.val_neg, Units.val_one,
              map_pow, map_neg, map_one]
          rw [hsign]
        | add f₁ f₂ h₁ h₂ => rw [add_smul, map_add, add_smul, h₁, h₂]
        | smul r f hf => rw [smul_assoc, map_smul, smul_assoc, hf]
      have he : brumerSinnottCharIdempotent hG ψ • p = p := by
        rw [hall, brumerSinnott_charAlgHom_charIdempotent_self, one_smul]
      rw [← he]; exact brumerSinnott_charIdempotent_smul_mem hG ψ p
    have hmax11 : Ideal.span {(11 : ℤ_[11])} = IsLocalRing.maximalIdeal ℤ_[11] :=
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer (11 : ℤ_[11])).mp
        PadicInt.irreducible_p).symm
    let eqR : (ℤ_[11] ⧸ RingHom.ker (PadicInt.toZMod : ℤ_[11] →+* ZMod 11)) ≃+* ZMod 11 :=
      RingHom.quotientKerEquivOfSurjective
        (fun y : ZMod 11 ↦ ⟨(y.val : ℤ_[11]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩)
    let eZ : (ℤ_[11] ⧸ IsLocalRing.maximalIdeal ℤ_[11]) ≃ₗ[ℤ_[11]] ZMod 11 :=
      (Submodule.quotEquivOfEq _ _ PadicInt.ker_toZMod.symm).trans
        { toFun := eqR
          invFun := eqR.symm
          left_inv := eqR.left_inv
          right_inv := eqR.right_inv
          map_add' := eqR.map_add
          map_smul' := fun r q ↦ by
            obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
            change PadicInt.toZMod (r * x) = PadicInt.toZMod r * PadicInt.toZMod x
            exact map_mul PadicInt.toZMod r x }
    have hlen1 : Module.length ℤ_[11] (ZMod 11) = 1 := by
      rw [← eZ.length_eq, dvr_length_quot_maximalIdeal]
    have hlen2 : Module.length ℤ_[11] H_ψ = 2 := by
      have heq : H_ψ ≃ₗ[ℤ_[11]] (ZMod 11 × ZMod 11) :=
        (LinearEquiv.ofEq H_ψ ⊤ hH_top).trans Submodule.topEquiv
      rw [heq.length_eq, Module.length_eq_add_of_exact (LinearMap.inl ℤ_[11] (ZMod 11) (ZMod 11))
        (LinearMap.snd ℤ_[11] (ZMod 11) (ZMod 11)) LinearMap.inl_injective
        LinearMap.snd_surjective .inl_snd, hlen1]
      rfl
    refine ⟨hlen2, fun hle ↦ ?_⟩
    have hbd := (brumerSinnott_dvr_length_le_quot_of_le_fittingIdeal hle).1
    rw [hlen2, hmax11, dvr_length_quot_maximalIdeal] at hbd
    exact absurd hbd (by decide)

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
