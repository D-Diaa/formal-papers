/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Order
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.OffDiagQuotient

import Mathlib.Tactic.NormNum

/-!
# Off-Diagonal GMA Extension Cocycles and Bellaiche--Chenevier Theorem 1.5.5

This module formalizes Bellaiche--Chenevier Theorem 1.5.5 (Chapter 1, Section 1.5 of
J. Bellaiche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
Asterisque 324, 2009), its local unramified / global Mazur--Rubin Selmer length corollaries, and
its continuous topological / profinite refinements, building on the corner-quotient and model-GMA
infrastructure in `OffDiagQuotient`.

## Main definitions and results

* `extCocycleHom`, `extClassHom`, `totalExtClassHom`: Normalized
  $(R \⧸ I)$-linear homomorphisms from $\mathrm{Hom}_{R \⧸ I}(\mathrm{OffDiagQuot}\;E\;I\;i\;j, N)$
  into $Z^1(G, N(\chi_i \chi_j^{-1}))$ and $H^1(G, N(\chi_i \chi_j^{-1}))$.
* `coboundary_eq_extCocycleHom_imp_zero`,
  `range_extCocycleHom_inf_coboundary_eq_bot`, `extCocycleHom_injective`: Zero-coboundary
  criterion under `(h_diag, h_sep)` and cocycle-level injectivity under `h_gen`.
* `extClassHom_injective`, `totalExtClassHom_injective`,
  `extClassHom_length_le`, `univExtClass_ne_zero_of_nontrivial`: Bellaiche--Chenevier Theorem
  1.5.5, Jordan--H\"older `Module.length` lower bounds, and non-vanishing of the universal
  off-diagonal extension class.
* `extClassHom_mem_unramifiedLocalH1`,
  `extClassHom_selmer_length_le`: Inertia corner-vanishing criterion and global Selmer length
  lower bound.
* `ContinuousTwistedCocycle`, `ContinuousTwistedH1`,
  `continuousTwistedH1Forget_injective`, `continuousExtClassHom_injective`,
  `discreteExtClassHom_injective`: Continuous topological and discrete-quotient profinite
  refinements.
* `affZMod3_univExtClass_ne_zero`,
  `affZMod3_discreteExtClass_injective`, `intDihedral_univExtClass_ne_zero`,
  `extClassHom_not_injective_without_diag`, `extClassHom_not_injective_without_sep`,
  `extClassHom_not_injective_without_gen`: Concrete `0`-axiom non-vacuity witnesses and
  individual sharpness counterexamples for each of `h_diag`, `h_sep`, and `h_gen`.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Société Mathématique de France (2009).
* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151–162.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.CongruenceIdeal

section PrivateCohomologyBridges

private theorem ratioChar_apply_def {S G : Type*} [CommRing S] [Group G]
    (χ₁ χ₂ : G →* Sˣ) (g : G) :
    ratioChar χ₁ χ₂ g = χ₁ g * (χ₂ g)⁻¹ :=
  rfl

private theorem coboundaryMap_val_def {S G N : Type*} [CommRing S] [Group G]
    [AddCommGroup N] [Module S N] (χ : G →* Sˣ) (n : N) (g : G) :
    (coboundaryMap S G N χ n).1 g = (((χ g : Sˣ) : S) - 1) • n :=
  rfl

private theorem twistedCoboundary_def {S G N : Type*} [CommRing S] [Group G]
    [AddCommGroup N] [Module S N] (χ : G →* Sˣ) :
    TwistedCoboundary S G N χ = LinearMap.range (coboundaryMap S G N χ) :=
  rfl

private theorem mkTwistedH1_apply_def {S G N : Type*} [CommRing S] [Group G]
    [AddCommGroup N] [Module S N] (χ : G →* Sˣ) (c : TwistedCocycle S G N χ) :
    mkTwistedH1 (N := N) χ c = Submodule.Quotient.mk c :=
  rfl

private theorem resTwistedCocycle_val_def {S G H N : Type*} [CommRing S] [Group G] [Group H]
    [AddCommGroup N] [Module S N] (χ : G →* Sˣ) (ι : H →* G)
    (c : TwistedCocycle S G N χ) (h : H) :
    (resTwistedCocycle (N := N) χ ι c).1 h = c.1 (ι h) :=
  rfl

private theorem resTwistedH1_mk_def {S G H N : Type*} [CommRing S] [Group G] [Group H]
    [AddCommGroup N] [Module S N] (χ : G →* Sˣ) (ι : H →* G)
    (c : TwistedCocycle S G N χ) :
    resTwistedH1 (N := N) χ ι (mkTwistedH1 (N := N) χ c) =
      mkTwistedH1 (N := N) (χ.comp ι) (resTwistedCocycle (N := N) χ ι c) :=
  rfl

private theorem unramifiedLocalH1_def {S Gv N : Type*} [CommRing S] [Group Gv]
    [AddCommGroup N] [Module S N] (χv : Gv →* Sˣ) (Iv : Subgroup Gv) :
    unramifiedLocalH1 S Gv N χv Iv = LinearMap.ker (resTwistedH1 (N := N) χv Iv.subtype) :=
  rfl

end PrivateCohomologyBridges

section ExtensionCocycleAndInjectivity

variable {R : Type*} [CommRing R] {r : ℕ}
  {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]

/-- Normalized function $g \mapsto \chi_j(g)^{-1} \cdot \varphi(\overline{\rho_{ij}(g)})$ attached
to $\varphi : \mathrm{OffDiagQuot}\;E\;I\;i\;j \to N$. -/
@[expose]
def extCocycleFun (E : GenMatrixAlgebra R r M) (I : Ideal R) {G N : Type*} [Group G]
    [AddCommGroup N] [Module (R ⧸ I) N] (ρ : GmaRepHom E G) (i j : Fin r)
    (χ_j : G →* (R ⧸ I)ˣ) (φ : OffDiagQuot E I i j →ₗ[R ⧸ I] N) (g : G) : N :=
  (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) • φ (mkOffDiagQuot E I i j ((ρ.rho g).entry i j))

@[scoped simp]
theorem extCocycleFun_apply (E : GenMatrixAlgebra R r M) (I : Ideal R) {G N : Type*} [Group G]
    [AddCommGroup N] [Module (R ⧸ I) N] (ρ : GmaRepHom E G) (i j : Fin r)
    (χ_j : G →* (R ⧸ I)ˣ) (φ : OffDiagQuot E I i j →ₗ[R ⧸ I] N) (g : G) :
    extCocycleFun E I ρ i j χ_j φ g =
      (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) • φ (mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) :=
  rfl

/-- Inhomogeneous 1-cocycle equation $c(gh) = (\chi_i \chi_j^{-1})(g) c(h) + c(g)$ for
`extCocycleFun` (Bellaiche--Chenevier, Theorem 1.5.5). -/
theorem extCocycleFun_mul (E : GenMatrixAlgebra R r M) (I : Ideal R) {G N : Type*} [Group G]
    [AddCommGroup N] [Module (R ⧸ I) N] (ρ : GmaRepHom E G) {i j : Fin r} (hij : i ≠ j)
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    (φ : OffDiagQuot E I i j →ₗ[R ⧸ I] N) (g h : G) :
    extCocycleFun E I ρ i j χ_j φ (g * h) =
      ((ratioChar χ_i χ_j g : (R ⧸ I)ˣ) : R ⧸ I) • extCocycleFun E I ρ i j χ_j φ h +
        extCocycleFun E I ρ i j χ_j φ g := by
  rw [extCocycleFun_apply, mkOffDiagQuot_rep_mul E I ρ hij g h, ← hχ_i g, ← hχ_j h]
  rw [map_add, LinearMap.map_smul, LinearMap.map_smul, smul_add]
  have hinv_mul : (((χ_j (g * h))⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) =
      (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) * (((χ_j h)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) := by
    rw [map_mul, mul_inv, Units.val_mul]
  rw [hinv_mul, smul_smul, smul_smul, extCocycleFun_apply, extCocycleFun_apply, smul_smul]
  congr 1
  · congr 1
    rw [ratioChar_apply_def, Units.val_mul]
    ring
  · congr 1
    rw [mul_assoc, Units.inv_mul, mul_one]

/-- $(R \⧸ I)$-linear homomorphism sending $\varphi : \mathrm{OffDiagQuot}\;E\;I\;i\;j \to N$ to
the normalized 1-cocycle $g \mapsto \chi_j(g)^{-1} \varphi(\overline{\rho_{ij}(g)})$ in
$Z^1(G, N(\chi_i \chi_j^{-1}))$ (Bellaiche--Chenevier, Theorem 1.5.5). -/
@[expose]
def extCocycleHom (E : GenMatrixAlgebra R r M) (I : Ideal R) {G : Type*} (N : Type*) [Group G]
    [AddCommGroup N] [Module (R ⧸ I) N] (ρ : GmaRepHom E G) (i j : Fin r) (hij : i ≠ j)
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j))) :
    (OffDiagQuot E I i j →ₗ[R ⧸ I] N) →ₗ[R ⧸ I]
      TwistedCocycle (R ⧸ I) G N (ratioChar χ_i χ_j) where
  toFun φ := ⟨extCocycleFun E I ρ i j χ_j φ, extCocycleFun_mul E I ρ hij χ_i χ_j hχ_i hχ_j φ⟩
  map_add' φ₁ φ₂ := by
    ext g
    exact smul_add (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) _ _
  map_smul' s φ := by
    ext g
    exact smul_comm (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) s _

@[scoped simp]
theorem extCocycleHom_apply (E : GenMatrixAlgebra R r M) (I : Ideal R) {G : Type*} (N : Type*)
    [Group G] [AddCommGroup N] [Module (R ⧸ I) N] (ρ : GmaRepHom E G) (i j : Fin r) (hij : i ≠ j)
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    (φ : OffDiagQuot E I i j →ₗ[R ⧸ I] N) (g : G) :
    (extCocycleHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j φ).1 g =
      (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) • φ (mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) :=
  rfl

/-- Canonical $(R \⧸ I)$-linear extension-class homomorphism
$\mathrm{Hom}_{R \⧸ I}(\mathrm{OffDiagQuot}\;E\;I\;i\;j, N) \to H^1(G, N(\chi_i \chi_j^{-1}))$
(Bellaiche--Chenevier, Theorem 1.5.5). -/
@[expose]
def extClassHom (E : GenMatrixAlgebra R r M) (I : Ideal R) {G : Type*} (N : Type*) [Group G]
    [AddCommGroup N] [Module (R ⧸ I) N] (ρ : GmaRepHom E G) (i j : Fin r) (hij : i ≠ j)
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j))) :
    (OffDiagQuot E I i j →ₗ[R ⧸ I] N) →ₗ[R ⧸ I]
      TwistedH1 (R ⧸ I) G N (ratioChar χ_i χ_j) :=
  (mkTwistedH1 (N := N) (ratioChar χ_i χ_j)).comp
    (extCocycleHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j)

@[scoped simp]
theorem extClassHom_apply (E : GenMatrixAlgebra R r M) (I : Ideal R) {G : Type*} (N : Type*)
    [Group G] [AddCommGroup N] [Module (R ⧸ I) N] (ρ : GmaRepHom E G) (i j : Fin r) (hij : i ≠ j)
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    (φ : OffDiagQuot E I i j →ₗ[R ⧸ I] N) :
    extClassHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j φ =
      mkTwistedH1 (N := N) (ratioChar χ_i χ_j)
        (extCocycleHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j φ) :=
  rfl

/-- Specialization of `extClassHom` using `extTotalDiagChar` when `E.totalReducibilityIdeal ≤ I`. -/
@[expose]
def totalExtClassHom (E : GenMatrixAlgebra R r M) (I : Ideal R) {G : Type*} (N : Type*) [Group G]
    [AddCommGroup N] [Module (R ⧸ I) N] (ρ : GmaRepHom E G)
    (hRed : E.totalReducibilityIdeal ≤ I) (i j : Fin r) (hij : i ≠ j) :
    (OffDiagQuot E I i j →ₗ[R ⧸ I] N) →ₗ[R ⧸ I]
      TwistedH1 (R ⧸ I) G N
        (ratioChar (extTotalDiagChar E I ρ hRed i) (extTotalDiagChar E I ρ hRed j)) :=
  extClassHom E I N ρ i j hij
    (extTotalDiagChar E I ρ hRed i) (extTotalDiagChar E I ρ hRed j)
    (fun _ => rfl) (fun _ => rfl)

/-- Equivalence between unit separation of `ratioChar χ_i χ_j g₀ - 1` and `χ_i g₀ - χ_j g₀`. -/
theorem isUnit_ratioChar_sub_one_iff {S G : Type*} [CommRing S] [Group G]
    (χ_i χ_j : G →* Sˣ) (g₀ : G) :
    IsUnit (((ratioChar χ_i χ_j g₀ : Sˣ) : S) - 1) ↔
      IsUnit (((χ_i g₀ : Sˣ) : S) - ((χ_j g₀ : Sˣ) : S)) := by
  have hfac : (((χ_i g₀ : Sˣ) : S) - ((χ_j g₀ : Sˣ) : S)) =
      (((ratioChar χ_i χ_j g₀ : Sˣ) : S) - 1) * ((χ_j g₀ : Sˣ) : S) := by
    rw [ratioChar_apply_def, Units.val_mul, sub_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]
  rw [hfac]
  exact ⟨fun hu => hu.mul (χ_j g₀).isUnit, fun hprod => isUnit_of_mul_isUnit_left hprod⟩

/-- **Zero-Coboundary Criterion**: If $g_0 \in G$ diagonalizes corner $(i, j)$ modulo
$J_{ij}(E, I)$ and separates $\chi_i$ from $\chi_j$ by a unit in $R \⧸ I$, then any principal
1-coboundary equal to `extCocycleHom ... φ` forces $n = 0$ and `extCocycleHom ... φ = 0`. -/
theorem coboundary_eq_extCocycleHom_imp_zero (E : GenMatrixAlgebra R r M) (I : Ideal R)
    {G N : Type*} [Group G] [AddCommGroup N] [Module (R ⧸ I) N]
    (ρ : GmaRepHom E G) {i j : Fin r} (hij : i ≠ j)
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    {g₀ : G} (h_diag : (ρ.rho g₀).entry i j ∈ E.offDiagPathSubmodule I i j)
    (h_sep : IsUnit (((ratioChar χ_i χ_j g₀ : (R ⧸ I)ˣ) : R ⧸ I) - 1))
    {φ : OffDiagQuot E I i j →ₗ[R ⧸ I] N} {n : N}
    (hcob : coboundaryMap (R ⧸ I) G N (ratioChar χ_i χ_j) n =
      extCocycleHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j φ) :
    n = 0 ∧ extCocycleHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j φ = 0 := by
  have heval : (coboundaryMap (R ⧸ I) G N (ratioChar χ_i χ_j) n).1 g₀ =
      (extCocycleHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j φ).1 g₀ :=
    congr_fun (congr_arg Subtype.val hcob) g₀
  rw [coboundaryMap_val_def, extCocycleHom_apply] at heval
  have hmk0 : mkOffDiagQuot E I i j ((ρ.rho g₀).entry i j) = 0 :=
    (mkOffDiagQuot_eq_zero_iff E I i j _).mpr h_diag
  rw [hmk0, map_zero, smul_zero] at heval
  obtain ⟨u, hu⟩ := h_sep
  rw [← hu] at heval
  have hn0 : n = 0 := by
    calc
      n = (1 : R ⧸ I) • n := (one_smul (R ⧸ I) n).symm
      _ = (((u⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) * (u : R ⧸ I)) • n := by
        rw [Units.inv_mul]
      _ = ((u⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) • ((u : R ⧸ I) • n) :=
        mul_smul ((u⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) (u : R ⧸ I) n
      _ = 0 := by
        rw [heval, smul_zero]
  refine ⟨hn0, ?_⟩
  rw [← hcob, hn0, map_zero]

/-- Under `h_diag` and `h_sep` alone, the image of `extCocycleHom` has trivial intersection with
`TwistedCoboundary`. -/
theorem range_extCocycleHom_inf_coboundary_eq_bot (E : GenMatrixAlgebra R r M) (I : Ideal R)
    {G : Type*} (N : Type*) [Group G] [AddCommGroup N] [Module (R ⧸ I) N]
    (ρ : GmaRepHom E G) {i j : Fin r} (hij : i ≠ j)
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    {g₀ : G} (h_diag : (ρ.rho g₀).entry i j ∈ E.offDiagPathSubmodule I i j)
    (h_sep : IsUnit (((ratioChar χ_i χ_j g₀ : (R ⧸ I)ˣ) : R ⧸ I) - 1)) :
    LinearMap.range (extCocycleHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j) ⊓
      TwistedCoboundary (R ⧸ I) G N (ratioChar χ_i χ_j) = ⊥ := by
  rw [eq_bot_iff]
  rintro c ⟨⟨φ, rfl⟩, hcob⟩
  rw [twistedCoboundary_def] at hcob
  obtain ⟨n, hn⟩ := hcob
  have hz := coboundary_eq_extCocycleHom_imp_zero E I ρ hij χ_i χ_j hχ_i hχ_j h_diag h_sep hn
  rw [Submodule.mem_bot]
  exact hz.2

/-- Injectivity of `extCocycleHom` under $R$-generation of `OffDiagQuot E I i j` by
$\{\overline{\rho_{ij}(g)} \mid g \in G\}$. -/
theorem extCocycleHom_injective (E : GenMatrixAlgebra R r M) (I : Ideal R)
    {G : Type*} (N : Type*) [Group G] [AddCommGroup N] [Module (R ⧸ I) N]
    (ρ : GmaRepHom E G) {i j : Fin r} (hij : i ≠ j)
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    (h_gen : Submodule.span R
      (Set.range fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) = ⊤) :
    Function.Injective (extCocycleHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  have hvanish : ∀ g : G, φ (mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) = 0 := by
    intro g
    have hg : (extCocycleHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j φ).1 g = 0 :=
      congr_fun (congr_arg Subtype.val hφ) g
    rw [extCocycleHom_apply] at hg
    calc
      φ (mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) =
          (1 : R ⧸ I) • φ (mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) :=
        (one_smul (R ⧸ I) _).symm
      _ = (((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) * (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I)) •
          φ (mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) := by
        rw [Units.mul_inv]
      _ = ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) •
          ((((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) •
            φ (mkOffDiagQuot E I i j ((ρ.rho g).entry i j))) :=
        mul_smul _ _ _
      _ = 0 := by
        rw [hg, smul_zero]
  have hspan_q : Submodule.span (R ⧸ I)
      (Set.range fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) = ⊤ :=
    (offDiagQuot_span_quotient_eq_top_iff E I i j _).mpr h_gen
  have htop_le : (⊤ : Submodule (R ⧸ I) (OffDiagQuot E I i j)) ≤ LinearMap.ker φ := by
    rw [← hspan_q, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact hvanish g
  ext q
  exact htop_le Submodule.mem_top

/-- **Bellaiche--Chenevier Theorem 1.5.5** (Injectivity of `extClassHom`): Suppose there exists
$g_0 \in G$ whose $(i, j)$ entry lies in $J_{ij}(E, I)$ and for which
$\chi_i(g_0)\chi_j(g_0)^{-1} - 1$ is a unit in $R \⧸ I$, and suppose the classes
$\overline{\rho_{ij}(g)}$ ($g \in G$) span `OffDiagQuot E I i j` over $R$. Then `extClassHom` is
injective for every $(R \⧸ I)$-module $N$. -/
theorem extClassHom_injective (E : GenMatrixAlgebra R r M) (I : Ideal R)
    {G : Type*} (N : Type*) [Group G] [AddCommGroup N] [Module (R ⧸ I) N]
    (ρ : GmaRepHom E G) {i j : Fin r} (hij : i ≠ j)
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    {g₀ : G} (h_diag : (ρ.rho g₀).entry i j ∈ E.offDiagPathSubmodule I i j)
    (h_sep : IsUnit (((ratioChar χ_i χ_j g₀ : (R ⧸ I)ˣ) : R ⧸ I) - 1))
    (h_gen : Submodule.span R
      (Set.range fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) = ⊤) :
    Function.Injective (extClassHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  rw [extClassHom_apply, mkTwistedH1_apply_def, Submodule.Quotient.mk_eq_zero,
    twistedCoboundary_def] at hφ
  obtain ⟨n, hn⟩ := hφ
  have hz := coboundary_eq_extCocycleHom_imp_zero E I ρ hij χ_i χ_j hχ_i hχ_j h_diag h_sep hn
  exact (injective_iff_map_eq_zero _).mp
    (extCocycleHom_injective E I N ρ hij χ_i χ_j hχ_i hχ_j h_gen) φ hz.2

/-- Specialization of Bellaiche--Chenevier Theorem 1.5.5 to `totalExtClassHom` when
`E.totalReducibilityIdeal ≤ I`. -/
theorem totalExtClassHom_injective (E : GenMatrixAlgebra R r M) (I : Ideal R)
    {G : Type*} (N : Type*) [Group G] [AddCommGroup N] [Module (R ⧸ I) N]
    (ρ : GmaRepHom E G) (hRed : E.totalReducibilityIdeal ≤ I)
    {i j : Fin r} (hij : i ≠ j) {g₀ : G}
    (h_diag : (ρ.rho g₀).entry i j ∈ E.offDiagPathSubmodule I i j)
    (h_sep : IsUnit
      (((ratioChar (extTotalDiagChar E I ρ hRed i) (extTotalDiagChar E I ρ hRed j) g₀ :
        (R ⧸ I)ˣ) : R ⧸ I) - 1))
    (h_gen : Submodule.span R
      (Set.range fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) = ⊤) :
    Function.Injective (totalExtClassHom E I N ρ hRed i j hij) :=
  extClassHom_injective E I N ρ hij
    (extTotalDiagChar E I ρ hRed i) (extTotalDiagChar E I ρ hRed j)
    (fun _ => rfl) (fun _ => rfl) h_diag h_sep h_gen

/-- Jordan--H\"older `Module.length` lower bound on $H^1(G, N(\chi_i \chi_j^{-1}))$ induced by
`extClassHom_injective`. -/
theorem extClassHom_length_le (E : GenMatrixAlgebra R r M) (I : Ideal R)
    {G : Type*} (N : Type*) [Group G] [AddCommGroup N] [Module (R ⧸ I) N]
    (ρ : GmaRepHom E G) {i j : Fin r} (hij : i ≠ j)
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    {g₀ : G} (h_diag : (ρ.rho g₀).entry i j ∈ E.offDiagPathSubmodule I i j)
    (h_sep : IsUnit (((ratioChar χ_i χ_j g₀ : (R ⧸ I)ˣ) : R ⧸ I) - 1))
    (h_gen : Submodule.span R
      (Set.range fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) = ⊤) :
    Module.length (R ⧸ I) (OffDiagQuot E I i j →ₗ[R ⧸ I] N) ≤
      Module.length (R ⧸ I) (TwistedH1 (R ⧸ I) G N (ratioChar χ_i χ_j)) :=
  Module.length_le_of_injective
    (extClassHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j)
    (extClassHom_injective E I N ρ hij χ_i χ_j hχ_i hχ_j h_diag h_sep h_gen)

/-- Universal off-diagonal cohomology class in
$H^1(G, (\mathrm{OffDiagQuot}\;E\;I\;i\;j)(\chi_i \chi_j^{-1}))$ attached to `LinearMap.id`. -/
@[expose]
def univExtClass (E : GenMatrixAlgebra R r M) (I : Ideal R) {G : Type*} [Group G]
    (ρ : GmaRepHom E G) (i j : Fin r) (hij : i ≠ j)
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j))) :
    TwistedH1 (R ⧸ I) G (OffDiagQuot E I i j) (ratioChar χ_i χ_j) :=
  extClassHom E I (OffDiagQuot E I i j) ρ i j hij χ_i χ_j hχ_i hχ_j LinearMap.id

/-- Under the hypotheses of Bellaiche--Chenevier Theorem 1.5.5, `univExtClass` vanishes if and
only if `OffDiagQuot E I i j` is a `Subsingleton`. -/
theorem univExtClass_eq_zero_iff (E : GenMatrixAlgebra R r M) (I : Ideal R)
    {G : Type*} [Group G] (ρ : GmaRepHom E G) {i j : Fin r} (hij : i ≠ j)
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    {g₀ : G} (h_diag : (ρ.rho g₀).entry i j ∈ E.offDiagPathSubmodule I i j)
    (h_sep : IsUnit (((ratioChar χ_i χ_j g₀ : (R ⧸ I)ˣ) : R ⧸ I) - 1))
    (h_gen : Submodule.span R
      (Set.range fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) = ⊤) :
    univExtClass E I ρ i j hij χ_i χ_j hχ_i hχ_j = 0 ↔
      Subsingleton (OffDiagQuot E I i j) := by
  constructor
  · intro h0
    have hinj := extClassHom_injective E I (OffDiagQuot E I i j) ρ hij χ_i χ_j
      hχ_i hχ_j h_diag h_sep h_gen
    have hid0 : (LinearMap.id : OffDiagQuot E I i j →ₗ[R ⧸ I] OffDiagQuot E I i j) = 0 := by
      apply hinj
      rw [map_zero]
      exact h0
    refine Subsingleton.intro fun x y => ?_
    have hx : x = 0 := DFunLike.congr_fun hid0 x
    have hy : y = 0 := DFunLike.congr_fun hid0 y
    rw [hx, hy]
  · intro _
    exact Subsingleton.elim _ _

/-- Non-vanishing of `univExtClass` whenever `OffDiagQuot E I i j` is `Nontrivial`. -/
theorem univExtClass_ne_zero_of_nontrivial (E : GenMatrixAlgebra R r M) (I : Ideal R)
    {G : Type*} [Group G] (ρ : GmaRepHom E G) {i j : Fin r} (hij : i ≠ j)
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    {g₀ : G} (h_diag : (ρ.rho g₀).entry i j ∈ E.offDiagPathSubmodule I i j)
    (h_sep : IsUnit (((ratioChar χ_i χ_j g₀ : (R ⧸ I)ˣ) : R ⧸ I) - 1))
    (h_gen : Submodule.span R
      (Set.range fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) = ⊤)
    [Nontrivial (OffDiagQuot E I i j)] :
    univExtClass E I ρ i j hij χ_i χ_j hχ_i hχ_j ≠ 0 := by
  intro h0
  have hsub := (univExtClass_eq_zero_iff E I ρ hij χ_i χ_j hχ_i hχ_j h_diag h_sep h_gen).mp h0
  exact not_subsingleton (OffDiagQuot E I i j) hsub

end ExtensionCocycleAndInjectivity

section RestrictionAndSelmerBridge

variable {R : Type*} [CommRing R] {r : ℕ}
  {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]

/-- Pullback of a GMA group representation $\rho : G \to E$ along $\iota : H \to G$. -/
@[expose]
def GmaRepHom.comp {E : GenMatrixAlgebra R r M} {G H : Type*} [Group G] [Group H]
    (ρ : GmaRepHom E G) (ι : H →* G) : GmaRepHom E H where
  rho h := ρ.rho (ι h)
  rho_one := by
    rw [map_one, ρ.rho_one]
  rho_mul h₁ h₂ := by
    rw [map_mul, ρ.rho_mul]

/-- **Unramified Local Criterion** (Bellaiche--Chenevier, Proposition 1.5.9 / Ribet): If the
$(i, j)$ corner of $\rho$ lies in $J_{ij}(E, I)$ on an inertia subgroup $I_v \le G_v$, then every
class `extClassHom ... φ` belongs to $H^1_{\mathrm{ur}}(G_v, N(\chi_i \chi_j^{-1}))$. -/
theorem extClassHom_mem_unramifiedLocalH1 (E : GenMatrixAlgebra R r M) (I : Ideal R)
    {Gv : Type*} (N : Type*) [Group Gv] [AddCommGroup N] [Module (R ⧸ I) N]
    (ρ : GmaRepHom E Gv) {i j : Fin r} (hij : i ≠ j)
    (χ_i χ_j : Gv →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : Gv, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : Gv, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    (Iv : Subgroup Gv)
    (h_inert : ∀ σ : Iv, (ρ.rho σ.1).entry i j ∈ E.offDiagPathSubmodule I i j)
    (φ : OffDiagQuot E I i j →ₗ[R ⧸ I] N) :
    extClassHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j φ ∈
      unramifiedLocalH1 (R ⧸ I) Gv N (ratioChar χ_i χ_j) Iv := by
  rw [unramifiedLocalH1_def, LinearMap.mem_ker, extClassHom_apply, resTwistedH1_mk_def]
  have hres0 : resTwistedCocycle (N := N) (ratioChar χ_i χ_j) Iv.subtype
      (extCocycleHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j φ) = 0 := by
    ext σ
    rw [resTwistedCocycle_val_def, extCocycleHom_apply, Subgroup.coe_subtype]
    have hmk0 : mkOffDiagQuot E I i j ((ρ.rho σ.1).entry i j) = 0 :=
      (mkOffDiagQuot_eq_zero_iff E I i j _).mpr (h_inert σ)
    rw [hmk0, map_zero, smul_zero]
    rfl
  rw [hres0, map_zero]

/-- **Global Selmer Length Lower Bound**: When all classes `extClassHom ... φ` satisfy the local
Mazur--Rubin Selmer conditions `F`, the injection of Theorem 1.5.5 factors through
`twistedSelmerModule` and bounds its $(R \⧸ I)$-length from below. -/
theorem extClassHom_selmer_length_le (E : GenMatrixAlgebra R r M) (I : Ideal R)
    {G V : Type*} (N : Type*) [Group G] [AddCommGroup N] [Module (R ⧸ I) N]
    (ρ : GmaRepHom E G) {i j : Fin r} (hij : i ≠ j)
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    (decomp : V → Subgroup G)
    (F : NumberTheory.LinearSelmerStructure (R ⧸ I)
      (fun v => TwistedH1 (R ⧸ I) (decomp v) N ((ratioChar χ_i χ_j).comp (decomp v).subtype)))
    (h_loc : ∀ (φ : OffDiagQuot E I i j →ₗ[R ⧸ I] N) (v : V),
      twistedLocalize (R ⧸ I) G N (ratioChar χ_i χ_j) decomp v
        (extClassHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j φ) ∈ F.localCond v)
    {g₀ : G} (h_diag : (ρ.rho g₀).entry i j ∈ E.offDiagPathSubmodule I i j)
    (h_sep : IsUnit (((ratioChar χ_i χ_j g₀ : (R ⧸ I)ˣ) : R ⧸ I) - 1))
    (h_gen : Submodule.span R
      (Set.range fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) = ⊤) :
    Module.length (R ⧸ I) (OffDiagQuot E I i j →ₗ[R ⧸ I] N) ≤
      Module.length (R ⧸ I) (twistedSelmerModule (ratioChar χ_i χ_j) decomp F) := by
  let selMap : (OffDiagQuot E I i j →ₗ[R ⧸ I] N) →ₗ[R ⧸ I]
      twistedSelmerModule (ratioChar χ_i χ_j) decomp F :=
    (extClassHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j).codRestrict
      (twistedSelmerModule (ratioChar χ_i χ_j) decomp F)
      (fun φ => (mem_twistedSelmerModule F _).mpr (h_loc φ))
  have hsel_inj : Function.Injective selMap := by
    intro φ₁ φ₂ h12
    apply extClassHom_injective E I N ρ hij χ_i χ_j hχ_i hχ_j h_diag h_sep h_gen
    exact congr_arg Subtype.val h12
  exact Module.length_le_of_injective selMap hsel_inj

end RestrictionAndSelmerBridge

section ContinuousCohomologyRefinement

/-- Submodule $Z^1_{\mathrm{cont}}(G, N(\chi)) \le (G \to N)$ of continuous inhomogeneous
1-cocycles for a topological group $G$ and topological $S$-module $N$. -/
@[expose]
def ContinuousTwistedCocycle (S G N : Type*) [CommRing S] [Group G] [TopologicalSpace G]
    [AddCommGroup N] [Module S N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [ContinuousConstSMul S N] (χ : G →* Sˣ) : Submodule S (G → N) where
  carrier := {c : G → N | Continuous c ∧ ∀ g h : G, c (g * h) = ((χ g : Sˣ) : S) • c h + c g}
  add_mem' {c₁ c₂} hc₁ hc₂ :=
    ⟨hc₁.1.add hc₂.1, fun g h => by
      simp only [Pi.add_apply, hc₁.2 g h, hc₂.2 g h, smul_add]
      abel⟩
  zero_mem' :=
    ⟨continuous_const, fun g h => by
      simp only [Pi.zero_apply, smul_zero, add_zero]⟩
  smul_mem' s {c} hc :=
    ⟨hc.1.const_smul s, fun g h => by
      simp only [Pi.smul_apply, hc.2 g h, smul_add, smul_comm s ((χ g : Sˣ) : S)]⟩

@[scoped simp]
theorem mem_continuousTwistedCocycle {S G N : Type*} [CommRing S] [Group G] [TopologicalSpace G]
    [AddCommGroup N] [Module S N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [ContinuousConstSMul S N] (χ : G →* Sˣ) (c : G → N) :
    c ∈ ContinuousTwistedCocycle S G N χ ↔
      Continuous c ∧ ∀ g h : G, c (g * h) = ((χ g : Sˣ) : S) • c h + c g :=
  Iff.rfl

/-- Forgetful $S$-linear inclusion $Z^1_{\mathrm{cont}}(G, N(\chi)) \hookrightarrow
Z^1(G, N(\chi))$. -/
@[expose]
def continuousTwistedCocycleInclusion (S G N : Type*) [CommRing S] [Group G]
    [TopologicalSpace G] [AddCommGroup N] [Module S N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [ContinuousConstSMul S N] (χ : G →* Sˣ) :
    ContinuousTwistedCocycle S G N χ →ₗ[S] TwistedCocycle S G N χ where
  toFun c := ⟨c.1, c.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Principal continuous 1-coboundary map $N \to Z^1_{\mathrm{cont}}(G, N(\chi))$ when
$g \mapsto (\chi(g) : S)$ is continuous. -/
@[expose]
def continuousCoboundaryMap (S G N : Type*) [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] [Group G] [TopologicalSpace G] [AddCommGroup N] [Module S N]
    [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul S N]
    (χ : G →* Sˣ) (hχ_cont : Continuous fun g : G => ((χ g : Sˣ) : S)) :
    N →ₗ[S] ContinuousTwistedCocycle S G N χ where
  toFun n :=
    ⟨fun g => (((χ g : Sˣ) : S) - 1) • n,
      ⟨(hχ_cont.sub continuous_const).smul continuous_const,
        (coboundaryMap S G N χ n).2⟩⟩
  map_add' n₁ n₂ := by
    ext g
    exact smul_add (((χ g : Sˣ) : S) - 1) n₁ n₂
  map_smul' s n := by
    ext g
    exact smul_comm (((χ g : Sˣ) : S) - 1) s n

/-- Submodule of continuous 1-coboundaries $B^1_{\mathrm{cont}}(G, N(\chi))$. -/
@[expose]
def ContinuousTwistedCoboundary (S G N : Type*) [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] [Group G] [TopologicalSpace G] [AddCommGroup N] [Module S N]
    [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul S N]
    (χ : G →* Sˣ) (hχ_cont : Continuous fun g : G => ((χ g : Sˣ) : S)) :
    Submodule S (ContinuousTwistedCocycle S G N χ) :=
  LinearMap.range (continuousCoboundaryMap S G N χ hχ_cont)

/-- Continuous first group cohomology $H^1_{\mathrm{cont}}(G, N(\chi)) =
Z^1_{\mathrm{cont}} \⧸ B^1_{\mathrm{cont}}$. -/
abbrev ContinuousTwistedH1 (S G N : Type*) [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] [Group G] [TopologicalSpace G] [AddCommGroup N] [Module S N]
    [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul S N]
    (χ : G →* Sˣ) (hχ_cont : Continuous fun g : G => ((χ g : Sˣ) : S)) : Type _ :=
  (ContinuousTwistedCocycle S G N χ) ⧸ (ContinuousTwistedCoboundary S G N χ hχ_cont)

/-- Forgetful $S$-linear comparison map $H^1_{\mathrm{cont}}(G, N(\chi)) \to H^1(G, N(\chi))$. -/
@[expose]
def continuousTwistedH1Forget (S G N : Type*) [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] [Group G] [TopologicalSpace G] [AddCommGroup N] [Module S N]
    [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul S N]
    (χ : G →* Sˣ) (hχ_cont : Continuous fun g : G => ((χ g : Sˣ) : S)) :
    ContinuousTwistedH1 S G N χ hχ_cont →ₗ[S] TwistedH1 S G N χ :=
  Submodule.mapQ (ContinuousTwistedCoboundary S G N χ hχ_cont) (TwistedCoboundary S G N χ)
    (continuousTwistedCocycleInclusion S G N χ)
    (by
      rintro _ ⟨n, rfl⟩
      rw [twistedCoboundary_def]
      refine ⟨n, ?_⟩
      ext g
      rfl)

/-- For any continuous character $\chi$, the forgetful map
$H^1_{\mathrm{cont}}(G, N(\chi)) \to H^1(G, N(\chi))$ is unconditionally injective. -/
theorem continuousTwistedH1Forget_injective (S G N : Type*) [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] [Group G] [TopologicalSpace G] [AddCommGroup N] [Module S N]
    [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul S N]
    (χ : G →* Sˣ) (hχ_cont : Continuous fun g : G => ((χ g : Sˣ) : S)) :
    Function.Injective (continuousTwistedH1Forget S G N χ hχ_cont) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine Quotient.inductionOn' x (fun c => ?_) hx
  intro hc
  change Submodule.mapQ _ _ _ _ (Submodule.Quotient.mk c) = 0 at hc
  rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, twistedCoboundary_def] at hc
  obtain ⟨n, hn⟩ := hc
  apply (Submodule.Quotient.mk_eq_zero (ContinuousTwistedCoboundary S G N χ hχ_cont)).mpr
  refine ⟨n, ?_⟩
  ext g
  exact congr_fun (congr_arg Subtype.val hn) g

section ContinuousGmaMaps

variable {R : Type*} [CommRing R] {r : ℕ}
  {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]

/-- Continuous 1-cocycle map sending $\varphi \in \mathrm{OffDiagQuot}\;E\;I\;i\;j \to_L N$ into
$Z^1_{\mathrm{cont}}(G, N(\chi_i \chi_j^{-1}))$. -/
@[expose]
def continuousExtCocycleHom (E : GenMatrixAlgebra R r M) (I : Ideal R)
    [TopologicalSpace (R ⧸ I)]
    {G : Type*} (N : Type*) [Group G] [TopologicalSpace G]
    [AddCommGroup N] [Module (R ⧸ I) N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [ContinuousSMul (R ⧸ I) N]
    (ρ : GmaRepHom E G) (i j : Fin r) (hij : i ≠ j)
    [TopologicalSpace (OffDiagQuot E I i j)]
    (hρ_cont : Continuous fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j))
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    (hχj_inv_cont : Continuous fun g : G => (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I)) :
    (OffDiagQuot E I i j →L[R ⧸ I] N) →ₗ[R ⧸ I]
      ContinuousTwistedCocycle (R ⧸ I) G N (ratioChar χ_i χ_j) where
  toFun φ :=
    ⟨extCocycleFun E I ρ i j χ_j φ.toLinearMap,
      ⟨hχj_inv_cont.smul (φ.continuous.comp hρ_cont),
        extCocycleFun_mul E I ρ hij χ_i χ_j hχ_i hχ_j φ.toLinearMap⟩⟩
  map_add' φ₁ φ₂ := by
    ext g
    exact smul_add (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) _ _
  map_smul' s φ := by
    ext g
    exact smul_comm (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) s _

/-- Continuous extension-class homomorphism into $H^1_{\mathrm{cont}}(G, N(\chi_i \chi_j^{-1}))$
(Bellaiche--Chenevier, Theorem 1.5.5, topological case). -/
@[expose]
def continuousExtClassHom (E : GenMatrixAlgebra R r M) (I : Ideal R)
    [TopologicalSpace (R ⧸ I)] [IsTopologicalRing (R ⧸ I)]
    {G : Type*} (N : Type*) [Group G] [TopologicalSpace G]
    [AddCommGroup N] [Module (R ⧸ I) N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [ContinuousSMul (R ⧸ I) N]
    (ρ : GmaRepHom E G) (i j : Fin r) (hij : i ≠ j)
    [TopologicalSpace (OffDiagQuot E I i j)]
    (hρ_cont : Continuous fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j))
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    (hχi_cont : Continuous fun g : G => ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I))
    (hχj_inv_cont : Continuous fun g : G => (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I)) :
    (OffDiagQuot E I i j →L[R ⧸ I] N) →ₗ[R ⧸ I]
      ContinuousTwistedH1 (R ⧸ I) G N (ratioChar χ_i χ_j) (by
        have heq : (fun g : G => ((ratioChar χ_i χ_j g : (R ⧸ I)ˣ) : R ⧸ I)) =
            fun g : G => ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) * (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) := by
          ext g
          rfl
        rw [heq]
        exact hχi_cont.mul hχj_inv_cont) :=
  (Submodule.mkQ (ContinuousTwistedCoboundary (R ⧸ I) G N (ratioChar χ_i χ_j) _)).comp
    (continuousExtCocycleHom E I N ρ i j hij hρ_cont χ_i χ_j hχ_i hχ_j hχj_inv_cont)

/-- **Continuous Bellaiche--Chenevier Theorem 1.5.5**: `continuousExtClassHom` is injective under
`h_diag`, `h_sep`, and `h_gen`. -/
theorem continuousExtClassHom_injective (E : GenMatrixAlgebra R r M) (I : Ideal R)
    [TopologicalSpace (R ⧸ I)] [IsTopologicalRing (R ⧸ I)]
    {G : Type*} (N : Type*) [Group G] [TopologicalSpace G]
    [AddCommGroup N] [Module (R ⧸ I) N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [ContinuousSMul (R ⧸ I) N]
    (ρ : GmaRepHom E G) {i j : Fin r} (hij : i ≠ j)
    [TopologicalSpace (OffDiagQuot E I i j)]
    (hρ_cont : Continuous fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j))
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    (hχi_cont : Continuous fun g : G => ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I))
    (hχj_inv_cont : Continuous fun g : G => (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I))
    {g₀ : G} (h_diag : (ρ.rho g₀).entry i j ∈ E.offDiagPathSubmodule I i j)
    (h_sep : IsUnit (((ratioChar χ_i χ_j g₀ : (R ⧸ I)ˣ) : R ⧸ I) - 1))
    (h_gen : Submodule.span R
      (Set.range fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) = ⊤) :
    Function.Injective
      (continuousExtClassHom E I N ρ i j hij hρ_cont χ_i χ_j hχ_i hχ_j
        hχi_cont hχj_inv_cont) := by
  intro φ₁ φ₂ h12
  have halg : extClassHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j φ₁.toLinearMap =
      extClassHom E I N ρ i j hij χ_i χ_j hχ_i hχ_j φ₂.toLinearMap :=
    congr_arg (continuousTwistedH1Forget (R ⧸ I) G N (ratioChar χ_i χ_j) _) h12
  have hlin := extClassHom_injective E I N ρ hij χ_i χ_j hχ_i hχ_j h_diag h_sep h_gen halg
  ext q
  exact DFunLike.congr_fun hlin q

/-- Discrete-quotient / profinite locally-constant refinement: when `OffDiagQuot E I i j` carries
the discrete topology, every algebraic $(R \⧸ I)$-linear map out of `OffDiagQuot E I i j` maps
into $H^1_{\mathrm{cont}}(G, N(\chi_i \chi_j^{-1}))$. -/
@[expose]
def discreteExtClassHom (E : GenMatrixAlgebra R r M) (I : Ideal R)
    [TopologicalSpace (R ⧸ I)] [IsTopologicalRing (R ⧸ I)]
    {G : Type*} (N : Type*) [Group G] [TopologicalSpace G]
    [AddCommGroup N] [Module (R ⧸ I) N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [ContinuousSMul (R ⧸ I) N]
    (ρ : GmaRepHom E G) (i j : Fin r) (hij : i ≠ j)
    [TopologicalSpace (OffDiagQuot E I i j)] [DiscreteTopology (OffDiagQuot E I i j)]
    (hρ_cont : Continuous fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j))
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    (hχi_cont : Continuous fun g : G => ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I))
    (hχj_inv_cont : Continuous fun g : G => (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I)) :
    (OffDiagQuot E I i j →ₗ[R ⧸ I] N) →ₗ[R ⧸ I]
      ContinuousTwistedH1 (R ⧸ I) G N (ratioChar χ_i χ_j) (by
        have heq : (fun g : G => ((ratioChar χ_i χ_j g : (R ⧸ I)ˣ) : R ⧸ I)) =
            fun g : G => ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) * (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) := by
          ext g
          rfl
        rw [heq]
        exact hχi_cont.mul hχj_inv_cont) where
  toFun φ :=
    continuousExtClassHom E I N ρ i j hij hρ_cont χ_i χ_j hχ_i hχ_j hχi_cont hχj_inv_cont
      { toLinearMap := φ, cont := continuous_of_discreteTopology }
  map_add' φ₁ φ₂ :=
    map_add
      (continuousExtClassHom E I N ρ i j hij hρ_cont χ_i χ_j hχ_i hχ_j hχi_cont hχj_inv_cont)
      { toLinearMap := φ₁, cont := continuous_of_discreteTopology }
      { toLinearMap := φ₂, cont := continuous_of_discreteTopology }
  map_smul' s φ :=
    LinearMap.map_smul
      (continuousExtClassHom E I N ρ i j hij hρ_cont χ_i χ_j hχ_i hχ_j hχi_cont hχj_inv_cont) s
      { toLinearMap := φ, cont := continuous_of_discreteTopology }

/-- Injectivity of `discreteExtClassHom` into $H^1_{\mathrm{cont}}(G, N(\chi_i \chi_j^{-1}))$. -/
theorem discreteExtClassHom_injective (E : GenMatrixAlgebra R r M) (I : Ideal R)
    [TopologicalSpace (R ⧸ I)] [IsTopologicalRing (R ⧸ I)]
    {G : Type*} (N : Type*) [Group G] [TopologicalSpace G]
    [AddCommGroup N] [Module (R ⧸ I) N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [ContinuousSMul (R ⧸ I) N]
    (ρ : GmaRepHom E G) {i j : Fin r} (hij : i ≠ j)
    [TopologicalSpace (OffDiagQuot E I i j)] [DiscreteTopology (OffDiagQuot E I i j)]
    (hρ_cont : Continuous fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j))
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    (hχi_cont : Continuous fun g : G => ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I))
    (hχj_inv_cont : Continuous fun g : G => (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I))
    {g₀ : G} (h_diag : (ρ.rho g₀).entry i j ∈ E.offDiagPathSubmodule I i j)
    (h_sep : IsUnit (((ratioChar χ_i χ_j g₀ : (R ⧸ I)ˣ) : R ⧸ I) - 1))
    (h_gen : Submodule.span R
      (Set.range fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) = ⊤) :
    Function.Injective
      (discreteExtClassHom E I N ρ i j hij hρ_cont χ_i χ_j hχ_i hχ_j
        hχi_cont hχj_inv_cont) := by
  intro φ₁ φ₂ h12
  let c₁ : OffDiagQuot E I i j →L[R ⧸ I] N :=
    { toLinearMap := φ₁, cont := continuous_of_discreteTopology }
  let c₂ : OffDiagQuot E I i j →L[R ⧸ I] N :=
    { toLinearMap := φ₂, cont := continuous_of_discreteTopology }
  have hc : c₁ = c₂ :=
    continuousExtClassHom_injective E I N ρ hij hρ_cont χ_i χ_j hχ_i hχ_j
      hχi_cont hχj_inv_cont h_diag h_sep h_gen h12
  exact congr_arg ContinuousLinearMap.toLinearMap hc

/-- Jordan--H\"older `Module.length` bound into $H^1_{\mathrm{cont}}(G, N(\chi_i \chi_j^{-1}))$ in
the discrete-quotient / profinite locally-constant case. -/
theorem discreteExtClassHom_length_le (E : GenMatrixAlgebra R r M) (I : Ideal R)
    [TopologicalSpace (R ⧸ I)] [IsTopologicalRing (R ⧸ I)]
    {G : Type*} (N : Type*) [Group G] [TopologicalSpace G]
    [AddCommGroup N] [Module (R ⧸ I) N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [ContinuousSMul (R ⧸ I) N]
    (ρ : GmaRepHom E G) {i j : Fin r} (hij : i ≠ j)
    [TopologicalSpace (OffDiagQuot E I i j)] [DiscreteTopology (OffDiagQuot E I i j)]
    (hρ_cont : Continuous fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j))
    (χ_i χ_j : G →* (R ⧸ I)ˣ)
    (hχ_i : ∀ g : G, ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv i ((ρ.rho g).entry i i)))
    (hχ_j : ∀ g : G, ((χ_j g : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (E.diagEquiv j ((ρ.rho g).entry j j)))
    (hχi_cont : Continuous fun g : G => ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I))
    (hχj_inv_cont : Continuous fun g : G => (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I))
    {g₀ : G} (h_diag : (ρ.rho g₀).entry i j ∈ E.offDiagPathSubmodule I i j)
    (h_sep : IsUnit (((ratioChar χ_i χ_j g₀ : (R ⧸ I)ˣ) : R ⧸ I) - 1))
    (h_gen : Submodule.span R
      (Set.range fun g : G => mkOffDiagQuot E I i j ((ρ.rho g).entry i j)) = ⊤) :
    Module.length (R ⧸ I) (OffDiagQuot E I i j →ₗ[R ⧸ I] N) ≤
      Module.length (R ⧸ I)
        (ContinuousTwistedH1 (R ⧸ I) G N (ratioChar χ_i χ_j) (by
          have heq : (fun g : G => ((ratioChar χ_i χ_j g : (R ⧸ I)ˣ) : R ⧸ I)) =
              fun g : G => ((χ_i g : (R ⧸ I)ˣ) : R ⧸ I) * (((χ_j g)⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) := by
            ext g
            rfl
          rw [heq]
          exact hχi_cont.mul hχj_inv_cont)) :=
  Module.length_le_of_injective
    (discreteExtClassHom E I N ρ i j hij hρ_cont χ_i χ_j hχ_i hχ_j hχi_cont hχj_inv_cont)
    (discreteExtClassHom_injective E I N ρ hij hρ_cont χ_i χ_j hχ_i hχ_j
      hχi_cont hχj_inv_cont h_diag h_sep h_gen)

end ContinuousGmaMaps

end ContinuousCohomologyRefinement

section NonVacuityWitnesses

/-- **Non-Vacuity Witness 1 (Finite Non-Abelian Group $\mathbb{F}_3 \rtimes \mathbb{F}_3^\times$)**:
Over $R = \mathrm{ZMod}\;3$ with $I = \bot$, $g_0 = \langle 0, -1 \rangle$ satisfies all hypotheses
of Theorem 1.5.5 and produces a non-zero universal extension class in $H^1$ of positive length. -/
theorem affZMod3_univExtClass_ne_zero :
    (((affUpperRep (ZMod 3) 0).rho (⟨0, -1⟩ : AffGroup (ZMod 3))).entry 0 1 ∈
      (modelGma2 (ZMod 3) 0).offDiagPathSubmodule ⊥ 0 1) ∧
    IsUnit (((ratioChar (affQuotScaleChar (ZMod 3) ⊥) 1 (⟨0, -1⟩ : AffGroup (ZMod 3)) :
      (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))ˣ) : ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) - 1) ∧
    (Submodule.span (ZMod 3) (Set.range fun g : AffGroup (ZMod 3) =>
      mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1
        (((affUpperRep (ZMod 3) 0).rho g).entry 0 1)) = ⊤) ∧
    univExtClass (modelGma2 (ZMod 3) 0) ⊥ (affUpperRep (ZMod 3) 0) 0 1 zero_ne_one
      (affQuotScaleChar (ZMod 3) ⊥) 1 (fun _ => rfl) (fun _ => rfl) ≠ 0 ∧
    0 < Module.length (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))
      (TwistedH1 (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) (AffGroup (ZMod 3))
        (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1)
        (ratioChar (affQuotScaleChar (ZMod 3) ⊥) 1)) := by
  have h_diag : ((affUpperRep (ZMod 3) 0).rho (⟨0, -1⟩ : AffGroup (ZMod 3))).entry 0 1 ∈
      (modelGma2 (ZMod 3) 0).offDiagPathSubmodule ⊥ 0 1 := by
    rw [affUpperRep_entry_zero_one]
    exact Submodule.zero_mem _
  have h_sep : IsUnit (((ratioChar (affQuotScaleChar (ZMod 3) ⊥) 1
      (⟨0, -1⟩ : AffGroup (ZMod 3)) : (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))ˣ) :
        ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) - 1) := by
    have hval : (((ratioChar (affQuotScaleChar (ZMod 3) ⊥) 1
        (⟨0, -1⟩ : AffGroup (ZMod 3)) : (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))ˣ) :
          ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) - 1) = 1 := by
      rw [ratioChar_apply_def, MonoidHom.one_apply, inv_one, mul_one, affQuotScaleChar_val]
      rw [← map_one (Ideal.Quotient.mk (⊥ : Ideal (ZMod 3))), ← map_sub]
      have h3 : (((-1 : (ZMod 3)ˣ) : ZMod 3) - 1) = 1 := rfl
      rw [h3, map_one]
    rw [hval]
    exact isUnit_one
  have h_gen := affUpperRep_span_eq_top (R := ZMod 3) 0 ⊥
  have h_nontriv := modelGma2_zmod3_offDiagQuot_nontrivial
  have h_ne0 : univExtClass (modelGma2 (ZMod 3) 0) ⊥ (affUpperRep (ZMod 3) 0) 0 1 zero_ne_one
      (affQuotScaleChar (ZMod 3) ⊥) 1 (fun _ => rfl) (fun _ => rfl) ≠ 0 :=
    univExtClass_ne_zero_of_nontrivial (modelGma2 (ZMod 3) 0) ⊥ (affUpperRep (ZMod 3) 0)
      zero_ne_one (affQuotScaleChar (ZMod 3) ⊥) 1 (fun _ => rfl) (fun _ => rfl)
      h_diag h_sep h_gen
  have hnt_h1 : Nontrivial
      (TwistedH1 (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) (AffGroup (ZMod 3))
        (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1)
        (ratioChar (affQuotScaleChar (ZMod 3) ⊥) 1)) :=
    ⟨⟨_, 0, h_ne0⟩⟩
  exact ⟨h_diag, h_sep, h_gen, h_ne0, Module.length_pos⟩

/-- **Non-Vacuity Witness 1b (Continuous Topological Refinement)**: Equipping `AffGroup (ZMod 3)`,
`ZMod 3 ⧸ ⊥`, and `OffDiagQuot` with the discrete topology (`⊥`) inhabits every topological
hypothesis of `discreteExtClassHom_injective`. -/
theorem affZMod3_discreteExtClass_injective :
    let _tS : TopologicalSpace (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) := ⊥
    let _dS : DiscreteTopology (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) := ⟨rfl⟩
    let _rS : IsTopologicalRing (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) :=
      DiscreteTopology.topologicalRing
    let _tG : TopologicalSpace (AffGroup (ZMod 3)) := ⊥
    let _dG : DiscreteTopology (AffGroup (ZMod 3)) := ⟨rfl⟩
    let _tQ : TopologicalSpace (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) := ⊥
    let _dQ : DiscreteTopology (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) := ⟨rfl⟩
    let _agQ : IsTopologicalAddGroup (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) :=
      { continuous_add := continuous_of_discreteTopology
        continuous_neg := continuous_of_discreteTopology }
    let _csQ : ContinuousSMul (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))
      (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) := ⟨continuous_of_discreteTopology⟩
    Function.Injective
      (discreteExtClassHom (modelGma2 (ZMod 3) 0) ⊥
        (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) (affUpperRep (ZMod 3) 0) 0 1 zero_ne_one
        continuous_of_discreteTopology (affQuotScaleChar (ZMod 3) ⊥) 1
        (fun _ => rfl) (fun _ => rfl)
        continuous_of_discreteTopology continuous_of_discreteTopology) := by
  dsimp only
  let _tS : TopologicalSpace (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) := ⊥
  let _dS : DiscreteTopology (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) := ⟨rfl⟩
  let _rS : IsTopologicalRing (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) :=
    DiscreteTopology.topologicalRing
  let _tG : TopologicalSpace (AffGroup (ZMod 3)) := ⊥
  let _dG : DiscreteTopology (AffGroup (ZMod 3)) := ⟨rfl⟩
  let _tQ : TopologicalSpace (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) := ⊥
  let _dQ : DiscreteTopology (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) := ⟨rfl⟩
  let _agQ : IsTopologicalAddGroup (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  let _csQ : ContinuousSMul (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))
    (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) := ⟨continuous_of_discreteTopology⟩
  obtain ⟨h_diag, h_sep, h_gen, _, _⟩ := affZMod3_univExtClass_ne_zero
  exact discreteExtClassHom_injective (modelGma2 (ZMod 3) 0) ⊥
    (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) (affUpperRep (ZMod 3) 0) zero_ne_one
    continuous_of_discreteTopology (affQuotScaleChar (ZMod 3) ⊥) 1
    (fun _ => rfl) (fun _ => rfl)
    continuous_of_discreteTopology continuous_of_discreteTopology h_diag h_sep h_gen

/-- **Non-Vacuity Witness 2 (Infinite Dihedral Group $D_\infty = \mathbb{Z} \rtimes \{\pm 1\}$ over
$R = \mathbb{Z}$ with Non-Zero Reducibility Ideal $5\mathbb{Z}$)**: For `modelGma2 ℤ 5` and
$I = 5\mathbb{Z} = I_{\mathrm{red}} \ne \bot$, $g_0 = \langle 0, -1 \rangle$ satisfies Theorem
1.5.5 and produces a non-zero universal extension class in $H^1$ of positive length. -/
theorem intDihedral_univExtClass_ne_zero :
    (modelGma2 ℤ 5).totalReducibilityIdeal = Ideal.span ({(5 : ℤ)} : Set ℤ) ∧
    (modelGma2 ℤ 5).totalReducibilityIdeal ≠ ⊥ ∧
    (((affUpperRep ℤ 5).rho (⟨0, -1⟩ : AffGroup ℤ)).entry 0 1 ∈
      (modelGma2 ℤ 5).offDiagPathSubmodule (Ideal.span ({(5 : ℤ)} : Set ℤ)) 0 1) ∧
    IsUnit (((ratioChar (affQuotScaleChar ℤ (Ideal.span ({(5 : ℤ)} : Set ℤ))) 1
      (⟨0, -1⟩ : AffGroup ℤ) : (ℤ ⧸ Ideal.span ({(5 : ℤ)} : Set ℤ))ˣ) :
        ℤ ⧸ Ideal.span ({(5 : ℤ)} : Set ℤ)) - 1) ∧
    univExtClass (modelGma2 ℤ 5) (Ideal.span ({(5 : ℤ)} : Set ℤ)) (affUpperRep ℤ 5) 0 1
      zero_ne_one (affQuotScaleChar ℤ (Ideal.span ({(5 : ℤ)} : Set ℤ))) 1
      (fun _ => rfl) (fun _ => rfl) ≠ 0 ∧
    0 < Module.length (ℤ ⧸ Ideal.span ({(5 : ℤ)} : Set ℤ))
      (TwistedH1 (ℤ ⧸ Ideal.span ({(5 : ℤ)} : Set ℤ)) (AffGroup ℤ)
        (OffDiagQuot (modelGma2 ℤ 5) (Ideal.span ({(5 : ℤ)} : Set ℤ)) 0 1)
        (ratioChar (affQuotScaleChar ℤ (Ideal.span ({(5 : ℤ)} : Set ℤ))) 1)) := by
  let I5 : Ideal ℤ := Ideal.span ({(5 : ℤ)} : Set ℤ)
  have h_red_eq := modelGma2_totalReducibilityIdeal (5 : ℤ)
  have h_red_ne : (modelGma2 ℤ 5).totalReducibilityIdeal ≠ ⊥ := by
    rw [h_red_eq, ne_eq, Ideal.span_singleton_eq_bot]
    omega
  have h_diag : ((affUpperRep ℤ 5).rho (⟨0, -1⟩ : AffGroup ℤ)).entry 0 1 ∈
      (modelGma2 ℤ 5).offDiagPathSubmodule I5 0 1 := by
    rw [affUpperRep_entry_zero_one]
    exact Submodule.zero_mem _
  have h_sep : IsUnit (((ratioChar (affQuotScaleChar ℤ I5) 1 (⟨0, -1⟩ : AffGroup ℤ) :
      (ℤ ⧸ I5)ˣ) : ℤ ⧸ I5) - 1) := by
    have hval : (((ratioChar (affQuotScaleChar ℤ I5) 1 (⟨0, -1⟩ : AffGroup ℤ) :
        (ℤ ⧸ I5)ˣ) : ℤ ⧸ I5) - 1) = Ideal.Quotient.mk I5 (-2 : ℤ) := by
      rw [ratioChar_apply_def, MonoidHom.one_apply, inv_one, mul_one, affQuotScaleChar_val]
      rw [← map_one (Ideal.Quotient.mk I5), ← map_sub]
      rfl
    rw [hval, isUnit_iff_exists_inv]
    refine ⟨Ideal.Quotient.mk I5 (-3 : ℤ), ?_⟩
    rw [← map_mul]
    have h6 : (-2 : ℤ) * (-3) = 1 + 5 := by norm_num
    rw [h6, map_add, map_one]
    have h5 : Ideal.Quotient.mk I5 (5 : ℤ) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)
    rw [h5, add_zero]
  have h_gen := affUpperRep_span_eq_top (R := ℤ) 5 I5
  have h_nontriv := modelGma2_int5_offDiagQuot_nontrivial
  have h_ne0 : univExtClass (modelGma2 ℤ 5) I5 (affUpperRep ℤ 5) 0 1 zero_ne_one
      (affQuotScaleChar ℤ I5) 1 (fun _ => rfl) (fun _ => rfl) ≠ 0 :=
    univExtClass_ne_zero_of_nontrivial (modelGma2 ℤ 5) I5 (affUpperRep ℤ 5) zero_ne_one
      (affQuotScaleChar ℤ I5) 1 (fun _ => rfl) (fun _ => rfl) h_diag h_sep h_gen
  have hnt_h1 : Nontrivial
      (TwistedH1 (ℤ ⧸ I5) (AffGroup ℤ) (OffDiagQuot (modelGma2 ℤ 5) I5 0 1)
        (ratioChar (affQuotScaleChar ℤ I5) 1)) :=
    ⟨⟨_, 0, h_ne0⟩⟩
  exact ⟨h_red_eq, h_red_ne, h_diag, h_sep, h_ne0, Module.length_pos⟩

end NonVacuityWitnesses

section SharpnessCounterexamples

/-- Conjugated upper-triangular GMA representation $a \mapsto \begin{pmatrix} a & a - 1 \\ 0 & 1
\end{pmatrix}$ of $(\mathrm{ZMod}\;3)^\times$, demonstrating necessity of `h_diag`. -/
@[expose]
def conjUnitsRepZMod3 : GmaRepHom (modelGma2 (ZMod 3) 0) (ZMod 3)ˣ :=
  upperTriRep2 0 (MonoidHom.id (ZMod 3)ˣ) (fun a => (a : ZMod 3) - 1)
    (by rw [Units.val_one, sub_self])
    (fun a b => by
      rw [MonoidHom.id_apply, Units.val_mul]
      ring)

/-- Diagonal character $a \mapsto \overline{a} \in (\mathrm{ZMod}\;3 \⧸ \bot)^\times$. -/
@[expose]
def unitsQuotCharZMod3 : (ZMod 3)ˣ →* (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))ˣ :=
  Units.map (Ideal.Quotient.mk (⊥ : Ideal (ZMod 3))).toMonoidHom

/-- **Sharpness Counterexample 1 (Necessity of `h_diag`)**: Without Peirce diagonalization at
$g_0$, `conjUnitsRepZMod3` satisfies both unit separation `h_sep` at $g_0 = -1$ and corner
generation `h_gen` with `Nontrivial (OffDiagQuot E ⊥ 0 1)`, yet `extClassHom` vanishes identically
and is NOT injective. -/
theorem extClassHom_not_injective_without_diag :
    IsUnit (((ratioChar unitsQuotCharZMod3 1 (-1 : (ZMod 3)ˣ) :
      (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))ˣ) : ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) - 1) ∧
    (Submodule.span (ZMod 3) (Set.range fun g : (ZMod 3)ˣ =>
      mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1
        ((conjUnitsRepZMod3.rho g).entry 0 1)) = ⊤) ∧
    Nontrivial (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) ∧
    (∀ φ : OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 →ₗ[ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))]
        OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1,
      extClassHom (modelGma2 (ZMod 3) 0) ⊥ (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1)
        conjUnitsRepZMod3 0 1 zero_ne_one unitsQuotCharZMod3 1
        (fun _ => rfl) (fun _ => rfl) φ = 0) ∧
    ¬ Function.Injective
      (extClassHom (modelGma2 (ZMod 3) 0) ⊥ (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1)
        conjUnitsRepZMod3 0 1 zero_ne_one unitsQuotCharZMod3 1
        (fun _ => rfl) (fun _ => rfl)) := by
  have h_sep : IsUnit (((ratioChar unitsQuotCharZMod3 1 (-1 : (ZMod 3)ˣ) :
      (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))ˣ) : ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) - 1) := by
    have hval : (((ratioChar unitsQuotCharZMod3 1 (-1 : (ZMod 3)ˣ) :
        (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))ˣ) : ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) - 1) = 1 := by
      rw [ratioChar_apply_def, MonoidHom.one_apply, inv_one, mul_one]
      change Ideal.Quotient.mk (⊥ : Ideal (ZMod 3)) ((-1 : (ZMod 3)ˣ) : ZMod 3) - 1 = 1
      rw [← map_one (Ideal.Quotient.mk (⊥ : Ideal (ZMod 3))), ← map_sub]
      have h3 : (((-1 : (ZMod 3)ˣ) : ZMod 3) - 1) = 1 := rfl
      rw [h3, map_one]
    rw [hval]
    exact isUnit_one
  have h_gen : Submodule.span (ZMod 3)
      (Set.range fun g : (ZMod 3)ˣ =>
        mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 ((conjUnitsRepZMod3.rho g).entry 0 1)) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨r₀, rfl⟩ := mkOffDiagQuot_surjective (modelGma2 (ZMod 3) 0) ⊥ 0 1 q
    have h1_mem : mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 1 ∈ Submodule.span (ZMod 3)
        (Set.range fun g : (ZMod 3)ˣ =>
          mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 ((conjUnitsRepZMod3.rho g).entry 0 1)) := by
      refine Submodule.subset_span ⟨-1, ?_⟩
      change mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 (((-1 : (ZMod 3)ˣ) : ZMod 3) - 1) =
        mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 1
      congr 1
    have hsmul := Submodule.smul_mem _ r₀ h1_mem
    rwa [← LinearMap.map_smul, smul_eq_mul, mul_one] at hsmul
  have h_nontriv := modelGma2_zmod3_offDiagQuot_nontrivial
  have h_all_zero : ∀ φ : OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 →ₗ[ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))]
      OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1,
      extClassHom (modelGma2 (ZMod 3) 0) ⊥ (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1)
        conjUnitsRepZMod3 0 1 zero_ne_one
        unitsQuotCharZMod3 1 (fun _ => rfl) (fun _ => rfl) φ = 0 := by
    intro φ
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨φ (mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 1), ?_⟩
    ext g
    change (((ratioChar unitsQuotCharZMod3 1 g : (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))ˣ) :
        ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) - 1) •
        φ (mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 1) =
      ((((1 : (ZMod 3)ˣ →* (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))ˣ) g)⁻¹ :
        (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))ˣ) : ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) •
        φ (mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 ((conjUnitsRepZMod3.rho g).entry 0 1))
    rw [MonoidHom.one_apply, inv_one, Units.val_one, one_smul]
    rw [ratioChar_apply_def, MonoidHom.one_apply, inv_one, mul_one]
    have hentry : mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1
        ((conjUnitsRepZMod3.rho g).entry 0 1) =
        (((unitsQuotCharZMod3 g : (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))ˣ) :
          ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) - 1) •
          mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 1 := by
      change mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 ((g : ZMod 3) - 1) =
        (Ideal.Quotient.mk (⊥ : Ideal (ZMod 3)) (g : ZMod 3) -
          Ideal.Quotient.mk (⊥ : Ideal (ZMod 3)) 1) •
          mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 1
      rw [← map_sub, offDiagQuot_quotient_smul_mk, smul_eq_mul, mul_one]
    rw [hentry, LinearMap.map_smul]
  refine ⟨h_sep, h_gen, h_nontriv, h_all_zero, ?_⟩
  intro hinj
  have hid_eq : (LinearMap.id :
      OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 →ₗ[ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))]
        OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) = 0 := by
    apply hinj
    rw [h_all_zero LinearMap.id, map_zero]
  have h10 : mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 1 = 0 :=
    DFunLike.congr_fun hid_eq (mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 1)
  rw [mkOffDiagQuot_eq_zero_iff,
    offDiagPathSubmodule_fin2_bot_eq_bot (modelGma2 (ZMod 3) 0) zero_ne_one,
    Submodule.mem_bot] at h10
  exact one_ne_zero h10

/-- Idempotent-split GMA representation $\langle b, a \rangle \mapsto
\begin{pmatrix} a & 10b + 6(a - 1) \\ 0 & 1 \end{pmatrix}$ of `AffGroup (ZMod 15)`, used to show
necessity of unit character separation `h_sep`. -/
@[expose]
def splitIdemRepZMod15 : GmaRepHom (modelGma2 (ZMod 15) 0) (AffGroup (ZMod 15)) :=
  upperTriRep2 0 (affScaleHom (ZMod 15))
    (fun g => 10 * g.trans + 6 * ((g.scale : ZMod 15) - 1))
    (by
      change (10 : ZMod 15) * 0 + 6 * (1 - 1) = 0
      ring)
    (fun g h => by
      change 10 * ((g.scale : ZMod 15) * h.trans + g.trans) +
          6 * (((g.scale * h.scale : (ZMod 15)ˣ) : ZMod 15) - 1) =
        (g.scale : ZMod 15) * (10 * h.trans + 6 * ((h.scale : ZMod 15) - 1)) +
          (10 * g.trans + 6 * ((g.scale : ZMod 15) - 1))
      rw [Units.val_mul]
      ring)

/-- Diagonalizing element $\langle 0, 11 \rangle \in \mathrm{AffGroup}\;(\mathrm{ZMod}\;15)$ for
Counterexample 2. -/
@[expose]
def splitIdemDiagElem : AffGroup (ZMod 15) :=
  ⟨0, ⟨11, 11, rfl, rfl⟩⟩

/-- **Sharpness Counterexample 2 (Necessity of Unit Separation `h_sep`)**: Over
$R = \mathrm{ZMod}\;15$ ($I = \bot$) at `splitIdemDiagElem`, `splitIdemRepZMod15` satisfies
`h_diag`, character distinctness $\chi_0(g_0) \ne \chi_1(g_0)$, and full corner generation `h_gen`,
while ONLY unit separation `h_sep` fails ($11 - 1 = 10$ is a zero-divisor) and `extClassHom` has
non-zero kernel. -/
theorem extClassHom_not_injective_without_sep :
    ((splitIdemRepZMod15.rho splitIdemDiagElem).entry 0 1 ∈
      (modelGma2 (ZMod 15) 0).offDiagPathSubmodule ⊥ 0 1) ∧
    (ratioChar (affQuotScaleChar (ZMod 15) ⊥) 1 splitIdemDiagElem ≠ 1) ∧
    ¬ IsUnit (((ratioChar (affQuotScaleChar (ZMod 15) ⊥) 1 splitIdemDiagElem :
      (ZMod 15 ⧸ (⊥ : Ideal (ZMod 15)))ˣ) : ZMod 15 ⧸ (⊥ : Ideal (ZMod 15))) - 1) ∧
    (Submodule.span (ZMod 15) (Set.range fun g : AffGroup (ZMod 15) =>
      mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1
        ((splitIdemRepZMod15.rho g).entry 0 1)) = ⊤) ∧
    ¬ Function.Injective
      (extClassHom (modelGma2 (ZMod 15) 0) ⊥ (OffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1)
        splitIdemRepZMod15 0 1 zero_ne_one (affQuotScaleChar (ZMod 15) ⊥) 1
        (fun _ => rfl) (fun _ => rfl)) := by
  have h_diag : (splitIdemRepZMod15.rho splitIdemDiagElem).entry 0 1 ∈
      (modelGma2 (ZMod 15) 0).offDiagPathSubmodule ⊥ 0 1 := by
    have hz : (splitIdemRepZMod15.rho splitIdemDiagElem).entry 0 1 = 0 := by
      change (10 : ZMod 15) * 0 + 6 * (11 - 1) = 0
      rfl
    rw [hz]
    exact Submodule.zero_mem _
  have hdiff_val : (((ratioChar (affQuotScaleChar (ZMod 15) ⊥) 1 splitIdemDiagElem :
      (ZMod 15 ⧸ (⊥ : Ideal (ZMod 15)))ˣ) : ZMod 15 ⧸ (⊥ : Ideal (ZMod 15))) - 1) =
      Ideal.Quotient.mk (⊥ : Ideal (ZMod 15)) (10 : ZMod 15) := by
    rw [ratioChar_apply_def, MonoidHom.one_apply, inv_one, mul_one, affQuotScaleChar_val]
    change Ideal.Quotient.mk (⊥ : Ideal (ZMod 15)) (11 : ZMod 15) - 1 =
      Ideal.Quotient.mk (⊥ : Ideal (ZMod 15)) (10 : ZMod 15)
    rw [← map_one (Ideal.Quotient.mk (⊥ : Ideal (ZMod 15))), ← map_sub]
    congr 1
  have h_ne_one : ratioChar (affQuotScaleChar (ZMod 15) ⊥) 1 splitIdemDiagElem ≠ 1 := by
    intro heq
    have hsub0 : (((ratioChar (affQuotScaleChar (ZMod 15) ⊥) 1 splitIdemDiagElem :
        (ZMod 15 ⧸ (⊥ : Ideal (ZMod 15)))ˣ) : ZMod 15 ⧸ (⊥ : Ideal (ZMod 15))) - 1) = 0 := by
      rw [heq, Units.val_one, sub_self]
    rw [hdiff_val, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_bot] at hsub0
    exact absurd (show (10 : ℕ) = 0 from congrArg ZMod.val hsub0) (by omega)
  have h_not_sep : ¬ IsUnit (((ratioChar (affQuotScaleChar (ZMod 15) ⊥) 1 splitIdemDiagElem :
      (ZMod 15 ⧸ (⊥ : Ideal (ZMod 15)))ˣ) : ZMod 15 ⧸ (⊥ : Ideal (ZMod 15))) - 1) := by
    rw [hdiff_val]
    rintro ⟨u, hu⟩
    have h30 : Ideal.Quotient.mk (⊥ : Ideal (ZMod 15)) (3 : ZMod 15) *
        (u : ZMod 15 ⧸ (⊥ : Ideal (ZMod 15))) = 0 := by
      rw [hu, ← map_mul]
      have hz : (3 : ZMod 15) * 10 = 0 := rfl
      rw [hz, map_zero]
    have h3 : Ideal.Quotient.mk (⊥ : Ideal (ZMod 15)) (3 : ZMod 15) = 0 := by
      calc
        Ideal.Quotient.mk (⊥ : Ideal (ZMod 15)) (3 : ZMod 15) =
            (Ideal.Quotient.mk (⊥ : Ideal (ZMod 15)) (3 : ZMod 15) *
              (u : ZMod 15 ⧸ (⊥ : Ideal (ZMod 15)))) *
              ((u⁻¹ : (ZMod 15 ⧸ (⊥ : Ideal (ZMod 15)))ˣ) : ZMod 15 ⧸ (⊥ : Ideal (ZMod 15))) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
        _ = 0 := by
          rw [h30, zero_mul]
    rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_bot] at h3
    exact absurd (show (3 : ℕ) = 0 from congrArg ZMod.val h3) (by omega)
  have h_gen : Submodule.span (ZMod 15) (Set.range fun g : AffGroup (ZMod 15) =>
      mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1
        ((splitIdemRepZMod15.rho g).entry 0 1)) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨r₀, rfl⟩ := mkOffDiagQuot_surjective (modelGma2 (ZMod 15) 0) ⊥ 0 1 q
    let ga : AffGroup (ZMod 15) := ⟨1, 1⟩
    let gb : AffGroup (ZMod 15) := ⟨0, ⟨2, 8, rfl, rfl⟩⟩
    have h10_mem : mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1 10 ∈ Submodule.span (ZMod 15)
        (Set.range fun g : AffGroup (ZMod 15) =>
          mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1
            ((splitIdemRepZMod15.rho g).entry 0 1)) := by
      refine Submodule.subset_span ⟨ga, ?_⟩
      change mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1 ((10 : ZMod 15) * 1 + 6 * (1 - 1)) =
        mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1 10
      congr 1
    have h6_mem : mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1 6 ∈ Submodule.span (ZMod 15)
        (Set.range fun g : AffGroup (ZMod 15) =>
          mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1
            ((splitIdemRepZMod15.rho g).entry 0 1)) := by
      refine Submodule.subset_span ⟨gb, ?_⟩
      change mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1 ((10 : ZMod 15) * 0 + 6 * (2 - 1)) =
        mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1 6
      congr 1
    have h1_mem : mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1 1 ∈ Submodule.span (ZMod 15)
        (Set.range fun g : AffGroup (ZMod 15) =>
          mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1
            ((splitIdemRepZMod15.rho g).entry 0 1)) := by
      have hsum := Submodule.add_mem _ h10_mem h6_mem
      rw [← map_add] at hsum
      have h16 : (10 : ZMod 15) + 6 = 1 := rfl
      rwa [h16] at hsum
    have hsmul := Submodule.smul_mem _ r₀ h1_mem
    rwa [← LinearMap.map_smul, smul_eq_mul, mul_one] at hsmul
  refine ⟨h_diag, h_ne_one, h_not_sep, h_gen, ?_⟩
  intro hinj
  let φ6 : OffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1 →ₗ[ZMod 15 ⧸ (⊥ : Ideal (ZMod 15))]
      OffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1 :=
    (Ideal.Quotient.mk (⊥ : Ideal (ZMod 15)) (6 : ZMod 15)) • LinearMap.id
  have hφ6_c0 : extClassHom (modelGma2 (ZMod 15) 0) ⊥
      (OffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1) splitIdemRepZMod15 0 1 zero_ne_one
      (affQuotScaleChar (ZMod 15) ⊥) 1 (fun _ => rfl) (fun _ => rfl) φ6 = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1 6, ?_⟩
    ext g
    change (((ratioChar (affQuotScaleChar (ZMod 15) ⊥) 1 g :
        (ZMod 15 ⧸ (⊥ : Ideal (ZMod 15)))ˣ) : ZMod 15 ⧸ (⊥ : Ideal (ZMod 15))) - 1) •
        mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1 6 =
      ((((1 : AffGroup (ZMod 15) →* (ZMod 15 ⧸ (⊥ : Ideal (ZMod 15)))ˣ) g)⁻¹ :
        (ZMod 15 ⧸ (⊥ : Ideal (ZMod 15)))ˣ) : ZMod 15 ⧸ (⊥ : Ideal (ZMod 15))) •
        φ6 (mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1
          ((splitIdemRepZMod15.rho g).entry 0 1))
    rw [MonoidHom.one_apply, inv_one, Units.val_one, one_smul,
      ratioChar_apply_def, MonoidHom.one_apply, inv_one, mul_one]
    change (Ideal.Quotient.mk (⊥ : Ideal (ZMod 15)) (g.scale : ZMod 15) -
        Ideal.Quotient.mk (⊥ : Ideal (ZMod 15)) 1) •
        mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1 6 =
      (Ideal.Quotient.mk (⊥ : Ideal (ZMod 15)) (6 : ZMod 15)) •
        mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1 (10 * g.trans + 6 * ((g.scale : ZMod 15) - 1))
    rw [← map_sub, offDiagQuot_quotient_smul_mk, offDiagQuot_quotient_smul_mk]
    congr 1
    have h60 : (6 : ZMod 15) * 10 = 0 := rfl
    have h36 : (6 : ZMod 15) * 6 = 6 := rfl
    calc
      ((g.scale : ZMod 15) - 1) • (6 : ZMod 15) = 6 * ((g.scale : ZMod 15) - 1) := by
        rw [smul_eq_mul, mul_comm]
      _ = (6 * 10) * g.trans + (6 * 6) * ((g.scale : ZMod 15) - 1) := by
        rw [h60, h36, zero_mul, zero_add]
      _ = (6 : ZMod 15) • (10 * g.trans + 6 * ((g.scale : ZMod 15) - 1)) := by
        rw [smul_eq_mul]
        ring
  have hφ6_eq0 : φ6 = 0 := by
    apply hinj
    rw [hφ6_c0, map_zero]
  have h6_eq0 : φ6 (mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1 1) = 0 :=
    DFunLike.congr_fun hφ6_eq0 _
  change mkOffDiagQuot (modelGma2 (ZMod 15) 0) ⊥ 0 1 ((6 : ZMod 15) • (1 : ZMod 15)) = 0 at h6_eq0
  rw [smul_eq_mul, mul_one, mkOffDiagQuot_eq_zero_iff,
    offDiagPathSubmodule_fin2_bot_eq_bot (modelGma2 (ZMod 15) 0) zero_ne_one,
    Submodule.mem_bot] at h6_eq0
  exact absurd (show (6 : ℕ) = 0 from congrArg ZMod.val h6_eq0) (by omega)

/-- Purely diagonal GMA representation $a \mapsto \begin{pmatrix} a & 0 \\ 0 & 1 \end{pmatrix}$
of $(\mathrm{ZMod}\;3)^\times$, used to show necessity of `h_gen`. -/
@[expose]
def diagUnitsRepZMod3 : GmaRepHom (modelGma2 (ZMod 3) 0) (ZMod 3)ˣ :=
  upperTriRep2 0 (MonoidHom.id (ZMod 3)ˣ) (fun _ => 0) rfl (fun _ _ => by ring)

/-- **Sharpness Counterexample 3 (Necessity of Corner Generation `h_gen`)**: For
`diagUnitsRepZMod3`, both `h_diag` and `h_sep` hold at $g_0 = -1$ and `OffDiagQuot E ⊥ 0 1` is
nontrivial, while ONLY `h_gen` fails and `extClassHom` is NOT injective. -/
theorem extClassHom_not_injective_without_gen :
    ((diagUnitsRepZMod3.rho (-1 : (ZMod 3)ˣ)).entry 0 1 ∈
      (modelGma2 (ZMod 3) 0).offDiagPathSubmodule ⊥ 0 1) ∧
    IsUnit (((ratioChar unitsQuotCharZMod3 1 (-1 : (ZMod 3)ˣ) :
      (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))ˣ) : ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) - 1) ∧
    Nontrivial (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) ∧
    ¬ Function.Injective
      (extClassHom (modelGma2 (ZMod 3) 0) ⊥ (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1)
        diagUnitsRepZMod3 0 1 zero_ne_one unitsQuotCharZMod3 1
        (fun _ => rfl) (fun _ => rfl)) := by
  have h_diag : (diagUnitsRepZMod3.rho (-1 : (ZMod 3)ˣ)).entry 0 1 ∈
      (modelGma2 (ZMod 3) 0).offDiagPathSubmodule ⊥ 0 1 :=
    Submodule.zero_mem _
  obtain ⟨h_sep, _, h_nontriv, _, _⟩ := extClassHom_not_injective_without_diag
  refine ⟨h_diag, h_sep, h_nontriv, ?_⟩
  intro hinj
  have hid0 : extClassHom (modelGma2 (ZMod 3) 0) ⊥
      (OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) diagUnitsRepZMod3 0 1 zero_ne_one
      unitsQuotCharZMod3 1 (fun _ => rfl) (fun _ => rfl) LinearMap.id = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨0, ?_⟩
    ext g
    rw [map_zero]
    change (0 : OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) =
      (((1 : (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))ˣ)⁻¹ :
        (ZMod 3 ⧸ (⊥ : Ideal (ZMod 3)))ˣ) : ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))) •
        LinearMap.id (mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 0)
    rw [map_zero, map_zero, smul_zero]
  have hid_eq : (LinearMap.id :
      OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 →ₗ[ZMod 3 ⧸ (⊥ : Ideal (ZMod 3))]
        OffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1) = 0 := by
    apply hinj
    rw [hid0, map_zero]
  have h10 : mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 1 = 0 :=
    DFunLike.congr_fun hid_eq (mkOffDiagQuot (modelGma2 (ZMod 3) 0) ⊥ 0 1 1)
  rw [mkOffDiagQuot_eq_zero_iff,
    offDiagPathSubmodule_fin2_bot_eq_bot (modelGma2 (ZMod 3) 0) zero_ne_one,
    Submodule.mem_bot] at h10
  exact one_ne_zero h10

end SharpnessCounterexamples

end PaperLib.NumberTheory.Automorphic.CongruenceIdeal
