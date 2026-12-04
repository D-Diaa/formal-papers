/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticAdequateBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticAdequateSelmer
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.ShapiroGaloisSeed
public import PaperLib.NumberTheory.GaloisRepresentations.DisconnectedPolarizedGroup

import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Symplectic Ramakrishna and Khare--Wintenberger Characteristic-Zero Adequate Lifting

This headline module integrates `SymplecticAdequateBase` and `SymplecticAdequateSelmer` to
formalize the canonical textbook Ramakrishna and Khare--Wintenberger unobstructed
characteristic-$0$ lifting of a symplectic mod-$\ell$ representation
$\bar{\rho} \colon G \to \mathrm{GSp}_4(\mathbb{F}_\ell)$ with fixed similitude, regular
Hodge--Tate weights $(0, 1, 2m + 1, 2m + 2)$ ($m \ge 1$), Steinberg/smooth-ordinary auxiliary
places, and adequate residual image, under strictly standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `sympLiftDiscrepancy`, `IsSympSqZeroUnobstructed`: the $\mathfrak{sp}_4$-valued square-zero
  lifting obstruction $2$-cocycle $c(g, h) = s(gh)(s(g) s(h))^{-1} - I_4$ and coboundary
  vanishing condition $[c] = 0 \in H^2(G, I \cdot \mathfrak{sp}_4)$.
* `zmodPowStepKernel`: the square-zero kernel ideal of $\mathbb{Z}/\ell^{n+1}\mathbb{Z}
  \twoheadrightarrow \mathbb{Z}/\ell^n\mathbb{Z}$ ($n \ge 1$).
* `padicSymplecticLiftOfTower`: projective-limit assembly of a compatible sequence
  $\rho_n \colon G \to \mathrm{GSp}_4(\mathbb{Z}/\ell^{n+1}\mathbb{Z})$ with fixed similitude
  into a characteristic-$0$ homomorphism $\rho \colon G \to \mathrm{GSp}_4(\mathbb{Z}_\ell)$.
* `klingenSeedDiagRep`: diagonal upper-symplectic Borel matrix realization of a $4$-character
  Klingen symplectic Galois seed `ShapiroGaloisSeed.SymplecticKlingenSeed`.

## Main results

* `sympLiftDiscrepancy_mem_and_cocycle`, `exists_symplectic_hom_lift_of_sqZero`,
  `exists_symplectic_hom_lift_zmodPow_step`: exact $\mathfrak{sp}_4$-valued $2$-cocycle law and
  fixed-similitude group-homomorphism lifting across arbitrary square-zero extensions and across
  $\mathbb{Z}/\ell^{n+1}\mathbb{Z} \twoheadrightarrow \mathbb{Z}/\ell^n\mathbb{Z}$ ($n \ge 1$).
* `padicSymplecticLiftOfTower_spec`, `exists_padic_symplectic_lift_of_unobstructed`,
  `sp4Map_toZMod_surjective`: $\mathbb{Z}_\ell$-lifting from unobstructed towers and surjectivity
  of $\mathrm{Sp}_4(\mathbb{Z}_\ell) \twoheadrightarrow \mathrm{Sp}_4(\mathbb{F}_\ell)$.
* `klingenSeedDiagRep_spec`: Borel membership, exact similitude
  $\chi_{\mathrm{cyc}}^{-(2m+2)} \psi_{\mathrm{CM}}$, and matching of complex conjugation with
  `antiDiagOddConj`.
* `symplectic_ramakrishna_khare_wintenberger_lift`: main unified Ramakrishna /
  Khare--Wintenberger characteristic-$0$ adequate lifting theorem into
  $\mathrm{GSp}_4(\mathbb{Z}_\ell)$ and any $\mathbb{Z}_\ell$-algebra $\mathcal{O}$, with
  `SymplecticPseudoRep4`, regular crystalline weights, Steinberg auxiliary places, Euler balance
  $4 - 4 = 0$, and dual Selmer annihilation.
* `ground_symplecticAdequateLift_ell11_m2`, `symplecticAdequateLift_sharpness_counterexamples`:
  closed $0$-hypothesis ground realization at $\ell = 11$, $m = 2$, Siegel weight $(6, 3)$ and
  six sharpness counterexamples.

## References

* R. Ramakrishna, *Lifting Galois representations*, Invent. Math. **138** (1999), 537--562.
* R. Ramakrishna, *Deforming Galois representations and the conjectures of Serre and
  Fontaine--Mazur*, Ann. of Math. (2) **156** (2002), 115--154.
* C. Khare and J.-P. Wintenberger, *On Serre's conjecture for 2-dimensional mod $p$
  representations of $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$*, Ann. of Math. (2) **169**
  (2009), 229--253.
* J. Thorne, *On the adequacy of Galois representations and applications to potential modularity*,
  J. Inst. Math. Jussieu **11** (2012), 855--920.
* S. Patrikis, *Deformations of Galois representations and exceptional monodromy*, Invent. Math.
  **205** (2016), 269--336.
* A. Genestier and J. Tilouine, *Systèmes de Taylor--Wiles pour $\mathrm{GSp}_4$*, Astérisque
  **302** (2005), 177--290.
-/

public section

noncomputable section

open Matrix
open NumberTheory.Automorphic.CrysSpinWeight4
open NumberTheory.GaloisDeformation.BorelQuotientGsp4
  hiding sp4LieSubmodule finrank_sp4LieSubmodule borelGsp4Submodule borelSp4Submodule
open NumberTheory.GaloisDeformation.OddSymplecticBal
  hiding trace_eq_zero_of_mem_sp4
open NumberTheory.GaloisDeformation.SmoothCrystLocal
open NumberTheory.GaloisDeformation.SorensenRaiseGp4
open NumberTheory.GaloisDeformation.SymplecticDefRing
  hiding sp4CoordEquiv trace_eq_zero_of_mem_sp4 borelSp4Submodule borelGsp4Submodule
open NumberTheory.GaloisDeformation.ThorneDualVanish
open NumberTheory.GaloisRepresentations.ThorneAdequateAvoid
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SymplecticSpinorCharpoly
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SiegelBorelContraction
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.ShapiroGaloisSeed
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.EichlerShimuraQuartic
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticAdequateBase
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticAdequateSelmer
open scoped BigOperators Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticAdequateLift

/-! ### 1. Stepwise Square-Zero Symplectic Obstruction Cocycle and Homomorphism Lifting -/

section SquareZeroCocycleLift

private theorem ideal_mul_eq_zero_of_sq_bot {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ^ 2 = ⊥) {a b : R} (ha : a ∈ I) (hb : b ∈ I) : a * b = 0 := by
  have hmem : a * b ∈ I ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul ha hb
  rwa [hI, Ideal.mem_bot] at hmem

private theorem mat_mul_eq_zero_of_ideal_sq_bot {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ^ 2 = ⊥) {A B : Matrix (Fin 4) (Fin 4) R}
    (hA : ∀ i j, A i j ∈ I) (hB : ∀ i j, B i j ∈ I) : A * B = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun k _ ↦ ideal_mul_eq_zero_of_sq_bot hI (hA i k) (hB k j)

private theorem mat_mul_mem_ideal_left {R : Type*} [CommRing R] {I : Ideal R}
    {A B : Matrix (Fin 4) (Fin 4) R} (hA : ∀ i j, A i j ∈ I) :
    ∀ i j, (A * B) i j ∈ I := fun i j ↦ by
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem I fun k _ ↦ Ideal.mul_mem_right (B k j) I (hA i k)

private theorem mat_mul_mem_ideal_right {R : Type*} [CommRing R] {I : Ideal R}
    {A B : Matrix (Fin 4) (Fin 4) R} (hB : ∀ i j, B i j ∈ I) :
    ∀ i j, (A * B) i j ∈ I := fun i j ↦ by
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem I fun k _ ↦ Ideal.mul_mem_left I (A i k) (hB k j)

/-- Square-zero lifting discrepancy $c(g, h) = s(g h) (s(g) s(h))^{-1} - I_4 \in M_4(R)$
measuring the failure of a set-theoretic lift $s \colon G \to \mathrm{GSp}_4(R)$ to be a group
homomorphism. -/
@[expose]
def sympLiftDiscrepancy {G R : Type*} [Group G] [CommRing R]
    (s : G → gsp4Subgroup R) (g h : G) : Matrix (Fin 4) (Fin 4) R :=
  (s (g * h)).1.1 * (((s g * s h).1)⁻¹).1 - 1

/-- Every genuine homomorphism into `gsp4Subgroup R` has zero lifting discrepancy. -/
@[simp]
theorem sympLiftDiscrepancy_hom {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* gsp4Subgroup R) (g h : G) :
    sympLiftDiscrepancy ρ g h = 0 := by
  rw [sympLiftDiscrepancy, map_mul]
  have h1 : (ρ g * ρ h).1.1 * (((ρ g * ρ h).1)⁻¹).1 = 1 :=
    congrArg Units.val (mul_inv_cancel (ρ g * ρ h).1)
  rw [h1, sub_self]

/-- Vanishing of the square-zero obstruction class $[c] = 0 \in H^2(G, I \cdot \mathfrak{sp}_4(R))$:
there exists a $1$-cochain $b \colon G \to I \cdot \mathfrak{sp}_4(R)$ whose coboundary equals
`sympLiftDiscrepancy s`. -/
@[expose]
def IsSympSqZeroUnobstructed {G R : Type*} [Group G] [CommRing R]
    (I : Ideal R) (s : G → gsp4Subgroup R) : Prop :=
  ∃ b : G → Matrix (Fin 4) (Fin 4) R,
    (∀ g, (∀ i j, b g i j ∈ I) ∧ b g ∈ sp4LieSubmodule R) ∧
    ∀ g h : G, sympLiftDiscrepancy s g h = b g + (s g).1.1 * b h * ((s g).1⁻¹).1 - b (g * h)

/-- **Square-Zero Symplectic $2$-Cocycle Theorem**: for any square-zero ideal $I \le R$
($I^2 = \bot$), any homomorphism $\bar{\rho} \colon G \to \mathrm{GSp}_4(R / I)$, any similitude
homomorphism $\nu \colon G \to R^\times$, and any lift $s \colon G \to \mathrm{GSp}_4(R)$ of
$\bar{\rho}$ with exact similitude $\nu$:
1. every entry of `sympLiftDiscrepancy s g h` lies in $I$;
2. `sympLiftDiscrepancy s g h ∈ sp4LieSubmodule R`;
3. `sympLiftDiscrepancy s` satisfies the $2$-cocycle identity
   $c(gh, k) + c(g, h) = c(g, hk) + \mathrm{Ad}(s(g))(c(h, k))$. -/
theorem sympLiftDiscrepancy_mem_and_cocycle {G R : Type*} [Group G] [CommRing R]
    {I : Ideal R} (hI : I ^ 2 = ⊥)
    (ρbar : G →* gsp4Subgroup (R ⧸ I)) (ν : G →* Rˣ)
    (s : G → gsp4Subgroup R)
    (hred : ∀ g, gsp4Map (Ideal.Quotient.mk I) (s g) = ρbar g)
    (hsim : ∀ g, gsp4SimilitudeHom R (s g) = ν g) :
    (∀ g h i j, sympLiftDiscrepancy s g h i j ∈ I) ∧
      (∀ g h, sympLiftDiscrepancy s g h ∈ sp4LieSubmodule R) ∧
      (∀ g h k, sympLiftDiscrepancy s (g * h) k + sympLiftDiscrepancy s g h =
        sympLiftDiscrepancy s g (h * k) +
          (s g).1.1 * sympLiftDiscrepancy s h k * ((s g).1⁻¹).1) := by
  have hmemI : ∀ g h i j, sympLiftDiscrepancy s g h i j ∈ I := by
    intro g h i j
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hmap : (sympLiftDiscrepancy s g h).map (Ideal.Quotient.mk I) = 0 := by
      have hu : gsp4Map (Ideal.Quotient.mk I) (s (g * h) * (s g * s h)⁻¹) = 1 := by
        rw [map_mul, map_inv, map_mul, hred, hred, hred, map_mul, mul_inv_cancel]
      have hmat : ((s (g * h)).1.1 * (((s g * s h).1)⁻¹).1).map (Ideal.Quotient.mk I) = 1 := by
        simpa only [gsp4Map_val_mat, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv,
          Subgroup.coe_one, Units.val_one] using
          congrArg (fun x : gsp4Subgroup (R ⧸ I) ↦ x.1.1) hu
      ext a b
      rw [sympLiftDiscrepancy, Matrix.map_apply, Matrix.sub_apply, map_sub]
      have hab := congrFun (congrFun hmat a) b
      rw [Matrix.map_apply] at hab
      rw [hab, show (Ideal.Quotient.mk I) ((1 : Matrix (Fin 4) (Fin 4) R) a b) =
        (1 : Matrix (Fin 4) (Fin 4) (R ⧸ I)) a b by
          by_cases h : a = b <;> simp [Matrix.one_apply, h], sub_self]
      rfl
    exact congrFun (congrFun hmap i) j
  have hlie : ∀ g h, sympLiftDiscrepancy s g h ∈ sp4LieSubmodule R := by
    intro g h
    let u : gsp4Subgroup R := s (g * h) * (s g * s h)⁻¹
    have husim : gsp4SimilitudeHom R u = 1 := by
      dsimp only [u]
      rw [map_mul, map_inv, map_mul, hsim, hsim, hsim, map_mul, mul_inv_cancel]
    have hJ : u.1.1ᵀ * symplecticJ4 R * u.1.1 = symplecticJ4 R := by
      have h := isSymplecticSimilitude4_gsp4Subgroup u
      rw [husim, Units.val_one] at h
      change u.1.1ᵀ * symplecticJ4 R * u.1.1 = (1 : R) • symplecticJ4 R at h
      rwa [one_smul] at h
    let c := sympLiftDiscrepancy s g h
    have hu_eq : u.1.1 = 1 + c := by
      change (s (g * h)).1.1 * (((s g * s h).1)⁻¹).1 =
        1 + ((s (g * h)).1.1 * (((s g * s h).1)⁻¹).1 - 1)
      abel
    have hquad : cᵀ * symplecticJ4 R * c = 0 :=
      mat_mul_eq_zero_of_ideal_sq_bot hI
        (mat_mul_mem_ideal_left (fun i j ↦ hmemI g h j i)) (hmemI g h)
    rw [hu_eq, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hquad, add_zero] at hJ
    change cᵀ * symplecticJ4 R + symplecticJ4 R * c = 0
    have hcalc : symplecticJ4 R + (cᵀ * symplecticJ4 R + symplecticJ4 R * c) =
        symplecticJ4 R := by
      calc
        symplecticJ4 R + (cᵀ * symplecticJ4 R + symplecticJ4 R * c)
            = symplecticJ4 R + cᵀ * symplecticJ4 R + symplecticJ4 R * c := by abel
        _ = symplecticJ4 R := hJ
    exact add_left_cancel (hcalc.trans (add_zero _).symm)
  refine ⟨hmemI, hlie, fun g h k ↦ ?_⟩
  have hmul : ∀ a b : G,
      (s (a * b)).1.1 = (1 + sympLiftDiscrepancy s a b) * ((s a).1.1 * (s b).1.1) := fun a b ↦ by
    have hinv : (((s a * s b).1)⁻¹).1 * ((s a).1.1 * (s b).1.1) = 1 :=
      congrArg Units.val (inv_mul_cancel (s a * s b).1)
    rw [sympLiftDiscrepancy, add_sub_cancel, Matrix.mul_assoc, hinv, Matrix.mul_one]
  have h1 : (s (g * h * k)).1.1 =
      (1 + (sympLiftDiscrepancy s (g * h) k + sympLiftDiscrepancy s g h)) *
        ((s g).1.1 * (s h).1.1 * (s k).1.1) := by
    rw [hmul (g * h) k, hmul g h]
    have hcc : sympLiftDiscrepancy s (g * h) k * sympLiftDiscrepancy s g h = 0 :=
      mat_mul_eq_zero_of_ideal_sq_bot hI (hmemI (g * h) k) (hmemI g h)
    calc
      (1 + sympLiftDiscrepancy s (g * h) k) *
          (((1 + sympLiftDiscrepancy s g h) * ((s g).1.1 * (s h).1.1)) * (s k).1.1)
          = ((1 + sympLiftDiscrepancy s (g * h) k) * (1 + sympLiftDiscrepancy s g h)) *
              ((s g).1.1 * (s h).1.1 * (s k).1.1) := by simp only [Matrix.mul_assoc]
      _ = (1 + (sympLiftDiscrepancy s (g * h) k + sympLiftDiscrepancy s g h)) *
            ((s g).1.1 * (s h).1.1 * (s k).1.1) := by
            congr 1
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hcc, add_zero]
            abel
  have h2 : (s (g * (h * k))).1.1 =
      (1 + (sympLiftDiscrepancy s g (h * k) +
          (s g).1.1 * sympLiftDiscrepancy s h k * ((s g).1⁻¹).1)) *
        ((s g).1.1 * (s h).1.1 * (s k).1.1) := by
    rw [hmul g (h * k), hmul h k]
    have hgi : ((s g).1⁻¹).1 * (s g).1.1 = 1 := congrArg Units.val (inv_mul_cancel (s g).1)
    have hcomm : (s g).1.1 * (1 + sympLiftDiscrepancy s h k) =
        (1 + (s g).1.1 * sympLiftDiscrepancy s h k * ((s g).1⁻¹).1) * (s g).1.1 := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_assoc, hgi, Matrix.mul_one]
    have hcc : sympLiftDiscrepancy s g (h * k) *
        ((s g).1.1 * sympLiftDiscrepancy s h k * ((s g).1⁻¹).1) = 0 :=
      mat_mul_eq_zero_of_ideal_sq_bot hI (hmemI g (h * k))
        (mat_mul_mem_ideal_left (mat_mul_mem_ideal_right (hmemI h k)))
    calc
      (1 + sympLiftDiscrepancy s g (h * k)) *
          ((s g).1.1 * ((1 + sympLiftDiscrepancy s h k) * ((s h).1.1 * (s k).1.1)))
          = ((1 + sympLiftDiscrepancy s g (h * k)) *
              (1 + (s g).1.1 * sympLiftDiscrepancy s h k * ((s g).1⁻¹).1)) *
              ((s g).1.1 * (s h).1.1 * (s k).1.1) := by
            rw [← Matrix.mul_assoc (s g).1.1, hcomm]
            simp only [Matrix.mul_assoc]
      _ = (1 + (sympLiftDiscrepancy s g (h * k) +
            (s g).1.1 * sympLiftDiscrepancy s h k * ((s g).1⁻¹).1)) *
            ((s g).1.1 * (s h).1.1 * (s k).1.1) := by
            congr 1
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hcc, add_zero]
            abel
  rw [mul_assoc] at h1
  have heq := h1.symm.trans h2
  let M : Matrix.GeneralLinearGroup (Fin 4) R := (s g).1 * (s h).1 * (s k).1
  have hMinv : ((s g).1.1 * (s h).1.1 * (s k).1.1) * (M⁻¹).1 = 1 :=
    congrArg Units.val (mul_inv_cancel M)
  have hcancel := congrArg (fun A ↦ A * (M⁻¹).1) heq
  rw [Matrix.mul_assoc, hMinv, Matrix.mul_one, Matrix.mul_assoc, hMinv, Matrix.mul_one] at hcancel
  exact add_left_cancel hcancel

/-- **Unobstructed Square-Zero Symplectic Homomorphism Lifting**: for any square-zero ideal
$I \le R$ ($I^2 = \bot$), any homomorphism $\bar{\rho} \colon G \to \mathrm{GSp}_4(R / I)$, and
any similitude lift $\nu \colon G \to R^\times$ of $\nu \circ \bar{\rho}$, if every
fixed-similitude set-theoretic lift $s \colon G \to \mathrm{GSp}_4(R)$ has vanishing $2$-cocycle
obstruction (`IsSympSqZeroUnobstructed I s`), then there exists a genuine group homomorphism
$\rho \colon G \to^* \mathrm{GSp}_4(R)$ lifting $\bar{\rho}$ modulo $I$ with exact similitude
$\nu \circ \rho = \nu$. -/
theorem exists_symplectic_hom_lift_of_sqZero {G R : Type*} [Group G] [CommRing R]
    {I : Ideal R} (hI : I ^ 2 = ⊥)
    (ρbar : G →* gsp4Subgroup (R ⧸ I)) (ν : G →* Rˣ)
    (hν : ∀ g, Units.map (Ideal.Quotient.mk I).toMonoidHom (ν g) =
      gsp4SimilitudeHom (R ⧸ I) (ρbar g))
    (hunob : ∀ s : G → gsp4Subgroup R,
      (∀ g, gsp4Map (Ideal.Quotient.mk I) (s g) = ρbar g) →
      (∀ g, gsp4SimilitudeHom R (s g) = ν g) →
      IsSympSqZeroUnobstructed I s) :
    ∃ ρ : G →* gsp4Subgroup R,
      (gsp4Map (Ideal.Quotient.mk I)).comp ρ = ρbar ∧
      (gsp4SimilitudeHom R).comp ρ = ν := by
  have hex_s : ∀ g : G, ∃ x : gsp4Subgroup R,
      gsp4Map (Ideal.Quotient.mk I) x = ρbar g ∧ gsp4SimilitudeHom R x = ν g :=
    fun g ↦ exists_gsp4_lift_with_similitude_of_sq_eq_bot I hI (ρbar g) (ν g) (hν g)
  choose s hs_red hs_sim using hex_s
  obtain ⟨b, hb_mem, hb_cob⟩ := hunob s hs_red hs_sim
  have hsp_u : ∀ g : G, ∃ u : sp4Subgroup R, u.1.1 = 1 + b g := by
    intro g
    have hsq : b g * b g = 0 :=
      mat_mul_eq_zero_of_ideal_sq_bot hI (hb_mem g).1 (hb_mem g).1
    have hquad : (b g)ᵀ * symplecticJ4 R * b g = 0 :=
      mat_mul_eq_zero_of_ideal_sq_bot hI
        (mat_mul_mem_ideal_left (fun i j ↦ (hb_mem g).1 j i)) (hb_mem g).1
    let ug : Matrix.GeneralLinearGroup (Fin 4) R :=
      { val := 1 + b g
        inv := 1 - b g
        val_inv := by simp [add_mul, mul_sub, hsq]
        inv_val := by simp [sub_mul, mul_add, hsq] }
    refine ⟨⟨ug, ?_⟩, rfl⟩
    rw [mem_sp4Subgroup_iff]
    change (1 + b g)ᵀ * symplecticJ4 R * (1 + b g) = (1 : R) • symplecticJ4 R
    have hX : (b g)ᵀ * symplecticJ4 R + symplecticJ4 R * b g = 0 := (hb_mem g).2
    rw [one_smul, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hquad, add_zero]
    calc
      symplecticJ4 R + (b g)ᵀ * symplecticJ4 R + symplecticJ4 R * b g
          = symplecticJ4 R + ((b g)ᵀ * symplecticJ4 R + symplecticJ4 R * b g) := by abel
      _ = symplecticJ4 R := by rw [hX, add_zero]
  choose u hu using hsp_u
  let f : G → gsp4Subgroup R := fun g ↦ sp4ToGsp4 R (u g) * s g
  have hfmul : ∀ g h : G, f (g * h) = f g * f h := by
    intro g h
    apply Subtype.ext
    apply Units.ext
    change (u (g * h)).1.1 * (s (g * h)).1.1 = ((u g).1.1 * (s g).1.1) * ((u h).1.1 * (s h).1.1)
    rw [hu (g * h), hu g, hu h]
    have hcI := (sympLiftDiscrepancy_mem_and_cocycle hI ρbar ν s hs_red hs_sim).1 g h
    have hmul_s : (s (g * h)).1.1 =
        (1 + sympLiftDiscrepancy s g h) * ((s g).1.1 * (s h).1.1) := by
      have hinv : (((s g * s h).1)⁻¹).1 * ((s g).1.1 * (s h).1.1) = 1 :=
        congrArg Units.val (inv_mul_cancel (s g * s h).1)
      rw [sympLiftDiscrepancy, add_sub_cancel, Matrix.mul_assoc, hinv, Matrix.mul_one]
    have hgi : ((s g).1⁻¹).1 * (s g).1.1 = 1 := congrArg Units.val (inv_mul_cancel (s g).1)
    have hcomm : (s g).1.1 * (1 + b h) =
        (1 + (s g).1.1 * b h * ((s g).1⁻¹).1) * (s g).1.1 := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_assoc, hgi, Matrix.mul_one]
    have hbc : b (g * h) * sympLiftDiscrepancy s g h = 0 :=
      mat_mul_eq_zero_of_ideal_sq_bot hI (hb_mem (g * h)).1 hcI
    have hbb : b g * ((s g).1.1 * b h * ((s g).1⁻¹).1) = 0 :=
      mat_mul_eq_zero_of_ideal_sq_bot hI (hb_mem g).1
        (mat_mul_mem_ideal_left (mat_mul_mem_ideal_right (hb_mem h).1))
    rw [hmul_s]
    calc
      (1 + b (g * h)) * ((1 + sympLiftDiscrepancy s g h) * ((s g).1.1 * (s h).1.1))
          = ((1 + b (g * h)) * (1 + sympLiftDiscrepancy s g h)) * ((s g).1.1 * (s h).1.1) := by
            rw [Matrix.mul_assoc]
      _ = ((1 + b g) * (1 + (s g).1.1 * b h * ((s g).1⁻¹).1)) * ((s g).1.1 * (s h).1.1) := by
            congr 1
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hbc, add_zero,
              Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hbb, add_zero,
              hb_cob g h]
            abel
      _ = ((1 + b g) * (s g).1.1) * ((1 + b h) * (s h).1.1) := by
            rw [Matrix.mul_assoc (1 + b g), ← Matrix.mul_assoc _ (s g).1.1, ← hcomm]
            simp only [Matrix.mul_assoc]
  have hf1 : f 1 = 1 := by
    have h := hfmul 1 1
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one (f 1)).symm)
  let ρ : G →* gsp4Subgroup R := { toFun := f, map_one' := hf1, map_mul' := hfmul }
  refine ⟨ρ, MonoidHom.ext fun g ↦ ?_, MonoidHom.ext fun g ↦ ?_⟩
  · change gsp4Map (Ideal.Quotient.mk I) (sp4ToGsp4 R (u g) * s g) = ρbar g
    have hu1 : gsp4Map (Ideal.Quotient.mk I) (sp4ToGsp4 R (u g)) = 1 := by
      apply Subtype.ext
      apply Units.ext
      rw [gsp4Map_val_mat, sp4ToGsp4_val, hu g, Subgroup.coe_one, Units.val_one]
      ext a b
      rw [Matrix.map_apply, Matrix.add_apply, map_add,
        Ideal.Quotient.eq_zero_iff_mem.mpr ((hb_mem g).1 a b), add_zero]
      by_cases h : a = b <;> simp [Matrix.one_apply, h]
    rw [map_mul, hu1, one_mul, hs_red g]
  · change gsp4SimilitudeHom R (sp4ToGsp4 R (u g) * s g) = ν g
    rw [map_mul, gsp4SimilitudeHom_sp4ToGsp4, one_mul, hs_sim g]

/-- Kernel ideal of the canonical reduction $\mathbb{Z}/\ell^{n+1}\mathbb{Z} \twoheadrightarrow
\mathbb{Z}/\ell^n\mathbb{Z}$. -/
@[expose]
def zmodPowStepKernel (ℓ n : ℕ) : Ideal (ZMod (ℓ ^ (n + 1))) :=
  RingHom.ker (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)))

/-- For every prime $\ell$ and every $n \ge 1$, the step kernel `zmodPowStepKernel ℓ n` is
square-zero (`(zmodPowStepKernel ℓ n) ^ 2 = ⊥`). -/
theorem zmodPowStepKernel_sq_eq_bot {ℓ n : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) :
    (zmodPowStepKernel ℓ n) ^ 2 = ⊥ := by
  have hp : Nat.Prime ℓ := Fact.out
  have hpos1 : 0 < ℓ ^ (n + 1) := pow_pos hp.pos (n + 1)
  have _ : NeZero (ℓ ^ (n + 1)) := ⟨Nat.ne_of_gt hpos1⟩
  have _ : NeZero (ℓ ^ n) := ⟨Nat.ne_of_gt (pow_pos hp.pos n)⟩
  rw [eq_bot_iff, sq, Ideal.mul_le]
  intro a ha b hb
  rw [Ideal.mem_bot]
  have hdvd : ∀ x : ZMod (ℓ ^ (n + 1)),
      x ∈ zmodPowStepKernel ℓ n → ℓ ^ n ∣ x.val := by
    intro x hx
    rw [zmodPowStepKernel, RingHom.mem_ker, ZMod.castHom_apply,
      ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hx
    exact hx
  have hmul_dvd : ℓ ^ (n + 1) ∣ a.val * b.val := by
    have h2n : ℓ ^ (n + 1) ∣ ℓ ^ n * ℓ ^ n := by
      rw [← pow_add]
      exact pow_dvd_pow ℓ (by omega)
    exact h2n.trans (mul_dvd_mul (hdvd a ha) (hdvd b hb))
  have h0 : ((a.val * b.val : ℕ) : ZMod (ℓ ^ (n + 1))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hmul_dvd
  simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using h0

/-- **Artinian Stepwise $\mathbb{Z}/\ell^{n+1}\mathbb{Z}$-Lifting**: for every $n \ge 1$, lifting a
homomorphism $\rho_n \colon G \to \mathrm{GSp}_4(\mathbb{Z}/\ell^n\mathbb{Z})$ with prescribed
similitude $\nu_{n+1} \colon G \to (\mathbb{Z}/\ell^{n+1}\mathbb{Z})^\times$ across the
square-zero extension $\mathbb{Z}/\ell^{n+1}\mathbb{Z} \twoheadrightarrow
\mathbb{Z}/\ell^n\mathbb{Z}$ whenever the $H^2$-obstruction in `zmodPowStepKernel ℓ n`
vanishes. -/
theorem exists_symplectic_hom_lift_zmodPow_step {G : Type*} [Group G] {ℓ n : ℕ} [Fact ℓ.Prime]
    (hn : 1 ≤ n)
    (ρn : G →* gsp4Subgroup (ZMod (ℓ ^ n)))
    (νnext : G →* (ZMod (ℓ ^ (n + 1)))ˣ)
    (hν : ∀ g,
      Units.map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))).toMonoidHom
        (νnext g) = gsp4SimilitudeHom (ZMod (ℓ ^ n)) (ρn g))
    (hunob : ∀ s : G → gsp4Subgroup (ZMod (ℓ ^ (n + 1))),
      (∀ g, gsp4Map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))) (s g) =
        ρn g) →
      (∀ g, gsp4SimilitudeHom (ZMod (ℓ ^ (n + 1))) (s g) = νnext g) →
      IsSympSqZeroUnobstructed (zmodPowStepKernel ℓ n) s) :
    ∃ ρnext : G →* gsp4Subgroup (ZMod (ℓ ^ (n + 1))),
      (gsp4Map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)))).comp ρnext =
        ρn ∧
      (gsp4SimilitudeHom (ZMod (ℓ ^ (n + 1)))).comp ρnext = νnext := by
  let π : ZMod (ℓ ^ (n + 1)) →+* ZMod (ℓ ^ n) :=
    ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))
  have hsurj : Function.Surjective π := by
    intro y
    refine ⟨(y.val : ZMod (ℓ ^ (n + 1))), ?_⟩
    simp only [π, map_natCast, ZMod.natCast_zmod_val]
  let e : (ZMod (ℓ ^ (n + 1)) ⧸ zmodPowStepKernel ℓ n) ≃+* ZMod (ℓ ^ n) :=
    RingHom.quotientKerEquivOfSurjective hsurj
  have he_comp : e.toRingHom.comp (Ideal.Quotient.mk (zmodPowStepKernel ℓ n)) = π :=
    RingHom.ext fun x ↦ RingHom.quotientKerEquivOfSurjective_apply_mk hsurj x
  have he_symm_comp : e.symm.toRingHom.comp π = Ideal.Quotient.mk (zmodPowStepKernel ℓ n) :=
    RingHom.ext fun x ↦ by
      change e.symm (π x) = Ideal.Quotient.mk (zmodPowStepKernel ℓ n) x
      rw [← he_comp]
      exact e.symm_apply_apply _
  let ρbarQ : G →* gsp4Subgroup (ZMod (ℓ ^ (n + 1)) ⧸ zmodPowStepKernel ℓ n) :=
    (gsp4Map e.symm.toRingHom).comp ρn
  have hmap_comp : ∀ {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
      (f : R →+* S) (h : S →+* T) (x : gsp4Subgroup R),
      gsp4Map h (gsp4Map f x) = gsp4Map (h.comp f) x := fun f h x ↦ by
    apply Subtype.ext
    apply Units.ext
    rw [gsp4Map_val_mat, gsp4Map_val_mat, gsp4Map_val_mat]
    ext i j
    rfl
  have hνQ : ∀ g,
      Units.map (Ideal.Quotient.mk (zmodPowStepKernel ℓ n)).toMonoidHom (νnext g) =
      gsp4SimilitudeHom (ZMod (ℓ ^ (n + 1)) ⧸ zmodPowStepKernel ℓ n) (ρbarQ g) := by
    intro g
    dsimp only [ρbarQ, MonoidHom.comp_apply]
    rw [gsp4Map_similitudeHom, ← hν g]
    apply Units.ext
    change Ideal.Quotient.mk (zmodPowStepKernel ℓ n) (νnext g : ZMod (ℓ ^ (n + 1))) =
      e.symm (π (νnext g : ZMod (ℓ ^ (n + 1))))
    rw [← he_symm_comp]
    rfl
  have hunobQ : ∀ s : G → gsp4Subgroup (ZMod (ℓ ^ (n + 1))),
      (∀ g, gsp4Map (Ideal.Quotient.mk (zmodPowStepKernel ℓ n)) (s g) = ρbarQ g) →
      (∀ g, gsp4SimilitudeHom (ZMod (ℓ ^ (n + 1))) (s g) = νnext g) →
      IsSympSqZeroUnobstructed (zmodPowStepKernel ℓ n) s := by
    intro s hs_red hs_sim
    refine hunob s (fun g ↦ ?_) hs_sim
    have h1 := congrArg (gsp4Map e.toRingHom) (hs_red g)
    rw [hmap_comp, he_comp] at h1
    rw [h1]
    dsimp only [ρbarQ, MonoidHom.comp_apply]
    rw [hmap_comp]
    apply Subtype.ext
    apply Units.ext
    rw [gsp4Map_val_mat]
    ext i j
    exact e.apply_symm_apply _
  obtain ⟨ρnext, hredQ, hsimQ⟩ := exists_symplectic_hom_lift_of_sqZero
    (zmodPowStepKernel_sq_eq_bot hn) ρbarQ νnext hνQ hunobQ
  refine ⟨ρnext, MonoidHom.ext fun g ↦ ?_, hsimQ⟩
  have h1 := congrArg (gsp4Map e.toRingHom) (DFunLike.congr_fun hredQ g)
  dsimp only [MonoidHom.comp_apply, ρbarQ] at h1 ⊢
  rw [hmap_comp, he_comp, hmap_comp] at h1
  rw [h1]
  apply Subtype.ext
  apply Units.ext
  rw [gsp4Map_val_mat]
  ext i j
  exact e.apply_symm_apply _

end SquareZeroCocycleLift

/-! ### 2. Projective-Limit $\mathbb{Z}_\ell$-Lifting, Klingen Seed, and Main Theorem -/

section PadicLiftAndMainTheorem

private theorem padicInt_toZMod_eq_cast_toZModPow_one (ℓ : ℕ) [Fact ℓ.Prime] :
    (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ) =
      (ZMod.castHom (by rw [pow_one] : ℓ ∣ ℓ ^ 1) (ZMod ℓ)).comp
        (PadicInt.toZModPow 1) := by
  have _ : NeZero (ℓ ^ 1) := ⟨Nat.ne_of_gt (pow_pos (Fact.out : Nat.Prime ℓ).pos 1)⟩
  apply ZMod.ringHom_eq_of_ker_eq
  ext x
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, RingHom.mem_ker]
  simp only [RingHom.comp_apply, ZMod.castHom_apply]
  have hcast :
      (ZMod.cast (PadicInt.toZModPow 1 x) : ZMod ℓ) = 0 ↔ PadicInt.toZModPow 1 x = 0 := by
    rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    constructor
    · intro hdvd
      have hlt : (PadicInt.toZModPow 1 x).val < ℓ := by
        simpa only [pow_one] using (PadicInt.toZModPow 1 x).val_lt
      have hv0 : (PadicInt.toZModPow 1 x).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact (ZMod.val_eq_zero _).mp hv0
    · intro h0
      rw [h0, ZMod.val_zero]
      exact dvd_zero ℓ
  rw [hcast, ← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one]

private def padicSeqOfCompat {ℓ : ℕ} (a : ∀ n : ℕ, ZMod (ℓ ^ (n + 1))) : ℕ → ℤ
  | 0 => 0
  | n + 1 => (a n).val

private theorem padicSeqOfCompat_dvd {ℓ : ℕ} [Fact ℓ.Prime]
    (a : ∀ n : ℕ, ZMod (ℓ ^ (n + 1)))
    (hcompat : ∀ n : ℕ,
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1))) (a (n + 1)) = a n)
    (k : ℕ) : (ℓ : ℤ) ^ k ∣ padicSeqOfCompat a (k + 1) - padicSeqOfCompat a k := by
  cases k with
  | zero => simp
  | succ n =>
    have hp : Nat.Prime ℓ := Fact.out
    have _ : NeZero (ℓ ^ (n + 1)) := ⟨Nat.ne_of_gt (pow_pos hp.pos (n + 1))⟩
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    dsimp only [padicSeqOfCompat]
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ← hcompat n,
      ZMod.castHom_apply, ZMod.cast_eq_val]

/-- Projective-limit $\mathbb{Z}_\ell$-matrix entry assembled from a compatible sequence
`a : ∀ n : ℕ, ZMod (ℓ ^ (n + 1))`. -/
private def padicEntryOfCompat {ℓ : ℕ} [Fact ℓ.Prime]
    (a : ∀ n : ℕ, ZMod (ℓ ^ (n + 1)))
    (hcompat : ∀ n : ℕ,
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1))) (a (n + 1)) =
        a n) :
    ℤ_[ℓ] :=
  PadicInt.ofIntSeq (padicSeqOfCompat a)
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (padicSeqOfCompat a) ℓ
      (padicSeqOfCompat_dvd a hcompat))

private theorem toZModPow_padicEntryOfCompat {ℓ : ℕ} [Fact ℓ.Prime]
    (a : ∀ n : ℕ, ZMod (ℓ ^ (n + 1)))
    (hcompat : ∀ n : ℕ,
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1))) (a (n + 1)) = a n)
    (n : ℕ) :
    PadicInt.toZModPow (n + 1) (padicEntryOfCompat a hcompat) = a n := by
  rw [padicEntryOfCompat,
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (padicSeqOfCompat a) ℓ
      (padicSeqOfCompat_dvd a hcompat) (n + 1)]
  simp only [padicSeqOfCompat, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **Projective-Limit $\mathrm{GSp}_4(\mathbb{Z}_\ell)$-Lift**: assembles a compatible sequence of
homomorphisms $\rho_n \colon G \to^* \mathrm{GSp}_4(\mathbb{Z}/\ell^{n+1}\mathbb{Z})$ with
prescribed fixed $\ell$-adic similitude $\nu \colon G \to^* \mathbb{Z}_\ell^\times$ into a genuine
characteristic-$0$ homomorphism $\rho \colon G \to^* \mathrm{GSp}_4(\mathbb{Z}_\ell)$. -/
def padicSymplecticLiftOfTower {G : Type*} [Group G] {ℓ : ℕ} [Fact ℓ.Prime]
    (ρn : ∀ n : ℕ, G →* gsp4Subgroup (ZMod (ℓ ^ (n + 1))))
    (hcompat : ∀ n : ℕ,
      (gsp4Map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1))))).comp
        (ρn (n + 1)) = ρn n)
    (ν : G →* ℤ_[ℓ]ˣ)
    (hν : ∀ (n : ℕ) (g : G),
      Units.map (PadicInt.toZModPow (n + 1)).toMonoidHom (ν g) =
        gsp4SimilitudeHom (ZMod (ℓ ^ (n + 1))) (ρn n g)) :
    G →* gsp4Subgroup ℤ_[ℓ] := by
  have hcompat_entry : ∀ (g : G) (i j : Fin 4) (n : ℕ),
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1)))
        ((ρn (n + 1) g).1.1 i j) = (ρn n g).1.1 i j := fun g i j n ↦ by
    have h := congrArg (fun x : gsp4Subgroup (ZMod (ℓ ^ (n + 1))) ↦ x.1.1 i j)
      (DFunLike.congr_fun (hcompat n) g)
    simpa [gsp4Map_val_apply] using h
  let M : G → Matrix (Fin 4) (Fin 4) ℤ_[ℓ] := fun g ↦
    Matrix.of fun i j ↦ padicEntryOfCompat (fun n ↦ (ρn n g).1.1 i j) (hcompat_entry g i j)
  have hM_mod : ∀ (n : ℕ) (g : G), (M g).map (PadicInt.toZModPow (n + 1)) = (ρn n g).1.1 :=
    fun n g ↦ Matrix.ext fun i j ↦ by
      simp only [Matrix.map_apply, M, Matrix.of_apply]
      exact toZModPow_padicEntryOfCompat _ (hcompat_entry g i j) n
  have hmat_ext : ∀ A B : Matrix (Fin 4) (Fin 4) ℤ_[ℓ],
      (∀ n : ℕ, A.map (PadicInt.toZModPow (n + 1)) = B.map (PadicInt.toZModPow (n + 1))) →
      A = B := fun A B h ↦ Matrix.ext fun i j ↦ PadicInt.ext_of_toZModPow.mp fun k ↦ by
    cases k with
    | zero =>
      have hsub : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
      exact hsub.elim _ _
    | succ n => exact congrFun (congrFun (h n) i) j
  have hM_one : M 1 = 1 := hmat_ext _ _ fun n ↦ by
    rw [hM_mod n 1, map_one, Subgroup.coe_one, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hM_mul : ∀ g h : G, M (g * h) = M g * M h := fun g h ↦ hmat_ext _ _ fun n ↦ by
    rw [hM_mod n (g * h), map_mul, Subgroup.coe_mul, Units.val_mul, Matrix.map_mul,
      hM_mod n g, hM_mod n h]
  have hM_sim : ∀ g : G, IsSymplecticSimilitude4 (M g) (ν g : ℤ_[ℓ]) := fun g ↦
    hmat_ext _ _ fun n ↦ by
      have hJeqZ : symplecticJ4 ℤ_[ℓ] =
          !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      have hJeqQ : symplecticJ4 (ZMod (ℓ ^ (n + 1))) =
          !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      have hJmap : (symplecticJ4 ℤ_[ℓ]).map (PadicInt.toZModPow (n + 1)) =
          symplecticJ4 (ZMod (ℓ ^ (n + 1))) := by
        rw [hJeqZ, hJeqQ]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hM_mod n g, hJmap]
      have hsmul :
          ((ν g : ℤ_[ℓ]) • symplecticJ4 ℤ_[ℓ]).map (PadicInt.toZModPow (n + 1)) =
          (PadicInt.toZModPow (n + 1) (ν g : ℤ_[ℓ])) •
            symplecticJ4 (ZMod (ℓ ^ (n + 1))) := by
        rw [← hJmap]
        ext i j
        simp
      rw [hsmul]
      have hνn : PadicInt.toZModPow (n + 1) (ν g : ℤ_[ℓ]) =
          (gsp4SimilitudeHom (ZMod (ℓ ^ (n + 1))) (ρn n g) : ZMod (ℓ ^ (n + 1))) :=
        congrArg Units.val (hν n g)
      rw [hνn]
      exact isSymplecticSimilitude4_gsp4Subgroup (ρn n g)
  refine
    { toFun := fun g ↦
        ⟨{ val := M g
           inv := M g⁻¹
           val_inv := by rw [← hM_mul, mul_inv_cancel, hM_one]
           inv_val := by rw [← hM_mul, inv_mul_cancel, hM_one] },
         (mem_gsp4Subgroup_iff _).mpr ⟨ν g, hM_sim g⟩⟩
      map_one' := Subtype.ext <| Units.ext hM_one
      map_mul' := fun g h ↦ Subtype.ext <| Units.ext (hM_mul g h) }

/-- Exact reduction modulo $\ell^{n+1}$, mod-$\ell$ reduction, fixed similitude $\nu$, and
`SymplecticPseudoRep4` properties of `padicSymplecticLiftOfTower`. -/
theorem padicSymplecticLiftOfTower_spec {G : Type*} [Group G] {ℓ : ℕ} [Fact ℓ.Prime]
    (ρn : ∀ n : ℕ, G →* gsp4Subgroup (ZMod (ℓ ^ (n + 1))))
    (hcompat : ∀ n : ℕ,
      (gsp4Map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1))))).comp
        (ρn (n + 1)) = ρn n)
    (ν : G →* ℤ_[ℓ]ˣ)
    (hν : ∀ (n : ℕ) (g : G),
      Units.map (PadicInt.toZModPow (n + 1)).toMonoidHom (ν g) =
        gsp4SimilitudeHom (ZMod (ℓ ^ (n + 1))) (ρn n g)) :
    let ρ := padicSymplecticLiftOfTower ρn hcompat ν hν
    (∀ n : ℕ, (gsp4Map (PadicInt.toZModPow (n + 1))).comp ρ = ρn n) ∧
      (gsp4Map PadicInt.toZMod).comp ρ =
        (gsp4Map (ZMod.castHom (by rw [pow_one] : ℓ ∣ ℓ ^ 1) (ZMod ℓ))).comp (ρn 0) ∧
      (gsp4SimilitudeHom ℤ_[ℓ]).comp ρ = ν ∧
      (∀ g : G, (gsp4RepToPseudoRep4 ρ).charpoly g = (ρ g).1.1.charpoly ∧
        (gsp4RepToPseudoRep4 ρ).similitude g = ν g) := by
  intro ρ
  have hred : ∀ n : ℕ, (gsp4Map (PadicInt.toZModPow (n + 1))).comp ρ = ρn n := fun n ↦ by
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    apply Units.ext
    ext i j
    rw [MonoidHom.comp_apply, gsp4Map_val_apply]
    have hce : ∀ k : ℕ,
        ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (k + 1))) (ZMod (ℓ ^ (k + 1)))
          ((ρn (k + 1) g).1.1 i j) = (ρn k g).1.1 i j := fun k ↦ by
      simpa [gsp4Map_val_apply] using
        congrArg (fun x : gsp4Subgroup (ZMod (ℓ ^ (k + 1))) ↦ x.1.1 i j)
          (DFunLike.congr_fun (hcompat k) g)
    exact toZModPow_padicEntryOfCompat (ℓ := ℓ) (fun k ↦ (ρn k g).1.1 i j) hce n
  have hmod : (gsp4Map PadicInt.toZMod).comp ρ =
      (gsp4Map (ZMod.castHom (by rw [pow_one] : ℓ ∣ ℓ ^ 1) (ZMod ℓ))).comp (ρn 0) := by
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    apply Units.ext
    have h0 : ((gsp4Map (PadicInt.toZModPow 1)) (ρ g)).1.1 = (ρn 0 g).1.1 :=
      congrArg (fun x : gsp4Subgroup (ZMod (ℓ ^ 1)) ↦ x.1.1) (DFunLike.congr_fun (hred 0) g)
    ext i j
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, gsp4Map_val_apply, gsp4Map_val_apply,
      padicInt_toZMod_eq_cast_toZModPow_one ℓ, RingHom.comp_apply, ← h0, gsp4Map_val_apply]
  have hsim : (gsp4SimilitudeHom ℤ_[ℓ]).comp ρ = ν := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    change (gsp4SimilitudeHom ℤ_[ℓ] (ρ g) : ℤ_[ℓ]) = (ν g : ℤ_[ℓ])
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    cases k with
    | zero =>
      have hsub : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
      exact hsub.elim _ _
    | succ n =>
      have hn := congrArg (fun x : gsp4Subgroup (ZMod (ℓ ^ (n + 1))) ↦
        (gsp4SimilitudeHom (ZMod (ℓ ^ (n + 1))) x : ZMod (ℓ ^ (n + 1))))
        (DFunLike.congr_fun (hred n) g)
      simp only [MonoidHom.comp_apply, gsp4Map_similitudeHom, Units.coe_map] at hn
      exact hn.trans (congrArg Units.val (hν n g)).symm
  refine ⟨hred, hmod, hsim, fun g ↦ ⟨gsp4RepToPseudoRep4_charpoly ρ g, ?_⟩⟩
  rw [gsp4RepToPseudoRep4_similitude]
  exact DFunLike.congr_fun hsim g

/-- **Unobstructed Characteristic-$0$ $\mathbb{Z}_\ell$-Lifting Theorem**: if
$\bar{\rho} \colon G \to^* \mathrm{GSp}_4(\mathbb{F}_\ell)$ admits a fixed similitude lift
$\nu \colon G \to^* \mathbb{Z}_\ell^\times$ and every Artinian square-zero step
$\mathbb{Z}/\ell^{n+2}\mathbb{Z} \twoheadrightarrow \mathbb{Z}/\ell^{n+1}\mathbb{Z}$ ($n \ge 0$)
is unobstructed (`IsSympSqZeroUnobstructed`), then $\bar{\rho}$ lifts to a characteristic-$0$
homomorphism $\rho \colon G \to^* \mathrm{GSp}_4(\mathbb{Z}_\ell)$ with exact similitude $\nu$. -/
theorem exists_padic_symplectic_lift_of_unobstructed {G : Type*} [Group G]
    {ℓ : ℕ} [Fact ℓ.Prime]
    (ρbar : G →* gsp4Subgroup (ZMod ℓ))
    (ν : G →* ℤ_[ℓ]ˣ)
    (hνbar : ∀ g, Units.map PadicInt.toZMod.toMonoidHom (ν g) =
      gsp4SimilitudeHom (ZMod ℓ) (ρbar g))
    (hunob : ∀ (n : ℕ) (ρn : G →* gsp4Subgroup (ZMod (ℓ ^ (n + 1))))
      (s : G → gsp4Subgroup (ZMod (ℓ ^ (n + 2)))),
      (∀ g, gsp4Map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1))))
        (s g) = ρn g) →
      (∀ g, gsp4SimilitudeHom (ZMod (ℓ ^ (n + 2))) (s g) =
        Units.map (PadicInt.toZModPow (n + 2)).toMonoidHom (ν g)) →
      IsSympSqZeroUnobstructed (zmodPowStepKernel ℓ (n + 1)) s) :
    ∃ ρ : G →* gsp4Subgroup ℤ_[ℓ],
      (gsp4Map PadicInt.toZMod).comp ρ = ρbar ∧
      (gsp4SimilitudeHom ℤ_[ℓ]).comp ρ = ν := by
  let cast1to0 : ZMod (ℓ ^ 1) →+* ZMod ℓ := ZMod.castHom (by rw [pow_one]) (ZMod ℓ)
  let cast0to1 : ZMod ℓ →+* ZMod (ℓ ^ 1) := ZMod.castHom (by rw [pow_one]) (ZMod (ℓ ^ 1))
  have hcast_id : cast1to0.comp cast0to1 = RingHom.id (ZMod ℓ) := by
    have _ : NeZero ℓ := ⟨Nat.ne_of_gt (Fact.out : Nat.Prime ℓ).pos⟩
    have _ : NeZero (ℓ ^ 1) := ⟨Nat.ne_of_gt (pow_pos (Fact.out : Nat.Prime ℓ).pos 1)⟩
    ext x
    simp only [RingHom.comp_apply, RingHom.id_apply, cast1to0, cast0to1, ZMod.castHom_apply,
      ZMod.cast_eq_val]
    have hlt : x.val < ℓ ^ 1 := by rw [pow_one]; exact x.val_lt
    rw [ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]
  have hcast_id' : cast0to1.comp cast1to0 = RingHom.id (ZMod (ℓ ^ 1)) := by
    have _ : NeZero ℓ := ⟨Nat.ne_of_gt (Fact.out : Nat.Prime ℓ).pos⟩
    have _ : NeZero (ℓ ^ 1) := ⟨Nat.ne_of_gt (pow_pos (Fact.out : Nat.Prime ℓ).pos 1)⟩
    ext x
    simp only [RingHom.comp_apply, RingHom.id_apply, cast1to0, cast0to1, ZMod.castHom_apply,
      ZMod.cast_eq_val]
    have hlt : x.val < ℓ := by simpa only [pow_one] using x.val_lt
    rw [ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]
  let ρ0 : G →* gsp4Subgroup (ZMod (ℓ ^ 1)) := (gsp4Map cast0to1).comp ρbar
  have hν0 : ∀ g, Units.map (PadicInt.toZModPow 1).toMonoidHom (ν g) =
      gsp4SimilitudeHom (ZMod (ℓ ^ 1)) (ρ0 g) := fun g ↦ by
    dsimp only [ρ0, MonoidHom.comp_apply]
    rw [gsp4Map_similitudeHom, ← hνbar g]
    apply Units.ext
    change PadicInt.toZModPow 1 (ν g : ℤ_[ℓ]) = cast0to1 (PadicInt.toZMod (ν g : ℤ_[ℓ]))
    rw [padicInt_toZMod_eq_cast_toZModPow_one ℓ, RingHom.comp_apply]
    have h := RingHom.congr_fun hcast_id' (PadicInt.toZModPow 1 (ν g : ℤ_[ℓ]))
    exact h.symm
  let step : ∀ (n : ℕ) (ρn : G →* gsp4Subgroup (ZMod (ℓ ^ (n + 1)))),
      (∀ g, Units.map (PadicInt.toZModPow (n + 1)).toMonoidHom (ν g) =
        gsp4SimilitudeHom (ZMod (ℓ ^ (n + 1))) (ρn g)) →
      { ρnext : G →* gsp4Subgroup (ZMod (ℓ ^ (n + 2))) //
        (gsp4Map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1))))).comp
          ρnext = ρn ∧
        ∀ g, Units.map (PadicInt.toZModPow (n + 2)).toMonoidHom (ν g) =
          gsp4SimilitudeHom (ZMod (ℓ ^ (n + 2))) (ρnext g) } := by
    intro n ρn hνn
    have hex := exists_symplectic_hom_lift_zmodPow_step (ℓ := ℓ) (n := n + 1) (by omega)
      ρn ((Units.map (PadicInt.toZModPow (n + 2)).toMonoidHom).comp ν)
      (fun g ↦ by
        rw [← hνn g]
        apply Units.ext
        change ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1)))
          (PadicInt.toZModPow (n + 2) (ν g : ℤ_[ℓ])) =
            PadicInt.toZModPow (n + 1) (ν g : ℤ_[ℓ])
        exact RingHom.congr_fun
          (PadicInt.zmod_cast_comp_toZModPow (n + 1) (n + 2) (Nat.le_succ (n + 1)))
          (ν g : ℤ_[ℓ]))
      (fun s hs_red hs_sim ↦ hunob n ρn s hs_red hs_sim)
    exact ⟨Classical.choose hex, (Classical.choose_spec hex).1,
      fun g ↦ (DFunLike.congr_fun (Classical.choose_spec hex).2 g).symm⟩
  let tower : ∀ n : ℕ, { ρn : G →* gsp4Subgroup (ZMod (ℓ ^ (n + 1))) //
      ∀ g, Units.map (PadicInt.toZModPow (n + 1)).toMonoidHom (ν g) =
        gsp4SimilitudeHom (ZMod (ℓ ^ (n + 1))) (ρn g) } :=
    Nat.rec ⟨ρ0, hν0⟩ fun n prev ↦
      ⟨(step n prev.1 prev.2).1, (step n prev.1 prev.2).2.2⟩
  have hcompat : ∀ n : ℕ,
      (gsp4Map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1))))).comp
        (tower (n + 1)).1 = (tower n).1 :=
    fun n ↦ (step n (tower n).1 (tower n).2).2.1
  let ρ := padicSymplecticLiftOfTower (fun n ↦ (tower n).1) hcompat ν (fun n ↦ (tower n).2)
  have hspec := padicSymplecticLiftOfTower_spec (fun n ↦ (tower n).1) hcompat ν
    (fun n ↦ (tower n).2)
  refine ⟨ρ, ?_, hspec.2.2.1⟩
  rw [hspec.2.1]
  apply MonoidHom.ext
  intro g
  apply Subtype.ext
  apply Units.ext
  ext i j
  rw [MonoidHom.comp_apply, gsp4Map_val_apply]
  change cast1to0 (((gsp4Map cast0to1) (ρbar g)).1.1 i j) = (ρbar g).1.1 i j
  rw [gsp4Map_val_apply]
  exact RingHom.congr_fun hcast_id ((ρbar g).1.1 i j)

/-- **Surjectivity of $\mathrm{Sp}_4(\mathbb{Z}_\ell) \twoheadrightarrow
\mathrm{Sp}_4(\mathbb{F}_\ell)$**: every element of `sp4Subgroup (ZMod ℓ)` lifts to
`sp4Subgroup ℤ_[ℓ]` by iterating `sp4Map_quotient_mk_surjective_of_sq_eq_bot`. -/
theorem sp4Map_toZMod_surjective (ℓ : ℕ) [Fact ℓ.Prime] :
    Function.Surjective (sp4Map (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ)) := by
  intro gbar
  let cast1to0 : ZMod (ℓ ^ 1) →+* ZMod ℓ := ZMod.castHom (by rw [pow_one]) (ZMod ℓ)
  let cast0to1 : ZMod ℓ →+* ZMod (ℓ ^ 1) := ZMod.castHom (by rw [pow_one]) (ZMod (ℓ ^ 1))
  have hcast_id : cast1to0.comp cast0to1 = RingHom.id (ZMod ℓ) := by
    have _ : NeZero ℓ := ⟨Nat.ne_of_gt (Fact.out : Nat.Prime ℓ).pos⟩
    have _ : NeZero (ℓ ^ 1) := ⟨Nat.ne_of_gt (pow_pos (Fact.out : Nat.Prime ℓ).pos 1)⟩
    ext x
    simp only [RingHom.comp_apply, RingHom.id_apply, cast1to0, cast0to1, ZMod.castHom_apply,
      ZMod.cast_eq_val]
    rw [ZMod.val_natCast_of_lt (by rw [pow_one]; exact x.val_lt), ZMod.natCast_zmod_val]
  let g0 : sp4Subgroup (ZMod (ℓ ^ 1)) := sp4Map cast0to1 gbar
  have hstep : ∀ (n : ℕ) (gn : sp4Subgroup (ZMod (ℓ ^ (n + 1)))),
      ∃ gnext : sp4Subgroup (ZMod (ℓ ^ (n + 2))),
        sp4Map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1)))) gnext =
          gn := by
    intro n gn
    let π := ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1)))
    have hsurj : Function.Surjective π := fun y ↦
      ⟨(y.val : ZMod (ℓ ^ (n + 2))), by
        simp only [π, map_natCast, ZMod.natCast_zmod_val]⟩
    let e : (ZMod (ℓ ^ (n + 2)) ⧸ zmodPowStepKernel ℓ (n + 1)) ≃+* ZMod (ℓ ^ (n + 1)) :=
      RingHom.quotientKerEquivOfSurjective hsurj
    have he_mk : ∀ x, e (Ideal.Quotient.mk (zmodPowStepKernel ℓ (n + 1)) x) = π x :=
      fun x ↦ RingHom.quotientKerEquivOfSurjective_apply_mk hsurj x
    obtain ⟨gnext, hg⟩ := sp4Map_quotient_mk_surjective_of_sq_eq_bot
      (zmodPowStepKernel ℓ (n + 1)) (zmodPowStepKernel_sq_eq_bot (by omega))
      (sp4Map e.symm.toRingHom gn)
    refine ⟨gnext, Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ ?_⟩
    have hij := congrArg (fun x : sp4Subgroup _ ↦ e (x.1.1 i j)) hg
    rw [sp4Map_val_apply, sp4Map_val_apply, he_mk] at hij
    simpa only [sp4Map_val_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply] using hij
  let seq : ∀ n : ℕ, sp4Subgroup (ZMod (ℓ ^ (n + 1))) :=
    Nat.rec g0 fun n gn ↦ Classical.choose (hstep n gn)
  have hcompat : ∀ n : ℕ,
      sp4Map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1))))
        (seq (n + 1)) = seq n :=
    fun n ↦ Classical.choose_spec (hstep n (seq n))
  let ρn : ∀ n : ℕ, Multiplicative ℤ →* gsp4Subgroup (ZMod (ℓ ^ (n + 1))) :=
    fun n ↦ (sp4ToGsp4 _).comp (zpowersHom (sp4Subgroup (ZMod (ℓ ^ (n + 1)))) (seq n))
  have hcompat_hom : ∀ n : ℕ,
      (gsp4Map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1))))).comp
        (ρn (n + 1)) = ρn n := fun n ↦ by
    apply MonoidHom.ext
    intro k
    have hpow : ∀ m : ℤ,
        gsp4Map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1))))
          (sp4ToGsp4 _ (seq (n + 1) ^ m)) = sp4ToGsp4 _ (seq n ^ m) := fun m ↦ by
      rw [map_zpow, map_zpow, map_zpow]
      congr 1
      apply Subtype.ext
      apply Units.ext
      rw [gsp4Map_val_mat, sp4ToGsp4_val, sp4ToGsp4_val, ← sp4Map_val_mat, hcompat n]
    exact hpow (Multiplicative.toAdd k)
  let ρ := padicSymplecticLiftOfTower ρn hcompat_hom 1 (fun n k ↦ by
    simp only [MonoidHom.one_apply, map_one, ρn, MonoidHom.comp_apply,
      gsp4SimilitudeHom_sp4ToGsp4])
  have hspec := padicSymplecticLiftOfTower_spec ρn hcompat_hom 1 (fun n k ↦ by
    simp only [MonoidHom.one_apply, map_one, ρn, MonoidHom.comp_apply,
      gsp4SimilitudeHom_sp4ToGsp4])
  let gLift : gsp4Subgroup ℤ_[ℓ] := ρ (Multiplicative.ofAdd 1)
  have hgLift_sp : gLift.1 ∈ sp4Subgroup ℤ_[ℓ] := by
    rw [mem_sp4Subgroup_iff]
    have hsim1 : gsp4SimilitudeHom ℤ_[ℓ] gLift = 1 :=
      DFunLike.congr_fun hspec.2.2.1 (Multiplicative.ofAdd 1)
    have h := isSymplecticSimilitude4_gsp4Subgroup gLift
    rwa [hsim1, Units.val_one] at h
  refine ⟨⟨gLift.1, hgLift_sp⟩, Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ ?_⟩
  have hmod := congrArg (fun x : gsp4Subgroup (ZMod ℓ) ↦ x.1.1 i j)
    (DFunLike.congr_fun hspec.2.1 (Multiplicative.ofAdd 1))
  rw [sp4Map_val_apply]
  change PadicInt.toZMod (gLift.1.1 i j) = gbar.1.1 i j
  have hmod' : PadicInt.toZMod (gLift.1.1 i j) =
      cast1to0 (((ρn 0) (Multiplicative.ofAdd 1)).1.1 i j) := by
    simpa only [MonoidHom.comp_apply, gsp4Map_val_apply] using hmod
  rw [hmod']
  have hρ0 : ((ρn 0) (Multiplicative.ofAdd 1)).1.1 = (g0 ^ (1 : ℤ)).1.1 := rfl
  rw [hρ0, zpow_one]
  change cast1to0 ((sp4Map cast0to1 gbar).1.1 i j) = gbar.1.1 i j
  rw [sp4Map_val_apply]
  exact RingHom.congr_fun hcast_id (gbar.1.1 i j)

/-- Diagonal upper-symplectic Borel matrix representation
$\bar{\rho}^{\mathrm{Kling}} \colon G \to^* \mathrm{GSp}_4(R)$ attached to a $4$-character Klingen
symplectic seed `S : SymplecticKlingenSeed G R`. -/
def klingenSeedDiagRep {G R : Type*} [Group G] [CommRing R]
    (S : SymplecticKlingenSeed G R) : G →* gsp4Subgroup R where
  toFun g :=
    let χ := symplecticKlingenDiagChar S
    ⟨{ val := Matrix.diagonal ![(χ 0 g : R), (χ 1 g : R), (χ 2 g : R), (χ 3 g : R)]
       inv := Matrix.diagonal ![((χ 0 g)⁻¹ : Rˣ), ((χ 1 g)⁻¹ : Rˣ),
         ((χ 2 g)⁻¹ : Rˣ), ((χ 3 g)⁻¹ : Rˣ)]
       val_inv := by
         rw [Matrix.diagonal_mul_diagonal]
         refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
         fin_cases i
         all_goals simp
       inv_val := by
         rw [Matrix.diagonal_mul_diagonal]
         refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
         fin_cases i
         all_goals simp },
     (mem_gsp4Subgroup_iff _).mpr ⟨χ 0 g * χ 3 g, by
       have hpairVal : (χ 1 g : R) * (χ 2 g : R) = (χ 0 g : R) * (χ 3 g : R) := by
         simpa only [Units.val_mul] using
           congrArg Units.val (symplecticKlingenDiagChar_symplectic_mul S g).symm
       have hJeq : symplecticJ4 R =
           !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0] := by
         ext i j; fin_cases i <;> fin_cases j <;> rfl
       change (Matrix.diagonal _ )ᵀ * symplecticJ4 R * Matrix.diagonal _ =
         ((χ 0 g * χ 3 g : Rˣ) : R) • symplecticJ4 R
       rw [Matrix.diagonal_transpose, hJeq]
       ext i j
       rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
       fin_cases i <;> fin_cases j <;> simp [hpairVal, mul_comm]⟩⟩
  map_one' := Subtype.ext <| Units.ext <| by
    change Matrix.diagonal ![((symplecticKlingenDiagChar S 0 1 : Rˣ) : R), _, _, _] = 1
    simp only [map_one, Units.val_one]
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp
  map_mul' a b := Subtype.ext <| Units.ext <| by
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i
    all_goals simp [map_mul]

/-- Exact similitude character of `klingenSeedDiagRep S`. -/
@[simp]
theorem klingenSeedDiagRep_similitude {G R : Type*} [Group G] [CommRing R]
    (S : SymplecticKlingenSeed G R) (g : G) :
    gsp4SimilitudeHom R (klingenSeedDiagRep S g) =
      (S.cycChar g)⁻¹ ^ (2 * S.weightParam + 2) * S.cmSignChar g := by
  apply Units.ext
  have hval :=
    gsp4SimilitudeVal_eq (isSymplecticSimilitude4_gsp4Subgroup (klingenSeedDiagRep S g))
  change (gsp4SimilitudeHom R (klingenSeedDiagRep S g) : R) = _
  have hsim0 : IsSymplecticSimilitude4 (klingenSeedDiagRep S g).1.1
      ((symplecticKlingenDiagChar S 0 g * symplecticKlingenDiagChar S 3 g : Rˣ) : R) := by
    rcases (mem_gsp4Subgroup_iff _).mp (klingenSeedDiagRep S g).2 with ⟨ν, hν⟩
    have h03 :
        ((klingenSeedDiagRep S g).1.1ᵀ * symplecticJ4 R * (klingenSeedDiagRep S g).1.1) 0 3 =
        ((symplecticKlingenDiagChar S 0 g * symplecticKlingenDiagChar S 3 g : Rˣ) : R) := by
      have hmul03 : ((Matrix.diagonal ![((symplecticKlingenDiagChar S 0 g : Rˣ) : R),
          ((symplecticKlingenDiagChar S 1 g : Rˣ) : R),
          ((symplecticKlingenDiagChar S 2 g : Rˣ) : R),
          ((symplecticKlingenDiagChar S 3 g : Rˣ) : R)])ᵀ * symplecticJ4 R *
          Matrix.diagonal ![((symplecticKlingenDiagChar S 0 g : Rˣ) : R),
          ((symplecticKlingenDiagChar S 1 g : Rˣ) : R),
          ((symplecticKlingenDiagChar S 2 g : Rˣ) : R),
          ((symplecticKlingenDiagChar S 3 g : Rˣ) : R)]) 0 3 =
          ((symplecticKlingenDiagChar S 0 g : Rˣ) : R) *
            ((symplecticKlingenDiagChar S 3 g : Rˣ) : R) := by
        rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
        have hj03 : symplecticJ4 R 0 3 = 1 := rfl
        simp [hj03]
      exact hmul03
    have hνeq : (ν : R) = ((symplecticKlingenDiagChar S 0 g *
        symplecticKlingenDiagChar S 3 g : Rˣ) : R) :=
      (gsp4SimilitudeVal_eq hν).symm.trans h03
    rwa [← hνeq]
  rw [← hval, gsp4SimilitudeVal_eq hsim0]
  change (((1 : Rˣ) * (((S.cycChar g)⁻¹ ^ (2 * S.weightParam + 2)) *
    S.cmSignChar g) : Rˣ) : R) = _
  rw [one_mul]

/-- Properties of `klingenSeedDiagRep S`: upper-symplectic Borel membership, exact similitude
$\chi_{\mathrm{cyc}}^{-(2m+2)} \psi_{\mathrm{CM}}$, and matching of `antiDiagOddConj R` at any
complex conjugation $c$ with $\chi_{\mathrm{cyc}}(c) = -1$ and $\psi_{\mathrm{CM}}(c) = -1$. -/
theorem klingenSeedDiagRep_spec {G R : Type*} [Group G] [CommRing R]
    (S : SymplecticKlingenSeed G R) (g : G) :
    IsUpperSymplecticBorel4 (klingenSeedDiagRep S g).1.1
        ((S.cycChar g)⁻¹ ^ (2 * S.weightParam + 2) * S.cmSignChar g) ∧
      gsp4SimilitudeHom R (klingenSeedDiagRep S g) =
        (S.cycChar g)⁻¹ ^ (2 * S.weightParam + 2) * S.cmSignChar g ∧
      (S.cycChar g = -1 → S.cmSignChar g = -1 →
        (klingenSeedDiagRep S g).1.1 = antiDiagOddConj R) := by
  refine ⟨⟨fun i j hij ↦ by
    change Matrix.diagonal _ i j = 0
    exact Matrix.diagonal_apply_ne _ (ne_of_gt hij), ?_⟩,
    klingenSeedDiagRep_similitude S g, fun hcyc hcm ↦ ?_⟩
  · rw [← klingenSeedDiagRep_similitude S g]
    exact isSymplecticSimilitude4_gsp4Subgroup (klingenSeedDiagRep S g)
  · change Matrix.diagonal _ = Matrix.diagonal ![(1 : R), -1, 1, -1]
    congr 1
    funext i
    fin_cases i
    · rfl
    · change (((S.cycChar g)⁻¹ : Rˣ) : R) = -1
      rw [hcyc, inv_neg, inv_one, Units.val_neg, Units.val_one]
    · change ((((S.cycChar g)⁻¹ ^ (2 * S.weightParam + 1) * S.cmSignChar g : Rˣ)) : R) = 1
      rw [hcyc, hcm, inv_neg, inv_one, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_neg, Units.val_one, pow_add, pow_mul, pow_one]
      norm_num
    · change ((((S.cycChar g)⁻¹ ^ (2 * S.weightParam + 2) * S.cmSignChar g : Rˣ)) : R) = -1
      rw [hcyc, hcm, inv_neg, inv_one, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_neg, Units.val_one, pow_add, pow_mul]
      norm_num

/-- **Main Symplectic Ramakrishna / Khare--Wintenberger Adequate Lifting Theorem**:
for any prime $\ell \ge 11$ and regular Klingen weight parameter $m \ge 1$ in the
Fontaine--Laffaille range $2 m + 4 \le \ell$, given:
* a residual symplectic representation $\bar{\rho} \colon G \to^* \mathrm{GSp}_4(\mathbb{F}_\ell)$
  with adequate image `IsSymplecticAdequate ℓ`,
* a fixed $\ell$-adic similitude character $\nu \colon G \to^* \mathbb{Z}_\ell^\times$ lifting
  $\nu \circ \bar{\rho}$,
* unobstructedness across the Artinian square-zero steps $\mathbb{Z}/\ell^{n+2}\mathbb{Z}
  \twoheadrightarrow \mathbb{Z}/\ell^{n+1}\mathbb{Z}$,
* a finite-dimensional dual Selmer space $S_{\mathrm{dual}}$ with injective local restriction
  evaluation `resEval`,
* a Steinberg auxiliary prime $q \ne \ell$, and
* any commutative $\mathbb{Z}_\ell$-algebra $\mathcal{O}$ (such as an unramified splitting DVR),

there exist a characteristic-$0$ symplectic lift
$\rho \colon G \to^* \mathrm{GSp}_4(\mathbb{Z}_\ell)$
(with base change $\rho_{\mathcal{O}} \colon G \to^* \mathrm{GSp}_4(\mathcal{O})$) and a
Ramakrishna auxiliary set $Q$ of exact cardinality $\dim_{\mathbb{F}_\ell} S_{\mathrm{dual}}$
such that:
1. $\rho$ lifts $\bar{\rho}$ modulo $\ell$ with exact fixed similitude $\nu$ (and base-changed
   similitude $\nu_{\mathcal{O}}$);
2. the residual image of $\rho$ satisfies `IsSymplecticAdequate ℓ` and $H^0 = 0$;
3. $Q$ is drawn from `sp4LieProj '' coprimeElems` and annihilates dual Selmer
   (`sympDualSelmerCut S_dual resEval Q = ⊥`);
4. the regular weights $(0, 1, 2m + 1, 2m + 2)$ lie in the Fontaine--Laffaille crystalline range
   with local Borel quotient dimension $4$, odd conjugation fixed rank $4$, and global Euler
   balance $4 - 4 = 0$;
5. $q$ realizes a symplectic Steinberg auxiliary prime (`IsSympSteinbergAuxPrime ℓ`);
6. `gsp4RepToPseudoRep4 ρ` defines a characteristic-$0$ `SymplecticPseudoRep4 G ℤ_[ℓ]` matching
   matrix characteristic polynomials and similitude $\nu$. -/
theorem symplectic_ramakrishna_khare_wintenberger_lift {G 𝒪 V I : Type*} [Group G]
    {ℓ m q : ℕ} [Fact ℓ.Prime] (hℓ : 11 ≤ ℓ) (hm : 1 ≤ m) (hFL : 2 * m + 4 ≤ ℓ)
    (hq : Nat.Prime q) (hqne : q ≠ ℓ)
    [CommRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [AddCommGroup V] [Module (ZMod ℓ) V] [FiniteDimensional (ZMod ℓ) V]
    (ρbar : G →* gsp4Subgroup (ZMod ℓ))
    (hadeq : IsSymplecticAdequate ℓ ((gsp4Subgroup (ZMod ℓ)).subtype.comp ρbar).range)
    (ν : G →* ℤ_[ℓ]ˣ)
    (hνbar : ∀ g, Units.map PadicInt.toZMod.toMonoidHom (ν g) =
      gsp4SimilitudeHom (ZMod ℓ) (ρbar g))
    (hunob : ∀ (n : ℕ) (ρn : G →* gsp4Subgroup (ZMod (ℓ ^ (n + 1))))
      (s : G → gsp4Subgroup (ZMod (ℓ ^ (n + 2)))),
      (∀ g, gsp4Map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1))))
        (s g) = ρn g) →
      (∀ g, gsp4SimilitudeHom (ZMod (ℓ ^ (n + 2))) (s g) =
        Units.map (PadicInt.toZModPow (n + 2)).toMonoidHom (ν g)) →
      IsSympSqZeroUnobstructed (zmodPowStepKernel ℓ (n + 1)) s)
    (S_dual : Submodule (ZMod ℓ) V)
    (resEval : V →ₗ[ZMod ℓ] (I → sp4LieSubmodule (ZMod ℓ)))
    (hinj : S_dual ⊓ LinearMap.ker resEval = ⊥) :
    ∃ (ρ : G →* gsp4Subgroup ℤ_[ℓ]) (Q : List (I × sp4LieSubmodule (ZMod ℓ))),
      (gsp4Map PadicInt.toZMod).comp ρ = ρbar ∧
      (gsp4SimilitudeHom ℤ_[ℓ]).comp ρ = ν ∧
      (gsp4SimilitudeHom 𝒪).comp ((gsp4Map (algebraMap ℤ_[ℓ] 𝒪)).comp ρ) =
        (Units.map (algebraMap ℤ_[ℓ] 𝒪).toMonoidHom).comp ν ∧
      IsSymplecticAdequate ℓ
        ((gsp4Subgroup (ZMod ℓ)).subtype.comp ((gsp4Map PadicInt.toZMod).comp ρ)).range ∧
      gsp4AdjFixed
        (((gsp4Subgroup (ZMod ℓ)).subtype.comp
          ((gsp4Map PadicInt.toZMod).comp ρ)).range.subgroupOf (gsp4Subgroup (ZMod ℓ))) = ⊥ ∧
      Q.length = Module.finrank (ZMod ℓ) S_dual ∧
      (∀ p ∈ Q, p.2 ∈ sp4LieProj (ZMod ℓ) ''
        coprimeElems ℓ ((gsp4Subgroup (ZMod ℓ)).subtype.comp ρbar).range) ∧
      sympDualSelmerCut S_dual resEval Q = ⊥ ∧
      IsStrictlyOrderedFLWeight ℓ (klingenRegularWeights m) ∧
      IsCrystallineRange ℓ (klingenWeightQuad m) ∧
      ramakrishnaGlobalExcess (ZMod ℓ) 1 0 = 0 ∧
      IsSympSteinbergAuxPrime ℓ (antiDiagKlingenSteinberg (R := ZMod ℓ) q 1 1) ∧
      (∀ g : G, (gsp4RepToPseudoRep4 ρ).charpoly g = (ρ g).1.1.charpoly ∧
        (gsp4RepToPseudoRep4 ρ).similitude g = ν g) := by
  obtain ⟨ρ, hlift, hsim⟩ := exists_padic_symplectic_lift_of_unobstructed ρbar ν hνbar hunob
  obtain ⟨Q, hQlen, hQmem, hQcut⟩ :=
    ramakrishna_dual_selmer_annihilation_of_adequate hadeq S_dual resEval hinj
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by omega)
      ((ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0))
    omega
  have hcrys := klingenRegularWeights_crys_and_fl hm hFL (ZMod ℓ)
  have hbal_eq : ramakrishnaGlobalExcess (ZMod ℓ) 1 0 = 0 := by
    simpa using ramakrishnaGlobalExcess_eq (K := ZMod ℓ) h2 1 0
  have hred_adeq : IsSymplecticAdequate ℓ
      ((gsp4Subgroup (ZMod ℓ)).subtype.comp ((gsp4Map PadicInt.toZMod).comp ρ)).range :=
    (isSymplecticAdequate_of_lift_reduction PadicInt.toZMod ρ ρbar hlift).2.mpr hadeq
  have hq_unit : IsUnit (q : ZMod ℓ) := by
    have hp : Nat.Prime ℓ := Fact.out
    have hcop : Nat.Coprime q ℓ := (Nat.coprime_primes hq hp).mpr hqne
    exact (ZMod.isUnit_iff_coprime q ℓ).mpr hcop
  have hst := antiDiagKlingenSteinberg_spec (R := ZMod ℓ) hq.two_le 1 1
  have hstein : IsSympSteinbergAuxPrime ℓ (antiDiagKlingenSteinberg (R := ZMod ℓ) q 1 1) :=
    ⟨Fact.out, by omega, hq, hqne, hst.1,
      ⟨hq_unit.unit, by simpa using hst.2.1⟩, hst.2.2.1⟩
  refine ⟨ρ, Q, hlift, hsim, MonoidHom.ext fun g ↦ ?_, hred_adeq,
    (symplecticAdequate_irred_cent_and_adjFixed hred_adeq).2.2.2,
    hQlen, hQmem, hQcut, hcrys.2.2.2.1, (hcrys.2.2.2.2.2.2.2.2 (by omega)).1,
    hbal_eq, hstein, fun g ↦ ⟨gsp4RepToPseudoRep4_charpoly ρ g, by
      rw [gsp4RepToPseudoRep4_similitude]
      exact DFunLike.congr_fun hsim g⟩⟩
  simp only [MonoidHom.comp_apply, gsp4Map_similitudeHom]
  rw [← DFunLike.congr_fun hsim g]
  rfl

end PadicLiftAndMainTheorem

/-! ### 3. Closed $0$-Hypothesis Ground Realization ($\ell = 11$, $m = 2$) and Sharpness -/

section GroundAndSharpness

/-- **Closed $0$-Hypothesis Ground Realization** at prime $\ell = 11$, Klingen parameter $m = 2$,
Siegel weight $(6, 3)$, and Hodge--Tate weights $(0, 1, 5, 6)$:
1. Regular Fontaine--Laffaille weights $(0, 1, 5, 6)$ in `IsCrystallineRange 11`;
2. Unconditional adequacy of `sp4Subgroup (ZMod 11)` and `gsp4Subgroup (ZMod 11)` with $H^0 = 0$;
3. Explicit characteristic-$0$ symplectic representation `sp4ToGsp4 ℤ_[11]` lifting surjectively
   onto the adequate group `sp4Subgroup (ZMod 11)` with fixed similitude $1$ and canonical
   `SymplecticPseudoRep4`;
4. Explicit Klingen Galois seed `klingenSeedDiagRep` on $G_{\mathbb{Q}}$ over $\mathbb{Z}_{11}$ at
   weight $(6, 3)$ with fixed similitude $\chi_{\mathrm{cyc}}^{-6}$;
5. Explicit Klingen-Steinberg auxiliary prime ($q = 2$) and smooth-ordinary auxiliary prime
   ($q = 23 \equiv 1 \pmod{11}$);
6. Exact Euler balance $4 - 4 = 0$ over $\mathbb{F}_{11}$ and concrete $2$-step Ramakrishna dual
   Selmer annihilation on a $2$-dimensional dual Selmer space over $\mathbb{F}_{11}$. -/
theorem ground_symplecticAdequateLift_ell11_m2 :
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    let _ : Fact (Nat.Prime 23) := ⟨by norm_num⟩
    IsStrictlyOrderedFLWeight 11 (klingenRegularWeights 2) ∧
    IsCrystallineRange 11 (klingenWeightQuad 2) ∧
    IsSymplecticAdequate 11 (sp4Subgroup (ZMod 11)) ∧
    IsSymplecticAdequate 11 (gsp4Subgroup (ZMod 11)) ∧
    ((gsp4Subgroup (ZMod 11)).subtype.comp
      ((gsp4Map PadicInt.toZMod).comp (sp4ToGsp4 ℤ_[11]))).range = sp4Subgroup (ZMod 11) ∧
    IsSymplecticAdequate 11
      ((gsp4Subgroup (ZMod 11)).subtype.comp
        ((gsp4Map PadicInt.toZMod).comp (sp4ToGsp4 ℤ_[11]))).range ∧
    (∃ ρK : Field.absoluteGaloisGroup ℚ →* gsp4Subgroup ℤ_[11],
      (∀ g, IsUpperSymplecticBorel4 (ρK g).1.1
        ((TauCeti.localCyclotomicCharacter 11 ℚ g)⁻¹ ^ 6)) ∧
      (∀ g, gsp4SimilitudeHom ℤ_[11] (ρK g) =
        (TauCeti.localCyclotomicCharacter 11 ℚ g)⁻¹ ^ 6) ∧
      (∀ g, (gsp4RepToPseudoRep4 ρK).charpoly g = (ρK g).1.1.charpoly)) ∧
    IsSympSteinbergAuxPrime 11 (antiDiagKlingenSteinberg (R := ZMod 11) 2 1 1) ∧
    IsSympSmoothOrdAuxPrime 11 1 23
      (Matrix.diagonal ![(1 : ZMod 11), 2, 7, 3]) (Units.mk0 3 (by decide))
      ![(1 : ZMod 11), 2, 7, 3] ∧
    ramakrishnaGlobalExcess (ZMod 11) 1 0 = 0 ∧
    (∃ (resEval : (Fin 2 → ZMod 11) →ₗ[ZMod 11] (Fin 2 → sp4LieSubmodule (ZMod 11)))
      (Q : List (Fin 2 × sp4LieSubmodule (ZMod 11))),
      Q.length = 2 ∧
      (∀ p ∈ Q, p.2 ∈ sp4LieProj (ZMod 11) '' coprimeElems 11 (sp4Subgroup (ZMod 11))) ∧
      sympDualSelmerCut ⊤ resEval Q = ⊥) := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let _ : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have h2 : (2 : ZMod 11) ≠ 0 := by decide
  have hcrys :=
    klingenRegularWeights_crys_and_fl (m := 2) (ℓ := 11) (by omega) (by omega) (ZMod 11)
  have hadeq_sp := isSymplecticAdequate_sp4Subgroup (ℓ := 11) (by omega)
  have hadeq_gsp := isSymplecticAdequate_gsp4Subgroup (ℓ := 11) (by omega)
  have hrange : ((gsp4Subgroup (ZMod 11)).subtype.comp
      ((gsp4Map PadicInt.toZMod).comp (sp4ToGsp4 ℤ_[11]))).range = sp4Subgroup (ZMod 11) := by
    have hgl : ∀ g : sp4Subgroup ℤ_[11],
        ((gsp4Subgroup (ZMod 11)).subtype.comp
          ((gsp4Map PadicInt.toZMod).comp (sp4ToGsp4 ℤ_[11]))) g =
          (sp4Map PadicInt.toZMod g).1 := fun g ↦
      Units.ext (by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, gsp4Map_val_mat,
          sp4ToGsp4_val, sp4Map_val_mat])
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      rw [hgl g]
      exact (sp4Map PadicInt.toZMod g).2
    · intro hx
      obtain ⟨g, hg⟩ := sp4Map_toZMod_surjective 11 ⟨x, hx⟩
      exact ⟨g, (hgl g).trans (congrArg Subtype.val hg)⟩
  let S_kling : SymplecticKlingenSeed (Field.absoluteGaloisGroup ℚ) ℤ_[11] :=
    { cycChar := TauCeti.localCyclotomicCharacter 11 ℚ
      cmSignChar := 1
      weightParam := 2 }
  let ρK := klingenSeedDiagRep S_kling
  have hst2 := antiDiagKlingenSteinberg_spec (R := ZMod 11) (q := 2) (by omega) 1 1
  have hstein : IsSympSteinbergAuxPrime 11 (antiDiagKlingenSteinberg (R := ZMod 11) 2 1 1) :=
    ⟨by norm_num, by omega, Nat.prime_two, by decide, hst2.1,
      ⟨Units.mk0 2 (by decide), by simpa using hst2.2.1⟩, hst2.2.2.1⟩
  have haux23 : IsSympSmoothOrdAuxPrime 11 1 23
      (Matrix.diagonal ![(1 : ZMod 11), 2, 7, 3]) (Units.mk0 3 (by decide))
      ![(1 : ZMod 11), 2, 7, 3] := by
    have hinj4 : Function.Injective ![(1 : ZMod 11), 2, 7, 3] := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)
    refine ⟨⟨by norm_num, by norm_num, by omega, by decide⟩, ?_, hinj4,
      fun i ↦ isSimpleEigenroot_diagonal hinj4 i⟩
    have hJeq : symplecticJ4 (ZMod 11) =
        !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    change (Matrix.diagonal ![(1 : ZMod 11), 2, 7, 3])ᵀ * symplecticJ4 (ZMod 11) *
        Matrix.diagonal ![(1 : ZMod 11), 2, 7, 3] = (3 : ZMod 11) • symplecticJ4 (ZMod 11)
    rw [Matrix.diagonal_transpose, hJeq]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> decide
  have hE03_mem : Matrix.single (0 : Fin 4) (3 : Fin 4) (1 : ZMod 11) ∈
      sp4LieSubmodule (ZMod 11) :=
    (antiDiagKlingenSteinberg_spec (R := ZMod 11) (q := 2) (by omega) 1 1).2.2.1
  let E03 : sp4LieSubmodule (ZMod 11) := ⟨Matrix.single 0 3 1, hE03_mem⟩
  let resEval : (Fin 2 → ZMod 11) →ₗ[ZMod 11] (Fin 2 → sp4LieSubmodule (ZMod 11)) :=
    { toFun := fun v i ↦ v i • E03
      map_add' := fun u v ↦ funext fun i ↦ add_smul (u i) (v i) E03
      map_smul' := fun c v ↦ funext fun i ↦ smul_assoc c (v i) E03 }
  have hinj : (⊤ : Submodule (ZMod 11) (Fin 2 → ZMod 11)) ⊓ LinearMap.ker resEval = ⊥ := by
    rw [top_inf_eq, eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    funext i
    have hvi : (resEval v i).1 0 3 = 0 := by
      have h0 : resEval v = 0 := hv
      rw [h0]
      rfl
    simpa [resEval, E03, Matrix.single_apply] using hvi
  obtain ⟨Q, hQlen, hQmem, hQcut⟩ :=
    ramakrishna_dual_selmer_annihilation_of_adequate hadeq_sp ⊤ resEval hinj
  have hQlen2 : Q.length = 2 := by
    rwa [finrank_top, Module.finrank_fin_fun] at hQlen
  refine ⟨hcrys.2.2.2.1, (hcrys.2.2.2.2.2.2.2.2 (by omega)).1, hadeq_sp, hadeq_gsp,
    hrange, hrange.symm ▸ hadeq_sp,
    ⟨ρK, fun g ↦ by
        simpa only [S_kling, MonoidHom.one_apply, mul_one] using
          (klingenSeedDiagRep_spec S_kling g).1,
      fun g ↦ by
        simpa only [S_kling, MonoidHom.one_apply, mul_one] using
          (klingenSeedDiagRep_spec S_kling g).2.1,
      fun g ↦ gsp4RepToPseudoRep4_charpoly ρK g⟩,
    hstein, haux23, ?_, ⟨resEval, Q, hQlen2, hQmem, hQcut⟩⟩
  simpa using ramakrishnaGlobalExcess_eq (K := ZMod 11) h2 1 0

/-- **Consolidated $0$-Hypothesis Sharpness Counterexamples** showing six distinct failure modes
when the hypotheses of `symplectic_ramakrishna_khare_wintenberger_lift` are relaxed:
1. **Reducible/Borel failure of adequacy**: the diagonal symplectic torus subgroup
   $\le \mathrm{GSp}_4(\mathbb{F}_{11})$ preserves the line $\mathbb{F}_{11} e_0$, so it is
   not irreducible and fails `IsSymplecticAdequate 11`;
2. **Small residue prime failure**: at $\ell = 2$ and $\ell = 7$ ($\ell \le \mathrm{thorneBound}\ 4
   = 10$), even full $\mathrm{Sp}_4(\mathbb{F}_\ell)$ fails `IsSymplecticAdequate ℓ`;
3. **Unfixed similitude central invariant**: $\dim \mathfrak{gsp}_4(\mathbb{F}_{11}) = 11 \ne 10$
   and $I_4 \in \mathfrak{gsp}_4(\mathbb{F}_{11}) \setminus \{0\}$ commutes with every element of
   $\mathrm{GSp}_4(\mathbb{F}_{11})$, violating $H^0 = 0$;
4. **Even and trivial complex conjugation Euler imbalance**: even conjugation ($\nu(c) = +1$) gives
   $\chi_{\mathcal{L}} = -2 < 0$ and trivial conjugation ($c = I_4$) gives $\chi_{\mathcal{L}} = -6
   < 0$;
5. **Irregular weight $m = 0$ degeneration**: `klingenRegularWeights 0` repeats weight $1$ (not
   `StrictMono`), `klingenHodgeGrading 0` is not regular symplectic, its $\mathrm{Fil}^0$ jumps
   from $\mathfrak{b}_{\mathfrak{sp}_4}$ ($\dim 6$) to $\mathfrak{p}_{\mathrm{Klingen}}$ ($\dim 7$,
   quotient $3 \ne 4$), and the limit-weight defect is $l_0 = 1 \ne 0$;
6. **Insufficient auxiliary prime count**: any list $Q$ of length $1 < 2$ leaves a nonzero dual
   Selmer space on a $2$-dimensional dual Selmer module over $\mathbb{F}_{11}$. -/
theorem symplecticAdequateLift_sharpness_counterexamples :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    (∃ Γ_bor : Subgroup (Matrix.GeneralLinearGroup (Fin 4) (ZMod 11)),
      Γ_bor ≤ gsp4Subgroup (ZMod 11) ∧ ¬IsSymplecticAdequate 11 Γ_bor) ∧
    (¬IsSymplecticAdequate 2 (sp4Subgroup (ZMod 2)) ∧
      ¬IsSymplecticAdequate 7 (sp4Subgroup (ZMod 7))) ∧
    (Module.finrank (ZMod 11) (gsp4LieSubmodule (ZMod 11)) = 11 ∧
      (1 : Matrix (Fin 4) (Fin 4) (ZMod 11)) ∈ gsp4LieSubmodule (ZMod 11) ∧
      (1 : Matrix (Fin 4) (Fin 4) (ZMod 11)) ≠ 0 ∧
      ∀ g : gsp4Subgroup (ZMod 11),
        g.1.1 * (1 : Matrix (Fin 4) (Fin 4) (ZMod 11)) * (g.1⁻¹).1 = 1) ∧
    (selmerEulerChar (mkSp4EvenSummary ℚ 1 [1]) = -2 ∧
      selmerEulerChar (mkSp4TrivialSummary ℚ 1 [1]) = -6) ∧
    (¬StrictMono (klingenRegularWeights 0) ∧
      ¬IsRegularSymplecticHodge (klingenHodgeGrading 0) ∧
      hodgeFil0Sp4 ℚ (klingenHodgeGrading 0) = klingenParabolicSp4 ℚ ∧
      Module.finrank ℚ
        ((NumberTheory.GaloisDeformation.BorelQuotientGsp4.sp4LieSubmodule ℚ) ⧸
          (hodgeFil0Sp4 ℚ (klingenHodgeGrading 0)).comap
            (NumberTheory.GaloisDeformation.BorelQuotientGsp4.sp4LieSubmodule ℚ).subtype) = 3 ∧
      patchingDefectL0 (mkSp4LimitSummary ℚ 1 [1]) = 1) ∧
    (∀ (resEval : (Fin 2 → ZMod 11) →ₗ[ZMod 11] (Fin 2 → sp4LieSubmodule (ZMod 11)))
      (p : Fin 2 × sp4LieSubmodule (ZMod 11)),
      sympDualSelmerCut ⊤ resEval [p] ≠ ⊥) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hbor : ∃ Γ_bor : Subgroup (Matrix.GeneralLinearGroup (Fin 4) (ZMod 11)),
      Γ_bor ≤ gsp4Subgroup (ZMod 11) ∧ ¬IsSymplecticAdequate 11 Γ_bor := by
    let Γ_bor : Subgroup (Matrix.GeneralLinearGroup (Fin 4) (ZMod 11)) :=
      { carrier := {g | g ∈ gsp4Subgroup (ZMod 11) ∧ ∀ i : Fin 4, i ≠ 0 → g.1 i 0 = 0}
        one_mem' := ⟨one_mem _, fun i hi ↦ Matrix.one_apply_ne hi⟩
        mul_mem' := fun {a b} ha hb ↦ ⟨mul_mem ha.1 hb.1, fun i hi ↦ by
          change (a.1 * b.1) i 0 = 0
          rw [Matrix.mul_apply, Fin.sum_univ_four]
          rw [hb.2 1 (by decide), hb.2 2 (by decide), hb.2 3 (by decide), ha.2 i hi]
          ring⟩
        inv_mem' := fun {g} hg ↦ ⟨inv_mem hg.1, fun i hi ↦ by
          have hmul : g.1 * (g⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel g)
          have hcol0 : ∀ k : Fin 4, k ≠ 0 → g.1 k 0 = 0 := hg.2
          have h00_ne : g.1 0 0 ≠ 0 := by
            intro h00
            have h1 := congrFun (congrFun hmul 0) 0
            have hcol_all : ∀ k : Fin 4, g.1 k 0 = 0 := fun k ↦ by
              by_cases hk : k = 0
              · exact hk ▸ h00
              · exact hcol0 k hk
            have hdet0 : g.1.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hcol_all
            have hdetu : IsUnit g.1.det := by
              rw [← Matrix.GeneralLinearGroup.val_det_apply]
              exact Units.isUnit _
            exact hdetu.ne_zero hdet0
          have hinv_col : g.1 *ᵥ ((g⁻¹).1 *ᵥ Pi.single 0 1) = Pi.single 0 1 := by
            rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
          have hge0 : g.1 *ᵥ (Pi.single 0 (1 : ZMod 11)) = g.1 0 0 • Pi.single 0 1 := by
            ext k
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
            by_cases hk : k = 0
            · subst hk; simp
            · simp [hcol0 k hk, hk]
          have hprod : (g⁻¹).1 *ᵥ (g.1 0 0 • Pi.single 0 (1 : ZMod 11)) = Pi.single 0 1 := by
            rw [← hge0, Matrix.mulVec_mulVec,
              show (g⁻¹).1 * g.1 = 1 from congrArg Units.val (inv_mul_cancel g),
              Matrix.one_mulVec]
          rw [Matrix.mulVec_smul] at hprod
          have hi0 := congrFun hprod i
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, hi, ↓reduceIte] at hi0
          have hmv : ((g⁻¹).1 *ᵥ Pi.single 0 (1 : ZMod 11)) i = (g⁻¹).1 i 0 := by
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
            simp
          rw [hmv] at hi0
          exact (mul_eq_zero.mp hi0).resolve_left h00_ne⟩ }
    refine ⟨Γ_bor, fun _ h ↦ h.1, fun hadeq ↦ ?_⟩
    let L : Submodule (ZMod 11) (Fin 4 → ZMod 11) := Submodule.span (ZMod 11) {Pi.single 0 1}
    have hinvL : ∀ g ∈ Γ_bor, ∀ v ∈ L, g.1 *ᵥ v ∈ L := by
      intro g hg v hv
      rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      rw [Matrix.mulVec_smul]
      refine L.smul_mem c ?_
      have hge0 : g.1 *ᵥ Pi.single 0 (1 : ZMod 11) = g.1 0 0 • Pi.single 0 1 := by
        ext k
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hg.2 k hk, hk]
      rw [hge0]
      exact L.smul_mem _ (Submodule.subset_span (Set.mem_singleton _))
    rcases hadeq.2.2.2.2.1.2 L hinvL with hbot | htop
    · have hmem :
          Pi.single (0 : Fin 4) (1 : ZMod 11) ∈ (⊥ : Submodule (ZMod 11) (Fin 4 → ZMod 11)) :=
        hbot ▸ Submodule.subset_span (Set.mem_singleton _)
      rw [Submodule.mem_bot] at hmem
      have h0 := congrFun hmem 0
      simp at h0
    · have hmem : Pi.single (1 : Fin 4) (1 : ZMod 11) ∈ L := htop ▸ Submodule.mem_top
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      have h1 := congrFun hc 1
      simp at h1
  have hsmall : ¬IsSymplecticAdequate 2 (sp4Subgroup (ZMod 2)) ∧
      ¬IsSymplecticAdequate 7 (sp4Subgroup (ZMod 7)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hgt := h.1; rw [thorneBound_apply] at hgt; omega
    · have hgt := h.1; rw [thorneBound_apply] at hgt; omega
  have hunfixed : Module.finrank (ZMod 11) (gsp4LieSubmodule (ZMod 11)) = 11 ∧
      (1 : Matrix (Fin 4) (Fin 4) (ZMod 11)) ∈ gsp4LieSubmodule (ZMod 11) ∧
      (1 : Matrix (Fin 4) (Fin 4) (ZMod 11)) ≠ 0 ∧
      ∀ g : gsp4Subgroup (ZMod 11),
        g.1.1 * (1 : Matrix (Fin 4) (Fin 4) (ZMod 11)) * (g.1⁻¹).1 = 1 :=
    ⟨finrank_gsp4LieSubmodule (ZMod 11),
     ⟨2, by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, two_smul]⟩,
     by intro h; have h0 := congrFun (congrFun h 0) 0; simp at h0,
     fun g ↦ by rw [Matrix.mul_one]; exact congrArg Units.val (mul_inv_cancel g.1)⟩
  have hdeg0 : ¬StrictMono (klingenRegularWeights 0) ∧
      ¬IsRegularSymplecticHodge (klingenHodgeGrading 0) ∧
      hodgeFil0Sp4 ℚ (klingenHodgeGrading 0) = klingenParabolicSp4 ℚ ∧
      Module.finrank ℚ
        ((NumberTheory.GaloisDeformation.BorelQuotientGsp4.sp4LieSubmodule ℚ) ⧸
          (hodgeFil0Sp4 ℚ (klingenHodgeGrading 0)).comap
            (NumberTheory.GaloisDeformation.BorelQuotientGsp4.sp4LieSubmodule ℚ).subtype) = 3 ∧
      patchingDefectL0 (mkSp4LimitSummary ℚ 1 [1]) = 1 := by
    have hgrad_eq : klingenHodgeGrading 0 = klingenIrregularGrading := rfl
    refine ⟨fun hsm ↦ ?_, fun hreg ↦ ?_,
      hgrad_eq ▸ irregular_klingen_weight_degeneration.1,
      hgrad_eq ▸ irregular_klingen_weight_degeneration.2.2.1,
      (mkSp4LimitSummary_defect_law ℚ (d := 1) le_rfl rfl (by simp)).2.2⟩
    · have h12 := hsm (by decide : (1 : Fin 4) < 2)
      rw [(klingenRegularWeights_eval 0).2.1, (klingenRegularWeights_eval 0).2.2.1] at h12
      omega
    · exact hodge_grading_fields_eval.2.2.2 (hgrad_eq ▸ hreg)
  refine ⟨hbor, hsmall, hunfixed,
    ⟨(evenConj_unbalanced_sharpness ℚ (d := 1) le_rfl rfl).1,
     (trivialConj_unbalanced_sharpness ℚ (d := 1) le_rfl rfl).1⟩,
    hdeg0, fun resEval p ↦ ?_⟩
  refine (sympDualSelmerCut_ne_bot_of_lt_finrank ⊤ resEval [p]).2 ?_
  rw [finrank_top, Module.finrank_fin_fun, List.length_singleton]
  omega

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticAdequateLift

end
