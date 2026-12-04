/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import PaperLib.NumberTheory.Automorphic.ModularSymbolManin.HeilbronnHeckeAction
public import PaperLib.NumberTheory.EulerSystems.KugaSatoProject
public import PaperLib.NumberTheory.GaloisRepresentations.EichlerShimuraRelation
public import PaperLib.NumberTheory.ShimuraVarieties.DrinfeldLevelBasis.KatzMazurBasis

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Katz–Mazur $(1, p)$ Special-Fiber Decomposition and Deligne's Eichler–Shimura Congruence

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module formalizes
the geometric-to-cohomological passage from the Katz–Mazur special-fiber decomposition of the
$p$-isogeny correspondence $X_1(L; p) \rightrightarrows X_1(L)$ over $\mathbb{F}_p$ to Deligne's
Eichler–Shimura congruence relation on the parabolic / Scholl-projected cohomology of the
$(k - 2)$-fold Kuga–Sato variety $W_{k-2}(L)$ ($k \ge 2$, $L \ge 4$, $p \nmid L$):

1. **Kronecker congruence & Katz–Mazur $(1, p)$ special-fiber multiplicity decomposition**:
   the mod-$p$ modular correspondence polynomial $\Phi_p(X, Y) \equiv (X^p - Y)(X - Y^p) \pmod p$
   specializes over any perfect field $K$ of characteristic $p$ at a point $x \in K$ to the monic
   degree-$(p + 1)$ polynomial $(Y - x^p)(Y - x^{1/p})^p$, cleanly separating the Frobenius graph
   $\Gamma_F$ (multiplicity $1$) and the Verschiebung-diamond graph $\Gamma_V \circ \langle p
   \rangle$ (multiplicity $p$) on the ordinary / generic locus ($x^{p^2} \neq x$) and coalescing
   to $(Y - x^p)^{p+1}$ at the supersingular crossing locus ($x^{p^2} = x$). This aligns directly
   with `ShimuraVarieties.KatzMazurBasis.drinfeldDivisor` and the $p + 1 = 1 + p$ Hecke coset
   partition of `PaperLib.NumberTheory.Automorphic.ModularSymbolManin.heckeCosetMatrix`.
2. **Neatness and torsion-freeness of $\Gamma_1(L)$ ($L \ge 4$)**: proves that for every $L \ge 4$,
   `CongruenceSubgroup.Gamma1 L` is strictly torsion-free (so the universal elliptic curve
   $\mathcal{E} \to Y_1(L)$ and Kuga–Sato fiber power $W_{k-2}(L) \to X_1(L)$ are smooth without
   elliptic fixed points), with an explicit order-$3$ torsion sharpness witness at $L = 3$.
3. **Kuga–Sato $(k - 2)$-fold fiber-power lifting (`tensorPowerEndo`)**: defines the $m$-fold
   tensor-power endomorphism $A^{\otimes m}$ on $(H^1(E))^{\otimes m} \cong ((\mathrm{Fin}\,m \to
   \mathrm{Fin}\,2) \to K)$, proves functoriality $(AB)^{\otimes m} = A^{\otimes m} \circ
   B^{\otimes m}$, proves equivariant commutation with the Lieberman–Scholl wreath group action
   `KugaSatoProject.kugaSatoWreathH1Rep` and projector `liebermanWreathSymProjector`, and derives
   the fiberwise Frobenius–Verschiebung relation
   $F_{\mathrm{fib}}^{\otimes(k-2)} V_{\mathrm{fib}}^{\otimes(k-2)} = p^{k-2} \cdot \mathrm{id}$.
4. **Deligne's Eichler–Shimura congruence on Scholl-projected Kuga–Sato cohomology**: packages
   the Katz–Mazur correspondence decomposition $T_p = F_{\mathrm{KS}} + V_{\mathrm{KS}} \langle p
   \rangle$ with $V_{\mathrm{KS}} F_{\mathrm{KS}} = F_{\mathrm{KS}} V_{\mathrm{KS}} = p^{k-1}$,
   derives Deligne's quadratic operator congruence
   $F_{\mathrm{KS}}^2 - T_p F_{\mathrm{KS}} + p^{k-1} \langle p \rangle = 0$, constructs the
   explicit tensor-product Kuga–Sato realization on
   $B \otimes_K \mathrm{im}(\Pi_\varepsilon)$, proves Scholl–Lieberman projector descent, automatic
   invertibility $F_{\mathrm{KS}}^{-1} = p^{-(k-1)} V_{\mathrm{KS}}$, dual congruence, and direct
   compatibility with `NumberTheory.GaloisRepresentations.EichlerShimuraRelation`.

## Main definitions

* `kroneckerModPoly`, `kroneckerModPolySpec`, `katzMazurSpecialFiberMap`
* `IsNeatGoodPrimeLevel`
* `tensorPowerEndo`, `KugaSatoCorrespondence`, `IsKatzMazurKugaSatoCorrespondence`
* `KugaSatoCorrespondence.restrictProjector`, `kugaSatoTensorCorrespondence`,
  `KugaSatoCorrespondence.toParabolicHeckeAction`

## Main results

* `katzMazur_specialFiber_multiplicities`: exact $(1, p)$ ordinary multiplicities and $(p + 1)$
  supersingular crossing multiplicity of $\Phi_p(x, Y) \pmod p$.
* `katzMazur_pIsogeny_cartierDivisor_split`: exact agreement with `KatzMazurBasis.drinfeldDivisor`
  and the $p + 1 = 1 + p$ Hecke coset partition (`heckeCosetMatrix`).
* `gamma1_torsionFree_of_four_le` and `gamma1_three_has_order_three_torsion`: torsion-freeness of
  $\Gamma_1(L)$ for all $L \ge 4$ and sharp counterexample at $L = 3$.
* `tensorPowerEndo_comm_liebermanSymProjector` and `kugaSato_fiberPower_frob_verschiebung`:
  Lieberman–Scholl equivariance and $F^{\otimes(k-2)} V^{\otimes(k-2)} = p^{k-2}$ on
  $\mathrm{Sym}^{k-2}(H^1)$.
* `deligne_eichlerShimura_congruence`, `kugaSatoTensorCorrespondence_deligne_congruence`,
  and `kugaSato_correspondence_to_eichlerShimuraRelation`: derivation of Deligne's congruence
  $F^2 - T_p F + p^{k-1} \langle p \rangle = 0$ on Scholl-projected Kuga–Sato cohomology.

## References

* P. Deligne, *Formes modulaires et représentations $\ell$-adiques*, Sém. Bourbaki exp. 355,
  Lecture Notes in Math. **179**, Springer (1971), 139–172.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton University Press (1985), Ch. 13, §§13.4–13.5.
* A. J. Scholl, *Motives for modular forms*, Invent. Math. **100** (1990), 419–430, §§1–2.
-/

public section

noncomputable section

open Matrix Polynomial
open scoped BigOperators TensorProduct MatrixGroups
open NumberTheory.EulerSystems.KugaSatoProject
open NumberTheory.GaloisRepresentations.EichlerShimuraRelation
open PaperLib.NumberTheory.Automorphic.ModularSymbolManin
open ShimuraVarieties.KatzMazurBasis

namespace PaperLib.NumberTheory.EulerSystems.Kato.KugaSatoHeckeRealization

/-! ### 1. Kronecker Congruence and Katz–Mazur $(1, p)$ Special-Fiber Decomposition -/

section KatzMazurSpecialFiber

/-- The mod-$p$ Kronecker modular correspondence polynomial
$\overline{\Phi}_p(X_0, X_1) = (X_0^p - X_1)(X_0 - X_1^p) \in R[X_0, X_1]$. -/
@[expose] def kroneckerModPoly (p : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  (MvPolynomial.X 0 ^ p - MvPolynomial.X 1) * (MvPolynomial.X 0 - MvPolynomial.X 1 ^ p)

/-- Pointwise evaluation of `kroneckerModPoly p R` at `![x, y]`. -/
@[simp] theorem eval_kroneckerModPoly (p : ℕ) {R : Type*} [CommRing R] (x y : R) :
    MvPolynomial.eval ![x, y] (kroneckerModPoly p R) = (x ^ p - y) * (x - y ^ p) := by
  simp [kroneckerModPoly]

/-- Symmetry of the Kronecker modular polynomial under swapping the two modular projections
$X_1(L; p) \rightrightarrows X_1(L)$. -/
theorem kroneckerModPoly_symm (p : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (kroneckerModPoly p R) =
      kroneckerModPoly p R := by
  simp only [kroneckerModPoly, map_mul, map_sub, map_pow, MvPolynomial.rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- Univariate specialization $\overline{\Phi}_p(x, Y) = (x^p - Y)(x - Y^p) \in R[Y]$ cutting out
the schematic fiber of $X_1(L; p)_{\mathbb{F}_p} \to X_1(L)_{\mathbb{F}_p}$ over $x \in R$. -/
@[expose] def kroneckerModPolySpec (p : ℕ) {R : Type*} [CommRing R] (x : R) : Polynomial R :=
  (C (x ^ p) - X) * (C x - X ^ p)

/-- Evaluation of `kroneckerModPolySpec p x` at `y` matches `kroneckerModPoly`. -/
@[simp] theorem eval_kroneckerModPolySpec (p : ℕ) {R : Type*} [CommRing R] (x y : R) :
    (kroneckerModPolySpec p x).eval y = (x ^ p - y) * (x - y ^ p) := by
  simp [kroneckerModPolySpec]

/-- Over any perfect field $K$ of prime characteristic $p$, the fiber polynomial
$\overline{\Phi}_p(x, Y)$ factors identically into the multiplicity-$1$ Frobenius branch
$(Y - x^p)$ and the multiplicity-$p$ Verschiebung branch $(Y - x^{1/p})^p$, where
$x^{1/p} = \mathrm{Frob}_p^{-1}(x)$. -/
theorem kroneckerModPolySpec_eq_frobenius_verschiebung {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [CharP K p] [PerfectRing K p] (x : K) :
    have _ : ExpChar K p := .prime Fact.out
    kroneckerModPolySpec p x =
      (X - C (x ^ p)) * (X - C ((frobeniusEquiv K p).symm x)) ^ p := by
  intro _
  let xv : K := (frobeniusEquiv K p).symm x
  have hxv : xv ^ p = x := frobeniusEquiv_symm_pow_p K p x
  have hpow : (X - C xv) ^ p = X ^ p - C x := by
    rw [sub_pow_char (p := p), ← map_pow, hxv]
  rw [kroneckerModPolySpec, hpow]
  ring

/-- **Katz–Mazur $(1, p)$ Special-Fiber Multiplicity Decomposition**: over any perfect field $K$
of prime characteristic $p$, for every point $x \in K$ with Verschiebung preimage
$x_V := \mathrm{Frob}_p^{-1}(x)$:
1. `kroneckerModPolySpec p x` is monic of degree $p + 1$;
2. its roots are precisely $\{x^p, x_V\}$ (equivalently $y = x^p$ or $y^p = x$);
3. on the ordinary / generic locus ($x^{p^2} \neq x$), the Frobenius graph $\Gamma_F$ ($y = x^p$)
   occurs with exact multiplicity $1$ and the Verschiebung-diamond graph $\Gamma_V \circ \langle p
   \rangle$ ($y = x_V$) occurs with exact multiplicity $p$;
4. on the supersingular crossing locus ($x^{p^2} = x$, i.e. $x \in \mathbb{F}_{p^2}$), the two
   branches meet ($x^p = x_V$) and the single point has exact multiplicity $p + 1$. -/
theorem katzMazur_specialFiber_multiplicities {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [CharP K p] [PerfectRing K p] (x : K) :
    have _ : ExpChar K p := .prime Fact.out
    let xv : K := (frobeniusEquiv K p).symm x
    let P : Polynomial K := kroneckerModPolySpec p x
    P.Monic ∧
      P.natDegree = p + 1 ∧
      (∀ y : K, P.IsRoot y ↔ y = x ^ p ∨ y ^ p = x) ∧
      (x ^ (p ^ 2) ≠ x →
        x ^ p ≠ xv ∧
          P.rootMultiplicity (x ^ p) = 1 ∧
          P.rootMultiplicity xv = p ∧
          P.rootMultiplicity (x ^ p) + P.rootMultiplicity xv = p + 1) ∧
      (x ^ (p ^ 2) = x →
        x ^ p = xv ∧
          P = (X - C (x ^ p)) ^ (p + 1) ∧
          P.rootMultiplicity (x ^ p) = p + 1) := by
  classical
  intro _ xv P
  have hfac : P = (X - C (x ^ p)) * (X - C xv) ^ p :=
    kroneckerModPolySpec_eq_frobenius_verschiebung x
  have hxv : xv ^ p = x := frobeniusEquiv_symm_pow_p K p x
  have hmon1 : (X - C (x ^ p)).Monic := monic_X_sub_C (x ^ p)
  have hmon2 : ((X - C xv) ^ p).Monic := (monic_X_sub_C xv).pow p
  have hmonP : P.Monic := hfac ▸ hmon1.mul hmon2
  have hdegP : P.natDegree = p + 1 := by
    rw [hfac, hmon1.natDegree_mul hmon2, natDegree_X_sub_C,
      (monic_X_sub_C xv).natDegree_pow p, natDegree_X_sub_C, mul_one, add_comm]
  have hroots : ∀ y : K, P.IsRoot y ↔ y = x ^ p ∨ y ^ p = x := fun y ↦ by
    rw [Polynomial.IsRoot, eval_kroneckerModPolySpec, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
  have hxp_eq_iff : x ^ p = xv ↔ x ^ (p ^ 2) = x := by
    constructor
    · intro h
      calc
        x ^ (p ^ 2) = (x ^ p) ^ p := by rw [sq, pow_mul]
        _ = xv ^ p := by rw [h]
        _ = x := hxv
    · intro h
      have hinj : Function.Injective (frobeniusEquiv K p) := (frobeniusEquiv K p).injective
      apply hinj
      change (x ^ p) ^ p = xv ^ p
      rw [← pow_mul, ← sq, h, hxv]
  have hord : x ^ (p ^ 2) ≠ x →
      x ^ p ≠ xv ∧ P.rootMultiplicity (x ^ p) = 1 ∧ P.rootMultiplicity xv = p ∧
        P.rootMultiplicity (x ^ p) + P.rootMultiplicity xv = p + 1 := fun hne ↦ by
    have hneq : x ^ p ≠ xv := fun h ↦ hne (hxp_eq_iff.mp h)
    have hrm2 : ((X - C xv) ^ p).rootMultiplicity (x ^ p) = 0 :=
      Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hr ↦
        False.elim <| hneq (sub_eq_zero.mp (by
          have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
          simpa [Polynomial.IsRoot, hp0] using hr))
    have hm1 : P.rootMultiplicity (x ^ p) = 1 := by
      rw [hfac, Polynomial.rootMultiplicity_mul (hmon1.mul hmon2).ne_zero,
        Polynomial.rootMultiplicity_X_sub_C, hrm2]
      simp
    have hm2 : P.rootMultiplicity xv = p := by
      rw [hfac, Polynomial.rootMultiplicity_mul (hmon1.mul hmon2).ne_zero,
        Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C_pow]
      simp [hneq.symm]
    exact ⟨hneq, hm1, hm2, by rw [hm1, hm2, add_comm]⟩
  have hss : x ^ (p ^ 2) = x →
      x ^ p = xv ∧ P = (X - C (x ^ p)) ^ (p + 1) ∧ P.rootMultiplicity (x ^ p) = p + 1 :=
    fun heq ↦ by
      have hsame : x ^ p = xv := hxp_eq_iff.mpr heq
      have hPpow : P = (X - C (x ^ p)) ^ (p + 1) := by
        rw [hfac, ← hsame, pow_succ']
      exact ⟨hsame, hPpow, hPpow ▸ Polynomial.rootMultiplicity_X_sub_C_pow (x ^ p) (p + 1)⟩
  exact ⟨hmonP, hdegP, hroots, hord, hss⟩

/-- The $(1, p)$ special-fiber coordinate assignment on `Fin (p + 1)` indexing the $p + 1$ Hecke
cosets of $T_p$: the $p$ Verschiebung-type cosets $i < p$ map to $x^{1/p}$ while the unique
Frobenius-type coset $i = p$ maps to $x^p$. -/
@[expose] def katzMazurSpecialFiberMap (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [CharP K p] [PerfectRing K p] (x : K) (i : Fin (p + 1)) : K :=
  have _ : ExpChar K p := .prime Fact.out
  if i.val < p then (frobeniusEquiv K p).symm x else x ^ p

/-- **Cartier-Divisor and Hecke-Coset Compatibility (`KatzMazurBasis` ↔ `HeilbronnHeckeAction`)**:
1. The `p + 1` Hermite Hecke coset matrices `heckeCosetMatrix p` partition into $p$ lower-index
   cosets (`i < p`, Verschiebung branch, multiplicity $p$) and $1$ top-index coset (`i = p`,
   Frobenius branch, multiplicity $1$), matching `card_heckeCosetMatrix_image`;
2. The universal Cartier divisor `KatzMazurBasis.drinfeldDivisor` of `katzMazurSpecialFiberMap`
   equals `kroneckerModPolySpec p x` identically over any perfect field $K$ of characteristic $p$;
3. For the finite torsion group $\mathbb{Z}/p\mathbb{Z}$, the étale ordinary Drinfeld basis
   `id : ZMod p → ZMod p` yields the separable divisor $X^p - X$ (degree $p$), whereas the
   connected supersingular basis `0 : ZMod p → ZMod p` yields the purely inseparable divisor $X^p$
   of multiplicity $p$ at $0$. -/
theorem katzMazur_pIsogeny_cartierDivisor_split (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [CharP K p] [PerfectRing K p] (x : K) :
    (Finset.univ.image (heckeCosetMatrix p)).card = p + 1 ∧
      (Finset.univ.filter fun i : Fin (p + 1) ↦ i.val < p).card = p ∧
      (Finset.univ.filter fun i : Fin (p + 1) ↦ ¬ i.val < p).card = 1 ∧
      drinfeldDivisor (katzMazurSpecialFiberMap p x) = kroneckerModPolySpec p x ∧
      (IsHomDrinfeldBasis (· + ·) (X ^ p - X) (id : ZMod p → ZMod p) ∧
        (X ^ p - X : Polynomial (ZMod p)).Separable) ∧
      (IsHomDrinfeldBasis (· + ·) (X ^ p) (0 : ZMod p → ZMod p) ∧
        ¬ (X ^ p : Polynomial (ZMod p)).Separable) := by
  have : ExpChar K p := .prime Fact.out
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcard_img : (Finset.univ.image (heckeCosetMatrix p)).card = p + 1 :=
    card_heckeCosetMatrix_image hp2
  have hflt_lt : (Finset.univ.filter fun i : Fin (p + 1) ↦ i.val < p).card = p := by
    have hbij : (Finset.univ.filter fun i : Fin (p + 1) ↦ i.val < p) =
        Finset.univ.map Fin.castSuccEmb := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      exact ⟨fun h ↦ ⟨⟨i.val, h⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_fin]
  have hflt_ge : (Finset.univ.filter fun i : Fin (p + 1) ↦ ¬ i.val < p).card = 1 := by
    have hsing : (Finset.univ.filter fun i : Fin (p + 1) ↦ ¬ i.val < p) = {Fin.last p} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_last]
      omega
    rw [hsing, Finset.card_singleton]
  have hdiv : drinfeldDivisor (katzMazurSpecialFiberMap p x) = kroneckerModPolySpec p x := by
    rw [drinfeldDivisor_def, Fin.prod_univ_castSucc,
      kroneckerModPolySpec_eq_frobenius_verschiebung x]
    have hlast : katzMazurSpecialFiberMap p x (Fin.last p) = x ^ p := by
      simp [katzMazurSpecialFiberMap]
    have hinit : ∀ i : Fin p,
        katzMazurSpecialFiberMap p x i.castSucc = (frobeniusEquiv K p).symm x := fun i ↦ by
      simp [katzMazurSpecialFiberMap, i.isLt]
    simp only [hlast, hinit, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have het_basis : IsHomDrinfeldBasis (· + ·) (X ^ p - X) (id : ZMod p → ZMod p) := by
    simpa [ZMod.card p] using (isHomDrinfeldBasis_id_finiteField (F := ZMod p))
  have het_sep : (X ^ p - X : Polynomial (ZMod p)).Separable := by
    simpa [ZMod.card p] using (separable_X_pow_card_sub_X (F := ZMod p))
  have hss_basis : IsHomDrinfeldBasis (· + ·) (X ^ p) (0 : ZMod p → ZMod p) := by
    simp [ZMod.card p]
  have hss_nsep : ¬ (X ^ p : Polynomial (ZMod p)).Separable :=
    not_separable_X_pow_of_two_le (R := ZMod p) hp2
  exact ⟨hcard_img, hflt_lt, hflt_ge, hdiv, ⟨het_basis, het_sep⟩, ⟨hss_basis, hss_nsep⟩⟩

end KatzMazurSpecialFiber

/-! ### 2. Neatness and Torsion-Freeness of $\Gamma_1(L)$ ($L \ge 4$, $p \nmid L$) -/

section NeatGamma1

/-- Neat good-prime Kuga–Sato level parameters: $L \ge 4$, $p$ prime, $\gcd(p, L) = 1$, and
modular weight $k \ge 2$. -/
@[expose] def IsNeatGoodPrimeLevel (L p k : ℕ) : Prop :=
  4 ≤ L ∧ Nat.Prime p ∧ Nat.Coprime p L ∧ 2 ≤ k

/-- Every neat $\Gamma_1(L)$ level ($L \ge 4$) satisfies `KugaSatoProject.kugaSatoIsNeatLevel L`
and has $p \nmid L$. -/
theorem IsNeatGoodPrimeLevel.neat_and_not_dvd {L p k : ℕ} (h : IsNeatGoodPrimeLevel L p k) :
    kugaSatoIsNeatLevel L ∧ ¬ p ∣ L ∧ 0 < L := by
  have hL : 4 ≤ L := h.1
  refine ⟨kugaSatoIsNeatLevel_of_three_le (by omega), ?_, by omega⟩
  exact (h.2.1.coprime_iff_not_dvd).mp h.2.2.1

/-- Second-order Chebyshev trace recurrence $U_0 = 0$, $U_1 = 1$, $U_{m+2} = t U_{m+1} - U_m$
used to bound traces of finite-order elements in $\mathrm{SL}_2(\mathbb{Z})$. -/
private def sl2Chebyshev (t : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | m + 2 => t * sl2Chebyshev t (m + 1) - sl2Chebyshev t m

private theorem sl2_cayley_hamilton_int (A : SL(2, ℤ)) :
    (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 =
      (A : Matrix (Fin 2) (Fin 2) ℤ).trace • (A : Matrix (Fin 2) (Fin 2) ℤ) - 1 := by
  have hch := cayley_hamilton_matTwo (A : Matrix (Fin 2) (Fin 2) ℤ)
  rw [A.prop, one_smul] at hch
  calc
    (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 2
        = ((A : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 -
            (A : Matrix (Fin 2) (Fin 2) ℤ).trace • (A : Matrix (Fin 2) (Fin 2) ℤ) + 1) +
          ((A : Matrix (Fin 2) (Fin 2) ℤ).trace • (A : Matrix (Fin 2) (Fin 2) ℤ) - 1) := by abel
    _ = (A : Matrix (Fin 2) (Fin 2) ℤ).trace • (A : Matrix (Fin 2) (Fin 2) ℤ) - 1 := by
      rw [hch, zero_add]

private theorem sl2_pow_chebyshev (A : SL(2, ℤ)) (m : ℕ) :
    (A : Matrix (Fin 2) (Fin 2) ℤ) ^ (m + 1) =
      sl2Chebyshev (A : Matrix (Fin 2) (Fin 2) ℤ).trace (m + 1) • (A : Matrix (Fin 2) (Fin 2) ℤ) -
        sl2Chebyshev (A : Matrix (Fin 2) (Fin 2) ℤ).trace m • 1 := by
  set M : Matrix (Fin 2) (Fin 2) ℤ := A.1
  set t : ℤ := M.trace
  induction m with
  | zero =>
    simp [sl2Chebyshev]
  | succ m ih =>
    have hch : M * M = t • M - 1 := by simpa [sq] using sl2_cayley_hamilton_int A
    calc
      M ^ (m + 2) = M ^ (m + 1) * M := pow_succ M (m + 1)
      _ = (sl2Chebyshev t (m + 1) • M - sl2Chebyshev t m • 1) * M := by rw [ih]
      _ = sl2Chebyshev t (m + 1) • (M * M) - sl2Chebyshev t m • M := by
        rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
      _ = sl2Chebyshev t (m + 1) • (t • M - 1) - sl2Chebyshev t m • M := by rw [hch]
      _ = (t * sl2Chebyshev t (m + 1) - sl2Chebyshev t m) • M - sl2Chebyshev t (m + 1) • 1 := by
        rw [smul_sub, smul_smul, mul_comm (sl2Chebyshev t (m + 1)) t, sub_smul]
        abel
      _ = sl2Chebyshev t (m + 2) • M - sl2Chebyshev t (m + 1) • 1 := rfl

private theorem sl2Chebyshev_strictMono_of_three_le {t : ℤ} (ht : 3 ≤ t) (m : ℕ) :
    sl2Chebyshev t m < sl2Chebyshev t (m + 1) ∧ 0 ≤ sl2Chebyshev t m := by
  induction m with
  | zero => simp [sl2Chebyshev]
  | succ m ih =>
    refine ⟨?_, by linarith⟩
    change sl2Chebyshev t (m + 1) < t * sl2Chebyshev t (m + 1) - sl2Chebyshev t m
    nlinarith

private theorem sl2Chebyshev_neg (t : ℤ) (m : ℕ) :
    sl2Chebyshev (-t) m = (-1 : ℤ) ^ (m + 1) * sl2Chebyshev t m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp [sl2Chebyshev]
    · simp [sl2Chebyshev]
    · simp only [sl2Chebyshev, ih (m + 1) (by omega), ih m (by omega)]
      rw [show m + 2 + 1 = (m + 1) + 2 by omega, show m + 1 + 1 = (m + 1) + 1 by omega,
        pow_add, pow_succ]
      ring

private theorem trace_abs_le_two_of_pow_eq_one {A : SL(2, ℤ)} {n : ℕ} (hn : 1 ≤ n)
    (hpow : A ^ n = 1) :
    |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| ≤ 2 := by
  set M : Matrix (Fin 2) (Fin 2) ℤ := A.1
  set t : ℤ := M.trace
  have hMpow : M ^ n = 1 := by
    have := congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ)) hpow
    simpa [M] using this
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have htr : (M ^ (m + 1)).trace = 2 := by
    rw [hMpow]
    simp
  have htr_cheb : (M ^ (m + 1)).trace = t * sl2Chebyshev t (m + 1) - 2 * sl2Chebyshev t m := by
    rw [sl2_pow_chebyshev A m, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 := by simp
    rw [htr1, mul_comm (sl2Chebyshev t (m + 1)) t, mul_comm (sl2Chebyshev t m) 2]
  have heq2 : t * sl2Chebyshev t (m + 1) - 2 * sl2Chebyshev t m = 2 := htr_cheb.symm.trans htr
  by_contra hgt
  rw [not_le, lt_abs] at hgt
  rcases hgt with ht3 | htneg3
  · have ht_ge : 3 ≤ t := by omega
    have hmono := sl2Chebyshev_strictMono_of_three_le ht_ge m
    have _ : 1 ≤ sl2Chebyshev t (m + 1) := by linarith
    nlinarith
  · have hnt_ge : 3 ≤ -t := by omega
    have hmono := sl2Chebyshev_strictMono_of_three_le hnt_ge m
    have _ : 1 ≤ sl2Chebyshev (-t) (m + 1) := by linarith
    have habs : |t * sl2Chebyshev t (m + 1) - 2 * sl2Chebyshev t m| =
        (-t) * sl2Chebyshev (-t) (m + 1) - 2 * sl2Chebyshev (-t) m := by
      have h1 : sl2Chebyshev t (m + 1) = (-1 : ℤ) ^ (m + 2) * sl2Chebyshev (-t) (m + 1) := by
        simpa using sl2Chebyshev_neg (-t) (m + 1)
      have h2 : sl2Chebyshev t m = (-1 : ℤ) ^ (m + 1) * sl2Chebyshev (-t) m := by
        simpa using sl2Chebyshev_neg (-t) m
      rw [h1, h2, show m + 2 = (m + 1) + 1 by omega, pow_succ]
      have hfac : t * ((-1 : ℤ) ^ (m + 1) * -1 * sl2Chebyshev (-t) (m + 1)) -
          2 * ((-1 : ℤ) ^ (m + 1) * sl2Chebyshev (-t) m) =
          (-1 : ℤ) ^ (m + 1) * ((-t) * sl2Chebyshev (-t) (m + 1) - 2 * sl2Chebyshev (-t) m) := by
        ring
      rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by nlinarith)]
    rw [heq2] at habs
    norm_num at habs
    nlinarith

private theorem nilpotent_add_pow_int {N : Matrix (Fin 2) (Fin 2) ℤ} (hN : N * N = 0)
    (s : ℤ) (n : ℕ) :
    (s • (1 : Matrix (Fin 2) (Fin 2) ℤ) + N) ^ n =
      (s ^ n) • 1 + ((n : ℤ) * s ^ (n - 1)) • N := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add, smul_mul_smul_comm, mul_one,
      smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_mul_assoc, hN, smul_zero, add_zero]
    cases n with
    | zero =>
      simp
    | succ k =>
      have hpow : s ^ (k + 1) * s = s ^ (k + 2) := (pow_succ s (k + 1)).symm
      have hcoeff : s ^ (k + 1) + s * (((k + 1 : ℕ) : ℤ) * s ^ k) =
          (((k + 2 : ℕ) : ℤ) * s ^ (k + 1)) := by
        push_cast; rw [pow_succ]; ring
      rw [hpow, add_assoc, smul_smul, show k + 1 - 1 = k by omega,
        show k + 1 + 1 - 1 = k + 1 by omega, ← add_smul, hcoeff]

/-- **Torsion-Freeness of $\Gamma_1(L)$ for Neat Levels $L \ge 4$**: every finite-order element
$\gamma \in \Gamma_1(L)$ ($\gamma^n = 1$ with $n \ge 1$) is the identity matrix $\gamma = 1$.
Hence $Y_1(L)$ has no elliptic fixed points and admits a universal elliptic curve
$\mathcal{E} \to Y_1(L)$ and smooth Kuga–Sato fiber power $W_{k-2}(L) \to X_1(L)$. -/
theorem gamma1_torsionFree_of_four_le {L : ℕ} (hL : 4 ≤ L) {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma1 L) {n : ℕ} (hn : 1 ≤ n) (hpow : A ^ n = 1) :
    A = 1 := by
  set M : Matrix (Fin 2) (Fin 2) ℤ := A.1
  have hMpow : M ^ n = 1 := by
    have := congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ)) hpow
    simpa [M] using this
  have hmem := (CongruenceSubgroup.Gamma1_mem L A).mp hA
  have htr_abs : |M.trace| ≤ 2 := trace_abs_le_two_of_pow_eq_one hn hpow
  have htr_mod : (M.trace : ZMod L) = 2 := by
    rw [Matrix.trace_fin_two, Int.cast_add, hmem.1, hmem.2.1]; norm_num
  have hdvd : (L : ℤ) ∣ (M.trace - 2) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, htr_mod]; norm_num
  have hcases : M.trace = 2 ∨ M.trace = -2 := by
    rcases hdvd with ⟨q, hq⟩
    have htr_lo : -2 ≤ M.trace := (abs_le.mp htr_abs).1
    have htr_hi : M.trace ≤ 2 := (abs_le.mp htr_abs).2
    have hL_int : (4 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq; left; omega
    · by_cases hqneg : q ≤ -1
      · right; nlinarith
      · have hqpos : 1 ≤ q := by omega
        exfalso; nlinarith
  rcases hcases with htr2 | htrneg2
  · let N : Matrix (Fin 2) (Fin 2) ℤ := M - 1
    have hNsq : N * N = 0 := by
      have hch := sl2_cayley_hamilton_int A
      rw [htr2] at hch
      dsimp only [N]
      calc
        (M - 1) * (M - 1) = M ^ 2 - (2 : ℤ) • M + 1 := by
          rw [sq, sub_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one, two_zsmul]; abel
        _ = 0 := by rw [hch]; abel
    have hM_eq : M = (1 : ℤ) • 1 + N := by simp [N]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℤ) + (n : ℤ) • N = 1 := by
      rw [hM_eq, nilpotent_add_pow_int hNsq 1 n, one_pow, one_pow, one_smul, mul_one] at hMpow
      exact hMpow
    have hnN : (n : ℤ) • N = 0 := by
      have := congrArg (· - (1 : Matrix (Fin 2) (Fin 2) ℤ)) h1
      simpa using this
    have hN0 : N = 0 := by
      ext i j
      have hij : (n : ℤ) * N i j = 0 := by simpa using congrFun (congrFun hnN i) j
      exact (mul_eq_zero.mp hij).resolve_left (by omega)
    exact Subtype.ext (sub_eq_zero.mp hN0)
  · exfalso
    let N : Matrix (Fin 2) (Fin 2) ℤ := M + 1
    have hNsq : N * N = 0 := by
      have hch := sl2_cayley_hamilton_int A
      rw [htrneg2] at hch
      dsimp only [N]
      calc
        (M + 1) * (M + 1) = M ^ 2 - (-2 : ℤ) • M + 1 := by
          rw [sq, add_mul, mul_add, mul_add, one_mul, mul_one, mul_one, neg_smul, sub_neg_eq_add,
            two_zsmul]; abel
        _ = 0 := by rw [hch]; abel
    have hM_eq : M = (-1 : ℤ) • 1 + N := by simp [N]
    have hpow' : ((-1 : ℤ) ^ n) • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
        ((n : ℤ) * (-1 : ℤ) ^ (n - 1)) • N = 1 := by
      rw [hM_eq, nilpotent_add_pow_int hNsq (-1) n] at hMpow
      exact hMpow
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hsign : (-1 : ℤ) ^ n = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
      rw [hsign, one_smul] at hpow'
      have hcoeff_ne : (n : ℤ) * (-1 : ℤ) ^ (n - 1) ≠ 0 := by
        apply mul_ne_zero (by omega)
        exact pow_ne_zero _ (by norm_num)
      have hnN : ((n : ℤ) * (-1 : ℤ) ^ (n - 1)) • N = 0 := by
        have := congrArg (· - (1 : Matrix (Fin 2) (Fin 2) ℤ)) hpow'
        simpa using this
      have hN0 : N = 0 := by
        ext i j
        have hij : ((n : ℤ) * (-1 : ℤ) ^ (n - 1)) * N i j = 0 := by
          simpa using congrFun (congrFun hnN i) j
        exact (mul_eq_zero.mp hij).resolve_left hcoeff_ne
      have hM00 : M 0 0 = -1 := by
        have := congrFun (congrFun hN0 0) 0
        simp only [N, Matrix.add_apply, Matrix.one_apply_eq, Matrix.zero_apply] at this
        omega
      have h2zero : ((2 : ℕ) : ZMod L) = 0 := by
        have h1 : (M 0 0 : ZMod L) = 1 := hmem.1
        rw [hM00, Int.cast_neg, Int.cast_one] at h1
        have hsum : (1 : ZMod L) + 1 = 0 := by
          nth_rw 1 [← h1]; exact neg_add_cancel 1
        simpa [one_add_one_eq_two] using hsum
      have h2le := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 L).mp h2zero)
      omega
    · have hsign : (-1 : ℤ) ^ n = -1 := by rw [hk, pow_add, pow_mul]; norm_num
      have hsign1 : (-1 : ℤ) ^ (n - 1) = 1 := by
        rw [hk, Nat.add_sub_cancel, pow_mul]; norm_num
      rw [hsign, hsign1, mul_one, neg_smul, one_smul] at hpow'
      have h2eq : (n : ℤ) • N = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        rw [two_zsmul]
        exact eq_add_of_neg_add_eq hpow'
      have hsq : ((n : ℤ) • N) * ((n : ℤ) • N) = 0 := by
        rw [smul_mul_smul_comm, hNsq, smul_zero]
      rw [h2eq, smul_mul_smul_comm, mul_one] at hsq
      have h00 : (4 : ℤ) = 0 := by simpa using congrFun (congrFun hsq 0) 0
      norm_num at h00

/-- **Sharpness at Level $L = 3$**: $\Gamma_1(3)$ contains the nontrivial order-$3$ elliptic
element $\gamma = \begin{pmatrix} 1 & 1 \\ -3 & -2 \end{pmatrix}$, proving that $L \ge 4$ is
strictly sharp for torsion-freeness of $\Gamma_1(L)$. -/
theorem gamma1_three_has_order_three_torsion :
    ∃ A : SL(2, ℤ), A ∈ CongruenceSubgroup.Gamma1 3 ∧ A ≠ 1 ∧ A ^ 3 = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![-3, -2]]
  have hdet : M.det = 1 := by
    simp [M, Matrix.det_fin_two]
  let g : SL(2, ℤ) := ⟨M, hdet⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma1_mem]
    refine ⟨?_, ?_, ?_⟩
    · change ((1 : ℤ) : ZMod 3) = 1; decide
    · change ((-2 : ℤ) : ZMod 3) = 1; decide
    · change ((-3 : ℤ) : ZMod 3) = 0; decide
  · intro h1
    have h01 := congrFun (congrFun (congrArg Subtype.val h1) 0) 1
    simp [g, M] at h01
  · apply Subtype.ext
    ext i j
    change (M ^ 3) i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
    rw [show M ^ 3 = M * M * M by rw [pow_succ, pow_succ, pow_one]]
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two]

end NeatGamma1

/-! ### 3. Kuga–Sato $(k - 2)$-Fold Fiber-Power Lifting and Lieberman Equivariance -/

section KugaSatoFiberPower

variable {K : Type*} [Field K]

/-- The $m$-fold tensor-power linear endomorphism $A^{\otimes m}$ on
$(H^1(E))^{\otimes m} \cong ((\mathrm{Fin}\,m \to \mathrm{Fin}\,2) \to K)$ attached to a
fiberwise endomorphism $A \in M_2(K)$ on $H^1(E) \cong K^2$:
$$(A^{\otimes m} T)(u) = \sum_{v : \mathrm{Fin}\,m \to \mathrm{Fin}\,2}
  \left(\prod_{i : \mathrm{Fin}\,m} A(u(i), v(i))\right) T(v).$$ -/
@[expose] def tensorPowerEndo (A : Matrix (Fin 2) (Fin 2) K) (m : ℕ) :
    ((Fin m → Fin 2) → K) →ₗ[K] ((Fin m → Fin 2) → K) where
  toFun T u := ∑ v : Fin m → Fin 2, (∏ i : Fin m, A (u i) (v i)) * T v
  map_add' T₁ T₂ := funext fun u ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c T := funext fun u ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring

/-- Pointwise evaluation formula for `tensorPowerEndo`. -/
@[simp] theorem tensorPowerEndo_apply (A : Matrix (Fin 2) (Fin 2) K) (m : ℕ)
    (T : (Fin m → Fin 2) → K) (u : Fin m → Fin 2) :
    tensorPowerEndo A m T u = ∑ v : Fin m → Fin 2, (∏ i : Fin m, A (u i) (v i)) * T v := rfl

/-- Identity law: $(I_2)^{\otimes m} = \mathrm{id}$. -/
@[simp] theorem tensorPowerEndo_one (m : ℕ) :
    tensorPowerEndo (1 : Matrix (Fin 2) (Fin 2) K) m = LinearMap.id := by
  refine LinearMap.ext fun T ↦ funext fun u ↦ ?_
  rw [tensorPowerEndo_apply, LinearMap.id_apply]
  rw [Finset.sum_eq_single u]
  · simp [Matrix.one_apply_eq]
  · intro v _ hvu
    have hex : ∃ i : Fin m, u i ≠ v i := by
      by_contra hall; push Not at hall; exact hvu (funext fun i ↦ (hall i).symm)
    rcases hex with ⟨i, hi⟩
    have h0 : (1 : Matrix (Fin 2) (Fin 2) K) (u i) (v i) = 0 := Matrix.one_apply_ne hi
    have hprod : (∏ j : Fin m, (1 : Matrix (Fin 2) (Fin 2) K) (u j) (v j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0
    rw [hprod, zero_mul]
  · intro hu; exact absurd (Finset.mem_univ u) hu

/-- Scalar homogeneity: $(c \cdot A)^{\otimes m} = c^m \cdot A^{\otimes m}$. -/
theorem tensorPowerEndo_smul (c : K) (A : Matrix (Fin 2) (Fin 2) K) (m : ℕ) :
    tensorPowerEndo (c • A) m = (c ^ m) • tensorPowerEndo A m := by
  refine LinearMap.ext fun T ↦ funext fun u ↦ ?_
  simp only [tensorPowerEndo_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

/-- Functoriality on fiberwise correspondences: $(A B)^{\otimes m} = A^{\otimes m} \circ
B^{\otimes m}$. -/
theorem tensorPowerEndo_mul (A B : Matrix (Fin 2) (Fin 2) K) (m : ℕ) :
    tensorPowerEndo (A * B) m = (tensorPowerEndo A m).comp (tensorPowerEndo B m) := by
  refine LinearMap.ext fun T ↦ funext fun u ↦ ?_
  simp only [tensorPowerEndo_apply, LinearMap.comp_apply, Matrix.mul_apply,
    Finset.mul_sum, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

/-- Equivariant commutation of $A^{\otimes m}$ with the full Lieberman–Scholl wreath group action
`KugaSatoProject.kugaSatoWreathH1Rep` of $\Gamma_m(L)$ on $(H^1)^{\otimes m}$. -/
theorem tensorPowerEndo_comm_wreathRep (A : Matrix (Fin 2) (Fin 2) K) (m L : ℕ)
    (g : LiebermanWreathElem m L) :
    (tensorPowerEndo A m).comp (kugaSatoWreathH1Rep K m L g) =
      (kugaSatoWreathH1Rep K m L g).comp (tensorPowerEndo A m) := by
  refine LinearMap.ext fun T ↦ funext fun u ↦ ?_
  simp only [LinearMap.comp_apply, tensorPowerEndo_apply, kugaSatoWreathH1Rep_apply, Finset.mul_sum]
  let e : (Fin m → Fin 2) ≃ (Fin m → Fin 2) :=
    { toFun := fun v ↦ v ∘ g.perm
      invFun := fun v ↦ v ∘ g.perm.symm
      left_inv := fun v ↦ funext fun i ↦ by simp
      right_inv := fun v ↦ funext fun i ↦ by simp }
  refine Fintype.sum_equiv e
    (fun v ↦ (∏ i : Fin m, A (u i) (v i)) * (((liebermanWreathChar g : ℤ) : K) * T (v ∘ g.perm)))
    (fun w ↦ ((liebermanWreathChar g : ℤ) : K) * ((∏ i : Fin m, A (u (g.perm i)) (w i)) * T w))
    fun v ↦ ?_
  have hprod : (∏ i : Fin m, A (u (g.perm i)) (v (g.perm i))) = ∏ i : Fin m, A (u i) (v i) :=
    Equiv.prod_comp g.perm (fun i ↦ A (u i) (v i))
  change (∏ i : Fin m, A (u i) (v i)) * (((liebermanWreathChar g : ℤ) : K) * T (v ∘ g.perm)) =
    ((liebermanWreathChar g : ℤ) : K) * ((∏ i : Fin m, A (u (g.perm i)) (v (g.perm i))) *
      T (v ∘ g.perm))
  rw [hprod]
  ring

/-- Commutation of $A^{\otimes m}$ with the Lieberman–Scholl wreath projector
`liebermanWreathSymProjector K m L` (= `liebermanKoszulSymProjector K m`) in characteristic zero,
yielding stability of the symmetric-power subrepresentation $\mathrm{Sym}^m(H^1)$. -/
theorem tensorPowerEndo_comm_liebermanSymProjector [CharZero K]
    (A : Matrix (Fin 2) (Fin 2) K) (m L : ℕ) [NeZero L] :
    (tensorPowerEndo A m).comp (liebermanWreathSymProjector K m L) =
      (liebermanWreathSymProjector K m L).comp (tensorPowerEndo A m) ∧
      ∀ T ∈ LinearMap.range (liebermanWreathSymProjector K m L),
        tensorPowerEndo A m T ∈ LinearMap.range (liebermanWreathSymProjector K m L) := by
  have hcomm : (tensorPowerEndo A m).comp (liebermanWreathSymProjector K m L) =
      (liebermanWreathSymProjector K m L).comp (tensorPowerEndo A m) := by
    refine LinearMap.ext fun T ↦ ?_
    have hproj : liebermanWreathSymProjector K m L =
        liebermanCharProjector K (liebermanWreathCharHom m L) (kugaSatoWreathH1Rep K m L) := rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hproj]
    simp only [liebermanCharProjector_apply, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hg := LinearMap.congr_fun (tensorPowerEndo_comm_wreathRep A m L g) T
    simpa [LinearMap.comp_apply] using hg
  refine ⟨hcomm, fun T hT ↦ ?_⟩
  rcases hT with ⟨S, rfl⟩
  exact ⟨tensorPowerEndo A m S, (LinearMap.congr_fun hcomm S).symm⟩

/-- **Kuga–Sato $(k - 2)$-Fold Fiber-Power Frobenius–Verschiebung Relation**: if the fiberwise
Frobenius and Verschiebung matrices $F_{\mathrm{fib}}, V_{\mathrm{fib}} \in M_2(K)$ on $H^1(E)$
satisfy $F_{\mathrm{fib}} V_{\mathrm{fib}} = p I_2 = V_{\mathrm{fib}} F_{\mathrm{fib}}$, then for
every weight $k \ge 2$ and level $L \ge 1$ their $(k - 2)$-fold lifts
$F_{\mathrm{fib}}^{\otimes(k-2)}$ and $V_{\mathrm{fib}}^{\otimes(k-2)}$ commute with the
Lieberman–Scholl projector $\Pi_\varepsilon$ and satisfy
$F_{\mathrm{fib}}^{\otimes(k-2)} \circ V_{\mathrm{fib}}^{\otimes(k-2)} = p^{k-2} \cdot \mathrm{id}
= V_{\mathrm{fib}}^{\otimes(k-2)} \circ F_{\mathrm{fib}}^{\otimes(k-2)}$. -/
theorem kugaSato_fiberPower_frob_verschiebung [CharZero K]
    {F_fib V_fib : Matrix (Fin 2) (Fin 2) K} {p k L : ℕ} [NeZero L]
    (hFV : F_fib * V_fib = (p : K) • 1) (hVF : V_fib * F_fib = (p : K) • 1) :
    let m := k - 2
    (tensorPowerEndo F_fib m).comp (tensorPowerEndo V_fib m) =
        ((p : K) ^ m) • LinearMap.id ∧
      (tensorPowerEndo V_fib m).comp (tensorPowerEndo F_fib m) =
        ((p : K) ^ m) • LinearMap.id ∧
      (tensorPowerEndo F_fib m).comp (liebermanWreathSymProjector K m L) =
        (liebermanWreathSymProjector K m L).comp (tensorPowerEndo F_fib m) ∧
      (tensorPowerEndo V_fib m).comp (liebermanWreathSymProjector K m L) =
        (liebermanWreathSymProjector K m L).comp (tensorPowerEndo V_fib m) := by
  intro m
  have h1 : (tensorPowerEndo F_fib m).comp (tensorPowerEndo V_fib m) =
      ((p : K) ^ m) • LinearMap.id := by
    rw [← tensorPowerEndo_mul, hFV, tensorPowerEndo_smul, tensorPowerEndo_one]
  have h2 : (tensorPowerEndo V_fib m).comp (tensorPowerEndo F_fib m) =
      ((p : K) ^ m) • LinearMap.id := by
    rw [← tensorPowerEndo_mul, hVF, tensorPowerEndo_smul, tensorPowerEndo_one]
  exact ⟨h1, h2, (tensorPowerEndo_comm_liebermanSymProjector F_fib m L).1,
    (tensorPowerEndo_comm_liebermanSymProjector V_fib m L).1⟩

end KugaSatoFiberPower

/-! ### 4. Deligne's Eichler–Shimura Congruence on Scholl-Projected Kuga–Sato Cohomology -/

section DeligneEichlerShimura

/-- Pure-data carrier for the Katz–Mazur $p$-isogeny correspondence operators
$(F_{\mathrm{KS}}, V_{\mathrm{KS}}, T_p, \langle p \rangle)$ acting on a $K$-linear cohomology
module $W$ of weight $k$, neat level $L$, and good prime $p \nmid L$. -/
structure KugaSatoCorrespondence (K W : Type*) [Field K] [AddCommGroup W] [Module K W] where
  /-- Modular weight $k \ge 2$. -/
  weight : ℕ
  /-- Neat modular level $L \ge 4$. -/
  level : ℕ
  /-- Good unramified rational prime $p \nmid L$. -/
  prime : ℕ
  /-- Frobenius correspondence operator $F_{\mathrm{KS}}$ induced by $\Gamma_F$. -/
  frobOp : Module.End K W
  /-- Verschiebung correspondence operator $V_{\mathrm{KS}}$ induced by $\Gamma_V$. -/
  verOp : Module.End K W
  /-- Good-prime Hecke operator $T_p$. -/
  heckeOp : Module.End K W
  /-- Good-prime diamond operator $\langle p \rangle$. -/
  diamondOp : Module.End K W

/-- Extensionality for `KugaSatoCorrespondence`. -/
theorem kugaSatoCorrespondence_ext {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {C₁ C₂ : KugaSatoCorrespondence K W}
    (hw : C₁.weight = C₂.weight) (hl : C₁.level = C₂.level) (hp : C₁.prime = C₂.prime)
    (hf : C₁.frobOp = C₂.frobOp) (hv : C₁.verOp = C₂.verOp) (ht : C₁.heckeOp = C₂.heckeOp)
    (hd : C₁.diamondOp = C₂.diamondOp) : C₁ = C₂ := by
  cases C₁; cases C₂; subst hw hl hp hf hv ht hd; rfl

/-- Coherence predicate encoding the Katz–Mazur $(1, p)$ special-fiber correspondence decomposition
lifted to the $(k - 2)$-fold Kuga–Sato variety $W_{k-2}(L)$ at neat good prime $(L, p, k)$:
- `IsNeatGoodPrimeLevel C.level C.prime C.weight` ($L \ge 4$, $p$ prime, $p \nmid L$, $k \ge 2$);
- Special-fiber correspondence sum $T_p = F_{\mathrm{KS}} + V_{\mathrm{KS}} \circ \langle p
  \rangle$;
- Base-times-fiber Frobenius–Verschiebung degree law
  $V_{\mathrm{KS}} \circ F_{\mathrm{KS}} = p^{k-1} \cdot \mathrm{id} =
  F_{\mathrm{KS}} \circ V_{\mathrm{KS}}$;
- Diamond commutation ($F_{\mathrm{KS}}, V_{\mathrm{KS}}$ commute with $\langle p \rangle$) and
  invertibility $\langle p \rangle \in \mathrm{End}_K(W)^\times$. -/
@[expose] def IsKatzMazurKugaSatoCorrespondence {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] (C : KugaSatoCorrespondence K W) : Prop :=
  IsNeatGoodPrimeLevel C.level C.prime C.weight ∧
    C.heckeOp = C.frobOp + C.verOp * C.diamondOp ∧
    C.verOp * C.frobOp = ((C.prime : K) ^ (C.weight - 1)) • (1 : Module.End K W) ∧
    C.frobOp * C.verOp = ((C.prime : K) ^ (C.weight - 1)) • (1 : Module.End K W) ∧
    C.frobOp * C.diamondOp = C.diamondOp * C.frobOp ∧
    C.verOp * C.diamondOp = C.diamondOp * C.verOp ∧
    IsUnit C.diamondOp

/-- **Deligne's Eichler–Shimura Congruence Relation** derived unconditionally from the Katz–Mazur
$(1, p)$ special-fiber correspondence decomposition:
1. Pairwise commutation of $(F_{\mathrm{KS}}, T_p, \langle p \rangle)$;
2. Deligne's quadratic operator congruence
   $F_{\mathrm{KS}}^2 - T_p \cdot F_{\mathrm{KS}} + p^{k-1} \langle p \rangle = 0$;
3. Symmetric factorization $(T_p - F_{\mathrm{KS}}) F_{\mathrm{KS}} = p^{k-1} \langle p \rangle =
   F_{\mathrm{KS}} (T_p - F_{\mathrm{KS}})$;
4. In characteristic zero, automatic invertibility of $F_{\mathrm{KS}}$ with explicit inverse
   $F_{\mathrm{KS}}^{-1} = p^{-(k-1)} V_{\mathrm{KS}}$ and dual congruence
   $p^{k-1} \langle p \rangle (F_{\mathrm{KS}}^{-1})^2 - T_p F_{\mathrm{KS}}^{-1} + 1 = 0$. -/
theorem deligne_eichlerShimura_congruence {K W : Type*} [Field K] [CharZero K]
    [AddCommGroup W] [Module K W] {C : KugaSatoCorrespondence K W}
    (hC : IsKatzMazurKugaSatoCorrespondence C) :
    let F := C.frobOp
    let V := C.verOp
    let T := C.heckeOp
    let D := C.diamondOp
    let pPow : K := (C.prime : K) ^ (C.weight - 1)
    let Finv : Module.End K W := pPow⁻¹ • V
    (F * T = T * F ∧ F * D = D * F ∧ T * D = D * T) ∧
      F ^ 2 - T * F + pPow • D = 0 ∧
      (T - F) * F = pPow • D ∧
      F * (T - F) = pPow • D ∧
      (Finv * F = 1 ∧ F * Finv = 1 ∧ IsUnit F) ∧
      pPow • (D * Finv ^ 2) - T * Finv + 1 = 0 := by
  intro F V T D pPow Finv
  rcases hC with ⟨hneat, hT, hVF, hFV, hFD, hVD, _⟩
  have hFT : F * T = T * F := by
    dsimp only [F, T]
    rw [hT, mul_add, add_mul, ← mul_assoc, hFV, mul_assoc V D F, ← hFD,
      ← mul_assoc V F D, hVF, smul_mul_assoc]
  have hTD : T * D = D * T := by
    dsimp only [T, D]
    rw [hT, add_mul, mul_add, hFD, ← mul_assoc D V D, ← hVD, mul_assoc]
  have hTF : T * F = F ^ 2 + pPow • D := by
    dsimp only [F, T, D, pPow]
    rw [hT, add_mul, sq, mul_assoc V D F, ← hFD, ← mul_assoc V F D, hVF, smul_mul_assoc, one_mul]
  have hES : F ^ 2 - T * F + pPow • D = 0 := by
    rw [hTF]; abel
  have hfacL : (T - F) * F = pPow • D := by
    rw [sub_mul, hTF, sq]; abel
  have hfacR : F * (T - F) = pPow • D := by
    rw [mul_sub, hFT, hTF, sq]; abel
  have hpPow_ne : pPow ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hneat.2.1.ne_zero)
  have hFinvL : Finv * F = 1 := by
    dsimp only [Finv, F]
    rw [smul_mul_assoc, hVF, smul_smul, inv_mul_cancel₀ hpPow_ne, one_smul]
  have hFinvR : F * Finv = 1 := by
    dsimp only [Finv, F]
    rw [mul_smul_comm, hFV, smul_smul, inv_mul_cancel₀ hpPow_ne, one_smul]
  have hFunit : IsUnit F := ⟨⟨F, Finv, hFinvR, hFinvL⟩, rfl⟩
  have hdual : pPow • (D * Finv ^ 2) - T * Finv + 1 = 0 := by
    have hmul : (F ^ 2 - T * F + pPow • D) * Finv ^ 2 = 0 := by rw [hES, zero_mul]
    have hF2 : F ^ 2 * Finv ^ 2 = 1 := by
      rw [sq, sq, mul_assoc F F (Finv * Finv), ← mul_assoc F Finv Finv, hFinvR, one_mul, hFinvR]
    have hTF2 : T * F * Finv ^ 2 = T * Finv := by
      rw [sq, mul_assoc T F (Finv * Finv), ← mul_assoc F Finv Finv, hFinvR, one_mul]
    rw [add_mul, sub_mul, hF2, hTF2, smul_mul_assoc] at hmul
    rw [← hmul]; abel
  exact ⟨⟨hFT, hFD, hTD⟩, hES, hfacL, hfacR, ⟨hFinvL, hFinvR, hFunit⟩, hdual⟩

/-- Restriction of a `KugaSatoCorrespondence` onto the range `LinearMap.range P` of any commuting
projector $P \in \mathrm{End}_K(W)$ (such as the Scholl–Lieberman parabolic projector). -/
@[expose] def KugaSatoCorrespondence.restrictProjector {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] (C : KugaSatoCorrespondence K W) (P : Module.End K W)
    (hF : C.frobOp * P = P * C.frobOp) (hV : C.verOp * P = P * C.verOp)
    (hT : C.heckeOp * P = P * C.heckeOp) (hD : C.diamondOp * P = P * C.diamondOp) :
    KugaSatoCorrespondence K (LinearMap.range P) where
  weight := C.weight
  level := C.level
  prime := C.prime
  frobOp := C.frobOp.restrict fun _ ⟨y, hy⟩ ↦ ⟨C.frobOp y, hy ▸ (LinearMap.congr_fun hF y).symm⟩
  verOp := C.verOp.restrict fun _ ⟨y, hy⟩ ↦ ⟨C.verOp y, hy ▸ (LinearMap.congr_fun hV y).symm⟩
  heckeOp := C.heckeOp.restrict fun _ ⟨y, hy⟩ ↦ ⟨C.heckeOp y, hy ▸ (LinearMap.congr_fun hT y).symm⟩
  diamondOp := C.diamondOp.restrict
    fun _ ⟨y, hy⟩ ↦ ⟨C.diamondOp y, hy ▸ (LinearMap.congr_fun hD y).symm⟩

/-- **Scholl–Lieberman Projector Descent**: restricting a Katz–Mazur Kuga–Sato correspondence onto
the image of any commuting projector $P \in \mathrm{End}_K(W)$ preserves
`IsKatzMazurKugaSatoCorrespondence` and therefore inherits Deligne's Eichler–Shimura congruence on
the projected cohomology `LinearMap.range P`. -/
theorem restrictProjector_isKatzMazur {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {C : KugaSatoCorrespondence K W} (hC : IsKatzMazurKugaSatoCorrespondence C)
    (P : Module.End K W)
    (hF : C.frobOp * P = P * C.frobOp) (hV : C.verOp * P = P * C.verOp)
    (hD : C.diamondOp * P = P * C.diamondOp) :
    have hT : C.heckeOp * P = P * C.heckeOp := by
      rw [hC.2.1, add_mul, mul_add, hF, mul_assoc, hD, ← mul_assoc, hV, mul_assoc]
    IsKatzMazurKugaSatoCorrespondence (C.restrictProjector P hF hV hT hD) := by
  intro _
  rcases hC with ⟨hneat, hTeq, hVF, hFV, hFD, hVD, hDunit⟩
  have ext_restrict : ∀ {A B : Module.End K (LinearMap.range P)},
      (∀ x : LinearMap.range P, (A x : W) = (B x : W)) → A = B :=
    fun h ↦ LinearMap.ext fun x ↦ Subtype.ext (h x)
  obtain ⟨u, hu⟩ := hDunit
  have hDinv_comm : (↑(u⁻¹) : Module.End K W) * P = P * (↑(u⁻¹) : Module.End K W) := by
    have h1 : (↑(u⁻¹) : Module.End K W) * (C.diamondOp * P) * (↑(u⁻¹) : Module.End K W) =
        (↑(u⁻¹) : Module.End K W) * (P * C.diamondOp) * (↑(u⁻¹) : Module.End K W) := by
      rw [hD]
    rw [← hu] at h1
    exact (by simpa [mul_assoc] using h1 : P * (↑(u⁻¹) : Module.End K W) =
      (↑(u⁻¹) : Module.End K W) * P).symm
  let Dinv : Module.End K (LinearMap.range P) :=
    (↑(u⁻¹) : Module.End K W).restrict fun _ ⟨y, hy⟩ ↦
      ⟨(↑(u⁻¹) : Module.End K W) y, hy ▸ (LinearMap.congr_fun hDinv_comm y).symm⟩
  refine ⟨hneat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ext_restrict fun x ↦ by
      simpa [KugaSatoCorrespondence.restrictProjector] using LinearMap.congr_fun hTeq x.1
  · exact ext_restrict fun x ↦ by
      simpa [KugaSatoCorrespondence.restrictProjector] using LinearMap.congr_fun hVF x.1
  · exact ext_restrict fun x ↦ by
      simpa [KugaSatoCorrespondence.restrictProjector] using LinearMap.congr_fun hFV x.1
  · exact ext_restrict fun x ↦ by
      simpa [KugaSatoCorrespondence.restrictProjector] using LinearMap.congr_fun hFD x.1
  · exact ext_restrict fun x ↦ by
      simpa [KugaSatoCorrespondence.restrictProjector] using LinearMap.congr_fun hVD x.1
  · refine ⟨⟨_, Dinv, ?_, ?_⟩, rfl⟩
    · exact ext_restrict fun x ↦ by
        have hmul : C.diamondOp * (↑(u⁻¹) : Module.End K W) = 1 := hu ▸ u.mul_inv
        simpa [KugaSatoCorrespondence.restrictProjector, Dinv] using LinearMap.congr_fun hmul x.1
    · exact ext_restrict fun x ↦ by
        have hmul : (↑(u⁻¹) : Module.End K W) * C.diamondOp = 1 := hu ▸ u.inv_mul
        simpa [KugaSatoCorrespondence.restrictProjector, Dinv] using LinearMap.congr_fun hmul x.1

/-- Explicit Kuga–Sato tensor-product correspondence on the product cohomology
$B \otimes_K (H^1(E))^{\otimes(k-2)}$ built from a base modular-curve correspondence
$(F_{\mathrm{base}}, V_{\mathrm{base}}, \langle p \rangle_{\mathrm{base}})$ on $B$ and fiber
matrices $(F_{\mathrm{fib}}, V_{\mathrm{fib}}) \in M_2(K)$, with $T_p := F_{\mathrm{KS}} +
V_{\mathrm{KS}} \circ \langle p \rangle$. -/
@[expose] def kugaSatoTensorCorrespondence {K B : Type*} [Field K] [AddCommGroup B] [Module K B]
    (k L p : ℕ) (F_base V_base D_base : Module.End K B)
    (F_fib V_fib : Matrix (Fin 2) (Fin 2) K) :
    KugaSatoCorrespondence K (B ⊗[K] ((Fin (k - 2) → Fin 2) → K)) where
  weight := k
  level := L
  prime := p
  frobOp := TensorProduct.map F_base (tensorPowerEndo F_fib (k - 2))
  verOp := TensorProduct.map V_base (tensorPowerEndo V_fib (k - 2))
  heckeOp := TensorProduct.map F_base (tensorPowerEndo F_fib (k - 2)) +
    (TensorProduct.map V_base (tensorPowerEndo V_fib (k - 2))) *
      (TensorProduct.map D_base LinearMap.id)
  diamondOp := TensorProduct.map D_base LinearMap.id

/-- **Kuga–Sato Tensor-Power & Scholl–Lieberman Projected Eichler–Shimura Theorem**: given any
neat good-prime triple $(L, p, k)$ ($L \ge 4$, $p$ prime, $p \nmid L$, $k \ge 2$), any base-curve
Katz–Mazur correspondence $(F_{\mathrm{base}}, V_{\mathrm{base}},
\langle p \rangle_{\mathrm{base}})$ on $B$ with
$V_{\mathrm{base}} F_{\mathrm{base}} = F_{\mathrm{base}} V_{\mathrm{base}} = p$,
and fiberwise Frobenius/Verschiebung $(F_{\mathrm{fib}}, V_{\mathrm{fib}})$ with
$F_{\mathrm{fib}} V_{\mathrm{fib}} = V_{\mathrm{fib}} F_{\mathrm{fib}} = p I_2$:
1. `kugaSatoTensorCorrespondence` satisfies `IsKatzMazurKugaSatoCorrespondence` with total degree
   $p \cdot p^{k-2} = p^{k-1}$;
2. it commutes with the Lieberman–Scholl projector $\mathrm{id}_B \otimes \Pi_\varepsilon$;
3. its restriction onto the Scholl-projected cohomology
   `LinearMap.range (TensorProduct.map LinearMap.id (liebermanWreathSymProjector K (k - 2) L))`
   satisfies `IsKatzMazurKugaSatoCorrespondence` and Deligne's Eichler–Shimura congruence
   $F_{\mathrm{KS}}^2 - T_p F_{\mathrm{KS}} + p^{k-1} \langle p \rangle = 0$. -/
theorem kugaSatoTensorCorrespondence_deligne_congruence {K B : Type*} [Field K] [CharZero K]
    [AddCommGroup B] [Module K B] {k L p : ℕ} (hneat : IsNeatGoodPrimeLevel L p k)
    {F_base V_base D_base : Module.End K B} {F_fib V_fib : Matrix (Fin 2) (Fin 2) K}
    (hVF_b : V_base * F_base = (p : K) • (1 : Module.End K B))
    (hFV_b : F_base * V_base = (p : K) • (1 : Module.End K B))
    (hFD_b : F_base * D_base = D_base * F_base)
    (hVD_b : V_base * D_base = D_base * V_base)
    (hD_u : IsUnit D_base)
    (hFV_f : F_fib * V_fib = (p : K) • 1)
    (hVF_f : V_fib * F_fib = (p : K) • 1) :
    have _ : NeZero L := ⟨by have := hneat.1; omega⟩
    let C := kugaSatoTensorCorrespondence k L p F_base V_base D_base F_fib V_fib
    let P : Module.End K (B ⊗[K] ((Fin (k - 2) → Fin 2) → K)) :=
      TensorProduct.map LinearMap.id (liebermanWreathSymProjector K (k - 2) L)
    IsKatzMazurKugaSatoCorrespondence C ∧
      (C.frobOp * P = P * C.frobOp ∧ C.verOp * P = P * C.verOp ∧
        C.diamondOp * P = P * C.diamondOp) ∧
      (∃ (hF : C.frobOp * P = P * C.frobOp) (hV : C.verOp * P = P * C.verOp)
          (hT : C.heckeOp * P = P * C.heckeOp) (hD : C.diamondOp * P = P * C.diamondOp),
        let C_scholl := C.restrictProjector P hF hV hT hD
        IsKatzMazurKugaSatoCorrespondence C_scholl ∧
          C_scholl.frobOp ^ 2 - C_scholl.heckeOp * C_scholl.frobOp +
            ((p : K) ^ (k - 1)) • C_scholl.diamondOp = 0) := by
  intro _ C P
  have hfib := kugaSato_fiberPower_frob_verschiebung (K := K) (k := k) (L := L) hFV_f hVF_f
  have hk_exp : (p : K) ^ (k - 2) * (p : K) = (p : K) ^ (k - 1) := by
    have hk2 : 2 ≤ k := hneat.2.2.2
    rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
  have hC_km : IsKatzMazurKugaSatoCorrespondence C := by
    refine ⟨hneat, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · change (TensorProduct.map V_base (tensorPowerEndo V_fib (k - 2))).comp
          (TensorProduct.map F_base (tensorPowerEndo F_fib (k - 2))) = _
      rw [← TensorProduct.map_comp, show V_base.comp F_base = (p : K) • LinearMap.id from hVF_b,
        hfib.2.1]
      apply TensorProduct.ext'
      intro b t
      simp [C, kugaSatoTensorCorrespondence, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        smul_smul, hk_exp]
    · change (TensorProduct.map F_base (tensorPowerEndo F_fib (k - 2))).comp
          (TensorProduct.map V_base (tensorPowerEndo V_fib (k - 2))) = _
      rw [← TensorProduct.map_comp, show F_base.comp V_base = (p : K) • LinearMap.id from hFV_b,
        hfib.1]
      apply TensorProduct.ext'
      intro b t
      simp [C, kugaSatoTensorCorrespondence, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        smul_smul, hk_exp]
    · change (TensorProduct.map F_base (tensorPowerEndo F_fib (k - 2))).comp
          (TensorProduct.map D_base LinearMap.id) =
        (TensorProduct.map D_base LinearMap.id).comp
          (TensorProduct.map F_base (tensorPowerEndo F_fib (k - 2)))
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id,
        LinearMap.id_comp]
      exact congrArg (TensorProduct.map · (tensorPowerEndo F_fib (k - 2))) hFD_b
    · change (TensorProduct.map V_base (tensorPowerEndo V_fib (k - 2))).comp
          (TensorProduct.map D_base LinearMap.id) =
        (TensorProduct.map D_base LinearMap.id).comp
          (TensorProduct.map V_base (tensorPowerEndo V_fib (k - 2)))
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id,
        LinearMap.id_comp]
      exact congrArg (TensorProduct.map · (tensorPowerEndo V_fib (k - 2))) hVD_b
    · rcases hD_u with ⟨u, hu⟩
      refine ⟨⟨C.diamondOp, TensorProduct.map (↑(u⁻¹) : Module.End K B) LinearMap.id, ?_, ?_⟩, rfl⟩
      · change (TensorProduct.map D_base LinearMap.id).comp
            (TensorProduct.map (↑(u⁻¹) : Module.End K B) LinearMap.id) = 1
        rw [← TensorProduct.map_comp, LinearMap.comp_id,
          show D_base.comp (↑(u⁻¹) : Module.End K B) = LinearMap.id from hu ▸ u.mul_inv,
          TensorProduct.map_id]
        rfl
      · change (TensorProduct.map (↑(u⁻¹) : Module.End K B) LinearMap.id).comp
            (TensorProduct.map D_base LinearMap.id) = 1
        rw [← TensorProduct.map_comp, LinearMap.comp_id,
          show (↑(u⁻¹) : Module.End K B).comp D_base = LinearMap.id from hu ▸ u.inv_mul,
          TensorProduct.map_id]
        rfl
  have hF_comm : C.frobOp * P = P * C.frobOp := by
    change (TensorProduct.map F_base (tensorPowerEndo F_fib (k - 2))).comp
        (TensorProduct.map LinearMap.id (liebermanWreathSymProjector K (k - 2) L)) =
      (TensorProduct.map LinearMap.id (liebermanWreathSymProjector K (k - 2) L)).comp
        (TensorProduct.map F_base (tensorPowerEndo F_fib (k - 2)))
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp,
      hfib.2.2.1]
  have hV_comm : C.verOp * P = P * C.verOp := by
    change (TensorProduct.map V_base (tensorPowerEndo V_fib (k - 2))).comp
        (TensorProduct.map LinearMap.id (liebermanWreathSymProjector K (k - 2) L)) =
      (TensorProduct.map LinearMap.id (liebermanWreathSymProjector K (k - 2) L)).comp
        (TensorProduct.map V_base (tensorPowerEndo V_fib (k - 2)))
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp,
      hfib.2.2.2]
  have hD_comm : C.diamondOp * P = P * C.diamondOp := by
    change (TensorProduct.map D_base LinearMap.id).comp
        (TensorProduct.map LinearMap.id (liebermanWreathSymProjector K (k - 2) L)) =
      (TensorProduct.map LinearMap.id (liebermanWreathSymProjector K (k - 2) L)).comp
        (TensorProduct.map D_base LinearMap.id)
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp,
      LinearMap.id_comp, LinearMap.comp_id]
  have hT_comm : C.heckeOp * P = P * C.heckeOp := by
    rw [hC_km.2.1, add_mul, mul_add, hF_comm, mul_assoc, hD_comm, ← mul_assoc, hV_comm, mul_assoc]
  have hScholl : IsKatzMazurKugaSatoCorrespondence
      (C.restrictProjector P hF_comm hV_comm hT_comm hD_comm) :=
    restrictProjector_isKatzMazur hC_km P hF_comm hV_comm hD_comm
  exact ⟨hC_km, ⟨hF_comm, hV_comm, hD_comm⟩,
    ⟨hF_comm, hV_comm, hT_comm, hD_comm, hScholl,
      (deligne_eichlerShimura_congruence hScholl).2.1⟩⟩

/-- Conversion of a `KugaSatoCorrespondence` at prime $p$ into an
`EichlerShimuraRelation.ParabolicHeckeAction` indexed by an auxiliary coefficient prime `q`. -/
@[expose] def KugaSatoCorrespondence.toParabolicHeckeAction {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] (C : KugaSatoCorrespondence K W) (q : ℕ) :
    ParabolicHeckeAction K W where
  weight := C.weight
  level := C.level
  adicPrime := q
  goodPrime := C.prime
  frobenius := C.frobOp
  heckeOp := C.heckeOp
  diamondOp := C.diamondOp

/-- **Bridge to `EichlerShimuraRelation`**: any `KugaSatoCorrespondence` satisfying
`IsKatzMazurKugaSatoCorrespondence` yields `congruenceResidual = 0` and
`IsCommutingHeckeTriple` unconditionally (including crystalline cohomology at $q = p$), and
satisfies `IsEichlerShimuraAction` for every auxiliary prime $q \neq p$. -/
theorem kugaSato_correspondence_to_eichlerShimuraRelation {K W : Type*} [Field K] [CharZero K]
    [AddCommGroup W] [Module K W] {C : KugaSatoCorrespondence K W}
    (hC : IsKatzMazurKugaSatoCorrespondence C) (q : ℕ) :
    let A := C.toParabolicHeckeAction q
    IsCommutingHeckeTriple A ∧
      congruenceResidual A = 0 ∧
      (Nat.Prime q → q ≠ C.prime → IsEichlerShimuraAction A) := by
  intro A
  have hES := deligne_eichlerShimura_congruence hC
  have hcomm : IsCommutingHeckeTriple A := ⟨hES.1.1, hES.1.2.1, hES.1.2.2, hC.2.2.2.2.2.2⟩
  have hres : congruenceResidual A = 0 := hES.2.1
  refine ⟨hcomm, hres, fun hq hne ↦ ⟨hC.1.2.2.2, ?_, hcomm, hres⟩⟩
  rw [isGoodPrime_iff_coprime_ne]
  exact ⟨⟨by change 1 ≤ C.level; have := hC.1.1; omega, hq⟩, hC.1.2.1, hC.1.2.2.1, hne.symm⟩

end DeligneEichlerShimura

end PaperLib.NumberTheory.EulerSystems.Kato.KugaSatoHeckeRealization
