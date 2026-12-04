/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.GeneralizedMatrixAlgebra

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Adapted $g_0$-Diagonal Bases, Diagonal Integrality, and the Ribet GMA

This module formalizes the integral trace and generalized matrix algebra foundations of K. A.
Ribet's lattice construction from *A modular construction of unramified $p$-extensions of
$\mathbb{Q}(\mu_p)$* (Invent. Math. 34, 1976, Section 2, pp. 151--162) and J. Bellaiche and G.
Chenevier, *Families of Galois Representations and Selmer Groups* (Asterisque 324, 2009,
Section 1.5).

## Main definitions and results

* `ribetMapTwistedCocycle`, `ribetMapTwistedH1`, `equivTwistedH1`,
  `ribetMkTwistedH1_eq_zero_iff`: Coefficient functoriality and coboundary vanishing criterion on
  twisted degree-1 group cohomology $H^1(G, N(\chi))$.
* `AdaptedGl2Hom`: $g_0$-adapted $2 \times 2$ group
  representation $\rho : G \to \mathrm{GL}_2(K)$ with integral traces in $R$ and diagonal
  $\rho(g_0) = \mathrm{diag}(d_1, d_2)$ satisfying $d_1 - d_2 \in R^\times$.
* `AdaptedGl2Hom.algebraMap_diagCoord0`,
  `algebraMap_diagCoord1`, `diag_entries_mem_range`, `offDiag_mul_mem_range`:
  **Ribet's Diagonal Integrality Lemma** proving individual diagonal integrality
  $\rho(g)_{00}, \rho(g)_{11} \in R$ and off-diagonal product integrality
  $\rho(g)_{01}\rho(h)_{10} \in R$.
* `ribetUpperModule`, `ribetLowerModule`, `ribetGma`,
  `ribetGmaRep`, `gmaTrace_ribetGmaRep`, `ribetPairIdeal_le_iff`,
  `ribetTotalReducibilityIdeal_eq`: Integral corner $R$-submodules $B, C \subseteq K$ with
  $B \cdot C \subseteq R$ and the resulting $2 \times 2$ generalized matrix algebra and GMA
  representation.
* `zLocThree`, `unipotentDegenerateRep`,
  `unipotentDegenerate_counterexample_three`: Realization of the discrete valuation ring
  $\mathbb{Z}_{(3)} \subset \mathbb{Q}$ and sharpness counterexample showing Ribet's Diagonal
  Integrality Lemma genuinely fails when $d_1 - d_2 \notin R^\times$.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Société Mathématique de France (2009).
* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151–162.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.CongruenceIdeal

open scoped BigOperators

/-- Entrywise equality criterion for $2 \times 2$ matrices. -/
theorem ext_fin2_matrix {α : Type*} {M N : Matrix (Fin 2) (Fin 2) α}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

section CoefficientFunctoriality

variable {S G N N' : Type*} [CommRing S] [Group G]
  [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']

/-- Functorial pushforward $Z^1(G, N(\chi)) \to Z^1(G, N'(\chi))$ of twisted 1-cocycles along an
$S$-linear map $f : N \to N'$. -/
@[expose]
def ribetMapTwistedCocycle (χ : G →* Sˣ) (f : N →ₗ[S] N') :
    TwistedCocycle S G N χ →ₗ[S] TwistedCocycle S G N' χ where
  toFun c :=
    ⟨fun g => f (c.1 g), fun g h => by
      dsimp only
      rw [c.2 g h, map_add, map_smul]⟩
  map_add' c₁ c₂ := Subtype.ext (funext fun g => map_add f (c₁.1 g) (c₂.1 g))
  map_smul' s c := Subtype.ext (funext fun g => map_smul f s (c.1 g))

@[scoped simp]
theorem ribetMapTwistedCocycle_apply (χ : G →* Sˣ) (f : N →ₗ[S] N')
    (c : TwistedCocycle S G N χ) (g : G) :
    (ribetMapTwistedCocycle χ f c).1 g = f (c.1 g) :=
  rfl

/-- Compatibility of `ribetMapTwistedCocycle` with principal 1-coboundaries. -/
theorem ribetMapTwistedCocycle_coboundary (χ : G →* Sˣ) (f : N →ₗ[S] N') (n : N) :
    ribetMapTwistedCocycle χ f (coboundaryMap S G N χ n) = coboundaryMap S G N' χ (f n) := by
  apply Subtype.ext
  funext g
  exact map_smul f (((χ g : Sˣ) : S) - 1) n

/-- Functorial pushforward $H^1(G, N(\chi)) \to H^1(G, N'(\chi))$ in degree-1 twisted group
cohomology along an $S$-linear map $f : N \to N'$. -/
@[expose]
def ribetMapTwistedH1 (χ : G →* Sˣ) (f : N →ₗ[S] N') :
    TwistedH1 S G N χ →ₗ[S] TwistedH1 S G N' χ :=
  Submodule.mapQ (TwistedCoboundary S G N χ) (TwistedCoboundary S G N' χ)
    (ribetMapTwistedCocycle χ f)
    (by
      rintro _ ⟨n, rfl⟩
      exact ⟨f n, (ribetMapTwistedCocycle_coboundary χ f n).symm⟩)

@[scoped simp]
theorem ribetMapTwistedH1_mkTwistedH1 (χ : G →* Sˣ) (f : N →ₗ[S] N')
    (c : TwistedCocycle S G N χ) :
    ribetMapTwistedH1 χ f (mkTwistedH1 (N := N) χ c) =
      mkTwistedH1 (N := N') χ (ribetMapTwistedCocycle χ f c) :=
  rfl

/-- $S$-linear equivalence $H^1(G, N(\chi)) \simeq_S H^1(G, N'(\chi))$ induced by an $S$-linear
equivalence $e : N \simeq_S N'$ of coefficient modules. -/
@[expose]
def equivTwistedH1 (χ : G →* Sˣ) (e : N ≃ₗ[S] N') :
    TwistedH1 S G N χ ≃ₗ[S] TwistedH1 S G N' χ :=
  LinearEquiv.ofLinearMap
    (ribetMapTwistedH1 χ e.toLinearMap)
    (ribetMapTwistedH1 χ e.symm.toLinearMap)
    (LinearMap.ext fun x => by
      refine Submodule.Quotient.induction_on _ x (fun c => ?_)
      change mkTwistedH1 (N := N') χ
        (ribetMapTwistedCocycle χ e.toLinearMap (ribetMapTwistedCocycle χ e.symm.toLinearMap c)) =
          mkTwistedH1 (N := N') χ c
      congr 1
      apply Subtype.ext
      funext g
      exact e.apply_symm_apply (c.1 g))
    (LinearMap.ext fun x => by
      refine Submodule.Quotient.induction_on _ x (fun c => ?_)
      change mkTwistedH1 (N := N) χ
        (ribetMapTwistedCocycle χ e.symm.toLinearMap (ribetMapTwistedCocycle χ e.toLinearMap c)) =
          mkTwistedH1 (N := N) χ c
      congr 1
      apply Subtype.ext
      funext g
      exact e.symm_apply_apply (c.1 g))

/-- Characterization of coboundary vanishing $[c] = 0$ in `TwistedH1`. -/
theorem ribetMkTwistedH1_eq_zero_iff (χ : G →* Sˣ) (c : TwistedCocycle S G N χ) :
    mkTwistedH1 (N := N) χ c = 0 ↔
      ∃ n : N, ∀ g : G, c.1 g = (((χ g : Sˣ) : S) - 1) • n := by
  change Submodule.Quotient.mk (p := TwistedCoboundary S G N χ) c = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun g => ?_⟩
    exact (congr_arg (fun z : TwistedCocycle S G N χ => z.1 g) hn).symm
  · rintro ⟨n, hn⟩
    exact ⟨n, Subtype.ext (funext fun g => (hn g).symm)⟩

end CoefficientFunctoriality

section AdaptedGl2Integrality

/-- A $g_0$-adapted $2 \times 2$ group representation $\rho : G \to \mathrm{GL}_2(K)$ with integral
traces in $R$ and diagonal image $\rho(g_0) = \mathrm{diag}(d_1, d_2)$ whose eigenvalue difference
$d_1 - d_2$ is a unit in $R$ (Ribet, Invent. Math. 34, 1976, Section 2, p. 154). -/
structure AdaptedGl2Hom (R K G : Type*) [CommRing R] [CommRing K] [Algebra R K] [Group G] where
  /-- Underlying $2 \times 2$ matrix representation $\rho : G \to \mathrm{GL}_2(K)$. -/
  rho : G →* Matrix.GeneralLinearGroup (Fin 2) K
  /-- Distinguished element $g_0 \in G$ diagonalizing the adapted basis. -/
  g0 : G
  /-- First integral unit eigenvalue $d_1 \in R^\times$ of $\rho(g_0)$. -/
  d1 : Rˣ
  /-- Second integral unit eigenvalue $d_2 \in R^\times$ of $\rho(g_0)$. -/
  d2 : Rˣ
  /-- Vandermonde separation unit $(d_1 - d_2) \in R^\times$. -/
  sepUnit : Rˣ
  /-- Compatibility $(d_1 - d_2) = \mathrm{sepUnit}$ in $R$. -/
  sepUnit_coe : (sepUnit : R) = (d1 : R) - (d2 : R)
  /-- Diagonalization $\rho(g_0) = \mathrm{diag}(d_1, d_2)$ in $M_2(K)$. -/
  rho_g0 : (rho g0 : Matrix (Fin 2) (Fin 2) K) =
    Matrix.diagonal ![algebraMap R K (d1 : R), algebraMap R K (d2 : R)]
  /-- Integral trace witness $t : G \to R$ lifting $\mathrm{tr}(\rho(g))$. -/
  intTrace : G → R
  /-- Trace integrality $\mathrm{algebraMap}(t(g)) = \mathrm{tr}(\rho(g))$ for all $g \in G$. -/
  algebraMap_intTrace : ∀ g : G,
    algebraMap R K (intTrace g) = Matrix.trace (rho g : Matrix (Fin 2) (Fin 2) K)

variable {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K] [Group G]

/-- Constructs an `AdaptedGl2Hom` from range membership
$\forall g \in G,\, \mathrm{tr}(\rho(g)) \in \mathrm{range}(\mathrm{algebraMap}\;R\;K)$. -/
@[expose]
noncomputable def AdaptedGl2Hom.ofTraceMemRange
    (rho : G →* Matrix.GeneralLinearGroup (Fin 2) K) (g0 : G) (d1 d2 sepUnit : Rˣ)
    (hsep : (sepUnit : R) = (d1 : R) - (d2 : R))
    (hg0 : (rho g0 : Matrix (Fin 2) (Fin 2) K) =
      Matrix.diagonal ![algebraMap R K (d1 : R), algebraMap R K (d2 : R)])
    (htr : ∀ g : G,
      Matrix.trace (rho g : Matrix (Fin 2) (Fin 2) K) ∈ Set.range (algebraMap R K)) :
    AdaptedGl2Hom R K G where
  rho := rho
  g0 := g0
  d1 := d1
  d2 := d2
  sepUnit := sepUnit
  sepUnit_coe := hsep
  rho_g0 := hg0
  intTrace g := (htr g).choose
  algebraMap_intTrace g := (htr g).choose_spec

/-- Explicit upper-left integral coordinate $(d_1 - d_2)^{-1}(t(g_0 g) - d_2 t(g)) \in R$. -/
@[expose]
def AdaptedGl2Hom.diagCoord0 (A : AdaptedGl2Hom R K G) (g : G) : R :=
  ((A.sepUnit⁻¹ : Rˣ) : R) * (A.intTrace (A.g0 * g) - (A.d2 : R) * A.intTrace g)

/-- Explicit lower-right integral coordinate $(d_1 - d_2)^{-1}(d_1 t(g) - t(g_0 g)) \in R$. -/
@[expose]
def AdaptedGl2Hom.diagCoord1 (A : AdaptedGl2Hom R K G) (g : G) : R :=
  ((A.sepUnit⁻¹ : Rˣ) : R) * ((A.d1 : R) * A.intTrace g - A.intTrace (A.g0 * g))

/-- Explicit off-diagonal product coordinate $a_{00}(gh) - a_{00}(g)a_{00}(h) \in R$. -/
@[expose]
def AdaptedGl2Hom.offDiagProdCoord (A : AdaptedGl2Hom R K G) (g h : G) : R :=
  A.diagCoord0 (g * h) - A.diagCoord0 g * A.diagCoord0 h

/-- The formal sum of the two Vandermonde-inverted coordinates recovers `intTrace`. -/
@[scoped simp]
theorem AdaptedGl2Hom.diagCoord0_add_diagCoord1 (A : AdaptedGl2Hom R K G) (g : G) :
    A.diagCoord0 g + A.diagCoord1 g = A.intTrace g := by
  calc
    A.diagCoord0 g + A.diagCoord1 g
        = ((A.sepUnit⁻¹ : Rˣ) : R) * (((A.d1 : R) - (A.d2 : R)) * A.intTrace g) := by
          unfold AdaptedGl2Hom.diagCoord0 AdaptedGl2Hom.diagCoord1
          ring
    _ = (((A.sepUnit⁻¹ : Rˣ) : R) * (A.sepUnit : R)) * A.intTrace g := by
          rw [← A.sepUnit_coe, mul_assoc]
    _ = 1 * A.intTrace g := by rw [Units.inv_mul]
    _ = A.intTrace g := one_mul (A.intTrace g)

/-- Expansion $\mathrm{tr}(\rho(g)) = \rho(g)_{00} + \rho(g)_{11}$ in $K$. -/
theorem AdaptedGl2Hom.trace_rho_eq (A : AdaptedGl2Hom R K G) (g : G) :
    Matrix.trace (A.rho g : Matrix (Fin 2) (Fin 2) K) =
      (A.rho g : Matrix (Fin 2) (Fin 2) K) 0 0 + (A.rho g : Matrix (Fin 2) (Fin 2) K) 1 1 :=
  Matrix.trace_fin_two (A.rho g : Matrix (Fin 2) (Fin 2) K)

/-- Shifted trace identity $\mathrm{tr}(\rho(g_0 g)) = d_1 \rho(g)_{00} + d_2 \rho(g)_{11}$. -/
theorem AdaptedGl2Hom.trace_rho_g0_mul (A : AdaptedGl2Hom R K G) (g : G) :
    Matrix.trace (A.rho (A.g0 * g) : Matrix (Fin 2) (Fin 2) K) =
      algebraMap R K (A.d1 : R) * (A.rho g : Matrix (Fin 2) (Fin 2) K) 0 0 +
        algebraMap R K (A.d2 : R) * (A.rho g : Matrix (Fin 2) (Fin 2) K) 1 1 := by
  rw [map_mul, Matrix.GeneralLinearGroup.coe_mul, A.rho_g0, Matrix.trace_fin_two]
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
  have h10 : (1 : Fin 2) ≠ 0 := one_ne_zero
  rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ h01]
  rw [Matrix.diagonal_apply_ne _ h10, Matrix.diagonal_apply_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add]

/-- **Ribet's Diagonal Integrality Lemma (upper-left entry)**:
`diagCoord0` maps to $\rho(g)_{00}$ under `algebraMap R K`. -/
theorem AdaptedGl2Hom.algebraMap_diagCoord0 (A : AdaptedGl2Hom R K G) (g : G) :
    algebraMap R K (A.diagCoord0 g) = (A.rho g : Matrix (Fin 2) (Fin 2) K) 0 0 := by
  have hlin :
      algebraMap R K (A.intTrace (A.g0 * g) - (A.d2 : R) * A.intTrace g) =
        algebraMap R K (A.sepUnit : R) * (A.rho g : Matrix (Fin 2) (Fin 2) K) 0 0 := by
    rw [map_sub, map_mul, A.algebraMap_intTrace, A.algebraMap_intTrace]
    rw [A.trace_rho_g0_mul, A.trace_rho_eq, A.sepUnit_coe, map_sub]
    ring
  unfold AdaptedGl2Hom.diagCoord0
  rw [map_mul, hlin, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- **Ribet's Diagonal Integrality Lemma (lower-right entry)**:
`diagCoord1` maps to $\rho(g)_{11}$ under `algebraMap R K`. -/
theorem AdaptedGl2Hom.algebraMap_diagCoord1 (A : AdaptedGl2Hom R K G) (g : G) :
    algebraMap R K (A.diagCoord1 g) = (A.rho g : Matrix (Fin 2) (Fin 2) K) 1 1 := by
  have hlin :
      algebraMap R K ((A.d1 : R) * A.intTrace g - A.intTrace (A.g0 * g)) =
        algebraMap R K (A.sepUnit : R) * (A.rho g : Matrix (Fin 2) (Fin 2) K) 1 1 := by
    rw [map_sub, map_mul, A.algebraMap_intTrace, A.algebraMap_intTrace]
    rw [A.trace_rho_g0_mul, A.trace_rho_eq, A.sepUnit_coe, map_sub]
    ring
  unfold AdaptedGl2Hom.diagCoord1
  rw [map_mul, hlin, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- **Ribet's Diagonal Integrality Lemma**: Both individual diagonal entries $\rho(g)_{00}$ and
$\rho(g)_{11}$ belong to $\mathrm{range}(\mathrm{algebraMap}\;R\;K)$ for every $g \in G$. -/
theorem AdaptedGl2Hom.diag_entries_mem_range (A : AdaptedGl2Hom R K G) (g : G) :
    (A.rho g : Matrix (Fin 2) (Fin 2) K) 0 0 ∈ Set.range (algebraMap R K) ∧
      (A.rho g : Matrix (Fin 2) (Fin 2) K) 1 1 ∈ Set.range (algebraMap R K) :=
  ⟨⟨A.diagCoord0 g, A.algebraMap_diagCoord0 g⟩, ⟨A.diagCoord1 g, A.algebraMap_diagCoord1 g⟩⟩

/-- **Ribet's Off-Diagonal Product Identity**: `offDiagProdCoord g h` maps to
$\rho(g)_{01}\rho(h)_{10}$ in $K$. -/
theorem AdaptedGl2Hom.algebraMap_offDiagProdCoord (A : AdaptedGl2Hom R K G) (g h : G) :
    algebraMap R K (A.offDiagProdCoord g h) =
      (A.rho g : Matrix (Fin 2) (Fin 2) K) 0 1 * (A.rho h : Matrix (Fin 2) (Fin 2) K) 1 0 := by
  have hmul :
      (A.rho (g * h) : Matrix (Fin 2) (Fin 2) K) 0 0 =
        (A.rho g : Matrix (Fin 2) (Fin 2) K) 0 0 * (A.rho h : Matrix (Fin 2) (Fin 2) K) 0 0 +
          (A.rho g : Matrix (Fin 2) (Fin 2) K) 0 1 * (A.rho h : Matrix (Fin 2) (Fin 2) K) 1 0 := by
    rw [map_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  unfold AdaptedGl2Hom.offDiagProdCoord
  rw [map_sub, map_mul, A.algebraMap_diagCoord0, A.algebraMap_diagCoord0, A.algebraMap_diagCoord0]
  rw [hmul]
  ring

/-- Every off-diagonal product $\rho(g)_{01}\rho(h)_{10}$ is integral over $R$. -/
theorem AdaptedGl2Hom.offDiag_mul_mem_range (A : AdaptedGl2Hom R K G) (g h : G) :
    (A.rho g : Matrix (Fin 2) (Fin 2) K) 0 1 * (A.rho h : Matrix (Fin 2) (Fin 2) K) 1 0 ∈
      Set.range (algebraMap R K) :=
  ⟨A.offDiagProdCoord g h, A.algebraMap_offDiagProdCoord g h⟩

theorem AdaptedGl2Hom.diagCoord0_one (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) :
    A.diagCoord0 1 = 1 := by
  apply hinj
  rw [A.algebraMap_diagCoord0, map_one, map_one, Matrix.GeneralLinearGroup.coe_one,
    Matrix.one_apply_eq]

theorem AdaptedGl2Hom.diagCoord1_one (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) :
    A.diagCoord1 1 = 1 := by
  apply hinj
  rw [A.algebraMap_diagCoord1, map_one, map_one, Matrix.GeneralLinearGroup.coe_one,
    Matrix.one_apply_eq]

theorem AdaptedGl2Hom.diagCoord0_g0 (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) :
    A.diagCoord0 A.g0 = (A.d1 : R) := by
  apply hinj
  rw [A.algebraMap_diagCoord0, A.rho_g0, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]

theorem AdaptedGl2Hom.diagCoord1_g0 (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) :
    A.diagCoord1 A.g0 = (A.d2 : R) := by
  apply hinj
  rw [A.algebraMap_diagCoord1, A.rho_g0, Matrix.diagonal_apply_eq, Matrix.cons_val_one]
  rfl

theorem AdaptedGl2Hom.diagCoord0_mul (A : AdaptedGl2Hom R K G) (g h : G) :
    A.diagCoord0 (g * h) = A.diagCoord0 g * A.diagCoord0 h + A.offDiagProdCoord g h := by
  unfold AdaptedGl2Hom.offDiagProdCoord
  ring

theorem AdaptedGl2Hom.diagCoord1_mul (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) (g h : G) :
    A.diagCoord1 (g * h) = A.diagCoord1 g * A.diagCoord1 h + A.offDiagProdCoord h g := by
  apply hinj
  rw [map_add, map_mul, A.algebraMap_diagCoord1, A.algebraMap_diagCoord1, A.algebraMap_diagCoord1]
  rw [A.algebraMap_offDiagProdCoord, map_mul, Matrix.GeneralLinearGroup.coe_mul]
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  ring

end AdaptedGl2Integrality

section RibetGma

variable {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K] [Group G]

/-- Upper-right Ribet corner $R$-submodule $B = \mathrm{span}_R\{\rho(g)_{01} \mid g \in G\}$
inside $K$ (Ribet 1976, p. 154). -/
@[expose]
def ribetUpperModule (A : AdaptedGl2Hom R K G) : Submodule R K :=
  Submodule.span R (Set.range fun g : G => (A.rho g : Matrix (Fin 2) (Fin 2) K) 0 1)

/-- Lower-left Ribet corner $R$-submodule $C = \mathrm{span}_R\{\rho(g)_{10} \mid g \in G\}$
inside $K$ (Ribet 1976, p. 154). -/
@[expose]
def ribetLowerModule (A : AdaptedGl2Hom R K G) : Submodule R K :=
  Submodule.span R (Set.range fun g : G => (A.rho g : Matrix (Fin 2) (Fin 2) K) 1 0)

theorem mem_ribetUpperModule_entry (A : AdaptedGl2Hom R K G) (g : G) :
    (A.rho g : Matrix (Fin 2) (Fin 2) K) 0 1 ∈ ribetUpperModule A :=
  Submodule.subset_span ⟨g, rfl⟩

theorem mem_ribetLowerModule_entry (A : AdaptedGl2Hom R K G) (g : G) :
    (A.rho g : Matrix (Fin 2) (Fin 2) K) 1 0 ∈ ribetLowerModule A :=
  Submodule.subset_span ⟨g, rfl⟩

theorem ribetUpperModule_le_iff (A : AdaptedGl2Hom R K G) (S : Submodule R K) :
    ribetUpperModule A ≤ S ↔
      ∀ g : G, (A.rho g : Matrix (Fin 2) (Fin 2) K) 0 1 ∈ S := by
  rw [ribetUpperModule, Submodule.span_le, Set.range_subset_iff]
  exact Iff.rfl

theorem ribetUpperModule_eq_bot_iff (A : AdaptedGl2Hom R K G) :
    ribetUpperModule A = ⊥ ↔
      ∀ g : G, (A.rho g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
  rw [← le_bot_iff, ribetUpperModule_le_iff]
  simp only [Submodule.mem_bot]

/-- **Submodule Product Integrality ($B \cdot C \subseteq R$)**: Every product $b \cdot c$ with
$b \in B$ and $c \in C$ lies in the embedded image $\mathrm{range}(\mathrm{algebraMap}\;R\;K)$. -/
theorem ribetUpper_mul_lower_mem_range (A : AdaptedGl2Hom R K G) {b c : K}
    (hb : b ∈ ribetUpperModule A) (hc : c ∈ ribetLowerModule A) :
    b * c ∈ LinearMap.range (Algebra.linearMap R K) := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨g, rfl⟩
    induction hc using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨h, rfl⟩
      exact ⟨A.offDiagProdCoord g h, A.algebraMap_offDiagProdCoord g h⟩
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul r y _ ih =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r ih
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul r x _ ih =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r ih

/-- Indexed family of $2 \times 2$ corner $R$-submodules of $K$ with diagonal $R$ and off-diagonal
corners $(B, C)$. -/
@[expose]
def ribetCornerSubmodule (A : AdaptedGl2Hom R K G) (i j : Fin 2) : Submodule R K :=
  if i = 0 then
    if j = 0 then LinearMap.range (Algebra.linearMap R K) else ribetUpperModule A
  else
    if j = 0 then ribetLowerModule A else LinearMap.range (Algebra.linearMap R K)

@[scoped simp]
theorem ribetCornerSubmodule_zero_zero (A : AdaptedGl2Hom R K G) :
    ribetCornerSubmodule A 0 0 = LinearMap.range (Algebra.linearMap R K) :=
  rfl

@[scoped simp]
theorem ribetCornerSubmodule_zero_one (A : AdaptedGl2Hom R K G) :
    ribetCornerSubmodule A 0 1 = ribetUpperModule A :=
  rfl

@[scoped simp]
theorem ribetCornerSubmodule_one_zero (A : AdaptedGl2Hom R K G) :
    ribetCornerSubmodule A 1 0 = ribetLowerModule A :=
  rfl

@[scoped simp]
theorem ribetCornerSubmodule_one_one (A : AdaptedGl2Hom R K G) :
    ribetCornerSubmodule A 1 1 = LinearMap.range (Algebra.linearMap R K) :=
  rfl

theorem ribetCornerSubmodule_diag (A : AdaptedGl2Hom R K G) (i : Fin 2) :
    ribetCornerSubmodule A i i = LinearMap.range (Algebra.linearMap R K) := by
  fin_cases i
  · rfl
  · rfl

/-- Closure of `ribetCornerSubmodule` under multiplication $M_{ij} \cdot M_{jk} \subseteq M_{ik}$
in $K$. -/
theorem ribetCorner_mul_mem (A : AdaptedGl2Hom R K G) (i j k : Fin 2)
    (x : ribetCornerSubmodule A i j) (y : ribetCornerSubmodule A j k) :
    (x : K) * (y : K) ∈ ribetCornerSubmodule A i k := by
  have hx := x.2
  have hy := y.2
  fin_cases i
  · fin_cases j
    · fin_cases k
      · rcases hx with ⟨r₁, hr₁⟩
        rcases hy with ⟨r₂, hr₂⟩
        refine ⟨r₁ * r₂, ?_⟩
        change algebraMap R K (r₁ * r₂) = (x : K) * (y : K)
        rw [map_mul]
        exact congr_arg₂ (· * ·) hr₁ hr₂
      · rcases hx with ⟨r, hr⟩
        change (x : K) * (y : K) ∈ ribetUpperModule A
        rw [← hr]
        change algebraMap R K r * (y : K) ∈ ribetUpperModule A
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ r hy
    · fin_cases k
      · exact ribetUpper_mul_lower_mem_range A hx hy
      · rcases hy with ⟨r, hr⟩
        change (x : K) * (y : K) ∈ ribetUpperModule A
        rw [← hr, mul_comm]
        change algebraMap R K r * (x : K) ∈ ribetUpperModule A
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ r hx
  · fin_cases j
    · fin_cases k
      · rcases hy with ⟨r, hr⟩
        change (x : K) * (y : K) ∈ ribetLowerModule A
        rw [← hr, mul_comm]
        change algebraMap R K r * (x : K) ∈ ribetLowerModule A
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ r hx
      · rw [mul_comm]
        exact ribetUpper_mul_lower_mem_range A hy hx
    · fin_cases k
      · rcases hx with ⟨r, hr⟩
        change (x : K) * (y : K) ∈ ribetLowerModule A
        rw [← hr]
        change algebraMap R K r * (y : K) ∈ ribetLowerModule A
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ r hy
      · rcases hx with ⟨r₁, hr₁⟩
        rcases hy with ⟨r₂, hr₂⟩
        refine ⟨r₁ * r₂, ?_⟩
        change algebraMap R K (r₁ * r₂) = (x : K) * (y : K)
        rw [map_mul]
        exact congr_arg₂ (· * ·) hr₁ hr₂

/-- Bilinear corner multiplication map for the Ribet GMA. -/
@[expose]
def ribetCornerMulMap (A : AdaptedGl2Hom R K G) (i j k : Fin 2) :
    ribetCornerSubmodule A i j →ₗ[R]
      ribetCornerSubmodule A j k →ₗ[R] ribetCornerSubmodule A i k where
  toFun x :=
    { toFun := fun y => ⟨(x : K) * (y : K), ribetCorner_mul_mem A i j k x y⟩
      map_add' := fun y₁ y₂ => Subtype.ext (mul_add (x : K) (y₁ : K) (y₂ : K))
      map_smul' := fun r y => Subtype.ext (mul_smul_comm r (x : K) (y : K)) }
  map_add' x₁ x₂ := LinearMap.ext fun y => Subtype.ext (add_mul (x₁ : K) (x₂ : K) (y : K))
  map_smul' r x := LinearMap.ext fun y => Subtype.ext (smul_mul_assoc r (x : K) (y : K))

/-- $R$-linear identification of each diagonal corner `ribetCornerSubmodule A i i` with $R$. -/
@[expose]
noncomputable def ribetDiagEquiv (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) (i : Fin 2) :
    ribetCornerSubmodule A i i ≃ₗ[R] R :=
  (LinearEquiv.ofEq (ribetCornerSubmodule A i i) (LinearMap.range (Algebra.linearMap R K))
    (ribetCornerSubmodule_diag A i)).trans
    (LinearEquiv.ofInjective (Algebra.linearMap R K) hinj).symm

@[scoped simp]
theorem coe_ribetDiagEquiv_symm (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) (i : Fin 2) (c : R) :
    (((ribetDiagEquiv A hinj i).symm c : ribetCornerSubmodule A i i) : K) =
      algebraMap R K c := by
  fin_cases i
  · rfl
  · rfl

theorem algebraMap_ribetDiagEquiv (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) (i : Fin 2)
    (x : ribetCornerSubmodule A i i) :
    algebraMap R K (ribetDiagEquiv A hinj i x) = (x : K) := by
  rw [← coe_ribetDiagEquiv_symm A hinj i (ribetDiagEquiv A hinj i x)]
  rw [LinearEquiv.symm_apply_apply]

/-- The genuine $2 \times 2$ **Ribet Generalized Matrix Algebra**
$\begin{pmatrix} R & B \\ C & R \end{pmatrix} \subseteq M_2(K)$ attached to a $g_0$-adapted
representation with integral traces (Bellaiche--Chenevier, Section 1.5). -/
@[expose]
noncomputable def ribetGma (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) :
    GenMatrixAlgebra R 2 (fun i j => ribetCornerSubmodule A i j) where
  mulMap := ribetCornerMulMap A
  diagEquiv := ribetDiagEquiv A hinj
  mul_diag_left i j c x := by
    apply Subtype.ext
    change (((ribetDiagEquiv A hinj i).symm c : ribetCornerSubmodule A i i) : K) * (x : K) =
      c • (x : K)
    rw [coe_ribetDiagEquiv_symm, Algebra.smul_def]
  mul_diag_right i j x c := by
    apply Subtype.ext
    change (x : K) * (((ribetDiagEquiv A hinj j).symm c : ribetCornerSubmodule A j j) : K) =
      c • (x : K)
    rw [coe_ribetDiagEquiv_symm, mul_comm, Algebra.smul_def]
  diagEquiv_mul i a b := by
    apply hinj
    rw [map_mul, algebraMap_ribetDiagEquiv, algebraMap_ribetDiagEquiv, algebraMap_ribetDiagEquiv]
    rfl
  mulMap_assoc _ _ _ _ a b c := Subtype.ext (mul_assoc (a : K) (b : K) (c : K))
  trace_symm i j a b := by
    apply hinj
    rw [algebraMap_ribetDiagEquiv, algebraMap_ribetDiagEquiv]
    exact mul_comm (a : K) (b : K)

@[scoped simp]
theorem ribetGma_diagEquiv (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) :
    (ribetGma A hinj).diagEquiv = ribetDiagEquiv A hinj :=
  rfl

@[scoped simp]
theorem ribetGma_mulMap (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) :
    (ribetGma A hinj).mulMap = ribetCornerMulMap A :=
  rfl

/-- Every matrix entry $\rho(g)_{ij}$ belongs to the corresponding Ribet corner submodule. -/
theorem mem_ribetCornerSubmodule_entry (A : AdaptedGl2Hom R K G) (g : G) (i j : Fin 2) :
    (A.rho g : Matrix (Fin 2) (Fin 2) K) i j ∈ ribetCornerSubmodule A i j := by
  fin_cases i
  · fin_cases j
    · exact ⟨A.diagCoord0 g, A.algebraMap_diagCoord0 g⟩
    · exact mem_ribetUpperModule_entry A g
  · fin_cases j
    · exact mem_ribetLowerModule_entry A g
    · exact ⟨A.diagCoord1 g, A.algebraMap_diagCoord1 g⟩

/-- Canonical GMA group representation $\rho : G \to \mathrm{ribetGma}$ factoring $\rho$ through
the integral Ribet GMA. -/
@[expose]
noncomputable def ribetGmaRep (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) :
    GmaRepHom (ribetGma A hinj) G where
  rho g := ⟨fun i j => ⟨(A.rho g : Matrix (Fin 2) (Fin 2) K) i j,
    mem_ribetCornerSubmodule_entry A g i j⟩⟩
  rho_one := by
    ext i j
    change (A.rho 1 : Matrix (Fin 2) (Fin 2) K) i j =
      ((gmaOne (ribetGma A hinj)).entry i j : K)
    rw [map_one, Matrix.GeneralLinearGroup.coe_one]
    fin_cases i
    · fin_cases j
      · change (1 : Matrix (Fin 2) (Fin 2) K) 0 0 =
          (((ribetDiagEquiv A hinj 0).symm 1 : ribetCornerSubmodule A 0 0) : K)
        rw [Matrix.one_apply_eq, coe_ribetDiagEquiv_symm, map_one]
      · have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
        change (1 : Matrix (Fin 2) (Fin 2) K) 0 1 = 0
        exact Matrix.one_apply_ne h01
    · fin_cases j
      · have h10 : (1 : Fin 2) ≠ 0 := one_ne_zero
        change (1 : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
        exact Matrix.one_apply_ne h10
      · change (1 : Matrix (Fin 2) (Fin 2) K) 1 1 =
          (((ribetDiagEquiv A hinj 1).symm 1 : ribetCornerSubmodule A 1 1) : K)
        rw [Matrix.one_apply_eq, coe_ribetDiagEquiv_symm, map_one]
  rho_mul g h := by
    ext i k
    change (A.rho (g * h) : Matrix (Fin 2) (Fin 2) K) i k =
      ((∑ j : Fin 2, (ribetGma A hinj).mulMap i j k
        ⟨(A.rho g : Matrix (Fin 2) (Fin 2) K) i j, mem_ribetCornerSubmodule_entry A g i j⟩
        ⟨(A.rho h : Matrix (Fin 2) (Fin 2) K) j k, mem_ribetCornerSubmodule_entry A h j k⟩ :
          ribetCornerSubmodule A i k) : K)
    rw [map_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [Fin.sum_univ_two, Submodule.coe_add]
    rfl

/-- Compatibility $\mathcal{T}(\rho_{\mathrm{GMA}}(g)) = t(g)$ of the GMA trace with the integral
matrix trace. -/
theorem gmaTrace_ribetGmaRep (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) (g : G) :
    gmaTrace (ribetGma A hinj) ((ribetGmaRep A hinj).rho g) = A.intTrace g := by
  change ∑ i : Fin 2, (ribetGma A hinj).diagEquiv i (((ribetGmaRep A hinj).rho g).entry i i) =
    A.intTrace g
  rw [Fin.sum_univ_two]
  have h0 : (ribetGma A hinj).diagEquiv 0 (((ribetGmaRep A hinj).rho g).entry 0 0) =
      A.diagCoord0 g := by
    apply hinj
    rw [ribetGma_diagEquiv, algebraMap_ribetDiagEquiv, A.algebraMap_diagCoord0]
    rfl
  have h1 : (ribetGma A hinj).diagEquiv 1 (((ribetGmaRep A hinj).rho g).entry 1 1) =
      A.diagCoord1 g := by
    apply hinj
    rw [ribetGma_diagEquiv, algebraMap_ribetDiagEquiv, A.algebraMap_diagCoord1]
    rfl
  rw [h0, h1, A.diagCoord0_add_diagCoord1]

private theorem exists_mem_ideal_algebraMap_eq_mul (A : AdaptedGl2Hom R K G) (m : Ideal R)
    (hprod : ∀ g h : G, A.offDiagProdCoord g h ∈ m) {u v : K}
    (hu : u ∈ ribetUpperModule A) (hv : v ∈ ribetLowerModule A) :
    ∃ r ∈ m, algebraMap R K r = u * v := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨g, rfl⟩
    induction hv using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨h, rfl⟩
      exact ⟨A.offDiagProdCoord g h, hprod g h, A.algebraMap_offDiagProdCoord g h⟩
    | zero => exact ⟨0, m.zero_mem, by rw [map_zero, mul_zero]⟩
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨r₁, hr₁, eq₁⟩
      rcases ih₂ with ⟨r₂, hr₂, eq₂⟩
      exact ⟨r₁ + r₂, m.add_mem hr₁ hr₂, by rw [map_add, eq₁, eq₂, mul_add]⟩
    | smul s y _ ih =>
      rcases ih with ⟨r, hr, eqr⟩
      exact ⟨s * r, m.mul_mem_left s hr, by rw [map_mul, eqr, mul_smul_comm, Algebra.smul_def]⟩
  | zero => exact ⟨0, m.zero_mem, by rw [map_zero, zero_mul]⟩
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨r₁, hr₁, eq₁⟩
    rcases ih₂ with ⟨r₂, hr₂, eq₂⟩
    exact ⟨r₁ + r₂, m.add_mem hr₁ hr₂, by rw [map_add, eq₁, eq₂, add_mul]⟩
  | smul s x _ ih =>
    rcases ih with ⟨r, hr, eqr⟩
    exact ⟨s * r, m.mul_mem_left s hr, by rw [map_mul, eqr, smul_mul_assoc, Algebra.smul_def]⟩

/-- Explicit characterization of `pairIdeal 0 1 ≤ m` in terms of generator off-diagonal products
$\rho(g)_{01}\rho(h)_{10} \in m$. -/
theorem ribetPairIdeal_le_iff (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) (m : Ideal R) :
    (ribetGma A hinj).pairIdeal 0 1 ≤ m ↔ ∀ g h : G, A.offDiagProdCoord g h ∈ m := by
  constructor
  · intro hm g h
    let b : ribetCornerSubmodule A 0 1 :=
      ⟨(A.rho g : Matrix (Fin 2) (Fin 2) K) 0 1, mem_ribetUpperModule_entry A g⟩
    let c : ribetCornerSubmodule A 1 0 :=
      ⟨(A.rho h : Matrix (Fin 2) (Fin 2) K) 1 0, mem_ribetLowerModule_entry A h⟩
    have hmem := hm ((ribetGma A hinj).mul_mem_pairIdeal 0 1 b c)
    have heq : (ribetGma A hinj).diagEquiv 0 ((ribetGma A hinj).mulMap 0 1 0 b c) =
        A.offDiagProdCoord g h := by
      apply hinj
      rw [ribetGma_diagEquiv, algebraMap_ribetDiagEquiv, A.algebraMap_offDiagProdCoord]
      rfl
    rwa [heq] at hmem
  · intro hprod
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨b, c⟩, rfl⟩
    dsimp only
    rcases exists_mem_ideal_algebraMap_eq_mul A m hprod b.2 c.2 with ⟨r, hrm, hr_eq⟩
    have heq : (ribetGma A hinj).diagEquiv 0 ((ribetGma A hinj).mulMap 0 1 0 b c) = r := by
      apply hinj
      rw [ribetGma_diagEquiv, algebraMap_ribetDiagEquiv, hr_eq]
      rfl
    rwa [heq]

/-- For the $2 \times 2$ Ribet GMA, the total reducibility ideal equals the single off-diagonal
pairing ideal `pairIdeal 0 1`. -/
theorem ribetTotalReducibilityIdeal_eq (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) :
    (ribetGma A hinj).totalReducibilityIdeal = (ribetGma A hinj).pairIdeal 0 1 := by
  apply le_antisymm
  · refine iSup_le (fun i => iSup_le (fun j => iSup_le (fun hij => ?_)))
    fin_cases i
    · fin_cases j
      · exact False.elim (hij rfl)
      · exact le_rfl
    · fin_cases j
      · change (ribetGma A hinj).pairIdeal 1 0 ≤ (ribetGma A hinj).pairIdeal 0 1
        rw [(ribetGma A hinj).pairIdeal_symm 1 0]
      · exact False.elim (hij rfl)
  · have h01 : (id (0 : Fin 2)) ≠ id 1 := zero_ne_one
    exact le_iSup_of_le 0 (le_iSup_of_le 1 (le_iSup_of_le h01 le_rfl))

end RibetGma

section ZLocThreeAndEigenvalueSharpness

/-- The prime ideal $(3) \subset \mathbb{Z}$. -/
@[expose]
def threePrimeIdeal : Ideal ℤ :=
  Ideal.span {(3 : ℤ)}

scoped instance instIsPrimeThreePrimeIdeal : threePrimeIdeal.IsPrime := by
  rw [threePrimeIdeal, Ideal.span_singleton_prime (by norm_num)]
  exact Int.prime_three

/-- The DVR $\mathbb{Z}_{(3)} \subset \mathbb{Q}$ realized as a subalgebra of $\mathbb{Q}$. -/
noncomputable abbrev zLocThree : Type :=
  Localization.subalgebra.ofField ℚ threePrimeIdeal.primeCompl
    threePrimeIdeal.primeCompl_le_nonZeroDivisors

scoped instance instIsLocalRingZLocThree : IsLocalRing zLocThree :=
  IsLocalization.AtPrime.isLocalRing zLocThree threePrimeIdeal

scoped instance instIsDvrZLocThree : IsDiscreteValuationRing zLocThree := by
  have hne : threePrimeIdeal ≠ ⊥ := by
    rw [threePrimeIdeal, ne_eq, Ideal.span_singleton_eq_bot]
    norm_num
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hne zLocThree

/-- Injectivity of `algebraMap zLocThree ℚ`. -/
theorem zLocThree_algebraMap_injective : Function.Injective (algebraMap zLocThree ℚ) :=
  fun _ _ h => Subtype.ext h

theorem mem_zLocThree_of_int_div (a s : ℤ) (hs : ¬ ((3 : ℤ) ∣ s)) :
    ((a : ℚ) / (s : ℚ)) ∈
      Localization.subalgebra.ofField ℚ threePrimeIdeal.primeCompl
        threePrimeIdeal.primeCompl_le_nonZeroDivisors := by
  have hs_mem : s ∈ threePrimeIdeal.primeCompl := by
    change s ∉ Ideal.span {(3 : ℤ)}
    rwa [Ideal.mem_span_singleton]
  exact ⟨a, s, hs_mem, div_eq_mul_inv (a : ℚ) (s : ℚ)⟩

/-- Membership of the uniformizer $3$ in the maximal ideal of $\mathbb{Z}_{(3)}$. -/
theorem three_mem_maximalIdeal_zLocThree :
    (3 : zLocThree) ∈ IsLocalRing.maximalIdeal zLocThree := by
  have hmap : algebraMap ℤ zLocThree 3 ∈ IsLocalRing.maximalIdeal zLocThree := by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff zLocThree threePrimeIdeal 3]
    exact Ideal.mem_span_singleton_self 3
  simpa only [map_ofNat] using hmap

/-- Unit $2 \in \mathbb{Z}_{(3)}^\times$ separating eigenvalues $1$ and $-1$ modulo $3$. -/
@[expose]
noncomputable def zLocThreeTwoUnit : zLocThreeˣ where
  val := ⟨2, by
    simpa only [Int.cast_two, Int.cast_one, div_one] using
      mem_zLocThree_of_int_div 2 1 (by norm_num)⟩
  inv := ⟨1 / 2, by
    simpa only [Int.cast_one, Int.cast_two] using
      mem_zLocThree_of_int_div 1 2 (by norm_num)⟩
  val_inv := Subtype.ext (by norm_num)
  inv_val := Subtype.ext (by norm_num)

theorem zLocThreeTwoUnit_eq_one_sub_neg_one :
    (zLocThreeTwoUnit : zLocThree) =
      ((1 : zLocThreeˣ) : zLocThree) - ((-1 : zLocThreeˣ) : zLocThree) := by
  apply Subtype.ext
  change (2 : ℚ) = 1 - (-1)
  norm_num

/-- Matrix $\begin{pmatrix} 1 + n/p & n/p \\ -n/p & 1 - n/p \end{pmatrix}$ of trace $2$ and
determinant $1$ in $M_2(\mathbb{Q})$. -/
@[expose]
def unipotentDegenerateMat (p : ℕ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![1 + (n : ℚ) / (p : ℚ), (n : ℚ) / (p : ℚ)],
    ![-(n : ℚ) / (p : ℚ), 1 - (n : ℚ) / (p : ℚ)]]

theorem unipotentDegenerateMat_zero (p : ℕ) :
    unipotentDegenerateMat p 0 = 1 :=
  ext_fin2_matrix
    (by norm_num [unipotentDegenerateMat])
    (by norm_num [unipotentDegenerateMat])
    (by norm_num [unipotentDegenerateMat])
    (by norm_num [unipotentDegenerateMat])

theorem unipotentDegenerateMat_mul (p : ℕ) (m n : ℤ) :
    unipotentDegenerateMat p m * unipotentDegenerateMat p n =
      unipotentDegenerateMat p (m + n) :=
  ext_fin2_matrix
    (by
      simp only [unipotentDegenerateMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add]
      ring)
    (by
      simp only [unipotentDegenerateMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add]
      ring)
    (by
      simp only [unipotentDegenerateMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add]
      ring)
    (by
      simp only [unipotentDegenerateMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add]
      ring)

/-- Unipotent degenerate family $\mathrm{ofAdd}(n) \mapsto
\begin{pmatrix} 1 + n/p & n/p \\ -n/p & 1 - n/p \end{pmatrix}$ in $\mathrm{GL}_2(\mathbb{Q})$
witnessing the failure of Ribet's Diagonal Integrality Lemma when $d_1 = d_2 = 1$. -/
@[expose]
def unipotentDegenerateRep (p : ℕ) :
    Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℚ where
  toFun g :=
    let n : ℤ := Multiplicative.toAdd g
    { val := unipotentDegenerateMat p n
      inv := unipotentDegenerateMat p (-n)
      val_inv := by rw [unipotentDegenerateMat_mul, add_neg_cancel, unipotentDegenerateMat_zero]
      inv_val := by rw [unipotentDegenerateMat_mul, neg_add_cancel, unipotentDegenerateMat_zero] }
  map_one' := Units.ext (unipotentDegenerateMat_zero p)
  map_mul' g h := Units.ext (unipotentDegenerateMat_mul p
    (Multiplicative.toAdd g) (Multiplicative.toAdd h)).symm

private theorem not_mem_range_zLocThree_div_three (a : ℤ) (ha : ¬ ((3 : ℤ) ∣ a)) :
    ((a : ℚ) / 3) ∉ Set.range (algebraMap zLocThree ℚ) := by
  rintro ⟨⟨val, ⟨b, s, hs, hq⟩⟩, heq⟩
  have hval : val = (a : ℚ) / 3 := heq
  rw [hval] at hq
  have hs_not_dvd : ¬ ((3 : ℤ) ∣ s) := by
    intro hdvd
    apply hs
    change s ∈ Ideal.span {(3 : ℤ)}
    rwa [Ideal.mem_span_singleton]
  have hs_ne : (s : ℚ) ≠ 0 := by
    intro hs0
    apply hs_not_dvd
    rw [Int.cast_eq_zero.mp hs0]
    exact dvd_zero 3
  have hclear : (a * s : ℤ) = 3 * b := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hmul := congr_arg (fun z : ℚ => 3 * (s : ℚ) * z) hq
    dsimp only [algebraMap_int_eq, eq_intCast] at hmul
    calc
      (a : ℚ) * (s : ℚ) = 3 * (s : ℚ) * ((a : ℚ) / 3) := by ring
      _ = 3 * (s : ℚ) * ((b : ℚ) * (s : ℚ)⁻¹) := hmul
      _ = 3 * (b : ℚ) * ((s : ℚ) * (s : ℚ)⁻¹) := by ring
      _ = 3 * (b : ℚ) := by rw [mul_inv_cancel₀ hs_ne, mul_one]
  rcases Int.prime_three.dvd_or_dvd ⟨b, hclear⟩ with h3a | h3s
  · exact ha h3a
  · exact hs_not_dvd h3s

/-- **Sharpness of $d_1 - d_2 \in R^\times$ in Ribet's Diagonal Integrality Lemma**:
For `unipotentDegenerateRep 3`, $\rho(1) = \mathrm{diag}(1, 1)$ has $d_1 = d_2 = 1 \in
\mathbb{Z}_{(3)}^\times$ with $d_1 - d_2 = 0 \notin \mathbb{Z}_{(3)}^\times$, and every element of
$\mathrm{Multiplicative}\;\mathbb{Z}$ has integral trace $2 \in \mathbb{Z}_{(3)}$, yet at
$g = \mathrm{ofAdd}(1)$ both diagonal entries $1 + 1/3 = 4/3$ and $1 - 1/3 = 2/3$ and the
off-diagonal product $-1/9$ fail to lie in $\mathbb{Z}_{(3)}$. -/
theorem unipotentDegenerate_counterexample_three :
    let ρ := unipotentDegenerateRep 3
    (ρ 1 : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.diagonal ![1, 1] ∧
      ¬ IsUnit ((1 : zLocThree) - 1) ∧
      (∀ g : Multiplicative ℤ,
        Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) ℚ) ∈ Set.range (algebraMap zLocThree ℚ)) ∧
      (ρ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 ∉
        Set.range (algebraMap zLocThree ℚ) ∧
      (ρ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℚ) 1 1 ∉
        Set.range (algebraMap zLocThree ℚ) ∧
      (ρ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℚ) 0 1 *
        (ρ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 ∉
        Set.range (algebraMap zLocThree ℚ) := by
  intro ρ
  have h1 : (ρ 1 : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.diagonal ![1, 1] := by
    rw [map_one, Matrix.GeneralLinearGroup.coe_one]
    exact ext_fin2_matrix rfl rfl rfl rfl
  have hnot_unit : ¬ IsUnit ((1 : zLocThree) - 1) := by
    rw [sub_self]
    exact not_isUnit_zero
  have htr : ∀ g : Multiplicative ℤ,
      Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) ℚ) ∈ Set.range (algebraMap zLocThree ℚ) := by
    intro g
    refine ⟨2, ?_⟩
    rw [map_ofNat, Matrix.trace_fin_two]
    change (2 : ℚ) = (1 + ((Multiplicative.toAdd g : ℤ) : ℚ) / (3 : ℕ)) +
      (1 - ((Multiplicative.toAdd g : ℤ) : ℚ) / (3 : ℕ))
    ring
  have hnot43 : (4 / 3 : ℚ) ∉ Set.range (algebraMap zLocThree ℚ) := by
    simpa only [Int.cast_ofNat] using not_mem_range_zLocThree_div_three 4 (by norm_num)
  have hnot23 : (2 / 3 : ℚ) ∉ Set.range (algebraMap zLocThree ℚ) := by
    simpa only [Int.cast_two] using not_mem_range_zLocThree_div_three 2 (by norm_num)
  have hnot_neg_ninth : (-1 / 9 : ℚ) ∉ Set.range (algebraMap zLocThree ℚ) := by
    rintro ⟨x, hx⟩
    apply hnot23
    refine ⟨1 + 3 * x, ?_⟩
    rw [map_add, map_one, map_mul, map_ofNat, hx]
    norm_num
  refine ⟨h1, hnot_unit, htr, ?_, ?_, ?_⟩
  · have he00 : (ρ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 4 / 3 := by
      dsimp only [ρ, unipotentDegenerateRep, unipotentDegenerateMat, MonoidHom.coe_mk,
        OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val_zero, toAdd_ofAdd]
      norm_num
    rwa [he00]
  · have he11 : (ρ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 2 / 3 := by
      dsimp only [ρ, unipotentDegenerateRep, unipotentDegenerateMat, MonoidHom.coe_mk,
        OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val_one, toAdd_ofAdd]
      norm_num
    rwa [he11]
  · have heprod : (ρ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℚ) 0 1 *
        (ρ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = -1 / 9 := by
      dsimp only [ρ, unipotentDegenerateRep, unipotentDegenerateMat, MonoidHom.coe_mk,
        OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, toAdd_ofAdd]
      norm_num
    rwa [heprod]

end ZLocThreeAndEigenvalueSharpness

end PaperLib.NumberTheory.Automorphic.CongruenceIdeal
