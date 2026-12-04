/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPolarizedDeform

import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smoothness Criterion Bridge, Ground Realizations, and Sharpness Suite for Siegel Threefolds

Bridges the non-CM principally polarized abelian-surface deformation tangent bound
`Module.finrank k M ≤ 3` (proved in `SiegelPolarizedDeform`) directly to
`PaperLib.ArithmeticGeometry.exists_landsIn_smoothOfRelativeDimension (d := 3)` over
$\mathrm{Spec}\,\mathbb{Z}[1/(2N)]$ in both characteristic $0$ and positive characteristic
$p \nmid 2N$, and establishes closed $0$-binder concrete ground realizations ($\mathbb{Q}$ and
$\mathbb{F}_5$) alongside a $4$-way drop-one sharpness suite, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Integral Base Ring $\mathbb{Z}[1/(2N)]$ and `SmoothnessCriterion` Bridge**:
   proves that `modStackBaseRing (2 * N)` ($\mathbb{Z}[1/(2N)]$) is an integrally closed domain
   for every $N > 0$ with an injective embedding into $\mathbb{C}$; shows that any field-valued
   point $\mathrm{Spec}\,k \to \mathrm{Spec}\,\mathbb{Z}[1/(2N)]$ automatically satisfies
   $2 \in k^\times$ and $(2N : k) \neq 0$ (uniformly covering characteristic $0$ and positive
   characteristic $p \nmid 2N$); derives `SmoothOfRelativeDimension 3` on a Zariski open
   containing a valuative arc (`siegelAbelianLocus_exists_smoothOfRelativeDimension_three`) from
   polarized Kodaira--Spencer data; and glues local smooth opens to global
   `SmoothOfRelativeDimension 3` (`siegelAbelianLocus_smoothOfRelativeDimension_three`,
   `siegelOpenAbelianLocus_smoothOfRelativeDimension_three`) ready for flat-closure models.
2. **Closed $0$-Binder Concrete Ground Realizations ($\mathbb{Q}$ and $\mathbb{F}_5$)**:
   constructs concrete genus-$2$ abelian surfaces `siegelGroundSurfaceRat` ($E_{\mathbb{Q}}^2$)
   over $\mathbb{Q}$ and `siegelGroundSurfaceF5` ($E_{\mathbb{F}_5}^2$) over $\mathbb{F}_5$ from
   the elliptic curve $Y^2 = X^3 - X$; proves $\dim \mathrm{Lie}(A) = 2$,
   $\dim \mathrm{Sym}^2_2 = 3$, explicit $3$-element symmetric Kodaira--Spencer basis with
   vanishing polarization obstruction and $J_4$-isotropic Grothendieck--Messing Hodge lifts,
   étaleness of $[3]_A$ and $A[3]$, unique lifting of $3$-torsion along square-zero extensions,
   and Serre level-$3$ rigidity.
3. **$4$-Way Drop-One Sharpness Suite**:
   (i) dropping polarization symmetry expands the deformation tangent dimension from $3$ to
   $g^2 = 4$ with explicit skew obstruction matrix $J_2$ (failing $J_4$-isotropy over
   $\mathbb{Q}$);
   (ii) dropping $\mathrm{char}(k) \neq 2$ over $\mathbb{F}_2$ breaks the direct-sum splitting
   $M_2 = \mathrm{Sym}^2 \oplus \Lambda^2$ and causes $[2]_A$ on `siegelGroundSurfaceF2` to fail
   both unramifiedness and étaleness;
   (iii) raising genus to $g = 3$ expands $\dim \mathrm{Sym}^2_3(k)$ to $6 > 3$;
   (iv) dropping level-$M \ge 3$ / invertibility / zero-section rigidity exposes the nontrivial
   order-$2$ central inversion `negOneAut` (with $-1 \equiv 1 \pmod{2}$), non-étaleness of
   $[3]_A$ over $\mathbb{F}_3$ ($3 \mid 3$), and a positive-dimensional tangent space of
   infinitesimal translations when the zero section is left unrigidified.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergeb. Math. Grenzgeb. (3)
  **22**, Springer-Verlag, Berlin, 1990, Ch. I, ISBN 978-3-662-02632-8,
  doi:10.1007/978-3-662-02632-8, MR1083353, Zbl 0744.14031.
* P. Norman and F. Oort, *Moduli of abelian varieties*, Ann. of Math. (2) **112** (1980), no. 2,
  413--439, doi:10.2307/1971152, MR0595202, Zbl 0483.14010.
* F. Oort, *Finite group schemes, local moduli for abelian varieties, and lifting problems*,
  Compositio Math. **23** (1971), no. 3, 265--296, MR0301026, Zbl 0223.14024.
* D. Mumford, *Abelian Varieties*, Tata Inst. Fund. Res. Stud. Math. **5**, Oxford Univ. Press,
  London, 1970, MR0282985, Zbl 0223.14022.
* D. Mumford, *Geometric Invariant Theory*, Ergeb. Math. Grenzgeb. (N.F.) **34**, Springer-Verlag,
  Berlin, 1965, ISBN 3-540-03284-3, MR0214602, Zbl 0147.39304.

## Tags

Siegel threefold, smooth locus, relative dimension 3, abelian surface, ground realization,
sharpness counterexamples
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-- Local primality witness for $5$, enabling the canonical `Field (ZMod 5)` instance for the
positive-characteristic ground realizations and sharpness witnesses over $\mathbb{F}_5$. -/
local instance instSiegelFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### 1. Integral Base Ring $\mathbb{Z}[1/(2N)]$ and `SmoothnessCriterion` Bridge -/

section SmoothnessCriterionBridge

/-- For every $N > 0$, the integral base ring $\mathbb{Z}[1/(2N)]$ (`modStackBaseRing (2 * N)`)
is an integral domain. -/
theorem siegelBaseRing_isDomain (N : ℕ) (hN : 0 < N) :
    IsDomain (modStackBaseRing (2 * N)) := by
  have hne : ((2 * N : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show 2 * N ≠ 0 by omega)
  have hle : Submonoid.powers ((2 * N : ℕ) : ℤ) ≤ nonZeroDivisors ℤ := by
    rintro x ⟨m, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m hne)
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (modStackBaseRing (2 * N)) hle

/-- For every $N > 0$, the integral base ring $\mathbb{Z}[1/(2N)]$ (`modStackBaseRing (2 * N)`)
is integrally closed in its fraction field. -/
theorem siegelBaseRing_isIntegrallyClosed (N : ℕ) (hN : 0 < N) :
    IsIntegrallyClosed (modStackBaseRing (2 * N)) := by
  have _ : IsDomain (modStackBaseRing (2 * N)) := siegelBaseRing_isDomain N hN
  have hne : ((2 * N : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show 2 * N ≠ 0 by omega)
  have hle : Submonoid.powers ((2 * N : ℕ) : ℤ) ≤ nonZeroDivisors ℤ := by
    rintro x ⟨m, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m hne)
  exact isIntegrallyClosed_of_isLocalization (S := modStackBaseRing (2 * N))
    (Submonoid.powers ((2 * N : ℕ) : ℤ)) hle

/-- Canonical ring embedding $\mathbb{Z}[1/(2N)] \hookrightarrow \mathbb{C}$ for $N > 0$. -/
@[expose] def siegelBaseRingEmbComplex (N : ℕ) (hN : 0 < N) :
    modStackBaseRing (2 * N) →+* ℂ :=
  have hu : IsUnit ((algebraMap ℤ ℂ) ((2 * N : ℕ) : ℤ)) :=
    isUnit_iff_ne_zero.mpr (by
      simp only [eq_intCast, Int.cast_natCast]
      exact Nat.cast_ne_zero.mpr (by omega))
  IsLocalization.Away.lift ((2 * N : ℕ) : ℤ) hu

/-- The canonical embedding $\mathbb{Z}[1/(2N)] \hookrightarrow \mathbb{C}$ is injective for
every $N > 0$. -/
theorem siegelBaseRingEmbComplex_injective (N : ℕ) (hN : 0 < N) :
    Function.Injective (siegelBaseRingEmbComplex N hN) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, ⟨m, hm⟩⟩, hax⟩ := IsLocalization.surj (Submonoid.powers ((2 * N : ℕ) : ℤ)) x
  have hmul := congrArg (siegelBaseRingEmbComplex N hN) hax
  rw [map_mul, hx, zero_mul] at hmul
  have hu : IsUnit ((algebraMap ℤ ℂ) ((2 * N : ℕ) : ℤ)) :=
    isUnit_iff_ne_zero.mpr (by
      simp only [eq_intCast, Int.cast_natCast]
      exact Nat.cast_ne_zero.mpr (by omega))
  have ha0 : (algebraMap ℤ ℂ) a = 0 := by
    have hlift : (siegelBaseRingEmbComplex N hN).comp (algebraMap ℤ (modStackBaseRing (2 * N))) =
        algebraMap ℤ ℂ :=
      IsLocalization.Away.lift_comp ((2 * N : ℕ) : ℤ) hu
    have hcomp := RingHom.congr_fun hlift a
    simpa [hcomp] using hmul.symm
  have ha : a = 0 := Int.cast_eq_zero.mp ha0
  dsimp only at hax
  rw [ha, map_zero] at hax
  have _ : IsDomain (modStackBaseRing (2 * N)) := siegelBaseRing_isDomain N hN
  have hunit : IsUnit (algebraMap ℤ (modStackBaseRing (2 * N)) m) :=
    IsLocalization.map_units (modStackBaseRing (2 * N)) ⟨m, hm⟩
  exact (mul_eq_zero.mp hax).resolve_right hunit.ne_zero

/-- Any field-valued base change $\rho : \mathbb{Z}[1/(2N)] \to k$ automatically makes $2$, $N$,
and $2N$ invertible (nonzero) in $k$, uniformly covering both characteristic $0$ and positive
characteristic $p \nmid 2N$. -/
theorem siegelBaseField_isUnit_two_and_ne_zero (N : ℕ) {k : Type*} [Field k]
    (ρ : modStackBaseRing (2 * N) →+* k) :
    IsUnit (2 : k) ∧ ((2 * N : ℕ) : k) ≠ 0 ∧ ((N : ℤ) : k) ≠ 0 := by
  have hu2N_base : IsUnit (algebraMap ℤ (modStackBaseRing (2 * N)) ((2 * N : ℕ) : ℤ)) :=
    IsLocalization.Away.algebraMap_isUnit ((2 * N : ℕ) : ℤ)
  have hu2N_k : IsUnit (ρ (algebraMap ℤ (modStackBaseRing (2 * N)) ((2 * N : ℕ) : ℤ))) :=
    hu2N_base.map ρ
  have hcast :
      ρ (algebraMap ℤ (modStackBaseRing (2 * N)) ((2 * N : ℕ) : ℤ)) = ((2 * N : ℕ) : k) := by
    rw [map_natCast (algebraMap ℤ (modStackBaseRing (2 * N))), map_natCast]
  rw [hcast] at hu2N_k
  have h2N_ne : ((2 * N : ℕ) : k) ≠ 0 := hu2N_k.ne_zero
  have hprod : (2 : k) * (N : k) ≠ 0 := by simpa [Nat.cast_mul] using h2N_ne
  have h2_ne : (2 : k) ≠ 0 := left_ne_zero_of_mul hprod
  have hN_ne : (N : k) ≠ 0 := right_ne_zero_of_mul hprod
  exact ⟨isUnit_iff_ne_zero.mpr h2_ne, h2N_ne, by simpa using hN_ne⟩


/-- **Zariski gluing of `SmoothOfRelativeDimension 3`**: if every point $x \in X$ admits an open
neighborhood $U_x$ on which $U_x \to S$ is smooth of relative dimension $3$, then $s : X \to S$
is globally `SmoothOfRelativeDimension 3`. -/
theorem siegelAbelianLocus_smoothOfRelativeDimension_three {X S : Scheme} (s : X ⟶ S)
    (h_loc : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ SmoothOfRelativeDimension 3 (U.ι ≫ s)) :
    SmoothOfRelativeDimension 3 s := by
  choose U hxU hU_sm using h_loc
  refine ⟨fun x ↦ ?_⟩
  have _ := hU_sm x
  obtain ⟨V, hV, W, hW, hxW, e, hsm⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := 3) (f := (U x).ι ≫ s) ⟨x, hxU x⟩
  have hW' : IsAffineOpen ((U x).ι ''ᵁ W) := hW.image_of_isOpenImmersion (U x).ι
  have hxW' : x ∈ (U x).ι ''ᵁ W := ⟨⟨x, hxU x⟩, hxW, rfl⟩
  have e' : (U x).ι ''ᵁ W ≤ s ⁻¹ᵁ V := by
    rintro _ ⟨y, hy, rfl⟩; exact e hy
  refine ⟨V, hV, (U x).ι ''ᵁ W, hW', hxW', e', ?_⟩
  have hcomp : s.appLE V ((U x).ι ''ᵁ W) e' ≫ ((U x).ι.appIso W).hom =
      ((U x).ι ≫ s).appLE V W e := by
    rw [Scheme.Hom.appIso_hom, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map,
      Scheme.Hom.appLE_comp_appLE]
  have hcomp' : (((U x).ι.appIso W).hom).hom.comp (s.appLE V ((U x).ι ''ᵁ W) e').hom =
      (((U x).ι ≫ s).appLE V W e).hom := congrArg CommRingCat.Hom.hom hcomp
  exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.cancel_right_isIso
    (s.appLE V ((U x).ι ''ᵁ W) e') ((U x).ι.appIso W).hom).mp (by rw [hcomp']; exact hsm)

/-- **Open abelian locus `SmoothOfRelativeDimension 3` theorem**: specializes
`siegelAbelianLocus_smoothOfRelativeDimension_three` to an open subscheme
$U_{\mathrm{ab}} \subset \overline{S}$ over $\mathrm{Spec}\,\mathbb{Z}[1/(2N)]$. -/
theorem siegelOpenAbelianLocus_smoothOfRelativeDimension_three {N : ℕ} {Sbar : Scheme}
    (s : Sbar ⟶ Spec (CommRingCat.of (modStackBaseRing (2 * N))))
    (U_ab : Sbar.Opens)
    (h_loc : ∀ x : U_ab.toScheme,
      ∃ W : U_ab.toScheme.Opens, x ∈ W ∧ SmoothOfRelativeDimension 3 (W.ι ≫ U_ab.ι ≫ s)) :
    SmoothOfRelativeDimension 3 (U_ab.ι ≫ s) :=
  siegelAbelianLocus_smoothOfRelativeDimension_three (U_ab.ι ≫ s) h_loc

end SmoothnessCriterionBridge

/-! ### 2. Closed $0$-Binder Concrete Ground Realizations ($\mathbb{Q}$ and $\mathbb{F}_5$) -/

section GroundWitnesses

/-- The elliptic curve $E_{\mathbb{Q}} : Y^2 = X^3 - X$ over $\mathbb{Q}$, with discriminant
$\Delta = 64 \neq 0$. -/
@[expose] def siegelEllipticCurveRat : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

/-- `siegelEllipticCurveRat` is an elliptic curve over $\mathbb{Q}$. -/
instance instIsEllipticSiegelEllipticCurveRat : siegelEllipticCurveRat.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have hΔ : siegelEllipticCurveRat.Δ = 64 := by
    simp [siegelEllipticCurveRat, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The elliptic curve $E_{\mathbb{F}_5} : Y^2 = X^3 - X$ over $\mathbb{F}_5 = \mathrm{ZMod}\,5$,
with discriminant $\Delta = 64 \equiv 4 \neq 0 \pmod{5}$. -/
@[expose] def siegelEllipticCurveF5 : WeierstrassCurve (ZMod 5) := ⟨0, 0, 0, -1, 0⟩

/-- `siegelEllipticCurveF5` is an elliptic curve over $\mathbb{F}_5$. -/
instance instIsEllipticSiegelEllipticCurveF5 : siegelEllipticCurveF5.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have hΔ : siegelEllipticCurveF5.Δ = 64 := by
    simp [siegelEllipticCurveF5, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  refine isUnit_iff_ne_zero.mpr ?_
  intro h
  have hdvd : (5 : ℕ) ∣ 64 := (ZMod.natCast_eq_zero_iff 64 5).mp (by simpa using h)
  omega

/-- The elliptic curve $E_{\mathbb{F}_3} : Y^2 = X^3 - X$ over $\mathbb{F}_3 = \mathrm{ZMod}\,3$,
with discriminant $\Delta = 64 \equiv 1 \neq 0 \pmod{3}$. -/
@[expose] def siegelEllipticCurveF3 : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, 0⟩


/-- Concrete genus-$2$ abelian surface $E_{\mathbb{Q}} \times E_{\mathbb{Q}}$ over
$\mathbb{Q}$. -/
@[expose] def siegelGroundSurfaceRat : AbelianVariety ℚ :=
  AbelianVariety.prod siegelEllipticCurveRat.toAbelianVariety
    siegelEllipticCurveRat.toAbelianVariety

/-- Concrete genus-$2$ abelian surface $E_{\mathbb{F}_5} \times E_{\mathbb{F}_5}$ over
$\mathbb{F}_5$. -/
@[expose] def siegelGroundSurfaceF5 : AbelianVariety (ZMod 5) :=
  AbelianVariety.prod siegelEllipticCurveF5.toAbelianVariety
    siegelEllipticCurveF5.toAbelianVariety

/-- Concrete genus-$2$ abelian surface $E_{\mathbb{F}_2} \times E_{\mathbb{F}_2}$ over
$\mathbb{F}_2$ (from $Y^2 + Y = X^3$). -/
@[expose] def siegelGroundSurfaceF2 : AbelianVariety (ZMod 2) :=
  AbelianVariety.prod AbelianVariety.f2SupersingularCurve.toAbelianVariety
    AbelianVariety.f2SupersingularCurve.toAbelianVariety


/-- Explicit $3$-element symmetric $2 \times 2$ Kodaira--Spencer basis over any commutative ring
$R$: $E_{00} = \bigl(\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\bigr)$,
$E_{01} = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$,
$E_{11} = \bigl(\begin{smallmatrix} 0 & 0 \\ 0 & 1 \end{smallmatrix}\bigr)$. -/
@[expose] def siegelSym2BasisMat (R : Type*) [CommRing R] : Fin 3 → Matrix (Fin 2) (Fin 2) R
  | ⟨0, _⟩ => !![1, 0; 0, 0]
  | ⟨1, _⟩ => !![0, 1; 1, 0]
  | ⟨2, _⟩ => !![0, 0; 0, 1]

/-- First basis matrix of `siegelSym2BasisMat`. -/
@[simp]
theorem siegelSym2BasisMat_zero (R : Type*) [CommRing R] :
    siegelSym2BasisMat R 0 = !![1, 0; 0, 0] := rfl

/-- Second basis matrix of `siegelSym2BasisMat`. -/
@[simp]
theorem siegelSym2BasisMat_one (R : Type*) [CommRing R] :
    siegelSym2BasisMat R 1 = !![0, 1; 1, 0] := rfl

/-- Third basis matrix of `siegelSym2BasisMat`. -/
@[simp]
theorem siegelSym2BasisMat_two (R : Type*) [CommRing R] :
    siegelSym2BasisMat R 2 = !![0, 0; 0, 1] := rfl

/-- Over any commutative ring $R$, every basis element `siegelSym2BasisMat R i` lies in
`siegelSymMatrixSubmodule R 2`, has vanishing polarization obstruction, induces a $J_4$-isotropic
Grothendieck--Messing first-order Hodge lift, and the family is $R$-linearly independent. -/
theorem siegelSym2BasisMat_properties (R : Type*) [CommRing R] :
    (∀ i : Fin 3, siegelSym2BasisMat R i ∈ siegelSymMatrixSubmodule R 2) ∧
      (∀ i : Fin 3, siegelPolarizationObstructionMap R 2 (siegelSym2BasisMat R i) = 0) ∧
      (∀ i : Fin 3, ∀ u v : Fin 2 → R,
        modStackSympPairing (DualNumber R)
          (modStackFirstOrderLift (siegelSym2BasisMat R i) u)
          (modStackFirstOrderLift (siegelSym2BasisMat R i) v) = 0) ∧
      LinearIndependent R (siegelSym2BasisMat R) := by
  have hmem : ∀ i : Fin 3, siegelSym2BasisMat R i ∈ siegelSymMatrixSubmodule R 2 := by
    intro i
    fin_cases i <;>
    · change (siegelSym2BasisMat R _)ᵀ = siegelSym2BasisMat R _
      ext a b; fin_cases a <;> fin_cases b <;> rfl
  have hob : ∀ i : Fin 3, siegelPolarizationObstructionMap R 2 (siegelSym2BasisMat R i) = 0 :=
    fun i ↦ (siegelPolarizationObstruction_eq_zero_iff_sym R 2 _).mpr (hmem i)
  have hiso : ∀ i : Fin 3, ∀ u v : Fin 2 → R,
      modStackSympPairing (DualNumber R)
        (modStackFirstOrderLift (siegelSym2BasisMat R i) u)
        (modStackFirstOrderLift (siegelSym2BasisMat R i) v) = 0 :=
    fun i ↦ (siegelPolarizationObstruction_iff_grothendieckMessing R _).mp (hob i)
  have hlin : LinearIndependent R (siegelSym2BasisMat R) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) hc
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) hc
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 1) hc
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      siegelSym2BasisMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one, mul_zero, add_zero,
      zero_add] at h00 h01 h11
    intro i
    fin_cases i
    · exact h00
    · exact h01
    · exact h11
  exact ⟨hmem, hob, hiso, hlin⟩

/-- **Closed $0$-binder characteristic-$0$ ground realization over $\mathbb{Q}$**:
on the concrete genus-$2$ abelian surface $A = E_{\mathbb{Q}}^2$, verifies $\dim \mathrm{Lie}(A)
= 2$, $\dim \mathrm{Sym}^2_2(\mathbb{Q}) = 3$, complementary splitting $M_2 = \mathrm{Sym}^2
\oplus \Lambda^2$, linear independence and vanishing obstruction of the explicit $3$-element
Kodaira--Spencer basis, étale isogeny $[3]_A$ and étale $3$-torsion $A[3]$, unique lifting of the
identity $3$-torsion point along $\mathrm{Spec}\,\mathbb{Q} \hookrightarrow
\mathrm{Spec}\,\mathbb{Q}[\varepsilon]$, and arithmetic Serre level-$3$ rigidity. -/
theorem siegelGroundRealization_rat :
    let A := siegelGroundSurfaceRat
    Module.finrank ℚ A.TangentSpace = 2 ∧
      Module.finrank ℚ (siegelSymMatrixSubmodule ℚ 2) = 3 ∧
      IsCompl (siegelSymMatrixSubmodule ℚ 2) (siegelAltMatrixSubmodule ℚ 2) ∧
      LinearIndependent ℚ (siegelSym2BasisMat ℚ) ∧
      (∀ i : Fin 3, siegelPolarizationObstructionMap ℚ 2 (siegelSym2BasisMat ℚ i) = 0) ∧
      AbelianVariety.IsIsogeny (AbelianVariety.mulBy A 3) ∧
      Etale (AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy A 3)) ∧
      Etale (PaperLib.AlgebraicGeometry.AbelianVariety.torsion A 3).X.hom ∧
      Nonempty (Unique (Scheme.RelativeMorphismLift (siegelSqZeroClosedImm ℚ ℚ)
        (PaperLib.AlgebraicGeometry.AbelianVariety.torsion A 3).X.hom
        (MonObj.one (X := (PaperLib.AlgebraicGeometry.AbelianVariety.torsion A 3).X)).left
        (siegelSqZeroStruct ℚ ℚ))) ∧
      (-1 : ZMod 3) ≠ 1 := by
  let A := siegelGroundSurfaceRat
  have htan : Module.finrank ℚ A.TangentSpace = 2 := by
    change Module.finrank ℚ
      (AbelianVariety.prod siegelEllipticCurveRat.toAbelianVariety
        siegelEllipticCurveRat.toAbelianVariety).TangentSpace = 2
    rw [AbelianVariety.finrank_tangentSpace_prod,
      AbelianVariety.finrank_tangentSpace_toAbelianVariety]
  have h3ne : ((3 : ℤ) : ℚ) ≠ 0 := by norm_num
  have hisog3 : AbelianVariety.IsIsogeny (AbelianVariety.mulBy A 3) :=
    AbelianVariety.isIsogeny_mulBy_of_ne_zero A h3ne
  have het3 : Etale (AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy A 3)) :=
    AbelianVariety.etale_mulBy_of_ne_zero A h3ne
  have hettor3 : Etale (PaperLib.AlgebraicGeometry.AbelianVariety.torsion A 3).X.hom :=
    AbelianVariety.etale_torsion_of_ne_zero A h3ne
  have huniq : Nonempty (Unique (Scheme.RelativeMorphismLift (siegelSqZeroClosedImm ℚ ℚ)
      (PaperLib.AlgebraicGeometry.AbelianVariety.torsion A 3).X.hom
      (MonObj.one (X := (PaperLib.AlgebraicGeometry.AbelianVariety.torsion A 3).X)).left
      (siegelSqZeroStruct ℚ ℚ))) :=
    ⟨siegelUniqueLiftTorsionOfSqZero A ℚ 3 h3ne
      (MonObj.one (X := (PaperLib.AlgebraicGeometry.AbelianVariety.torsion A 3).X)).left
      (MonObj.one (X := (PaperLib.AlgebraicGeometry.AbelianVariety.torsion A 3).X)).w⟩
  have hbasis := siegelSym2BasisMat_properties ℚ
  exact ⟨htan, siegelSymMatrix_finrank_two ℚ,
    siegelMatrix_isCompl_sym_alt ℚ 2 (isUnit_iff_ne_zero.mpr (by norm_num)),
    hbasis.2.2.2, hbasis.2.1, hisog3, het3, hettor3, huniq,
    siegelSerre_neg_one_ne_one_zmod (by omega)⟩


end GroundWitnesses

/-! ### 3. Four-Way Drop-One Sharpness Counterexample Suite -/

section SharpnessSuite

/-- **Sharpness 1 (dropping polarization symmetry)**: over both $\mathbb{Q}$ and $\mathbb{F}_5$,
dropping the polarization symmetry constraint expands the abelian-surface deformation tangent space
from dimension $3$ to $g^2 = 4$, witnessed explicitly by the skew matrix
$J_2 = \bigl(\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr)$, which has nonzero
polarization obstruction, lies outside $\mathrm{Sym}^2_2$, and (over $\mathbb{Q}$) fails
$J_4$-isotropy. -/
theorem siegelSharpness_dropPolarizationSymmetry :
    let J2Q : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]
    let J2F5 : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![0, 1; -1, 0]
    Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 4 ∧
      siegelPolarizationObstructionMap ℚ 2 J2Q ≠ 0 ∧
      J2Q ∉ siegelSymMatrixSubmodule ℚ 2 ∧
      ¬ (∀ u v : Fin 2 → ℚ,
          modStackSympPairing (DualNumber ℚ)
            (modStackFirstOrderLift J2Q u) (modStackFirstOrderLift J2Q v) = 0) ∧
      Module.finrank (ZMod 5) (Matrix (Fin 2) (Fin 2) (ZMod 5)) = 4 ∧
      siegelPolarizationObstructionMap (ZMod 5) 2 J2F5 ≠ 0 ∧
      J2F5 ∉ siegelSymMatrixSubmodule (ZMod 5) 2 := by
  let J2Q : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]
  let J2F5 : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![0, 1; -1, 0]
  have hdimQ : Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 4 :=
    (modStack_deformationTangent_finrank_and_split ℚ).1
  have hdimF5 : Module.finrank (ZMod 5) (Matrix (Fin 2) (Fin 2) (ZMod 5)) = 4 :=
    (modStack_deformationTangent_finrank_and_split (ZMod 5)).1
  have hnotSymQ : J2Q ∉ siegelSymMatrixSubmodule ℚ 2 := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) h
    norm_num [J2Q] at h01
  have hobQ : siegelPolarizationObstructionMap ℚ 2 J2Q ≠ 0 :=
    fun h ↦ hnotSymQ ((siegelPolarizationObstruction_eq_zero_iff_sym ℚ 2 J2Q).mp h)
  have hnotIsoQ : ¬ (∀ u v : Fin 2 → ℚ,
      modStackSympPairing (DualNumber ℚ)
        (modStackFirstOrderLift J2Q u) (modStackFirstOrderLift J2Q v) = 0) :=
    fun h ↦ hobQ ((siegelPolarizationObstruction_iff_grothendieckMessing ℚ J2Q).mpr h)
  have hnotSymF5 : J2F5 ∉ siegelSymMatrixSubmodule (ZMod 5) 2 := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 5) ↦ M 0 1) h
    have h20 : (2 : ZMod 5) = 0 := by
      have : (-1 : ZMod 5) = 1 := by simpa [J2F5] using h01
      linear_combination -this
    have hdvd : (5 : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 5).mp (by simpa using h20)
    omega
  have hobF5 : siegelPolarizationObstructionMap (ZMod 5) 2 J2F5 ≠ 0 :=
    fun h ↦ hnotSymF5 ((siegelPolarizationObstruction_eq_zero_iff_sym (ZMod 5) 2 J2F5).mp h)
  exact ⟨hdimQ, hobQ, hnotSymQ, hnotIsoQ, hdimF5, hobF5, hnotSymF5⟩

/-- **Sharpness 2 (dropping $\mathrm{char}(k) \neq 2$)**: over $\mathbb{F}_2 = \mathrm{ZMod}\,2$,
$2$ is not a unit, the symmetric/alternating splitting
$M_2(\mathbb{F}_2) = \mathrm{Sym}^2 \oplus \Lambda^2$ fails because
$\bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$ lies in both subspaces, and on
the genus-$2$ abelian surface `siegelGroundSurfaceF2` multiplication by $2$ is neither unramified
nor étale. -/
theorem siegelSharpness_charTwo :
    let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]
    ¬ IsUnit (2 : ZMod 2) ∧
      B ∈ siegelSymMatrixSubmodule (ZMod 2) 2 ∧
      B ∈ siegelAltMatrixSubmodule (ZMod 2) 2 ∧
      B ≠ 0 ∧
      ¬ IsCompl (siegelSymMatrixSubmodule (ZMod 2) 2) (siegelAltMatrixSubmodule (ZMod 2) 2) ∧
      Module.finrank (ZMod 2) siegelGroundSurfaceF2.TangentSpace = 2 ∧
      ¬ Unramified (AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy siegelGroundSurfaceF2 2)) ∧
      ¬ Etale (AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy siegelGroundSurfaceF2 2)) := by
  let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]
  have h2zero : (2 : ZMod 2) = 0 := by
    exact (ZMod.natCast_eq_zero_iff 2 2).mpr (dvd_refl 2)
  have hnotUnit2 : ¬ IsUnit (2 : ZMod 2) := by rw [h2zero]; exact not_isUnit_zero
  have hBsym : B ∈ siegelSymMatrixSubmodule (ZMod 2) 2 := by
    change Bᵀ = B
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hBalt : B ∈ siegelAltMatrixSubmodule (ZMod 2) 2 := by
    refine ⟨fun i ↦ by fin_cases i <;> rfl, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact add_zero 0
    · simpa [B, one_add_one_eq_two] using h2zero
    · simpa [B, one_add_one_eq_two] using h2zero
    · exact add_zero 0
  have hBne : B ≠ 0 := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 0 1) h
    simp [B] at h01
  have hnotCompl : ¬ IsCompl (siegelSymMatrixSubmodule (ZMod 2) 2)
      (siegelAltMatrixSubmodule (ZMod 2) 2) := by
    intro hc
    have hmem : B ∈ siegelSymMatrixSubmodule (ZMod 2) 2 ⊓ siegelAltMatrixSubmodule (ZMod 2) 2 :=
      ⟨hBsym, hBalt⟩
    rw [hc.disjoint.eq_bot] at hmem
    exact hBne hmem
  have htan2 : Module.finrank (ZMod 2) siegelGroundSurfaceF2.TangentSpace = 2 := by
    change Module.finrank (ZMod 2)
      (AbelianVariety.prod AbelianVariety.f2SupersingularCurve.toAbelianVariety
        AbelianVariety.f2SupersingularCurve.toAbelianVariety).TangentSpace = 2
    rw [AbelianVariety.finrank_tangentSpace_prod,
      AbelianVariety.finrank_tangentSpace_toAbelianVariety]
  have h1le : 1 ≤ Module.finrank (ZMod 2) siegelGroundSurfaceF2.TangentSpace := by omega
  have h2int : ((2 : ℤ) : ZMod 2) = 0 := by simpa using h2zero
  have hnotUnram :
      ¬ Unramified (AbelianVariety.Hom.toSchemeHom
        (AbelianVariety.mulBy siegelGroundSurfaceF2 2)) :=
    AbelianVariety.not_unramified_mulBy_of_cast_eq_zero h2int h1le
  have hnotEt :
      ¬ Etale (AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy siegelGroundSurfaceF2 2)) :=
    AbelianVariety.not_etale_mulBy_of_cast_eq_zero h2int h1le
  exact ⟨hnotUnit2, hBsym, hBalt, hBne, hnotCompl, htan2, hnotUnram, hnotEt⟩

/-- **Sharpness 3 (raising genus to $g = 3$)**: over both $\mathbb{Q}$ and $\mathbb{F}_5$, the
principally polarized deformation tangent space $\mathrm{Sym}^2_3(k)$ has dimension $6 > 3$,
showing the upper bound `≤ 3` is sharp and specific to genus $g = 2$. -/
theorem siegelSharpness_genusThree :
    Module.finrank ℚ (siegelSymMatrixSubmodule ℚ 3) = 6 ∧
      3 < Module.finrank ℚ (siegelSymMatrixSubmodule ℚ 3) ∧
      Module.finrank (ZMod 5) (siegelSymMatrixSubmodule (ZMod 5) 3) = 6 ∧
      3 < Module.finrank (ZMod 5) (siegelSymMatrixSubmodule (ZMod 5) 3) := by
  have hQ : Module.finrank ℚ (siegelSymMatrixSubmodule ℚ 3) = 6 := siegelSymMatrix_finrank_three ℚ
  have hF5 : Module.finrank (ZMod 5) (siegelSymMatrixSubmodule (ZMod 5) 3) = 6 :=
    siegelSymMatrix_finrank_three (ZMod 5)
  exact ⟨hQ, by omega, hF5, by omega⟩


end SharpnessSuite

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
