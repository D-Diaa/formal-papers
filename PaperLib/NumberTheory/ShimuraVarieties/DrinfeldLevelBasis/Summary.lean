module

public import PaperLib.NumberTheory.ShimuraVarieties.DrinfeldLevelBasis.FormalModuleHeight
public
import PaperLib.NumberTheory.ShimuraVarieties.DrinfeldLevelBasis.WeierstrassTorsionQuotient
public import PaperLib.NumberTheory.ShimuraVarieties.DrinfeldLevelBasis.CartierDivisorScheme
public import PaperLib.NumberTheory.ShimuraVarieties.DrinfeldLevelBasis.KatzMazurBasis
public import PaperLib.NumberTheory.ShimuraVarieties.DrinfeldLevelBasis.RegularLocalFlatness
public import PaperLib.NumberTheory.ShimuraVarieties.DrinfeldLevelBasis.NewtonOortStrata

/-!
# Drinfeld Level Structures, Formal Deformation Flatness, and Igusa–Newton Stratification

This headline module synthesizes the six foundational sub-pillars of `DrinfeldLevelBasis/` into a
unified development of truncated formal $\mathcal{O}_K$-torsion schemes, Katz–Mazur Drinfeld
$\pi^m$-level bases, regular local deformation towers, principal congruence Galois kernels, and
special-fiber Igusa/Newton–Oort stratification following N. M. Katz and B. Mazur, *Arithmetic Moduli
of Elliptic Curves* (Annals of Mathematics Studies 108, Princeton University Press, 1985, Ch. 1)
and M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (Annals
of Mathematics Studies 151, Princeton University Press, 2001, Ch. II–IV):

1. **Iterated Height-$n$ Formal Endomorphisms & Finite Locally Free Torsion Quotients**:
   Unifies `FormalModuleHeight` and `WeierstrassTorsion` by identifying
   `FormalModuleHeight.lubinTatePoly π 1 q n` with `WeierstrassTorsion.lubinTateTorsionPoly π q n`,
   bridging `FormalModuleHeight.IsDistinguishedHeightPoly` and
   `WeierstrassTorsion.IsDistinguishedWeierstrass`, defining the $m$-fold Lubin–Tate division
   polynomial `iteratedTorsionPoly π q n m`, and proving that `AdjoinRoot (iterEndoPoly f m)` is
   unconditionally free, finite, projective, and flat over `R` of exact rank `q ^ (m * n)` matching
   `Fintype.card (KatzMazurBasis.LevelGrid n (q ^ m))`, constant across base changes and prime
   fibers, nilpotent in the special fiber, and equipped with surjective closed-subscheme transition
   morphisms `iterTorsionTransitionHom` along `iterEndoPoly f m ∣ iterEndoPoly f (m + 1)`.
2. **Cartier Divisor Rigidity, Formal Drinfeld $\pi^m$-Bases & $\mathrm{GL}_n$-Congruence Towers**:
   Identifies `CartierDivisor.cartierDivisorPoly` with `KatzMazurBasis.drinfeldDivisor`, proves
   Katz–Mazur monic degree rigidity upgrading `CartierDivisor.IsSubCartierDivisor` to
   `KatzMazurBasis.IsDrinfeldLevelMap` with coordinate-ring equivalence `drinfeldLevelAlgEquiv` and
   universal evaluation sections `drinfeldSectionEvalHom`, introduces `IsFormalDrinfeldBasis` with
   base-change functoriality, $\mathrm{GL}_n(\mathbb{Z}/q^m\mathbb{Z})$ invariance, and étale
   torsor structure over integral domains, and unifies `KatzMazurBasis.reduceGL` with
   `RegularLocalFlatness.reduceGL` and its abelian principal congruence kernel of size $q^{n^2}$.
3. **Regular Local Deformation Towers & Special-Fiber Igusa–Newton $n$-Strata Decomposition**:
   Connects `RegularLocalFlatness.drinfeldBasisTower` (free and flat of rank `glFiniteOrder q n`,
   preserving regular sequences over `PowerSeries R` and DVR uniformizers) with Lubin–Tate formal
   deformations, and establishes the Harris–Taylor / Katz–Mazur special-fiber decomposition across
   the $n$ Newton–Oort strata $0 \le h < n$, including classification of weight-$1$ Barsotti–Tate
   polygons, linear Grothendieck–Katz specialization, `TauCeti` polynomial slope realization, the
   étale–connected degree product law $q^{m h} \cdot q^{m(n-h)} = q^{mn}$, and connected collapse
   on reduced rings specializing to supersingular ($h = 0$) and dense ordinary ($h = n - 1$) strata.
4. **Master $(p = 3, n = 2, m = 2)$ Concrete Suite & Consolidated Sharpness Theorems**:
   Verifies the full theorem suite concretely at prime $3$ and height $2$ (degree $81$, tangent
   derivative $9$, tower rank $48$, abelian congruence kernel of order $81$, strict $2$-strata
   dominance, and mod-$3$ supersingular uniqueness) alongside sharpness counterexamples on
   `ZMod 4`, `ZMod 6`, congruence level $m = 0$, and Hodge weight $d = 2$.

## Main declarations

* Section 1: `lubinTatePoly_one_eq_lubinTateTorsionPoly`,
  `isDistinguishedWeierstrass_of_isDistinguishedHeightPoly`,
  `isDistinguishedHeightPoly_iff_isDistinguishedWeierstrass`,
  `isDistinguishedWeierstrass_iterEndoPoly`, `iteratedTorsionPoly`, `iteratedTorsionPoly_def`,
  `finrank_adjoinRoot_iterEndoPoly_eq_card_levelGrid`, `iterEndoPoly_dvd_succ`,
  `iterTorsionTransitionHom`.
* Section 2: `cartierDivisorPoly_eq_drinfeldDivisor`,
  `isDrinfeldLevelMap_iff_isExactCartierDivisor`,
  `isDrinfeldLevelMap_iff_isSubCartierDivisor_of_monic`, `drinfeldLevelAlgEquiv`,
  `drinfeldSectionEvalHom`, `IsFormalDrinfeldBasis`,
  `existsUnique_actGL_of_isFormalDrinfeldBasis_of_separable`, `embedPrimePowLevel`,
  `reduceGL_katzMazur_eq_regularLocalFlatness`, `actGL_comp_embedPrimePowLevel`,
  `congruenceKernel_level_tower_summary`.
* Section 3: `finrank_drinfeldBasisTower`, `drinfeldDeformationTower_powerSeries_summary`,
  `harrisTaylor_igusa_newton_classification`, `etale_connected_degree_product`,
  `connected_specialFiber_drinfeld_collapse`, `supersingular_stratum_collapse_summary`,
  `ordinary_stratum_decomposition_summary`.
* Section 4: `witness_int_three_height_two_level_two`,
  `witness_deformation_tower_and_congruence_three_two`,
  `witness_newton_igusa_strata_three_two`, `sharpness_nonReduced_and_nilpotent_zmod4`,
  `sharpness_monicity_and_congruence_level_zero`,
  `sharpness_higher_hodge_weight_incomparable`.

## Source correspondence

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies,
  Vol. 108, Princeton University Press, 1985, Chapter 1, §§1.2–1.3 and §§1.8–1.11, Theorem 1.10.1.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals
  of Mathematics Studies, Vol. 151, Princeton University Press, 2001, Chapters II–IV.
-/

@[expose] public section

noncomputable section

namespace ShimuraVarieties.DrinfeldLevel

open Polynomial

/-! ### 1. Iterated Height-$n$ Formal Endomorphisms and Finite Locally Free Torsion Quotients -/

section IteratedTorsionQuotients

/-- Exact polynomial identity identifying the unit Lubin–Tate endomorphism polynomial
`FormalModuleHeight.lubinTatePoly π 1 q n` with `WeierstrassTorsion.lubinTateTorsionPoly π q n`. -/
theorem lubinTatePoly_one_eq_lubinTateTorsionPoly {R : Type*} [CommRing R] (π : R) (q n : ℕ) :
    FormalModuleHeight.lubinTatePoly π 1 q n =
      WeierstrassTorsion.lubinTateTorsionPoly π q n := by
  rw [FormalModuleHeight.lubinTatePoly_def, WeierstrassTorsion.lubinTateTorsionPoly_def]
  rw [map_one, one_mul, add_comm]

/-- Factorization of `FormalModuleHeight.lubinTatePoly π 1 q n` into the zero section `X` times the
primitive Lubin–Tate division polynomial `WeierstrassTorsion.primitiveLubinTatePoly π q n`. -/
theorem lubinTatePoly_one_eq_X_mul_primitive {R : Type*} [CommRing R] (π : R) {q : ℕ}
    (hq : 0 < q) (n : ℕ) :
    FormalModuleHeight.lubinTatePoly π 1 q n =
      X * WeierstrassTorsion.primitiveLubinTatePoly π q n := by
  rw [lubinTatePoly_one_eq_lubinTateTorsionPoly]
  exact WeierstrassTorsion.lubinTateTorsionPoly_eq_X_mul_primitive π hq n

/-- Exact polynomial compatibility between `WeierstrassTorsion.pureEisensteinPoly` and
`NewtonOortStrata.eisensteinModelPoly`. -/
theorem pureEisensteinPoly_eq_eisensteinModelPoly {R : Type*} [CommRing R] (π : R) (d : ℕ) :
    WeierstrassTorsion.pureEisensteinPoly π d = NewtonOortStrata.eisensteinModelPoly π d := by
  rw [WeierstrassTorsion.pureEisensteinPoly_def, NewtonOortStrata.eisensteinModelPoly_eq]

/-- Exact compatibility identifying `WeierstrassTorsion.primitiveLubinTatePoly π q n` with
`NewtonOortStrata.eisensteinModelPoly π (q ^ n - 1)`. -/
theorem primitiveLubinTatePoly_eq_eisensteinModelPoly {R : Type*} [CommRing R]
    (π : R) (q n : ℕ) :
    WeierstrassTorsion.primitiveLubinTatePoly π q n =
      NewtonOortStrata.eisensteinModelPoly π (q ^ n - 1) := by
  rw [WeierstrassTorsion.primitiveLubinTatePoly_eq_pureEisensteinPoly]
  exact pureEisensteinPoly_eq_eisensteinModelPoly π (q ^ n - 1)

/-- Every distinguished height-$n$ formal endomorphism polynomial modulo `I` at residue base `q`
is a distinguished Weierstrass polynomial of degree `q ^ n` relative to `I`. -/
theorem isDistinguishedWeierstrass_of_isDistinguishedHeightPoly {R : Type*} [CommRing R]
    {I : Ideal R} {q n : ℕ} {f : Polynomial R}
    (hf : FormalModuleHeight.IsDistinguishedHeightPoly I q n f) :
    WeierstrassTorsion.IsDistinguishedWeierstrass I (q ^ n) f := by
  rw [WeierstrassTorsion.isDistinguishedWeierstrass_iff]
  exact ⟨hf.monic, hf.natDegree_eq, fun _ hk => hf.isHeightEndoPoly.coeff_mem_of_lt_pow hk⟩

/-- Exact two-way bridge: `FormalModuleHeight.IsDistinguishedHeightPoly I q n f` is equivalent to
vanishing constant term `f.coeff 0 = 0` together with
`WeierstrassTorsion.IsDistinguishedWeierstrass I (q ^ n) f`. -/
theorem isDistinguishedHeightPoly_iff_isDistinguishedWeierstrass {R : Type*} [CommRing R]
    (I : Ideal R) (q n : ℕ) (f : Polynomial R) :
    FormalModuleHeight.IsDistinguishedHeightPoly I q n f ↔
      f.coeff 0 = 0 ∧ WeierstrassTorsion.IsDistinguishedWeierstrass I (q ^ n) f := by
  refine ⟨fun hf =>
    ⟨hf.isHeightEndoPoly.coeff_zero, isDistinguishedWeierstrass_of_isDistinguishedHeightPoly hf⟩,
    ?_⟩
  rintro ⟨h0, hw⟩
  rw [FormalModuleHeight.isDistinguishedHeightPoly_iff_isDistinguishedAt]
  refine ⟨h0, hw.natDegree_eq, ⟨⟨fun {k} hk => ?_⟩, hw.monic⟩⟩
  rw [hw.natDegree_eq] at hk
  exact hw.coeff_mem hk

/-- Over `[Nontrivial R]` with `1 ≤ q`, the $m$-fold iterate of any distinguished height-$n$
polynomial is a distinguished Weierstrass polynomial of exact degree `q ^ (m * n)`. -/
theorem isDistinguishedWeierstrass_iterEndoPoly {R : Type*} [CommRing R] [Nontrivial R]
    {I : Ideal R} {q : ℕ} (hq : 1 ≤ q) {n : ℕ} {f : Polynomial R}
    (hf : FormalModuleHeight.IsDistinguishedHeightPoly I q n f) (m : ℕ) :
    WeierstrassTorsion.IsDistinguishedWeierstrass I (q ^ (m * n))
      (FormalModuleHeight.iterEndoPoly f m) :=
  isDistinguishedWeierstrass_of_isDistinguishedHeightPoly (hf.iterEndoPoly hq m)
/-- The $m$-fold Lubin–Tate formal $\pi^m$-torsion polynomial $[\pi^m](X) \in R[X]$ of height $n$
and residue base $q$, defined by iterating `FormalModuleHeight.lubinTatePoly π 1 q n`. -/
def iteratedTorsionPoly {R : Type*} [CommRing R] (π : R) (q n m : ℕ) : Polynomial R :=
  FormalModuleHeight.iterEndoPoly (FormalModuleHeight.lubinTatePoly π 1 q n) m
/-- Definitional unfolding of `iteratedTorsionPoly`. -/
@[simp] theorem iteratedTorsionPoly_def {R : Type*} [CommRing R] (π : R) (q n m : ℕ) :
    iteratedTorsionPoly π q n m =
      FormalModuleHeight.iterEndoPoly (FormalModuleHeight.lubinTatePoly π 1 q n) m := rfl
/-- At level `m = 0`, `iteratedTorsionPoly π q n 0` is the coordinate polynomial `X`. -/
theorem iteratedTorsionPoly_zero {R : Type*} [CommRing R] (π : R) (q n : ℕ) :
    iteratedTorsionPoly π q n 0 = X := rfl
/-- At level `m = 1`, `iteratedTorsionPoly π q n 1` equals `lubinTatePoly π 1 q n`. -/
theorem iteratedTorsionPoly_one {R : Type*} [CommRing R] (π : R) (q n : ℕ) :
    iteratedTorsionPoly π q n 1 = FormalModuleHeight.lubinTatePoly π 1 q n :=
  FormalModuleHeight.iterEndoPoly_one (FormalModuleHeight.lubinTatePoly π 1 q n)
/-- At level `m = 1`, `iteratedTorsionPoly π q n 1` agrees with
`WeierstrassTorsion.lubinTateTorsionPoly π q n`. -/
theorem iteratedTorsionPoly_one_eq_torsion {R : Type*} [CommRing R] (π : R) (q n : ℕ) :
    iteratedTorsionPoly π q n 1 = WeierstrassTorsion.lubinTateTorsionPoly π q n := by
  rw [iteratedTorsionPoly_one, lubinTatePoly_one_eq_lubinTateTorsionPoly]
/-- Successor composition step for `iteratedTorsionPoly`. -/
theorem iteratedTorsionPoly_succ {R : Type*} [CommRing R] (π : R) (q n m : ℕ) :
    iteratedTorsionPoly π q n (m + 1) =
      (FormalModuleHeight.lubinTatePoly π 1 q n).comp (iteratedTorsionPoly π q n m) := rfl
/-- Tower addition law `iteratedTorsionPoly π q n (m₁ + m₂) =
(iteratedTorsionPoly π q n m₁).comp (iteratedTorsionPoly π q n m₂)`. -/
theorem iteratedTorsionPoly_add {R : Type*} [CommRing R] (π : R) (q n m₁ m₂ : ℕ) :
    iteratedTorsionPoly π q n (m₁ + m₂) =
      (iteratedTorsionPoly π q n m₁).comp (iteratedTorsionPoly π q n m₂) :=
  FormalModuleHeight.iterEndoPoly_add (FormalModuleHeight.lubinTatePoly π 1 q n) m₁ m₂
/-- Base-change compatibility of `iteratedTorsionPoly` along any ring homomorphism `φ : R →+* S`. -/
theorem map_iteratedTorsionPoly {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (π : R) (q n m : ℕ) :
    (iteratedTorsionPoly π q n m).map φ = iteratedTorsionPoly (φ π) q n m := by
  rw [iteratedTorsionPoly_def, FormalModuleHeight.map_iterEndoPoly,
    FormalModuleHeight.map_lubinTatePoly, map_one, iteratedTorsionPoly_def]
/-- For `2 ≤ q` and `1 ≤ n`, `iteratedTorsionPoly π q n m` is monic for every level `m : ℕ`. -/
theorem monic_iteratedTorsionPoly {R : Type*} [CommRing R] (π : R) {q n : ℕ}
    (hq : 2 ≤ q) (hn : 1 ≤ n) (m : ℕ) :
    (iteratedTorsionPoly π q n m).Monic :=
  FormalModuleHeight.monic_iterEndoPoly_lubinTatePoly π hq hn m
/-- Over `[Nontrivial R]`, `iteratedTorsionPoly π q n m` has exact degree `q ^ (m * n)` when
`2 ≤ q` and `1 ≤ n`. -/
theorem natDegree_iteratedTorsionPoly {R : Type*} [CommRing R] [Nontrivial R] (π : R) {q n : ℕ}
    (hq : 2 ≤ q) (hn : 1 ≤ n) (m : ℕ) :
    (iteratedTorsionPoly π q n m).natDegree = q ^ (m * n) :=
  FormalModuleHeight.natDegree_iterEndoPoly_lubinTatePoly π hq hn m
/-- For `1 ≤ q`, `iteratedTorsionPoly π q n m` has vanishing constant coefficient. -/
theorem coeff_zero_iteratedTorsionPoly {R : Type*} [CommRing R] (π : R) {q : ℕ}
    (hq : 1 ≤ q) (n m : ℕ) :
    (iteratedTorsionPoly π q n m).coeff 0 = 0 :=
  FormalModuleHeight.coeff_zero_iterEndoPoly_lubinTatePoly π hq n m
/-- For `2 ≤ q` and `1 ≤ n`, the linear tangent coefficient of `iteratedTorsionPoly π q n m`
equals `π ^ m`. -/
theorem coeff_one_iteratedTorsionPoly {R : Type*} [CommRing R] (π : R) {q n : ℕ}
    (hq : 2 ≤ q) (hn : 1 ≤ n) (m : ℕ) :
    (iteratedTorsionPoly π q n m).coeff 1 = π ^ m :=
  FormalModuleHeight.coeff_one_iterEndoPoly_lubinTatePoly π hq hn m
/-- Formal Lie-algebra tangent action: `(derivative (iteratedTorsionPoly π q n m)).eval 0 = π ^ m`
when `2 ≤ q` and `1 ≤ n`. -/
theorem eval_zero_derivative_iteratedTorsionPoly {R : Type*} [CommRing R] (π : R) {q n : ℕ}
    (hq : 2 ≤ q) (hn : 1 ≤ n) (m : ℕ) :
    (derivative (iteratedTorsionPoly π q n m)).eval 0 = π ^ m :=
  FormalModuleHeight.eval_zero_derivative_iterEndoPoly_lubinTatePoly π hq hn m
/-- Modulo any ideal `I` containing `π`, `iteratedTorsionPoly π q n m` reduces to
`X ^ (q ^ (m * n))`. -/
theorem map_mk_iteratedTorsionPoly {R : Type*} [CommRing R] {I : Ideal R} {π : R}
    (hπ : π ∈ I) (q n m : ℕ) :
    (iteratedTorsionPoly π q n m).map (Ideal.Quotient.mk I) = X ^ (q ^ (m * n)) :=
  FormalModuleHeight.map_mk_iterEndoPoly_lubinTatePoly hπ q n m
/-- Over `[Nontrivial R]` with `π ∈ I`, `2 ≤ q`, and `1 ≤ n`, `iteratedTorsionPoly π q n m` is a
distinguished height-$(m \cdot n)$ formal endomorphism polynomial. -/
theorem isDistinguishedHeightPoly_iteratedTorsionPoly {R : Type*} [CommRing R] [Nontrivial R]
    {I : Ideal R} {π : R} (hπ : π ∈ I) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (m : ℕ) :
    FormalModuleHeight.IsDistinguishedHeightPoly I q (m * n) (iteratedTorsionPoly π q n m) :=
  FormalModuleHeight.isDistinguishedHeightPoly_iterEndoPoly_lubinTatePoly hπ hq hn m
/-- Over `[Nontrivial R]` with `π ∈ I`, `2 ≤ q`, and `1 ≤ n`, `iteratedTorsionPoly π q n m` is a
distinguished Weierstrass polynomial of degree `q ^ (m * n)` relative to `I`. -/
theorem isDistinguishedWeierstrass_iteratedTorsionPoly {R : Type*} [CommRing R] [Nontrivial R]
    {I : Ideal R} {π : R} (hπ : π ∈ I) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (m : ℕ) :
    WeierstrassTorsion.IsDistinguishedWeierstrass I (q ^ (m * n)) (iteratedTorsionPoly π q n m) :=
  isDistinguishedWeierstrass_of_isDistinguishedHeightPoly
    (isDistinguishedHeightPoly_iteratedTorsionPoly hπ hq hn m)
/-- Coerced into `PowerSeries R`, `iteratedTorsionPoly π q n m` has formal height `m * n` with
respect to `(I, q)` and mod-`I` Weierstrass order `q ^ (m * n)` whenever `I ≠ ⊤`. -/
theorem isHeightEndoSeries_and_order_iteratedTorsionPoly {R : Type*} [CommRing R]
    {I : Ideal R} (hI : I ≠ ⊤) {π : R} (hπ : π ∈ I) {q n : ℕ}
    (hq : 2 ≤ q) (hn : 1 ≤ n) (m : ℕ) :
    FormalModuleHeight.IsHeightEndoSeries I q (m * n)
        ((iteratedTorsionPoly π q n m : Polynomial R) : PowerSeries R) ∧
      (((iteratedTorsionPoly π q n m : Polynomial R) : PowerSeries R).map
        (Ideal.Quotient.mk I)).order = (q ^ (m * n) : ℕ) := by
  have hser : FormalModuleHeight.IsHeightEndoSeries I q (m * n)
      ((iteratedTorsionPoly π q n m : Polynomial R) : PowerSeries R) :=
    (FormalModuleHeight.isHeightEndoPoly_iterEndoPoly_lubinTatePoly hπ hq hn m).isHeightEndoSeries
  exact ⟨hser, hser.order_map_mk_eq hI⟩
/-- Unconditional concrete producer 1 for `iteratedTorsionPoly`: at `(p, n, m) = (2, 2, 2)` over
`ℤ`, `iteratedTorsionPoly (2 : ℤ) 2 2 2` is monic of degree `16` with linear coefficient `4`. -/
theorem iteratedTorsionPoly_int_two_witness :
    (iteratedTorsionPoly (2 : ℤ) 2 2 2).Monic ∧
      (iteratedTorsionPoly (2 : ℤ) 2 2 2).natDegree = 16 ∧
      (iteratedTorsionPoly (2 : ℤ) 2 2 2).coeff 1 = 4 := by
  refine ⟨monic_iteratedTorsionPoly (2 : ℤ) (by decide) (by decide) 2, ?_, ?_⟩
  · rw [natDegree_iteratedTorsionPoly (2 : ℤ) (by decide) (by decide) 2]
    rfl
  · rw [coeff_one_iteratedTorsionPoly (2 : ℤ) (by decide) (by decide) 2]
    rfl
/-- Unconditional concrete producer 2 for `iteratedTorsionPoly`: at `(p, n, m) = (3, 2, 2)` over
`ℤ`, `iteratedTorsionPoly (3 : ℤ) 3 2 2` is monic of degree `81` with linear coefficient `9`. -/
theorem iteratedTorsionPoly_int_three_witness :
    (iteratedTorsionPoly (3 : ℤ) 3 2 2).Monic ∧
      (iteratedTorsionPoly (3 : ℤ) 3 2 2).natDegree = 81 ∧
      (iteratedTorsionPoly (3 : ℤ) 3 2 2).coeff 1 = 9 := by
  refine ⟨monic_iteratedTorsionPoly (3 : ℤ) (by decide) (by decide) 2, ?_, ?_⟩
  · rw [natDegree_iteratedTorsionPoly (3 : ℤ) (by decide) (by decide) 2]
    rfl
  · rw [coeff_one_iteratedTorsionPoly (3 : ℤ) (by decide) (by decide) 2]
    rfl
/-- For any distinguished height-$n$ polynomial `f` (`1 ≤ q`, `[Nontrivial R]`), the iterated
torsion coordinate algebra `AdjoinRoot (FormalModuleHeight.iterEndoPoly f m)` is unconditionally
free, finite, projective, and flat over `R` of exact `R`-rank `q ^ (m * n)`. -/
theorem adjoinRoot_iterEndoPoly_locallyFree {R : Type*} [CommRing R] [Nontrivial R]
    {I : Ideal R} {q : ℕ} (hq : 1 ≤ q) {n : ℕ} {f : Polynomial R}
    (hf : FormalModuleHeight.IsDistinguishedHeightPoly I q n f) (m : ℕ) :
    Module.Free R (AdjoinRoot (FormalModuleHeight.iterEndoPoly f m)) ∧
      Module.Finite R (AdjoinRoot (FormalModuleHeight.iterEndoPoly f m)) ∧
      Module.Projective R (AdjoinRoot (FormalModuleHeight.iterEndoPoly f m)) ∧
      Module.Flat R (AdjoinRoot (FormalModuleHeight.iterEndoPoly f m)) ∧
      Module.finrank R (AdjoinRoot (FormalModuleHeight.iterEndoPoly f m)) = q ^ (m * n) := by
  have hiter := hf.iterEndoPoly hq m
  exact ⟨WeierstrassTorsion.moduleFree_of_monic hiter.monic,
    WeierstrassTorsion.moduleFinite_of_monic hiter.monic,
    WeierstrassTorsion.moduleProjective_of_monic hiter.monic,
    WeierstrassTorsion.moduleFlat_of_monic hiter.monic,
    WeierstrassTorsion.finrank_adjoinRoot_eq_pow hiter.monic hiter.natDegree_eq⟩
/-- Rank-cardinality bridge: over `[Nontrivial R]` with `[NeZero q]`, the `R`-rank of
`AdjoinRoot (FormalModuleHeight.iterEndoPoly f m)` equals
`Fintype.card (KatzMazurBasis.LevelGrid n (q ^ m))` (`= q ^ (m * n)`). -/
theorem finrank_adjoinRoot_iterEndoPoly_eq_card_levelGrid {R : Type*} [CommRing R] [Nontrivial R]
    {I : Ideal R} {q n : ℕ} [NeZero q] {f : Polynomial R}
    (hf : FormalModuleHeight.IsDistinguishedHeightPoly I q n f) (m : ℕ) :
    Module.finrank R (AdjoinRoot (FormalModuleHeight.iterEndoPoly f m)) =
      Fintype.card (KatzMazurBasis.LevelGrid n (q ^ m)) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hiter := hf.iterEndoPoly hq m
  rw [WeierstrassTorsion.finrank_adjoinRoot_eq_pow hiter.monic hiter.natDegree_eq,
    KatzMazurBasis.card_levelGrid_prime_pow]
/-- Base-change rank invariance: along any ring homomorphism `φ : R →+* S` between nontrivial
commutative rings, `AdjoinRoot ((FormalModuleHeight.iterEndoPoly f m).map φ)` has `S`-rank
`q ^ (m * n)`, agreeing with the `R`-rank of `AdjoinRoot (FormalModuleHeight.iterEndoPoly f m)`. -/
theorem finrank_map_adjoinRoot_iterEndoPoly {R S : Type*} [CommRing R] [CommRing S]
    [Nontrivial R] [Nontrivial S] (φ : R →+* S) {I : Ideal R} {q : ℕ} (hq : 1 ≤ q) {n : ℕ}
    {f : Polynomial R} (hf : FormalModuleHeight.IsDistinguishedHeightPoly I q n f) (m : ℕ) :
    Module.finrank S (AdjoinRoot ((FormalModuleHeight.iterEndoPoly f m).map φ)) = q ^ (m * n) ∧
      Module.finrank S (AdjoinRoot ((FormalModuleHeight.iterEndoPoly f m).map φ)) =
        Module.finrank R (AdjoinRoot (FormalModuleHeight.iterEndoPoly f m)) := by
  have hiter := hf.iterEndoPoly hq m
  refine ⟨?_, WeierstrassTorsion.finrank_map_eq_finrank φ hiter.monic⟩
  rw [WeierstrassTorsion.finrank_map_of_monic φ hiter.monic, hiter.natDegree_eq]
/-- Constant fiber rank across `Spec R`: for every prime ideal `P : Ideal R`, the fiber coordinate
ring `AdjoinRoot ((FormalModuleHeight.iterEndoPoly f m).map (Ideal.Quotient.mk P))` over `R ⧸ P`
has rank `q ^ (m * n)`. -/
theorem finrank_primeQuotient_iterEndoPoly {R : Type*} [CommRing R]
    (P : Ideal R) [P.IsPrime] {I : Ideal R} {q : ℕ} (hq : 1 ≤ q) {n : ℕ}
    {f : Polynomial R} (hf : FormalModuleHeight.IsDistinguishedHeightPoly I q n f) (m : ℕ) :
    Module.finrank (R ⧸ P)
      (AdjoinRoot ((FormalModuleHeight.iterEndoPoly f m).map (Ideal.Quotient.mk P))) =
      q ^ (m * n) := by
  have hnt : Nontrivial R := RingHom.domain_nontrivial (Ideal.Quotient.mk P)
  have hiter := hf.iterEndoPoly hq m
  rw [WeierstrassTorsion.finrank_primeQuotient_of_monic P hiter.monic, hiter.natDegree_eq]
/-- Special-fiber nilpotency: in `AdjoinRoot ((FormalModuleHeight.iterEndoPoly f m).map
(Ideal.Quotient.mk I))`, the canonical generator vanishes at the `q ^ (m * n)`-th power and is
nilpotent. -/
theorem isNilpotent_specialFiber_root_iterEndoPoly {R : Type*} [CommRing R] [Nontrivial R]
    {I : Ideal R} {q : ℕ} (hq : 1 ≤ q) {n : ℕ} {f : Polynomial R}
    (hf : FormalModuleHeight.IsDistinguishedHeightPoly I q n f) (m : ℕ) :
    AdjoinRoot.root ((FormalModuleHeight.iterEndoPoly f m).map (Ideal.Quotient.mk I)) ^
        (q ^ (m * n)) = 0 ∧
      IsNilpotent
        (AdjoinRoot.root ((FormalModuleHeight.iterEndoPoly f m).map (Ideal.Quotient.mk I))) := by
  have hdw := isDistinguishedWeierstrass_iterEndoPoly hq hf m
  exact ⟨hdw.specialFiber_root_pow_eq_zero, hdw.isNilpotent_specialFiber_root⟩
/-- Whenever `f.coeff 0 = 0` (`f(0) = 0`), the $m$-th iterate `FormalModuleHeight.iterEndoPoly f m`
divides the $(m + 1)$-st iterate `FormalModuleHeight.iterEndoPoly f (m + 1)` in `R[X]`. -/
theorem iterEndoPoly_dvd_succ {R : Type*} [CommRing R] {f : Polynomial R}
    (hf0 : f.coeff 0 = 0) (m : ℕ) :
    FormalModuleHeight.iterEndoPoly f m ∣ FormalModuleHeight.iterEndoPoly f (m + 1) := by
  rcases Polynomial.X_dvd_iff.mpr hf0 with ⟨g, hg⟩
  refine ⟨g.comp (FormalModuleHeight.iterEndoPoly f m), ?_⟩
  conv_lhs => rw [FormalModuleHeight.iterEndoPoly_succ, hg, Polynomial.mul_comp, Polynomial.X_comp]
  rw [← hg]
/-- Tower divisibility across arbitrary levels `m₁ ≤ m₂` whenever `f.coeff 0 = 0`. -/
theorem iterEndoPoly_dvd_of_le {R : Type*} [CommRing R] {f : Polynomial R}
    (hf0 : f.coeff 0 = 0) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    FormalModuleHeight.iterEndoPoly f m₁ ∣ FormalModuleHeight.iterEndoPoly f m₂ := by
  rcases Nat.exists_eq_add_of_le hle with ⟨d, rfl⟩
  clear hle
  induction d with
  | zero =>
    rw [Nat.add_zero]
  | succ d ih =>
    rw [Nat.add_succ]
    exact dvd_trans ih (iterEndoPoly_dvd_succ hf0 (m₁ + d))
/-- Divisibility `iteratedTorsionPoly π q n m ∣ iteratedTorsionPoly π q n (m + 1)` for `1 ≤ q`. -/
theorem iteratedTorsionPoly_dvd_succ {R : Type*} [CommRing R] (π : R) {q : ℕ}
    (hq : 1 ≤ q) (n m : ℕ) :
    iteratedTorsionPoly π q n m ∣ iteratedTorsionPoly π q n (m + 1) :=
  iterEndoPoly_dvd_succ (FormalModuleHeight.coeff_zero_lubinTatePoly π 1 hq n) m
/-- Closed-subscheme level-transition `R`-algebra homomorphism
`AdjoinRoot (iterEndoPoly f m₂) →ₐ[R] AdjoinRoot (iterEndoPoly f m₁)` dual to the inclusion
$\mathcal{G}[\pi^{m_1}] \hookrightarrow \mathcal{G}[\pi^{m_2}]$ for `m₁ ≤ m₂` (`f.coeff 0 = 0`). -/
def iterTorsionTransitionHom {R : Type*} [CommRing R] {f : Polynomial R}
    (hf0 : f.coeff 0 = 0) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    AdjoinRoot (FormalModuleHeight.iterEndoPoly f m₂) →ₐ[R]
      AdjoinRoot (FormalModuleHeight.iterEndoPoly f m₁) :=
  WeierstrassTorsion.torsionDivProj (iterEndoPoly_dvd_of_le hf0 hle)
/-- Definitional unfolding of `iterTorsionTransitionHom`. -/
theorem iterTorsionTransitionHom_def {R : Type*} [CommRing R] {f : Polynomial R}
    (hf0 : f.coeff 0 = 0) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    iterTorsionTransitionHom hf0 hle =
      WeierstrassTorsion.torsionDivProj (iterEndoPoly_dvd_of_le hf0 hle) := rfl
/-- `iterTorsionTransitionHom` maps the canonical generator at level `m₂` to level `m₁`. -/
@[simp] theorem iterTorsionTransitionHom_root {R : Type*} [CommRing R] {f : Polynomial R}
    (hf0 : f.coeff 0 = 0) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    iterTorsionTransitionHom hf0 hle
      (AdjoinRoot.root (FormalModuleHeight.iterEndoPoly f m₂)) =
      AdjoinRoot.root (FormalModuleHeight.iterEndoPoly f m₁) :=
  WeierstrassTorsion.torsionDivProj_root (iterEndoPoly_dvd_of_le hf0 hle)
/-- Surjectivity of `iterTorsionTransitionHom`, reflecting that $\mathcal{G}[\pi^{m_1}]$ embeds as
a closed subscheme of $\mathcal{G}[\pi^{m_2}]$ for `m₁ ≤ m₂`. -/
theorem iterTorsionTransitionHom_surjective {R : Type*} [CommRing R] {f : Polynomial R}
    (hf0 : f.coeff 0 = 0) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    Function.Surjective (iterTorsionTransitionHom hf0 hle) :=
  WeierstrassTorsion.torsionDivProj_surjective (iterEndoPoly_dvd_of_le hf0 hle)
/-- Unconditional Lubin–Tate specialization of `iterTorsionTransitionHom` at `(p, n) = (2, 2)` over
`ℤ` (`m₁ = 1 ≤ 2 = m₂`). -/
theorem iterTorsionTransitionHom_int_two_surjective :
    Function.Surjective
      (iterTorsionTransitionHom
        (FormalModuleHeight.coeff_zero_lubinTatePoly (2 : ℤ) 1 (by decide : 1 ≤ 2) 2)
        (by decide : 1 ≤ 2)) :=
  iterTorsionTransitionHom_surjective _ (by decide : 1 ≤ 2)
/-- Unconditional Lubin–Tate specialization of `iterTorsionTransitionHom` at `(p, n) = (3, 2)` over
`ℤ` (`m₁ = 1 ≤ 2 = m₂`). -/
theorem iterTorsionTransitionHom_int_three_surjective :
    Function.Surjective
      (iterTorsionTransitionHom
        (FormalModuleHeight.coeff_zero_lubinTatePoly (3 : ℤ) 1 (by decide : 1 ≤ 3) 2)
        (by decide : 1 ≤ 2)) :=
  iterTorsionTransitionHom_surjective _ (by decide : 1 ≤ 2)

end IteratedTorsionQuotients

/-! ### 2. Cartier Divisor Rigidity, Formal Drinfeld $\pi^m$-Bases & $\mathrm{GL}_n$-Towers -/

section CartierRigidityAndDrinfeldTowers

/-- Exact polynomial identity identifying `CartierDivisor.cartierDivisorPoly φ` with
`KatzMazurBasis.drinfeldDivisor φ` for any finite index type `A`. -/
theorem cartierDivisorPoly_eq_drinfeldDivisor {A R : Type*} [Fintype A] [CommRing R]
    (φ : A → R) :
    CartierDivisor.cartierDivisorPoly φ = KatzMazurBasis.drinfeldDivisor φ := by
  rw [CartierDivisor.cartierDivisorPoly_def, KatzMazurBasis.drinfeldDivisor_def]
/-- Exact bridge between `KatzMazurBasis.IsDrinfeldLevelMap D φ` and
`CartierDivisor.IsExactCartierDivisor φ D` anchored at `φ 0 = 0`. -/
theorem isDrinfeldLevelMap_iff_isExactCartierDivisor {A R : Type*} [Fintype A] [Zero A]
    [CommRing R] (D : Polynomial R) (φ : A → R) :
    KatzMazurBasis.IsDrinfeldLevelMap D φ ↔
      φ 0 = 0 ∧ CartierDivisor.IsExactCartierDivisor φ D := by
  rw [KatzMazurBasis.isDrinfeldLevelMap_iff, CartierDivisor.isExactCartierDivisor_def,
    cartierDivisorPoly_eq_drinfeldDivisor]
/-- **Katz–Mazur Monic Sub-Divisor Rigidity for Drinfeld Level Maps**: for any monic polynomial
`D : Polynomial R` of degree `Fintype.card A`, `KatzMazurBasis.IsDrinfeldLevelMap D φ` is
equivalent to `φ 0 = 0` together with schematic sub-divisor inclusion
`CartierDivisor.IsSubCartierDivisor φ D` (`cartierDivisorPoly φ ∣ D`). -/
theorem isDrinfeldLevelMap_iff_isSubCartierDivisor_of_monic {A R : Type*} [Fintype A] [Zero A]
    [CommRing R] {D : Polynomial R} (hD : D.Monic) (hdeg : D.natDegree = Fintype.card A)
    (φ : A → R) :
    KatzMazurBasis.IsDrinfeldLevelMap D φ ↔
      φ 0 = 0 ∧ CartierDivisor.IsSubCartierDivisor φ D := by
  rw [isDrinfeldLevelMap_iff_isExactCartierDivisor,
    CartierDivisor.isSubCartierDivisor_iff_isExactCartierDivisor_of_monic φ hD hdeg]
/-- Canonical `R`-algebra coordinate isomorphism
`AdjoinRoot (KatzMazurBasis.drinfeldDivisor φ) ≃ₐ[R] AdjoinRoot D` induced by a Drinfeld level map
via `CartierDivisor.exactCartierDivisorAlgEquiv`. -/
def drinfeldLevelAlgEquiv {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    {D : Polynomial R} {φ : A → R} (hφ : KatzMazurBasis.IsDrinfeldLevelMap D φ) :
    AdjoinRoot (KatzMazurBasis.drinfeldDivisor φ) ≃ₐ[R] AdjoinRoot D :=
  (AdjoinRoot.algEquivOfEq R (KatzMazurBasis.drinfeldDivisor φ)
      (CartierDivisor.cartierDivisorPoly φ) (cartierDivisorPoly_eq_drinfeldDivisor φ).symm).trans
    (CartierDivisor.exactCartierDivisorAlgEquiv
      ((isDrinfeldLevelMap_iff_isExactCartierDivisor D φ).mp hφ).2).symm
/-- Definitional unfolding of `drinfeldLevelAlgEquiv`. -/
theorem drinfeldLevelAlgEquiv_def {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    {D : Polynomial R} {φ : A → R} (hφ : KatzMazurBasis.IsDrinfeldLevelMap D φ) :
    drinfeldLevelAlgEquiv hφ =
      (AdjoinRoot.algEquivOfEq R (KatzMazurBasis.drinfeldDivisor φ)
          (CartierDivisor.cartierDivisorPoly φ)
          (cartierDivisorPoly_eq_drinfeldDivisor φ).symm).trans
        (CartierDivisor.exactCartierDivisorAlgEquiv
          ((isDrinfeldLevelMap_iff_isExactCartierDivisor D φ).mp hφ).2).symm := rfl
/-- `drinfeldLevelAlgEquiv hφ` sends `AdjoinRoot.root (drinfeldDivisor φ)` to
`AdjoinRoot.root D`. -/
@[simp] theorem drinfeldLevelAlgEquiv_root {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    {D : Polynomial R} {φ : A → R} (hφ : KatzMazurBasis.IsDrinfeldLevelMap D φ) :
    drinfeldLevelAlgEquiv hφ (AdjoinRoot.root (KatzMazurBasis.drinfeldDivisor φ)) =
      AdjoinRoot.root D := by
  have hexact : CartierDivisor.IsExactCartierDivisor φ D :=
    ((isDrinfeldLevelMap_iff_isExactCartierDivisor D φ).mp hφ).2
  have hassoc :
      Associated (KatzMazurBasis.drinfeldDivisor φ) (CartierDivisor.cartierDivisorPoly φ) := by
    rw [cartierDivisorPoly_eq_drinfeldDivisor]
  have h1 :
      AdjoinRoot.algEquivOfEq R (KatzMazurBasis.drinfeldDivisor φ)
        (CartierDivisor.cartierDivisorPoly φ) (cartierDivisorPoly_eq_drinfeldDivisor φ).symm
        (AdjoinRoot.root (KatzMazurBasis.drinfeldDivisor φ)) =
        AdjoinRoot.root (CartierDivisor.cartierDivisorPoly φ) :=
    AdjoinRoot.algEquivOfAssociated_root _ _ hassoc
  rw [drinfeldLevelAlgEquiv_def, AlgEquiv.trans_apply, h1]
  apply (CartierDivisor.exactCartierDivisorAlgEquiv hexact).injective
  rw [AlgEquiv.apply_symm_apply, CartierDivisor.exactCartierDivisorAlgEquiv_root]
/-- Unconditional witness 1 for `drinfeldLevelAlgEquiv`: étale mod-`5` basis equivalence. -/
theorem drinfeldLevelAlgEquiv_etaleModFive_root :
    drinfeldLevelAlgEquiv KatzMazurBasis.isDrinfeldLevelMap_etaleModFiveBasis
      (AdjoinRoot.root (KatzMazurBasis.drinfeldDivisor KatzMazurBasis.etaleModFiveBasis)) =
      AdjoinRoot.root (X ^ 5 - X : Polynomial (ZMod 5)) :=
  drinfeldLevelAlgEquiv_root KatzMazurBasis.isDrinfeldLevelMap_etaleModFiveBasis
/-- Unconditional witness 2 for `drinfeldLevelAlgEquiv`: supersingular mod-`3` basis equivalence. -/
theorem drinfeldLevelAlgEquiv_supersingularModThree_root :
    drinfeldLevelAlgEquiv
        KatzMazurBasis.isHomDrinfeldBasis_supersingularModThreeBasis.isDrinfeldLevelMap
      (AdjoinRoot.root
        (KatzMazurBasis.drinfeldDivisor KatzMazurBasis.supersingularModThreeBasis)) =
      AdjoinRoot.root (X ^ 9 : Polynomial (ZMod 3)) :=
  drinfeldLevelAlgEquiv_root
    KatzMazurBasis.isHomDrinfeldBasis_supersingularModThreeBasis.isDrinfeldLevelMap
/-- Combined Cartier–Drinfeld Rigidity Theorem: if `D : Polynomial R` is monic of degree
`Fintype.card A`, `φ 0 = 0`, and `CartierDivisor.IsSubCartierDivisor φ D`, then `φ` is a Drinfeld
level map for `D` and `AdjoinRoot (KatzMazurBasis.drinfeldDivisor φ)` is canonically `R`-algebra
isomorphic to `AdjoinRoot D`. -/
theorem isDrinfeldLevelMap_and_algEquiv_of_isSubCartierDivisor {A R : Type*} [Fintype A] [Zero A]
    [CommRing R] {D : Polynomial R} (hD : D.Monic) (hdeg : D.natDegree = Fintype.card A)
    {φ : A → R} (h0 : φ 0 = 0) (hsub : CartierDivisor.IsSubCartierDivisor φ D) :
    KatzMazurBasis.IsDrinfeldLevelMap D φ ∧
      Nonempty (AdjoinRoot (KatzMazurBasis.drinfeldDivisor φ) ≃ₐ[R] AdjoinRoot D) := by
  have hφ : KatzMazurBasis.IsDrinfeldLevelMap D φ :=
    (isDrinfeldLevelMap_iff_isSubCartierDivisor_of_monic hD hdeg φ).mpr ⟨h0, hsub⟩
  exact ⟨hφ, ⟨drinfeldLevelAlgEquiv hφ⟩⟩
/-- Canonical `R`-algebra torsion-point evaluation section `AdjoinRoot D →ₐ[R] R` attached to each
index `a : A` of a Drinfeld level map `hφ : KatzMazurBasis.IsDrinfeldLevelMap D φ` via
`WeierstrassTorsion.torsionPointEquiv D R`. -/
def drinfeldSectionEvalHom {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    {D : Polynomial R} {φ : A → R} (hφ : KatzMazurBasis.IsDrinfeldLevelMap D φ) (a : A) :
    AdjoinRoot D →ₐ[R] R :=
  (WeierstrassTorsion.torsionPointEquiv D R).symm
    ⟨φ a, by
      rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
      exact hφ.eval_eq_zero a⟩
/-- Definitional unfolding of `drinfeldSectionEvalHom`. -/
theorem drinfeldSectionEvalHom_def {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    {D : Polynomial R} {φ : A → R} (hφ : KatzMazurBasis.IsDrinfeldLevelMap D φ) (a : A) :
    drinfeldSectionEvalHom hφ a =
      (WeierstrassTorsion.torsionPointEquiv D R).symm
        ⟨φ a, by
          rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
          exact hφ.eval_eq_zero a⟩ := rfl
/-- Evaluating `drinfeldSectionEvalHom hφ a` on `AdjoinRoot.root D` recovers `φ a`. -/
@[simp] theorem drinfeldSectionEvalHom_root {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    {D : Polynomial R} {φ : A → R} (hφ : KatzMazurBasis.IsDrinfeldLevelMap D φ) (a : A) :
    drinfeldSectionEvalHom hφ a (AdjoinRoot.root D) = φ a := by
  rw [drinfeldSectionEvalHom_def, WeierstrassTorsion.torsionPointEquiv_symm_apply_root]
/-- Evaluating `drinfeldSectionEvalHom hφ a` on a quotient class `AdjoinRoot.mk D p` evaluates `p`
at `φ a`. -/
@[simp] theorem drinfeldSectionEvalHom_mk {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    {D : Polynomial R} {φ : A → R} (hφ : KatzMazurBasis.IsDrinfeldLevelMap D φ)
    (a : A) (p : Polynomial R) :
    drinfeldSectionEvalHom hφ a (AdjoinRoot.mk D p) = p.eval (φ a) := by
  rw [drinfeldSectionEvalHom_def, WeierstrassTorsion.torsionPointEquiv_symm_apply_mk]
  rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
/-- At `a = 0`, `drinfeldSectionEvalHom hφ 0` annihilates `AdjoinRoot.root D` (the identity section
of the torsion group scheme). -/
theorem drinfeldSectionEvalHom_zero_root {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    {D : Polynomial R} {φ : A → R} (hφ : KatzMazurBasis.IsDrinfeldLevelMap D φ) :
    drinfeldSectionEvalHom hφ 0 (AdjoinRoot.root D) = 0 := by
  rw [drinfeldSectionEvalHom_root, hφ.map_zero]
/-- Over `[Nontrivial R]` when `D.Separable`, `a ↦ drinfeldSectionEvalHom hφ a` embeds `A`
injectively into `AdjoinRoot D →ₐ[R] R`. -/
theorem drinfeldSectionEvalHom_injective_of_separable {A R : Type*} [Fintype A] [Zero A]
    [CommRing R] [Nontrivial R] {D : Polynomial R} {φ : A → R}
    (hφ : KatzMazurBasis.IsDrinfeldLevelMap D φ) (hsep : D.Separable) :
    Function.Injective (drinfeldSectionEvalHom hφ) := by
  intro a b hab
  have hval : drinfeldSectionEvalHom hφ a (AdjoinRoot.root D) =
      drinfeldSectionEvalHom hφ b (AdjoinRoot.root D) :=
    congrArg (fun ψ => ψ (AdjoinRoot.root D)) hab
  rw [drinfeldSectionEvalHom_root, drinfeldSectionEvalHom_root] at hval
  exact hφ.injective_of_separable hsep hval
/-- Unconditional witness 1 for `drinfeldSectionEvalHom`: étale evaluation over `ZMod 5`. -/
theorem drinfeldSectionEvalHom_etaleModFive_one :
    drinfeldSectionEvalHom KatzMazurBasis.isDrinfeldLevelMap_etaleModFiveBasis (fun _ => 1)
      (AdjoinRoot.root (X ^ 5 - X : Polynomial (ZMod 5))) = (1 : ZMod 5) := by
  rw [drinfeldSectionEvalHom_root, KatzMazurBasis.etaleModFiveBasis_apply]
/-- Unconditional witness 2 for `drinfeldSectionEvalHom`: supersingular evaluation over `ZMod 3`. -/
theorem drinfeldSectionEvalHom_supersingularModThree_zero :
    drinfeldSectionEvalHom
      KatzMazurBasis.isHomDrinfeldBasis_supersingularModThreeBasis.isDrinfeldLevelMap 0
      (AdjoinRoot.root (X ^ 9 : Polynomial (ZMod 3))) = (0 : ZMod 3) :=
  drinfeldSectionEvalHom_zero_root
    KatzMazurBasis.isHomDrinfeldBasis_supersingularModThreeBasis.isDrinfeldLevelMap
/-- A *formal level-$q^m$ Drinfeld basis* on a height-$n$ formal division polynomial `f` modulo `I`
with addition law `addLaw` is a map `φ : LevelGrid n (q ^ m) → R` such that `f` satisfies
`FormalModuleHeight.IsDistinguishedHeightPoly I q n f` and `φ` is a homomorphism Drinfeld basis for
`(addLaw, FormalModuleHeight.iterEndoPoly f m)`. -/
def IsFormalDrinfeldBasis {R : Type*} [CommRing R] (I : Ideal R) (q n m : ℕ) [NeZero q]
    (addLaw : R → R → R) (f : Polynomial R)
    (φ : KatzMazurBasis.LevelGrid n (q ^ m) → R) : Prop :=
  FormalModuleHeight.IsDistinguishedHeightPoly I q n f ∧
    KatzMazurBasis.IsHomDrinfeldBasis addLaw (FormalModuleHeight.iterEndoPoly f m) φ
/-- Definitional unfolding characterization of `IsFormalDrinfeldBasis`. -/
@[simp] theorem isFormalDrinfeldBasis_iff {R : Type*} [CommRing R] (I : Ideal R)
    (q n m : ℕ) [NeZero q] (addLaw : R → R → R) (f : Polynomial R)
    (φ : KatzMazurBasis.LevelGrid n (q ^ m) → R) :
    IsFormalDrinfeldBasis I q n m addLaw f φ ↔
      FormalModuleHeight.IsDistinguishedHeightPoly I q n f ∧
        KatzMazurBasis.IsHomDrinfeldBasis addLaw
          (FormalModuleHeight.iterEndoPoly f m) φ := Iff.rfl
/-- Distinguished height-$n$ endomorphism projection from `IsFormalDrinfeldBasis`. -/
theorem IsFormalDrinfeldBasis.isDistinguishedHeightPoly {R : Type*} [CommRing R]
    {I : Ideal R} {q n m : ℕ} [NeZero q] {addLaw : R → R → R} {f : Polynomial R}
    {φ : KatzMazurBasis.LevelGrid n (q ^ m) → R}
    (h : IsFormalDrinfeldBasis I q n m addLaw f φ) :
    FormalModuleHeight.IsDistinguishedHeightPoly I q n f := h.1
/-- Underlying homomorphism Drinfeld basis on `iterEndoPoly f m` from `IsFormalDrinfeldBasis`. -/
theorem IsFormalDrinfeldBasis.isHomDrinfeldBasis {R : Type*} [CommRing R]
    {I : Ideal R} {q n m : ℕ} [NeZero q] {addLaw : R → R → R} {f : Polynomial R}
    {φ : KatzMazurBasis.LevelGrid n (q ^ m) → R}
    (h : IsFormalDrinfeldBasis I q n m addLaw f φ) :
    KatzMazurBasis.IsHomDrinfeldBasis addLaw (FormalModuleHeight.iterEndoPoly f m) φ := h.2
/-- Underlying Cartier-divisor level map from `IsFormalDrinfeldBasis`. -/
theorem IsFormalDrinfeldBasis.isDrinfeldLevelMap {R : Type*} [CommRing R]
    {I : Ideal R} {q n m : ℕ} [NeZero q] {addLaw : R → R → R} {f : Polynomial R}
    {φ : KatzMazurBasis.LevelGrid n (q ^ m) → R}
    (h : IsFormalDrinfeldBasis I q n m addLaw f φ) :
    KatzMazurBasis.IsDrinfeldLevelMap (FormalModuleHeight.iterEndoPoly f m) φ :=
  h.isHomDrinfeldBasis.isDrinfeldLevelMap
/-- Over `[Nontrivial R]`, `IsFormalDrinfeldBasis` upgrades `CartierDivisor.IsSubCartierDivisor`
automatically to exact equality via monic degree matching `q ^ (m * n) = |LevelGrid n (q ^ m)|`. -/
theorem isFormalDrinfeldBasis_iff_isSubCartierDivisor {R : Type*} [CommRing R] [Nontrivial R]
    (I : Ideal R) (q n m : ℕ) [NeZero q] (addLaw : R → R → R) {f : Polynomial R}
    (hf : FormalModuleHeight.IsDistinguishedHeightPoly I q n f)
    (φ : KatzMazurBasis.LevelGrid n (q ^ m) → R) :
    IsFormalDrinfeldBasis I q n m addLaw f φ ↔
      (∀ u v, addLaw (φ u) (φ v) = φ (u + v)) ∧ φ 0 = 0 ∧
        CartierDivisor.IsSubCartierDivisor φ (FormalModuleHeight.iterEndoPoly f m) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hiter := hf.iterEndoPoly hq m
  have hdeg : (FormalModuleHeight.iterEndoPoly f m).natDegree =
      Fintype.card (KatzMazurBasis.LevelGrid n (q ^ m)) := by
    rw [hiter.natDegree_eq, KatzMazurBasis.card_levelGrid_prime_pow]
  rw [isFormalDrinfeldBasis_iff, and_iff_right hf, KatzMazurBasis.isHomDrinfeldBasis_iff,
    isDrinfeldLevelMap_iff_isSubCartierDivisor_of_monic hiter.monic hdeg φ]

private lemma iterEndoPoly_X_pow {R : Type*} [CommRing R] (d m : ℕ) :
    FormalModuleHeight.iterEndoPoly (X ^ d : Polynomial R) m = X ^ (d ^ m) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [FormalModuleHeight.iterEndoPoly_succ, ih, pow_comp, X_comp, ← pow_mul, pow_succ]
/-- Unconditional general producer 1 for `IsFormalDrinfeldBasis`: over any nontrivial commutative
ring `R`, `0 : LevelGrid n (q ^ m) → R` is a formal Drinfeld basis for the pure Frobenius power
`X ^ (q ^ n)` relative to any ideal `I`. -/
theorem isFormalDrinfeldBasis_X_pow_zero {R : Type*} [CommRing R] [Nontrivial R]
    (I : Ideal R) (q n m : ℕ) [NeZero q] :
    IsFormalDrinfeldBasis I q n m (· + ·) (X ^ (q ^ n) : Polynomial R) 0 := by
  have hpos : 0 < q ^ n := Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne q))
  refine ⟨?_, ?_⟩
  · rw [FormalModuleHeight.isDistinguishedHeightPoly_iff_isDistinguishedAt]
    refine ⟨?_, natDegree_X_pow (q ^ n), ⟨⟨fun {k} hk => ?_⟩, monic_X_pow (q ^ n)⟩⟩
    · rw [coeff_X_pow, ite_eq_right (ne_of_lt hpos)]
    · rw [natDegree_X_pow] at hk
      rw [coeff_X_pow, ite_eq_right (ne_of_lt hk)]
      exact I.zero_mem
  · rw [iterEndoPoly_X_pow, ← pow_mul, mul_comm,
      ← KatzMazurBasis.card_levelGrid_prime_pow n q m]
    exact KatzMazurBasis.isHomDrinfeldBasis_add_zero
/-- Unconditional concrete producer 2 for `IsFormalDrinfeldBasis`: étale separable level-`5` basis
on `lubinTatePoly (-1) 1 5 1 = X ^ 5 - X` over `ZMod 5`. -/
theorem isFormalDrinfeldBasis_etaleModFive :
    IsFormalDrinfeldBasis (Ideal.span {(-1 : ZMod 5)}) 5 1 1 (· + ·)
      (FormalModuleHeight.lubinTatePoly (-1 : ZMod 5) 1 5 1)
      KatzMazurBasis.etaleModFiveBasis := by
  have hnt : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨FormalModuleHeight.isDistinguishedHeightPoly_lubinTatePoly_one
    (Ideal.mem_span_singleton_self (-1 : ZMod 5)) (by decide : 2 ≤ 5) (le_refl 1), ?_⟩
  have hpoly : FormalModuleHeight.iterEndoPoly
      (FormalModuleHeight.lubinTatePoly (-1 : ZMod 5) 1 5 1) 1 =
      (X ^ 5 - X : Polynomial (ZMod 5)) := by
    rw [FormalModuleHeight.iterEndoPoly_one, FormalModuleHeight.lubinTatePoly_def,
      map_neg, map_one, pow_one]
    ring
  rw [hpoly]
  exact KatzMazurBasis.isHomDrinfeldBasis_etaleModFiveBasis
/-- Unconditional concrete producer 3 for `IsFormalDrinfeldBasis`: height-`2` supersingular
level-`3` Lubin–Tate basis over `ZMod 3` at the proper ideal `⊥`. -/
theorem isFormalDrinfeldBasis_supersingularModThree :
    IsFormalDrinfeldBasis (⊥ : Ideal (ZMod 3)) 3 2 1 (· + ·)
      (FormalModuleHeight.lubinTatePoly (0 : ZMod 3) 1 3 2)
      KatzMazurBasis.supersingularModThreeBasis := by
  have hnt : Nontrivial (ZMod 3) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨FormalModuleHeight.isDistinguishedHeightPoly_lubinTatePoly_one
    (Submodule.zero_mem (⊥ : Ideal (ZMod 3))) (by decide : 2 ≤ 3) (by decide : 1 ≤ 2), ?_⟩
  have hpoly : FormalModuleHeight.iterEndoPoly
      (FormalModuleHeight.lubinTatePoly (0 : ZMod 3) 1 3 2) 1 =
      (X ^ 9 : Polynomial (ZMod 3)) := by
    rw [FormalModuleHeight.iterEndoPoly_one, FormalModuleHeight.lubinTatePoly_def,
      map_zero, map_one, zero_mul, zero_add, one_mul]
    norm_num
  rw [hpoly]
  exact KatzMazurBasis.isHomDrinfeldBasis_supersingularModThreeBasis
/-- Functorial base change of `IsFormalDrinfeldBasis` along `ψ : R →+* S` (`[Nontrivial S]`)
mapping `I` into `J` and intertwining the formal addition laws. -/
theorem IsFormalDrinfeldBasis.baseChange {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    {I : Ideal R} {J : Ideal S} {q n m : ℕ} [NeZero q]
    {addLaw₁ : R → R → R} {addLaw₂ : S → S → S} (ψ : R →+* S) (hIJ : I.map ψ ≤ J)
    (hψ : ∀ x y : R, ψ (addLaw₁ x y) = addLaw₂ (ψ x) (ψ y)) {f : Polynomial R}
    {φ : KatzMazurBasis.LevelGrid n (q ^ m) → R}
    (h : IsFormalDrinfeldBasis I q n m addLaw₁ f φ) :
    IsFormalDrinfeldBasis J q n m addLaw₂ (f.map ψ) (ψ ∘ φ) := by
  refine ⟨⟨h.isDistinguishedHeightPoly.monic.map ψ, ?_,
    h.isDistinguishedHeightPoly.isHeightEndoPoly.map hIJ⟩, ?_⟩
  · rw [h.isDistinguishedHeightPoly.monic.natDegree_map ψ,
      h.isDistinguishedHeightPoly.natDegree_eq]
  · rw [← FormalModuleHeight.map_iterEndoPoly]
    exact h.isHomDrinfeldBasis.baseChange ψ hψ
/-- Right $\mathrm{GL}_n(\mathbb{Z}/q^m\mathbb{Z})$-invariance of `IsFormalDrinfeldBasis`. -/
theorem isFormalDrinfeldBasis_actGL_iff {R : Type*} [CommRing R] (I : Ideal R)
    (q n m : ℕ) [NeZero q] (addLaw : R → R → R) (f : Polynomial R)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod (q ^ m)))
    (φ : KatzMazurBasis.LevelGrid n (q ^ m) → R) :
    IsFormalDrinfeldBasis I q n m addLaw f (KatzMazurBasis.actGL g φ) ↔
      IsFormalDrinfeldBasis I q n m addLaw f φ := by
  rw [isFormalDrinfeldBasis_iff, isFormalDrinfeldBasis_iff,
    KatzMazurBasis.isHomDrinfeldBasis_actGL_iff]
/-- **Étale $\mathrm{GL}_n(\mathbb{Z}/q^m\mathbb{Z})$-Torsor Theorem for Formal Drinfeld Bases**:
over any integral domain `R`, if `(FormalModuleHeight.iterEndoPoly f m).Separable`, then
$\mathrm{GL}_n(\mathbb{Z}/q^m\mathbb{Z})$ acts simply transitively via `KatzMazurBasis.actGL` on
`IsFormalDrinfeldBasis I q n m addLaw f`. -/
theorem existsUnique_actGL_of_isFormalDrinfeldBasis_of_separable {R : Type*} [CommRing R]
    [IsDomain R] {I : Ideal R} {q n m : ℕ} [NeZero q] {addLaw : R → R → R} {f : Polynomial R}
    {φ₁ φ₂ : KatzMazurBasis.LevelGrid n (q ^ m) → R}
    (h₁ : IsFormalDrinfeldBasis I q n m addLaw f φ₁)
    (h₂ : IsFormalDrinfeldBasis I q n m addLaw f φ₂)
    (hsep : (FormalModuleHeight.iterEndoPoly f m).Separable) :
    ∃! g : Matrix.GeneralLinearGroup (Fin n) (ZMod (q ^ m)),
      KatzMazurBasis.actGL g φ₂ = φ₁ :=
  KatzMazurBasis.existsUnique_actGL_of_isHomDrinfeldBasis_of_separable
    h₁.isHomDrinfeldBasis h₂.isHomDrinfeldBasis hsep
/-- Exact unification of `KatzMazurBasis.reduceGL n q (q ^ m)` and
`RegularLocalFlatness.reduceGL n (dvd_mul_left (q ^ m) q)`. -/
theorem reduceGL_katzMazur_eq_regularLocalFlatness (n q m : ℕ) :
    KatzMazurBasis.reduceGL n q (q ^ m) =
      RegularLocalFlatness.reduceGL n (dvd_mul_left (q ^ m) q) := by
  ext g i j
  rw [KatzMazurBasis.reduceGL_apply, RegularLocalFlatness.reduceGL_apply_entry]
/-- Canonical $q^m$-torsion subgroup embedding `LevelGrid n (q ^ m) →+ LevelGrid n (q ^ (m + 1))`
transporting `KatzMazurBasis.embedTorsionLevel n q (q ^ m)` along `q ^ (m + 1) = q * q ^ m`. -/
def embedPrimePowLevel (n q m : ℕ) [NeZero q] :
    KatzMazurBasis.LevelGrid n (q ^ m) →+ KatzMazurBasis.LevelGrid n (q ^ (m + 1)) where
  toFun v i :=
    ZMod.ringEquivCongr (pow_succ' q m).symm (KatzMazurBasis.embedTorsionLevel n q (q ^ m) v i)
  map_zero' := by
    ext i
    rw [map_zero (KatzMazurBasis.embedTorsionLevel n q (q ^ m)), Pi.zero_apply, map_zero]
    rfl
  map_add' u v := by
    ext i
    rw [map_add (KatzMazurBasis.embedTorsionLevel n q (q ^ m)) u v, Pi.add_apply, map_add]
    rfl
/-- Entrywise evaluation of `embedPrimePowLevel n q m`. -/
@[simp] theorem embedPrimePowLevel_apply (n q m : ℕ) [NeZero q]
    (v : KatzMazurBasis.LevelGrid n (q ^ m)) (i : Fin n) :
    embedPrimePowLevel n q m v i = ((q * (v i).val : ℕ) : ZMod (q ^ (m + 1))) := by
  change ZMod.ringEquivCongr (pow_succ' q m).symm
    (KatzMazurBasis.embedTorsionLevel n q (q ^ m) v i) = _
  rw [KatzMazurBasis.embedTorsionLevel_apply, map_natCast]
/-- Injectivity of `embedPrimePowLevel n q m` for every `[NeZero q]`. -/
theorem embedPrimePowLevel_injective (n q m : ℕ) [NeZero q] :
    Function.Injective (embedPrimePowLevel n q m) := by
  intro u v huv
  apply KatzMazurBasis.embedTorsionLevel_injective n q (q ^ m)
  ext i
  apply (ZMod.ringEquivCongr (pow_succ' q m).symm).injective
  exact congrFun huv i
/-- Unconditional concrete witness 1 for `embedPrimePowLevel`: on `LevelGrid 1 2 →+ LevelGrid 1 4`,
`(1) ↦ (2)` in `ZMod 4`. -/
theorem embedPrimePowLevel_one_two_one_eval :
    embedPrimePowLevel 1 2 1 (fun _ => 1) 0 = (2 : ZMod 4) := by
  rw [embedPrimePowLevel_apply]
  decide
/-- Unconditional concrete witness 2 for `embedPrimePowLevel`: injectivity on
`LevelGrid 2 3 →+ LevelGrid 2 9`. -/
theorem embedPrimePowLevel_two_three_one_injective :
    Function.Injective (embedPrimePowLevel 2 3 1) :=
  embedPrimePowLevel_injective 2 3 1

private lemma reduceGL_mapEquiv_pow_succ (n q m : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod (q ^ (m + 1)))) :
    KatzMazurBasis.reduceGL n q (q ^ m)
        (Matrix.GeneralLinearGroup.map
          (ZMod.ringEquivCongr (pow_succ' q m) : ZMod (q ^ (m + 1)) →+* ZMod (q * q ^ m)) g) =
      RegularLocalFlatness.reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m)) g := by
  ext i j
  rcases ZMod.intCast_surjective (g.val i j) with ⟨z, hz⟩
  rw [KatzMazurBasis.reduceGL_apply, RegularLocalFlatness.reduceGL_apply_entry]
  change ZMod.castHom (dvd_mul_left (q ^ m) q) (ZMod (q ^ m))
      ((ZMod.ringEquivCongr (pow_succ' q m) : ZMod (q ^ (m + 1)) →+* ZMod (q * q ^ m))
        (g.val i j)) =
    ZMod.castHom (Nat.pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m)) (g.val i j)
  rw [← hz]
  simp

/-- **Level-Transition $\mathrm{GL}_n$-Equivariance**: the reduction homomorphism
`RegularLocalFlatness.reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))` from
$\mathrm{GL}_n(\mathbb{Z}/q^{m+1}\mathbb{Z})$ to $\mathrm{GL}_n(\mathbb{Z}/q^m\mathbb{Z})$
intertwines `KatzMazurBasis.actGL` along `embedPrimePowLevel n q m`. -/
theorem actGL_comp_embedPrimePowLevel {R : Type*} (n q m : ℕ) [NeZero q]
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod (q ^ (m + 1))))
    (φ : KatzMazurBasis.LevelGrid n (q ^ (m + 1)) → R) :
    KatzMazurBasis.actGL g φ ∘ embedPrimePowLevel n q m =
      KatzMazurBasis.actGL
        (RegularLocalFlatness.reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m)) g)
        (φ ∘ embedPrimePowLevel n q m) := by
  let e : ZMod (q ^ (m + 1)) ≃+* ZMod (q * q ^ m) := ZMod.ringEquivCongr (pow_succ' q m)
  let g' : Matrix.GeneralLinearGroup (Fin n) (ZMod (q * q ^ m)) :=
    Matrix.GeneralLinearGroup.map (e : ZMod (q ^ (m + 1)) →+* ZMod (q * q ^ m)) g
  ext v
  simp only [Function.comp_apply, KatzMazurBasis.actGL_apply]
  congr 1
  ext i
  apply e.injective
  have hlhs : e ((Matrix.mulVec g.val (embedPrimePowLevel n q m v)) i) =
      (Matrix.mulVec g'.val (KatzMazurBasis.embedTorsionLevel n q (q ^ m) v)) i := by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [embedPrimePowLevel_apply, map_natCast, KatzMazurBasis.embedTorsionLevel_apply]
  rw [hlhs, KatzMazurBasis.mulVec_embedTorsionLevel n q (q ^ m) g' v,
    reduceGL_mapEquiv_pow_succ n q m g]
  rw [embedPrimePowLevel_apply, map_natCast, KatzMazurBasis.embedTorsionLevel_apply]

/-- Every matrix `g` in the principal congruence kernel
`ker(GL_n(ZMod (q ^ (m + 1))) → GL_n(ZMod (q ^ m)))` acts trivially on restricted level-$q^m$
sections `φ ∘ embedPrimePowLevel n q m`. -/
theorem actGL_comp_embedPrimePowLevel_of_mem_ker {R : Type*} (n q m : ℕ) [NeZero q]
    {g : Matrix.GeneralLinearGroup (Fin n) (ZMod (q ^ (m + 1)))}
    (hg : g ∈ (RegularLocalFlatness.reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))).ker)
    (φ : KatzMazurBasis.LevelGrid n (q ^ (m + 1)) → R) :
    KatzMazurBasis.actGL g φ ∘ embedPrimePowLevel n q m = φ ∘ embedPrimePowLevel n q m := by
  rw [actGL_comp_embedPrimePowLevel, MonoidHom.mem_ker.mp hg, KatzMazurBasis.actGL_one]

/-- **Principal Congruence Tower Theorem** (Harris–Taylor §II.2): for `1 ≤ q` and `1 ≤ m`, the
principal congruence kernel `ker(GL_n(ZMod (q ^ (m + 1))) → GL_n(ZMod (q ^ m)))` is isomorphic via
`RegularLocalFlatness.congruenceKerMulEquiv` to the additive matrix group
`Multiplicative (Matrix (Fin n) (Fin n) (ZMod q))`, is abelian, has exact cardinality
`q ^ (n ^ 2)`, and acts trivially on `embedPrimePowLevel n q m`. -/
theorem congruenceKernel_level_tower_summary {R : Type*} (n : ℕ) {q m : ℕ} [NeZero q]
    [NeZero (q ^ (m + 1))] (hq : 1 ≤ q) (hm : 1 ≤ m)
    (φ : KatzMazurBasis.LevelGrid n (q ^ (m + 1)) → R) :
    Nonempty
        (Multiplicative (Matrix (Fin n) (Fin n) (ZMod q)) ≃*
          ↥(RegularLocalFlatness.reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))).ker) ∧
      (∀ g₁ g₂ : ↥(RegularLocalFlatness.reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))).ker,
        g₁ * g₂ = g₂ * g₁) ∧
      Fintype.card ↥(RegularLocalFlatness.reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))).ker =
        q ^ (n ^ 2) ∧
      (∀ g : ↥(RegularLocalFlatness.reduceGL n (Nat.pow_dvd_pow q (Nat.le_succ m))).ker,
        KatzMazurBasis.actGL g.1 φ ∘ embedPrimePowLevel n q m =
          φ ∘ embedPrimePowLevel n q m) := by
  refine ⟨⟨RegularLocalFlatness.congruenceKerMulEquiv n hq hm⟩, ?_,
    RegularLocalFlatness.card_ker_reduceGL_pow_succ n hq hm,
    fun g => actGL_comp_embedPrimePowLevel_of_mem_ker n q m g.2 φ⟩
  intro g₁ g₂
  exact Subtype.ext (RegularLocalFlatness.ker_reduceGL_mul_comm n hq hm g₁.2 g₂.2)

end CartierRigidityAndDrinfeldTowers

/-! ### 3. Regular Local Deformation Towers & Igusa / Newton–Oort $n$-Strata Decomposition -/

section DeformationTowersAndStrata

/-- Exact polynomial bridge identifying the initial Weierstrass step `X ^ (q ^ n - 1) - C π` of
`RegularLocalFlatness.drinfeldBasisTower R π q n` with
`WeierstrassTorsion.primitiveLubinTatePoly (-π) q n`. -/
theorem drinfeldStepZero_eq_primitiveLubinTatePoly {R : Type*} [CommRing R]
    (π : R) (q n : ℕ) :
    (X : Polynomial R) ^ RegularLocalFlatness.drinfeldStepDegree q n 0 - C π =
      WeierstrassTorsion.primitiveLubinTatePoly (-π) q n := by
  rw [RegularLocalFlatness.drinfeldStepDegree_zero_right,
    WeierstrassTorsion.primitiveLubinTatePoly_def, map_neg, sub_eq_add_neg]

/-- Over `[Nontrivial R]` and `2 ≤ q`, the universal Drinfeld level-$1$ monic tower algebra
`MonicQuotTower R n (drinfeldBasisTower R π q n)` has exact `Module.finrank` equal to
`RegularLocalFlatness.glFiniteOrder q n = ∏ i ∈ range n, (q ^ n - q ^ i)`. -/
theorem finrank_drinfeldBasisTower {R : Type*} [CommRing R] [Nontrivial R]
    (π : R) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    Module.finrank R
      (RegularLocalFlatness.MonicQuotTower R n
        (RegularLocalFlatness.drinfeldBasisTower R π q n)) =
      RegularLocalFlatness.glFiniteOrder q n := by
  rw [Module.finrank_eq_card_basis (RegularLocalFlatness.drinfeldBasisTowerBasis R π hq n),
    Fintype.card_fin]

/-- Over any Discrete Valuation Ring `R` and `2 ≤ q`, the universal Drinfeld level-$1$ tower
algebra is free, flat, and local-homomorphic over `R` of rank `glFiniteOrder q n`, and `R` admits
a uniformizer remaining regular on the tower. -/
theorem drinfeldBasisTower_dvr_regularity (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (c : R) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    Module.Free R
        (RegularLocalFlatness.MonicQuotTower R n
          (RegularLocalFlatness.drinfeldBasisTower R c q n)) ∧
      Module.Flat R
        (RegularLocalFlatness.MonicQuotTower R n
          (RegularLocalFlatness.drinfeldBasisTower R c q n)) ∧
      Module.finrank R
        (RegularLocalFlatness.MonicQuotTower R n
          (RegularLocalFlatness.drinfeldBasisTower R c q n)) =
        RegularLocalFlatness.glFiniteOrder q n ∧
      IsLocalHom
        (algebraMap R
          (RegularLocalFlatness.MonicQuotTower R n
            (RegularLocalFlatness.drinfeldBasisTower R c q n))) ∧
      (∃ π : R, Irreducible π ∧
        ∀ a : RegularLocalFlatness.MonicQuotTower R n
            (RegularLocalFlatness.drinfeldBasisTower R c q n),
          algebraMap R _ π * a = 0 → a = 0) :=
  ⟨RegularLocalFlatness.drinfeldBasisTower_free R c hq n,
    RegularLocalFlatness.drinfeldBasisTower_flat R c hq n,
    finrank_drinfeldBasisTower c hq n,
    RegularLocalFlatness.monicQuotTower_isLocalHom
      (RegularLocalFlatness.isPositiveMonicTower_drinfeldBasisTower R c hq n),
    RegularLocalFlatness.dvr_uniformizer_regular_on_monicQuotTower R
      (RegularLocalFlatness.isMonicTower_drinfeldBasisTower R c hq n)⟩

/-- **Lubin–Tate Formal Deformation Tower Synthesis** (`RegularLocalFlatness` +
`FormalModuleHeight`, Katz–Mazur Theorem 1.10.1 / Harris–Taylor Proposition II.2.1): over the
formal deformation ring `PowerSeries R` (`[Nontrivial R]`, `2 ≤ q`, `1 ≤ n`) with an `R`-regular
parameter `π`, `lubinTatePoly (PowerSeries.C π) 1 q n` is a distinguished height-$n$ formal
endomorphism polynomial modulo `(C π, X)`, while the universal Drinfeld level-$1$ basis tower over
`PowerSeries R` is free and flat of rank `glFiniteOrder q n` and preserves the length-$2$ regular
parameter sequence `(C π, X)`. -/
theorem drinfeldDeformationTower_powerSeries_summary {R : Type*} [CommRing R] [Nontrivial R]
    {π : R} (hπ : ∀ r : R, π * r = 0 → r = 0) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    FormalModuleHeight.IsDistinguishedHeightPoly
        (Ideal.span {PowerSeries.C π, (PowerSeries.X : PowerSeries R)}) q n
        (FormalModuleHeight.lubinTatePoly (PowerSeries.C π : PowerSeries R) 1 q n) ∧
      Module.Free (PowerSeries R)
        (RegularLocalFlatness.MonicQuotTower (PowerSeries R) n
          (RegularLocalFlatness.drinfeldBasisTower (PowerSeries R) (PowerSeries.C π) q n)) ∧
      Module.Flat (PowerSeries R)
        (RegularLocalFlatness.MonicQuotTower (PowerSeries R) n
          (RegularLocalFlatness.drinfeldBasisTower (PowerSeries R) (PowerSeries.C π) q n)) ∧
      Module.finrank (PowerSeries R)
        (RegularLocalFlatness.MonicQuotTower (PowerSeries R) n
          (RegularLocalFlatness.drinfeldBasisTower (PowerSeries R) (PowerSeries.C π) q n)) =
        RegularLocalFlatness.glFiniteOrder q n ∧
      RegularLocalFlatness.IsRegularSeqTwo (PowerSeries R)
        (RegularLocalFlatness.MonicQuotTower (PowerSeries R) n
          (RegularLocalFlatness.drinfeldBasisTower (PowerSeries R) (PowerSeries.C π) q n))
        (PowerSeries.C π) PowerSeries.X := by
  have hmem : (PowerSeries.C π : PowerSeries R) ∈
      Ideal.span {PowerSeries.C π, (PowerSeries.X : PowerSeries R)} :=
    Ideal.subset_span (Set.mem_insert (PowerSeries.C π) _)
  refine ⟨FormalModuleHeight.isDistinguishedHeightPoly_lubinTatePoly_one hmem hq hn,
    RegularLocalFlatness.drinfeldBasisTower_free (PowerSeries R) (PowerSeries.C π) hq n,
    RegularLocalFlatness.drinfeldBasisTower_flat (PowerSeries R) (PowerSeries.C π) hq n,
    finrank_drinfeldBasisTower (PowerSeries.C π : PowerSeries R) hq n, ?_⟩
  rw [RegularLocalFlatness.isRegularSeqTwo_iff_algebraMap]
  exact RegularLocalFlatness.isRegularSeqTwo_drinfeldBasisTower_powerSeries hπ hq n

/-- **Harris–Taylor / Katz–Mazur Special-Fiber Igusa–Newton Classification Theorem**:
(i) every admissible Hodge-weight-$1$ Barsotti–Tate slope vector of height $n$ equals
`NewtonOortStrata.htSlopeVec n h` for a unique étale height $h < n$;
(ii) Grothendieck–Katz specialization orders the $n$ strata linearly via $h_1 \le h_2$;
(iii) Igusa dimension and codimension satisfy `igusaStratumDim h + igusaStratumCodim n h = n - 1`;
(iv) `NewtonOortStrata.htStratumPoly` realizes the exact slope multiset (`h` slopes `0` and
`n - h` slopes `1 / (n - h)`) under any normalized additive valuation `v π = 1`. -/
theorem harrisTaylor_igusa_newton_classification {R : Type*} [CommRing R]
    (v : AddValuation R (WithTop ℝ)) {π : R} (hπ : v π = 1) {n h₁ h₂ : ℕ}
    (hh₁ : h₁ < n) (hh₂ : h₂ < n) (lam : Fin n → ℚ) :
    (NewtonOortStrata.IsAdmissibleBTSlopeVec n 1 lam ↔
        ∃! h : ℕ, h < n ∧ lam = NewtonOortStrata.htSlopeVec n h) ∧
      (NewtonOortStrata.NewtonDominates
          (NewtonOortStrata.htNewtonPolygon n h₁)
          (NewtonOortStrata.htNewtonPolygon n h₂) ↔ h₁ ≤ h₂) ∧
      NewtonOortStrata.igusaStratumDim h₁ + NewtonOortStrata.igusaStratumCodim n h₁ = n - 1 ∧
      (NewtonOortStrata.htStratumPoly π n h₁).newtonSlopes v =
        Multiset.replicate h₁ (0 : ℝ) +
          Multiset.replicate (n - h₁) (1 / ((n - h₁ : ℕ) : ℝ)) :=
  ⟨NewtonOortStrata.isAdmissibleBTSlopeVec_one_iff_existsUnique_htSlopeVec lam,
    NewtonOortStrata.newtonDominates_htNewtonPolygon_iff hh₁ hh₂,
    NewtonOortStrata.igusaStratumDim_add_codim hh₁,
    NewtonOortStrata.newtonSlopes_htStratumPoly v hπ hh₁⟩

/-- **Étale–Connected Degree Product Law**: at étale rank $h < n$ (`h = igusaStratumDim h`) and
level $m$ (`2 ≤ q`, `[Nontrivial R]`), the cardinality $q^{m h}$ of the étale Igusa grid
`KatzMazurBasis.LevelGrid h (q ^ m)` times the `R`-rank $q^{m(n-h)}$ of the connected height-$(n-h)$
formal Lubin–Tate torsion quotient `AdjoinRoot (iteratedTorsionPoly π q (n - h) m)` equals
`Fintype.card (KatzMazurBasis.LevelGrid n (q ^ m))` (`= q ^ (m * n)`). -/
theorem etale_connected_degree_product {R : Type*} [CommRing R] [Nontrivial R]
    (π : R) {q n h : ℕ} [NeZero q] (hq : 2 ≤ q) (hh : h < n) (m : ℕ) :
    Fintype.card (KatzMazurBasis.LevelGrid h (q ^ m)) *
      Module.finrank R (AdjoinRoot (iteratedTorsionPoly π q (n - h) m)) =
      Fintype.card (KatzMazurBasis.LevelGrid n (q ^ m)) := by
  have hch : 1 ≤ n - h := by omega
  rw [KatzMazurBasis.card_levelGrid_prime_pow h q m,
    WeierstrassTorsion.finrank_adjoinRoot_eq_pow (monic_iteratedTorsionPoly π hq hch m)
      (natDegree_iteratedTorsionPoly π hq hch m),
    KatzMazurBasis.card_levelGrid_prime_pow n q m, ← pow_add, ← Nat.mul_add,
    Nat.add_sub_of_le hh.le]

/-- At étale height $h < n$ and prime level $1$ (`2 ≤ q`), the étale Igusa basis tower over a
nontrivial ring `R` is free and flat of positive rank `RegularLocalFlatness.glFiniteOrder q h`,
while the connected formal quotient `AdjoinRoot (iteratedTorsionPoly π q (n - h) m)` reduces modulo
`I ni π` to `X ^ (q ^ (m * (n - h)))`. -/
theorem igusa_stratum_etale_connected_factors {R : Type*} [CommRing R] [Nontrivial R]
    {I : Ideal R} {π : R} (hπ : π ∈ I) {q n h : ℕ} (hq : 2 ≤ q) (hh : h < n) (m : ℕ) :
    0 < RegularLocalFlatness.glFiniteOrder q h ∧
      Module.finrank R
        (RegularLocalFlatness.MonicQuotTower R h
          (RegularLocalFlatness.drinfeldBasisTower R π q h)) =
        RegularLocalFlatness.glFiniteOrder q h ∧
      Module.Flat R (AdjoinRoot (iteratedTorsionPoly π q (n - h) m)) ∧
      (iteratedTorsionPoly π q (n - h) m).map (Ideal.Quotient.mk I) =
        X ^ (q ^ (m * (n - h))) :=
  ⟨RegularLocalFlatness.glFiniteOrder_pos hq h,
    finrank_drinfeldBasisTower π hq h,
    WeierstrassTorsion.moduleFlat_of_monic (monic_iteratedTorsionPoly π hq (by omega) m),
    map_mk_iteratedTorsionPoly hπ q (n - h) m⟩

/-- **Connected Special-Fiber Drinfeld Collapse**: at any stratum $h < n$ (`[NeZero q]`), on the
connected factor's special-fiber polynomial `X ^ (q ^ (m * (n - h)))` over a reduced commutative
ring `k`, `0` is the unique Drinfeld level map `LevelGrid (n - h) (q ^ m) → k`. -/
theorem connected_specialFiber_drinfeld_collapse {k : Type*} [CommRing k] [IsReduced k]
    (q n h m : ℕ) [NeZero q] (φ : KatzMazurBasis.LevelGrid (n - h) (q ^ m) → k) :
    KatzMazurBasis.IsDrinfeldLevelMap (X ^ (q ^ (m * (n - h))) : Polynomial k) φ ↔ φ = 0 := by
  rw [← KatzMazurBasis.card_levelGrid_prime_pow (n - h) q m]
  exact KatzMazurBasis.isDrinfeldLevelMap_X_pow_card_iff

/-- **Supersingular Stratum Specialization (`h = 0`, `1 ≤ n`)**: dimension `0`, codimension
`n - 1`, pure slope `1 / n`, maximal Newton polygon dominating every stratum `h < n`, trivial
étale factor (`glFiniteOrder q 0 = 1`), and unique collapsed Drinfeld basis `φ = 0` on
`X ^ (q ^ (m * n))` over any reduced ring `k`. -/
theorem supersingular_stratum_collapse_summary {k : Type*} [CommRing k] [IsReduced k]
    {q n h : ℕ} [NeZero q] (hh : h < n) (m : ℕ)
    (φ : KatzMazurBasis.LevelGrid n (q ^ m) → k) :
    NewtonOortStrata.igusaStratumDim 0 = 0 ∧
      NewtonOortStrata.igusaStratumCodim n 0 = n - 1 ∧
      NewtonOortStrata.NewtonDominates
        (NewtonOortStrata.htNewtonPolygon n 0) (NewtonOortStrata.htNewtonPolygon n h) ∧
      RegularLocalFlatness.glFiniteOrder q 0 = 1 ∧
      (KatzMazurBasis.IsDrinfeldLevelMap (X ^ (q ^ (m * n)) : Polynomial k) φ ↔ φ = 0) := by
  refine ⟨NewtonOortStrata.igusaStratumDim_supersingular,
    NewtonOortStrata.igusaStratumCodim_supersingular n,
    NewtonOortStrata.newtonDominates_supersingular_top hh,
    RegularLocalFlatness.glFiniteOrder_zero q, ?_⟩
  simpa only [Nat.sub_zero] using connected_specialFiber_drinfeld_collapse q n 0 m φ

/-- **Dense Ordinary Stratum Specialization (`h = n - 1`, `1 ≤ n`)**: dimension `n - 1`,
codimension `0`, minimal Newton polygon dominated by every stratum `h < n`, étale Igusa grid of
size `q ^ (m * (n - 1))`, and height-$1$ multiplicative-type connected factor of rank `q ^ m` whose
product equals `q ^ (m * n)`. -/
theorem ordinary_stratum_decomposition_summary {R : Type*} [CommRing R] [Nontrivial R]
    (π : R) {q n h : ℕ} [NeZero q] (hq : 2 ≤ q) (hh : h < n) (m : ℕ) :
    NewtonOortStrata.igusaStratumDim (n - 1) = n - 1 ∧
      NewtonOortStrata.igusaStratumCodim n (n - 1) = 0 ∧
      NewtonOortStrata.NewtonDominates
        (NewtonOortStrata.htNewtonPolygon n h) (NewtonOortStrata.htNewtonPolygon n (n - 1)) ∧
      Module.finrank R (AdjoinRoot (iteratedTorsionPoly π q 1 m)) = q ^ m ∧
      Fintype.card (KatzMazurBasis.LevelGrid (n - 1) (q ^ m)) *
        Module.finrank R (AdjoinRoot (iteratedTorsionPoly π q 1 m)) = q ^ (m * n) := by
  have hn1 : n - 1 < n := by omega
  have hsub : n - (n - 1) = 1 := by omega
  have hprod := etale_connected_degree_product (R := R) π hq hn1 m
  rw [hsub, KatzMazurBasis.card_levelGrid_prime_pow n q m] at hprod
  have hrank1 : Module.finrank R (AdjoinRoot (iteratedTorsionPoly π q 1 m)) = q ^ m := by
    rw [WeierstrassTorsion.finrank_adjoinRoot_eq_pow
      (monic_iteratedTorsionPoly π hq (le_refl 1) m)
      (natDegree_iteratedTorsionPoly π hq (le_refl 1) m), mul_one]
  exact ⟨NewtonOortStrata.igusaStratumDim_ordinary n,
    NewtonOortStrata.igusaStratumCodim_ordinary n,
    NewtonOortStrata.newtonDominates_ordinary_bot hh,
    hrank1, hprod⟩

end DeformationTowersAndStrata

/-! ### 4. End-to-End Concrete Witnesses (`p = 3, n = 2, m = 2`) & Consolidated Sharpness -/

section ConcreteWitnessesAndSharpness

/-- **Master Concrete Witness, Part I (`p = 3, n = 2, m = 2` over `ℤ`)**: `iteratedTorsionPoly 3 3
2 2` is monic distinguished Weierstrass of degree `81 = Fintype.card (LevelGrid 2 9)` at `(3)`,
has tangent derivative `9`, reduces modulo `(3)` to `X ^ 81`, and defines a flat rank-`81`
coordinate ring `AdjoinRoot (iteratedTorsionPoly (3 : ℤ) 3 2 2)` over `ℤ`. -/
theorem witness_int_three_height_two_level_two :
    WeierstrassTorsion.IsDistinguishedWeierstrass (Ideal.span {(3 : ℤ)}) 81
        (iteratedTorsionPoly (3 : ℤ) 3 2 2) ∧
      (iteratedTorsionPoly (3 : ℤ) 3 2 2).natDegree =
        Fintype.card (KatzMazurBasis.LevelGrid 2 9) ∧
      (derivative (iteratedTorsionPoly (3 : ℤ) 3 2 2)).eval 0 = 9 ∧
      Module.Flat ℤ (AdjoinRoot (iteratedTorsionPoly (3 : ℤ) 3 2 2)) ∧
      Module.finrank ℤ (AdjoinRoot (iteratedTorsionPoly (3 : ℤ) 3 2 2)) = 81 ∧
      (iteratedTorsionPoly (3 : ℤ) 3 2 2).map
        (Ideal.Quotient.mk (Ideal.span {(3 : ℤ)})) = X ^ 81 := by
  have hmem : (3 : ℤ) ∈ Ideal.span {(3 : ℤ)} := Ideal.mem_span_singleton_self 3
  have hdw := isDistinguishedWeierstrass_iteratedTorsionPoly hmem
    (by decide : 2 ≤ 3) (by decide : 1 ≤ 2) 2
  have h81 : 3 ^ (2 * 2) = 81 := by decide
  refine ⟨h81 ▸ hdw, ?_, ?_, WeierstrassTorsion.moduleFlat_of_monic hdw.monic, ?_, ?_⟩
  · rw [hdw.natDegree_eq, h81, KatzMazurBasis.card_levelGrid]
    decide
  · rw [eval_zero_derivative_iteratedTorsionPoly (3 : ℤ) (by decide) (by decide) 2]
    decide
  · rw [WeierstrassTorsion.finrank_adjoinRoot_of_monic hdw.monic, hdw.natDegree_eq, h81]
  · rw [map_mk_iteratedTorsionPoly hmem 3 2 2, h81]

/-- **Master Concrete Witness, Part II (`p = 3, n = 2` Deformation Tower & Congruence Kernel)**:
over `PowerSeries (ZMod 3)` (a DVR) and `PowerSeries ℤ`, the level-`1` universal basis tower at
`(q, n) = (3, 2)` is free and flat of rank `glFiniteOrder 3 2 = 48` preserving uniformizers and
the length-`2` regular sequence `(C 3, X)`, while `ker(GL_2(ZMod (3 ^ 2)) → GL_2(ZMod (3 ^ 1)))`
is abelian of exact order `81 = 3 ^ 4`. -/
theorem witness_deformation_tower_and_congruence_three_two :
    RegularLocalFlatness.glFiniteOrder 3 2 = 48 ∧
      Module.Flat (PowerSeries (ZMod 3))
        (RegularLocalFlatness.MonicQuotTower (PowerSeries (ZMod 3)) 2
          (RegularLocalFlatness.drinfeldBasisTower (PowerSeries (ZMod 3)) PowerSeries.X 3 2)) ∧
      Module.finrank (PowerSeries (ZMod 3))
        (RegularLocalFlatness.MonicQuotTower (PowerSeries (ZMod 3)) 2
          (RegularLocalFlatness.drinfeldBasisTower (PowerSeries (ZMod 3)) PowerSeries.X 3 2)) =
        48 ∧
      RegularLocalFlatness.IsRegularSeqTwo (PowerSeries ℤ)
        (RegularLocalFlatness.MonicQuotTower (PowerSeries ℤ) 2
          (RegularLocalFlatness.drinfeldBasisTower (PowerSeries ℤ) (PowerSeries.C (3 : ℤ)) 3 2))
        (PowerSeries.C (3 : ℤ)) PowerSeries.X ∧
      (∀ g₁ g₂ : ↥(RegularLocalFlatness.reduceGL 2 (Nat.pow_dvd_pow 3 (Nat.le_succ 1))).ker,
        g₁ * g₂ = g₂ * g₁) ∧
      Fintype.card ↥(RegularLocalFlatness.reduceGL 2 (by decide : 3 ∣ 9)).ker = 81 := by
  have hnt3 : Nontrivial (ZMod 3) := ⟨⟨0, 1, by decide⟩⟩
  have hreg3 : ∀ r : ℤ, (3 : ℤ) * r = 0 → r = 0 := fun r hr =>
    (mul_eq_zero.mp hr).resolve_left (by decide)
  have hps := drinfeldDeformationTower_powerSeries_summary hreg3
    (by decide : 2 ≤ 3) (by decide : 1 ≤ 2)
  refine ⟨RegularLocalFlatness.glFiniteOrder_three_two,
    RegularLocalFlatness.drinfeldBasisTower_flat (PowerSeries (ZMod 3)) PowerSeries.X
      (by decide : 2 ≤ 3) 2,
    ?_, hps.2.2.2.2, ?_, RegularLocalFlatness.card_ker_reduceGL_two_nine_three⟩
  · rw [finrank_drinfeldBasisTower (PowerSeries.X : PowerSeries (ZMod 3)) (by decide : 2 ≤ 3) 2,
      RegularLocalFlatness.glFiniteOrder_three_two]
  · intro g₁ g₂
    exact Subtype.ext
      (RegularLocalFlatness.ker_reduceGL_mul_comm 2 (by decide : 1 ≤ 3) (le_refl 1) g₁.2 g₂.2)

private lemma ext_fin2_rat {u v : Fin 2 → ℚ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  funext i
  rcases i with ⟨_ | _ | k, hk⟩
  · exact h0
  · exact h1
  · omega

/-- **Master Concrete Witness, Part III (`p = 3, n = 2` Newton/Igusa Strata & Mod-`3` Collapse)**:
at height `2`, the supersingular stratum `h = 0` (`![1 / 2, 1 / 2]`, `codim = 1`) strictly
dominates the ordinary stratum `h = 1` (`![0, 1]`, `codim = 0`), the ordinary degree product at
`m = 2` satisfies `9 * 9 = 81`, and over `ZMod 3` at `h = 0`, `0` is the unique Drinfeld level-`3`
map for `X ^ 9`. -/
theorem witness_newton_igusa_strata_three_two :
    NewtonOortStrata.htSlopeVec 2 0 = ![1 / 2, 1 / 2] ∧
      NewtonOortStrata.htSlopeVec 2 1 = ![0, 1] ∧
      NewtonOortStrata.igusaStratumCodim 2 0 = 1 ∧
      NewtonOortStrata.igusaStratumCodim 2 1 = 0 ∧
      (NewtonOortStrata.NewtonDominates
          (NewtonOortStrata.htNewtonPolygon 2 0) (NewtonOortStrata.htNewtonPolygon 2 1) ∧
        NewtonOortStrata.htNewtonPolygon 2 0 ≠ NewtonOortStrata.htNewtonPolygon 2 1) ∧
      (∀ φ : KatzMazurBasis.LevelGrid 2 3 → ZMod 3,
        KatzMazurBasis.IsDrinfeldLevelMap (X ^ 9 : Polynomial (ZMod 3)) φ ↔ φ = 0) := by
  have hstrict := (NewtonOortStrata.strict_newtonDominates_htNewtonPolygon_iff
    (n := 2) (h₁ := 0) (h₂ := 1) (by decide) (by decide)).mpr (by decide)
  refine ⟨ext_fin2_rat (by norm_num [NewtonOortStrata.htSlopeVec_def])
      (by norm_num [NewtonOortStrata.htSlopeVec_def]),
    ext_fin2_rat (by norm_num [NewtonOortStrata.htSlopeVec_def])
      (by norm_num [NewtonOortStrata.htSlopeVec_def]),
    by decide, by decide, hstrict,
    KatzMazurBasis.isDrinfeldLevelMap_supersingularModThree_iff⟩

/-- **Consolidated Sharpness I (`ZMod 4` Nilpotents across Three Pillars)**: `ZMod 4` is not
reduced, admits the nonzero additive Drinfeld basis `nonReducedModFourBasis` (`a ↦ 2 * a`) cutting
out `CartierDivisor.IsExactCartierDivisor _ (X ^ 4)` whereas the injective pair `{0, 2}` fails
`CartierDivisor.IsSubCartierDivisor _ (X ^ 2)`, and `FormalModuleHeight.nilpotentQuadPoly` (`2 X²`)
collapses identically to `0` under `2`-fold iteration. -/
theorem sharpness_nonReduced_and_nilpotent_zmod4 :
    ¬ IsReduced (ZMod 4) ∧
      KatzMazurBasis.nonReducedModFourBasis ≠ 0 ∧
      CartierDivisor.IsExactCartierDivisor
        KatzMazurBasis.nonReducedModFourBasis (X ^ 4 : Polynomial (ZMod 4)) ∧
      ¬ CartierDivisor.IsSubCartierDivisor
        CartierDivisor.zmod4NilpotentPair (X ^ 2 : Polynomial (ZMod 4)) ∧
      FormalModuleHeight.iterEndoPoly FormalModuleHeight.nilpotentQuadPoly 2 = 0 ∧
      ¬ FormalModuleHeight.IsHeightEndoPoly (⊥ : Ideal (ZMod 4)) 2 2
          (FormalModuleHeight.iterEndoPoly FormalModuleHeight.nilpotentQuadPoly 2) := by
  refine ⟨KatzMazurBasis.not_isReduced_zmod_four,
    KatzMazurBasis.nonReducedModFourBasis_ne_zero, ?_,
    CartierDivisor.not_isSubCartierDivisor_zmod4NilpotentPair_sq,
    FormalModuleHeight.iterEndoPoly_two_nilpotentQuadPoly, ?_⟩
  · rw [CartierDivisor.isExactCartierDivisor_def, cartierDivisorPoly_eq_drinfeldDivisor]
    exact KatzMazurBasis.drinfeldDivisor_nonReducedModFourBasis
  · rw [FormalModuleHeight.iterEndoPoly_two_nilpotentQuadPoly,
      ← FormalModuleHeight.comp_nilpotentQuadPoly_self]
    exact FormalModuleHeight.not_isHeightEndoPoly_comp_nilpotentQuadPoly.2

/-- **Consolidated Sharpness II (Monicity over `ZMod 6` & Congruence Level `m = 0`)**: dropping
monicity in `WeierstrassTorsion.nonMonicZMod6Poly = 2 X - 2` causes fiber ranks across
`Spec (ZMod 6)` to jump from non-finite (`ZMod 2`) to rank `1` (`ZMod 3`), destroying finiteness
over `ZMod 6`, while dropping `1 ≤ m` to `m = 0` breaks both additivity and unit-lifting of
`RegularLocalFlatness.congruenceMatrix n q 0` for all `1 ≤ n` and `2 ≤ q`. -/
theorem sharpness_monicity_and_congruence_level_zero {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) :
    ¬ WeierstrassTorsion.nonMonicZMod6Poly.Monic ∧
      ¬ Module.Finite (ZMod 2)
        (AdjoinRoot (WeierstrassTorsion.nonMonicZMod6Poly.map
          (ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2)))) ∧
      Module.finrank (ZMod 3)
        (AdjoinRoot (WeierstrassTorsion.nonMonicZMod6Poly.map
          (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)))) = 1 ∧
      ¬ Module.Finite (ZMod 6) (AdjoinRoot WeierstrassTorsion.nonMonicZMod6Poly) ∧
      RegularLocalFlatness.congruenceMatrix n q 0 1 *
        RegularLocalFlatness.congruenceMatrix n q 0 1 ≠
        RegularLocalFlatness.congruenceMatrix n q 0 (1 + 1) ∧
      ¬ IsUnit (RegularLocalFlatness.congruenceMatrix n q 0 (-1)) :=
  ⟨WeierstrassTorsion.not_monic_nonMonicZMod6Poly,
    WeierstrassTorsion.not_moduleFinite_zmod2_fiber_nonMonicZMod6Poly,
    WeierstrassTorsion.finrank_zmod3_fiber_nonMonicZMod6Poly,
    WeierstrassTorsion.not_moduleFinite_nonMonicZMod6Poly,
    RegularLocalFlatness.congruenceMatrix_mul_ne_at_zero hn hq,
    RegularLocalFlatness.not_isUnit_congruenceMatrix_zero hn hq⟩

/-- **Consolidated Sharpness III (Higher Hodge Weight `d = 2` Incomparability)**: in Hodge weight
`d = 2` and height `n = 6`, `siegelCrossSlopeA` and `siegelCrossSlopeB` are both admissible
Barsotti–Tate slope vectors, `siegelCrossSlopeA` has two distinct positive slopes (`1 / 4 < 1 / 2`),
and their cumulative Newton polygons cross strictly so neither dominates the other. -/
theorem sharpness_higher_hodge_weight_incomparable :
    NewtonOortStrata.IsAdmissibleBTSlopeVec 6 2 NewtonOortStrata.siegelCrossSlopeA ∧
      NewtonOortStrata.IsAdmissibleBTSlopeVec 6 2 NewtonOortStrata.siegelCrossSlopeB ∧
      (0 < NewtonOortStrata.siegelCrossSlopeA 0 ∧
        NewtonOortStrata.siegelCrossSlopeA 0 < NewtonOortStrata.siegelCrossSlopeA 4) ∧
      ¬ NewtonOortStrata.NewtonDominates
          (NewtonOortStrata.polygonOfSlopes NewtonOortStrata.siegelCrossSlopeA)
          (NewtonOortStrata.polygonOfSlopes NewtonOortStrata.siegelCrossSlopeB) ∧
      ¬ NewtonOortStrata.NewtonDominates
          (NewtonOortStrata.polygonOfSlopes NewtonOortStrata.siegelCrossSlopeB)
          (NewtonOortStrata.polygonOfSlopes NewtonOortStrata.siegelCrossSlopeA) :=
  ⟨NewtonOortStrata.isAdmissibleBTSlopeVec_siegelCrossSlopeA,
    NewtonOortStrata.isAdmissibleBTSlopeVec_siegelCrossSlopeB,
    ⟨by norm_num [NewtonOortStrata.siegelCrossSlopeA_apply],
      by norm_num [NewtonOortStrata.siegelCrossSlopeA_apply]⟩,
    NewtonOortStrata.not_newtonDominates_siegelCross_AB,
    NewtonOortStrata.not_newtonDominates_siegelCross_BA⟩

end ConcreteWitnessesAndSharpness

end ShimuraVarieties.DrinfeldLevel
