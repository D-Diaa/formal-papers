module

public import PaperLib.NumberTheory.GaloisRepresentations.TaylorWilesTrace
public import PaperLib.NumberTheory.GaloisRepresentations.ChenevierCharPoly
public import PaperLib.NumberTheory.GaloisRepresentations.PolarizedDualTrace
public import PaperLib.NumberTheory.GaloisRepresentations.SemisimpleMatrixLift
public import PaperLib.NumberTheory.GaloisRepresentations.ZariskiDenseLocus

/-!
# Polarized Eigenvariety Determinant Lifts and Boundary Semisimple Galois Attachments

This module synthesizes the Chenevier-Harris Zariski-dense `p`-adic interpolation of
characteristic-polynomial determinant laws and conjugate-self-dual polarizations across definite
unitary eigenvariety algebras, attaching unique semisimple polarized Galois representations at
non-classical and boundary specializations and establishing regular algebraic conjugate self-dual
cohomological weight reciprocity.

The development follows G. Chenevier and M. Harris (2013), *Construction of automorphic Galois
representations, II*, Cambridge J. Math. 1, 53--73, Sections 1--4, G. Chenevier (2004), *Familles
p-adiques de formes automorphes pour GL_n*, J. Reine Angew. Math. 570, 143--217, and J. Bellaiche
and G. Chenevier (2009), *Families of Galois representations and Selmer groups*, Asterisque 324,
Chapters 1 and 7.

## Main declarations

* `UnitaryEigenvarietyFamily`, `chenevier_harris_global_determinant_extension`, and
  `chenevier_harris_degree_two_global_extension`: definite unitary eigenvariety pseudorepresentation
  families over `R` and Main Theorem 1 lifting classical determinant, Newton, polarization, and
  degree-two Taylor-Wiles laws across `R`.
* `boundary_point_polarized_determinant_specialization` and
  `boundary_charpoly_unique_of_frobenius_match`: Main Theorem 2 specializing global eigenvariety
  determinant and polarization laws along boundary morphisms `y : R →+* L` with Frobenius
  uniqueness.
* `PolarizedSplitAttachment`, `PolarizedGaloisAttachment`,
  `chenevier_harris_semisimple_polarized_lift_uniqueness`, and
  `rankTwo_irreducible_symplectic_lift`: Main Theorem 3 constructing symmetric permutation Gram
  matrices `J_σ`, proving `GL_n(K)`-conjugacy uniqueness and Satake polynomial matching, and
  establishing non-abelian rank-two Burnside-Schur rigidity.
* `DominantEigenvarietyCurve`, `ellipticSlopeDominantCurve`, `bivariateRegularEigenvariety`,
  `racsdc_hodge_tate_reciprocity`, and `racsdc_weight_separation_and_reciprocity`: dominant
  weight-space interpolation, boundary specializations, and Hodge-Tate separation and reciprocity.
* Sharpness counterexamples: `finite_classical_weights_fail_boundary_lift`,
  `unsemisimplified_boundary_lift_nonunique`, and `odd_rank_symplectic_obstruction_on_eigenvariety`.

## Source correspondence

* G. Chenevier and M. Harris (2013), *Construction of automorphic Galois representations, II*,
  Cambridge J. Math. 1, 53--73, Sections 1--4.
* G. Chenevier (2004), *Familles p-adiques de formes automorphes pour GL_n*,
  J. Reine Angew. Math. 570, 143--217.
* J. Bellaiche and G. Chenevier (2009), *Families of Galois representations and Selmer groups*,
  Asterisque 324, Chapters 1 and 7.
-/

@[expose] public section

namespace GaloisRepresentations.PolarizedEigenvarietyLift

open Polynomial GaloisRepresentations.TaylorWilesTrace
open PaperLib.NumberTheory.GaloisRepresentations.ChenevierCharPoly
open GaloisRepresentations.PolarizedDualTrace GaloisRepresentations.SemisimpleMatrixLift
open GaloisRepresentations.ZariskiDenseLocus

/-! ### 1. Definite Unitary Eigenvariety Pseudorepresentation Families and Global Lifting -/

section UnitaryEigenvarietyFamilies

/-- Ring homomorphisms commute with `ChenevierCharPoly.newtonPower`. -/
theorem map_newtonPower {R L : Type*} [CommRing R] [CommRing L]
    (φ : R →+* L) (c : ℕ → R) :
    ∀ k : ℕ, φ (newtonPower c k) = newtonPower (fun m ↦ φ (c m)) k
  | 0 => by rw [newtonPower_zero, newtonPower_zero, map_zero]
  | k + 1 => by
    rw [newtonPower_succ, newtonPower_succ, map_add, map_mul, map_mul, map_pow, map_neg,
      map_one, map_natCast, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [map_mul, map_mul, map_pow, map_neg, map_one, map_newtonPower φ c (k - j)]

/-- Base change of a `CharPolyPreLaw` along `φ : R →+* L` preserves `powerTrace k g`. -/
theorem mapRing_powerTrace {d : ℕ} {G R L : Type*} [Monoid G] [CommRing R] [CommRing L]
    (D : CharPolyPreLaw d G R) (φ : R →+* L) (k : ℕ) (g : G) :
    (D.mapRing φ).powerTrace k g = φ (D.powerTrace k g) := by
  change newtonPower (fun m ↦ (D.mapRing φ).elemCoeff m g) k =
    φ (newtonPower (fun m ↦ D.elemCoeff m g) k)
  have hc : (fun m ↦ (D.mapRing φ).elemCoeff m g) = fun m ↦ φ (D.elemCoeff m g) :=
    funext fun m ↦ D.mapRing_elemCoeff φ m g
  rw [hc, ← map_newtonPower φ (fun m ↦ D.elemCoeff m g) k]

/-- Equality of `ZariskiDenseLocus.frobeniusTraceDefect2` and `TaylorWilesTrace.frobThreeExpr`. -/
theorem frobeniusTraceDefect2_eq_frobThreeExpr {G R : Type*} [Monoid G] [CommRing R]
    (t : G → R) (x y z : G) :
    frobeniusTraceDefect2 t x y z = frobThreeExpr t x y z := by
  change t x * t y * t z - t (x * y) * t z - t (x * z) * t y - t x * t (y * z) +
    t (x * y * z) + t (x * z * y) = frobThreeExpr t x y z
  rw [frobThreeExpr_def]
  ring

/-- Definite unitary eigenvariety pseudorepresentation family of degree `d` on `G` over `R`,
combining a separating classical locus `ι`, outer involution, universal multiplier `G →* Rˣ`, and
interpolated polynomials `G → R[X]` matching classical `CharPolyPreLaw` and
`PolarizedTraceFunction` specializations with Newton power-trace compatibility. -/
structure UnitaryEigenvarietyFamily (d : ℕ) (ι G R : Type*) (S : ι → Type*)
    [Group G] [CommRing R] [∀ z, CommRing (S z)] where
  /-- Zariski-separating family of classical cohomological specializations on `R`. -/
  locus : SeparatingPointFamily ι R S
  /-- Outer Galois conjugation involution on `G`. -/
  involution : GroupInvolution G
  /-- Universal polarization multiplier character `G →* Rˣ` across the eigenvariety. -/
  multiplier : G →* Rˣ
  /-- Interpolated characteristic-polynomial family `G → R[X]` over the eigenvariety algebra. -/
  polyMap : G → R[X]
  /-- Verified Chenevier characteristic-polynomial determinant law at each classical point `z`. -/
  classicalLaw : ∀ z : ι, CharPolyPreLaw d G (S z)
  /-- Compatibility identifying `(polyMap g).map (evalAt z)` with `(classicalLaw z).charPoly g`. -/
  classicalLaw_spec : ∀ (z : ι) (g : G),
    (polyMap g).map (locus.evalAt z) = (classicalLaw z).charPoly g
  /-- Classical Newton-Girard power-trace compatibility `s_k(g) = tr(g^k)` for `1 ≤ k ≤ d`. -/
  classical_powerTrace : ∀ (z : ι) (k : ℕ), 1 ≤ k → k ≤ d → ∀ g : G,
    (classicalLaw z).powerTrace k g = (classicalLaw z).traceOf (g ^ k)
  /-- Verified conjugate-self-dual polarized trace function at each classical point `z`. -/
  classicalPolarized : ∀ z : ι, PolarizedTraceFunction G (S z)
  /-- Classical polarization uses the shared outer involution on `G`. -/
  classicalPolarized_involution : ∀ z : ι, (classicalPolarized z).involution = involution
  /-- Classical polarization multiplier agrees with the specialized universal multiplier. -/
  classicalPolarized_multiplier : ∀ (z : ι) (g : G),
    ((classicalPolarized z).multiplier g : S z) = locus.evalAt z (multiplier g : R)
  /-- Classical polarized trace coincides with the trace extracted from `classicalLaw z`. -/
  classicalPolarized_trace : ∀ (z : ι) (g : G),
    (classicalPolarized z).trace g = (classicalLaw z).traceOf g

namespace UnitaryEigenvarietyFamily

variable {d : ℕ} {ι G R L : Type*} {S : ι → Type*}
  [Group G] [CommRing R] [CommRing L] [∀ z, CommRing (S z)]

/-- When all classical target rings `S z` are reduced, the eigenvariety algebra `R` underlying a
`UnitaryEigenvarietyFamily` is automatically reduced. -/
theorem isReduced_base [∀ z, IsReduced (S z)]
    (E : UnitaryEigenvarietyFamily d ι G R S) : IsReduced R :=
  E.locus.isReduced

/-- Zariski separation forces every polynomial `E.polyMap g` to have `natDegree ≤ d` in `R[X]`. -/
theorem natDegree_polyMap_le (E : UnitaryEigenvarietyFamily d ι G R S) (g : G) :
    (E.polyMap g).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  refine E.locus.eq_zero_of_forall_evalAt ((E.polyMap g).coeff n) fun z ↦ ?_
  have hmap : ((E.polyMap g).map (E.locus.evalAt z)).coeff n = 0 := by
    rw [E.classicalLaw_spec z g]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_of_le_of_lt ((E.classicalLaw z).natDegree_le g) hn)
  rwa [Polynomial.coeff_map] at hmap

/-- Zariski separation forces the degree-`d` leading coefficient of `E.polyMap g` to equal `1`. -/
theorem coeff_polyMap_top (E : UnitaryEigenvarietyFamily d ι G R S) (g : G) :
    (E.polyMap g).coeff d = 1 := by
  refine E.locus.ext_of_forall_evalAt fun z ↦ ?_
  rw [← Polynomial.coeff_map, E.classicalLaw_spec z g, (E.classicalLaw z).coeff_top g, map_one]

/-- At the identity `1 : G`, `E.polyMap 1` equals `(X - 1) ^ d` globally in `R[X]`. -/
theorem polyMap_one (E : UnitaryEigenvarietyFamily d ι G R S) :
    E.polyMap 1 = (X - 1) ^ d := by
  refine E.locus.poly_ext_of_forall_evalAt fun z ↦ ?_
  rw [E.classicalLaw_spec z 1, (E.classicalLaw z).charPoly_one,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]

/-- Cyclic conjugation invariance `E.polyMap (g * h) = E.polyMap (h * g)` holds globally on `R`. -/
theorem polyMap_mul_comm (E : UnitaryEigenvarietyFamily d ι G R S) (g h : G) :
    E.polyMap (g * h) = E.polyMap (h * g) := by
  refine E.locus.poly_ext_of_forall_evalAt fun z ↦ ?_
  rw [E.classicalLaw_spec z (g * h), E.classicalLaw_spec z (h * g),
    (E.classicalLaw z).charPoly_mul_comm g h]

/-- Global multiplicativity of the signed constant term `(-1)^d * (E.polyMap g).coeff 0` in `R`. -/
theorem polyMap_det_coeff_mul (E : UnitaryEigenvarietyFamily d ι G R S) (g h : G) :
    (-1 : R) ^ d * (E.polyMap (g * h)).coeff 0 =
      ((-1 : R) ^ d * (E.polyMap g).coeff 0) * ((-1 : R) ^ d * (E.polyMap h).coeff 0) := by
  refine E.locus.ext_of_forall_evalAt fun z ↦ ?_
  have hz := (E.classicalLaw z).det_coeff_mul g h
  simp only [← E.classicalLaw_spec z, Polynomial.coeff_map] at hz
  simpa only [map_mul, map_pow, map_neg, map_one] using hz

/-- Global `ChenevierCharPoly.CharPolyPreLaw d G R` lifted across the entire eigenvariety
algebra `R` from the Zariski-dense classical locus `ι`. -/
noncomputable def globalCharPolyLaw (E : UnitaryEigenvarietyFamily d ι G R S) :
    CharPolyPreLaw d G R where
  charPoly := E.polyMap
  natDegree_le := E.natDegree_polyMap_le
  coeff_top := E.coeff_polyMap_top
  charPoly_one := E.polyMap_one
  charPoly_mul_comm := E.polyMap_mul_comm
  det_coeff_mul := E.polyMap_det_coeff_mul

@[scoped simp]
theorem globalCharPolyLaw_charPoly (E : UnitaryEigenvarietyFamily d ι G R S) (g : G) :
    E.globalCharPolyLaw.charPoly g = E.polyMap g := rfl

/-- Every interpolated characteristic polynomial `E.polyMap g` is monic over `R`. -/
theorem polyMap_monic (E : UnitaryEigenvarietyFamily d ι G R S) (g : G) :
    (E.polyMap g).Monic := E.globalCharPolyLaw.charPoly_monic g

/-- Over a nontrivial eigenvariety ring `R`, every `E.polyMap g` has exact degree `d`. -/
theorem natDegree_polyMap [Nontrivial R] (E : UnitaryEigenvarietyFamily d ι G R S) (g : G) :
    (E.polyMap g).natDegree = d := E.globalCharPolyLaw.natDegree_charPoly g

/-- Specializing `E.globalCharPolyLaw` at `z : ι` recovers `E.classicalLaw z`. -/
theorem mapRing_evalAt_eq_classicalLaw (E : UnitaryEigenvarietyFamily d ι G R S) (z : ι) :
    E.globalCharPolyLaw.mapRing (E.locus.evalAt z) = E.classicalLaw z :=
  CharPolyPreLaw.ext fun g ↦ E.classicalLaw_spec z g

/-- Specializing `E.globalCharPolyLaw.traceOf` at `z : ι` recovers `(E.classicalLaw z).traceOf`. -/
theorem evalAt_global_traceOf (E : UnitaryEigenvarietyFamily d ι G R S) (z : ι) (g : G) :
    E.locus.evalAt z (E.globalCharPolyLaw.traceOf g) = (E.classicalLaw z).traceOf g := by
  rw [← E.globalCharPolyLaw.mapRing_traceOf (E.locus.evalAt z) g, E.mapRing_evalAt_eq_classicalLaw]

/-- Specializing `E.globalCharPolyLaw.detOf` at `z : ι` recovers `(E.classicalLaw z).detOf`. -/
theorem evalAt_global_detOf (E : UnitaryEigenvarietyFamily d ι G R S) (z : ι) (g : G) :
    E.locus.evalAt z (E.globalCharPolyLaw.detOf g) = (E.classicalLaw z).detOf g := by
  rw [← E.globalCharPolyLaw.mapRing_detOf (E.locus.evalAt z) g, E.mapRing_evalAt_eq_classicalLaw]

/-- Global Newton-Girard power-trace compatibility `powerTrace k g = traceOf (g ^ k)` across `R`. -/
theorem global_powerTrace_eq_traceOf_pow (E : UnitaryEigenvarietyFamily d ι G R S)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) (g : G) :
    E.globalCharPolyLaw.powerTrace k g = E.globalCharPolyLaw.traceOf (g ^ k) := by
  refine E.locus.ext_of_forall_evalAt fun z ↦ ?_
  rw [← mapRing_powerTrace E.globalCharPolyLaw (E.locus.evalAt z) k g,
    E.mapRing_evalAt_eq_classicalLaw z, E.evalAt_global_traceOf z (g ^ k),
    E.classical_powerTrace z k hk1 hkd g]

/-- Global polarized trace reciprocity `traceOf (c g) = μ g * traceOf g⁻¹` across `R`. -/
theorem global_traceOf_conj (E : UnitaryEigenvarietyFamily d ι G R S) (g : G) :
    E.globalCharPolyLaw.traceOf (E.involution.conj g) =
      (E.multiplier g : R) * E.globalCharPolyLaw.traceOf g⁻¹ := by
  refine E.locus.polarized_trace_of_forall_evalAt
    E.globalCharPolyLaw.traceOf (fun x ↦ (E.multiplier x : R)) E.involution.conj fun z ↦ ?_
  rw [E.evalAt_global_traceOf, E.evalAt_global_traceOf, ← E.classicalPolarized_multiplier z g,
    ← E.classicalPolarized_trace z, ← E.classicalPolarized_trace z,
    ← E.classicalPolarized_involution z]
  exact (E.classicalPolarized z).trace_conj g

/-- Global `PolarizedTraceFunction G R` lifted across `R` by Zariski density. -/
noncomputable def globalPolarizedTrace (E : UnitaryEigenvarietyFamily d ι G R S) :
    PolarizedTraceFunction G R where
  involution := E.involution
  multiplier := E.multiplier
  trace := E.globalCharPolyLaw.traceOf
  trace_mul_comm := E.globalCharPolyLaw.traceOf_mul_comm
  trace_conj := E.global_traceOf_conj

@[scoped simp]
theorem globalPolarizedTrace_trace (E : UnitaryEigenvarietyFamily d ι G R S) (g : G) :
    E.globalPolarizedTrace.trace g = E.globalCharPolyLaw.traceOf g := rfl

/-- Specializing `E.globalPolarizedTrace` at `z : ι` recovers `E.classicalPolarized z`. -/
theorem mapRingHom_evalAt_eq_classicalPolarized (E : UnitaryEigenvarietyFamily d ι G R S)
    (z : ι) : E.globalPolarizedTrace.mapRingHom (E.locus.evalAt z) = E.classicalPolarized z := by
  refine PolarizedTraceFunction.ext _ _ (E.classicalPolarized_involution z).symm ?_ fun g ↦ ?_
  · ext g
    exact (E.classicalPolarized_multiplier z g).symm
  · change E.locus.evalAt z (E.globalCharPolyLaw.traceOf g) = (E.classicalPolarized z).trace g
    rw [E.evalAt_global_traceOf z g, E.classicalPolarized_trace z g]

/-- Global determinant unit homomorphism `G →* Rˣ` extracted from `E.globalCharPolyLaw.detHom`. -/
noncomputable def globalDetUnitsHom (E : UnitaryEigenvarietyFamily d ι G R S) : G →* Rˣ :=
  Units.liftRight E.globalCharPolyLaw.detHom
    (fun g ↦ { val := E.globalCharPolyLaw.detOf g
               inv := E.globalCharPolyLaw.detOf g⁻¹
               val_inv := by rw [← E.globalCharPolyLaw.detOf_mul, mul_inv_cancel,
                 E.globalCharPolyLaw.detOf_one]
               inv_val := by rw [← E.globalCharPolyLaw.detOf_mul, inv_mul_cancel,
                 E.globalCharPolyLaw.detOf_one] })
    (fun _ ↦ rfl)

/-- In formal degree `2`, classical `TaylorWilesTrace.QuadraticPseudorep G (S z)` structures
compatible with `(E.classicalLaw z).traceOf` lift automatically across `R` to a global
`TaylorWilesTrace.QuadraticPseudorep G R`. -/
noncomputable def globalQuadraticPseudorep (E : UnitaryEigenvarietyFamily 2 ι G R S)
    (classicalQuad : ∀ z : ι, QuadraticPseudorep G (S z))
    (hquad : ∀ (z : ι) (g : G), (classicalQuad z).trace g = (E.classicalLaw z).traceOf g) :
    QuadraticPseudorep G R where
  trace := E.globalCharPolyLaw.traceOf
  trace_one := by
    rw [E.globalCharPolyLaw.traceOf_one]
    norm_num
  trace_comm := E.globalCharPolyLaw.traceOf_mul_comm
  frob_three x y w := by
    have hdef : frobeniusTraceDefect2 E.globalCharPolyLaw.traceOf x y w = 0 := by
      refine E.locus.frobenius_trace_id_of_forall_evalAt E.globalCharPolyLaw.traceOf fun z ↦ ?_
      have hfn : (fun g ↦ E.locus.evalAt z (E.globalCharPolyLaw.traceOf g)) =
          (classicalQuad z).trace := funext fun g ↦ by
        rw [E.evalAt_global_traceOf z g, hquad z g]
      rw [hfn, frobeniusTraceDefect2_eq_frobThreeExpr]
      exact (classicalQuad z).frob_three x y w
    rw [frobeniusTraceDefect2_eq_frobThreeExpr, frobThreeExpr_def] at hdef
    exact hdef

/-- In formal degree `2`, the recovered `twoQuadDet` of `E.globalQuadraticPseudorep` equals
`2 * E.globalCharPolyLaw.detOf` across the entire eigenvariety algebra `R`. -/
theorem twoQuadDet_globalQuadraticPseudorep (E : UnitaryEigenvarietyFamily 2 ι G R S)
    (classicalQuad : ∀ z : ι, QuadraticPseudorep G (S z))
    (hquad : ∀ (z : ι) (g : G), (classicalQuad z).trace g = (E.classicalLaw z).traceOf g)
    (g : G) :
    (E.globalQuadraticPseudorep classicalQuad hquad).twoQuadDet g =
      2 * E.globalCharPolyLaw.detOf g := by
  have hp2 := E.global_powerTrace_eq_traceOf_pow (by decide : 1 ≤ 2) (le_refl 2) g
  rw [CharPolyPreLaw.powerTrace_two] at hp2
  change E.globalCharPolyLaw.traceOf g * E.globalCharPolyLaw.traceOf g -
      E.globalCharPolyLaw.traceOf (g * g) = 2 * E.globalCharPolyLaw.elemCoeff 2 g
  rw [← sq g, ← hp2]
  ring

/-! ### 2. Boundary Specialization and Chebotarev Frobenius Uniqueness -/

/-- Specialized polarization multiplier `G →* Lˣ` at any non-classical or boundary ring
homomorphism `y : R →+* L`. -/
def boundaryMultiplier (E : UnitaryEigenvarietyFamily d ι G R S) (y : R →+* L) : G →* Lˣ :=
  (Units.map y.toMonoidHom).comp E.multiplier

/-- Specialized `CharPolyPreLaw d G L` at any non-classical or boundary algebra homomorphism
`y : R →+* L`. -/
noncomputable def boundaryCharPolyLaw (E : UnitaryEigenvarietyFamily d ι G R S) (y : R →+* L) :
    CharPolyPreLaw d G L :=
  E.globalCharPolyLaw.mapRing y

@[scoped simp]
theorem boundaryCharPolyLaw_charPoly (E : UnitaryEigenvarietyFamily d ι G R S) (y : R →+* L)
    (g : G) :
    (E.boundaryCharPolyLaw y).charPoly g = (E.polyMap g).map y := rfl

/-- Specialized `PolarizedTraceFunction G L` at any non-classical or boundary algebra homomorphism
`y : R →+* L`. -/
noncomputable def boundaryPolarizedTrace (E : UnitaryEigenvarietyFamily d ι G R S) (y : R →+* L) :
    PolarizedTraceFunction G L :=
  E.globalPolarizedTrace.mapRingHom y

@[scoped simp]
theorem boundaryPolarizedTrace_involution (E : UnitaryEigenvarietyFamily d ι G R S)
    (y : R →+* L) :
    (E.boundaryPolarizedTrace y).involution = E.involution := rfl

@[scoped simp]
theorem boundaryPolarizedTrace_trace (E : UnitaryEigenvarietyFamily d ι G R S) (y : R →+* L)
    (g : G) :
    (E.boundaryPolarizedTrace y).trace g = y (E.globalCharPolyLaw.traceOf g) := rfl

/-- Agreement between `(E.boundaryPolarizedTrace y).trace` and `(E.boundaryCharPolyLaw y).traceOf`
at every boundary specialization `y : R →+* L`. -/
theorem boundaryPolarizedTrace_eq_traceOf (E : UnitaryEigenvarietyFamily d ι G R S)
    (y : R →+* L) (g : G) :
    (E.boundaryPolarizedTrace y).trace g = (E.boundaryCharPolyLaw y).traceOf g := by
  rw [boundaryPolarizedTrace_trace, boundaryCharPolyLaw, E.globalCharPolyLaw.mapRing_traceOf y g]

/-- Every boundary specialization `E.boundaryCharPolyLaw y` inherits Newton-Girard power-trace
compatibility `powerTrace k g = traceOf (g ^ k)` for `1 ≤ k ≤ d`. -/
theorem boundary_powerTrace_eq_traceOf_pow (E : UnitaryEigenvarietyFamily d ι G R S)
    (y : R →+* L) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) (g : G) :
    (E.boundaryCharPolyLaw y).powerTrace k g = (E.boundaryCharPolyLaw y).traceOf (g ^ k) := by
  rw [boundaryCharPolyLaw, mapRing_powerTrace, E.global_powerTrace_eq_traceOf_pow hk1 hkd g,
    E.globalCharPolyLaw.mapRing_traceOf]

/-- Specialized `QuadraticPseudorep G L` at any boundary homomorphism `y : R →+* L` in formal
degree `2`. -/
noncomputable def boundaryQuadraticPseudorep (E : UnitaryEigenvarietyFamily 2 ι G R S)
    (y : R →+* L) (classicalQuad : ∀ z : ι, QuadraticPseudorep G (S z))
    (hquad : ∀ (z : ι) (g : G), (classicalQuad z).trace g = (E.classicalLaw z).traceOf g) :
    QuadraticPseudorep G L :=
  (E.globalQuadraticPseudorep classicalQuad hquad).map y

end UnitaryEigenvarietyFamily

/-- **Main Theorem 1 (`chenevier_harris_global_determinant_extension`)**: Zariski-dense classical
determinant and polarization laws on `ι` automatically lift `E.polyMap` to a global monic
`CharPolyPreLaw d G R` and a global `PolarizedTraceFunction G R` across the entire
eigenvariety algebra `R`, recovering every classical specialization `E.classicalLaw z` and
enforcing both Newton power-trace compatibility and involutive multiplier annihilator symmetry on
`R`. -/
theorem chenevier_harris_global_determinant_extension
    {d : ℕ} {ι G R : Type*} {S : ι → Type*}
    [Group G] [CommRing R] [∀ z, CommRing (S z)]
    (E : UnitaryEigenvarietyFamily d ι G R S) :
    (∀ z : ι, E.globalCharPolyLaw.mapRing (E.locus.evalAt z) = E.classicalLaw z) ∧
      (∀ g : G, (E.polyMap g).Monic) ∧
      (∀ g h : G, E.polyMap (g * h) = E.polyMap (h * g)) ∧
      (∀ g h : G, E.globalCharPolyLaw.detOf (g * h) =
        E.globalCharPolyLaw.detOf g * E.globalCharPolyLaw.detOf h) ∧
      (∀ g : G, E.globalPolarizedTrace.trace (E.involution.conj g) =
        (E.multiplier g : R) * E.globalPolarizedTrace.trace g⁻¹) ∧
      (∀ g : G, ((E.multiplier (E.involution.conj g) : R) - (E.multiplier g : R)) *
        E.globalCharPolyLaw.traceOf g⁻¹ = 0) :=
  ⟨E.mapRing_evalAt_eq_classicalLaw,
    E.polyMap_monic,
    E.polyMap_mul_comm,
    E.globalCharPolyLaw.detOf_mul,
    E.globalPolarizedTrace.trace_conj,
    E.globalPolarizedTrace.multiplier_involutive_on_trace⟩

/-- **Main Theorem 1 (Degree-Two Companion, `chenevier_harris_degree_two_global_extension`)**: in
formal degree `d = 2`, classical `TaylorWilesTrace.QuadraticPseudorep` structures on `ι` lift
globally to `R`, matching `2 * detOf`, satisfying the universal 2-scaled Cayley-Hamilton trace
relation on `R`, and (when `2` is invertible in `R`) identifying `E.polyMap g` with
`ZariskiDenseLocus.degTwoCharPoly`. -/
theorem chenevier_harris_degree_two_global_extension
    {ι G R : Type*} {S : ι → Type*}
    [Group G] [CommRing R] [∀ z, CommRing (S z)]
    (E : UnitaryEigenvarietyFamily 2 ι G R S)
    (classicalQuad : ∀ z : ι, QuadraticPseudorep G (S z))
    (hquad : ∀ (z : ι) (g : G), (classicalQuad z).trace g = (E.classicalLaw z).traceOf g) :
    let Q := E.globalQuadraticPseudorep classicalQuad hquad
    (∀ g : G, Q.trace g = E.globalCharPolyLaw.traceOf g) ∧
      (∀ g : G, Q.twoQuadDet g = 2 * E.globalCharPolyLaw.detOf g) ∧
      (∀ x w : G, 2 * Q.trace (x * x * w) - 2 * Q.trace x * Q.trace (x * w) +
        Q.twoQuadDet x * Q.trace w = 0) ∧
      (∀ g : G, E.polyMap g =
        degTwoCharPoly E.globalCharPolyLaw.traceOf E.globalCharPolyLaw.detOf g) ∧
      (∀ g : G, Q.trace (E.involution.conj g) = (E.multiplier g : R) * Q.trace g⁻¹) := by
  dsimp only
  refine ⟨fun _ ↦ rfl,
    E.twoQuadDet_globalQuadraticPseudorep classicalQuad hquad,
    (E.globalQuadraticPseudorep classicalQuad hquad).two_cayley_hamilton_trace,
    fun g ↦ ?_,
    E.global_traceOf_conj⟩
  rw [← E.globalCharPolyLaw_charPoly g, E.globalCharPolyLaw.charPoly_eq_sum_elemCoeff g,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    E.globalCharPolyLaw.elemCoeff_zero g]
  change (-1 : R) ^ 0 • C 1 * X ^ 2 + (-1 : R) ^ 1 • C (E.globalCharPolyLaw.traceOf g) * X ^ 1 +
      (-1 : R) ^ 2 • C (E.globalCharPolyLaw.detOf g) * X ^ 0 =
    X ^ 2 - C (E.globalCharPolyLaw.traceOf g) * X + C (E.globalCharPolyLaw.detOf g)
  simp only [pow_zero, pow_one, neg_one_sq, one_smul, neg_one_smul, map_one, mul_one, one_mul]
  ring

/-- **Main Theorem 2 (`boundary_point_polarized_determinant_specialization`)**: for any
non-classical or boundary ring homomorphism `y : R →+* L` on a `UnitaryEigenvarietyFamily`,
specialization produces a verified `CharPolyPreLaw d G L` and `PolarizedTraceFunction G L`
satisfying identity normalization, cyclic conjugation invariance, multiplicative determinant,
polarized trace reciprocity, and group determinant invertibility. -/
theorem boundary_point_polarized_determinant_specialization
    {d : ℕ} {ι G R L : Type*} {S : ι → Type*}
    [Group G] [CommRing R] [CommRing L] [∀ z, CommRing (S z)]
    (E : UnitaryEigenvarietyFamily d ι G R S) (y : R →+* L) :
    (E.boundaryCharPolyLaw y).charPoly 1 = (X - 1) ^ d ∧
      (∀ g h : G, (E.boundaryCharPolyLaw y).charPoly (g * h) =
        (E.boundaryCharPolyLaw y).charPoly (h * g)) ∧
      (∀ g h : G, (E.boundaryCharPolyLaw y).detOf (g * h) =
        (E.boundaryCharPolyLaw y).detOf g * (E.boundaryCharPolyLaw y).detOf h) ∧
      (∀ g : G, (E.boundaryPolarizedTrace y).trace g = (E.boundaryCharPolyLaw y).traceOf g) ∧
      (∀ g : G, (E.boundaryCharPolyLaw y).traceOf (E.involution.conj g) =
        (E.boundaryMultiplier y g : L) * (E.boundaryCharPolyLaw y).traceOf g⁻¹) ∧
      (∀ g : G, (E.boundaryCharPolyLaw y).detOf g⁻¹ * (E.boundaryCharPolyLaw y).detOf g = 1) := by
  refine ⟨(E.boundaryCharPolyLaw y).charPoly_one,
    (E.boundaryCharPolyLaw y).charPoly_mul_comm,
    (E.boundaryCharPolyLaw y).detOf_mul,
    E.boundaryPolarizedTrace_eq_traceOf y,
    fun g ↦ ?_,
    fun g ↦ ?_⟩
  · rw [← E.boundaryPolarizedTrace_eq_traceOf y, ← E.boundaryPolarizedTrace_eq_traceOf y]
    exact (E.boundaryPolarizedTrace y).trace_conj g
  · rw [← (E.boundaryCharPolyLaw y).detOf_mul, inv_mul_cancel, (E.boundaryCharPolyLaw y).detOf_one]

/-- **Chebotarev Uniqueness of Boundary Characteristic Polynomials
(`boundary_charpoly_unique_of_frobenius_match`)**: when `G` carries a `ChebotarevDenseSet G` and
`L` is a Hausdorff topological space, any `CharPolyPreLaw d G L` with coefficientwise continuous
characteristic polynomials matching `E.boundaryCharPolyLaw y` on `C.frobeniusSet` equals
`E.boundaryCharPolyLaw y` on all of `G`. -/
theorem boundary_charpoly_unique_of_frobenius_match
    {d : ℕ} {ι G R L : Type*} {S : ι → Type*}
    [Group G] [TopologicalSpace G] [CommRing R] [CommRing L] [TopologicalSpace L] [T2Space L]
    [∀ z, CommRing (S z)]
    (E : UnitaryEigenvarietyFamily d ι G R S) (y : R →+* L)
    (C : ChebotarevDenseSet G) (D : CharPolyPreLaw d G L)
    (hcont_bdry : ∀ j : ℕ, j ≤ d →
      Continuous (fun g : G ↦ ((E.boundaryCharPolyLaw y).charPoly g).coeff j))
    (hcont_D : ∀ j : ℕ, j ≤ d → Continuous (fun g : G ↦ (D.charPoly g).coeff j))
    (hfrob : ∀ γ ∈ C.frobeniusSet, (E.boundaryCharPolyLaw y).charPoly γ = D.charPoly γ) :
    E.boundaryCharPolyLaw y = D ∧
      ∀ g : G, (E.boundaryCharPolyLaw y).charPoly g = D.charPoly g := by
  have hall : ∀ g : G, (E.boundaryCharPolyLaw y).charPoly g = D.charPoly g := by
    intro g
    ext j
    by_cases hj : j ≤ d
    · exact C.continuous_trace_eq_apply_of_eq_on_frobenius (hcont_bdry j hj) (hcont_D j hj)
        (fun γ hγ ↦ congrArg (fun P ↦ P.coeff j) (hfrob γ hγ)) g
    · have hgt : d < j := Nat.lt_of_not_ge hj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (Nat.lt_of_le_of_lt ((E.boundaryCharPolyLaw y).natDegree_le g) hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt (D.natDegree_le g) hgt)]
  exact ⟨CharPolyPreLaw.ext hall, hall⟩

/-- **Chebotarev-Newton-Girard Boundary Uniqueness from Frobenius Traces
(`boundary_charpoly_unique_of_frobenius_powerTraces`)**: when `(d! : L)` is invertible in `L`, any
`CharPolyPreLaw d G L` whose continuous Newton power traces `powerTrace k` (`1 ≤ k ≤ d`) match
`(E.boundaryCharPolyLaw y).traceOf (γ ^ k)` on `C.frobeniusSet` coincides identically with
`E.boundaryCharPolyLaw y` on all of `G`. -/
theorem boundary_charpoly_unique_of_frobenius_powerTraces
    {d : ℕ} {ι G R L : Type*} {S : ι → Type*}
    [Group G] [TopologicalSpace G] [CommRing R] [CommRing L] [TopologicalSpace L] [T2Space L]
    [∀ z, CommRing (S z)]
    (E : UnitaryEigenvarietyFamily d ι G R S) (y : R →+* L)
    (C : ChebotarevDenseSet G) (D : CharPolyPreLaw d G L)
    (hfact : IsUnit ((Nat.factorial d : ℕ) : L))
    (hcont_bdry : ∀ k : ℕ, 1 ≤ k → k ≤ d →
      Continuous (fun g : G ↦ (E.boundaryCharPolyLaw y).powerTrace k g))
    (hcont_D : ∀ k : ℕ, 1 ≤ k → k ≤ d → Continuous (fun g : G ↦ D.powerTrace k g))
    (hfrob : ∀ k : ℕ, 1 ≤ k → k ≤ d → ∀ γ ∈ C.frobeniusSet,
      (E.boundaryCharPolyLaw y).traceOf (γ ^ k) = D.powerTrace k γ) :
    E.boundaryCharPolyLaw y = D := by
  refine CharPolyPreLaw.ext_of_powerTraces_eq_of_factorial_isUnit hfact fun k hk1 hkd g ↦ ?_
  exact C.continuous_trace_eq_apply_of_eq_on_frobenius (hcont_bdry k hk1 hkd) (hcont_D k hk1 hkd)
    (fun γ hγ ↦ by rw [E.boundary_powerTrace_eq_traceOf_pow y hk1 hkd γ, hfrob k hk1 hkd γ hγ]) g

/-- Ground producer 1 for `UnitaryEigenvarietyFamily`: any `SeparatingPointFamily ι R S`, outer
involution `c`, multiplier `μ`, and `d`-tuple of characters `χ : Fin d → (G →* Rˣ)` paired via an
involution `σ : Equiv.Perm (Fin d)` (`χ (σ i) (c g) = μ g * (χ i g)⁻¹`) assemble into a verified
`UnitaryEigenvarietyFamily d ι G R S`. -/
noncomputable def splitUnitaryEigenvarietyFamily
    {d : ℕ} {ι G R : Type*} {S : ι → Type*}
    [Group G] [CommRing R] [∀ z, CommRing (S z)]
    (F : SeparatingPointFamily ι R S) (c : GroupInvolution G) (μ : G →* Rˣ)
    (χ : Fin d → (G →* Rˣ)) (σ : Equiv.Perm (Fin d))
    (hpair : ∀ (i : Fin d) (g : G), χ (σ i) (c.conj g) = μ g * (χ i g)⁻¹) :
    UnitaryEigenvarietyFamily d ι G R S where
  locus := F
  involution := c
  multiplier := μ
  polyMap := (ofSplitChars (fun i ↦ (Units.coeHom R).comp (χ i))).charPoly
  classicalLaw z := ofSplitChars (fun i ↦ (F.evalAt z).toMonoidHom.comp
    ((Units.coeHom R).comp (χ i)))
  classicalLaw_spec z g := by
    rw [ofSplitChars_charPoly, ofSplitChars_charPoly, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  classical_powerTrace z k hk1 _ g :=
    powerTrace_ofSplitChars_eq_traceOf_pow _ hk1 g
  classicalPolarized z :=
    { involution := c
      multiplier := (Units.map (F.evalAt z).toMonoidHom).comp μ
      trace := (ofSplitChars (fun i ↦ (F.evalAt z).toMonoidHom.comp
        ((Units.coeHom R).comp (χ i)))).traceOf
      trace_mul_comm := (ofSplitChars _).traceOf_mul_comm
      trace_conj g := by
        rw [traceOf_ofSplitChars, traceOf_ofSplitChars]
        have hperm : (∑ i : Fin d, F.evalAt z (χ i (c.conj g) : R)) =
            ∑ i : Fin d, F.evalAt z (χ (σ i) (c.conj g) : R) :=
          (Equiv.sum_comp σ fun i ↦ F.evalAt z (χ i (c.conj g) : R)).symm
        change (∑ i : Fin d, F.evalAt z (χ i (c.conj g) : R)) =
          F.evalAt z (μ g : R) * ∑ i : Fin d, F.evalAt z (χ i g⁻¹ : R)
        rw [hperm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hpair i g, map_inv, Units.val_mul, map_mul] }
  classicalPolarized_involution _ := rfl
  classicalPolarized_multiplier _ _ := rfl
  classicalPolarized_trace _ _ := rfl

/-- Ground producer 2 for `UnitaryEigenvarietyFamily`: any `SeparatingPointFamily ι R S` and rank-2
invertible matrix representation `ρ : G →* (Matrix (Fin 2) (Fin 2) R)ˣ` assemble via universal
symplectic self-duality (`symplecticRankTwo`) into a `UnitaryEigenvarietyFamily 2 ι G R S`. -/
noncomputable def symplecticTwoEigenvarietyFamily
    {ι G R : Type*} {S : ι → Type*}
    [Group G] [CommRing R] [∀ z, CommRing (S z)]
    (F : SeparatingPointFamily ι R S) (ρ : G →* (Matrix (Fin 2) (Fin 2) R)ˣ) :
    UnitaryEigenvarietyFamily 2 ι G R S where
  locus := F
  involution := idInvolution G
  multiplier := (Units.map Matrix.detMonoidHom).comp ρ
  polyMap g := Matrix.charpoly (ρ g : Matrix (Fin 2) (Fin 2) R)
  classicalLaw z := ofMatrixRep
    ((F.evalAt z).mapMatrix.toMonoidHom.comp ((Units.coeHom (Matrix (Fin 2) (Fin 2) R)).comp ρ))
  classicalLaw_spec z g := (Matrix.charpoly_map (ρ g : Matrix (Fin 2) (Fin 2) R) (F.evalAt z)).symm
  classical_powerTrace z k hk1 hkd g := by
    let ρz : G →* Matrix (Fin 2) (Fin 2) (S z) :=
      (F.evalAt z).mapMatrix.toMonoidHom.comp ((Units.coeHom (Matrix (Fin 2) (Fin 2) R)).comp ρ)
    interval_cases k
    · rw [CharPolyPreLaw.powerTrace_one, pow_one]
    · change (ofMatrixAlg 2 (S z)).powerTrace 2 (ρz g) = (ofMatrixRep ρz).traceOf (g ^ 2)
      rw [powerTrace_two_ofMatrixAlg_eq_trace_sq, traceOf_ofMatrixRep, map_pow]
  classicalPolarized z := ((symplecticRankTwo ρ).baseChange (F.evalAt z)).toPolarizedTraceFunction
  classicalPolarized_involution _ := rfl
  classicalPolarized_multiplier _ _ := rfl
  classicalPolarized_trace z g :=
    (traceOf_ofMatrixRep
      ((F.evalAt z).mapMatrix.toMonoidHom.comp
        ((Units.coeHom (Matrix (Fin 2) (Fin 2) R)).comp ρ)) g).symm

/-- Global trace and determinant of `symplecticTwoEigenvarietyFamily F ρ` equal the matrix trace
and determinant of `ρ g` in `R`. -/
theorem symplecticTwoEigenvarietyFamily_traceOf_and_detOf
    {ι G R : Type*} {S : ι → Type*}
    [Group G] [CommRing R] [∀ z, CommRing (S z)]
    (F : SeparatingPointFamily ι R S) (ρ : G →* (Matrix (Fin 2) (Fin 2) R)ˣ) (g : G) :
    (symplecticTwoEigenvarietyFamily F ρ).globalCharPolyLaw.traceOf g =
      Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) R) ∧
    (symplecticTwoEigenvarietyFamily F ρ).globalCharPolyLaw.detOf g =
      Matrix.det (ρ g : Matrix (Fin 2) (Fin 2) R) := by
  refine ⟨?_, ?_⟩
  · rw [CharPolyPreLaw.traceOf_eq_neg_nextCoeff]
    exact (Matrix.trace_eq_neg_charpoly_nextCoeff (ρ g : Matrix (Fin 2) (Fin 2) R)).symm
  · rw [CharPolyPreLaw.detOf_eq_sign_coeff_zero,
      UnitaryEigenvarietyFamily.globalCharPolyLaw_charPoly]
    have h := (Matrix.det_eq_sign_charpoly_coeff (ρ g : Matrix (Fin 2) (Fin 2) R)).symm
    rwa [Fintype.card_fin] at h

end UnitaryEigenvarietyFamilies

/-! ### 3. Attaching Semisimple Polarized Galois Representations at Boundary Points -/

section PolarizedBoundaryAttachments

/-- A split semisimple Galois attachment of rank `n` over a field `K`, extending
`SemisimpleMatrixLift.SplitSemisimpleLift n G K` with an outer involution `c`, a multiplier `μ`,
and an involutive coordinate pairing `σ : Equiv.Perm (Fin n)` witnessing
`chars (σ i) (c.conj g) = μ g * (chars i g)⁻¹`. -/
structure PolarizedSplitAttachment (n : ℕ) (G K : Type*) [Group G] [Field K]
    extends SplitSemisimpleLift n G K where
  /-- Outer Galois conjugation involution on `G`. -/
  involution : GroupInvolution G
  /-- Polarization multiplier character `G →* Kˣ`. -/
  multiplier : G →* Kˣ
  /-- Involutive coordinate permutation pairing dual diagonal characters. -/
  pairingPerm : Equiv.Perm (Fin n)
  /-- Involutivity `σ (σ i) = i` of the coordinate pairing permutation. -/
  pairingPerm_involutive : ∀ i : Fin n, pairingPerm (pairingPerm i) = i
  /-- Conjugate-inverse pairing law `χ_{σ(i)}(c(g)) = μ(g) * χ_i(g)⁻¹` for all `i` and `g`. -/
  chars_conj_eq : ∀ (i : Fin n) (g : G),
    chars (pairingPerm i) (involution.conj g) = multiplier g * (chars i g)⁻¹

namespace PolarizedSplitAttachment

variable {n : ℕ} {G K : Type*} [Group G] [Field K]

/-- Invertible `n × n` permutation Gram matrix unit `J_σ` for a `PolarizedSplitAttachment`. -/
def gramPermUnit (A : PolarizedSplitAttachment n G K) : (Matrix (Fin n) (Fin n) K)ˣ :=
  permGLUnit K A.pairingPerm

@[scoped simp]
theorem coe_gramPermUnit (A : PolarizedSplitAttachment n G K) :
    ((A.gramPermUnit : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) =
      permMat K A.pairingPerm := rfl

/-- Symmetric transpose identity `J_σᵀ = 1 • J_σ` derived from `pairingPerm_involutive`. -/
theorem gramPerm_transpose (A : PolarizedSplitAttachment n G K) :
    Matrix.transpose (A.gramPermUnit : Matrix (Fin n) (Fin n) K) =
      (1 : K) • (A.gramPermUnit : Matrix (Fin n) (Fin n) K) := by
  ext i j
  rw [coe_gramPermUnit, Matrix.transpose_apply, Matrix.smul_apply, one_smul,
    permMat_apply, permMat_apply]
  have hiff : A.pairingPerm j = i ↔ A.pairingPerm i = j :=
    ⟨fun hji ↦ hji ▸ A.pairingPerm_involutive j, fun hij ↦ hij ▸ A.pairingPerm_involutive i⟩
  by_cases h : A.pairingPerm i = j
  · simp only [hiff.mpr h, h, ↓reduceIte]
  · have h' : A.pairingPerm j ≠ i := fun hji ↦ h (hiff.mp hji)
    simp only [h', h, ↓reduceIte]

/-- Twisted conjugate Gram equivariance `ρ(c(g))ᵀ * J_σ * ρ(g) = μ(g) • J_σ`. -/
theorem gramPerm_equivariance (A : PolarizedSplitAttachment n G K) (g : G) :
    Matrix.transpose ((A.toGLRep (A.involution.conj g) : (Matrix (Fin n) (Fin n) K)ˣ) :
        Matrix (Fin n) (Fin n) K) *
      (A.gramPermUnit : Matrix (Fin n) (Fin n) K) *
      ((A.toGLRep g : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) =
      (A.multiplier g : K) • (A.gramPermUnit : Matrix (Fin n) (Fin n) K) := by
  rw [SplitSemisimpleLift.coe_toGLRep_apply, SplitSemisimpleLift.coe_toGLRep_apply,
    Matrix.diagonal_transpose, coe_gramPermUnit]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, permMat_apply, smul_eq_mul]
  by_cases hij : A.pairingPerm i = j
  · have hji : A.pairingPerm j = i := hij ▸ A.pairingPerm_involutive i
    simp only [hij, ↓reduceIte, mul_one]
    rw [← hji, A.chars_conj_eq j g, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  · simp only [hij, ↓reduceIte, mul_zero, zero_mul]

/-- Orthogonal (`sign = 1`) `PolarizedMatrixRep` built from `PolarizedSplitAttachment`. -/
def toPolarizedMatrixRep (A : PolarizedSplitAttachment n G K) : PolarizedMatrixRep n G K where
  involution := A.involution
  multiplier := A.multiplier
  rep := A.toGLRep
  gram := A.gramPermUnit
  sign := 1
  sign_sq := mul_one 1
  gram_transpose := Units.val_one (α := K) ▸ A.gramPerm_transpose
  equivariance := A.gramPerm_equivariance

@[scoped simp]
theorem toPolarizedMatrixRep_sign (A : PolarizedSplitAttachment n G K) :
    A.toPolarizedMatrixRep.sign = 1 := rfl

/-- Canonical `CharPolyPreLaw n G K` induced by the diagonal characters of `A`. -/
noncomputable def toCharPolyLaw (A : PolarizedSplitAttachment n G K) : CharPolyPreLaw n G K :=
  ofSplitChars (fun i ↦ (Units.coeHom K).comp (A.chars i))

/-- Agreement between `Matrix.charpoly (A.toPolarizedMatrixRep.mat g)` and `A.toCharPolyLaw`. -/
theorem charpoly_mat_eq_toCharPolyLaw (A : PolarizedSplitAttachment n G K) (g : G) :
    Matrix.charpoly (A.toPolarizedMatrixRep.mat g) = A.toCharPolyLaw.charPoly g :=
  (A.charpoly_toGLRep g).trans rfl

end PolarizedSplitAttachment

/-- Ground producer 1 for `PolarizedSplitAttachment`: trivial `n`-dimensional split attachment. -/
def trivialPolarizedSplitAttachment (n : ℕ) (G K : Type*) [Group G] [Field K] :
    PolarizedSplitAttachment n G K where
  toSplitSemisimpleLift := trivialSplitLift n G K
  involution := idInvolution G
  multiplier := 1
  pairingPerm := 1
  pairingPerm_involutive _ := rfl
  chars_conj_eq _ _ := by simp

/-- Ground producer 2 for `PolarizedSplitAttachment`: hyperbolic rank-2 character pair. -/
def hyperbolicPairSplitAttachment {G K : Type*} [Group G] [Field K]
    (c : GroupInvolution G) (μ : PolarizedMultiplier c K) (χ : G →* Kˣ) :
    PolarizedSplitAttachment 2 G K where
  chars := ![χ,
    { toFun := fun g ↦ μ.char g * (χ (c.conj g))⁻¹
      map_one' := by simp
      map_mul' := fun g h ↦ by
        simp only [map_mul, mul_inv]
        exact mul_mul_mul_comm (μ.char g) (μ.char h) (χ (c.conj g))⁻¹ (χ (c.conj h))⁻¹ }]
  involution := c
  multiplier := μ.char
  pairingPerm := Equiv.swap 0 1
  pairingPerm_involutive i := Equiv.swap_apply_self 0 1 i
  chars_conj_eq i g := by
    fin_cases i
    · change μ.char (c.conj g) * (χ (c.conj (c.conj g)))⁻¹ = μ.char g * (χ g)⁻¹
      rw [μ.conj_eq g, c.conj_conj g]
    · change χ (c.conj g) = μ.char g * (μ.char g * (χ (c.conj g))⁻¹)⁻¹
      rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Ground producer 3 for `PolarizedSplitAttachment`: split-place rank-2 attachment on `G × G`. -/
def swapPlaceSplitAttachment {G K : Type*} [Group G] [Field K] (χ : G →* Kˣ) :
    PolarizedSplitAttachment 2 (G × G) K :=
  hyperbolicPairSplitAttachment (swapInvolution G)
    (trivialPolarizedMultiplier (swapInvolution G) K) (χ.comp (MonoidHom.fst G G))

/-- Concrete rational `PolarizedSplitAttachment` on `Multiplicative ℤ` with `(2^m, 2^{-m})`. -/
def doublingHyperbolicSplitAttachment : PolarizedSplitAttachment 2 (Multiplicative ℤ) ℚ :=
  hyperbolicPairSplitAttachment (idInvolution (Multiplicative ℤ))
    (trivialPolarizedMultiplier (idInvolution (Multiplicative ℤ)) ℚ) doublingChar

/-- A polarized Galois representation attachment of rank `n` over a field `K`, pairing a Chenevier
characteristic-polynomial determinant law `detLaw : CharPolyPreLaw n G K` with a genuine
`PolarizedDualTrace.PolarizedMatrixRep n G K` whose matrix characteristic polynomial realizes
`detLaw.charPoly` on all of `G`. -/
structure PolarizedGaloisAttachment (n : ℕ) (G K : Type*) [Group G] [Field K] where
  /-- Target characteristic-polynomial determinant law on `G` over `K`. -/
  detLaw : CharPolyPreLaw n G K
  /-- Attached polarized `GL_n(K)` Galois representation. -/
  polarizedRep : PolarizedMatrixRep n G K
  /-- Exact characteristic-polynomial compatibility on all of `G`. -/
  charpoly_eq : ∀ g : G, Matrix.charpoly (polarizedRep.mat g) = detLaw.charPoly g

namespace PolarizedGaloisAttachment

variable {n : ℕ} {G K : Type*} [Group G] [Field K]

@[scoped simp]
theorem trace_polarizedRep_mat (A : PolarizedGaloisAttachment n G K) (g : G) :
    Matrix.trace (A.polarizedRep.mat g) = A.detLaw.traceOf g := by
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, A.charpoly_eq g,
    ← A.detLaw.traceOf_eq_neg_nextCoeff]

@[scoped simp]
theorem det_polarizedRep_mat (A : PolarizedGaloisAttachment n G K) (g : G) :
    Matrix.det (A.polarizedRep.mat g) = A.detLaw.detOf g := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, A.charpoly_eq g,
    ← A.detLaw.detOf_eq_sign_coeff_zero]

/-- Polarized trace reciprocity on `detLaw.traceOf` inherited from `A.polarizedRep`. -/
theorem traceOf_conj_reciprocity (A : PolarizedGaloisAttachment n G K) (g : G) :
    A.detLaw.traceOf (A.polarizedRep.involution.conj g) =
      (A.polarizedRep.multiplier g : K) * A.detLaw.traceOf g⁻¹ := by
  rw [← A.trace_polarizedRep_mat, ← A.trace_polarizedRep_mat]
  exact A.polarizedRep.toPolarizedTraceFunction.trace_conj g

/-- Polarized determinant relation `detOf (c g) * detOf g = μ(g)^n` inherited from
`A.polarizedRep`. -/
theorem detOf_conj_relation (A : PolarizedGaloisAttachment n G K) (g : G) :
    A.detLaw.detOf (A.polarizedRep.involution.conj g) * A.detLaw.detOf g =
      (A.polarizedRep.multiplier g : K) ^ n := by
  rw [← A.det_polarizedRep_mat, ← A.det_polarizedRep_mat]
  exact A.polarizedRep.polarized_det_relation g

end PolarizedGaloisAttachment

/-- Every `PolarizedSplitAttachment n G K` induces a canonical `PolarizedGaloisAttachment n G K`. -/
noncomputable def PolarizedSplitAttachment.toPolarizedGaloisAttachment
    {n : ℕ} {G K : Type*} [Group G] [Field K]
    (A : PolarizedSplitAttachment n G K) : PolarizedGaloisAttachment n G K where
  detLaw := A.toCharPolyLaw
  polarizedRep := A.toPolarizedMatrixRep
  charpoly_eq := A.charpoly_mat_eq_toCharPolyLaw

/-- Ground producer 1 for `PolarizedGaloisAttachment`: rational rank-2 hyperbolic attachment. -/
noncomputable def doublingSplitGaloisAttachment :
    PolarizedGaloisAttachment 2 (Multiplicative ℤ) ℚ :=
  doublingHyperbolicSplitAttachment.toPolarizedGaloisAttachment

/-- Every `IrreducibleTwoRep G K` induces a symplectic `PolarizedGaloisAttachment 2 G K`. -/
noncomputable def IrreducibleTwoRep.toSymplecticGaloisAttachment
    {G K : Type*} [Group G] [Field K]
    (R₂ : IrreducibleTwoRep G K) : PolarizedGaloisAttachment 2 G K where
  detLaw := ofMatrixRep ((Units.coeHom (Matrix (Fin 2) (Fin 2) K)).comp R₂.rep)
  polarizedRep := symplecticRankTwo R₂.rep
  charpoly_eq _ := rfl

/-- Ground producer 2 for `PolarizedGaloisAttachment`: non-abelian dihedral rank-2 attachment. -/
noncomputable def dihedralSymplecticGaloisAttachment (K : Type*) [Field K] [NeZero (2 : K)] :
    PolarizedGaloisAttachment 2 (DihedralGroup 4) K :=
  IrreducibleTwoRep.toSymplecticGaloisAttachment (dihedralFourIrred K)

/-- Ground producer 3 for `PolarizedGaloisAttachment`: full `GL_2(K)` symplectic attachment. -/
noncomputable def fullGLTwoSymplecticAttachment (K : Type*) [Field K] :
    PolarizedGaloisAttachment 2 (Matrix (Fin 2) (Fin 2) K)ˣ K :=
  IrreducibleTwoRep.toSymplecticGaloisAttachment (fullGLTwoIrred K)

/-- Characteristic-zero Satake polynomial identification: over `[Field K] [CharZero K]`, any
`SplitSemisimpleLift n G K` whose trace matches `(E.boundaryCharPolyLaw y).traceOf` on `G` has
matrix characteristic polynomial equal to `(E.boundaryCharPolyLaw y).charPoly g` everywhere. -/
theorem splitLift_charpoly_eq_boundaryCharPoly
    {n : ℕ} {ι G R K : Type*} {S : ι → Type*}
    [Group G] [CommRing R] [Field K] [CharZero K] [∀ z, CommRing (S z)]
    (E : UnitaryEigenvarietyFamily n ι G R S) (y : R →+* K)
    (L : SplitSemisimpleLift n G K)
    (htrace : ∀ g : G, Matrix.trace (L.toGLRep g : Matrix (Fin n) (Fin n) K) =
      (E.boundaryCharPolyLaw y).traceOf g) :
    ∀ g : G, Matrix.charpoly (L.toGLRep g : Matrix (Fin n) (Fin n) K) =
      (E.boundaryCharPolyLaw y).charPoly g := by
  let DL : CharPolyPreLaw n G K := ofSplitChars (fun i ↦ (Units.coeHom K).comp (L.chars i))
  have hfact : IsUnit ((Nat.factorial n : ℕ) : K) :=
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hDL : DL = E.boundaryCharPolyLaw y := by
    refine CharPolyPreLaw.ext_of_powerTraces_eq_of_factorial_isUnit hfact fun k hk1 hkn g ↦ ?_
    rw [powerTrace_ofSplitChars_eq_traceOf_pow _ hk1 g, traceOf_ofSplitChars,
      E.boundary_powerTrace_eq_traceOf_pow y hk1 hkn g, ← htrace (g ^ k), L.trace_toGLRep]
    rfl
  intro g
  rw [L.charpoly_toGLRep g, ← hDL]
  rfl

/-- Algebraic discrete form of Main Theorem 3: over `[Field K] [CharZero K]`, any two
`SplitSemisimpleLift n G K` lifts matching `(E.boundaryCharPolyLaw y).traceOf` on `G` are
`GL_n(K)`-conjugate, share the boundary characteristic polynomial `(E.boundaryCharPolyLaw y)` on
all of `G`, and satisfy conjugate-self-dual trace reciprocity. -/
theorem semisimple_polarized_lift_uniqueness_of_trace_eq
    {n : ℕ} {ι G R K : Type*} {S : ι → Type*}
    [Group G] [CommRing R] [Field K] [CharZero K] [∀ z, CommRing (S z)]
    (E : UnitaryEigenvarietyFamily n ι G R S) (y : R →+* K)
    (L₁ L₂ : SplitSemisimpleLift n G K)
    (htr₁ : ∀ g : G, Matrix.trace (L₁.toGLRep g : Matrix (Fin n) (Fin n) K) =
      (E.boundaryCharPolyLaw y).traceOf g)
    (htr₂ : ∀ g : G, Matrix.trace (L₂.toGLRep g : Matrix (Fin n) (Fin n) K) =
      (E.boundaryCharPolyLaw y).traceOf g) :
    IsGLConjugate L₁.toGLRep L₂.toGLRep ∧
      (∀ g : G, Matrix.charpoly (L₁.toGLRep g : Matrix (Fin n) (Fin n) K) =
        (E.boundaryCharPolyLaw y).charPoly g) ∧
      (∀ g : G, Matrix.charpoly (L₂.toGLRep g : Matrix (Fin n) (Fin n) K) =
        (E.boundaryCharPolyLaw y).charPoly g) ∧
      (∀ g : G, Matrix.trace (L₁.toGLRep (E.involution.conj g) : Matrix (Fin n) (Fin n) K) =
        (E.boundaryMultiplier y g : K) *
          Matrix.trace (((L₁.toGLRep g)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) :
            Matrix (Fin n) (Fin n) K)) := by
  have hconj : IsGLConjugate L₁.toGLRep L₂.toGLRep :=
    (SplitSemisimpleLift.conjugate_iff_trace_eq L₁ L₂).mpr fun g ↦ (htr₁ g).trans (htr₂ g).symm
  refine ⟨hconj, splitLift_charpoly_eq_boundaryCharPoly E y L₁ htr₁,
    splitLift_charpoly_eq_boundaryCharPoly E y L₂ htr₂, fun g ↦ ?_⟩
  rw [← map_inv, htr₁ (E.involution.conj g), htr₁ g⁻¹]
  exact (boundary_point_polarized_determinant_specialization E y).2.2.2.2.1 g

/-- **Main Theorem 3 (`chenevier_harris_semisimple_polarized_lift_uniqueness`)**: over a
characteristic-zero Hausdorff topological field `K`, given an eigenvariety boundary specialization
`y : R →+* K` and a `ChebotarevDenseSet G`, any two continuous `SplitSemisimpleLift n G K` lifts
matching `(E.boundaryCharPolyLaw y).traceOf` on `C.frobeniusSet` are `GL_n(K)`-conjugate, have
identical character multisets, share the exact Satake characteristic polynomial
`(E.boundaryCharPolyLaw y).charPoly g` for every `g : G`, and satisfy conjugate-self-dual
polarized trace reciprocity on all of `G`. -/
theorem chenevier_harris_semisimple_polarized_lift_uniqueness
    {n : ℕ} {ι G R K : Type*} {S : ι → Type*}
    [Group G] [TopologicalSpace G] [CommRing R]
    [Field K] [CharZero K] [TopologicalSpace K] [T2Space K] [∀ z, CommRing (S z)]
    (E : UnitaryEigenvarietyFamily n ι G R S) (y : R →+* K)
    (C : ChebotarevDenseSet G) (L₁ L₂ : SplitSemisimpleLift n G K)
    (hcont_bdry : Continuous (fun g : G ↦ (E.boundaryCharPolyLaw y).traceOf g))
    (hcont₁ : Continuous (fun g : G ↦ Matrix.trace (L₁.toGLRep g : Matrix (Fin n) (Fin n) K)))
    (hcont₂ : Continuous (fun g : G ↦ Matrix.trace (L₂.toGLRep g : Matrix (Fin n) (Fin n) K)))
    (hfrob₁ : ∀ γ ∈ C.frobeniusSet,
      Matrix.trace (L₁.toGLRep γ : Matrix (Fin n) (Fin n) K) =
        (E.boundaryCharPolyLaw y).traceOf γ)
    (hfrob₂ : ∀ γ ∈ C.frobeniusSet,
      Matrix.trace (L₂.toGLRep γ : Matrix (Fin n) (Fin n) K) =
        (E.boundaryCharPolyLaw y).traceOf γ) :
    IsGLConjugate L₁.toGLRep L₂.toGLRep ∧
      Multiset.map L₁.chars Finset.univ.val = Multiset.map L₂.chars Finset.univ.val ∧
      (∀ g : G, Matrix.charpoly (L₁.toGLRep g : Matrix (Fin n) (Fin n) K) =
        (E.boundaryCharPolyLaw y).charPoly g) ∧
      (∀ g : G, Matrix.charpoly (L₂.toGLRep g : Matrix (Fin n) (Fin n) K) =
        (E.boundaryCharPolyLaw y).charPoly g) ∧
      (∀ g : G, Matrix.trace (L₁.toGLRep (E.involution.conj g) : Matrix (Fin n) (Fin n) K) =
        (E.boundaryMultiplier y g : K) *
          Matrix.trace (((L₁.toGLRep g)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) :
            Matrix (Fin n) (Fin n) K)) := by
  have htr₁ : ∀ g : G, Matrix.trace (L₁.toGLRep g : Matrix (Fin n) (Fin n) K) =
      (E.boundaryCharPolyLaw y).traceOf g :=
    C.continuous_trace_eq_apply_of_eq_on_frobenius hcont₁ hcont_bdry hfrob₁
  have htr₂ : ∀ g : G, Matrix.trace (L₂.toGLRep g : Matrix (Fin n) (Fin n) K) =
      (E.boundaryCharPolyLaw y).traceOf g :=
    C.continuous_trace_eq_apply_of_eq_on_frobenius hcont₂ hcont_bdry hfrob₂
  rcases semisimple_polarized_lift_uniqueness_of_trace_eq E y L₁ L₂ htr₁ htr₂ with
    ⟨hconj, hcp₁, hcp₂, hpol⟩
  exact ⟨hconj, (SplitSemisimpleLift.multiset_eq_iff_isGLConjugate L₁ L₂).mpr hconj,
    hcp₁, hcp₂, hpol⟩

/-- **Non-Abelian Rank-Two Symplectic Boundary Lift (`rankTwo_irreducible_symplectic_lift`)**:
every scalar-commutant irreducible two-dimensional representation `R₂ : IrreducibleTwoRep G K`
induces a symplectic (`sign = -1`) `PolarizedMatrixRep 2 G K`, a compatible
`TaylorWilesTrace.QuadraticPseudorep G K` and `ChenevierCharPoly.CharPolyPreLaw 2 G K`, is never
`GL_2(K)`-conjugate to any abelian `SplitSemisimpleLift 2 G K`, and satisfies Burnside-Schur
scalar intertwiner uniqueness. -/
theorem rankTwo_irreducible_symplectic_lift
    {G K : Type*} [Group G] [Field K] (R₂ : IrreducibleTwoRep G K) :
    let A := IrreducibleTwoRep.toSymplecticGaloisAttachment R₂
    let Q := ofMatrixTwoRep ((Units.coeHom (Matrix (Fin 2) (Fin 2) K)).comp R₂.rep)
    A.polarizedRep.sign = -1 ∧
      (∀ g : G, Q.trace g = A.detLaw.traceOf g ∧ Q.twoQuadDet g = 2 * A.detLaw.detOf g) ∧
      (∀ g : G, A.detLaw.traceOf g =
        Matrix.det (R₂.rep g : Matrix (Fin 2) (Fin 2) K) * A.detLaw.traceOf g⁻¹) ∧
      (∀ L : SplitSemisimpleLift 2 G K, ¬ IsGLConjugate R₂.rep L.toGLRep) ∧
      (∀ {ρ₂ : G →* (Matrix (Fin 2) (Fin 2) K)ˣ} (P : (Matrix (Fin 2) (Fin 2) K)ˣ),
        (∀ g : G, P * R₂.rep g * P⁻¹ = ρ₂ g) →
        ∀ T : Matrix (Fin 2) (Fin 2) K,
          (∀ g : G, T * (R₂.rep g : Matrix (Fin 2) (Fin 2) K) =
            (ρ₂ g : Matrix (Fin 2) (Fin 2) K) * T) →
          ∃! c : K, T = c • (P : Matrix (Fin 2) (Fin 2) K)) := by
  dsimp only
  let ρm : G →* Matrix (Fin 2) (Fin 2) K :=
    (Units.coeHom (Matrix (Fin 2) (Fin 2) K)).comp R₂.rep
  refine ⟨rfl, fun g ↦ ?_, fun g ↦ ?_, R₂.not_isGLConjugate_splitSemisimpleLift,
    fun P hP T hT ↦ R₂.intertwiner_eq_smul_of_conj P hP T hT⟩
  · refine ⟨(traceOf_ofMatrixRep ρm g).symm, ?_⟩
    change (ofMatrixTwoRep ρm).twoQuadDet g = 2 * (ofMatrixRep ρm).detOf g
    rw [twoQuadDet_ofMatrixTwoRep ρm g, detOf_ofMatrixRep ρm g]
  · have hrec := (IrreducibleTwoRep.toSymplecticGaloisAttachment R₂).traceOf_conj_reciprocity g
    exact hrec

end PolarizedBoundaryAttachments

/-! ### 4. Regular Algebraic Conjugate Self-Dual Cohomological Weight Interpolation -/

section WeightSpaceInterpolation

/-- An algebraic one-parameter definite unitary eigenvariety curve of formal degree `d` over
`Polynomial K` (`[IsDomain K] [CharZero K]`), whose classical Zariski-separating locus is the
dominant integer weight ray `{k : ℤ // threshold ≤ k}` (`dominantUnivariateLocus threshold K`). -/
structure DominantEigenvarietyCurve (d : ℕ) (G K : Type*)
    [Group G] [CommRing K] [IsDomain K] [CharZero K] where
  /-- Dominance threshold `k₀ : ℤ` bounding classical cohomological weights `k ≥ k₀`. -/
  threshold : ℤ
  /-- Underlying definite unitary eigenvariety family over `Polynomial K`. -/
  family : UnitaryEigenvarietyFamily d {k : ℤ // threshold ≤ k} G (Polynomial K) (fun _ ↦ K)
  /-- Identification of `family.locus` with `ZariskiDenseLocus.dominantUnivariateLocus`. -/
  locus_eq : family.locus = dominantUnivariateLocus threshold K

namespace DominantEigenvarietyCurve

variable {d : ℕ} {G K : Type*} [Group G] [CommRing K] [IsDomain K] [CharZero K]

/-- Specialization of a `DominantEigenvarietyCurve` at any weight `w : K` (classical or
non-classical boundary) via `Polynomial.evalRingHom w : Polynomial K →+* K`. -/
noncomputable def evalCharPolyLaw (C : DominantEigenvarietyCurve d G K) (w : K) :
    CharPolyPreLaw d G K :=
  C.family.boundaryCharPolyLaw (Polynomial.evalRingHom w)

@[scoped simp]
theorem evalCharPolyLaw_charPoly (C : DominantEigenvarietyCurve d G K) (w : K) (g : G) :
    (C.evalCharPolyLaw w).charPoly g = (C.family.polyMap g).map (Polynomial.evalRingHom w) := rfl

/-- Polarized trace specialization of `C` at any weight `w : K`. -/
noncomputable def evalPolarizedTrace (C : DominantEigenvarietyCurve d G K) (w : K) :
    PolarizedTraceFunction G K :=
  C.family.boundaryPolarizedTrace (Polynomial.evalRingHom w)

/-- Specialized polarization multiplier `G →* Kˣ` of `C` at any weight `w : K`. -/
noncomputable def evalMultiplier (C : DominantEigenvarietyCurve d G K) (w : K) : G →* Kˣ :=
  C.family.boundaryMultiplier (Polynomial.evalRingHom w)

/-- For every weight `w : K` (including non-classical boundary weights outside `{k ≥ threshold}`),
`C.evalCharPolyLaw w` and `C.evalPolarizedTrace w` satisfy cyclic invariance, determinant
multiplicativity, Newton power-trace compatibility, and conjugate-self-dual trace reciprocity. -/
theorem boundary_weight_specialization (C : DominantEigenvarietyCurve d G K) (w : K) :
    (C.evalCharPolyLaw w).charPoly 1 = (X - 1) ^ d ∧
      (∀ g h : G, (C.evalCharPolyLaw w).charPoly (g * h) =
        (C.evalCharPolyLaw w).charPoly (h * g)) ∧
      (∀ g h : G, (C.evalCharPolyLaw w).detOf (g * h) =
        (C.evalCharPolyLaw w).detOf g * (C.evalCharPolyLaw w).detOf h) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ d → ∀ g : G,
        (C.evalCharPolyLaw w).powerTrace k g = (C.evalCharPolyLaw w).traceOf (g ^ k)) ∧
      (∀ g : G, (C.evalCharPolyLaw w).traceOf (C.family.involution.conj g) =
        (C.evalMultiplier w g : K) * (C.evalCharPolyLaw w).traceOf g⁻¹) := by
  have hbd := boundary_point_polarized_determinant_specialization
    C.family (Polynomial.evalRingHom w)
  exact ⟨hbd.1, hbd.2.1, hbd.2.2.1,
    fun _ hk1 hkd g ↦ C.family.boundary_powerTrace_eq_traceOf_pow (Polynomial.evalRingHom w)
      hk1 hkd g,
    hbd.2.2.2.2.1⟩

end DominantEigenvarietyCurve

/-- Explicit unimodular `2 × 2` matrix unit `![![x, 1], ![-1, 0]]` over any commutative ring `R`,
whose trace equals `x` and whose determinant equals `1`. -/
def slopeMatrixUnit {R : Type*} [CommRing R] (x : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := Matrix.of ![![x, 1], ![-1, 0]]
  inv := Matrix.of ![![0, -1], ![1, x]]
  val_inv := matFinTwo_mul_eq_one (by ring) (by ring) (by ring) (by ring)
  inv_val := matFinTwo_mul_eq_one (by ring) (by ring) (by ring) (by ring)

/-- Weight-parameterized group representation `Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) R)ˣ`
sending the canonical generator `Multiplicative.ofAdd 1` to `slopeMatrixUnit x`. -/
def slopeGroupRep {R : Type*} [CommRing R] (x : R) :
    Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) R)ˣ :=
  zpowersHom (Matrix (Fin 2) (Fin 2) R)ˣ (slopeMatrixUnit x)

/-- At `Multiplicative.ofAdd 1`, `slopeGroupRep x` has trace `x` and determinant `1`. -/
theorem trace_and_det_slopeGroupRep_gen {R : Type*} [CommRing R] (x : R) :
    Matrix.trace (slopeGroupRep x (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) R) = x ∧
      Matrix.det (slopeGroupRep x (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) R) = 1 := by
  have hgen : slopeGroupRep x (Multiplicative.ofAdd 1) = slopeMatrixUnit x := by
    unfold slopeGroupRep
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  rw [hgen]
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_fin_two]
    simp [slopeMatrixUnit]
  · rw [Matrix.det_fin_two]
    simp only [slopeMatrixUnit, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Entrywise specialization of `slopeGroupRep x` along `φ : R →+* L` equals
`slopeGroupRep (φ x)`. -/
theorem mapMatrix_slopeGroupRep {R L : Type*} [CommRing R] [CommRing L]
    (φ : R →+* L) (x : R) (g : Multiplicative ℤ) :
    φ.mapMatrix (slopeGroupRep x g : Matrix (Fin 2) (Fin 2) R) =
      (slopeGroupRep (φ x) g : Matrix (Fin 2) (Fin 2) L) := by
  have hunit : Units.map φ.mapMatrix.toMonoidHom (slopeMatrixUnit x) =
      slopeMatrixUnit (φ x) := by
    apply Units.ext
    ext i j
    fin_cases i
    · fin_cases j
      · simp [slopeMatrixUnit]
      · simp [slopeMatrixUnit]
    · fin_cases j
      · simp [slopeMatrixUnit]
      · simp [slopeMatrixUnit]
  have hzpow : Units.map φ.mapMatrix.toMonoidHom (slopeGroupRep x g) =
      slopeGroupRep (φ x) g := by
    unfold slopeGroupRep
    rw [zpowersHom_apply, zpowersHom_apply, map_zpow, hunit]
  exact congrArg Units.val hzpow

/-- Ground producer 1 for `DominantEigenvarietyCurve`: the genuinely weight-varying rank-2
symplectic eigenvariety curve over `Polynomial ℚ` sending `Multiplicative.ofAdd 1` to
`![![X, 1], ![-1, 0]]`, whose Hecke-Frobenius trace at classical weight `k ≥ k₀` equals `k`. -/
noncomputable def ellipticSlopeDominantCurve (k₀ : ℤ) :
    DominantEigenvarietyCurve 2 (Multiplicative ℤ) ℚ where
  threshold := k₀
  family := symplecticTwoEigenvarietyFamily
    (dominantUnivariateLocus k₀ ℚ) (slopeGroupRep (X : Polynomial ℚ))
  locus_eq := rfl

/-- Ground producer 2 for `DominantEigenvarietyCurve`: non-abelian dihedral rank-2 dominant
eigenvariety curve on `DihedralGroup 4` over `Polynomial ℚ`. -/
noncomputable def dihedralDominantCurve (k₀ : ℤ) :
    DominantEigenvarietyCurve 2 (DihedralGroup 4) ℚ where
  threshold := k₀
  family := symplecticTwoEigenvarietyFamily
    (dominantUnivariateLocus k₀ ℚ) (dihedralFourGL (Polynomial ℚ))
  locus_eq := rfl

/-- Ground producer 3 for `DominantEigenvarietyCurve`: odd-rank `2 * m + 1` dominant eigenvariety
curve on any group `G` over `Polynomial ℚ`. -/
noncomputable def oddTrivialDominantCurve (m : ℕ) (k₀ : ℤ) (G : Type*) [Group G] :
    DominantEigenvarietyCurve (2 * m + 1) G ℚ where
  threshold := k₀
  family := splitUnitaryEigenvarietyFamily
    (dominantUnivariateLocus k₀ ℚ) (idInvolution G) 1 (fun _ ↦ 1) 1 (fun _ _ ↦ by simp)
  locus_eq := rfl

/-- **Non-Classical Boundary Weight Specialization (`elliptic_slope_boundary_at_zero`)**: on
`ellipticSlopeDominantCurve 2` (classical locus `k ≥ 2`, where each `k` carries the elliptic
RACSDC weight `rankTwoEllipticWeight k.1 k.2`), specializing at the non-classical boundary weight
`w_bdry = 0` (`0 < 2`) yields a verified `CharPolyPreLaw 2` and symplectic
`PolarizedGaloisAttachment` with generator trace `0`, determinant `1`, and polarized trace
reciprocity on `Multiplicative ℤ`. -/
theorem elliptic_slope_boundary_at_zero :
    let C := ellipticSlopeDominantCurve 2
    let γ : Multiplicative ℤ := Multiplicative.ofAdd 1
    let P₀ : PolarizedGaloisAttachment 2 (Multiplicative ℤ) ℚ :=
      { detLaw := C.evalCharPolyLaw 0
        polarizedRep := symplecticRankTwo (slopeGroupRep (0 : ℚ))
        charpoly_eq := fun g ↦ by
          rw [C.evalCharPolyLaw_charPoly]
          change Matrix.charpoly (slopeGroupRep (0 : ℚ) g : Matrix (Fin 2) (Fin 2) ℚ) =
            (Matrix.charpoly (slopeGroupRep (X : Polynomial ℚ) g :
              Matrix (Fin 2) (Fin 2) (Polynomial ℚ))).map (Polynomial.evalRingHom 0)
          rw [← Matrix.charpoly_map]
          have hm := mapMatrix_slopeGroupRep (Polynomial.evalRingHom (0 : ℚ))
            (X : Polynomial ℚ) g
          have hx0 : Polynomial.evalRingHom (0 : ℚ) (X : Polynomial ℚ) = 0 := Polynomial.eval_X
          rw [hx0] at hm
          exact congrArg Matrix.charpoly hm.symm }
    ((0 : ℤ) < C.threshold) ∧
      C.family.globalCharPolyLaw.traceOf γ = (X : Polynomial ℚ) ∧
      (C.evalCharPolyLaw 0).traceOf γ = 0 ∧
      P₀.polarizedRep.sign = -1 ∧
      (∀ g : Multiplicative ℤ, (C.evalCharPolyLaw 0).detOf g = 1) ∧
      (∀ g : Multiplicative ℤ, (C.evalCharPolyLaw 0).traceOf g =
        (C.evalMultiplier 0 g : ℚ) * (C.evalCharPolyLaw 0).traceOf g⁻¹) := by
  dsimp only
  let C := ellipticSlopeDominantCurve 2
  let γ : Multiplicative ℤ := Multiplicative.ofAdd 1
  have htrX : C.family.globalCharPolyLaw.traceOf γ = (X : Polynomial ℚ) :=
    (symplecticTwoEigenvarietyFamily_traceOf_and_detOf (dominantUnivariateLocus 2 ℚ)
      (slopeGroupRep (X : Polynomial ℚ)) γ).1.trans (trace_and_det_slopeGroupRep_gen X).1
  have htr0 : (C.evalCharPolyLaw 0).traceOf γ = 0 := by
    rw [DominantEigenvarietyCurve.evalCharPolyLaw, UnitaryEigenvarietyFamily.boundaryCharPolyLaw,
      C.family.globalCharPolyLaw.mapRing_traceOf, htrX]
    exact Polynomial.eval_X
  have hdet1 : ∀ g : Multiplicative ℤ, (C.evalCharPolyLaw 0).detOf g = 1 := fun g ↦ by
    rw [DominantEigenvarietyCurve.evalCharPolyLaw, UnitaryEigenvarietyFamily.boundaryCharPolyLaw,
      C.family.globalCharPolyLaw.mapRing_detOf]
    have hgdet : C.family.globalCharPolyLaw.detOf g =
        Matrix.det (slopeGroupRep (X : Polynomial ℚ) g : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) :=
      (symplecticTwoEigenvarietyFamily_traceOf_and_detOf (dominantUnivariateLocus 2 ℚ)
        (slopeGroupRep (X : Polynomial ℚ)) g).2
    rw [hgdet, RingHom.map_det, mapMatrix_slopeGroupRep]
    unfold slopeGroupRep
    rw [zpowersHom_apply]
    let dHom := Matrix.detMonoidHom.comp (Units.coeHom (Matrix (Fin 2) (Fin 2) ℚ))
    change dHom (slopeMatrixUnit ((Polynomial.evalRingHom (0 : ℚ)) X) ^ Multiplicative.toAdd g) = 1
    rw [map_zpow]
    have hd0 : dHom (slopeMatrixUnit ((Polynomial.evalRingHom (0 : ℚ)) X)) = 1 := by
      change Matrix.det (slopeMatrixUnit ((Polynomial.evalRingHom (0 : ℚ)) X) :
        Matrix (Fin 2) (Fin 2) ℚ) = 1
      rw [Matrix.det_fin_two]
      simp [slopeMatrixUnit]
    rw [hd0, one_zpow]
  exact ⟨by decide, htrX, htr0, rfl, hdet1, (C.boundary_weight_specialization 0).2.2.2.2⟩

/-- `PolarizedWeights 2` attached to any regular dominant pair `k₀ ≤ w₂ < w₁`. -/
def regularPairPolarizedWeights {k₀ : ℤ} (w : {w : ℤ × ℤ // k₀ ≤ w.2 ∧ w.2 < w.1}) :
    PolarizedWeights 2 where
  weight := ![w.1.1, w.1.2]
  purity := w.1.1 + w.1.2
  strict_anti i j hij := by
    fin_cases i
    · fin_cases j
      · exact False.elim (lt_irrefl _ hij)
      · exact w.2.2
    · fin_cases j
      · exact False.elim (Nat.not_lt_zero _ hij)
      · exact False.elim (lt_irrefl _ hij)
  conj_sum i := by
    fin_cases i
    · rfl
    · exact add_comm w.1.2 w.1.1

/-- Two-variable eigenvariety family over `Polynomial (Polynomial ℚ)` on `w₁ > w₂ ≥ k₀`. -/
noncomputable def bivariateRegularEigenvariety (k₀ : ℤ) :
    UnitaryEigenvarietyFamily 2 {w : ℤ × ℤ // k₀ ≤ w.2 ∧ w.2 < w.1}
      (Multiplicative ℤ) (Polynomial (Polynomial ℚ)) (fun _ ↦ ℚ) :=
  symplecticTwoEigenvarietyFamily (regularDominantPairLocus k₀ ℚ)
    (slopeGroupRep ((X : Polynomial (Polynomial ℚ)) - C (X : Polynomial ℚ)))

/-- Diagonal boundary specialization `(0, 0)` of `bivariateRegularEigenvariety 2`. -/
theorem bivariate_singular_diagonal_boundary_specialization :
    let E := bivariateRegularEigenvariety 2
    let y := bivariateEvalRingHom (0 : ℚ) (0 : ℚ)
    (E.boundaryCharPolyLaw y).charPoly 1 = (X - 1) ^ 2 ∧
      (∀ g h : Multiplicative ℤ, (E.boundaryCharPolyLaw y).detOf (g * h) =
        (E.boundaryCharPolyLaw y).detOf g * (E.boundaryCharPolyLaw y).detOf h) ∧
      (∀ g : Multiplicative ℤ, (E.boundaryCharPolyLaw y).traceOf g =
        (E.boundaryMultiplier y g : ℚ) * (E.boundaryCharPolyLaw y).traceOf g⁻¹) := by
  dsimp only
  have hbd := boundary_point_polarized_determinant_specialization
    (bivariateRegularEigenvariety 2) (bivariateEvalRingHom (0 : ℚ) (0 : ℚ))
  exact ⟨hbd.1, hbd.2.2.1, hbd.2.2.2.2.1⟩

/-- Every regular polarized weight sequence has injective `ρ`-shifted Hodge-Tate weights. -/
theorem htWeight_injective {n : ℕ} (W : PolarizedWeights n) :
    Function.Injective W.htWeight := W.htWeight_strictAnti.injective

/-- Symmetric pairwise gap `≥ 2` between distinct `ρ`-shifted Hodge-Tate weights. -/
theorem two_le_natAbs_htWeight_sub {n : ℕ} (W : PolarizedWeights n)
    {i j : Fin n} (hij : i ≠ j) : 2 ≤ (W.htWeight i - W.htWeight j).natAbs := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hgap := W.htWeight_gap_ge_two hlt
    omega
  · exact False.elim (hij rfl)
  · have hgap := W.htWeight_gap_ge_two hgt
    omega

/-- Twice the sum of all `n` `ρ`-shifted Hodge-Tate weights equals `n * (purity + n - 1)`. -/
theorem two_mul_sum_htWeight {n : ℕ} (W : PolarizedWeights n) :
    2 * (∑ i : Fin n, W.htWeight i) = (n : ℤ) * (W.purity + ((n : ℤ) - 1)) := by
  have hrev_sum : (∑ i : Fin n, W.htWeight (Fin.rev i)) = ∑ i : Fin n, W.htWeight i :=
    Equiv.sum_comp Fin.revPerm W.htWeight
  have hpair : (∑ i : Fin n, W.htWeight i) + (∑ i : Fin n, W.htWeight (Fin.rev i)) =
      ∑ _i : Fin n, (W.purity + ((n : ℤ) - 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ W.htWeight_conj_sum i
  rw [hrev_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← two_mul] at hpair
  exact hpair

@[scoped simp]
theorem htWeight_tateTwist {n : ℕ} (W : PolarizedWeights n) (t : ℤ) (i : Fin n) :
    (W.tateTwist t).htWeight i = W.htWeight i + t := by
  change (W.tateTwist t).weight i + ((n : ℤ) - 1 - (i.val : ℤ)) =
    (W.weight i + ((n : ℤ) - 1 - (i.val : ℤ))) + t
  rw [W.tateTwist_weight]
  ring

/-- **RACSDC Hodge-Tate Reversal and Twist Reciprocity (`racsdc_hodge_tate_reciprocity`)**:
opposite `ρ`-shifted Hodge-Tate weights sum to `purity + n - 1`, reflection recovers
`htWeight (Fin.rev i)`, and Tate twisting shifts opposite sums by `2 * t`. -/
theorem racsdc_hodge_tate_reciprocity {n : ℕ} (W : PolarizedWeights n) :
    (∀ i : Fin n, W.htWeight i + W.htWeight (Fin.rev i) = W.purity + ((n : ℤ) - 1)) ∧
      (∀ i : Fin n, W.htWeight (Fin.rev i) = W.purity + ((n : ℤ) - 1) - W.htWeight i) ∧
      2 * (∑ i : Fin n, W.htWeight i) = (n : ℤ) * (W.purity + ((n : ℤ) - 1)) ∧
      (∀ (t : ℤ) (i : Fin n),
        (W.tateTwist t).htWeight i + (W.tateTwist t).htWeight (Fin.rev i) =
          W.purity + 2 * t + ((n : ℤ) - 1)) := by
  refine ⟨W.htWeight_conj_sum, fun i ↦ eq_sub_of_add_eq' (W.htWeight_conj_sum i),
    two_mul_sum_htWeight W, fun t i ↦ ?_⟩
  rw [htWeight_tateTwist, htWeight_tateTwist]
  linear_combination W.htWeight_conj_sum i

/-- **RACSDC Weight Separation and Reciprocity (`racsdc_weight_separation_and_reciprocity`)**:
every regular algebraic conjugate self-dual weight sequence `W : PolarizedWeights n` has strictly
decreasing, injective `ρ`-shifted Hodge-Tate weights separated pairwise by at least `2`, total
doubled sum `n * (purity + n - 1)`, and opposite-index reciprocity `purity + n - 1`. -/
theorem racsdc_weight_separation_and_reciprocity {n : ℕ} (W : PolarizedWeights n) :
    StrictAnti W.htWeight ∧
      Function.Injective W.htWeight ∧
      (∀ {i j : Fin n}, i < j → W.htWeight j + 2 ≤ W.htWeight i) ∧
      2 * (∑ i : Fin n, W.htWeight i) = (n : ℤ) * (W.purity + ((n : ℤ) - 1)) ∧
      (∀ i : Fin n, W.htWeight i + W.htWeight (Fin.rev i) = W.purity + ((n : ℤ) - 1)) :=
  ⟨W.htWeight_strictAnti, htWeight_injective W, fun hij ↦ W.htWeight_gap_ge_two hij,
    two_mul_sum_htWeight W, W.htWeight_conj_sum⟩

end WeightSpaceInterpolation

/-! ### 5. Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- Deformed degree-2 polynomial family over `Polynomial ℚ` vanishing against the trivial split law
on any finite classical weight set `Z : Finset ℤ` yet breaking both determinant multiplicativity and
conjugate-self-dual polarization at every boundary weight `y ∉ Z`. -/
noncomputable def finiteLocusDeformedPoly (Z : Finset ℤ) (g : Multiplicative ℤ) :
    Polynomial (Polynomial ℚ) :=
  let m : ℚ := ((Multiplicative.toAdd g : ℤ) : ℚ)
  X ^ 2 - C (2 + C m * vanishingPoly Z) * X + C (deformedDetFake Z g)

/-- **Sharpness Counterexample 1 (`finite_classical_weights_fail_boundary_lift`)**: replacing the
infinite dominant classical weight cone `k ≥ k₀` with any finite set `Z : Finset ℤ` allows the
monic degree-2 polynomial family `finiteLocusDeformedPoly Z` to match a genuine `CharPolyPreLaw 2`
and `PolarizedTraceFunction` at every `z ∈ Z`, while at every boundary integer weight `y ∉ Z` its
specialization fails both determinant multiplicativity and `(idInvolution, 1)` trace polarization
and admits no `CharPolyPreLaw 2` structure. -/
theorem finite_classical_weights_fail_boundary_lift (Z : Finset ℤ) {y : ℤ} (hy : y ∉ Z) :
    let Dz : CharPolyPreLaw 2 (Multiplicative ℤ) ℚ :=
      ofSplitChars (fun _ : Fin 2 ↦ (1 : Multiplicative ℤ →* ℚ))
    let specAt (w : ℤ) (g : Multiplicative ℤ) : Polynomial ℚ :=
      (finiteLocusDeformedPoly Z g).map (Polynomial.evalRingHom (w : ℚ))
    let γ : Multiplicative ℤ := Multiplicative.ofAdd 1
    (∀ z ∈ Z, ∀ g : Multiplicative ℤ, specAt z g = Dz.charPoly g) ∧
      (specAt y (γ * γ)).coeff 0 ≠ (specAt y γ).coeff 0 * (specAt y γ).coeff 0 ∧
      (-(specAt y γ).coeff 1) ≠ -(specAt y γ⁻¹).coeff 1 ∧
      ¬ ∃ D : CharPolyPreLaw 2 (Multiplicative ℤ) ℚ,
        ∀ g : Multiplicative ℤ, D.charPoly g = specAt y g := by
  dsimp only
  let Dz : CharPolyPreLaw 2 (Multiplicative ℤ) ℚ :=
    ofSplitChars (fun _ : Fin 2 ↦ (1 : Multiplicative ℤ →* ℚ))
  let specAt (w : ℤ) (g : Multiplicative ℤ) : Polynomial ℚ :=
    (finiteLocusDeformedPoly Z g).map (Polynomial.evalRingHom (w : ℚ))
  let γ : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hspec (w : ℤ) (g : Multiplicative ℤ) :
      specAt w g = X ^ 2 - C (2 + ((Multiplicative.toAdd g : ℤ) : ℚ) *
          (vanishingPoly Z).eval (w : ℚ)) * X + C ((deformedDetFake Z g).eval (w : ℚ)) := by
    simp only [specAt, finiteLocusDeformedPoly, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    change X ^ 2 - C ((2 + C ((Multiplicative.toAdd g : ℤ) : ℚ) * vanishingPoly Z).eval (w : ℚ)) *
        X + C ((deformedDetFake Z g).eval (w : ℚ)) = _
    rw [Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_mul, Polynomial.eval_C]
  have hc0 (w : ℤ) (g : Multiplicative ℤ) :
      (specAt w g).coeff 0 = (deformedDetFake Z g).eval (w : ℚ) := by
    rw [hspec]
    simp
  have hc1 (w : ℤ) (g : Multiplicative ℤ) :
      -(specAt w g).coeff 1 =
        2 + ((Multiplicative.toAdd g : ℤ) : ℚ) * (vanishingPoly Z).eval (w : ℚ) := by
    rw [hspec]
    simp
  refine ⟨fun z hz g ↦ ?_, ?_, ?_, ?_⟩
  · change specAt z g = Dz.charPoly g
    rw [hspec z g, vanishingPoly_eval_eq_zero_of_mem hz, deformedDetFake_eval_mem_eq_one hz g,
      mul_zero, add_zero]
    change X ^ 2 - C (2 : ℚ) * X + C (1 : ℚ) =
      (ofSplitChars (fun _ : Fin 2 ↦ (1 : Multiplicative ℤ →* ℚ))).charPoly g
    rw [ofSplitChars_charPoly, Fin.prod_univ_two]
    simp only [MonoidHom.one_apply, map_one, map_ofNat]
    ring
  · change (specAt y (γ * γ)).coeff 0 ≠ (specAt y γ).coeff 0 * (specAt y γ).coeff 0
    rw [hc0, hc0, ← ofAdd_add]
    exact deformedDetFake_not_mul_at_outside hy
  · change -(specAt y γ).coeff 1 ≠ -(specAt y γ⁻¹).coeff 1
    rw [hc1, hc1]
    have hne : (vanishingPoly Z).eval (y : ℚ) ≠ 0 := vanishingPoly_eval_ne_zero_of_notMem hy
    have hinv : Multiplicative.toAdd γ⁻¹ = -1 := rfl
    rw [toAdd_ofAdd, hinv, Int.cast_one, Int.cast_neg, Int.cast_one]
    intro heq
    exact hne (by linarith)
  · rintro ⟨D, hD⟩
    have hdet := D.det_coeff_mul γ γ
    rw [neg_one_sq, one_mul, one_mul] at hdet
    have h1 : (D.charPoly (γ * γ)).coeff 0 = (deformedDetFake Z (γ * γ)).eval (y : ℚ) := by
      rw [hD]
      exact hc0 y (γ * γ)
    have h2 : (D.charPoly γ).coeff 0 = (deformedDetFake Z γ).eval (y : ℚ) := by
      rw [hD]
      exact hc0 y γ
    rw [h1, h2, ← ofAdd_add] at hdet
    exact deformedDetFake_not_mul_at_outside hy hdet

/-- Unipotent dominant eigenvariety curve over `Polynomial ℚ` with constant trace `2`. -/
noncomputable def unipotentBoundaryDominantCurve (k₀ : ℤ) :
    DominantEigenvarietyCurve 2 (Multiplicative ℤ) ℚ where
  threshold := k₀
  family := symplecticTwoEigenvarietyFamily
    (dominantUnivariateLocus k₀ ℚ) (polarizedUpperShearHom (Polynomial ℚ))
  locus_eq := rfl

/-- **Sharpness Counterexample 2 (`unsemisimplified_boundary_lift_nonunique`)**: at the boundary
specialization `w_bdry = 0 < 2` of `unipotentBoundaryDominantCurve 2` (where `traceOf ≡ 2` and
`charPoly ≡ (X - 1)^2`), dropping semisimplification allows two symplectic `PolarizedMatrixRep 2`
lifts—the trivial split lift and `unipotentShearRep`—to match all boundary traces and
characteristic polynomials everywhere on `Multiplicative ℤ` without being `GL_2(ℚ)`-conjugate. -/
theorem unsemisimplified_boundary_lift_nonunique :
    let C := unipotentBoundaryDominantCurve 2
    let ρ₁ := (trivialSplitLift 2 (Multiplicative ℤ) ℚ).toGLRep
    let ρ₂ := unipotentShearRep
    (∀ g : Multiplicative ℤ, (C.evalCharPolyLaw 0).traceOf g = 2) ∧
      (∀ g : Multiplicative ℤ,
        Matrix.trace (ρ₁ g : Matrix (Fin 2) (Fin 2) ℚ) = (C.evalCharPolyLaw 0).traceOf g ∧
          Matrix.trace (ρ₂ g : Matrix (Fin 2) (Fin 2) ℚ) = (C.evalCharPolyLaw 0).traceOf g) ∧
      (symplecticRankTwo ρ₁).sign = -1 ∧
      (symplecticRankTwo ρ₂).sign = -1 ∧
      ¬ IsGLConjugate ρ₁ ρ₂ ∧
      (∀ L : SplitSemisimpleLift 2 (Multiplicative ℤ) ℚ, ¬ IsGLConjugate ρ₂ L.toGLRep) := by
  dsimp only
  let C := unipotentBoundaryDominantCurve 2
  have htr2 : ∀ g : Multiplicative ℤ, (C.evalCharPolyLaw 0).traceOf g = 2 := by
    intro g
    have hglob : C.family.globalCharPolyLaw.traceOf g = 2 := by
      have hg := (symplecticTwoEigenvarietyFamily_traceOf_and_detOf
        (dominantUnivariateLocus 2 ℚ) (polarizedUpperShearHom (Polynomial ℚ)) g).1
      change (symplecticTwoEigenvarietyFamily (dominantUnivariateLocus 2 ℚ)
        (polarizedUpperShearHom (Polynomial ℚ))).globalCharPolyLaw.traceOf g = 2
      rw [hg, Matrix.trace_fin_two]
      change (1 : Polynomial ℚ) + 1 = 2
      norm_num
    rw [DominantEigenvarietyCurve.evalCharPolyLaw, UnitaryEigenvarietyFamily.boundaryCharPolyLaw,
      C.family.globalCharPolyLaw.mapRing_traceOf, hglob, map_ofNat]
  refine ⟨htr2, fun g ↦ ?_, rfl, rfl,
    unipotent_shear_same_trace_not_conjugate.2.2,
    unipotentShearRep_not_isGLConjugate_splitSemisimpleLift⟩
  rw [htr2 g, trace_trivialSplitLift, trace_unipotentShearRep]
  norm_num

/-- **Sharpness Counterexample 3 (`odd_rank_symplectic_obstruction_on_eigenvariety`)**: in any odd
degree `n = 2 * m + 1` over `ℚ`, no boundary specialization `y : R →+* ℚ` of any
`UnitaryEigenvarietyFamily (2 * m + 1) ι G R S` admits a symplectic (`sign = -1`)
`PolarizedMatrixRep` or `PolarizedGaloisAttachment`, even though `oddTrivialDominantCurve m 2 G`
does admit an orthogonal (`sign = 1`) `PolarizedGaloisAttachment` at `w_bdry = 0 < 2`. -/
theorem odd_rank_symplectic_obstruction_on_eigenvariety
    (m : ℕ) {ι G R : Type*} {S : ι → Type*}
    [Group G] [CommRing R] [∀ z, CommRing (S z)]
    (E : UnitaryEigenvarietyFamily (2 * m + 1) ι G R S) (y : R →+* ℚ) :
    (¬ ∃ P : PolarizedMatrixRep (2 * m + 1) G ℚ, P.sign = -1) ∧
      (¬ ∃ A : PolarizedGaloisAttachment (2 * m + 1) G ℚ,
        A.detLaw = E.boundaryCharPolyLaw y ∧ A.polarizedRep.sign = -1) ∧
      ∃ A₀ : PolarizedGaloisAttachment (2 * m + 1) G ℚ,
        A₀.detLaw = (oddTrivialDominantCurve m 2 G).evalCharPolyLaw 0 ∧
          A₀.polarizedRep.sign = 1 := by
  have hno : ¬ ∃ P : PolarizedMatrixRep (2 * m + 1) G ℚ, P.sign = -1 :=
    no_symplectic_polarizedMatrixRep_of_odd ⟨m, rfl⟩ G ℚ
  refine ⟨hno, fun ⟨A, _, hs⟩ ↦ hno ⟨A.polarizedRep, hs⟩,
    ⟨(trivialPolarizedSplitAttachment (2 * m + 1) G ℚ).toPolarizedGaloisAttachment, ?_, rfl⟩⟩
  apply CharPolyPreLaw.ext
  intro g
  change (∏ _i : Fin (2 * m + 1), (X - C (1 : ℚ))) =
    (∏ _i : Fin (2 * m + 1), (X - C (1 : Polynomial ℚ))).map (Polynomial.evalRingHom 0)
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun _ _ ↦ ?_
  simp

end SharpnessCounterexamples

/-- Concrete elliptic-slope dominant eigenvariety curve over `ℚ` with threshold `k₀ = 2`. -/
noncomputable def ratEllipticSlopeCurveTwo : DominantEigenvarietyCurve 2 (Multiplicative ℤ) ℚ :=
  ellipticSlopeDominantCurve 2

/-- Concrete non-abelian `DihedralGroup 4` dominant eigenvariety curve over `ℚ` at `k₀ = 2`. -/
noncomputable def ratDihedralCurveTwo : DominantEigenvarietyCurve 2 (DihedralGroup 4) ℚ :=
  dihedralDominantCurve 2

/-- Concrete bivariate regular cone unitary eigenvariety family over `ℚ` at `k₀ = 2`. -/
noncomputable def ratBivariateConeFamily :
    UnitaryEigenvarietyFamily 2 {w : ℤ × ℤ // (2 : ℤ) ≤ w.2 ∧ w.2 < w.1}
      (Multiplicative ℤ) (Polynomial (Polynomial ℚ)) (fun _ ↦ ℚ) :=
  bivariateRegularEigenvariety 2

/-- Underlying univariate `UnitaryEigenvarietyFamily` of `ratEllipticSlopeCurveTwo`. -/
noncomputable def ratEllipticSlopeFamily :
    UnitaryEigenvarietyFamily 2 {k : ℤ // ratEllipticSlopeCurveTwo.threshold ≤ k}
      (Multiplicative ℤ) (Polynomial ℚ) (fun _ ↦ ℚ) :=
  ratEllipticSlopeCurveTwo.family

/-- Concrete swap-place rank-two split attachment on `Multiplicative ℤ × Multiplicative ℤ`. -/
def ratSwapDoublingSplitAttachment :
    PolarizedSplitAttachment 2 (Multiplicative ℤ × Multiplicative ℤ) ℚ :=
  swapPlaceSplitAttachment doublingChar

/-- Concrete symplectic Galois attachment of `DihedralGroup 4` over `ℚ`. -/
noncomputable def ratDihedralSymplecticAttachment :
    PolarizedGaloisAttachment 2 (DihedralGroup 4) ℚ :=
  dihedralSymplecticGaloisAttachment ℚ

end GaloisRepresentations.PolarizedEigenvarietyLift
