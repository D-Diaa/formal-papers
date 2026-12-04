module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CurvePicardCone.PicardSlope
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CurvePicardCone.TautologicalKhosla
public import PaperLib.RingTheory.GradedResolution.PropertyNp

/-!
# Odd-Genus Koszul Divisors and the Hirschowitz--Ramanan Identity

Foundations for Koszul non-MRC loci, Green--Lazarsfeld property $N_p$ failure loci, the
Hirschowitz--Ramanan odd-genus Koszul divisor class on
$\mathrm{Pic}(\overline{\mathcal{M}}_{2k - 1})_{\mathbb{Q}}$, and salient convex-cone
effective-difference rigidity:

1. **Koszul & Property $N_p$ Failure Loci** (`koszulDivisorLocus`, `propertyNpFailureLocus`):
   the non-MRC locus $\{x \in M \mid \neg\,\mathrm{SatisfiesMRC}(B(x))\}$ and property-$N_p$
   failure locus $\{x \in M \mid \neg\,\mathrm{HasPropertyNp}_p(B(x))\}$ of a bigraded Betti family
   `B : M → Series`, monotonicity in `p`, odd-genus Gorenstein two-strand identifications with the
   middle Betti nonvanishing loci $\beta_{k - 1, k} \ne 0$ and $\beta_{k - 2, k} \ne 0$, and the
   $k$-gonal middle lower-bound consequence
   $k - 1 \le \beta_{k - 1, k} \implies \beta_{k - 2, k} = \beta_{k - 1, k} \ge k - 1$,
   $\neg\,\mathrm{SatisfiesMRC}$, and $\neg\,N_{k - 2}$.
2. **Hirschowitz--Ramanan Koszul Divisor Class** (`hirschowitzRamananKoszulClass`):
   $(k - 1)\,\mathrm{BN}_{2k - 1} \in \mathrm{Pic}(\overline{\mathcal{M}}_{2k - 1})_{\mathbb{Q}}$
   built on `harrisMumfordBrillNoetherClass k`, with Hodge and boundary coefficient formulas,
   positive boundary, nonvanishing, and exact Harris--Morrison slope
   `brillNoetherSlope (2 * k - 1)` for all $k \ge 2$ (sharp at $k = 1$, where the class vanishes).
3. **Salient-Cone Effective-Difference Rigidity**:
   using Mathlib's `ConvexCone.Salient`, any decomposition $Z = m D + E_{\mathrm{res}} = c D$ with
   $D, E_{\mathrm{res}} \in \mathrm{eff}$, $D \ne 0$, and $c \le m$ forces $m = c$ and
   $E_{\mathrm{res}} = 0$. Specializing to `hirschowitzRamananKoszulClass k` yields vanishing of the
   residual effective divisor and exact multiplicity $m = k - 1$.

## Main declarations

* `PaperLib.AlgebraicGeometry.koszulDivisorLocus`,
  `PaperLib.AlgebraicGeometry.propertyNpFailureLocus`,
  `PaperLib.AlgebraicGeometry.propertyNpFailureLocus_mono`,
  `PaperLib.AlgebraicGeometry.koszulDivisorLocus_subset_propertyNpFailureLocus_of_two_strand`,
  `PaperLib.AlgebraicGeometry.koszulDivisorLocus_eq_propertyNpFailureLocus_of_two_strand`,
  `PaperLib.AlgebraicGeometry.koszulDivisorLocus_eq_propertyNpFailureLocus_of_euler_pos`,
  `PaperLib.AlgebraicGeometry.propertyNpFailureLocus_eq_middle_ne_zero_of_two_strand`,
  `PaperLib.AlgebraicGeometry.koszulDivisorLocus_eq_middle_ne_zero_of_two_strand`,
  `PaperLib.AlgebraicGeometry.koszulDivisorLocus_eq_dual_middle_ne_zero_of_two_strand`,
  `PaperLib.AlgebraicGeometry.gorenstein_middle_lower_bound_refutes_mrc_and_propertyNp`,
  `PaperLib.AlgebraicGeometry.mem_koszulDivisorLocus_of_middle_lower_bound`
* `PaperLib.AlgebraicGeometry.hirschowitzRamananKoszulClass`,
  `PaperLib.AlgebraicGeometry.lambdaCoeff_hirschowitzRamananKoszulClass`,
  `PaperLib.AlgebraicGeometry.boundaryNegCoeff_hirschowitzRamananKoszulClass`,
  `PaperLib.AlgebraicGeometry.partialRestrict_hirschowitzRamananKoszulClass`,
  `PaperLib.AlgebraicGeometry.hasPositiveBoundary_harrisMumfordBrillNoetherClass_of_two_le`,
  `PaperLib.AlgebraicGeometry.harrisMumfordBrillNoetherClass_ne_zero`,
  `PaperLib.AlgebraicGeometry.hirschowitzRamananKoszulClass_boundary_le`,
  `PaperLib.AlgebraicGeometry.hasPositiveBoundary_hirschowitzRamananKoszulClass`,
  `PaperLib.AlgebraicGeometry.hirschowitzRamananKoszulClass_ne_zero`,
  `PaperLib.AlgebraicGeometry.curveDivisorSlope_hirschowitzRamananKoszulClass`,
  `PaperLib.AlgebraicGeometry.hirschowitzRamananKoszulClass_one`
* `PaperLib.AlgebraicGeometry.le_of_salient_decomp`,
  `PaperLib.AlgebraicGeometry.eq_and_eq_zero_of_salient_decomp`,
  `PaperLib.AlgebraicGeometry.hirschowitzRamanan_residual_eq_zero_and_mult_eq`,
  `PaperLib.AlgebraicGeometry.hirschowitzRamanan_residual_eq_zero_and_nat_mult_eq`,
  `PaperLib.AlgebraicGeometry.hirschowitzRamanan_diff_eq_zero_and_mult_eq`

## References

* A. Hirschowitz and S. Ramanan, *New evidence for Green's conjecture on syzygies of canonical
  curves*, Ann. Sci. École Norm. Sup. (4) **31** (1998), no. 2, 145--152,
  DOI `10.1016/s0012-9593(98)80013-x`.
* G. Farkas, *Koszul divisors on moduli spaces of curves*, Amer. J. Math. **131** (2009), no. 3,
  819--867, DOI `10.1353/ajm.0.0053`.
* J. Harris and D. Mumford, *On the Kodaira dimension of the moduli space of curves*, Invent.
  Math. **67** (1982), no. 1, 23--86, DOI `10.1007/bf01393371`.
* M. L. Green, *Koszul cohomology and the geometry of projective varieties*, J. Differential Geom.
  **19** (1984), no. 1, 125--171, DOI `10.4310/jdg/1214438426`.
* M. Green and R. Lazarsfeld, *On the projective normality of complete linear series on an
  algebraic curve*, Invent. Math. **83** (1986), no. 1, 73--90, DOI `10.1007/bf01388754`.
-/

public section

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry
open TauCeti.Bigraded

/-! ### 1. Koszul non-MRC loci, property $N_p$ failure loci, and odd-genus middle Betti duality -/

section KoszulDivisorLocus

variable {M : Type*}

/-- The **Koszul divisor locus** of a bigraded Betti family `B : M → Series` is the set of
parameter points whose Betti series fails the Minimal Resolution Conjecture (`SatisfiesMRC`). -/
@[expose] def koszulDivisorLocus (B : M → Series) : Set M :=
  { x | ¬ SatisfiesMRC (B x) }

/-- Definitional unfolding of `koszulDivisorLocus`. -/
lemma koszulDivisorLocus_def (B : M → Series) :
    koszulDivisorLocus B = { x | ¬ SatisfiesMRC (B x) } := rfl

/-- A point `x` lies in `koszulDivisorLocus B` iff `B x` fails `SatisfiesMRC`. -/
@[simp, grind =] lemma mem_koszulDivisorLocus_iff {B : M → Series} {x : M} :
    x ∈ koszulDivisorLocus B ↔ ¬ SatisfiesMRC (B x) := Iff.rfl

/-- The complement of `koszulDivisorLocus B` is nonempty iff some point satisfies `SatisfiesMRC`. -/
@[grind =] lemma compl_koszulDivisorLocus_nonempty_iff (B : M → Series) :
    (koszulDivisorLocus B)ᶜ.Nonempty ↔ ∃ x : M, SatisfiesMRC (B x) := by
  simp only [Set.Nonempty, Set.mem_compl_iff, mem_koszulDivisorLocus_iff, not_not]

/-- Pullback functoriality of `koszulDivisorLocus` along a map `f : N → M`. -/
@[simp, grind =] lemma koszulDivisorLocus_comp {N : Type*} (B : M → Series) (f : N → M) :
    koszulDivisorLocus (B ∘ f) = f ⁻¹' koszulDivisorLocus B := rfl

/-- The **Green--Lazarsfeld property $N_p$ failure locus** of a bigraded Betti family
`B : M → Series` is the set of parameter points failing `HasPropertyNp p`. -/
@[expose] def propertyNpFailureLocus (p : ℕ) (B : M → Series) : Set M :=
  { x | ¬ HasPropertyNp p (B x) }

/-- Definitional unfolding of `propertyNpFailureLocus`. -/
lemma propertyNpFailureLocus_def (p : ℕ) (B : M → Series) :
    propertyNpFailureLocus p B = { x | ¬ HasPropertyNp p (B x) } := rfl

/-- A point `x` lies in `propertyNpFailureLocus p B` iff `B x` fails `HasPropertyNp p`. -/
@[simp, grind =] lemma mem_propertyNpFailureLocus_iff {p : ℕ} {B : M → Series} {x : M} :
    x ∈ propertyNpFailureLocus p B ↔ ¬ HasPropertyNp p (B x) := Iff.rfl

/-- Pullback functoriality of `propertyNpFailureLocus` along a map `f : N → M`. -/
@[simp, grind =] lemma propertyNpFailureLocus_comp {N : Type*} (p : ℕ) (B : M → Series)
    (f : N → M) : propertyNpFailureLocus p (B ∘ f) = f ⁻¹' propertyNpFailureLocus p B := rfl

/-- Property $N_p$ failure loci are monotone in `p`: `p ≤ q` implies
`propertyNpFailureLocus p B ⊆ propertyNpFailureLocus q B`. -/
theorem propertyNpFailureLocus_mono {p q : ℕ} (hpq : p ≤ q) (B : M → Series) :
    propertyNpFailureLocus p B ⊆ propertyNpFailureLocus q B :=
  fun _ hx hq ↦ hx (hq.mono hpq)

/-- In an odd-genus Gorenstein two-strand family (`c = 2 * k - 3`, `s = 2 * k`, `k ≥ 2`), failure
of MRC implies failure of property $N_{k - 2}$. -/
theorem koszulDivisorLocus_subset_propertyNpFailureLocus_of_two_strand
    {k : ℕ} (hk : 2 ≤ k) {B : M → Series}
    (hsym : ∀ x, IsGorensteinSymmetric (2 * k - 3) (2 * k) (B x))
    (hbound : ∀ x, ∀ m j : ℤ, m < 0 ∨ ((2 * k - 3 : ℕ) : ℤ) < m → (B x).coeff (m, j) = 0)
    (hzero : ∀ x, ∀ j : ℤ, (B x).coeff (0, j) ≠ 0 → j = 0)
    (hstrand : ∀ x, ∀ i : ℕ, 1 ≤ i → i ≤ 2 * k - 4 → ∀ r : ℤ,
      bettiTableEntry (B x) r i ≠ 0 → r = 1 ∨ r = 2) :
    koszulDivisorLocus B ⊆ propertyNpFailureLocus (k - 2) B :=
  fun x hx hnp ↦
    hx ((hsym x).satisfiesMRC_of_hasPropertyNp_of_two_strand hk (hbound x) (hzero x) (hstrand x)
      hnp)

/-- In an odd-genus Gorenstein two-strand family with non-canceling diagonal neighbors, the Koszul
non-MRC locus equals the property $N_{k - 2}$ failure locus. -/
theorem koszulDivisorLocus_eq_propertyNpFailureLocus_of_two_strand
    {k : ℕ} (hk : 2 ≤ k) {B : M → Series}
    (hsym : ∀ x, IsGorensteinSymmetric (2 * k - 3) (2 * k) (B x))
    (hbound : ∀ x, ∀ m j : ℤ, m < 0 ∨ ((2 * k - 3 : ℕ) : ℤ) < m → (B x).coeff (m, j) = 0)
    (hzero : ∀ x, ∀ j : ℤ, (B x).coeff (0, j) ≠ 0 → j = 0)
    (hstrand : ∀ x, ∀ i : ℕ, 1 ≤ i → i ≤ 2 * k - 4 → ∀ r : ℤ,
      bettiTableEntry (B x) r i ≠ 0 → r = 1 ∨ r = 2)
    (hdiag : ∀ x, ∀ i : ℕ, 1 ≤ i → i ≤ k - 3 →
      (B x).coeff ((i : ℤ), (i : ℤ) + 2) ≠ 0 →
      (B x).coeff (((i + 1 : ℕ) : ℤ), (i : ℤ) + 2) ≠ 0) :
    koszulDivisorLocus B = propertyNpFailureLocus (k - 2) B := by
  ext x
  simp only [mem_koszulDivisorLocus_iff, mem_propertyNpFailureLocus_iff]
  exact not_congr
    ((hsym x).hasPropertyNp_iff_satisfiesMRC_of_two_strand hk (hbound x) (hzero x) (hstrand x)
      (hdiag x)).symm

/-- Under the expected Koszul Euler sign condition in an odd-genus Gorenstein two-strand family,
the Koszul non-MRC locus equals the property $N_{k - 2}$ failure locus. -/
theorem koszulDivisorLocus_eq_propertyNpFailureLocus_of_euler_pos
    {k : ℕ} (hk : 2 ≤ k) {B : M → Series}
    (hsym : ∀ x, IsGorensteinSymmetric (2 * k - 3) (2 * k) (B x))
    (hbound : ∀ x, ∀ m j : ℤ, m < 0 ∨ ((2 * k - 3 : ℕ) : ℤ) < m → (B x).coeff (m, j) = 0)
    (hzero : ∀ x, ∀ j : ℤ, (B x).coeff (0, j) ≠ 0 → j = 0)
    (hstrand : ∀ x, ∀ i : ℕ, 1 ≤ i → i ≤ 2 * k - 4 → ∀ r : ℤ,
      bettiTableEntry (B x) r i ≠ 0 → r = 1 ∨ r = 2)
    (heuler : ∀ x, ∀ i : ℕ, 1 ≤ i → i ≤ k - 3 →
      0 < (-1 : ℤ) ^ (i + 1) * (euler (B x)).coeff ((i : ℤ) + 2)) :
    koszulDivisorLocus B = propertyNpFailureLocus (k - 2) B := by
  ext x
  simp only [mem_koszulDivisorLocus_iff, mem_propertyNpFailureLocus_iff]
  exact not_congr
    ((hsym x).hasPropertyNp_iff_satisfiesMRC_of_euler_pos hk (hbound x) (hzero x) (hstrand x)
      (heuler x)).symm

/-- Under odd-genus Gorenstein symmetry and upward persistence along the $r = 2$ strand, the
property $N_{k - 2}$ failure locus is cut out by nonvanishing of the single middle Betti number
$\beta_{k - 1, k}$. -/
theorem propertyNpFailureLocus_eq_middle_ne_zero_of_two_strand
    {k : ℕ} (hk : 2 ≤ k) {B : M → Series}
    (hsym : ∀ x, IsGorensteinSymmetric (2 * k - 3) (2 * k) (B x))
    (hzero : ∀ x, ∀ j : ℤ, (B x).coeff (0, j) ≠ 0 → j = 0)
    (hstrand : ∀ x, ∀ i : ℕ, 1 ≤ i → i ≤ k - 2 → ∀ r : ℤ,
      bettiTableEntry (B x) r i ≠ 0 → r = 1 ∨ r = 2)
    (hpersist : ∀ x, ∀ i : ℕ, 1 ≤ i → i ≤ k - 3 →
      (B x).coeff ((i : ℤ), (i : ℤ) + 2) ≠ 0 →
      (B x).coeff (((i + 1 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ) + 2) ≠ 0) :
    propertyNpFailureLocus (k - 2) B = { x | (B x).coeff ((k : ℤ) - 1, (k : ℤ)) ≠ 0 } := by
  ext x
  have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  simp only [mem_propertyNpFailureLocus_iff, Set.mem_ofPred_eq, ← hcast]
  exact not_congr
    ((hsym x).hasPropertyNp_iff_middle_eq_zero_of_two_strand hk (hzero x) (hstrand x) (hpersist x))

/-- In an odd-genus Gorenstein two-strand family with diagonal non-cancellation and upward
$r = 2$ persistence, the Koszul divisor locus is cut out by $\beta_{k - 1, k} \ne 0$. -/
theorem koszulDivisorLocus_eq_middle_ne_zero_of_two_strand
    {k : ℕ} (hk : 2 ≤ k) {B : M → Series}
    (hsym : ∀ x, IsGorensteinSymmetric (2 * k - 3) (2 * k) (B x))
    (hbound : ∀ x, ∀ m j : ℤ, m < 0 ∨ ((2 * k - 3 : ℕ) : ℤ) < m → (B x).coeff (m, j) = 0)
    (hzero : ∀ x, ∀ j : ℤ, (B x).coeff (0, j) ≠ 0 → j = 0)
    (hstrand : ∀ x, ∀ i : ℕ, 1 ≤ i → i ≤ 2 * k - 4 → ∀ r : ℤ,
      bettiTableEntry (B x) r i ≠ 0 → r = 1 ∨ r = 2)
    (hdiag : ∀ x, ∀ i : ℕ, 1 ≤ i → i ≤ k - 3 →
      (B x).coeff ((i : ℤ), (i : ℤ) + 2) ≠ 0 →
      (B x).coeff (((i + 1 : ℕ) : ℤ), (i : ℤ) + 2) ≠ 0)
    (hpersist : ∀ x, ∀ i : ℕ, 1 ≤ i → i ≤ k - 3 →
      (B x).coeff ((i : ℤ), (i : ℤ) + 2) ≠ 0 →
      (B x).coeff (((i + 1 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ) + 2) ≠ 0) :
    koszulDivisorLocus B = { x | (B x).coeff ((k : ℤ) - 1, (k : ℤ)) ≠ 0 } := by
  rw [koszulDivisorLocus_eq_propertyNpFailureLocus_of_two_strand hk hsym hbound hzero hstrand hdiag,
    propertyNpFailureLocus_eq_middle_ne_zero_of_two_strand hk hsym hzero
      (fun x i hi1 hi2 ↦ hstrand x i hi1 (by omega)) hpersist]

/-- Dual middle-Betti characterization: under the same odd-genus Gorenstein two-strand hypotheses,
the Koszul divisor locus is equivalently cut out by $\beta_{k - 2, k} \ne 0$. -/
theorem koszulDivisorLocus_eq_dual_middle_ne_zero_of_two_strand
    {k : ℕ} (hk : 2 ≤ k) {B : M → Series}
    (hsym : ∀ x, IsGorensteinSymmetric (2 * k - 3) (2 * k) (B x))
    (hbound : ∀ x, ∀ m j : ℤ, m < 0 ∨ ((2 * k - 3 : ℕ) : ℤ) < m → (B x).coeff (m, j) = 0)
    (hzero : ∀ x, ∀ j : ℤ, (B x).coeff (0, j) ≠ 0 → j = 0)
    (hstrand : ∀ x, ∀ i : ℕ, 1 ≤ i → i ≤ 2 * k - 4 → ∀ r : ℤ,
      bettiTableEntry (B x) r i ≠ 0 → r = 1 ∨ r = 2)
    (hdiag : ∀ x, ∀ i : ℕ, 1 ≤ i → i ≤ k - 3 →
      (B x).coeff ((i : ℤ), (i : ℤ) + 2) ≠ 0 →
      (B x).coeff (((i + 1 : ℕ) : ℤ), (i : ℤ) + 2) ≠ 0)
    (hpersist : ∀ x, ∀ i : ℕ, 1 ≤ i → i ≤ k - 3 →
      (B x).coeff ((i : ℤ), (i : ℤ) + 2) ≠ 0 →
      (B x).coeff (((i + 1 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ) + 2) ≠ 0) :
    koszulDivisorLocus B = { x | (B x).coeff ((k : ℤ) - 2, (k : ℤ)) ≠ 0 } := by
  rw [koszulDivisorLocus_eq_middle_ne_zero_of_two_strand hk hsym hbound hzero hstrand hdiag
    hpersist]
  ext x
  have h1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have h2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  have hmid := (hsym x).coeff_middle_eq hk
  rw [h1, h2] at hmid
  simp [hmid]

/-- **Odd-genus $k$-gonal middle lower-bound theorem**: if `P : Series` is Gorenstein symmetric of
length `2 * k - 3` and socle shift `2 * k` (`2 ≤ k`) and satisfies `k - 1 ≤ P.coeff (k - 1, k)`,
then `P.coeff (k - 2, k) = P.coeff (k - 1, k)`, `k - 1 ≤ P.coeff (k - 2, k)`, `¬ SatisfiesMRC P`,
and `¬ HasPropertyNp (k - 2) P`. -/
theorem gorenstein_middle_lower_bound_refutes_mrc_and_propertyNp {k : ℕ} (hk : 2 ≤ k) {P : Series}
    (hsym : IsGorensteinSymmetric (2 * k - 3) (2 * k) P)
    (hge : k - 1 ≤ P.coeff ((k : ℤ) - 1, (k : ℤ))) :
    P.coeff ((k : ℤ) - 2, (k : ℤ)) = P.coeff ((k : ℤ) - 1, (k : ℤ)) ∧
      k - 1 ≤ P.coeff ((k : ℤ) - 2, (k : ℤ)) ∧
      ¬ SatisfiesMRC P ∧
      ¬ HasPropertyNp (k - 2) P := by
  have h1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have h2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  have hmid := hsym.coeff_middle_eq hk
  have hne : P.coeff (((k - 1 : ℕ) : ℤ), (k : ℤ)) ≠ 0 := by rw [h1]; omega
  refine ⟨?_, ?_, hsym.not_satisfiesMRC_of_middle_ne_zero hk hne,
    hsym.not_hasPropertyNp_of_middle_ne_zero hk hne⟩
  · rw [← h1, ← h2]; exact hmid.symm
  · rw [← h2, ← hmid, h1]; exact hge

/-- Pointwise membership in both `koszulDivisorLocus` and `propertyNpFailureLocus (k - 2)` from the
odd-genus $k$-gonal middle Betti lower bound `k - 1 ≤ (B x).coeff (k - 1, k)`. -/
theorem mem_koszulDivisorLocus_of_middle_lower_bound {k : ℕ} (hk : 2 ≤ k) {B : M → Series} {x : M}
    (hsym : IsGorensteinSymmetric (2 * k - 3) (2 * k) (B x))
    (hge : k - 1 ≤ (B x).coeff ((k : ℤ) - 1, (k : ℤ))) :
    x ∈ koszulDivisorLocus B ∧ x ∈ propertyNpFailureLocus (k - 2) B := by
  have h := gorenstein_middle_lower_bound_refutes_mrc_and_propertyNp hk hsym hge
  exact ⟨h.2.2.1, h.2.2.2⟩

end KoszulDivisorLocus

/-! ### 2. Hirschowitz--Ramanan Koszul divisor class on `CurveModuliPicQ (2 * k - 1)` -/

section HirschowitzRamananClass

/-- The **Hirschowitz--Ramanan Koszul divisor class**
$(k - 1)\,\mathrm{BN}_{2k - 1} \in \mathrm{Pic}(\overline{\mathcal{M}}_{2k - 1})_{\mathbb{Q}}$
for odd genus $g = 2k - 1$ ($k \ge 2$). -/
@[expose] def hirschowitzRamananKoszulClass (k : ℕ) : CurveModuliPicQ (2 * k - 1) :=
  ((k : ℚ) - 1) • harrisMumfordBrillNoetherClass k

/-- Definitional unfolding of `hirschowitzRamananKoszulClass`. -/
lemma hirschowitzRamananKoszulClass_def (k : ℕ) :
    hirschowitzRamananKoszulClass k = ((k : ℚ) - 1) • harrisMumfordBrillNoetherClass k := rfl

/-- Hodge-bundle $\lambda$ coefficient of `hirschowitzRamananKoszulClass k`. -/
@[simp, grind =] lemma lambdaCoeff_hirschowitzRamananKoszulClass (k : ℕ) :
    (hirschowitzRamananKoszulClass k).lambdaCoeff =
      ((k : ℚ) - 1) *
        (((2 * k - 4).factorial : ℚ) / ((k.factorial : ℚ) * ((k - 2).factorial : ℚ)) *
          (6 * ((k : ℚ) + 1))) := rfl

/-- Negative boundary coefficient of `hirschowitzRamananKoszulClass k` at index `i`. -/
@[simp, grind =] lemma boundaryNegCoeff_hirschowitzRamananKoszulClass (k : ℕ)
    (i : Fin ((2 * k - 1) / 2 + 1)) :
    (hirschowitzRamananKoszulClass k).boundaryNegCoeff i =
      ((k : ℚ) - 1) * (harrisMumfordBrillNoetherClass k).boundaryNegCoeff i := rfl

/-- Partial-moduli $(\lambda, \delta_0)$ restriction of `hirschowitzRamananKoszulClass k`. -/
@[grind =] lemma partialRestrict_hirschowitzRamananKoszulClass (k : ℕ) :
    partialRestrict (2 * k - 1) (hirschowitzRamananKoszulClass k) =
      ((k : ℚ) - 1) • partialRestrict (2 * k - 1) (harrisMumfordBrillNoetherClass k) := by
  rw [hirschowitzRamananKoszulClass_def, map_smul]

private lemma harrisMumford_prefactor_pos' (k : ℕ) :
    (0 : ℚ) < ((2 * k - 4).factorial : ℚ) / ((k.factorial : ℚ) * ((k - 2).factorial : ℚ)) := by
  have h1 : (0 : ℚ) < ((2 * k - 4).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0 : ℚ) < (k.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : (0 : ℚ) < ((k - 2).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

private lemma harrisMumfordBrillNoetherClass_boundary_le_of_two_le {k : ℕ} (hk : 2 ≤ k)
    (i : Fin ((2 * k - 1) / 2 + 1)) :
    (harrisMumfordBrillNoetherClass k).boundaryNegCoeff 0 ≤
      (harrisMumfordBrillNoetherClass k).boundaryNegCoeff i := by
  by_cases hi : i = 0
  · subst hi; exact le_rfl
  · rw [harrisMumfordBrillNoetherClass_boundaryNegCoeff_zero,
      harrisMumfordBrillNoetherClass_boundaryNegCoeff_of_ne_zero k hi]
    have hi1 : (1 : ℚ) ≤ (i.val : ℚ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
    have hi2 : (i.val : ℚ) ≤ (k : ℚ) - 1 := by
      have hle : (i.val : ℚ) ≤ ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (by have := i.isLt; omega)
      rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hle
    have hk2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_left (by nlinarith) (harrisMumford_prefactor_pos' k).le

/-- For every $k \ge 2$, the Harris--Mumford odd-genus Brill--Noether class has positive boundary
(extending `hasPositiveBoundary_harrisMumfordBrillNoetherClass` to the hyperelliptic genus-$3$
case $k = 2$). -/
theorem hasPositiveBoundary_harrisMumfordBrillNoetherClass_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    (harrisMumfordBrillNoetherClass k).HasPositiveBoundary :=
  CurveModuliPicQ.hasPositiveBoundary_of_zero_pos_of_le
    (by
      rw [harrisMumfordBrillNoetherClass_boundaryNegCoeff_zero]
      exact mul_pos (harrisMumford_prefactor_pos' k) (by exact_mod_cast (by omega : 0 < k)))
    (harrisMumfordBrillNoetherClass_boundary_le_of_two_le hk)

/-- For every $k \ge 2$, `harrisMumfordBrillNoetherClass k ≠ 0`. -/
theorem harrisMumfordBrillNoetherClass_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    harrisMumfordBrillNoetherClass k ≠ 0 := fun h0 ↦
  CurveModuliPicQ.not_hasPositiveBoundary_zero
    (h0 ▸ hasPositiveBoundary_harrisMumfordBrillNoetherClass_of_two_le hk)

/-- For every $k \ge 2$, the minimal boundary coefficient of `hirschowitzRamananKoszulClass k` is
attained at $\delta_0$. -/
theorem hirschowitzRamananKoszulClass_boundary_le {k : ℕ} (hk : 2 ≤ k)
    (i : Fin ((2 * k - 1) / 2 + 1)) :
    (hirschowitzRamananKoszulClass k).boundaryNegCoeff 0 ≤
      (hirschowitzRamananKoszulClass k).boundaryNegCoeff i := by
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  exact mul_le_mul_of_nonneg_left (harrisMumfordBrillNoetherClass_boundary_le_of_two_le hk i) hk1.le

/-- For every $k \ge 2$, `hirschowitzRamananKoszulClass k` has positive boundary. -/
theorem hasPositiveBoundary_hirschowitzRamananKoszulClass {k : ℕ} (hk : 2 ≤ k) :
    (hirschowitzRamananKoszulClass k).HasPositiveBoundary := by
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  exact (hasPositiveBoundary_harrisMumfordBrillNoetherClass_of_two_le hk).smul hk1

/-- For every $k \ge 2$, `hirschowitzRamananKoszulClass k` is nonzero. -/
theorem hirschowitzRamananKoszulClass_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    hirschowitzRamananKoszulClass k ≠ 0 := fun h0 ↦
  CurveModuliPicQ.not_hasPositiveBoundary_zero
    (h0 ▸ hasPositiveBoundary_hirschowitzRamananKoszulClass hk)

/-- For every $k \ge 2$, the Harris--Morrison slope of `hirschowitzRamananKoszulClass k` equals
`brillNoetherSlope (2 * k - 1) = 6 + 12 / (2k)`. -/
theorem curveDivisorSlope_hirschowitzRamananKoszulClass {k : ℕ} (hk : 2 ≤ k) :
    (hirschowitzRamananKoszulClass k).curveDivisorSlope = brillNoetherSlope (2 * k - 1) := by
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  rw [hirschowitzRamananKoszulClass_def, CurveModuliPicQ.curveDivisorSlope_smul hk1,
    CurveModuliPicQ.curveDivisorSlope_eq_div_zero_of_le
      (harrisMumfordBrillNoetherClass_boundary_le_of_two_le hk),
    harrisMumfordBrillNoetherClass_lambdaCoeff,
    harrisMumfordBrillNoetherClass_boundaryNegCoeff_zero,
    mul_div_mul_left _ _ (harrisMumford_prefactor_pos' k).ne', brillNoetherSlope_def]
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((2 * k - 1 : ℕ) : ℚ) + 1 = 2 * (k : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
  rw [hcast]; field_simp [hk_ne]; ring

/-- Sharpness at $k = 1$: `hirschowitzRamananKoszulClass 1 = 0` and fails `HasPositiveBoundary`. -/
theorem hirschowitzRamananKoszulClass_one :
    hirschowitzRamananKoszulClass 1 = 0 ∧
      ¬ (hirschowitzRamananKoszulClass 1).HasPositiveBoundary := by
  have h0 : hirschowitzRamananKoszulClass 1 = 0 := by
    rw [hirschowitzRamananKoszulClass_def]; norm_num
  exact ⟨h0, h0 ▸ CurveModuliPicQ.not_hasPositiveBoundary_zero⟩

end HirschowitzRamananClass

/-! ### 3. Salient-cone effective-difference rigidity -/

section SalientConeRigidity

/-- **Salient-cone multiplicity upper bound**: in any salient convex cone `eff : ConvexCone 𝕜 E`
over a linearly ordered field `𝕜`, if `D ∈ eff`, `D ≠ 0`, `E_res ∈ eff`, `Z = m • D + E_res`, and
`Z = c • D`, then `m ≤ c`. -/
theorem le_of_salient_decomp {𝕜 E : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E]
    {eff : ConvexCone 𝕜 E} (hsal : eff.Salient)
    {Z D E_res : E} {m c : 𝕜}
    (hD : D ∈ eff) (hD0 : D ≠ 0) (hE : E_res ∈ eff)
    (hdecomp : Z = m • D + E_res) (hclass : Z = c • D) :
    m ≤ c := by
  by_contra hlt
  have hpos : 0 < m - c := sub_pos.mpr (lt_of_not_ge hlt)
  have hmem : (m - c) • D ∈ eff := eff.smul_mem hpos hD
  have hne : (m - c) • D ≠ 0 := smul_ne_zero hpos.ne' hD0
  have hneg : -((m - c) • D) = E_res := by
    rw [← neg_smul, neg_sub, sub_smul]
    exact (eq_sub_of_add_eq' (hdecomp.symm.trans hclass)).symm
  exact hsal ((m - c) • D) hmem hne (hneg.symm ▸ hE)

/-- **Salient-cone decomposition rigidity theorem**: in any salient convex cone
`eff : ConvexCone 𝕜 E` over a linearly ordered field `𝕜`, if `D ∈ eff`, `D ≠ 0`, `E_res ∈ eff`,
`Z = m • D + E_res`, `Z = c • D`, and `c ≤ m`, then `m = c` and `E_res = 0`. -/
theorem eq_and_eq_zero_of_salient_decomp {𝕜 E : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E]
    {eff : ConvexCone 𝕜 E} (hsal : eff.Salient)
    {Z D E_res : E} {m c : 𝕜}
    (hD : D ∈ eff) (hD0 : D ≠ 0) (hE : E_res ∈ eff)
    (hdecomp : Z = m • D + E_res) (hclass : Z = c • D) (hcm : c ≤ m) :
    m = c ∧ E_res = 0 := by
  have hm : m = c := le_antisymm (le_of_salient_decomp hsal hD hD0 hE hdecomp hclass) hcm
  refine ⟨hm, ?_⟩
  have heq : c • D + E_res = c • D := by
    calc c • D + E_res = m • D + E_res := by rw [hm]
      _ = Z := hdecomp.symm
      _ = c • D := hclass
  simpa using heq

/-- **Hirschowitz--Ramanan effective-difference rigidity and multiplicity theorem**: in any salient
effective cone `eff : ConvexCone ℚ (CurveModuliPicQ (2 * k - 1))` ($k \ge 2$) containing
`harrisMumfordBrillNoetherClass k`, if a class `Z = hirschowitzRamananKoszulClass k` splits as
`Z = m • harrisMumfordBrillNoetherClass k + E_res` with `E_res ∈ eff` and `(k : ℚ) - 1 ≤ m`,
then the multiplicity is forced to equal `k - 1` and the residual effective divisor vanishes
(`E_res = 0`). -/
theorem hirschowitzRamanan_residual_eq_zero_and_mult_eq {k : ℕ} (hk : 2 ≤ k)
    {eff : ConvexCone ℚ (CurveModuliPicQ (2 * k - 1))} (hsal : eff.Salient)
    (hBN : harrisMumfordBrillNoetherClass k ∈ eff)
    {Z E_res : CurveModuliPicQ (2 * k - 1)} {m : ℚ}
    (hE : E_res ∈ eff)
    (hdecomp : Z = m • harrisMumfordBrillNoetherClass k + E_res)
    (hclass : Z = hirschowitzRamananKoszulClass k)
    (hm : (k : ℚ) - 1 ≤ m) :
    m = (k : ℚ) - 1 ∧ E_res = 0 :=
  eq_and_eq_zero_of_salient_decomp hsal hBN (harrisMumfordBrillNoetherClass_ne_zero hk) hE
    hdecomp hclass hm

/-- Natural-number multiplicity specialization of `hirschowitzRamanan_residual_eq_zero_and_mult_eq`
matching the integer lower bound `k - 1 ≤ m` (such as `k - 1 ≤ β_{k - 1, k}` on the $k$-gonal
locus). -/
theorem hirschowitzRamanan_residual_eq_zero_and_nat_mult_eq {k m : ℕ} (hk : 2 ≤ k)
    {eff : ConvexCone ℚ (CurveModuliPicQ (2 * k - 1))} (hsal : eff.Salient)
    (hBN : harrisMumfordBrillNoetherClass k ∈ eff)
    {Z E_res : CurveModuliPicQ (2 * k - 1)}
    (hE : E_res ∈ eff)
    (hdecomp : Z = (m : ℚ) • harrisMumfordBrillNoetherClass k + E_res)
    (hclass : Z = hirschowitzRamananKoszulClass k)
    (hm : k - 1 ≤ m) :
    m = k - 1 ∧ E_res = 0 := by
  have hmQ : (k : ℚ) - 1 ≤ (m : ℚ) := by
    have hle : ((k - 1 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hle
  obtain ⟨hm_eq, hE0⟩ :=
    hirschowitzRamanan_residual_eq_zero_and_mult_eq hk hsal hBN hE hdecomp hclass hmQ
  refine ⟨?_, hE0⟩
  have hcast : (m : ℚ) = ((k - 1 : ℕ) : ℚ) := by
    rw [hm_eq, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  exact Nat.cast_injective hcast

/-- Difference-form corollary: if `Z = hirschowitzRamananKoszulClass k` and
`Z - m • harrisMumfordBrillNoetherClass k ∈ eff` with `(k : ℚ) - 1 ≤ m`, then `m = k - 1` and
`Z - m • harrisMumfordBrillNoetherClass k = 0`. -/
theorem hirschowitzRamanan_diff_eq_zero_and_mult_eq {k : ℕ} (hk : 2 ≤ k)
    {eff : ConvexCone ℚ (CurveModuliPicQ (2 * k - 1))} (hsal : eff.Salient)
    (hBN : harrisMumfordBrillNoetherClass k ∈ eff)
    {Z : CurveModuliPicQ (2 * k - 1)} {m : ℚ}
    (hdiff : Z - m • harrisMumfordBrillNoetherClass k ∈ eff)
    (hclass : Z = hirschowitzRamananKoszulClass k)
    (hm : (k : ℚ) - 1 ≤ m) :
    m = (k : ℚ) - 1 ∧ Z - m • harrisMumfordBrillNoetherClass k = 0 :=
  hirschowitzRamanan_residual_eq_zero_and_mult_eq hk hsal hBN hdiff
    (eq_add_of_sub_eq' rfl) hclass hm

end SalientConeRigidity

end PaperLib.AlgebraicGeometry
