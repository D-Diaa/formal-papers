module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ModuliNumerics
public import PaperLib.Meta.Megatheorem
import PaperLib.AlgebraicGeometry.BrillNoetherModuli.BrillProof

/-!
# Brill–Noether–Petri Existence Theorem and General-Curve Embedding Megatheorem

This module establishes the Kempf–Kleiman–Laksov existence theorem (proved under standard Lean
axioms via `TauCeti.AlgebraicGeometry.RegularProperCurveCat.kempfKleimanLaksov_existence_proof`)
together with its consequences for Brill–Noether loci, gonality, and Gieseker–Petri curves over an
algebraically closed field $k$ of arbitrary characteristic; declares the published `megatheorem`
pillar `giesekerPetri_exists_generalCurve` together with its two `@[megatheorem_corollary]`
consequences for general curves and space-curve embeddings; and proves unmarked base-case witnesses
and hypothesis-sharpness counterexamples under standard Lean axioms:

1. **Kempf–Kleiman–Laksov existence** (`kempfKleimanLaksov_existence`, proved under standard Lean
   axioms via `TauCeti.AlgebraicGeometry.RegularProperCurveCat.kempfKleimanLaksov_existence_proof`):
   for every smooth proper curve $C$ over an algebraically closed field $k$ and every
   $r \in \mathbb{N}$, $d \in \mathbb{Z}$ with $\rho(g(C), r, d) \ge 0$, the Brill–Noether locus
   $W^r_d(C)$ is nonempty.
2. **Gieseker–Petri general curve and unobstructed projective embeddings**
   (`giesekerPetri_exists_generalCurve`, published `megatheorem`): in every genus $g \in \mathbb{N}$
   over an algebraically closed field $k$, there exists a Gieseker–Petri smooth proper curve $C$ of
   genus $g$ admitting unobstructed non-degenerate closed immersions
   $C \hookrightarrow \mathbb{P}^r_k$ of degree $d$ for all $r \ge 3$ with $\rho(g, r, d) \ge 0$.
3. **Consequences under standard Lean axioms and `@[megatheorem_corollary]` corollaries**:
   - Consequences (under standard Lean axioms) of `kempfKleimanLaksov_existence` and
     `IsGiesekerPetri`: minimal-degree non-emptiness, the universal Brill–Noether gonality upper
     bound $\gamma_k(C) \le \lfloor (g(C) + 3)/2 \rfloor$, exact Brill–Noether non-emptiness
     equivalences and exact general gonality equality $\gamma_k(C) = \lfloor (g(C) + 3)/2 \rfloor$
     on Gieseker–Petri curves, and Petri codimension and emptiness helpers.
   - `@[megatheorem_corollary]` consequences of `giesekerPetri_exists_generalCurve`: existence of
     general genus-$g$ curves satisfying the full Brill–Noether–Petri, gonality, and Petri
     codimension package (`exists_generalCurve_brillNoether_iff`), and existence of unobstructed
     general space curves with $3g + 12 \le 4d$, expected Hilbert dimension $4d$, and expected
     normal-bundle degree $4d + 2g - 2$
     (`exists_generalCurve_spaceEmbedding_of_three_mul_genus_add_twelve_le`).
4. **Unmarked base cases under standard Lean axioms and sharpness counterexamples**: unconditional
   Kempf–Kleiman–Laksov and Brill–Noether–Petri–gonality witnesses on $\mathbb{P}^1_k$ over any
   field $k$; the genus-$3$ hyperelliptic septic curve $y^2 = x^7 - 1$ (over any field of
   characteristic $\neq 2, 7$, including $\mathbb{Q}$ and $\overline{\mathbb{Q}}$) showing that
   generality cannot be dropped; and the pointless conic $x^2 + y^2 + 1 = 0$ over $\mathbb{Q}$
   showing that algebraic closure of $k$ cannot be dropped in either Kempf–Kleiman–Laksov existence
   or the gonality upper bound.

## Main results

In `PaperLib.AlgebraicGeometry.Moduli`:

* `kempfKleimanLaksov_existence`: Kempf–Kleiman–Laksov existence theorem, proved under standard
  Lean axioms via
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.kempfKleimanLaksov_existence_proof`.
* `giesekerPetri_exists_generalCurve`: Gieseker–Petri general-curve and unobstructed projective
  embedding `megatheorem` pillar.
* `IsGiesekerPetri.brillNoetherNumber_eq_petri_codim`,
  `IsGiesekerPetri.not_exists_inBrillNoetherLocus_of_neg`,
  `exists_inBrillNoetherLocus_of_minDegree_le`, `gonality_le_generalGonality`,
  `exists_inBrillNoetherLocus_iff_of_isGiesekerPetri`,
  `gonality_eq_generalGonality_of_isGiesekerPetri`: Gieseker–Petri helpers and Brill–Noether
  consequences proved under standard Lean axioms.
* `exists_generalCurve_brillNoether_iff`,
  `exists_generalCurve_spaceEmbedding_of_three_mul_genus_add_twelve_le`:
  `@[megatheorem_corollary]` consequences of `giesekerPetri_exists_generalCurve`.
* `projectiveLineCurve_kempfKleimanLaksov`,
  `projectiveLineCurve_brillNoether_iff_and_gonality`,
  `hyperellipticSeptic_brillNoether_counterexample`,
  `hyperellipticSeptic_brillNoether_counterexample_rat`,
  `hyperellipticSeptic_brillNoether_counterexample_algClosure_rat`,
  `pointlessConic_curve_counterexample`, `pointlessConic_gonality_ne_generalGonality`:
  unmarked base-case witnesses and hypothesis-sharpness counterexamples under standard Lean axioms.

## References

* G. R. Kempf, *Schubert methods with an application to algebraic curves*, Stichting Mathematisch
  Centrum, Amsterdam, Afd. Zuivere Wisk., Report ZW 6/71, 1971.
* S. L. Kleiman and D. Laksov, *On the existence of special divisors*, *Amer. J. Math.* **94**
  (1972), no. 2, 431–436, DOI `10.2307/2374630`.
* S. L. Kleiman and D. Laksov, *Another proof of the existence of special divisors*, *Acta Math.*
  **132** (1974), 163–176, DOI `10.1007/BF02392112`.
* P. Griffiths and J. Harris, *On the variety of special linear systems on a general algebraic
  curve*, *Duke Math. J.* **47** (1980), no. 1, 233–272, DOI `10.1215/S0012-7094-80-04717-1`.
* D. Gieseker, *Stable curves and special divisors: Petri's conjecture*, *Invent. Math.* **66**
  (1982), no. 2, 251–275, DOI `10.1007/BF01389394`.
* D. Eisenbud and J. Harris, *A simpler proof of the Gieseker–Petri theorem on special divisors*,
  *Invent. Math.* **74** (1983), no. 2, 269–280, DOI `10.1007/BF01394316`.
* E. Sernesi, *On the existence of certain families of curves*, *Invent. Math.* **75** (1984),
  no. 1, 25–57, DOI `10.1007/BF01403088`.
* E. Arbarello, M. Cornalba, P. A. Griffiths, and J. Harris, *Geometry of Algebraic Curves*,
  Vol. I, Grundlehren Math. Wiss. **267**, Springer-Verlag, New York, 1985,
  ISBN `978-1-4419-2825-2`, DOI `10.1007/978-1-4757-5323-3`.
* R. Lazarsfeld, *Brill–Noether–Petri without degenerations*, *J. Differential Geom.* **23**
  (1986), no. 3, 299–307, DOI `10.4310/jdg/1214440116`.
* E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves*, Vol. II,
  Grundlehren Math. Wiss. **268**, Springer, Heidelberg, 2011, ISBN `978-3-540-42688-2`,
  DOI `10.1007/978-3-540-69392-5`.
* B. Osserman, *A simple characteristic-free proof of the Brill–Noether theorem*, *Bull. Braz.
  Math. Soc. (N.S.)* **45** (2014), no. 4, 807–818.
* D. Jensen and S. Payne, *Tropical independence I: Shapes of divisors and a proof of the
  Brill–Noether theorem*, *Algebra Number Theory* **8** (2014), no. 9, 2043–2066.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.RegularProperCurveCat
open scoped PaperLib.AlgebraicGeometry.Curves

namespace PaperLib.AlgebraicGeometry.Moduli

/-! ### Section 1: Gieseker–Petri Helpers under Standard Lean Axioms -/

section StandardAxiomsHelpers

/-- On any Gieseker–Petri curve $C$ over $k$ with exact constant field $k$ and any Riemann–Roch
canonical divisor $K$, the Brill–Noether number of any divisor $D$ with $\ell(D) = r + 1$ equals
the codimension of the image of the Petri map $\mu_0(D, K)$ in $L(K)$. -/
theorem IsGiesekerPetri.brillNoetherNumber_eq_petri_codim {k : Type u} [Field k]
    {C : RegularProperCurveCat k} (hGP : C.IsGiesekerPetri)
    (hk : IsIntegrallyClosedIn k C.toScheme.functionField)
    {K : Divisor k C.toScheme.functionField} (hK : K.IsRiemannRochDivisor (C.toScheme.genus k))
    {D : Divisor k C.toScheme.functionField} {r : ℕ} (hD : Divisor.dim D = r + 1) :
    _root_.AlgebraicGeometry.brillNoetherNumber (C.toScheme.genus k) r (Divisor.degree D) =
      (C.toScheme.genus k : ℤ) - Module.finrank k (LinearMap.range (Divisor.petriMap D K)) := by
  have hg := PaperLib.AlgebraicGeometry.Curves.genus_toScheme_eq_genus_functionField C hk
  rw [hg]
  exact Divisor.brillNoetherNumber_eq_of_injective_petriMap
    (PaperLib.AlgebraicGeometry.Curves.isFunctionField C) hk hK hD (hGP K hK D)

/-- On any Gieseker–Petri curve $C$ over $k$ with exact constant field $k$, $W^r_d(C)$ is empty
whenever $\rho(g(C), r, d) < 0$. -/
theorem IsGiesekerPetri.not_exists_inBrillNoetherLocus_of_neg {k : Type u} [Field k]
    {C : RegularProperCurveCat k} (hGP : C.IsGiesekerPetri)
    (hk : IsIntegrallyClosedIn k C.toScheme.functionField) {r : ℕ} {d : ℤ}
    (hρ : _root_.AlgebraicGeometry.brillNoetherNumber (C.toScheme.genus k) r d < 0) :
    ¬ ∃ L : InvertibleSheaf C.toScheme, L.InBrillNoetherLocus k r d := by
  rintro ⟨L, hL⟩
  exact hρ.not_ge (hGP.brillNoetherNumber_nonneg_of_inBrillNoetherLocus hk hL)

end StandardAxiomsHelpers

/-! ### Section 2: Kempf–Kleiman–Laksov Existence and Gieseker–Petri Megatheorem -/

section Pillars

/-- **Kempf–Kleiman–Laksov Brill–Noether Existence Theorem** (G. R. Kempf, *Schubert methods with
an application to algebraic curves*, Math. Centrum Amsterdam Report ZW 6/71, 1971; S. L. Kleiman
and D. Laksov, *On the existence of special divisors*, *Amer. J. Math.* **94** (1972), no. 2,
431–436, DOI `10.2307/2374630`; S. L. Kleiman and D. Laksov, *Another proof of the existence of
special divisors*, *Acta Math.* **132** (1974), 163–176, DOI `10.1007/BF02392112`): for every
smooth proper curve $C$ over an algebraically closed field $k$ of arbitrary characteristic and all
$r \in \mathbb{N}$, $d \in \mathbb{Z}$ satisfying $\rho(g(C), r, d) \ge 0$, the Brill–Noether locus
$W^r_d(C)$ is nonempty. Proved under standard Lean axioms via
`TauCeti.AlgebraicGeometry.RegularProperCurveCat.kempfKleimanLaksov_existence_proof`. -/
theorem kempfKleimanLaksov_existence {k : Type u} [Field k] [IsAlgClosed k]
    (C : RegularProperCurveCat k) {r : ℕ} {d : ℤ}
    (hρ : 0 ≤ _root_.AlgebraicGeometry.brillNoetherNumber (C.toScheme.genus k) r d) :
    ∃ L : InvertibleSheaf C.toScheme, L.InBrillNoetherLocus k r d :=
  kempfKleimanLaksov_existence_proof C hρ

/-- **Gieseker–Petri General-Curve and Unobstructed Projective Embedding Theorem**
(P. Griffiths and J. Harris, *Duke Math. J.* **47** (1980), no. 1, 233–272,
DOI `10.1215/S0012-7094-80-04717-1`; D. Gieseker, *Invent. Math.* **66** (1982), no. 2, 251–275,
DOI `10.1007/BF01389394`; D. Eisenbud and J. Harris, *Invent. Math.* **74** (1983), no. 2, 269–280,
DOI `10.1007/BF01394316`; E. Sernesi, *Invent. Math.* **75** (1984), no. 1, 25–57,
DOI `10.1007/BF01403088`; R. Lazarsfeld, *J. Differential Geom.* **23** (1986), no. 3, 299–307,
DOI `10.4310/jdg/1214440116`; see also B. Osserman, *Bull. Braz. Math. Soc. (N.S.)* **45** (2014),
no. 4, 807–818 and D. Jensen and S. Payne, *Algebra Number Theory* **8** (2014), no. 9, 2043–2066
for characteristic-free Brill–Noether proofs): over any algebraically closed field $k$ of arbitrary
characteristic and in every genus $g \in \mathbb{N}$, there exists a smooth proper curve $C$ of
genus $g$ satisfying the Gieseker–Petri condition and admitting an unobstructed non-degenerate
closed immersion $i : C \hookrightarrow \mathbb{P}^r_k$ of degree $d$ for every $r \ge 3$ and
$d \in \mathbb{Z}$ with $\rho(g, r, d) \ge 0$. -/
megatheorem giesekerPetri_exists_generalCurve (k : Type u) [Field k] [IsAlgClosed k] (g : ℕ) :
    ∃ C : RegularProperCurveCat k,
      C.toScheme.genus k = g ∧
      C.IsGiesekerPetri ∧
      ∀ {r : ℕ} {d : ℤ}, 3 ≤ r →
        0 ≤ _root_.AlgebraicGeometry.brillNoetherNumber g r d →
        ∃ i : C.toScheme ⟶ projectiveSpace k r,
          IsNonDegenerateProjectiveEmbedding k r d i ∧
            IsUnobstructedInProjectiveSpace k r i

end Pillars

/-! ### Section 3: Standard-Axiom Consequences and `@[megatheorem_corollary]` Corollaries -/

section Corollaries

/-- On every smooth proper curve $C$ over an algebraically closed field $k$, $W^r_d(C)$ is nonempty
whenever $d \ge \mathrm{brillNoetherMinDegree}(r, g(C))$. -/
theorem exists_inBrillNoetherLocus_of_minDegree_le {k : Type u} [Field k] [IsAlgClosed k]
    (C : RegularProperCurveCat k) {r : ℕ} {d : ℤ}
    (hd : _root_.AlgebraicGeometry.brillNoetherMinDegree r (C.toScheme.genus k) ≤ d) :
    ∃ L : InvertibleSheaf C.toScheme, L.InBrillNoetherLocus k r d :=
  kempfKleimanLaksov_existence C
    ((nonneg_brillNoetherNumber_iff_minDegree_le (Nat.cast_nonneg r) _ _).mpr hd)

/-- **Universal Brill–Noether gonality upper bound**: every smooth proper curve $C$ over an
algebraically closed field $k$ satisfies $\gamma_k(C) \le \lfloor (g(C) + 3) / 2 \rfloor$. -/
theorem gonality_le_generalGonality {k : Type u} [Field k] [IsAlgClosed k]
    (C : RegularProperCurveCat k) :
    C.gonality ≤ (C.toScheme.genus k + 3) / 2 := by
  have hk : IsIntegrallyClosedIn k C.toScheme.functionField := isIntegrallyClosedIn_of_isAlgClosed
  set m : ℕ := (C.toScheme.genus k + 3) / 2
  have hm : 0 ≤ _root_.AlgebraicGeometry.brillNoetherNumber (C.toScheme.genus k) ((1 : ℕ) : ℤ)
      (m : ℤ) := by
    have h := (nonneg_brillNoetherNumber_one_iff_generalGonality_le (C.toScheme.genus k : ℤ)
      (m : ℤ)).mpr (by rw [generalGonality_def]; omega)
    simpa only [Nat.cast_one] using h
  obtain ⟨L, hL⟩ := kempfKleimanLaksov_existence C hm
  rw [(C.gonality_eq_sInf_inBrillNoetherLocus hk).2]
  exact Nat.sInf_le ⟨L, hL⟩

/-- **Brill–Noether exact non-emptiness criterion on Gieseker–Petri curves**: on any Gieseker–Petri
smooth proper curve $C$ over an algebraically closed field $k$,
$W^r_d(C) \neq \emptyset \iff \rho(g(C), r, d) \ge 0$. -/
theorem exists_inBrillNoetherLocus_iff_of_isGiesekerPetri {k : Type u} [Field k] [IsAlgClosed k]
    {C : RegularProperCurveCat k} (hGP : C.IsGiesekerPetri) {r : ℕ} {d : ℤ} :
    (∃ L : InvertibleSheaf C.toScheme, L.InBrillNoetherLocus k r d) ↔
      0 ≤ _root_.AlgebraicGeometry.brillNoetherNumber (C.toScheme.genus k) r d :=
  ⟨fun ⟨_, hL⟩ ↦ hGP.brillNoetherNumber_nonneg_of_inBrillNoetherLocus
      isIntegrallyClosedIn_of_isAlgClosed hL,
    kempfKleimanLaksov_existence C⟩

/-- **Exact gonality of Gieseker–Petri curves**: every Gieseker–Petri smooth proper curve $C$ over
an algebraically closed field $k$ satisfies
$\gamma_k(C) = \lfloor (g(C) + 3) / 2 \rfloor = \mathrm{generalGonality}(g(C))$. -/
theorem gonality_eq_generalGonality_of_isGiesekerPetri {k : Type u} [Field k] [IsAlgClosed k]
    {C : RegularProperCurveCat k} (hGP : C.IsGiesekerPetri) :
    C.gonality = (C.toScheme.genus k + 3) / 2 ∧
      (C.gonality : ℤ) = _root_.AlgebraicGeometry.generalGonality (C.toScheme.genus k) := by
  have hlow := hGP.generalGonality_le_gonality isIntegrallyClosedIn_of_isAlgClosed
  have hupp := gonality_le_generalGonality C
  rw [generalGonality_def] at hlow ⊢
  omega

/-- **General curve Brill–Noether–Petri, gonality, and Petri codimension package**: in every genus
$g \in \mathbb{N}$ over an algebraically closed field $k$, there exists a Gieseker–Petri smooth
proper curve $C$ of genus $g$ with gonality $\lfloor (g + 3) / 2 \rfloor$,
$W^r_d(C) \neq \emptyset \iff \rho(g, r, d) \ge 0$, and Petri image codimension
$\rho(g, r, \deg D) = g - \dim_k \mathrm{im}(\mu_0(D, K)) \ge 0$ for every canonical divisor $K$
and divisor $D$ with $\ell(D) = r + 1$. -/
@[megatheorem_corollary]
theorem exists_generalCurve_brillNoether_iff (k : Type u) [Field k] [IsAlgClosed k] (g : ℕ) :
    ∃ C : RegularProperCurveCat k,
      C.toScheme.genus k = g ∧
      C.IsGiesekerPetri ∧
      C.gonality = (g + 3) / 2 ∧
      (∀ (r : ℕ) (d : ℤ),
        (∃ L : InvertibleSheaf C.toScheme, L.InBrillNoetherLocus k r d) ↔
          0 ≤ _root_.AlgebraicGeometry.brillNoetherNumber g r d) ∧
      (∀ (K : Divisor k C.toScheme.functionField),
        K.IsRiemannRochDivisor g →
        ∀ (D : Divisor k C.toScheme.functionField) (r : ℕ),
          Divisor.dim D = r + 1 →
          _root_.AlgebraicGeometry.brillNoetherNumber g r (Divisor.degree D) =
            (g : ℤ) - Module.finrank k (LinearMap.range (Divisor.petriMap D K)) ∧
          0 ≤ _root_.AlgebraicGeometry.brillNoetherNumber g r (Divisor.degree D)) := by
  obtain ⟨C, hg, hGP, _⟩ := giesekerPetri_exists_generalCurve k g
  have hk : IsIntegrallyClosedIn k C.toScheme.functionField := isIntegrallyClosedIn_of_isAlgClosed
  have hgF : TauCeti.genus k C.toScheme.functionField = g :=
    (PaperLib.AlgebraicGeometry.Curves.genus_toScheme_eq_genus_functionField C hk).symm.trans hg
  refine ⟨C, hg, hGP, hg ▸ (gonality_eq_generalGonality_of_isGiesekerPetri hGP).1, fun r d ↦ ?_,
    fun K hK D r hD ↦ ?_⟩
  · rw [exists_inBrillNoetherLocus_iff_of_isGiesekerPetri hGP, hg]
  · have hK' : K.IsRiemannRochDivisor (C.toScheme.genus k) := hg.symm ▸ hK
    exact ⟨hg ▸ IsGiesekerPetri.brillNoetherNumber_eq_petri_codim hGP hk hK' hD,
      hgF ▸ Divisor.brillNoetherNumber_nonneg_of_injective_petriMap
        (PaperLib.AlgebraicGeometry.Curves.isFunctionField C) hk hK hD (hGP K hK' D)⟩

/-- **General unobstructed space-curve embeddings ($3g + 12 \le 4d$)**: whenever $3g + 12 \le 4d$
over an algebraically closed field $k$, there exist a genus-$g$ Gieseker–Petri smooth proper curve
$C$ and an unobstructed non-degenerate closed immersion $i : C \hookrightarrow \mathbb{P}^3_k$ of
degree $d$, with expected Hilbert-scheme dimension $4d$ and expected normal-bundle degree
$4d + 2g - 2$. -/
@[megatheorem_corollary]
theorem exists_generalCurve_spaceEmbedding_of_three_mul_genus_add_twelve_le (k : Type u) [Field k]
    [IsAlgClosed k] {g : ℕ} {d : ℤ} (h3 : 3 * (g : ℤ) + 12 ≤ 4 * d) :
    ∃ (C : RegularProperCurveCat k) (i : C.toScheme ⟶ projectiveSpace k 3),
      C.toScheme.genus k = g ∧
      C.IsGiesekerPetri ∧
      IsNonDegenerateProjectiveEmbedding k 3 d i ∧
      IsUnobstructedInProjectiveSpace k 3 i ∧
      _root_.AlgebraicGeometry.hilbertCurveExpectedDim (C.toScheme.genus k) 3 d = 4 * d ∧
      _root_.AlgebraicGeometry.normalBundleExpectedDeg (C.toScheme.genus k) 3 d =
        4 * d + 2 * (g : ℤ) - 2 := by
  obtain ⟨C, hg, hGP, hemb⟩ := giesekerPetri_exists_generalCurve k g
  have hρ : 0 ≤ _root_.AlgebraicGeometry.brillNoetherNumber g ((3 : ℕ) : ℤ) d := by
    have h := (nonneg_brillNoetherNumber_three_iff (g : ℤ) d).mpr h3
    simpa only [Nat.cast_ofNat] using h
  obtain ⟨i, hnd, hunob⟩ := hemb le_rfl hρ
  exact ⟨C, i, hg, hGP, hnd, hunob, hilbertCurveExpectedDim_three _ d,
    by rw [hg, normalBundleExpectedDeg_three]⟩

end Corollaries

/-! ### Section 4: Base-Case Witnesses and Sharpness Counterexamples under Standard Lean Axioms -/

section BaseCasesAndSharpness

/-- **Base case 1 (Kempf–Kleiman–Laksov on $\mathbb{P}^1_k$, under standard Lean axioms)**: over
*any* field $k$ (without assuming algebraic closure), whenever $\rho(0, r, d) \ge 0$, the twisting
invertible sheaf $\mathcal{O}_{\mathbb{P}^1_k}(d)$ witnesses
$W^r_d(\mathbb{P}^1_k) \neq \emptyset$. -/
theorem projectiveLineCurve_kempfKleimanLaksov (k : Type u) [Field k] {r : ℕ} {d : ℤ}
    (hρ : 0 ≤ _root_.AlgebraicGeometry.brillNoetherNumber
      ((PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.genus k) r d) :
    ∃ L : InvertibleSheaf (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme,
      L.InBrillNoetherLocus k r d := by
  rw [PaperLib.AlgebraicGeometry.Curves.genus_projectiveLineCurve, Nat.cast_zero,
    brillNoetherNumber_zero_genus] at hρ
  have hrd : (r : ℤ) ≤ d := by nlinarith
  let 𝒜 := SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
  let L : InvertibleSheaf (projectiveLine k) :=
    ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf 𝒜 d) inferInstance
  refine ⟨L, (InvertibleSheaf.inBrillNoetherLocus_iff k).mpr ⟨?_, ?_⟩⟩
  · exact projectiveLine.eulerDegree_twistingSheaf k d
  · change r + 1 ≤ Module.finrank k (Scheme.Modules.Cohomology (Proj.twistingSheaf 𝒜 d) 0)
    rw [projectiveLine.finrank_cohomology_zero_twistingSheaf k d]
    omega

/-- **Base case 2 (full Brill–Noether–Petri and gonality characterization on $\mathbb{P}^1_k$,
under standard Lean axioms)**: over *any* field $k$, the projective line $\mathbb{P}^1_k$ has
genus $0$, satisfies `IsGiesekerPetri`, has gonality $1 = \lfloor (0 + 3) / 2 \rfloor$, and
satisfies $W^r_d(\mathbb{P}^1_k) \neq \emptyset \iff \rho(0, r, d) \ge 0$ for all
$r \in \mathbb{N}$ and $d \in \mathbb{Z}$. -/
theorem projectiveLineCurve_brillNoether_iff_and_gonality (k : Type u) [Field k] :
    (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme.genus k = 0 ∧
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).IsGiesekerPetri ∧
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).gonality = (0 + 3) / 2 ∧
      ∀ (r : ℕ) (d : ℤ),
        (∃ L : InvertibleSheaf (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).toScheme,
          L.InBrillNoetherLocus k r d) ↔
          0 ≤ _root_.AlgebraicGeometry.brillNoetherNumber 0 r d := by
  refine ⟨PaperLib.AlgebraicGeometry.Curves.genus_projectiveLineCurve,
    projectiveLineCurve_isGiesekerPetri k,
    gonality_projectiveLineCurve k, fun r d ↦ ⟨fun ⟨_, hL⟩ ↦ ?_, fun hρ ↦ ?_⟩⟩
  · have h :=
      (projectiveLineCurve_isGiesekerPetri k).brillNoetherNumber_nonneg_of_inBrillNoetherLocus
        PaperLib.AlgebraicGeometry.Curves.isIntegrallyClosedIn_projectiveLineCurve hL
    rwa [PaperLib.AlgebraicGeometry.Curves.genus_projectiveLineCurve, Nat.cast_zero] at h
  · exact projectiveLineCurve_kempfKleimanLaksov k
      (by rwa [PaperLib.AlgebraicGeometry.Curves.genus_projectiveLineCurve, Nat.cast_zero])

/-- **Sharpness counterexample 1 (necessity of the Gieseker–Petri generality hypothesis, under
standard Lean axioms)**: over any field $k$ with $2 \neq 0$ and $7 \neq 0$, the genus-$3$
hyperelliptic septic curve $y^2 = x^7 - 1$ satisfies $\rho(3, 1, 2) = -1 < 0$ yet
$W^1_2(C) \neq \emptyset$, has gonality $2 < 3 = \lfloor (3 + 3) / 2 \rfloor$, and fails
`IsGiesekerPetri`. -/
theorem hyperellipticSeptic_brillNoether_counterexample {k : Type u} [Field k]
    (h2 : (2 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    ∃ C : RegularProperCurveCat k,
      C.toScheme.genus k = 3 ∧
      _root_.AlgebraicGeometry.brillNoetherNumber 3 1 2 = -1 ∧
      (∃ L : InvertibleSheaf C.toScheme, L.InBrillNoetherLocus k 1 2) ∧
      C.gonality = 2 ∧
      C.gonality < (C.toScheme.genus k + 3) / 2 ∧
      ¬ C.IsGiesekerPetri := by
  have _ : (hyperellipticSepticCurve k).IsCurveOver k :=
    twoChartModel.isCurveOver (hF := isFunctionField_hyperellipticSeptic k)
      (hx := hyperellipticSepticCoordX_ne_zero k) (transcendental_hyperellipticSepticCoordX k)
  let C : RegularProperCurveCat k := RegularProperCurveCat.of (hyperellipticSepticCurve k)
  have hodd : Odd (Polynomial.X ^ 7 - Polynomial.C 1 : Polynomial k).natDegree := by
    rw [Polynomial.natDegree_X_pow_sub_C]; decide
  have hkC : IsIntegrallyClosedIn k C.toScheme.functionField :=
    twoChartModel.isIntegrallyClosedIn_functionField (transcendental_hyperellipticSepticCoordX k)
      (isIntegrallyClosedIn_of_sq_eq_of_odd hodd
        (IntermediateField.adjoin_root_eq_top (septicCurvePoly k))
        (by
          have hroot := root_X_pow_sub_C_pow 2
            (algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ 7 - Polynomial.C 1))
          rw [← septicCurvePoly_def] at hroot
          simpa only [AdjoinRoot.algebraMap_eq] using hroot))
  obtain ⟨_, hdeg, hh0, hh1, _, _⟩ :=
    isCliffordContributing_hyperellipticSepticPencilSheaf k h2 h7
  have hgC : C.toScheme.genus k = 3 := by
    have hrr := InvertibleSheaf.h0_sub_h1_eq_eulerDegree_add_one_sub_genus hkC
      (hyperellipticSepticPencilSheaf k)
    rw [hdeg, hh0, hh1] at hrr; omega
  have hW12 : (hyperellipticSepticPencilSheaf k).InBrillNoetherLocus k 1 2 :=
    (InvertibleSheaf.inBrillNoetherLocus_iff k).mpr ⟨hdeg, by rw [← InvertibleSheaf.h0_def, hh0]⟩
  have hgon : C.gonality = 2 := by
    rw [C.gonality_eq_functionFieldGonality,
      TauCeti.functionFieldGonality_congr (PaperLib.AlgebraicGeometry.Curves.isFunctionField C)
        (isFunctionField_hyperellipticSeptic k)
        (twoChartModel.functionFieldEquiv (transcendental_hyperellipticSepticCoordX k))]
    exact functionFieldGonality_hyperellipticSeptic h2 h7
  exact ⟨C, hgC, by rw [brillNoetherNumber_one]; omega, ⟨hyperellipticSepticPencilSheaf k, hW12⟩,
    hgon, by rw [hgon, hgC]; decide, not_isGiesekerPetri_hyperellipticSeptic h2 h7⟩

/-- Concrete instantiation of `hyperellipticSeptic_brillNoether_counterexample` over $\mathbb{Q}$.
-/
theorem hyperellipticSeptic_brillNoether_counterexample_rat :
    ∃ C : RegularProperCurveCat ℚ,
      C.toScheme.genus ℚ = 3 ∧
      _root_.AlgebraicGeometry.brillNoetherNumber 3 1 2 = -1 ∧
      (∃ L : InvertibleSheaf C.toScheme, L.InBrillNoetherLocus ℚ 1 2) ∧
      C.gonality = 2 ∧
      C.gonality < (C.toScheme.genus ℚ + 3) / 2 ∧
      ¬ C.IsGiesekerPetri :=
  hyperellipticSeptic_brillNoether_counterexample (k := ℚ) (by norm_num) (by norm_num)

/-- Concrete instantiation of `hyperellipticSeptic_brillNoether_counterexample` over the
algebraically closed field $\overline{\mathbb{Q}}$ (`AlgebraicClosure ℚ`), demonstrating that the
generality hypothesis in Brill–Noether necessity and Gieseker–Petri cannot be dropped even over an
algebraically closed field of characteristic zero. -/
theorem hyperellipticSeptic_brillNoether_counterexample_algClosure_rat :
    ∃ C : RegularProperCurveCat (AlgebraicClosure ℚ),
      C.toScheme.genus (AlgebraicClosure ℚ) = 3 ∧
      _root_.AlgebraicGeometry.brillNoetherNumber 3 1 2 = -1 ∧
      (∃ L : InvertibleSheaf C.toScheme, L.InBrillNoetherLocus (AlgebraicClosure ℚ) 1 2) ∧
      C.gonality = 2 ∧
      C.gonality < (C.toScheme.genus (AlgebraicClosure ℚ) + 3) / 2 ∧
      ¬ C.IsGiesekerPetri :=
  hyperellipticSeptic_brillNoether_counterexample (k := AlgebraicClosure ℚ)
    (by norm_num) (by norm_num)

private lemma degree_ne_one_of_nonneg_of_forall_place_degree_ne_one {k F : Type*} [Field k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hno : ∀ P : Place k F, P.degree ≠ 1)
    {D : Divisor k F} (hD : 0 ≤ D) : Divisor.degree D ≠ 1 := by
  rw [Divisor.degree_eq_sum_support]
  by_cases hne : D.support.Nonempty
  · obtain ⟨P₀, hP₀⟩ := hne
    have hcoeff_nonneg : ∀ P ∈ D.support, 0 ≤ D P := fun P _ ↦ hD P
    have hP₀_pos : 1 ≤ D P₀ := by
      have h0 := hcoeff_nonneg P₀ hP₀
      have hne0 : D P₀ ≠ 0 := Finsupp.mem_support_iff.mp hP₀
      omega
    have hdeg_pos : 0 < P₀.degree := by
      rw [Place.degree_eq_finrank]
      let _ := P₀.finiteDimensional_residueField hF
      exact Module.finrank_pos
    have hdeg_ge : 2 ≤ P₀.degree := by have := hno P₀; omega
    have hterm_ge : 2 ≤ D P₀ * (P₀.degree : ℤ) := by nlinarith
    have hsum_ge : D P₀ * (P₀.degree : ℤ) ≤ ∑ P ∈ D.support, D P * (P.degree : ℤ) :=
      Finset.single_le_sum (fun P hP ↦ mul_nonneg (hcoeff_nonneg P hP) (Nat.cast_nonneg _)) hP₀
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; omega

/-- **Sharpness counterexample over any formally real field (necessity of `[IsAlgClosed k]`,
under standard Lean axioms)**: over any field $k$ in which $a^2 + b^2 + 1 \neq 0$ for all
$a, b \in k$ and `TauCeti.pointlessConicPoly k` is irreducible, the pointless conic
$x^2 + y^2 + 1 = 0$ yields a smooth proper curve $C$ of genus $0$ over $k$ with curve and
function-field gonality $2 \neq 1 = \lfloor (0 + 3) / 2 \rfloor$, and empty Brill–Noether loci
$W^0_1(C) = W^1_1(C) = \emptyset$ despite $\rho(0, 0, 1) = 1 \ge 0$ and $\rho(0, 1, 1) = 0 \ge 0$.
-/
theorem pointlessConic_curve_counterexample {k : Type u} [Field k]
    [Fact (Irreducible (TauCeti.pointlessConicPoly k))]
    (hk : ∀ a b : k, a ^ 2 + b ^ 2 + 1 ≠ 0) :
    ∃ C : RegularProperCurveCat k,
      C.toScheme.genus k = 0 ∧
      C.gonality = 2 ∧
      C.gonality ≠ (C.toScheme.genus k + 3) / 2 ∧
      TauCeti.functionFieldGonality (PaperLib.AlgebraicGeometry.Curves.isFunctionField C) = 2 ∧
      (¬ ∃ L : InvertibleSheaf C.toScheme, L.InBrillNoetherLocus k 0 1) ∧
      (¬ ∃ L : InvertibleSheaf C.toScheme, L.InBrillNoetherLocus k 1 1) := by
  obtain ⟨F, _, _, hF, hex, hgF, hno, hgonF, _, _⟩ :=
    TauCeti.functionFieldGonality_pointlessConic hk
  obtain ⟨x, ht⟩ := hF.exists_transcendental
  have hx : x ≠ 0 := ht.ne_zero
  let X : Scheme.{u} := twoChartModel hF hx
  have _ : X.IsCurveOver k := twoChartModel.isCurveOver ht
  let C : RegularProperCurveCat k := RegularProperCurveCat.of X
  have hgC : C.toScheme.genus k = 0 := (twoChartModel.genus_eq_genus ht hex).trans hgF
  have hgonC : C.gonality = 2 := by
    rw [C.gonality_eq_functionFieldGonality,
      TauCeti.functionFieldGonality_congr (PaperLib.AlgebraicGeometry.Curves.isFunctionField C) hF
        (twoChartModel.functionFieldEquiv ht), hgonF]
  have hgonFC :
      TauCeti.functionFieldGonality (PaperLib.AlgebraicGeometry.Curves.isFunctionField C) = 2 :=
    C.gonality_eq_functionFieldGonality.symm.trans hgonC
  have hnoW01 : ¬ ∃ L : InvertibleSheaf C.toScheme, L.InBrillNoetherLocus k 0 1 := by
    rintro ⟨L, hL⟩
    rw [InvertibleSheaf.inBrillNoetherLocus_iff] at hL
    obtain ⟨D₀, ⟨eD⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf
      (PaperLib.AlgebraicGeometry.Curves.coheight_le_one C) L
    set D : Divisor k F := twoChartModel.equivDivisor ht D₀
    have hDdeg : Divisor.degree D = 1 := by
      rw [twoChartModel.degree_equivDivisor ht,
        ← InvertibleSheaf.eulerDegree_eq_relativeDegree k
          (PaperLib.AlgebraicGeometry.Curves.coheight_le_one C) eD, hL.1]
    have hDdim : 1 ≤ Divisor.dim D := by
      rw [← twoChartModel.finrank_cohomology_zero_sheaf_eq_dim ht D₀,
        ← Scheme.Modules.finrank_cohomology_congr k eD 0]
      exact hL.2
    have hne : TauCeti.riemannRochSpace D ≠ ⊥ :=
      (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp hDdim
    obtain ⟨D', hD'eff, hequiv⟩ := (TauCeti.riemannRochSpace_ne_bot_iff hF).mp hne
    obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp hequiv
    have hD'deg : Divisor.degree D' = 1 := by
      have hp := Divisor.degree_principal hF z
      rw [hz, Divisor.degree_sub] at hp
      omega
    exact degree_ne_one_of_nonneg_of_forall_place_degree_ne_one hF hno hD'eff hD'deg
  have hnoW11 : ¬ ∃ L : InvertibleSheaf C.toScheme, L.InBrillNoetherLocus k 1 1 := by
    rintro ⟨L, hL⟩
    rw [InvertibleSheaf.inBrillNoetherLocus_iff] at hL
    exact hnoW01 ⟨L, (InvertibleSheaf.inBrillNoetherLocus_iff k).mpr ⟨hL.1, by omega⟩⟩
  exact ⟨C, hgC, hgonC, by rw [hgonC, hgC]; decide, hgonFC, hnoW01, hnoW11⟩

/-- **Sharpness counterexample 2 (necessity of `[IsAlgClosed k]` over $\mathbb{Q}$, under
standard Lean axioms)**: the pointless conic $x^2 + y^2 + 1 = 0$ over $\mathbb{Q}$ yields a smooth
proper curve $C$ of genus $0$ with curve and function-field gonality
$2 \neq 1 = \lfloor (0 + 3) / 2 \rfloor$ and empty Brill–Noether loci
$W^0_1(C) = W^1_1(C) = \emptyset$ even though $\rho(0, 0, 1) = 1 \ge 0$ and
$\rho(0, 1, 1) = 0 \ge 0$—showing that `[IsAlgClosed k]` cannot be dropped from
`kempfKleimanLaksov_existence` or `gonality_le_generalGonality`. -/
theorem pointlessConic_gonality_ne_generalGonality :
    ∃ C : RegularProperCurveCat ℚ,
      C.toScheme.genus ℚ = 0 ∧
      C.gonality = 2 ∧
      C.gonality ≠ (C.toScheme.genus ℚ + 3) / 2 ∧
      TauCeti.functionFieldGonality (PaperLib.AlgebraicGeometry.Curves.isFunctionField C) = 2 ∧
      (¬ ∃ L : InvertibleSheaf C.toScheme, L.InBrillNoetherLocus ℚ 0 1) ∧
      (¬ ∃ L : InvertibleSheaf C.toScheme, L.InBrillNoetherLocus ℚ 1 1) :=
  pointlessConic_curve_counterexample (k := ℚ) fun _ _ ↦ by positivity

end BaseCasesAndSharpness

end PaperLib.AlgebraicGeometry.Moduli
