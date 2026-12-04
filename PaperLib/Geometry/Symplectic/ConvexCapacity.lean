module

public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.SymplecticFloer.ClarkeDualAction
public import PaperLib.Geometry.SymplecticFloer.SymplecticCapacity

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Geometry.Symplectic.ClarkeContactTorunczykCore.AkopyanKarasevCore
import PaperLib.Geometry.Symplectic.ClarkeContactTorunczykCore.ConvexCapacityCoincidence
import PaperLib.Geometry.SymplecticFloer.LagrangianProduct

/-!
# Convex Symplectic Capacity Coincidence and Polar Lower Bounds

This module establishes the **Ekeland–Hofer / Hofer–Zehnder convex coincidence theorem** on
$\mathbb{R}^n \times \mathbb{R}^n$ ($n \ge 1$) together with its consequences (nonlinear
symplectic-embedding monotonicity of $c_{\mathrm{EHZ}}$ on convex domains, comparison with $c_G$ and
$c_Z$, exact Hofer–Zehnder evaluation on open Lagrangian polar products
$K \times \mathrm{int}(K^\circ)$, and the reduction of the symmetric Mahler conjecture to Viterbo's
volume conjecture), the universal $2 / \|J_0\|_{T^\circ \to T}$ and planar ($n = 1$)
Akopyan–Karasev $(2 + 1/1) / \|J_0\|_{T^\circ \to T}$ Hofer–Zehnder lower bounds, and
unconditional base cases and hypothesis-sharpness counterexamples under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

tex` for the companion mathematical
exposition.

## Main definitions

* `PaperLib.Geometry.Symplectic.threeDisjointBallsOne`: origin-symmetric bounded open non-convex
  union of three disjoint planar discs
  $B^2((-5, 0), 1) \cup B^2((5, 0), 1) \cup B^2((0, 0), 1/2) \subseteq \mathbb{R}^2$.

## Main results

* `PaperLib.Geometry.Symplectic.hoferZehnderCapacity_eq_ehzCapacity_of_convex`: proved coincidence
  $c_{\mathrm{HZ}}(U) = c_{\mathrm{EHZ}}(U)$ on nonempty bounded open convex subsets
  $U \subseteq \mathbb{R}^n \times \mathbb{R}^n$ ($n \ge 1$).
* `PaperLib.Geometry.Symplectic.ehzCapacity_le_of_isSymplecticEmbeddingOn`,
  `PaperLib.Geometry.Symplectic.gromovWidth_le_ehzCapacity_of_convex`,
  `PaperLib.Geometry.Symplectic.ehzCapacity_le_cylindricalCapacity_of_convex`,
  `PaperLib.Geometry.Symplectic.hoferZehnderCapacity_prod_interior_polar_eq_four`,
  `PaperLib.Geometry.Symplectic.cylindricalCapacity_prod_interior_polar_eq_four_of_le`,
  `PaperLib.Geometry.Symplectic.symmetricMahlerConjecture_of_viterboVolumeConjecture`:
  consequences for convex symplectic embeddings, Lagrangian polar products, and Mahler's conjecture.
* `PaperLib.Geometry.Symplectic.two_div_polarSymplecticOpNorm_le_hoferZehnderCapacity`,
  `PaperLib.Geometry.Symplectic.akopyan_karasev_hoferZehnderCapacity_lower_bound_one`: universal
  $2 / \|J_0\|_{T^\circ \to T}$ lower bound for all $n \ge 1$ and planar ($n = 1$)
  $(2 + 1/1) / \|J_0\|_{T^\circ \to T}$ lower bound for $c_{\mathrm{HZ}}$ (under standard Lean
  axioms).
* `PaperLib.Geometry.Symplectic.hoferZehnderCapacity_symplecticBall_eq_ehzCapacity`,
  `PaperLib.Geometry.Symplectic.two_pi_le_ehzCapacity_twoDisjointBallsOne`,
  `PaperLib.Geometry.Symplectic.hoferZehnderCapacity_twoDisjointBallsOne_lt_ehzCapacity`,
  `PaperLib.Geometry.Symplectic.hoferZehnderCapacity_twoDisjointBallsOne_ne_ehzCapacity`:
  symplectic-ball base case and disconnected non-convex counterexample showing
  $c_{\mathrm{HZ}} < c_{\mathrm{EHZ}}$ without convexity (under standard Lean axioms).
* `PaperLib.Geometry.Symplectic.akopyan_karasev_symplecticBall_lt`,
  `PaperLib.Geometry.Symplectic.akopyan_karasev_symplecticBall_le`,
  `PaperLib.Geometry.Symplectic.akopyan_karasev_prod_polar_lt`,
  `PaperLib.Geometry.Symplectic.akopyan_karasev_prod_polar_le`,
  `PaperLib.Geometry.Symplectic.not_forall_le_ehzCapacity_of_pi_lt`: Euclidean ball and
  Lagrangian-product base cases and constant-threshold obstruction ($C > \pi$) (under standard Lean
  axioms).
* `PaperLib.Geometry.Symplectic.threeDisjointBallsOne_def`,
  `PaperLib.Geometry.Symplectic.mem_threeDisjointBallsOne_iff`,
  `PaperLib.Geometry.Symplectic.isOpen_threeDisjointBallsOne`,
  `PaperLib.Geometry.Symplectic.isBounded_threeDisjointBallsOne`,
  `PaperLib.Geometry.Symplectic.zero_mem_interior_threeDisjointBallsOne`,
  `PaperLib.Geometry.Symplectic.neg_mem_threeDisjointBallsOne`,
  `PaperLib.Geometry.Symplectic.not_convex_threeDisjointBallsOne`,
  `PaperLib.Geometry.Symplectic.polarSymplecticOpNorm_threeDisjointBallsOne_pos`,
  `PaperLib.Geometry.Symplectic.polarSymplecticOpNorm_threeDisjointBallsOne_le_half`,
  `PaperLib.Geometry.Symplectic.hoferZehnderCapacity_threeDisjointBallsOne`,
  `PaperLib.Geometry.Symplectic.hoferZehnderCapacity_threeDisjointBallsOne_lt_akopyanKarasev`:
  origin-symmetric open bounded non-convex counterexample refuting the Hofer–Zehnder planar
  $(2 + 1/1)/\|J_0\|_{U^\circ \to U}$ inequality without convexity (under standard Lean axioms).

## References

* I. Ekeland and H. Hofer, *Symplectic topology and Hamiltonian dynamics*, *Math. Z.* **200**
  (1989), 355–378, DOI: `10.1007/bf01215653`.
* H. Hofer and E. Zehnder, *A new capacity for symplectic manifolds*, in *Analysis, et cetera*,
  Academic Press, Boston, MA, 1990, pp. 405–427.
* H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, Basel,
  1994, DOI: `10.1007/978-3-0348-8540-9`.
* C. Viterbo, *Metric and isoperimetric problems in symplectic geometry*, *J. Amer. Math. Soc.*
  **13** (2000), 411–431, DOI: `10.1090/s0894-0347-00-00328-3`.
* S. Artstein-Avidan, R. Karasev, and Y. Ostrover, *From symplectic measurements to the Mahler
  conjecture*, *Duke Math. J.* **163** (2014), no. 11, 2003–2022,
  DOI: `10.1215/00127094-2794999`.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, Oxford University Press, New
  York, 1995, DOI: `10.1093/oso/9780198511779.001.0001`.
* S. Gołąb, *Quelques problèmes métriques de la géométrie de Minkowski*, *Trav. Acad. Mines
  Cracovie* **6** (1932), 1–79.
-/

public section

open Function MeasureTheory Set TauCeti Topology
open scoped ENNReal InnerProductSpace Nat Pointwise

namespace PaperLib.Geometry.Symplectic

/-! ### 1. Convex Capacity Coincidence and Consequences -/

section ConvexCoincidence

/-- **Ekeland–Hofer / Hofer–Zehnder convex coincidence theorem.** For every $n \ge 1$ and every
nonempty, bounded, open, convex subset $U \subseteq \mathbb{R}^n \times \mathbb{R}^n$, the
Hofer–Zehnder capacity $c_{\mathrm{HZ}}(U)$ coincides with Clarke's dual-action
Ekeland–Hofer–Zehnder capacity $c_{\mathrm{EHZ}}(U)$ (proved under standard Lean axioms).

References:
* I. Ekeland and H. Hofer, *Symplectic topology and Hamiltonian dynamics*, *Math. Z.* **200**
  (1989), 355–378, DOI: `10.1007/bf01215653`;
* H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, Basel,
  1994, Ch. 3 & Ch. 5, DOI: `10.1007/978-3-0348-8540-9`. -/
theorem hoferZehnderCapacity_eq_ehzCapacity_of_convex {n : ℕ} [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hUne : U.Nonempty) (hUbdd : Bornology.IsBounded U) (hUopen : IsOpen U) (hUconv : Convex ℝ U) :
    hoferZehnderCapacity n U = ehzCapacity U :=
  PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.hoferZehnderCapacity_eq_ehzCapacity_of_convex
    hUne hUbdd hUopen hUconv

private lemma zero_mem_interior_and_isBounded_oneSidedPolar {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKconv : Convex ℝ K) (hKbdd : Bornology.IsBounded K)
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (InnerProductSpace.oneSidedPolar K) ∧
      Bornology.IsBounded (InnerProductSpace.oneSidedPolar K) := by
  let E := EuclideanSpace ℝ (Fin n)
  have h0K : (0 : E) ∈ K := interior_subset hK0
  let Kbar : ConvexBody E :=
    ⟨closure K, hKconv.closure, hKbdd.isCompact_closure, ⟨0, subset_closure h0K⟩⟩
  have hKbar0 : (0 : E) ∈ interior (Kbar : Set E) := interior_mono subset_closure hK0
  have hpol_cl : InnerProductSpace.oneSidedPolar (Kbar : Set E) =
      InnerProductSpace.oneSidedPolar K := by
    change InnerProductSpace.oneSidedPolar (closure K) = InnerProductSpace.oneSidedPolar K
    nth_rw 1 [← hKconv.convexHull_eq, ← insert_eq_of_mem h0K]
    exact InnerProductSpace.oneSidedPolar_closure_convexHull_insert_zero K
  have h0_int_pol : (0 : E) ∈ interior (InnerProductSpace.oneSidedPolar K) := by
    have h0P := Kbar.zero_mem_interior_polarBody hKbar0
    rwa [ConvexBody.coe_polarBody, hpol_cl] at h0P
  have hKpol_bdd : Bornology.IsBounded (InnerProductSpace.oneSidedPolar K) := by
    rw [← hpol_cl]
    exact (Kbar.isCompact_oneSidedPolar hKbar0).isBounded
  exact ⟨h0_int_pol, hKpol_bdd⟩

/-- **Nonlinear symplectic monotonicity of $c_{\mathrm{EHZ}}$ on convex domains:** if
$U, W \subseteq \mathbb{R}^n \times \mathbb{R}^n$ ($n \ge 1$) are nonempty, bounded, open, convex
subsets and $f$ symplectically embeds $U$ into $W$, then
$c_{\mathrm{EHZ}}(U) \le c_{\mathrm{EHZ}}(W)$. -/
theorem ehzCapacity_le_of_isSymplecticEmbeddingOn {n : ℕ} [NeZero n]
    {U W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hUne : U.Nonempty) (hUbdd : Bornology.IsBounded U) (hUopen : IsOpen U) (hUconv : Convex ℝ U)
    (hWne : W.Nonempty) (hWbdd : Bornology.IsBounded W) (hWopen : IsOpen W) (hWconv : Convex ℝ W)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn U W f) :
    ehzCapacity U ≤ ehzCapacity W := by
  rw [← hoferZehnderCapacity_eq_ehzCapacity_of_convex hUne hUbdd hUopen hUconv,
    ← hoferZehnderCapacity_eq_ehzCapacity_of_convex hWne hWbdd hWopen hWconv]
  exact hoferZehnderCapacity_le_of_isSymplecticEmbeddingOn hUopen hWopen hf

/-- On any nonempty, bounded, open, convex subset $U \subseteq \mathbb{R}^n \times \mathbb{R}^n$
($n \ge 1$), the Gromov width is bounded above by $c_{\mathrm{EHZ}}(U)$. -/
theorem gromovWidth_le_ehzCapacity_of_convex {n : ℕ} [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hUne : U.Nonempty) (hUbdd : Bornology.IsBounded U) (hUopen : IsOpen U) (hUconv : Convex ℝ U) :
    gromovWidth n U ≤ ehzCapacity U := by
  rw [← hoferZehnderCapacity_eq_ehzCapacity_of_convex hUne hUbdd hUopen hUconv]
  simpa only [hoferZehnderSymplecticCapacity_apply] using
    SymplecticCapacity.gromovWidth_le_apply (isNormalized_hoferZehnderSymplecticCapacity n) hUopen

/-- On any nonempty, bounded, open, convex subset $U \subseteq \mathbb{R}^n \times \mathbb{R}^n$
($n \ge 1$), $c_{\mathrm{EHZ}}(U)$ is bounded above by the cylindrical capacity $c_Z(U)$. -/
theorem ehzCapacity_le_cylindricalCapacity_of_convex {n : ℕ} [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hUne : U.Nonempty) (hUbdd : Bornology.IsBounded U) (hUopen : IsOpen U) (hUconv : Convex ℝ U) :
    ehzCapacity U ≤ cylindricalCapacity n U := by
  rw [← hoferZehnderCapacity_eq_ehzCapacity_of_convex hUne hUbdd hUopen hUconv]
  simpa only [hoferZehnderSymplecticCapacity_apply] using
    SymplecticCapacity.apply_le_cylindricalCapacity
      (isNormalized_hoferZehnderSymplecticCapacity n) hUopen

/-- For every $n \ge 1$ and every origin-symmetric bounded open convex subset
$K \subseteq \mathbb{R}^n$ containing $0$, the Hofer–Zehnder capacity of the open Lagrangian polar
product $K \times \mathrm{int}(K^\circ)$ equals $4$. -/
theorem hoferZehnderCapacity_prod_interior_polar_eq_four {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKconv : Convex ℝ K) (hKbdd : Bornology.IsBounded K)
    (hKopen : IsOpen K) (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) (hKsymm : ∀ x ∈ K, -x ∈ K) :
    hoferZehnderCapacity n (K ×ˢ interior (InnerProductSpace.oneSidedPolar K)) = 4 := by
  have hK0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K := hKopen.interior_eq.symm ▸ hK0
  obtain ⟨h0_int_pol, hKpol_bdd⟩ :=
    zero_mem_interior_and_isBounded_oneSidedPolar hKconv hKbdd hK0_int
  have hUne : (K ×ˢ interior (InnerProductSpace.oneSidedPolar K)).Nonempty :=
    ⟨(0, 0), hK0, h0_int_pol⟩
  rw [hoferZehnderCapacity_eq_ehzCapacity_of_convex hUne
    (hKbdd.prod (hKpol_bdd.subset interior_subset)) (hKopen.prod isOpen_interior)
    (hKconv.prod (InnerProductSpace.convex_oneSidedPolar K).interior)]
  exact ehzCapacity_prod_interior_polar_eq_four hKconv hKbdd hK0_int hKsymm

/-- For every $n \ge 1$ and every origin-symmetric bounded open convex subset
$K \subseteq \mathbb{R}^n$ containing $0$, if $c_Z(K \times \mathrm{int}(K^\circ)) \le 4$, then
$c_Z(K \times \mathrm{int}(K^\circ)) = 4$. -/
theorem cylindricalCapacity_prod_interior_polar_eq_four_of_le {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKconv : Convex ℝ K) (hKbdd : Bornology.IsBounded K)
    (hKopen : IsOpen K) (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) (hKsymm : ∀ x ∈ K, -x ∈ K)
    (hle : cylindricalCapacity n (K ×ˢ interior (InnerProductSpace.oneSidedPolar K)) ≤ 4) :
    cylindricalCapacity n (K ×ˢ interior (InnerProductSpace.oneSidedPolar K)) = 4 := by
  refine le_antisymm hle ?_
  rw [← hoferZehnderCapacity_prod_interior_polar_eq_four hKconv hKbdd hKopen hK0 hKsymm]
  simpa only [hoferZehnderSymplecticCapacity_apply] using
    SymplecticCapacity.apply_le_cylindricalCapacity
      (isNormalized_hoferZehnderSymplecticCapacity n) (hKopen.prod isOpen_interior)

/-- **Artstein-Avidan–Karasev–Ostrover reduction:** for every $n \ge 1$, Viterbo's volume
conjecture in dimension $2n$ implies the symmetric Mahler conjecture in dimension $n$. -/
theorem symmetricMahlerConjecture_of_viterboVolumeConjecture {n : ℕ} [NeZero n]
    (hV : ViterboVolumeConjecture n) : SymmetricMahlerConjecture n := by
  rw [symmetricMahlerConjecture_iff]
  intro K hKopen hKne hKbdd hKconv hKsymm
  obtain ⟨x₀, hx₀⟩ := hKne
  have hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := by
    have hmid : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (-x₀) = 0 := by
      rw [smul_neg, add_neg_cancel]
    exact hmid ▸ hKconv hx₀ (hKsymm x₀ hx₀) (by positivity) (by positivity) (by ring)
  let X := K ×ˢ interior (InnerProductSpace.oneSidedPolar K)
  have hvol_X : (hoferZehnderSymplecticCapacity n X) ^ n / (n : ℕ)! ≤ volume X :=
    viterboVolumeConjectureFor_iff.mp
      ((viterboVolumeConjecture_iff.mp hV) X (hKopen.prod isOpen_interior)
        (hKconv.prod (InnerProductSpace.convex_oneSidedPolar K).interior))
      (hoferZehnderSymplecticCapacity n) (isNormalized_hoferZehnderSymplecticCapacity n)
  rw [hoferZehnderSymplecticCapacity_apply,
    hoferZehnderCapacity_prod_interior_polar_eq_four hKconv hKbdd hKopen hK0 hKsymm] at hvol_X
  rw [← InnerProductSpace.oneSidedPolar_def K]
  exact hvol_X.trans (measure_mono (Set.prod_mono Subset.rfl interior_subset))

end ConvexCoincidence

/-! ### 2. Polar Symplectic Lower Bounds for Hofer–Zehnder Capacity -/

section PolarLowerBounds

/-- **Universal polar lower bound for Hofer–Zehnder capacity (under standard Lean axioms):** for
every $n \ge 1$ and every origin-symmetric bounded open convex subset
$T \subseteq \mathbb{R}^n \times \mathbb{R}^n$ containing $0$,
$\frac{2}{\|J_0\|_{T^\circ \to T}} \le c_{\mathrm{HZ}}(T)$. -/
theorem two_div_polarSymplecticOpNorm_le_hoferZehnderCapacity {n : ℕ} [NeZero n]
    {T : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hTconv : Convex ℝ T) (hTbdd : Bornology.IsBounded T) (hTopen : IsOpen T)
    (hT0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ T)
    (hTsymm : ∀ z ∈ T, -z ∈ T) :
    ENNReal.ofReal (2 / polarSymplecticOpNorm T) ≤ hoferZehnderCapacity n T := by
  rw [hoferZehnderCapacity_eq_ehzCapacity_of_convex ⟨0, hT0⟩ hTbdd hTopen hTconv]
  exact ofReal_two_div_polarSymplecticOpNorm_le_ehzCapacity hTconv hTbdd
    (hTopen.interior_eq.symm ▸ hT0) hTsymm

/-- **Planar ($n = 1$) Akopyan–Karasev lower bound for Hofer–Zehnder capacity (under standard Lean
axioms):** for every origin-symmetric bounded open convex subset
$T \subseteq \mathbb{R}^1 \times \mathbb{R}^1$ containing $0$,
$\frac{2 + 1/1}{\|J_0\|_{T^\circ \to T}} \le c_{\mathrm{HZ}}(T)$. -/
theorem akopyan_karasev_hoferZehnderCapacity_lower_bound_one
    {T : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    (hTconv : Convex ℝ T) (hTbdd : Bornology.IsBounded T) (hTopen : IsOpen T)
    (hT0 : (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ∈ T)
    (hTsymm : ∀ z ∈ T, -z ∈ T) :
    ENNReal.ofReal ((2 + 1 / (1 : ℝ)) / polarSymplecticOpNorm T) ≤ hoferZehnderCapacity 1 T := by
  rw [hoferZehnderCapacity_eq_ehzCapacity_of_convex ⟨0, hT0⟩ hTbdd hTopen hTconv]
  exact
    PaperLib.SymplecticFloer.ClarkeContactTorunczykCore.akopyan_karasev_ehzCapacity_lower_bound_one
      hTconv hTbdd (hTopen.interior_eq.symm ▸ hT0) hTsymm

end PolarLowerBounds

/-! ### 3. Base Case and Convexity Sharpness for Capacity Coincidence (under standard Lean axioms)
-/

section ConvexCoincidenceBaseAndSharpness

/-- **Base case for convex coincidence (under standard Lean axioms):** on every open symplectic ball
$B^{2n}(R)$ ($n \ge 1$, $R > 0$),
$c_{\mathrm{HZ}}(B^{2n}(R)) = c_{\mathrm{EHZ}}(B^{2n}(R)) = \pi R^2$. -/
theorem hoferZehnderCapacity_symplecticBall_eq_ehzCapacity {n : ℕ} [NeZero n] {R : ℝ}
    (hR : 0 < R) :
    hoferZehnderCapacity n (symplecticBall n R) = ehzCapacity (symplecticBall n R) := by
  rw [hoferZehnderCapacity_symplecticBall hR, ehzCapacity_symplecticBall hR]

/-- **Convex-hull lower bound on `twoDisjointBallsOne` (under standard Lean axioms):** the
disconnected union of two unit discs in $\mathbb{R}^2$ has Ekeland–Hofer–Zehnder capacity at least
$2\pi$. -/
theorem two_pi_le_ehzCapacity_twoDisjointBallsOne :
    ENNReal.ofReal (2 * Real.pi) ≤ ehzCapacity twoDisjointBallsOne := by
  let E := EuclideanSpace ℝ (Fin 1)
  let Lf : (E × E) →L[ℝ] (E × E) :=
    ((2 : ℝ) • ContinuousLinearMap.fst ℝ E E).prod ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ E E)
  let Lg : (E × E) →L[ℝ] (E × E) :=
    ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ E E).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ E E)
  let L : (E × E) ≃L[ℝ] (E × E) := ContinuousLinearEquiv.equivOfInverse Lf Lg
    (fun ⟨q, p⟩ ↦ by ext i <;> simp [Lf, Lg, smul_smul])
    (fun ⟨q, p⟩ ↦ by ext i <;> simp [Lf, Lg, smul_smul])
  have hL_symp : ∀ u v : E × E, stdSymplecticForm (L u) (L v) = stdSymplecticForm u v := by
    intro u v
    change stdSymplecticForm ((2 : ℝ) • u.1, (1 / 2 : ℝ) • u.2)
      ((2 : ℝ) • v.1, (1 / 2 : ℝ) • v.2) = stdSymplecticForm u v
    rw [stdSymplecticForm_apply, stdSymplecticForm_apply, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hsub : L '' symplecticBall 1 √2 ⊆ convexHull ℝ twoDisjointBallsOne := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_symplecticBall_iff_sq hrt2, Real.sq_sqrt two_pos.le, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.norm_eq_abs, sq_abs] at hw
    let z : E × E := L w
    have hz1 : z.1 0 = 2 * w.1 0 := rfl
    have hz2 : z.2 0 = (1 / 2) * w.2 0 := rfl
    have hx_bds : -5 ≤ z.1 0 ∧ z.1 0 ≤ 5 := by
      rw [hz1]
      exact ⟨by nlinarith [sq_nonneg (w.1 0 + 2), sq_nonneg (w.2 0)],
        by nlinarith [sq_nonneg (w.1 0 - 2), sq_nonneg (w.2 0)]⟩
    have hy_ball : ((0 : E), z.2) ∈ symplecticBall 1 1 := by
      rw [mem_symplecticBall_iff_sq zero_lt_one, norm_zero, zero_pow two_ne_zero, zero_add,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, hz2]
      nlinarith [sq_nonneg (w.1 0)]
    let uL : E × E := (-EuclideanSpace.single 0 5, z.2)
    let uR : E × E := (EuclideanSpace.single 0 5, z.2)
    have huL : uL ∈ twoDisjointBallsOne := by
      rw [twoDisjointBallsOne_def]
      exact Or.inl ⟨(0, z.2), hy_ball, by ext i <;> simp [uL]⟩
    have huR : uR ∈ twoDisjointBallsOne := by
      rw [twoDisjointBallsOne_def]
      exact Or.inr ⟨(0, z.2), hy_ball, by ext i <;> simp [uR]⟩
    let a : ℝ := (5 - z.1 0) / 10
    let b : ℝ := (5 + z.1 0) / 10
    have hcomb : a • uL + b • uR = z := by
      ext i <;> rw [Subsingleton.elim i 0]
      · change a * (-5) + b * 5 = z.1 0
        dsimp only [a, b]; ring
      · change a * z.2 0 + b * z.2 0 = z.2 0
        dsimp only [a, b]; ring
    rw [show L w = z from rfl, ← hcomb]
    exact (convex_convexHull ℝ twoDisjointBallsOne)
      (subset_convexHull ℝ _ huL) (subset_convexHull ℝ _ huR)
      (by dsimp only [a]; linarith) (by dsimp only [b]; linarith) (by dsimp only [a, b]; ring)
  have hball_ne : (symplecticBall 1 √2).Nonempty := ⟨0, zero_mem_symplecticBall hrt2⟩
  have hball_bdd : Bornology.IsBounded (symplecticBall 1 √2) := isBounded_symplecticBall 1 hrt2
  have hch_bdd : Bornology.IsBounded (convexHull ℝ twoDisjointBallsOne) := by
    obtain ⟨R, _, hR⟩ := isBounded_twoDisjointBallsOne.exists_pos_norm_le
    exact Metric.isBounded_closedBall.subset (convexHull_min
      (fun x hx ↦ mem_closedBall_zero_iff.mpr (hR x hx)) (convex_closedBall 0 R))
  calc ENNReal.ofReal (2 * Real.pi)
      = ENNReal.ofReal (Real.pi * (√2) ^ 2) := by rw [Real.sq_sqrt two_pos.le, mul_comm]
    _ = ehzCapacity (symplecticBall 1 √2) := (ehzCapacity_symplecticBall hrt2).symm
    _ = ehzCapacity (L '' symplecticBall 1 √2) :=
        (ehzCapacity_image_linearSymplectomorphism L hL_symp hball_ne hball_bdd).symm
    _ ≤ ehzCapacity (convexHull ℝ twoDisjointBallsOne) :=
        ehzCapacity_mono hsub (hball_ne.image L) hch_bdd
    _ = ehzCapacity twoDisjointBallsOne :=
        ehzCapacity_convexHull nonempty_twoDisjointBallsOne isBounded_twoDisjointBallsOne

/-- **Convexity-sharpness witness (under standard Lean axioms):** on the disconnected bounded open
set `twoDisjointBallsOne` in $\mathbb{R}^2$, $c_{\mathrm{HZ}}$ is strictly smaller than
$c_{\mathrm{EHZ}}$ ($\pi < 2\pi \le c_{\mathrm{EHZ}}$). -/
theorem hoferZehnderCapacity_twoDisjointBallsOne_lt_ehzCapacity :
    hoferZehnderCapacity 1 twoDisjointBallsOne < ehzCapacity twoDisjointBallsOne := by
  rw [hoferZehnderCapacity_twoDisjointBallsOne]
  exact lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [Real.pi_pos]))
    two_pi_le_ehzCapacity_twoDisjointBallsOne

/-- **Non-coincidence without convexity (under standard Lean axioms):** `hoferZehnderCapacity` and
`ehzCapacity` disagree on the bounded nonempty open non-convex set `twoDisjointBallsOne`. -/
theorem hoferZehnderCapacity_twoDisjointBallsOne_ne_ehzCapacity :
    hoferZehnderCapacity 1 twoDisjointBallsOne ≠ ehzCapacity twoDisjointBallsOne :=
  hoferZehnderCapacity_twoDisjointBallsOne_lt_ehzCapacity.ne

end ConvexCoincidenceBaseAndSharpness

/-! ### 4. Base Cases and Sharpness Counterexamples for Polar Lower Bounds
(under standard Lean axioms) -/

section AkopyanKarasevBaseAndSharpness

private lemma two_add_one_div_natCast_le_three {n : ℕ} [NeZero n] :
    2 + 1 / (n : ℝ) ≤ 3 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr NeZero.one_le
  have hdiv : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn1 (Nat.cast_nonneg n)
  linarith

/-- **Symplectic-ball strict base case for Akopyan–Karasev (under standard Lean axioms):** for every
$n \ge 1$ and $R > 0$,
$\frac{2 + 1/n}{\|J_0\|_{B^{2n}(R)^\circ \to B^{2n}(R)}} = (2 + \frac{1}{n}) R^2 <
\pi R^2 = c_{\mathrm{EHZ}}(B^{2n}(R))$. -/
theorem akopyan_karasev_symplecticBall_lt {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal ((2 + 1 / (n : ℝ)) / polarSymplecticOpNorm (symplecticBall n R)) <
      ehzCapacity (symplecticBall n R) := by
  rw [polarSymplecticOpNorm_symplecticBall hR, ehzCapacity_symplecticBall hR, div_inv_eq_mul]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
  exact mul_lt_mul_of_pos_right
    (two_add_one_div_natCast_le_three.trans_lt Real.pi_gt_three) (sq_pos_of_pos hR)

/-- **Symplectic-ball base case for Akopyan–Karasev (under standard Lean axioms):** for every
$n \ge 1$ and $R > 0$,
$\frac{2 + 1/n}{\|J_0\|_{B^{2n}(R)^\circ \to B^{2n}(R)}} \le c_{\mathrm{EHZ}}(B^{2n}(R))$. -/
theorem akopyan_karasev_symplecticBall_le {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal ((2 + 1 / (n : ℝ)) / polarSymplecticOpNorm (symplecticBall n R)) ≤
      ehzCapacity (symplecticBall n R) :=
  (akopyan_karasev_symplecticBall_lt hR).le

/-- **Lagrangian-product strict base case for Akopyan–Karasev (under standard Lean axioms):** for
every $n \ge 1$ and every origin-symmetric bounded convex set $K \subseteq \mathbb{R}^n$ with
$0 \in \mathrm{int}(K)$,
$\frac{2 + 1/n}{\|J_0\|_{(K \times K^\circ)^\circ \to (K \times K^\circ)}} <
c_{\mathrm{EHZ}}(K \times K^\circ) = 4$. -/
theorem akopyan_karasev_prod_polar_lt {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKconv : Convex ℝ K) (hKbdd : Bornology.IsBounded K)
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) (hKsymm : ∀ x ∈ K, -x ∈ K) :
    ENNReal.ofReal ((2 + 1 / (n : ℝ)) /
      polarSymplecticOpNorm (K ×ˢ InnerProductSpace.oneSidedPolar K)) <
      ehzCapacity (K ×ˢ InnerProductSpace.oneSidedPolar K) := by
  have h1 : 1 ≤ polarSymplecticOpNorm (K ×ˢ InnerProductSpace.oneSidedPolar K) :=
    one_le_polarSymplecticOpNorm_prod_polar hKconv hKbdd hK0 hKsymm
  rw [ehzCapacity_prod_polar_eq_four hKconv hKbdd hK0 hKsymm,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
  refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
  have hdiv : (2 + 1 / (n : ℝ)) /
      polarSymplecticOpNorm (K ×ˢ InnerProductSpace.oneSidedPolar K) ≤ 2 + 1 / (n : ℝ) :=
    div_le_self (by positivity) h1
  linarith [two_add_one_div_natCast_le_three (n := n)]

/-- **Lagrangian-product base case for Akopyan–Karasev (under standard Lean axioms):** for every
$n \ge 1$ and every origin-symmetric bounded convex set $K \subseteq \mathbb{R}^n$ with
$0 \in \mathrm{int}(K)$,
$\frac{2 + 1/n}{\|J_0\|_{(K \times K^\circ)^\circ \to (K \times K^\circ)}} \le
c_{\mathrm{EHZ}}(K \times K^\circ)$. -/
theorem akopyan_karasev_prod_polar_le {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKconv : Convex ℝ K) (hKbdd : Bornology.IsBounded K)
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) (hKsymm : ∀ x ∈ K, -x ∈ K) :
    ENNReal.ofReal ((2 + 1 / (n : ℝ)) /
      polarSymplecticOpNorm (K ×ˢ InnerProductSpace.oneSidedPolar K)) ≤
      ehzCapacity (K ×ˢ InnerProductSpace.oneSidedPolar K) :=
  (akopyan_karasev_prod_polar_lt hKconv hKbdd hK0 hKsymm).le

/-- **Constant-threshold obstruction ($C > \pi$):** in every dimension $2n \ge 2$, no constant
$C > \pi$ satisfies $C / \|J_0\|_{T^\circ \to T} \le c_{\mathrm{EHZ}}(T)$ for all origin-symmetric
bounded convex sets $T \subseteq \mathbb{R}^n \times \mathbb{R}^n$ with $0 \in \mathrm{int}(T)$, as
refuted by $T = B^{2n}(1)$. -/
theorem not_forall_le_ehzCapacity_of_pi_lt {n : ℕ} [NeZero n] {C : ℝ} (hC : Real.pi < C) :
    ¬ ∀ T : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      Convex ℝ T → Bornology.IsBounded T →
        (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ interior T →
        (∀ z ∈ T, -z ∈ T) →
        ENNReal.ofReal (C / polarSymplecticOpNorm T) ≤ ehzCapacity T := by
  intro h
  let E := EuclideanSpace ℝ (Fin n)
  let eL : (E × E) ≃L[ℝ] WithLp 2 (E × E) := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm
  have hpre : eL ⁻¹' Metric.ball (0 : WithLp 2 (E × E)) 1 = symplecticBall n 1 := by
    ext x
    rw [mem_preimage, Metric.mem_ball, dist_zero_right, WithLp.prod_norm_eq_of_L2]
    exact mem_symplecticBall_iff.symm
  have hconv : Convex ℝ (symplecticBall n 1) :=
    hpre ▸ (convex_ball (0 : WithLp 2 (E × E)) 1).linear_preimage eL.toLinearMap
  have h0_int : (0 : E × E) ∈ interior (symplecticBall n 1) :=
    (isOpen_symplecticBall n 1).interior_eq.symm ▸ zero_mem_symplecticBall zero_lt_one
  have hle := h (symplecticBall n 1) hconv (isBounded_symplecticBall n zero_lt_one) h0_int
    (fun z hz ↦ by rw [mem_symplecticBall_iff] at hz ⊢; simpa using hz)
  rw [polarSymplecticOpNorm_symplecticBall zero_lt_one, ehzCapacity_symplecticBall zero_lt_one,
    one_pow, inv_one, div_one, mul_one] at hle
  exact not_lt_of_ge hle ((ENNReal.ofReal_lt_ofReal_iff (Real.pi_pos.trans hC)).mpr hC)

/-- Origin-symmetric bounded open non-convex union of three disjoint planar discs
$B^2((-5, 0), 1) \cup B^2((5, 0), 1) \cup B^2((0, 0), 1/2) \subseteq \mathbb{R}^2$, refuting the
Hofer–Zehnder Akopyan–Karasev inequality without convexity. -/
noncomputable def threeDisjointBallsOne :
    Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  twoDisjointBallsOne ∪ symplecticBall 1 (1 / 2)

/-- Definitional unfolding of `threeDisjointBallsOne`. -/
theorem threeDisjointBallsOne_def :
    threeDisjointBallsOne = twoDisjointBallsOne ∪ symplecticBall 1 (1 / 2) := by rfl

/-- Membership criterion for `threeDisjointBallsOne`. -/
@[simp, grind =]
theorem mem_threeDisjointBallsOne_iff
    {z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)} :
    z ∈ threeDisjointBallsOne ↔ z ∈ twoDisjointBallsOne ∪ symplecticBall 1 (1 / 2) := by rfl

/-- `threeDisjointBallsOne` is open in $\mathbb{R}^2$. -/
theorem isOpen_threeDisjointBallsOne : IsOpen threeDisjointBallsOne :=
  isOpen_twoDisjointBallsOne.union (isOpen_symplecticBall 1 (1 / 2))

/-- `threeDisjointBallsOne` is metrically bounded in $\mathbb{R}^2$. -/
theorem isBounded_threeDisjointBallsOne : Bornology.IsBounded threeDisjointBallsOne :=
  isBounded_twoDisjointBallsOne.union (isBounded_symplecticBall 1 (by norm_num))

/-- The origin lies in the topological interior of `threeDisjointBallsOne`. -/
theorem zero_mem_interior_threeDisjointBallsOne :
    (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ∈ interior threeDisjointBallsOne := by
  rw [isOpen_threeDisjointBallsOne.interior_eq, mem_threeDisjointBallsOne_iff]
  exact Or.inr (zero_mem_symplecticBall (by norm_num))

/-- `threeDisjointBallsOne` is centrally symmetric with respect to the origin. -/
theorem neg_mem_threeDisjointBallsOne
    {z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (hz : z ∈ threeDisjointBallsOne) : -z ∈ threeDisjointBallsOne := by
  rw [mem_threeDisjointBallsOne_iff] at hz ⊢
  rcases hz with hz2 | hz0
  · refine Or.inl ?_
    rw [twoDisjointBallsOne_def] at hz2 ⊢
    rcases hz2 with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · refine Or.inr ⟨-w, by rw [mem_symplecticBall_iff] at hw ⊢; simpa using hw, ?_⟩
      ext i <;> simp [add_comm]
    · refine Or.inl ⟨-w, by rw [mem_symplecticBall_iff] at hw ⊢; simpa using hw, ?_⟩
      ext i <;> simp [add_comm]
  · exact Or.inr (by rw [mem_symplecticBall_iff] at hz0 ⊢; simpa using hz0)

private lemma four_le_abs_fst_of_mem_twoDisjointBallsOne
    {y : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)} (hy : y ∈ twoDisjointBallsOne) :
    4 ≤ |y.1 0| := by
  rw [twoDisjointBallsOne_def] at hy
  rcases hy with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · rw [mem_symplecticBall_iff_sq zero_lt_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hw
    have hw1 : w.1 0 ≤ 1 := by nlinarith [sq_nonneg (w.1 0 - 1), sq_nonneg ‖w.2‖]
    have hcoord : ((-EuclideanSpace.single (0 : Fin 1) (5 : ℝ) + w.1) 0) = -5 + w.1 0 := by simp
    change 4 ≤ |(-EuclideanSpace.single (0 : Fin 1) (5 : ℝ) + w.1) 0|
    rw [hcoord]
    exact le_abs.mpr (Or.inr (by linarith))
  · rw [mem_symplecticBall_iff_sq zero_lt_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hw
    have hw1 : -1 ≤ w.1 0 := by nlinarith [sq_nonneg (w.1 0 + 1), sq_nonneg ‖w.2‖]
    have hcoord : ((EuclideanSpace.single (0 : Fin 1) (5 : ℝ) + w.1) 0) = 5 + w.1 0 := by simp
    change 4 ≤ |(EuclideanSpace.single (0 : Fin 1) (5 : ℝ) + w.1) 0|
    rw [hcoord]
    exact le_abs.mpr (Or.inl (by linarith))

/-- `threeDisjointBallsOne` is not convex. -/
theorem not_convex_threeDisjointBallsOne : ¬ Convex ℝ threeDisjointBallsOne := by
  intro hconv
  let p0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := 0
  let pR : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.single 0 5, 0)
  have hp0 : p0 ∈ threeDisjointBallsOne :=
    interior_subset zero_mem_interior_threeDisjointBallsOne
  have hpR : pR ∈ threeDisjointBallsOne := by
    rw [mem_threeDisjointBallsOne_iff, twoDisjointBallsOne_def]
    exact Or.inl (Or.inr ⟨0, zero_mem_symplecticBall zero_lt_one, by simp [pR]⟩)
  have hmid := hconv hp0 hpR (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  let m := (1 / 2 : ℝ) • p0 + (1 / 2 : ℝ) • pR
  have hm0 : m.1 0 = 5 / 2 := by simp [m, p0, pR]; norm_num
  rw [mem_threeDisjointBallsOne_iff] at hmid
  rcases hmid with hm2 | hmB
  · have h4 := four_le_abs_fst_of_mem_twoDisjointBallsOne hm2
    rw [hm0, abs_of_pos (by norm_num)] at h4
    linarith
  · rw [mem_symplecticBall_iff_sq (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs, hm0] at hmB
    nlinarith [sq_nonneg ‖m.2‖]

/-- Strict positivity $0 < \|J_0\|_{U^\circ \to U}$ for $U = \mathrm{threeDisjointBallsOne}$. -/
theorem polarSymplecticOpNorm_threeDisjointBallsOne_pos :
    0 < polarSymplecticOpNorm threeDisjointBallsOne :=
  polarSymplecticOpNorm_pos isBounded_threeDisjointBallsOne zero_mem_interior_threeDisjointBallsOne

/-- Upper bound $\|J_0\|_{U^\circ \to U} \le 1/2$ for $U = \mathrm{threeDisjointBallsOne}$. -/
theorem polarSymplecticOpNorm_threeDisjointBallsOne_le_half :
    polarSymplecticOpNorm threeDisjointBallsOne ≤ 1 / 2 := by
  let E := EuclideanSpace ℝ (Fin 1)
  have hmem_two (a c : ℝ) (ha : a = 5 ∨ a = -5) (hc : c ^ 2 < 1) :
      (EuclideanSpace.single 0 a, EuclideanSpace.single 0 c) ∈ threeDisjointBallsOne := by
    rw [mem_threeDisjointBallsOne_iff, twoDisjointBallsOne_def]
    refine Or.inl ?_
    have hw : ((0 : E), EuclideanSpace.single 0 c) ∈ symplecticBall 1 1 := by
      rw [mem_symplecticBall_iff_sq zero_lt_one, norm_zero, zero_pow two_ne_zero, zero_add,
        PiLp.norm_single, Real.norm_eq_abs, sq_abs, one_pow]
      exact hc
    rcases ha with rfl | rfl
    · exact Or.inr ⟨(0, EuclideanSpace.single 0 c), hw, by ext i <;> simp⟩
    · refine Or.inl ⟨(0, EuclideanSpace.single 0 c), hw, ?_⟩
      ext i <;> (rw [Subsingleton.elim i 0]; simp)
  have hinner_pair (w : E × E) (a b : ℝ) :
      symplecticInner w (EuclideanSpace.single 0 a, EuclideanSpace.single 0 b) =
        a * w.1 0 + b * w.2 0 := by
    rw [symplecticInner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_one,
      Fin.sum_univ_one]
    simp
  have hw_bds {w : E × E} (hw : w ∈ symplecticPolar threeDisjointBallsOne) :
      |w.1 0| ≤ 1 / 5 ∧ |w.2 0| ≤ 5 / 4 := by
    rw [mem_symplecticPolar_iff] at hw
    have hp0 := hw _ (hmem_two 5 0 (Or.inl rfl) (by norm_num))
    have hm0 := hw _ (hmem_two (-5) 0 (Or.inr rfl) (by norm_num))
    have hpp := hw _ (hmem_two 5 (4 / 5) (Or.inl rfl) (by norm_num))
    have hmp := hw _ (hmem_two (-5) (4 / 5) (Or.inr rfl) (by norm_num))
    have hpm := hw _ (hmem_two 5 (-4 / 5) (Or.inl rfl) (by norm_num))
    have hmm := hw _ (hmem_two (-5) (-4 / 5) (Or.inr rfl) (by norm_num))
    simp only [hinner_pair, zero_mul, add_zero] at hp0 hm0 hpp hmp hpm hmm
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have h0P : (0 : E × E) ∈ symplecticPolar threeDisjointBallsOne :=
    mem_symplecticPolar_iff.mpr fun z _ ↦ by rw [symplecticInner_apply]; simp
  have h0_val : (0 : ℝ) = symplecticInner (AlmostComplexStructure.product E 0) 0 := by
    rw [AlmostComplexStructure.product_apply, symplecticInner_apply]; simp
  rw [polarSymplecticOpNorm_def]
  refine csSup_le ⟨0, 0, h0P, 0, h0P, h0_val⟩ ?_
  rintro _ ⟨u, hu, v, hv, rfl⟩
  obtain ⟨hu1, hu2⟩ := hw_bds hu
  obtain ⟨hv1, hv2⟩ := hw_bds hv
  rw [AlmostComplexStructure.product_apply, symplecticInner_apply, PiLp.inner_apply,
    PiLp.inner_apply, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [PiLp.neg_apply, RCLike.inner_apply, conj_trivial]
  have h1 : v.1 0 * -u.2 0 ≤ |u.2 0| * |v.1 0| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg, mul_comm])
  have h2 : v.2 0 * u.1 0 ≤ |u.1 0| * |v.2 0| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, mul_comm])
  have hp1 : |u.2 0| * |v.1 0| ≤ (5 / 4) * (1 / 5) :=
    mul_le_mul hu2 hv1 (abs_nonneg _) (by positivity)
  have hp2 : |u.1 0| * |v.2 0| ≤ (1 / 5) * (5 / 4) :=
    mul_le_mul hu1 hv2 (abs_nonneg _) (by positivity)
  linarith

/-- The Hofer–Zehnder capacity of `threeDisjointBallsOne` equals $\pi$. -/
theorem hoferZehnderCapacity_threeDisjointBallsOne :
    hoferZehnderCapacity 1 threeDisjointBallsOne = ENNReal.ofReal Real.pi := by
  have hπ₀ : Continuous
      (fun y : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ |y.1 0|) :=
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst).abs
  have hcl_two : closure twoDisjointBallsOne ⊆ {y | 4 ≤ |y.1 0|} :=
    closure_minimal (fun _ hy ↦ four_le_abs_fst_of_mem_twoDisjointBallsOne hy)
      (isClosed_le continuous_const hπ₀)
  have hcl_ball : closure (symplecticBall 1 (1 / 2)) ⊆ {y | |y.1 0| ≤ 1 / 2} :=
    closure_minimal (fun y hy ↦ by
      rw [mem_symplecticBall_iff_sq (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs] at hy
      have hsq : y.1 0 ^ 2 ≤ (1 / 2) ^ 2 := by linarith [sq_nonneg ‖y.2‖]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num)))
      (isClosed_le hπ₀ continuous_const)
  have hdisj : Disjoint (closure twoDisjointBallsOne) (closure (symplecticBall 1 (1 / 2))) :=
    Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
      have h₁ : 4 ≤ |y.1 0| := hcl_two hy₁
      have h₂ : |y.1 0| ≤ 1 / 2 := hcl_ball hy₂
      linarith
  rw [threeDisjointBallsOne_def, hoferZehnderCapacity_union_of_disjoint_closure
    isOpen_twoDisjointBallsOne (isOpen_symplecticBall 1 (1 / 2)) hdisj,
    hoferZehnderCapacity_twoDisjointBallsOne,
    hoferZehnderCapacity_symplecticBall (by norm_num)]
  exact max_eq_left (ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos]))

/-- **Convexity-sharpness witness for Akopyan–Karasev (under standard Lean axioms):** on the
origin-symmetric bounded open non-convex set `threeDisjointBallsOne` ($0 \in \mathrm{int}$), the
Hofer–Zehnder capacity satisfies
$c_{\mathrm{HZ}}(U) = \pi < 6 \le \frac{2 + 1/1}{\|J_0\|_{U^\circ \to U}}$, refuting the
Hofer–Zehnder Akopyan–Karasev lower bound without convexity. -/
theorem hoferZehnderCapacity_threeDisjointBallsOne_lt_akopyanKarasev :
    hoferZehnderCapacity 1 threeDisjointBallsOne <
      ENNReal.ofReal ((2 + 1 / (1 : ℝ)) / polarSymplecticOpNorm threeDisjointBallsOne) := by
  have hpos := polarSymplecticOpNorm_threeDisjointBallsOne_pos
  have hle := polarSymplecticOpNorm_threeDisjointBallsOne_le_half
  have hge6 : 6 ≤ (2 + 1 / (1 : ℝ)) / polarSymplecticOpNorm threeDisjointBallsOne :=
    (le_div_iff₀ hpos).mpr (by linarith)
  rw [hoferZehnderCapacity_threeDisjointBallsOne]
  exact lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith [Real.pi_lt_four]))
    (ENNReal.ofReal_le_ofReal hge6)

end AkopyanKarasevBaseAndSharpness

end PaperLib.Geometry.Symplectic
