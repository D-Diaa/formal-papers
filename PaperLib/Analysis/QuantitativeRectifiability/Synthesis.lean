module

public import PaperLib.Analysis.QuantitativeRectifiability.LayerPotential
public import PaperLib.Analysis.QuantitativeRectifiability.LipschitzGraph

import PaperLib.Analysis.QuantitativeRectifiability.AzzamSchul
import PaperLib.Analysis.QuantitativeRectifiability.DavidSemmes

/-!
# Unconditional Grand Codimension-One Quantitative Rectifiability Synthesis

This module unifies the Azzam–Schul $(\mathrm{BP})^2\mathrm{LG}$ and David–Semmes Big-Pieces,
discrete Littlewood–Paley, and codimension-one Riesz theorems (all proved under standard Lean
axioms) into unconditional all-dimension equivalences, geometric-to-analytic bridges, concrete
Euclidean model specializations, and qualitative countable rectifiability with Borel bi-Lipschitz
covers:

1. **Unconditional five-way and six-way codimension-one synthesis**:
   `MeasureTheory.IsADRegularSet.tfae_codimension_one`,
   `MeasureTheory.IsADRegularSet.tfae_codimension_one_six`, and
   `MeasureTheory.IsADRegularSet.tfae_codimension_one_of_two_le` establishing mutual equivalence
   across all $n \in \mathbb{N}$ and all depths $k \ge 2$ among uniform $n$-rectifiability,
   $(\mathrm{BP})^k\mathrm{LG}$, $\mathrm{BP}(\mathrm{UR})$, the discrete David–Semmes
   Littlewood–Paley bound, the vector Riesz off-set square-function bound, and all coordinate Riesz
   off-set square-function bounds on every $n$-ADR set $E \subseteq \mathbb{R}^{n+1}$.
2. **Direct harmonic-analytic equivalences and geometric-to-analytic bridges**: direct equivalence
   between discrete Littlewood–Paley and vector Riesz bounds on $n$-ADR sets
   (`MeasureTheory.IsADRegularSet.satisfiesDiscreteLittlewoodPaleyBound_iff_vectorRiesz`), direct
   analytic-to-geometric bridges from Littlewood–Paley and vector Riesz bounds to
   $(\mathrm{BP})^k\mathrm{LG}$ (`MeasureTheory.IsADRegularSet.hasIteratedBPLG_of_littlewoodPaley`,
   `MeasureTheory.IsADRegularSet.hasIteratedBPLG_of_vectorRiesz`), and direct upgrades from
   $(\mathrm{BP})^k\mathrm{LG}$ ($k \in \mathbb{N}$) to discrete Littlewood–Paley, vector Riesz,
   and coordinate Riesz bounds
   (`MeasureTheory.HasIteratedBPLG.satisfiesDiscreteLittlewoodPaleyBound`,
   `MeasureTheory.HasIteratedBPLG.satisfiesVectorRieszSquareFunctionBound`,
   `MeasureTheory.HasIteratedBPLG.satisfiesOffSetSquareFunctionBound_rieszCoordKernel`).
3. **Concrete all-dimension model specializations and qualitative rectifiability**: simultaneous
   six-way satisfaction for `MeasureTheory.parallelHyperplanePair` $n$ and horizontal hyperplanes
   `Set.range (fun u ↦ u.snocCoords t)` across every $n \in \mathbb{N}$, together with
   unconditional `TauCeti.CountablyRectifiable` and Borel bi-Lipschitz covers up to
   $\mathcal{H}^n$-null sets from any of the six equivalent synthesis conditions.

## Main declarations

* `MeasureTheory.IsADRegularSet.tfae_codimension_one`,
  `MeasureTheory.IsADRegularSet.tfae_codimension_one_of_two_le`,
  `MeasureTheory.IsADRegularSet.tfae_codimension_one_six`
* `MeasureTheory.IsADRegularSet.satisfiesDiscreteLittlewoodPaleyBound_iff_vectorRiesz`,
  `MeasureTheory.IsADRegularSet.hasIteratedBPLG_of_littlewoodPaley`,
  `MeasureTheory.IsADRegularSet.hasIteratedBPLG_of_vectorRiesz`,
  `MeasureTheory.HasIteratedBPLG.satisfiesDiscreteLittlewoodPaleyBound`,
  `MeasureTheory.HasIteratedBPLG.satisfiesVectorRieszSquareFunctionBound`,
  `MeasureTheory.HasIteratedBPLG.satisfiesOffSetSquareFunctionBound_rieszCoordKernel`
* `MeasureTheory.satisfiesDiscreteLittlewoodPaleyBound_parallelHyperplanePair`,
  `MeasureTheory.satisfiesVectorRieszSquareFunctionBound_parallelHyperplanePair`,
  `MeasureTheory.parallelHyperplanePair_synthesis_all_dim`,
  `MeasureTheory.hyperplaneSlice_synthesis_all_dim`
* `MeasureTheory.IsADRegularSet.countablyRectifiable_and_bilipschitz_cover_of_any`
-/

public section

open Set Metric MeasureTheory Measure
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Unconditional five-way and six-way codimension-one equivalences -/

section UnconditionalSynthesis

/-- **Unconditional grand five-way codimension-one equivalence.** For every dimension
$n \in \mathbb{N}$ and every $n$-dimensional Ahlfors–David regular set
$E \subseteq \mathbb{R}^{n+1}$, the following five conditions are mutually equivalent:
1. $E$ is uniformly $n$-rectifiable (`MeasureTheory.IsUniformlyRectifiableSet n E`);
2. $E$ satisfies $(\mathrm{BP})^2\mathrm{LG}$ (`MeasureTheory.HasIteratedBPLG n 2 E`);
3. $E$ satisfies the $n$-dimensional discrete David–Semmes Littlewood–Paley bound
   (`MeasureTheory.SatisfiesDiscreteLittlewoodPaleyBound n E`);
4. $E$ satisfies the $n$-dimensional vector Riesz off-set square-function bound
   (`MeasureTheory.SatisfiesVectorRieszSquareFunctionBound n E`);
5. $(E, K_{n,j})$ satisfies the $n$-dimensional off-set square-function bound for every coordinate
   index $j \in \{0, \dots, n\}$. -/
theorem IsADRegularSet.tfae_codimension_one {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSet n E) :
    List.TFAE
      [IsUniformlyRectifiableSet n E,
       HasIteratedBPLG n 2 E,
       SatisfiesDiscreteLittlewoodPaleyBound n E,
       SatisfiesVectorRieszSquareFunctionBound n E,
       ∀ j : Fin (n + 1), SatisfiesOffSetSquareFunctionBound n (rieszCoordKernel n j) E] := by
  tfae_have 1 ↔ 2 := isUniformlyRectifiableSet_iff_hasBP2LG
  tfae_have 1 ↔ 3 := hE.isUniformlyRectifiableSet_iff_discreteLittlewoodPaley
  tfae_have 1 ↔ 4 := hE.isUniformlyRectifiableSet_iff_vectorRieszSquareFunction
  tfae_have 4 ↔ 5 := hE.satisfiesVectorRieszSquareFunctionBound_iff_forall_coord
  tfae_finish

/-- **Unconditional grand six-way codimension-one equivalence at arbitrary depth $k \ge 2$.** For
every $n \in \mathbb{N}$, every depth $k \ge 2$, and every $n$-ADR set
$E \subseteq \mathbb{R}^{n+1}$, the following six conditions are mutually equivalent: uniform
$n$-rectifiability, $(\mathrm{BP})^k\mathrm{LG}$, $\mathrm{BP}(\mathrm{UR})$, the $n$-dimensional
discrete David–Semmes Littlewood–Paley bound, the $n$-dimensional vector Riesz off-set
square-function bound, and all coordinate Riesz off-set square-function bounds. -/
theorem IsADRegularSet.tfae_codimension_one_of_two_le {n k : ℕ} (hk : 2 ≤ k)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSet n E) :
    List.TFAE
      [IsUniformlyRectifiableSet n E,
       HasIteratedBPLG n k E,
       HasBigPiecesOfUR n E,
       SatisfiesDiscreteLittlewoodPaleyBound n E,
       SatisfiesVectorRieszSquareFunctionBound n E,
       ∀ j : Fin (n + 1), SatisfiesOffSetSquareFunctionBound n (rieszCoordKernel n j) E] := by
  tfae_have 1 ↔ 2 := isUniformlyRectifiableSet_iff_hasIteratedBPLG_of_two_le hk
  tfae_have 1 ↔ 3 := isUniformlyRectifiableSet_iff_hasBigPiecesOfUR
  tfae_have 1 ↔ 4 := hE.isUniformlyRectifiableSet_iff_discreteLittlewoodPaley
  tfae_have 1 ↔ 5 := hE.isUniformlyRectifiableSet_iff_vectorRieszSquareFunction
  tfae_have 5 ↔ 6 := hE.satisfiesVectorRieszSquareFunctionBound_iff_forall_coord
  tfae_finish

/-- **Unconditional grand six-way codimension-one equivalence at sharp depth $k = 2$.** -/
theorem IsADRegularSet.tfae_codimension_one_six {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSet n E) :
    List.TFAE
      [IsUniformlyRectifiableSet n E,
       HasIteratedBPLG n 2 E,
       HasBigPiecesOfUR n E,
       SatisfiesDiscreteLittlewoodPaleyBound n E,
       SatisfiesVectorRieszSquareFunctionBound n E,
       ∀ j : Fin (n + 1), SatisfiesOffSetSquareFunctionBound n (rieszCoordKernel n j) E] :=
  hE.tfae_codimension_one_of_two_le le_rfl

end UnconditionalSynthesis

/-! ### Direct harmonic-analytic equivalences and geometric-to-analytic bridges -/

section HarmonicAndGeometricBridges

/-- **Direct harmonic-analytic equivalence in codimension one.** On every $n$-ADR set
$E \subseteq \mathbb{R}^{n+1}$ ($n \in \mathbb{N}$), the $n$-dimensional discrete David–Semmes
Littlewood–Paley bound holds if and only if the $n$-dimensional vector Riesz off-set
square-function bound holds. -/
theorem IsADRegularSet.satisfiesDiscreteLittlewoodPaleyBound_iff_vectorRiesz {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSet n E) :
    SatisfiesDiscreteLittlewoodPaleyBound n E ↔ SatisfiesVectorRieszSquareFunctionBound n E :=
  hE.isUniformlyRectifiableSet_iff_discreteLittlewoodPaley.symm.trans
    hE.isUniformlyRectifiableSet_iff_vectorRieszSquareFunction

/-- Direct analytic-to-geometric bridge: for every $n \in \mathbb{N}$ and $k \ge 2$, every $n$-ADR
set $E \subseteq \mathbb{R}^{n+1}$ satisfying the discrete David–Semmes Littlewood–Paley bound
satisfies $(\mathrm{BP})^k\mathrm{LG}$. -/
theorem IsADRegularSet.hasIteratedBPLG_of_littlewoodPaley {n k : ℕ} (hk : 2 ≤ k)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSet n E)
    (hLP : SatisfiesDiscreteLittlewoodPaleyBound n E) : HasIteratedBPLG n k E :=
  (hE.isUniformlyRectifiableSet_of_discreteLittlewoodPaley hLP).hasIteratedBPLG_of_two_le hk

/-- Direct analytic-to-geometric bridge: for every $n \in \mathbb{N}$ and $k \ge 2$, every $n$-ADR
set $E \subseteq \mathbb{R}^{n+1}$ satisfying the vector Riesz off-set square-function bound
satisfies $(\mathrm{BP})^k\mathrm{LG}$. -/
theorem IsADRegularSet.hasIteratedBPLG_of_vectorRiesz {n k : ℕ} (hk : 2 ≤ k)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSet n E)
    (hR : SatisfiesVectorRieszSquareFunctionBound n E) : HasIteratedBPLG n k E :=
  (hE.isUniformlyRectifiableSet_of_vectorRiesz hR).hasIteratedBPLG_of_two_le hk

/-- Direct geometric-to-analytic bridge: for all $n, k \in \mathbb{N}$, every set
$E \subseteq \mathbb{R}^{n+1}$ satisfying $(\mathrm{BP})^k\mathrm{LG}$ satisfies the $n$-dimensional
discrete David–Semmes Littlewood–Paley bound. -/
theorem HasIteratedBPLG.satisfiesDiscreteLittlewoodPaleyBound {n k : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : HasIteratedBPLG n k E) :
    SatisfiesDiscreteLittlewoodPaleyBound n E :=
  hE.toIsUniformlyRectifiableSet.toSatisfiesDiscreteLittlewoodPaleyBound

/-- Direct geometric-to-analytic bridge: for all $n, k \in \mathbb{N}$, every set
$E \subseteq \mathbb{R}^{n+1}$ satisfying $(\mathrm{BP})^k\mathrm{LG}$ satisfies the $n$-dimensional
vector Riesz off-set square-function bound. -/
theorem HasIteratedBPLG.satisfiesVectorRieszSquareFunctionBound {n k : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : HasIteratedBPLG n k E) :
    SatisfiesVectorRieszSquareFunctionBound n E :=
  hE.toIsUniformlyRectifiableSet.toSatisfiesVectorRieszSquareFunctionBound

/-- Direct geometric-to-analytic bridge: for all $n, k \in \mathbb{N}$ and every coordinate
$j \in \{0, \dots, n\}$, every set $E \subseteq \mathbb{R}^{n+1}$ satisfying
$(\mathrm{BP})^k\mathrm{LG}$ satisfies the $n$-dimensional off-set square-function bound for the
coordinate Riesz kernel $K_{n,j}$. -/
theorem HasIteratedBPLG.satisfiesOffSetSquareFunctionBound_rieszCoordKernel {n k : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : HasIteratedBPLG n k E)
    (j : Fin (n + 1)) :
    SatisfiesOffSetSquareFunctionBound n (rieszCoordKernel n j) E :=
  hE.toIsUniformlyRectifiableSet.toSatisfiesOffSetSquareFunctionBound_rieszCoordKernel j

end HarmonicAndGeometricBridges

/-! ### Concrete all-dimension model specializations and qualitative rectifiability -/

section ConcreteModelsAndQualitative

/-- All-dimension discrete Littlewood–Paley specialization on `MeasureTheory.parallelHyperplanePair`
$n \subseteq \mathbb{R}^{n+1}$. -/
theorem satisfiesDiscreteLittlewoodPaleyBound_parallelHyperplanePair (n : ℕ) :
    SatisfiesDiscreteLittlewoodPaleyBound n (parallelHyperplanePair n) :=
  (isUniformlyRectifiableSet_parallelHyperplanePair n).toSatisfiesDiscreteLittlewoodPaleyBound

/-- All-dimension vector Riesz off-set square-function specialization on
`MeasureTheory.parallelHyperplanePair` $n \subseteq \mathbb{R}^{n+1}$. -/
theorem satisfiesVectorRieszSquareFunctionBound_parallelHyperplanePair (n : ℕ) :
    SatisfiesVectorRieszSquareFunctionBound n (parallelHyperplanePair n) :=
  (isUniformlyRectifiableSet_parallelHyperplanePair n).toSatisfiesVectorRieszSquareFunctionBound

/-- Concrete all-dimension six-way witness on `MeasureTheory.parallelHyperplanePair` $n$: for every
$n \in \mathbb{N}$, $P_n \subseteq \mathbb{R}^{n+1}$ simultaneously satisfies uniform
$n$-rectifiability, $(\mathrm{BP})^k\mathrm{LG}$ for all $k \ge 1$, $\mathrm{BP}(\mathrm{UR})$, the
discrete Littlewood–Paley bound, the vector Riesz bound, and all coordinate Riesz bounds. -/
theorem parallelHyperplanePair_synthesis_all_dim (n : ℕ) :
    IsUniformlyRectifiableSet n (parallelHyperplanePair n) ∧
      (∀ k : ℕ, 1 ≤ k → HasIteratedBPLG n k (parallelHyperplanePair n)) ∧
      HasBigPiecesOfUR n (parallelHyperplanePair n) ∧
      SatisfiesDiscreteLittlewoodPaleyBound n (parallelHyperplanePair n) ∧
      SatisfiesVectorRieszSquareFunctionBound n (parallelHyperplanePair n) ∧
      ∀ j : Fin (n + 1),
        SatisfiesOffSetSquareFunctionBound n (rieszCoordKernel n j) (parallelHyperplanePair n) := by
  have hUR := isUniformlyRectifiableSet_parallelHyperplanePair n
  refine ⟨hUR, fun k hk ↦ ?_, hUR.hasBigPiecesOfUR,
    hUR.toSatisfiesDiscreteLittlewoodPaleyBound, hUR.toSatisfiesVectorRieszSquareFunctionBound,
    fun j ↦ hUR.toSatisfiesOffSetSquareFunctionBound_rieszCoordKernel j⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => exact hasIteratedBPLG_one_iff.mpr (hasBPLG_parallelHyperplanePair n)
  | succ m ih => exact (ih (Nat.le_add_left 1 m)).succ_of_pos (Nat.le_add_left 1 m)

/-- Concrete all-dimension six-way witness on horizontal hyperplanes: for every $n \in \mathbb{N}$
and every height $t \in \mathbb{R}$, the hyperplane
$H_{n,t} = \{(u, t) : u \in \mathbb{R}^n\} \subseteq \mathbb{R}^{n+1}$ simultaneously satisfies
uniform $n$-rectifiability, $(\mathrm{BP})^k\mathrm{LG}$ for all $k \ge 1$,
$\mathrm{BP}(\mathrm{UR})$, the discrete Littlewood–Paley bound, the vector Riesz bound, and all
coordinate Riesz bounds. -/
theorem hyperplaneSlice_synthesis_all_dim (n : ℕ) (t : ℝ) :
    let H : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords t
    IsUniformlyRectifiableSet n H ∧
      (∀ k : ℕ, 1 ≤ k → HasIteratedBPLG n k H) ∧
      HasBigPiecesOfUR n H ∧
      SatisfiesDiscreteLittlewoodPaleyBound n H ∧
      SatisfiesVectorRieszSquareFunctionBound n H ∧
      ∀ j : Fin (n + 1), SatisfiesOffSetSquareFunctionBound n (rieszCoordKernel n j) H := by
  intro H
  have hBPLG : HasBPLG n H := by
    have hEq : H = {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = t} :=
      EuclideanSpace.range_snocCoords_const n t
    rw [hEq]
    exact ⟨_, _, _, (isRotatedLipschitzGraphWith_hyperplaneSlice n t 0).hasBPLGWith⟩
  have hUR : IsUniformlyRectifiableSet n H := hBPLG.isUniformlyRectifiableSet
  refine ⟨hUR, fun k hk ↦ ?_, hUR.hasBigPiecesOfUR,
    hUR.toSatisfiesDiscreteLittlewoodPaleyBound, hUR.toSatisfiesVectorRieszSquareFunctionBound,
    fun j ↦ hUR.toSatisfiesOffSetSquareFunctionBound_rieszCoordKernel j⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => exact hasIteratedBPLG_one_iff.mpr hBPLG
  | succ m ih => exact (ih (Nat.le_add_left 1 m)).succ_of_pos (Nat.le_add_left 1 m)

/-- **Unconditional qualitative countable rectifiability and Borel bi-Lipschitz cover from any of
the six codimension-one synthesis conditions.** Whenever an $n$-ADR set
$E \subseteq \mathbb{R}^{n+1}$ ($n \in \mathbb{N}$) satisfies any one of uniform
$n$-rectifiability, $(\mathrm{BP})^2\mathrm{LG}$, $\mathrm{BP}(\mathrm{UR})$, the discrete
Littlewood–Paley bound, the vector Riesz bound, or all coordinate Riesz bounds, $E$ is countably
$n$-rectifiable (`TauCeti.CountablyRectifiable n E`) and admits countably many Borel subsets
$A_i \subseteq \mathbb{R}^n$ and globally Lipschitz maps $f_i : \mathbb{R}^n \to \mathbb{R}^{n+1}$
with bi-Lipschitz restrictions covering $E$ up to an $\mathcal{H}^n$-null set. -/
theorem IsADRegularSet.countablyRectifiable_and_bilipschitz_cover_of_any {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSet n E)
    (hsyn : IsUniformlyRectifiableSet n E ∨
      HasIteratedBPLG n 2 E ∨
      HasBigPiecesOfUR n E ∨
      SatisfiesDiscreteLittlewoodPaleyBound n E ∨
      SatisfiesVectorRieszSquareFunctionBound n E ∨
      ∀ j : Fin (n + 1), SatisfiesOffSetSquareFunctionBound n (rieszCoordKernel n j) E) :
    TauCeti.CountablyRectifiable n E ∧
      ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin n)))
        (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))),
        (∀ i, MeasurableSet (A i)) ∧
        (∀ i, ∃ K L : ℝ≥0,
          LipschitzWith K (f i) ∧ AntilipschitzWith L ((A i).domRestrict (f i))) ∧
        μH[n] (E \ ⋃ i, f i '' A i) = 0 := by
  have hUR : IsUniformlyRectifiableSet n E := by
    rcases hsyn with h1 | h2 | h3 | h4 | h5 | h6
    · exact h1
    · exact h2.toIsUniformlyRectifiableSet
    · exact h3.isUniformlyRectifiableSet
    · exact hE.isUniformlyRectifiableSet_of_discreteLittlewoodPaley h4
    · exact hE.isUniformlyRectifiableSet_of_vectorRiesz h5
    · exact hE.isUniformlyRectifiableSet_of_vectorRiesz
        (hE.satisfiesVectorRieszSquareFunctionBound_iff_forall_coord.mpr h6)
  exact ⟨hUR.countablyRectifiable, hUR.exists_bilipschitz_cover_hausdorffMeasure⟩

end ConcreteModelsAndQualitative

end MeasureTheory
