module

public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri

/-!
# Shintani's Minuscule Hecke-Pieri Recurrence and Spherical Whittaker Uniqueness

Formalization of Shintani's (1976) minuscule Hecke-Pieri recurrence, the Iwahori-Matsumoto
unipotent coset-dimension modular cancellation identity, the coweight and Laurent dual Pieri
formulas, and the existence and uniqueness of normalized spherical Whittaker functions on
$\mathrm{GL}_n$:

* **Minuscule binary coweights, vertical strips, and coweight dual Pieri rule**:
  `indicatorCoweight`, `minusculeVectors`, `fundamentalCoweight`, `card_minusculeVectors`,
  `antitone_add_iff_exists_isVerticalStrip`, `isVerticalStrip_iff_exists_mem_minusculeVectors`,
  `esymm_mul_diagramSchurPoly_ofRowLensFin`, and `eval_esymm_mul_diagramSchurPoly_ofRowLensFin`.
* **Laurent coweight twist on $\mathbb{Z}^n$**: `schurWhittaker`, `shintaniLaurentEval`,
  `shintaniLaurentEval_natCast`, `shintaniLaurentEval_add_const`, and
  `eval_esymm_mul_shintaniLaurentEval`.
* **Minuscule Hecke coset dimension and modular half-density cancellation**: `weylTwoRho`,
  `oneZeroPairs`, `zeroOnePairs`, `cosetDim`, `modularHalfDensity`,
  `two_mul_cosetDim_eq_add_sum_weylTwoRho`, `cosetCard_mul_modularHalfDensity_eq`,
  `whittaker_eq_zero_of_not_antitone`, and `heckeCosetSum_modularHalfDensity_eq`.
* **Shintani's uniqueness theorem and explicit Schur-Whittaker formula**: `coweightPotential`,
  `coweightPotential_lt_fundamentalCoweight`, `exists_antitone_add_fundamentalCoweight_eq`,
  `IsShintaniPieriSol`, `IsLaurentPieriSol`, `existsUnique_isShintaniPieriSol`,
  `existsUnique_isLaurentPieriSol`, `not_unique_without_first_pieri`,
  `not_unique_without_second_pieri`, and explicit $\mathrm{GL}_2, \mathrm{GL}_3$ evaluations.

## References

- T. Shintani, *On an explicit formula for class-$1$ Whittaker functions on $\mathrm{GL}_n$ over
  $\mathfrak{P}$-adic fields*, Proc. Japan Acad. **52** (1976), 180--182.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter I, Sections 3 and 5.
-/

@[expose] public section

open Finset MvPolynomial

namespace Automorphic.ShintaniPieri

/-! ### 1. Minuscule binary coweights, vertical strips, and the coweight dual Pieri rule -/

/-- Binary coweight indicator $\mathbf{1}_S \in \{0, 1\}^n$ (`\label{def:af-sp-minuscule}`). -/
def indicatorCoweight {n : ℕ} (s : Finset (Fin n)) : Fin n → ℕ := fun i => if i ∈ s then 1 else 0

/-- Coordinate evaluation of `indicatorCoweight` (`\label{def:af-sp-minuscule}`). -/
@[simp] theorem indicatorCoweight_apply {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    indicatorCoweight s i = if i ∈ s then 1 else 0 := rfl

/-- The empty subset defines the zero coweight (`\label{def:af-sp-minuscule}`). -/
@[simp] theorem indicatorCoweight_empty (n : ℕ) : indicatorCoweight (∅ : Finset (Fin n)) = 0 :=
  funext fun _ => by simp [indicatorCoweight]

/-- The full subset defines the constant-one coweight (`\label{def:af-sp-minuscule}`). -/
@[simp] theorem indicatorCoweight_univ (n : ℕ) :
    indicatorCoweight (Finset.univ : Finset (Fin n)) = fun _ => 1 :=
  funext fun _ => by simp [indicatorCoweight]

/-- Every coordinate of `indicatorCoweight` is at most $1$ (`\label{def:af-sp-minuscule}`). -/
theorem indicatorCoweight_le_one {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    indicatorCoweight s i ≤ 1 := by
  rw [indicatorCoweight_apply]
  split_ifs with h
  · exact le_rfl
  · exact Nat.zero_le 1

/-- The sum of coordinates of `indicatorCoweight s` is `s.card` (`\label{def:af-sp-minuscule}`). -/
theorem sum_indicatorCoweight {n : ℕ} (s : Finset (Fin n)) :
    ∑ i : Fin n, indicatorCoweight s i = s.card := by
  simp only [indicatorCoweight_apply]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]

/-- `indicatorCoweight` is injective on `Finset (Fin n)` (`\label{def:af-sp-minuscule}`). -/
theorem indicatorCoweight_injective (n : ℕ) : Function.Injective (indicatorCoweight (n := n)) := by
  intro s t h
  ext i
  have hi := congrFun h i
  simp only [indicatorCoweight_apply] at hi
  by_cases hs : i ∈ s
  · simpa [hs] using hi.symm
  · simpa [hs] using hi

/-- Minuscule binary coweights $\varepsilon \in \{0, 1\}^n$ of degree $k$
(`\label{def:af-sp-minuscule}`). -/
def minusculeVectors (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.powersetCard k (Finset.univ : Finset (Fin n))).map
    ⟨indicatorCoweight, indicatorCoweight_injective n⟩

/-- Fundamental coweight $\omega_k$ on $\mathrm{Fin}\,n$ (`\label{def:af-sp-minuscule}`). -/
def fundamentalCoweight (n k : ℕ) : Fin n → ℕ := fun i => if (i : ℕ) < k then 1 else 0

/-- Coordinate formula for `fundamentalCoweight` (`\label{def:af-sp-minuscule}`). -/
@[simp] theorem fundamentalCoweight_apply (n k : ℕ) (i : Fin n) :
    fundamentalCoweight n k i = if (i : ℕ) < k then 1 else 0 := rfl

/-- At $k = 0$, the fundamental coweight is $0$ (`\label{def:af-sp-minuscule}`). -/
@[simp] theorem fundamentalCoweight_zero (n : ℕ) : fundamentalCoweight n 0 = 0 :=
  funext fun _ => by simp [fundamentalCoweight]

/-- Coordinate characterization of `minusculeVectors n k` (`\label{prop:af-sp-minuscule-basic}`). -/
@[scoped simp] theorem mem_minusculeVectors_iff {n k : ℕ} {ε : Fin n → ℕ} :
    ε ∈ minusculeVectors n k ↔ (∀ i, ε i ≤ 1) ∧ ∑ i, ε i = k := by
  rw [minusculeVectors, Finset.mem_map]
  refine ⟨?_, fun ⟨hle, hsum⟩ => ?_⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨indicatorCoweight_le_one s,
      (sum_indicatorCoweight s).trans (Finset.mem_powersetCard_univ.mp hs)⟩
  · let s : Finset (Fin n) := Finset.univ.filter fun i => ε i = 1
    have hind : indicatorCoweight s = ε := funext fun i => by
      have hi := hle i
      simp only [indicatorCoweight_apply, s, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : ε i = 1
      · simp [h1]
      · simp [h1]
        omega
    exact ⟨s, Finset.mem_powersetCard_univ.mpr (by rw [← sum_indicatorCoweight, hind, hsum]), hind⟩

/-- Binomial cardinality `#(minusculeVectors n k) = n.choose k`
(`\label{prop:af-sp-minuscule-basic}`). -/
@[scoped simp]
theorem card_minusculeVectors (n k : ℕ) : (minusculeVectors n k).card = n.choose k := by
  rw [minusculeVectors, Finset.card_map, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- At $k = 0$, `minusculeVectors n 0 = {0}` (`\label{prop:af-sp-minuscule-basic}`). -/
@[simp] theorem minusculeVectors_zero (n : ℕ) : minusculeVectors n 0 = {0} := by
  ext ε
  simp only [mem_minusculeVectors_iff, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    Finset.mem_singleton]
  exact ⟨fun ⟨_, h0⟩ => funext h0, fun h => h ▸ ⟨fun _ => Nat.zero_le 1, fun _ => rfl⟩⟩

/-- At $k = n$, `minusculeVectors n n = {fun _ => 1}` (`\label{prop:af-sp-minuscule-basic}`). -/
theorem minusculeVectors_self (n : ℕ) : minusculeVectors n n = {fun _ => 1} := by
  rw [minusculeVectors, show Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))]
  ext ε
  simp [indicatorCoweight_univ]

/-- For $k > n$, `minusculeVectors n k` is empty (`\label{prop:af-sp-minuscule-basic}`). -/
theorem minusculeVectors_eq_empty_of_lt {n k : ℕ} (h : n < k) : minusculeVectors n k = ∅ := by
  rw [minusculeVectors, Finset.map_eq_empty, Finset.powersetCard_eq_empty]
  simpa using h

/-- `fundamentalCoweight n k` is dominant (`Antitone`) (`\label{prop:af-sp-minuscule-basic}`). -/
theorem antitone_fundamentalCoweight (n k : ℕ) : Antitone (fundamentalCoweight n k) := by
  intro i j hij
  simp only [fundamentalCoweight_apply]
  by_cases hj : (j : ℕ) < k
  · have hi : (i : ℕ) < k := lt_of_le_of_lt hij hj
    simp [hj, hi]
  · simp [hj]

/-- Degree of `fundamentalCoweight n k` for $k \le n$ (`\label{prop:af-sp-minuscule-basic}`). -/
theorem sum_fundamentalCoweight {n k : ℕ} (hk : k ≤ n) :
    ∑ i : Fin n, fundamentalCoweight n k i = k := by
  simp only [fundamentalCoweight_apply]
  rw [Fin.sum_univ_eq_sum_range (fun m => if m < k then 1 else 0) n, ← Finset.sum_filter]
  have hsub : (Finset.range n).filter (fun m => m < k) = Finset.range k := Finset.ext fun m => by
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hsub, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- Membership `fundamentalCoweight n k ∈ minusculeVectors n k` for $k \le n$
(`\label{prop:af-sp-minuscule-basic}`). -/
theorem fundamentalCoweight_mem_minusculeVectors {n k : ℕ} (hk : k ≤ n) :
    fundamentalCoweight n k ∈ minusculeVectors n k := by
  refine mem_minusculeVectors_iff.mpr ⟨fun i => ?_, sum_fundamentalCoweight hk⟩
  simp only [fundamentalCoweight_apply]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le 1

/-- Schur polynomial of the $k$-th fundamental shape ($k \le n$)
(`\label{prop:af-sp-minuscule-basic}`). -/
theorem diagramSchurPoly_fundamentalCoweight {R : Type*} [CommSemiring R] {n k : ℕ} (hk : k ≤ n) :
    TauCeti.diagramSchurPoly n R
        (YoungDiagram.ofRowLensFin (fundamentalCoweight n k) (antitone_fundamentalCoweight n k)) =
      MvPolynomial.esymm (Fin n) R k := by
  set ω := YoungDiagram.ofRowLensFin (fundamentalCoweight n k) (antitone_fundamentalCoweight n k)
  have hrow : ω.rowLen 0 ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl]
      exact Nat.zero_le 1
    · rw [show ω.rowLen (⟨0, hn⟩ : Fin n) = fundamentalCoweight n k ⟨0, hn⟩ from
        YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, hn⟩, fundamentalCoweight_apply]
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le 1
  rw [TauCeti.diagramSchurPoly_eq_esymm_of_rowLen_le_one hrow,
    YoungDiagram.card_ofRowLensFin, sum_fundamentalCoweight hk]

/-- Superdiagonal adjacency criterion for non-dominance of $l + \varepsilon$ when $l$ is dominant
and $\varepsilon \in \{0, 1\}^{m+1}$ (`\label{lem:af-sp-vertical-strip}`). -/
theorem not_antitone_add_iff_exists_eq_and_zero_one {m : ℕ} {l ε : Fin (m + 1) → ℕ}
    (hl : Antitone l) (hε : ∀ i, ε i ≤ 1) :
    ¬ Antitone (l + ε) ↔
      ∃ i : Fin m, l i.castSucc = l i.succ ∧ ε i.castSucc = 0 ∧ ε i.succ = 1 := by
  rw [Fin.antitone_iff_succ_le, not_forall]
  refine exists_congr fun i => ?_
  simp only [Pi.add_apply, not_le]
  have hli : l i.succ ≤ l i.castSucc := hl (Fin.castSucc_le_succ i)
  have hε0 : ε i.castSucc ≤ 1 := hε i.castSucc
  have hε1 : ε i.succ ≤ 1 := hε i.succ
  omega

/-- Adding $\varepsilon \in \mathrm{minusculeVectors}\,n\,k$ to dominant $l$ preserves dominance
iff $l + \varepsilon$ gives the row lengths of a vertical $k$-strip over $\mathrm{ofRowLensFin}\,l$
inside $n$ rows (`\label{lem:af-sp-vertical-strip}`). -/
theorem antitone_add_iff_exists_isVerticalStrip {n k : ℕ} {l ε : Fin n → ℕ} (hl : Antitone l)
    (hε : ε ∈ minusculeVectors n k) :
    Antitone (l + ε) ↔
      ∃ μ : YoungDiagram,
        μ.IsVerticalStrip (YoungDiagram.ofRowLensFin l hl) ∧
          μ.colLen 0 ≤ n ∧
          μ.card = ∑ i, l i + k ∧
          ∀ i : Fin n, μ.rowLen i = l i + ε i := by
  constructor
  · intro hanti
    rw [minusculeVectors, Finset.mem_map] at hε
    rcases hε with ⟨s, hs, rfl⟩
    rw [Finset.mem_powersetCard_univ] at hs
    set ν := YoungDiagram.ofRowLensFin l hl
    have hfun : l + indicatorCoweight s = fun j : Fin n => ν.rowLen j + if j ∈ s then 1 else 0 := by
      ext j
      simp [ν, indicatorCoweight]
    have hT : Antitone fun j : Fin n => ν.rowLen j + if j ∈ s then 1 else 0 := by rwa [← hfun]
    refine ⟨YoungDiagram.ofRowLensFin (l + indicatorCoweight s) hanti, ?_,
      YoungDiagram.colLen_zero_ofRowLensFin_le _ hanti, ?_,
      fun i => YoungDiagram.rowLen_ofRowLensFin _ hanti i⟩
    · have heq : YoungDiagram.ofRowLensFin (l + indicatorCoweight s) hanti =
          YoungDiagram.ofRowLensFin (fun j : Fin n => ν.rowLen j + if j ∈ s then 1 else 0) hT := by
        congr 1
      rw [heq]
      exact YoungDiagram.isVerticalStrip_ofRowLensFin hT
        (YoungDiagram.colLen_zero_ofRowLensFin_le l hl)
    · rw [YoungDiagram.card_ofRowLensFin]
      simp only [Pi.add_apply, Finset.sum_add_distrib, sum_indicatorCoweight, hs]
  · rintro ⟨μ, _, _, _, hrow⟩ i j hij
    simp only [Pi.add_apply]
    rw [← hrow i, ← hrow j]
    exact μ.rowLen_anti i j hij

/-- Conversely, Young diagrams $\mu$ with at most $n$ rows forming a vertical $k$-strip over
$\mathrm{ofRowLensFin}\,l$ are precisely $\mathrm{ofRowLensFin}\,(l + \varepsilon)$ for dominant
shifts by $\varepsilon \in \mathrm{minusculeVectors}\,n\,k$ (`\label{lem:af-sp-vertical-strip}`). -/
theorem isVerticalStrip_iff_exists_mem_minusculeVectors {n k : ℕ} {l : Fin n → ℕ} (hl : Antitone l)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    (μ.IsVerticalStrip (YoungDiagram.ofRowLensFin l hl) ∧ μ.card = ∑ i, l i + k) ↔
      ∃ ε ∈ minusculeVectors n k, ∃ h : Antitone (l + ε),
        μ = YoungDiagram.ofRowLensFin (l + ε) h := by
  set ν := YoungDiagram.ofRowLensFin l hl
  constructor
  · rintro ⟨hstrip, hcard⟩
    let T := YoungDiagram.lengthenedRows n μ ν
    let ε := indicatorCoweight T
    have hcardT : T.card = k := by
      have h1 := hstrip.card_eq_add_card_lengthenedRows hμ
      rw [YoungDiagram.card_ofRowLensFin] at h1
      change μ.card = ∑ i, l i + T.card at h1
      omega
    have hεmem : ε ∈ minusculeVectors n k := mem_minusculeVectors_iff.mpr
      ⟨indicatorCoweight_le_one T, (sum_indicatorCoweight T).trans hcardT⟩
    have hfun : l + ε = fun j : Fin n => ν.rowLen j + if j ∈ T then 1 else 0 := by
      ext j
      simp [ν, ε, indicatorCoweight]
    have hanti : Antitone (l + ε) := by
      rw [hfun]
      exact hstrip.antitone_rowLen_add_ite
    refine ⟨ε, hεmem, hanti, (hstrip.ofRowLensFin_lengthenedRows hμ).symm.trans ?_⟩
    congr 1
    exact hfun.symm
  · rintro ⟨ε, hε, hanti, rfl⟩
    rcases (antitone_add_iff_exists_isVerticalStrip hl hε).mp hanti with
      ⟨μ', hstrip, hcol, hcard, hrow⟩
    have heq : YoungDiagram.ofRowLensFin (l + ε) hanti = μ' := by
      refine YoungDiagram.rowLen_injective (funext fun i => ?_)
      by_cases hi : i < n
      · exact (YoungDiagram.rowLen_ofRowLensFin _ hanti ⟨i, hi⟩).trans (hrow ⟨i, hi⟩).symm
      · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ hanti (Nat.not_lt.mp hi),
          YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans (Nat.not_lt.mp hi))]
    rw [heq]
    exact ⟨hstrip, hcard⟩

/-- **Polynomial coweight dual Pieri rule**: multiplying the Schur polynomial of dominant
$l \in \mathbb{N}^n$ by $e_k$ sums the Schur polynomials of dominant minuscule shifts
$l + \varepsilon$ (`\label{thm:af-sp-coweight-pieri}`). -/
theorem esymm_mul_diagramSchurPoly_ofRowLensFin {R : Type*} [CommSemiring R] {n : ℕ} (k : ℕ)
    (l : Fin n → ℕ) (hl : Antitone l) :
    MvPolynomial.esymm (Fin n) R k *
        TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin l hl) =
      ∑ ε ∈ minusculeVectors n k,
        if h : Antitone (l + ε) then
          TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin (l + ε) h)
        else 0 := by
  classical
  set ν := YoungDiagram.ofRowLensFin l hl
  rw [TauCeti.esymm_mul_diagramSchurPoly ν k]
  have hdrop :
      (∑ μ : (ν.card + k).Partition with (YoungDiagram.ofPartition μ).IsVerticalStrip ν,
          TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition μ)) =
        ∑ μ : (ν.card + k).Partition with
            ((YoungDiagram.ofPartition μ).IsVerticalStrip ν ∧
              (YoungDiagram.ofPartition μ).colLen 0 ≤ n),
          TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition μ) := by
    rw [← Finset.filter_filter,
      ← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun μ : (ν.card + k).Partition =>
          (YoungDiagram.ofPartition μ).IsVerticalStrip ν)
        (fun μ => (YoungDiagram.ofPartition μ).colLen 0 ≤ n)]
    have hz : (∑ μ ∈ (Finset.univ.filter (fun μ : (ν.card + k).Partition =>
        (YoungDiagram.ofPartition μ).IsVerticalStrip ν)).filter
        (fun μ => ¬ (YoungDiagram.ofPartition μ).colLen 0 ≤ n),
        TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition μ)) = 0 :=
      Finset.sum_eq_zero fun μ hμ =>
        TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen
          (Nat.lt_of_not_le (Finset.mem_filter.mp hμ).2)
    rw [hz, add_zero]
  rw [hdrop]
  let P : (Fin n → ℕ) → MvPolynomial (Fin n) R := fun ε =>
    if h : Antitone (l + ε) then
      TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin (l + ε) h)
    else 0
  change _ = ∑ ε ∈ minusculeVectors n k, P ε
  have hfilt : (∑ ε ∈ minusculeVectors n k, P ε) =
      ∑ ε ∈ (minusculeVectors n k).filter (fun ε => Antitone (l + ε)), P ε := by
    rw [← Finset.sum_filter_add_sum_filter_not (minusculeVectors n k) (fun ε => Antitone (l + ε))]
    have hz : ∑ ε ∈ (minusculeVectors n k).filter (fun ε => ¬ Antitone (l + ε)), P ε = 0 :=
      Finset.sum_eq_zero fun ε hε => by
        have hna := (Finset.mem_filter.mp hε).2
        simp [P, hna]
    rw [hz, add_zero]
  rw [hfilt]
  symm
  refine Finset.sum_bij
    (fun ε hε =>
      (YoungDiagram.ofRowLensFin (l + ε) (Finset.mem_filter.mp hε).2).toPartition (by
        rw [YoungDiagram.card_ofRowLensFin, YoungDiagram.card_ofRowLensFin]
        simp only [Pi.add_apply, Finset.sum_add_distrib,
          (mem_minusculeVectors_iff.mp (Finset.mem_filter.mp hε).1).2]))
    (fun ε hε => ?_) (fun ε₁ hε₁ ε₂ hε₂ heq => ?_) (fun μ hμ => ?_) (fun ε hε => ?_)
  · obtain ⟨hε_mem, hanti⟩ := Finset.mem_filter.mp hε
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [YoungDiagram.ofPartition_toPartition]
    have hiff := (isVerticalStrip_iff_exists_mem_minusculeVectors (k := k) hl
      (YoungDiagram.colLen_zero_ofRowLensFin_le (l + ε) hanti)).mpr ⟨ε, hε_mem, hanti, rfl⟩
    exact ⟨hiff.1, YoungDiagram.colLen_zero_ofRowLensFin_le (l + ε) hanti⟩
  · have hdiag := congrArg YoungDiagram.ofPartition heq
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition] at hdiag
    ext i
    have hi := congrArg (fun d : YoungDiagram => d.rowLen i) hdiag
    rw [YoungDiagram.rowLen_ofRowLensFin, YoungDiagram.rowLen_ofRowLensFin] at hi
    simp only [Pi.add_apply] at hi
    omega
  · obtain ⟨hstrip, hcol⟩ := (Finset.mem_filter.mp hμ).2
    have hcard : (YoungDiagram.ofPartition μ).card = ∑ i, l i + k := by
      rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofRowLensFin]
    obtain ⟨ε, hε_mem, hanti, hdiag⟩ :=
      (isVerticalStrip_iff_exists_mem_minusculeVectors hl hcol).mp ⟨hstrip, hcard⟩
    refine ⟨ε, Finset.mem_filter.mpr ⟨hε_mem, hanti⟩, ?_⟩
    refine YoungDiagram.ofPartition_injective ?_
    rw [YoungDiagram.ofPartition_toPartition, hdiag]
  · have hanti := (Finset.mem_filter.mp hε).2
    simp only [P, hanti, ↓reduceDIte, YoungDiagram.ofPartition_toPartition]

/-- **Evaluated coweight dual Pieri identity** for any commutative semiring $R$, parameters
$\alpha : \mathrm{Fin}\,n \to R$, and dominant $l \in \mathbb{N}^n$
(`\label{thm:af-sp-coweight-pieri}`). -/
theorem eval_esymm_mul_diagramSchurPoly_ofRowLensFin {R : Type*} [CommSemiring R] {n : ℕ}
    (α : Fin n → R) (k : ℕ) (l : Fin n → ℕ) (hl : Antitone l) :
    MvPolynomial.eval α (MvPolynomial.esymm (Fin n) R k) *
        MvPolynomial.eval α (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin l hl)) =
      ∑ ε ∈ minusculeVectors n k,
        if h : Antitone (l + ε) then
          MvPolynomial.eval α
            (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin (l + ε) h))
        else 0 := by
  rw [← map_mul, esymm_mul_diagramSchurPoly_ofRowLensFin k l hl, map_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  split_ifs with h
  · rfl
  · exact map_zero (MvPolynomial.eval α)

/-! ### 2. Laurent coweight twist and the dual Pieri identity on $\mathbb{Z}^n$ -/

/-- Normalized spherical Schur-Whittaker function on $\mathbb{N}^n$
(`\label{def:af-sp-schur-whittaker}`). -/
noncomputable def schurWhittaker {R : Type*} [CommSemiring R] {n : ℕ}
    (α : Fin n → R) (l : Fin n → ℕ) : R :=
  if hl : Antitone l then
    MvPolynomial.eval α (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin l hl))
  else 0

/-- Evaluation of `schurWhittaker` on a dominant coweight (`\label{def:af-sp-schur-whittaker}`). -/
@[simp] theorem schurWhittaker_of_antitone {R : Type*} [CommSemiring R] {n : ℕ}
    (α : Fin n → R) {l : Fin n → ℕ} (hl : Antitone l) :
    schurWhittaker α l =
      MvPolynomial.eval α (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin l hl)) := by
  simp [schurWhittaker, hl]

/-- Vanishing of `schurWhittaker` outside the dominant chamber
(`\label{def:af-sp-schur-whittaker}`). -/
@[simp] theorem schurWhittaker_of_not_antitone {R : Type*} [CommSemiring R] {n : ℕ}
    (α : Fin n → R) {l : Fin n → ℕ} (hl : ¬ Antitone l) :
    schurWhittaker α l = 0 := by simp [schurWhittaker, hl]

/-- Normalization `schurWhittaker α 0 = 1` (`\label{def:af-sp-schur-whittaker}`). -/
@[simp] theorem schurWhittaker_zero {R : Type*} [CommSemiring R] {n : ℕ} (α : Fin n → R) :
    schurWhittaker α 0 = 1 := by
  have h0 : Antitone (0 : Fin n → ℕ) := antitone_const
  have hbot : YoungDiagram.ofRowLensFin (0 : Fin n → ℕ) h0 = ⊥ :=
    YoungDiagram.rowLen_injective (funext fun i => by
      by_cases hi : i < n
      · simpa using YoungDiagram.rowLen_ofRowLensFin _ h0 ⟨i, hi⟩
      · simpa using YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ h0 (Nat.not_lt.mp hi))
  rw [schurWhittaker_of_antitone α h0, hbot, TauCeti.diagramSchurPoly_bot, map_one]

/-- `schurWhittaker` at $\omega_k$ ($k \le n$) equals $e_k(\alpha)$
(`\label{def:af-sp-schur-whittaker}`). -/
theorem schurWhittaker_fundamentalCoweight {R : Type*} [CommSemiring R] {n k : ℕ}
    (α : Fin n → R) (hk : k ≤ n) :
    schurWhittaker α (fundamentalCoweight n k) =
      MvPolynomial.eval α (MvPolynomial.esymm (Fin n) R k) := by
  rw [schurWhittaker_of_antitone α (antitone_fundamentalCoweight n k),
    diagramSchurPoly_fundamentalCoweight hk]

/-- Laurent spherical Schur-Whittaker function on $\mathbb{Z}^n$
(`\label{def:af-sp-schur-whittaker}`). -/
noncomputable def shintaniLaurentEval {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) (l : Fin n → ℤ) : R :=
  if hl : Antitone l then
    let d : TauCeti.DominantWeight n := ⟨l, hl⟩
    (((∏ i, α i) ^ d.detShift : Rˣ) : R) *
      MvPolynomial.eval (fun i => (α i : R)) (TauCeti.diagramSchurPoly n R d.detShiftShape)
  else 0

/-- Vanishing of `shintaniLaurentEval` on non-dominant integer coweights
(`\label{def:af-sp-schur-whittaker}`). -/
@[simp] theorem shintaniLaurentEval_of_not_antitone {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) {l : Fin n → ℤ} (hl : ¬ Antitone l) :
    shintaniLaurentEval α l = 0 := by simp [shintaniLaurentEval, hl]

/-- Compatibility of `shintaniLaurentEval` with `schurWhittaker` on $\mathbb{N}^n$
(`\label{thm:af-sp-laurent-pieri}`). -/
theorem shintaniLaurentEval_natCast {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) (l : Fin n → ℕ) :
    shintaniLaurentEval α (fun i => (l i : ℤ)) = schurWhittaker (fun i => (α i : R)) l := by
  by_cases hl : Antitone l
  · have hlz : Antitone (fun i : Fin n => (l i : ℤ)) := fun _ _ hij => Int.ofNat_le.mpr (hl hij)
    simp only [shintaniLaurentEval, hlz, ↓reduceDIte, schurWhittaker_of_antitone _ hl]
    set ν := YoungDiagram.ofRowLensFin l hl
    set d : TauCeti.DominantWeight n := ⟨fun i => (l i : ℤ), hlz⟩
    have hd_nonneg : 0 ≤ d.detShift :=
      (TauCeti.DominantWeight.isPolynomial_iff_zero_le_detShift d).mp
        ((TauCeti.DominantWeight.isPolynomial_def d).mpr fun i => Int.natCast_nonneg (l i))
    obtain ⟨c, hc⟩ : ∃ c : ℕ, d.detShift = (c : ℤ) :=
      ⟨d.detShift.toNat, (Int.toNat_of_nonneg hd_nonneg).symm⟩
    have hrow : ∀ j < n, ν.rowLen j = d.detShiftShape.rowLen j + c := fun j hj => by
      let jf : Fin n := ⟨j, hj⟩
      have h1 : ν.rowLen (jf : ℕ) = l jf := YoungDiagram.rowLen_ofRowLensFin l hl jf
      have h2 := TauCeti.DominantWeight.rowLen_detShiftShape d jf
      have hle := TauCeti.DominantWeight.detShift_le d jf
      change ν.rowLen (jf : ℕ) = d.detShiftShape.rowLen (jf : ℕ) + c
      rw [h1, h2]
      change l jf = ((l jf : ℤ) - d.detShift).toNat + c
      change d.detShift ≤ (l jf : ℤ) at hle
      omega
    rw [TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add R
        d.colLen_zero_detShiftShape_le (YoungDiagram.colLen_zero_ofRowLensFin_le l hl) hrow,
      hc, zpow_natCast, map_mul, map_pow, map_prod]
    simp only [eval_X, Units.val_pow_eq_pow_val, Units.coe_prod]
  · rw [shintaniLaurentEval_of_not_antitone α fun h => hl fun _ _ hij => Int.ofNat_le.mp (h hij),
      schurWhittaker_of_not_antitone _ hl]

/-- Normalization `shintaniLaurentEval α 0 = 1` (`\label{def:af-sp-schur-whittaker}`). -/
@[simp] theorem shintaniLaurentEval_zero {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → Rˣ) :
    shintaniLaurentEval α 0 = 1 := by
  rw [show (0 : Fin n → ℤ) = fun i => ((0 : Fin n → ℕ) i : ℤ) from rfl,
    shintaniLaurentEval_natCast, schurWhittaker_zero]

/-- Central determinant twist on $\mathbb{Z}^n$ (`\label{thm:af-sp-laurent-pieri}`). -/
theorem shintaniLaurentEval_add_const {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) (l : Fin n → ℤ) (m : ℤ) :
    shintaniLaurentEval α (fun i => l i + m) =
      (((∏ i, α i) ^ m : Rˣ) : R) * shintaniLaurentEval α l := by
  by_cases hl : Antitone l
  · have hlm : Antitone (fun i => l i + m) := fun i j hij => by
      have h := hl hij
      dsimp
      omega
    simp only [shintaniLaurentEval, hlm, hl, ↓reduceDIte]
    set d : TauCeti.DominantWeight n := ⟨l, hl⟩
    rw [show (⟨fun i => l i + m, hlm⟩ : TauCeti.DominantWeight n) = d.shift m from rfl,
      TauCeti.DominantWeight.detShiftShape_shift]
    cases n with
    | zero => simp
    | succ n =>
      rw [TauCeti.DominantWeight.detShift_shift, zpow_add, Units.val_mul]
      ring
  · rw [shintaniLaurentEval_of_not_antitone α
        (fun h => hl fun _ _ hij => le_of_add_le_add_right (h hij)),
      shintaniLaurentEval_of_not_antitone α hl, mul_zero]

/-- **Laurent coweight dual Pieri identity** on $\mathbb{Z}^n$
(`\label{thm:af-sp-laurent-pieri}`). -/
theorem eval_esymm_mul_shintaniLaurentEval {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) (k : ℕ) (l : Fin n → ℤ) (hl : Antitone l) :
    MvPolynomial.eval (fun i => (α i : R)) (MvPolynomial.esymm (Fin n) R k) *
        shintaniLaurentEval α l =
      ∑ ε ∈ minusculeVectors n k, shintaniLaurentEval α (fun i => l i + (ε i : ℤ)) := by
  let d : TauCeti.DominantWeight n := ⟨l, hl⟩
  let p : Fin n → ℕ := fun i => d.detShiftShape.rowLen i
  have hp : Antitone p := fun i j hij => d.detShiftShape.rowLen_anti i j hij
  have hl_eq : l = fun i => (p i : ℤ) + d.detShift :=
    funext fun i => (TauCeti.DominantWeight.natCast_rowLen_detShiftShape_add_detShift d i).symm
  have hl_val : shintaniLaurentEval α l =
      (((∏ i, α i) ^ d.detShift : Rˣ) : R) * schurWhittaker (fun i => (α i : R)) p := by
    conv_lhs => rw [hl_eq]
    rw [shintaniLaurentEval_add_const, shintaniLaurentEval_natCast]
  have hterm : ∀ ε : Fin n → ℕ, shintaniLaurentEval α (fun i => l i + (ε i : ℤ)) =
      (((∏ i, α i) ^ d.detShift : Rˣ) : R) * schurWhittaker (fun i => (α i : R)) (p + ε) :=
    fun ε => by
      have hfun : (fun i => l i + (ε i : ℤ)) = fun i => (((p + ε) i : ℕ) : ℤ) + d.detShift :=
        funext fun i => by
          rw [hl_eq]
          simp only [Pi.add_apply, Nat.cast_add]
          ring
      rw [hfun, shintaniLaurentEval_add_const, shintaniLaurentEval_natCast]
  have hpieri' : MvPolynomial.eval (fun i => (α i : R)) (MvPolynomial.esymm (Fin n) R k) *
      schurWhittaker (fun i => (α i : R)) p =
        ∑ ε ∈ minusculeVectors n k, schurWhittaker (fun i => (α i : R)) (p + ε) := by
    rw [schurWhittaker_of_antitone _ hp,
      eval_esymm_mul_diagramSchurPoly_ofRowLensFin (fun i => (α i : R)) k p hp]
    refine Finset.sum_congr rfl fun ε _ => ?_
    by_cases hanti : Antitone (p + ε)
    · simp [hanti, schurWhittaker_of_antitone]
    · simp [hanti, schurWhittaker_of_not_antitone]
  rw [hl_val, show MvPolynomial.eval (fun i => (α i : R)) (MvPolynomial.esymm (Fin n) R k) *
      ((((∏ i, α i) ^ d.detShift : Rˣ) : R) * schurWhittaker (fun i => (α i : R)) p) =
    (((∏ i, α i) ^ d.detShift : Rˣ) : R) *
      (MvPolynomial.eval (fun i => (α i : R)) (MvPolynomial.esymm (Fin n) R k) *
        schurWhittaker (fun i => (α i : R)) p) by ring, hpieri', Finset.mul_sum]
  exact Finset.sum_congr rfl fun ε _ => (hterm ε).symm

/-! ### 3. Shintani's minuscule Hecke coset filtering and modular cancellation -/

/-- Sum of positive roots $2\rho = (n - 1, n - 3, \dots, -(n - 1))$ on $\mathrm{Fin}\,n$
(`\label{def:af-sp-coset-modular}`). -/
def weylTwoRho (n : ℕ) (i : Fin n) : ℤ :=
  (n : ℤ) - 1 - 2 * (i : ℕ)

/-- Coordinate formula for `weylTwoRho` (`\label{def:af-sp-coset-modular}`). -/
@[simp] theorem weylTwoRho_apply (n : ℕ) (i : Fin n) :
    weylTwoRho n i = (n : ℤ) - 1 - 2 * (i : ℕ) := rfl

/-- `weylTwoRho` has trace zero across $\mathrm{Fin}\,n$ (`\label{def:af-sp-coset-modular}`). -/
theorem sum_weylTwoRho (n : ℕ) : ∑ i : Fin n, weylTwoRho n i = 0 := by
  have hrev := (Equiv.sum_comp Fin.revPerm (weylTwoRho n)).symm
  simp only [Fin.revPerm_apply] at hrev
  have hneg : ∀ i : Fin n, weylTwoRho n (Fin.rev i) = -weylTwoRho n i := fun i => by
    simp only [weylTwoRho_apply, Fin.val_rev]
    have hi : (i : ℕ) < n := i.isLt
    omega
  have h2 : 2 * ∑ i : Fin n, weylTwoRho n i = 0 := by
    calc 2 * ∑ i : Fin n, weylTwoRho n i
        = (∑ i : Fin n, weylTwoRho n i) + ∑ i : Fin n, weylTwoRho n (Fin.rev i) := by
          rw [← hrev]
          ring
      _ = ∑ i : Fin n, (weylTwoRho n i + weylTwoRho n (Fin.rev i)) := Finset.sum_add_distrib.symm
      _ = 0 := Finset.sum_eq_zero fun i _ => by
          rw [hneg i]
          ring
  omega

/-- Upper-triangular $(1, 0)$-pairs $\{(i, j) : i < j,\ \varepsilon_i = 1,\ \varepsilon_j = 0\}$
indexing free residue-field unipotent entries (`\label{def:af-sp-coset-modular}`). -/
def oneZeroPairs {n : ℕ} (ε : Fin n → ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ ε p.1 = 1 ∧ ε p.2 = 0

/-- Upper-triangular $(0, 1)$-pairs $\{(i, j) : i < j,\ \varepsilon_i = 0,\ \varepsilon_j = 1\}$
(`\label{def:af-sp-coset-modular}`). -/
def zeroOnePairs {n : ℕ} (ε : Fin n → ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ ε p.1 = 0 ∧ ε p.2 = 1

/-- Unipotent residue-field coset dimension $\#\mathrm{oneZeroPairs}(\varepsilon)$
(`\label{def:af-sp-coset-modular}`). -/
def cosetDim {n : ℕ} (ε : Fin n → ℕ) : ℕ :=
  (oneZeroPairs ε).card

/-- Unfolding formula for `cosetDim` (`\label{def:af-sp-coset-modular}`). -/
theorem cosetDim_def {n : ℕ} (ε : Fin n → ℕ) :
    cosetDim ε = (oneZeroPairs ε).card := rfl

/-- Borel modular half-density $\delta_B^{1/2}(\mathrm{diag}(\varpi^l)) =
(q^{1/2})^{-\sum_i (n - 1 - 2i) l_i}$ for $q^{1/2} \in R^\times$
(`\label{def:af-sp-coset-modular}`). -/
def modularHalfDensity {R : Type*} [CommRing R] {n : ℕ}
    (qHalf : Rˣ) (l : Fin n → ℤ) : R :=
  ((qHalf ^ (-∑ i : Fin n, weylTwoRho n i * l i) : Rˣ) : R)

/-- At $l = 0$, the modular half-density equals $1$ (`\label{def:af-sp-coset-modular}`). -/
@[simp] theorem modularHalfDensity_zero {R : Type*} [CommRing R] {n : ℕ} (qHalf : Rˣ) :
    modularHalfDensity qHalf (0 : Fin n → ℤ) = 1 := by
  simp [modularHalfDensity]

/-- Multiplicativity of the Borel modular half-density under coweight addition
(`\label{def:af-sp-coset-modular}`). -/
theorem modularHalfDensity_add {R : Type*} [CommRing R] {n : ℕ}
    (qHalf : Rˣ) (l m : Fin n → ℤ) :
    modularHalfDensity qHalf (l + m) =
      modularHalfDensity qHalf l * modularHalfDensity qHalf m := by
  simp only [modularHalfDensity, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [neg_add, zpow_add, Units.val_mul]

/-- Partition of ordered pairs with $(\varepsilon_i, \varepsilon_j) = (1, 0)$ into upper- and
lower-triangular pairs (`\label{thm:af-sp-modular-cancellation}`). -/
theorem card_oneZeroPairs_add_card_zeroOnePairs {n k : ℕ} {ε : Fin n → ℕ}
    (hε : ε ∈ minusculeVectors n k) :
    (oneZeroPairs ε).card + (zeroOnePairs ε).card = k * (n - k) := by
  obtain ⟨hle, hsum⟩ := mem_minusculeVectors_iff.mp hε
  let ones : Finset (Fin n) := Finset.univ.filter fun i => ε i = 1
  let zeros : Finset (Fin n) := Finset.univ.filter fun i => ε i = 0
  have hcard_ones : ones.card = k := by
    have hsum1 : ∑ i : Fin n, ε i = ones.card := by
      have heq : (∑ i : Fin n, ε i) = ∑ i : Fin n, if ε i = 1 then 1 else 0 :=
        Finset.sum_congr rfl fun i _ => by
          have hi := hle i
          by_cases h1 : ε i = 1
          · simp [h1]
          · simp [h1]
            omega
      rw [heq, ← Finset.sum_filter, Finset.card_eq_sum_ones]
    exact hsum1.symm.trans hsum
  have hpart : ones ∪ zeros = Finset.univ := Finset.ext fun i => by
    have hi := hle i
    simp only [ones, zeros, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    omega
  have hdisj : Disjoint ones zeros := Finset.disjoint_left.mpr fun i hi1 hi0 => by
    simp only [ones, zeros, Finset.mem_filter] at hi1 hi0
    omega
  have hcard_zeros : zeros.card = n - k := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hpart, Finset.card_univ, Fintype.card_fin, hcard_ones] at hu
    omega
  let lower : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => p.2 < p.1 ∧ ε p.1 = 1 ∧ ε p.2 = 0
  have hprod_eq : oneZeroPairs ε ∪ lower = ones ×ˢ zeros := Finset.ext fun ⟨i, j⟩ => by
    simp only [oneZeroPairs, lower, ones, zeros, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and]
    refine ⟨fun h => ?_, fun ⟨hi, hj⟩ => ?_⟩
    · rcases h with ⟨_, hi, hj⟩ | ⟨_, hi, hj⟩
      · exact ⟨hi, hj⟩
      · exact ⟨hi, hj⟩
    · rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inl ⟨hij, hi, hj⟩
      · omega
      · exact Or.inr ⟨hji, hi, hj⟩
  have hdisj_ul : Disjoint (oneZeroPairs ε) lower :=
    Finset.disjoint_left.mpr fun ⟨i, _⟩ h1 h2 => by
      simp only [oneZeroPairs, lower, Finset.mem_filter] at h1 h2
      exact absurd (lt_trans h1.2.1 h2.2.1) (lt_irrefl i)
  have hbij : lower.card = (zeroOnePairs ε).card :=
    Finset.card_bij (fun p _ => p.swap)
      (fun ⟨_, _⟩ hp => by
        simp only [lower, zeroOnePairs, Finset.mem_filter, Finset.mem_univ, true_and,
          Prod.swap_prod_mk] at hp ⊢
        exact ⟨hp.1, hp.2.2, hp.2.1⟩)
      (fun _ _ _ _ heq => by simpa using congrArg Prod.swap heq)
      (fun ⟨i, j⟩ hp => by
        simp only [lower, zeroOnePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨(j, i), ⟨hp.1, hp.2.2, hp.2.1⟩, rfl⟩)
  rw [← hbij, ← Finset.card_union_of_disjoint hdisj_ul, hprod_eq, Finset.card_product,
    hcard_ones, hcard_zeros]

private theorem sum_lt_sub_eq_sum_weylTwoRho {n : ℕ} (ε : Fin n → ℕ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        ((ε p.1 : ℤ) - (ε p.2 : ℤ))) = ∑ i : Fin n, weylTwoRho n i * (ε i : ℤ) := by
  let U : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ p ∈ U, (ε p.1 : ℤ)) = ∑ i : Fin n, ((n : ℤ) - 1 - (i : ℕ)) * (ε i : ℤ) := by
    dsimp only [U]
    rw [← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    have hfilter : (Finset.univ.filter fun j : Fin n => i < j) = Finset.Ioi i :=
      Finset.ext fun _ => by simp
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul]
    have hi : (i : ℕ) < n := i.isLt
    rw [show ((n - 1 - (i : ℕ) : ℕ) : ℤ) = (n : ℤ) - 1 - (i : ℕ) by omega]
  have h2 : (∑ p ∈ U, (ε p.2 : ℤ)) = ∑ j : Fin n, ((j : ℕ) : ℤ) * (ε j : ℤ) := by
    dsimp only [U]
    rw [← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    have hfilter : (Finset.univ.filter fun i : Fin n => i < j) = Finset.Iio j :=
      Finset.ext fun _ => by simp
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [weylTwoRho_apply]
    ring

private theorem sum_lt_sub_eq_card_sub_card {n : ℕ} {ε : Fin n → ℕ} (hle : ∀ i, ε i ≤ 1) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        ((ε p.1 : ℤ) - (ε p.2 : ℤ))) =
      ((oneZeroPairs ε).card : ℤ) - ((zeroOnePairs ε).card : ℤ) := by
  let U : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have hpoint : ∀ p ∈ U, ((ε p.1 : ℤ) - (ε p.2 : ℤ)) =
      (if p ∈ oneZeroPairs ε then (1 : ℤ) else 0) -
        (if p ∈ zeroOnePairs ε then (1 : ℤ) else 0) := fun p hp => by
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have h1 := hle p.1
    have h2 := hle p.2
    simp only [oneZeroPairs, zeroOnePairs, Finset.mem_filter, Finset.mem_univ, true_and, hp_lt]
    omega
  rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem]
  have hsub1 : U ∩ oneZeroPairs ε = oneZeroPairs ε := Finset.ext fun p => by
    simp only [U, oneZeroPairs, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hsub2 : U ∩ zeroOnePairs ε = zeroOnePairs ε := Finset.ext fun p => by
    simp only [U, zeroOnePairs, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  rw [hsub1, hsub2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    mul_one]

private theorem le_of_mem_minusculeVectors {n k : ℕ} {ε : Fin n → ℕ}
    (hε : ε ∈ minusculeVectors n k) : k ≤ n := by
  obtain ⟨hle, hsum⟩ := mem_minusculeVectors_iff.mp hε
  calc k = ∑ i : Fin n, ε i := hsum.symm
    _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun i _ => hle i
    _ = n := by simp

/-- **Exact combinatorial-modular identity for upper-triangular $(1, 0)$-coset dimension**:
$2\,\mathrm{cosetDim}(\varepsilon) = k(n - k) + \sum_{i=0}^{n-1} (n - 1 - 2i)\,\varepsilon_i$
(`\label{thm:af-sp-modular-cancellation}`). -/
theorem two_mul_cosetDim_eq_add_sum_weylTwoRho {n k : ℕ} {ε : Fin n → ℕ}
    (hε : ε ∈ minusculeVectors n k) :
    2 * (cosetDim ε : ℤ) =
      (k : ℤ) * ((n : ℤ) - (k : ℤ)) + ∑ i : Fin n, weylTwoRho n i * (ε i : ℤ) := by
  have hadd : ((oneZeroPairs ε).card : ℤ) + ((zeroOnePairs ε).card : ℤ) =
      (k : ℤ) * ((n : ℤ) - (k : ℤ)) := by
    rw [← Nat.cast_add, card_oneZeroPairs_add_card_zeroOnePairs hε, Nat.cast_mul,
      Nat.cast_sub (le_of_mem_minusculeVectors hε)]
  have hdiff : ((oneZeroPairs ε).card : ℤ) - ((zeroOnePairs ε).card : ℤ) =
      ∑ i : Fin n, weylTwoRho n i * (ε i : ℤ) :=
    (sum_lt_sub_eq_card_sub_card (mem_minusculeVectors_iff.mp hε).1).symm.trans
      (sum_lt_sub_eq_sum_weylTwoRho ε)
  rw [cosetDim_def]
  linear_combination hadd + hdiff

/-- Dual identity for $(0, 1)$-inversions on `minusculeVectors n k`
(`\label{thm:af-sp-modular-cancellation}`). -/
theorem two_mul_card_zeroOnePairs_eq_sub_sum_weylTwoRho {n k : ℕ} {ε : Fin n → ℕ}
    (hε : ε ∈ minusculeVectors n k) :
    2 * ((zeroOnePairs ε).card : ℤ) =
      (k : ℤ) * ((n : ℤ) - (k : ℤ)) - ∑ i : Fin n, weylTwoRho n i * (ε i : ℤ) := by
  have hsum_pairs : (cosetDim ε : ℤ) + ((zeroOnePairs ε).card : ℤ) =
      (k : ℤ) * ((n : ℤ) - (k : ℤ)) := by
    rw [cosetDim_def, ← Nat.cast_add, card_oneZeroPairs_add_card_zeroOnePairs hε, Nat.cast_mul,
      Nat.cast_sub (le_of_mem_minusculeVectors hε)]
  have htwo := two_mul_cosetDim_eq_add_sum_weylTwoRho hε
  linear_combination 2 * hsum_pairs - htwo

/-- **Shintani's modular coset cancellation theorem**: multiplying
$q^{\mathrm{cosetDim}(\varepsilon)}$ by $\delta_B^{1/2}(\varpi^\varepsilon)$ yields
$(q^{1/2})^{k(n - k)}$ (`\label{thm:af-sp-modular-cancellation}`). -/
theorem cosetCard_mul_modularHalfDensity_eq {R : Type*} [CommRing R] {n k : ℕ}
    (qHalf : Rˣ) {ε : Fin n → ℕ} (hε : ε ∈ minusculeVectors n k) :
    ((qHalf : R) ^ 2) ^ cosetDim ε * modularHalfDensity qHalf (fun i => (ε i : ℤ)) =
      (qHalf : R) ^ (k * (n - k)) := by
  have hexp : ((2 * cosetDim ε : ℕ) : ℤ) + (-∑ i : Fin n, weylTwoRho n i * (ε i : ℤ)) =
      ((k * (n - k) : ℕ) : ℤ) := by
    have htwo := two_mul_cosetDim_eq_add_sum_weylTwoRho hε
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (le_of_mem_minusculeVectors hε)]
    omega
  rw [modularHalfDensity, ← pow_mul]
  have hpow1 : (qHalf : R) ^ (2 * cosetDim ε) =
      ((qHalf ^ ((2 * cosetDim ε : ℕ) : ℤ) : Rˣ) : R) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
  have hpow2 : (qHalf : R) ^ (k * (n - k)) =
      ((qHalf ^ ((k * (n - k) : ℕ) : ℤ) : Rˣ) : R) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
  rw [hpow1, hpow2, ← Units.val_mul, ← zpow_add, hexp]

/-- **Non-dominant spherical Whittaker vanishing**: if $c - 1 \in R^\times$ satisfies
$c\,W(l) = W(l)$ whenever $l_i < l_{i+1}$, then $W$ vanishes outside the dominant chamber
(`\label{prop:af-sp-hecke-filtering}`). -/
theorem whittaker_eq_zero_of_not_antitone {R : Type*} [CommRing R] {m : ℕ}
    {W : (Fin (m + 1) → ℤ) → R} {c : R} (hc : IsUnit (c - 1))
    (hshift : ∀ (l : Fin (m + 1) → ℤ) (i : Fin m), l i.castSucc < l i.succ → c * W l = W l)
    {l : Fin (m + 1) → ℤ} (hl : ¬ Antitone l) :
    W l = 0 := by
  rw [Fin.antitone_iff_succ_le, not_forall] at hl
  rcases hl with ⟨i, hi⟩
  rw [not_le] at hi
  have heq : (c - 1) * W l = 0 := by
    calc
      (c - 1) * W l = c * W l - W l := (sub_mul c 1 (W l)).trans (by rw [one_mul])
      _ = 0 := sub_eq_zero.mpr (hshift l i hi)
  rcases hc with ⟨u, hu⟩
  rw [← hu] at heq
  exact (Units.mul_right_eq_zero u).mp heq

/-- **Minuscule Hecke coset reduction after Borel modular normalization**: for
$W(m) = \delta_B^{1/2}(\varpi^m)\,F(m)$, summing $q^{\mathrm{cosetDim}(\varepsilon)}$ times
$W(l + \varepsilon)$ factors out $\delta_B^{1/2}(\varpi^l)\,(q^{1/2})^{k(n - k)}$ uniformly
(`\label{prop:af-sp-hecke-filtering}`). -/
theorem heckeCosetSum_modularHalfDensity_eq {R : Type*} [CommRing R] {n k : ℕ}
    (qHalf : Rˣ) (F : (Fin n → ℤ) → R) (l : Fin n → ℤ) :
    (∑ ε ∈ minusculeVectors n k,
        ((qHalf : R) ^ 2) ^ cosetDim ε *
          (modularHalfDensity qHalf (fun i => l i + (ε i : ℤ)) *
            F (fun i => l i + (ε i : ℤ)))) =
      modularHalfDensity qHalf l * (qHalf : R) ^ (k * (n - k)) *
        ∑ ε ∈ minusculeVectors n k, F (fun i => l i + (ε i : ℤ)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε hε => ?_
  have hsplit : (fun i => l i + (ε i : ℤ)) = l + fun i => (ε i : ℤ) := rfl
  rw [hsplit, modularHalfDensity_add]
  calc
    ((qHalf : R) ^ 2) ^ cosetDim ε *
        ((modularHalfDensity qHalf l * modularHalfDensity qHalf (fun i => (ε i : ℤ))) *
          F (l + fun i => (ε i : ℤ)))
      = modularHalfDensity qHalf l *
          (((qHalf : R) ^ 2) ^ cosetDim ε * modularHalfDensity qHalf (fun i => (ε i : ℤ))) *
          F (l + fun i => (ε i : ℤ)) := by ring
    _ = modularHalfDensity qHalf l * (qHalf : R) ^ (k * (n - k)) *
          F (l + fun i => (ε i : ℤ)) := by
        rw [cosetCard_mul_modularHalfDensity_eq qHalf hε]

/-! ### 4. Shintani's uniqueness theorem and explicit Schur-Whittaker formula -/

/-- Weighted staircase potential $\Phi(l) = \sum_{i=0}^{n-1} (n - i)\,l_i$
(`\label{lem:af-sp-potential}`). -/
def coweightPotential {n : ℕ} (l : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, (n - (i : ℕ)) * l i

/-- `coweightPotential` vanishes at $0$ (`\label{lem:af-sp-potential}`). -/
@[simp] theorem coweightPotential_zero (n : ℕ) :
    coweightPotential (0 : Fin n → ℕ) = 0 := by
  simp [coweightPotential]

/-- Additivity of `coweightPotential` (`\label{lem:af-sp-potential}`). -/
theorem coweightPotential_add {n : ℕ} (l m : Fin n → ℕ) :
    coweightPotential (l + m) = coweightPotential l + coweightPotential m := by
  simp only [coweightPotential, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Uniform degree bound $\Phi(l) \le n \sum_i l_i$ (`\label{lem:af-sp-potential}`). -/
theorem coweightPotential_le_mul_sum {n : ℕ} (l : Fin n → ℕ) :
    coweightPotential l ≤ n * ∑ i : Fin n, l i := by
  rw [coweightPotential, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right (l i) (Nat.sub_le n i)

private theorem two_mul_sub_coweightPotential_eq_sum {n k : ℕ} (hk : k ≤ n) {ε : Fin n → ℕ}
    (hε : ε ∈ minusculeVectors n k) :
    2 * ((coweightPotential (fundamentalCoweight n k) : ℤ) - (coweightPotential ε : ℤ)) =
      ∑ i : Fin n,
        (2 * (k : ℤ) - 1 - 2 * (i : ℕ)) *
          ((fundamentalCoweight n k i : ℤ) - (ε i : ℤ)) := by
  obtain ⟨_, hsum_ε⟩ := mem_minusculeVectors_iff.mp hε
  have hsum_ω := sum_fundamentalCoweight hk
  have hdiff_zero : ∑ i : Fin n, ((fundamentalCoweight n k i : ℤ) - (ε i : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hsum_ω, hsum_ε, sub_self]
  have hcast : ∀ f : Fin n → ℕ,
      (coweightPotential f : ℤ) = ∑ i : Fin n, ((n : ℤ) - (i : ℕ)) * (f i : ℤ) := by
    intro f
    rw [coweightPotential, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt i.isLt)]
  rw [hcast, hcast, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hlin :
      (∑ i : Fin n,
          (2 * (k : ℤ) - 1 - 2 * (i : ℕ)) *
            ((fundamentalCoweight n k i : ℤ) - (ε i : ℤ))) =
        (∑ i : Fin n,
            2 * (((n : ℤ) - (i : ℕ)) * (fundamentalCoweight n k i : ℤ) -
              ((n : ℤ) - (i : ℕ)) * (ε i : ℤ))) +
          (2 * (k : ℤ) - 1 - 2 * (n : ℤ)) *
            ∑ i : Fin n, ((fundamentalCoweight n k i : ℤ) - (ε i : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hlin, hdiff_zero, mul_zero, add_zero]

private theorem summand_potential_nonneg {n k : ℕ} {ε : Fin n → ℕ} (hle : ∀ i, ε i ≤ 1)
    (i : Fin n) :
    0 ≤ (2 * (k : ℤ) - 1 - 2 * (i : ℕ)) *
      ((fundamentalCoweight n k i : ℤ) - (ε i : ℤ)) := by
  have hi_le : ε i ≤ 1 := hle i
  rw [fundamentalCoweight_apply]
  split_ifs with hik
  · have h1 : 0 ≤ 2 * (k : ℤ) - 1 - 2 * (i : ℕ) := by omega
    have h2 : 0 ≤ (1 : ℤ) - (ε i : ℤ) := by omega
    simpa using mul_nonneg h1 h2
  · have h1 : 2 * (k : ℤ) - 1 - 2 * (i : ℕ) ≤ 0 := by omega
    have h2 : (0 : ℤ) - (ε i : ℤ) ≤ 0 := by omega
    simpa using mul_nonneg_of_nonpos_of_nonpos h1 h2

/-- `fundamentalCoweight n k` maximizes `coweightPotential` across `minusculeVectors n k`
(`\label{lem:af-sp-potential}`). -/
theorem coweightPotential_le_fundamentalCoweight {n k : ℕ} (hk : k ≤ n) {ε : Fin n → ℕ}
    (hε : ε ∈ minusculeVectors n k) :
    coweightPotential ε ≤ coweightPotential (fundamentalCoweight n k) := by
  obtain ⟨hle, _⟩ := mem_minusculeVectors_iff.mp hε
  have hnonneg :
      0 ≤ 2 * ((coweightPotential (fundamentalCoweight n k) : ℤ) - (coweightPotential ε : ℤ)) := by
    rw [two_mul_sub_coweightPotential_eq_sum hk hε]
    exact Finset.sum_nonneg fun i _ => summand_potential_nonneg hle i
  omega

/-- Equality $\Phi(\varepsilon) = \Phi(\omega_k)$ on `minusculeVectors n k` holds iff
$\varepsilon = \omega_k$ (`\label{lem:af-sp-potential}`). -/
theorem coweightPotential_eq_fundamentalCoweight_iff {n k : ℕ} (hk : k ≤ n) {ε : Fin n → ℕ}
    (hε : ε ∈ minusculeVectors n k) :
    coweightPotential ε = coweightPotential (fundamentalCoweight n k) ↔
      ε = fundamentalCoweight n k := by
  refine ⟨fun heq => ?_, fun h => h ▸ rfl⟩
  obtain ⟨hle, _⟩ := mem_minusculeVectors_iff.mp hε
  have hsum0 :
      (∑ i : Fin n,
          (2 * (k : ℤ) - 1 - 2 * (i : ℕ)) *
            ((fundamentalCoweight n k i : ℤ) - (ε i : ℤ))) = 0 := by
    rw [← two_mul_sub_coweightPotential_eq_sum hk hε, heq, sub_self, mul_zero]
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => summand_potential_nonneg hle i)).mp hsum0
  ext i
  have hi0 := hall0 i (Finset.mem_univ i)
  have hnz : 2 * (k : ℤ) - 1 - 2 * (i : ℕ) ≠ 0 := by omega
  have hsub0 : (fundamentalCoweight n k i : ℤ) - (ε i : ℤ) = 0 :=
    (mul_eq_zero.mp hi0).resolve_left hnz
  omega

/-- Every $\varepsilon \ne \omega_k$ in `minusculeVectors n k` has strictly smaller
`coweightPotential` than $\omega_k$ (`\label{lem:af-sp-potential}`). -/
theorem coweightPotential_lt_fundamentalCoweight {n k : ℕ} (hk : k ≤ n) {ε : Fin n → ℕ}
    (hε : ε ∈ minusculeVectors n k) (hne : ε ≠ fundamentalCoweight n k) :
    coweightPotential ε < coweightPotential (fundamentalCoweight n k) :=
  lt_of_le_of_ne (coweightPotential_le_fundamentalCoweight hk hε)
    (fun heq => hne ((coweightPotential_eq_fundamentalCoweight_iff hk hε).mp heq))

/-- **Constant-maximum prefix decomposition** (`\label{lem:af-sp-potential}`). -/
theorem exists_antitone_add_fundamentalCoweight_eq {n : ℕ} {l : Fin n → ℕ}
    (hl : Antitone l) (hl0 : l ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ μ : Fin n → ℕ, Antitone μ ∧ μ + fundamentalCoweight n k = l := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h
    exact hl0 (Subsingleton.elim l 0)
  let i₀ : Fin n := ⟨0, hn⟩
  have hi₀_le : ∀ i : Fin n, i₀ ≤ i := fun i => Nat.zero_le (i : ℕ)
  have hmax_pos : 1 ≤ l i₀ := by
    by_contra hlt
    refine hl0 (funext fun i => ?_)
    have hle : l i ≤ l i₀ := hl (hi₀_le i)
    have h0 : (0 : Fin n → ℕ) i = 0 := rfl
    omega
  let S : Finset (Fin n) := Finset.univ.filter fun i => l i = l i₀
  let k : ℕ := S.card
  have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
  have hkn : k ≤ n := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
  have hdown : ∀ {a b : Fin n}, b ∈ S → a ≤ b → a ∈ S := fun {a b} hb hab => by
    have hb_eq : l b = l i₀ := (Finset.mem_filter.mp hb).2
    have h1 := hl hab
    have h2 := hl (hi₀_le a)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, by omega⟩
  have hmem_iff : ∀ i : Fin n, i ∈ S ↔ (i : ℕ) < k := fun i => by
    refine ⟨fun hiS => ?_, fun hik => ?_⟩
    · have hle_card := Finset.card_le_card
        (fun a ha => hdown hiS (Finset.mem_Iic.mp ha) : Finset.Iic i ⊆ S)
      rw [Fin.card_Iic] at hle_card
      change (i : ℕ) + 1 ≤ k at hle_card
      omega
    · by_contra hnot
      have hle_card := Finset.card_le_card (fun b hb => Finset.mem_Iio.mpr
        ((lt_or_ge b i).resolve_right fun hib => hnot (hdown hb hib)) : S ⊆ Finset.Iio i)
      rw [Fin.card_Iio] at hle_card
      change k ≤ (i : ℕ) at hle_card
      omega
  let μ : Fin n → ℕ := fun i => l i - fundamentalCoweight n k i
  have hadd : μ + fundamentalCoweight n k = l := funext fun i => by
    simp only [Pi.add_apply, μ, fundamentalCoweight_apply]
    split_ifs with hik
    · have hi_eq : l i = l i₀ := (Finset.mem_filter.mp ((hmem_iff i).mpr hik)).2
      omega
    · omega
  have hμ_anti : Antitone μ := fun i j hij => by
    have hij_val : (i : ℕ) ≤ (j : ℕ) := hij
    by_cases hjk : (j : ℕ) < k
    · have hik : (i : ℕ) < k := lt_of_le_of_lt hij_val hjk
      have hi_eq : l i = l i₀ := (Finset.mem_filter.mp ((hmem_iff i).mpr hik)).2
      have hj_eq : l j = l i₀ := (Finset.mem_filter.mp ((hmem_iff j).mpr hjk)).2
      simp only [μ, fundamentalCoweight_apply, hjk, hik, ↓reduceIte]
      omega
    · by_cases hik : (i : ℕ) < k
      · have hi_eq : l i = l i₀ := (Finset.mem_filter.mp ((hmem_iff i).mpr hik)).2
        have hj_ne : l j ≠ l i₀ := fun h => hjk ((hmem_iff j).mp
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
        have hj_le : l j ≤ l i₀ := hl (hi₀_le j)
        simp only [μ, fundamentalCoweight_apply, hjk, hik, ↓reduceIte]
        omega
      · simp only [μ, fundamentalCoweight_apply, hjk, hik, ↓reduceIte, Nat.sub_zero]
        exact hl hij
  exact ⟨k, hk1, hkn, μ, hμ_anti, hadd⟩

/-- **Shintani's minuscule Hecke-Pieri recurrence system** on effective coweights:
non-dominant vanishing, $F(0) = 1$, and the $n$ minuscule Pieri equations for $1 \le k \le n$
(`\label{def:af-sp-recurrence}`). -/
def IsShintaniPieriSol {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → R) (F : (Fin n → ℕ) → R) : Prop :=
  (∀ l : Fin n → ℕ, ¬ Antitone l → F l = 0) ∧
    F 0 = 1 ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ l : Fin n → ℕ, Antitone l →
      MvPolynomial.eval α (MvPolynomial.esymm (Fin n) R k) * F l =
        ∑ ε ∈ minusculeVectors n k, F (l + ε)

/-- Unfolding characterization of `IsShintaniPieriSol` (`\label{def:af-sp-recurrence}`). -/
theorem isShintaniPieriSol_iff {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → R) (F : (Fin n → ℕ) → R) :
    IsShintaniPieriSol α F ↔
      (∀ l : Fin n → ℕ, ¬ Antitone l → F l = 0) ∧
        F 0 = 1 ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ l : Fin n → ℕ, Antitone l →
          MvPolynomial.eval α (MvPolynomial.esymm (Fin n) R k) * F l =
            ∑ ε ∈ minusculeVectors n k, F (l + ε) :=
  Iff.rfl

/-- **Laurent Shintani-Pieri recurrence system** on $\mathbb{Z}^n$ for invertible Satake parameters
$\alpha : \mathrm{Fin}\,n \to R^\times$ (`\label{def:af-sp-recurrence}`). -/
def IsLaurentPieriSol {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) (F : (Fin n → ℤ) → R) : Prop :=
  (∀ l : Fin n → ℤ, ¬ Antitone l → F l = 0) ∧
    F 0 = 1 ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ l : Fin n → ℤ, Antitone l →
      MvPolynomial.eval (fun i => (α i : R)) (MvPolynomial.esymm (Fin n) R k) * F l =
        ∑ ε ∈ minusculeVectors n k, F (fun i => l i + (ε i : ℤ))

/-- Unfolding characterization of `IsLaurentPieriSol`
(`\label{def:af-sp-recurrence}`). -/
theorem isLaurentPieriSol_iff {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) (F : (Fin n → ℤ) → R) :
    IsLaurentPieriSol α F ↔
      (∀ l : Fin n → ℤ, ¬ Antitone l → F l = 0) ∧
        F 0 = 1 ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ l : Fin n → ℤ, Antitone l →
          MvPolynomial.eval (fun i => (α i : R)) (MvPolynomial.esymm (Fin n) R k) * F l =
            ∑ ε ∈ minusculeVectors n k, F (fun i => l i + (ε i : ℤ)) :=
  Iff.rfl

/-- **Shintani Existence Theorem**: `schurWhittaker α` satisfies `IsShintaniPieriSol α` for
every commutative ring $R$ and $\alpha : \mathrm{Fin}\,n \to R$ (`\label{thm:af-sp-uniqueness}`). -/
theorem isShintaniPieriSol_schurWhittaker {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → R) :
    IsShintaniPieriSol α (schurWhittaker α) := by
  refine ⟨fun l hl => schurWhittaker_of_not_antitone α hl, schurWhittaker_zero α, ?_⟩
  intro k _ _ l hl
  rw [schurWhittaker_of_antitone α hl, eval_esymm_mul_diagramSchurPoly_ofRowLensFin α k l hl]
  refine Finset.sum_congr rfl fun ε _ => ?_
  by_cases hanti : Antitone (l + ε)
  · simp [hanti, schurWhittaker_of_antitone]
  · simp [hanti, schurWhittaker_of_not_antitone]

/-- **Shintani Uniqueness Theorem**: any two solutions $F_1, F_2$ of `IsShintaniPieriSol α` are
identically equal (`\label{thm:af-sp-uniqueness}`). -/
theorem eq_of_isShintaniPieriSol {R : Type*} [CommRing R] {n : ℕ}
    {α : Fin n → R} {F₁ F₂ : (Fin n → ℕ) → R}
    (h₁ : IsShintaniPieriSol α F₁) (h₂ : IsShintaniPieriSol α F₂) :
    F₁ = F₂ := by
  obtain ⟨hvan₁, hzero₁, hpieri₁⟩ := h₁
  obtain ⟨hvan₂, hzero₂, hpieri₂⟩ := h₂
  have hmain : ∀ (d : ℕ) (p : ℕ) (l : Fin n → ℕ),
      ∑ i, l i = d → coweightPotential l = p → F₁ l = F₂ l := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih_deg =>
      intro p
      induction p using Nat.strong_induction_on with
      | _ p ih_pot =>
        intro l hdeg hpot
        by_cases hl : Antitone l
        · by_cases hl0 : l = 0
          · rw [hl0, hzero₁, hzero₂]
          · obtain ⟨k, hk1, hkn, μ, hμ_anti, hμ_eq⟩ :=
              exists_antitone_add_fundamentalCoweight_eq hl hl0
            have hdeg_μ : ∑ i, μ i < d := by
              have hsum_l : ∑ i, l i = ∑ i, μ i + k := by
                rw [← hμ_eq]
                simp only [Pi.add_apply, Finset.sum_add_distrib, sum_fundamentalCoweight hkn]
              omega
            have heq_μ : F₁ μ = F₂ μ := ih_deg (∑ i, μ i) hdeg_μ (coweightPotential μ) μ rfl rfl
            have hmem_ω : fundamentalCoweight n k ∈ minusculeVectors n k :=
              fundamentalCoweight_mem_minusculeVectors hkn
            have hp₁ := hpieri₁ k hk1 hkn μ hμ_anti
            have hp₂ := hpieri₂ k hk1 hkn μ hμ_anti
            rw [← Finset.add_sum_erase _ _ hmem_ω, hμ_eq] at hp₁ hp₂
            have herase :
                (∑ ε ∈ (minusculeVectors n k).erase (fundamentalCoweight n k), F₁ (μ + ε)) =
                  ∑ ε ∈ (minusculeVectors n k).erase (fundamentalCoweight n k), F₂ (μ + ε) := by
              refine Finset.sum_congr rfl fun ε hε_er => ?_
              obtain ⟨hne, hε_mem⟩ := Finset.mem_erase.mp hε_er
              have hdeg_με : ∑ i, (μ + ε) i = d := by
                rw [← hdeg, ← hμ_eq]
                simp only [Pi.add_apply, Finset.sum_add_distrib,
                  (mem_minusculeVectors_iff.mp hε_mem).2, sum_fundamentalCoweight hkn]
              have hpot_με : coweightPotential (μ + ε) < p := by
                rw [← hpot, ← hμ_eq, coweightPotential_add, coweightPotential_add]
                exact Nat.add_lt_add_left
                  (coweightPotential_lt_fundamentalCoweight hkn hε_mem hne) _
              exact ih_pot (coweightPotential (μ + ε)) hpot_με (μ + ε) hdeg_με rfl
            have heq_rhs :
                MvPolynomial.eval α (MvPolynomial.esymm (Fin n) R k) * F₁ μ =
                  MvPolynomial.eval α (MvPolynomial.esymm (Fin n) R k) * F₂ μ := by
              rw [heq_μ]
            rw [hp₁, hp₂, herase] at heq_rhs
            exact add_right_cancel heq_rhs
        · rw [hvan₁ l hl, hvan₂ l hl]
  ext l
  exact hmain (∑ i, l i) (coweightPotential l) l rfl rfl

/-- **Shintani Explicit Formula Theorem**: every solution $F$ of `IsShintaniPieriSol α`
coincides pointwise with `schurWhittaker α` (`\label{thm:af-sp-uniqueness}`). -/
theorem eq_schurWhittaker_of_isShintaniPieriSol {R : Type*} [CommRing R] {n : ℕ}
    {α : Fin n → R} {F : (Fin n → ℕ) → R} (hF : IsShintaniPieriSol α F)
    (l : Fin n → ℕ) :
    F l = schurWhittaker α l :=
  congrFun (eq_of_isShintaniPieriSol hF (isShintaniPieriSol_schurWhittaker α)) l

/-- **Unique solvability of Shintani's minuscule Hecke-Pieri system** on $\mathbb{N}^n$
(`\label{thm:af-sp-uniqueness}`). -/
theorem existsUnique_isShintaniPieriSol {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → R) :
    ∃! F : (Fin n → ℕ) → R, IsShintaniPieriSol α F :=
  ⟨schurWhittaker α, isShintaniPieriSol_schurWhittaker α,
    fun _ hF => eq_of_isShintaniPieriSol hF (isShintaniPieriSol_schurWhittaker α)⟩

/-- **Laurent Shintani Existence Theorem**: `shintaniLaurentEval α` satisfies
`IsLaurentPieriSol α` on $\mathbb{Z}^n$ (`\label{thm:af-sp-laurent-uniqueness}`). -/
theorem isLaurentPieriSol_shintaniLaurentEval {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) :
    IsLaurentPieriSol α (shintaniLaurentEval α) :=
  ⟨fun _ hl => shintaniLaurentEval_of_not_antitone α hl,
    shintaniLaurentEval_zero α,
    fun k _ _ l hl => eval_esymm_mul_shintaniLaurentEval α k l hl⟩

private theorem eval_esymm_self_eq_prod {R : Type*} [CommSemiring R] {n : ℕ}
    (α : Fin n → R) :
    MvPolynomial.eval α (MvPolynomial.esymm (Fin n) R n) = ∏ i : Fin n, α i := by
  have hp : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [MvPolynomial.esymm, hp, Finset.sum_singleton, map_prod]
  exact Finset.prod_congr rfl fun i _ => MvPolynomial.eval_X i

/-- **Laurent Shintani Uniqueness Theorem**: every solution $F$ of
`IsLaurentPieriSol α` equals `shintaniLaurentEval α` on $\mathbb{Z}^n$
(`\label{thm:af-sp-laurent-uniqueness}`). -/
theorem eq_shintaniLaurentEval_of_isLaurentPieriSol {R : Type*} [CommRing R] {n : ℕ}
    {α : Fin n → Rˣ} {F : (Fin n → ℤ) → R} (hF : IsLaurentPieriSol α F)
    (l : Fin n → ℤ) : F l = shintaniLaurentEval α l := by
  obtain ⟨hvan, hzero, hpieri⟩ := hF
  have hF_nat : IsShintaniPieriSol (fun i => (α i : R))
      (fun m : Fin n → ℕ => F (fun i => (m i : ℤ))) := by
    refine ⟨fun m hm => hvan _ fun h => hm fun _ _ hij => Int.ofNat_le.mp (h hij), hzero, ?_⟩
    intro k hk1 hkn m hm
    rw [hpieri k hk1 hkn (fun i => (m i : ℤ)) fun _ _ hij => Int.ofNat_le.mpr (hm hij)]
    exact Finset.sum_congr rfl fun ε _ => congrArg F (funext fun i => by simp [Pi.add_apply])
  have heq_nat : ∀ m : Fin n → ℕ,
      F (fun i => (m i : ℤ)) = shintaniLaurentEval α (fun i => (m i : ℤ)) := fun m => by
    rw [eq_schurWhittaker_of_isShintaniPieriSol hF_nat m, shintaniLaurentEval_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show l = fun i => ((0 : Fin 0 → ℕ) i : ℤ) from Subsingleton.elim _ _, heq_nat 0]
  · by_cases hl : Antitone l
    · have hshift_one : ∀ l' : Fin n → ℤ, Antitone l' →
          (((∏ i, α i : Rˣ) : R)) * F l' = F (fun i => l' i + 1) := fun l' hl' => by
        have hp := hpieri n hn le_rfl l' hl'
        rw [eval_esymm_self_eq_prod, ← Units.coe_prod, minusculeVectors_self,
          Finset.sum_singleton] at hp
        simpa using hp
      have hshift_nat : ∀ (c : ℕ) (l' : Fin n → ℤ), Antitone l' →
          (((∏ i, α i) ^ c : Rˣ) : R) * F l' = F (fun i => l' i + (c : ℤ)) := by
        intro c
        induction c with
        | zero =>
          intro l' _
          simp
        | succ c ih =>
          intro l' hl'
          have hl'c : Antitone (fun i => l' i + (c : ℤ)) := fun _ _ hij => by
            have h := hl' hij
            dsimp
            omega
          calc (((∏ i, α i) ^ (c + 1) : Rˣ) : R) * F l'
              = (((∏ i, α i : Rˣ) : R)) * ((((∏ i, α i) ^ c : Rˣ) : R) * F l') := by
                rw [pow_succ, Units.val_mul]
                ring
            _ = (((∏ i, α i : Rˣ) : R)) * F (fun i => l' i + (c : ℤ)) := by rw [ih l' hl']
            _ = F (fun i => (l' i + (c : ℤ)) + 1) := hshift_one _ hl'c
            _ = F (fun i => l' i + ((c + 1 : ℕ) : ℤ)) := congrArg F (funext fun i => by
                push_cast
                ring)
      let d : TauCeti.DominantWeight n := ⟨l, hl⟩
      let c : ℕ := (-d.detShift).toNat
      have hnonneg : ∀ i : Fin n, 0 ≤ l i + (c : ℤ) := fun i => by
        have hle : d.detShift ≤ l i := TauCeti.DominantWeight.detShift_le d i
        change d.detShift ≤ l i at hle
        dsimp [c]
        omega
      let m : Fin n → ℕ := fun i => (l i + (c : ℤ)).toNat
      have hm_eq : (fun i : Fin n => l i + (c : ℤ)) = fun i => (m i : ℤ) :=
        funext fun i => (Int.toNat_of_nonneg (hnonneg i)).symm
      have heq_mul : (((∏ i, α i) ^ c : Rˣ) : R) * F l =
          (((∏ i, α i) ^ c : Rˣ) : R) * shintaniLaurentEval α l := by
        rw [hshift_nat c l hl, hm_eq, heq_nat m, ← hm_eq,
          shintaniLaurentEval_add_const, zpow_natCast]
      exact (Units.mul_right_inj ((∏ i, α i) ^ c)).mp heq_mul
    · rw [hvan l hl, shintaniLaurentEval_of_not_antitone α hl]

/-- **Unique solvability of the Laurent Shintani-Pieri system** on $\mathbb{Z}^n$
(`\label{thm:af-sp-laurent-uniqueness}`). -/
theorem existsUnique_isLaurentPieriSol {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) :
    ∃! F : (Fin n → ℤ) → R, IsLaurentPieriSol α F :=
  ⟨shintaniLaurentEval α, isLaurentPieriSol_shintaniLaurentEval α,
    fun _ hF => funext (eq_shintaniLaurentEval_of_isLaurentPieriSol hF)⟩

/-! ### 5. Sharpness counterexamples and explicit $\mathrm{GL}_2, \mathrm{GL}_3$ witnesses -/

/-- Explicit $\mathrm{GL}_2$ counterexample family parameterized by $c \in R$ showing that omitting
$T_1$ ($k = 1$) destroys uniqueness while preserving non-dominant vanishing, $F(0) = 1$, and the
central $k = 2$ Pieri equation (`\label{prop:af-sp-sharpness}`). -/
def dropFirstPieriFamily {R : Type*} [CommRing R]
    (α : Fin 2 → R) (c : R) (l : Fin 2 → ℕ) : R :=
  if l 0 < l 1 then 0
  else if l 0 = l 1 then (α 0 * α 1) ^ l 1
  else (α 0 * α 1) ^ l 1 * c

private theorem eval_esymm_fin_two_one {R : Type*} [CommSemiring R] (α : Fin 2 → R) :
    MvPolynomial.eval α (MvPolynomial.esymm (Fin 2) R 1) = α 0 + α 1 := by
  have h1 : Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)) = {{0}, {1}} := by decide
  rw [MvPolynomial.esymm, h1]
  simp (config := { decide := true })

private theorem eval_esymm_fin_two_two {R : Type*} [CommSemiring R] (α : Fin 2 → R) :
    MvPolynomial.eval α (MvPolynomial.esymm (Fin 2) R 2) = α 0 * α 1 := by
  rw [eval_esymm_self_eq_prod, Fin.prod_univ_two]

private theorem eq_of_forall_fin {n : ℕ} {α : Type*} {f g : Fin n → α}
    (h : ∀ i, f i = g i) : f = g :=
  funext h

/-- `dropFirstPieriFamily α c` satisfies non-dominant vanishing, $F(0) = 1$, and the $k = 2$
Pieri equation on $\mathrm{GL}_2$, with value $c$ at $![1, 0]$ (`\label{prop:af-sp-sharpness}`). -/
theorem dropFirstPieriFamily_spec {R : Type*} [CommRing R] (α : Fin 2 → R) (c : R) :
    (∀ l : Fin 2 → ℕ, ¬ Antitone l → dropFirstPieriFamily α c l = 0) ∧
      dropFirstPieriFamily α c 0 = 1 ∧
      (∀ l : Fin 2 → ℕ, Antitone l →
        MvPolynomial.eval α (MvPolynomial.esymm (Fin 2) R 2) * dropFirstPieriFamily α c l =
          ∑ ε ∈ minusculeVectors 2 2, dropFirstPieriFamily α c (l + ε)) ∧
      dropFirstPieriFamily α c ![1, 0] = c := by
  refine ⟨fun l hl => ?_, by simp [dropFirstPieriFamily], fun l hl => ?_,
    by simp [dropFirstPieriFamily]⟩
  · have hlt : l 0 < l 1 := by
      by_contra hle
      refine hl (Fin.antitone_iff_succ_le.mpr fun i => ?_)
      fin_cases i
      change l 1 ≤ l 0
      omega
    simp [dropFirstPieriFamily, hlt]
  · have hle : l 1 ≤ l 0 := hl (by decide : (0 : Fin 2) ≤ 1)
    rw [eval_esymm_fin_two_two, minusculeVectors_self, Finset.sum_singleton]
    have hnot_lt1 : ¬ l 0 < l 1 := by omega
    have hnot_lt2 : ¬ l 0 + 1 < l 1 + 1 := by omega
    by_cases heq : l 0 = l 1
    · simp only [dropFirstPieriFamily, Pi.add_apply, heq, lt_self_iff_false, ↓reduceIte]
      ring
    · have hne' : l 0 + 1 ≠ l 1 + 1 := by omega
      simp only [dropFirstPieriFamily, Pi.add_apply, hnot_lt1, hnot_lt2, heq, hne', ↓reduceIte]
      ring

/-- **Sharpness of $k = 1$ ($e_1$)**: over every nontrivial commutative ring $R$, omitting the
$k = 1$ Pieri equation on $\mathrm{GL}_2$ admits a solution distinct from `schurWhittaker α`
(`\label{prop:af-sp-sharpness}`). -/
theorem not_unique_without_first_pieri {R : Type*} [CommRing R] [Nontrivial R] (α : Fin 2 → R) :
    ∃ F : (Fin 2 → ℕ) → R, F ≠ schurWhittaker α ∧ (∀ l : Fin 2 → ℕ, ¬ Antitone l → F l = 0) ∧
      F 0 = 1 ∧ ∀ l : Fin 2 → ℕ, Antitone l →
        MvPolynomial.eval α (MvPolynomial.esymm (Fin 2) R 2) * F l =
          ∑ ε ∈ minusculeVectors 2 2, F (l + ε) := by
  obtain ⟨hvan, h0, hp2, hval⟩ := dropFirstPieriFamily_spec α (α 0 + α 1 + 1)
  refine ⟨dropFirstPieriFamily α (α 0 + α 1 + 1), fun heq => ?_, hvan, h0, hp2⟩
  have h10 := congrFun heq ![1, 0]
  rw [hval, show (![1, 0] : Fin 2 → ℕ) = fundamentalCoweight 2 1 from eq_of_forall_fin (by decide),
    schurWhittaker_fundamentalCoweight α (by decide : 1 ≤ 2), eval_esymm_fin_two_one] at h10
  exact one_ne_zero (by linear_combination h10 : (1 : R) = 0)

/-- **Sharpness of $k = 2$ ($e_2$)**: when $\alpha_0 \alpha_1 \ne 0$, omitting the $k = 2$ Pieri
equation on $\mathrm{GL}_2$ admits a solution distinct from `schurWhittaker α`
(`\label{prop:af-sp-sharpness}`). -/
theorem not_unique_without_second_pieri {R : Type*} [CommRing R] {α : Fin 2 → R}
    (hprod : α 0 * α 1 ≠ 0) :
    ∃ F : (Fin 2 → ℕ) → R, F ≠ schurWhittaker α ∧ (∀ l : Fin 2 → ℕ, ¬ Antitone l → F l = 0) ∧
      F 0 = 1 ∧ ∀ l : Fin 2 → ℕ, Antitone l →
        MvPolynomial.eval α (MvPolynomial.esymm (Fin 2) R 1) * F l =
          ∑ ε ∈ minusculeVectors 2 1, F (l + ε) := by
  let β : Fin 2 → R := ![α 0 + α 1, 0]
  obtain ⟨hvan, h0, hpieri⟩ := isShintaniPieriSol_schurWhittaker β
  refine ⟨schurWhittaker β, fun heq => ?_, hvan, h0, fun l hl => ?_⟩
  · have h11 := congrFun heq ![1, 1]
    rw [show (![1, 1] : Fin 2 → ℕ) = fundamentalCoweight 2 2 from eq_of_forall_fin (by decide),
      schurWhittaker_fundamentalCoweight β le_rfl, schurWhittaker_fundamentalCoweight α le_rfl,
      eval_esymm_fin_two_two, eval_esymm_fin_two_two] at h11
    simp only [β, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero] at h11
    exact hprod h11.symm
  · have he1 : α 0 + α 1 = MvPolynomial.eval β (MvPolynomial.esymm (Fin 2) R 1) := by
      rw [eval_esymm_fin_two_one]
      simp [β]
    rw [eval_esymm_fin_two_one, he1]
    exact hpieri 1 le_rfl (by decide) l hl

/-- Explicit $\mathrm{GL}_2$ evaluation `schurWhittaker α ![1, 0] = α 0 + α 1`
(`\label{prop:af-sp-concrete-witnesses}`). -/
theorem schurWhittaker_fin_two_one_zero {R : Type*} [CommRing R] (α : Fin 2 → R) :
    schurWhittaker α ![1, 0] = α 0 + α 1 := by
  rw [show (![1, 0] : Fin 2 → ℕ) = fundamentalCoweight 2 1 from eq_of_forall_fin (by decide),
    schurWhittaker_fundamentalCoweight α (by decide : 1 ≤ 2), eval_esymm_fin_two_one]

/-- Explicit $\mathrm{GL}_2$ evaluation `schurWhittaker α ![1, 1] = α 0 * α 1`
(`\label{prop:af-sp-concrete-witnesses}`). -/
theorem schurWhittaker_fin_two_one_one {R : Type*} [CommRing R] (α : Fin 2 → R) :
    schurWhittaker α ![1, 1] = α 0 * α 1 := by
  rw [show (![1, 1] : Fin 2 → ℕ) = fundamentalCoweight 2 2 from eq_of_forall_fin (by decide),
    schurWhittaker_fundamentalCoweight α le_rfl, eval_esymm_fin_two_two]

/-- Explicit $\mathrm{GL}_2$ symmetric-square evaluation
`schurWhittaker α ![2, 0] = α 0 ^ 2 + α 0 * α 1 + α 1 ^ 2`
(`\label{prop:af-sp-concrete-witnesses}`). -/
theorem schurWhittaker_fin_two_two_zero {R : Type*} [CommRing R] (α : Fin 2 → R) :
    schurWhittaker α ![2, 0] = α 0 ^ 2 + α 0 * α 1 + α 1 ^ 2 := by
  have hp := (isShintaniPieriSol_schurWhittaker α).2.2 1 le_rfl (by decide) ![1, 0] (by decide)
  have hmv : minusculeVectors 2 1 =
      {indicatorCoweight ({0} : Finset (Fin 2)), indicatorCoweight ({1} : Finset (Fin 2))} := by
    have hp1 : Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)) = {{0}, {1}} := by decide
    rw [minusculeVectors, hp1]
    ext ε
    simp
  have hne : indicatorCoweight ({0} : Finset (Fin 2)) ≠
      indicatorCoweight ({1} : Finset (Fin 2)) :=
    ne_of_apply_ne (fun f => f 0) (by decide)
  have hs1 : (![1, 0] : Fin 2 → ℕ) + indicatorCoweight ({0} : Finset (Fin 2)) = ![2, 0] :=
    eq_of_forall_fin (by decide)
  have hs2 : (![1, 0] : Fin 2 → ℕ) + indicatorCoweight ({1} : Finset (Fin 2)) = ![1, 1] :=
    eq_of_forall_fin (by decide)
  rw [eval_esymm_fin_two_one, schurWhittaker_fin_two_one_zero, hmv,
    Finset.sum_pair hne, hs1, hs2, schurWhittaker_fin_two_one_one] at hp
  linear_combination -hp

/-- Explicit contragredient $\mathrm{GL}_2$ Laurent Whittaker evaluation
`shintaniLaurentEval α ![0, -1] = (α 0)⁻¹ + (α 1)⁻¹` (`\label{prop:af-sp-concrete-witnesses}`). -/
theorem shintaniLaurentEval_fin_two_zero_neg_one {R : Type*} [CommRing R] (α : Fin 2 → Rˣ) :
    shintaniLaurentEval α ![0, -1] = (((α 0)⁻¹ : Rˣ) : R) + (((α 1)⁻¹ : Rˣ) : R) := by
  have hshift : (![0, -1] : Fin 2 → ℤ) =
      fun i => (((![1, 0] : Fin 2 → ℕ) i : ℤ) + (-1 : ℤ)) := eq_of_forall_fin (by decide)
  rw [hshift, shintaniLaurentEval_add_const, shintaniLaurentEval_natCast,
    schurWhittaker_fin_two_one_zero]
  simp only [Fin.prod_univ_two, zpow_neg_one]
  have hu1 : (α 0 * α 1)⁻¹ * α 0 = (α 1)⁻¹ := by
    rw [mul_inv, mul_right_comm, inv_mul_cancel, one_mul]
  have hu2 : (α 0 * α 1)⁻¹ * α 1 = (α 0)⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel, mul_one]
  rw [mul_add, ← Units.val_mul, ← Units.val_mul, hu1, hu2, add_comm]

/-- Explicit $\mathrm{GL}_3$ adjoint-coweight evaluation at $![2, 1, 0]$
(`\label{prop:af-sp-concrete-witnesses}`). -/
theorem schurWhittaker_fin_three_adjoint {R : Type*} [CommRing R] (α : Fin 3 → R) :
    schurWhittaker α ![2, 1, 0] =
      (α 0 + α 1 + α 2) * (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) - α 0 * α 1 * α 2 := by
  have he1 : MvPolynomial.eval α (MvPolynomial.esymm (Fin 3) R 1) = α 0 + α 1 + α 2 := by
    rw [MvPolynomial.esymm,
      show Finset.powersetCard 1 (Finset.univ : Finset (Fin 3)) = {{0}, {1}, {2}} by decide]
    simp (config := { decide := true }) only [Finset.sum_insert, Finset.prod_singleton,
      Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, map_add, eval_X]
    ring
  have he2 : MvPolynomial.eval α (MvPolynomial.esymm (Fin 3) R 2) =
      α 0 * α 1 + α 0 * α 2 + α 1 * α 2 := by
    rw [MvPolynomial.esymm, show Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) =
      {{0, 1}, {0, 2}, {1, 2}} by decide]
    simp (config := { decide := true }) only [Finset.sum_insert, Finset.prod_insert,
      Finset.prod_singleton, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      map_add, map_mul, eval_X]
    ring
  have he3 : MvPolynomial.eval α (MvPolynomial.esymm (Fin 3) R 3) = α 0 * α 1 * α 2 := by
    rw [eval_esymm_self_eq_prod, Fin.prod_univ_three]
  have hp := (isShintaniPieriSol_schurWhittaker α).2.2 2 (by decide) (by decide)
    (fundamentalCoweight 3 1) (antitone_fundamentalCoweight 3 1)
  rw [schurWhittaker_fundamentalCoweight α (by decide : 1 ≤ 3), he1, he2,
    ← (eq_of_forall_fin (by decide) : (![1, 0, 0] : Fin 3 → ℕ) = fundamentalCoweight 3 1)] at hp
  let e01 := indicatorCoweight ({0, 1} : Finset (Fin 3))
  let e02 := indicatorCoweight ({0, 2} : Finset (Fin 3))
  let e12 := indicatorCoweight ({1, 2} : Finset (Fin 3))
  have hmv : minusculeVectors 3 2 = {e01, e02, e12} := by
    rw [minusculeVectors, show Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) =
      {{0, 1}, {0, 2}, {1, 2}} by decide]
    ext ε
    simp [e01, e02, e12]
  have hne1 : e01 ≠ e02 := ne_of_apply_ne (fun f => f 1) (by decide)
  have hne2 : e01 ≠ e12 := ne_of_apply_ne (fun f => f 0) (by decide)
  have hne3 : e02 ≠ e12 := ne_of_apply_ne (fun f => f 0) (by decide)
  rw [hmv, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3,
    (eq_of_forall_fin (by decide) : (![1, 0, 0] : Fin 3 → ℕ) + e01 = ![2, 1, 0]),
    (eq_of_forall_fin (by decide) : (![1, 0, 0] : Fin 3 → ℕ) + e02 = ![2, 0, 1]),
    (eq_of_forall_fin (by decide) : (![1, 0, 0] : Fin 3 → ℕ) + e12 = ![1, 1, 1]),
    schurWhittaker_of_not_antitone α (by decide : ¬ Antitone (![2, 0, 1] : Fin 3 → ℕ)),
    (eq_of_forall_fin (by decide) : (![1, 1, 1] : Fin 3 → ℕ) = fundamentalCoweight 3 3),
    schurWhittaker_fundamentalCoweight α le_rfl, he3] at hp
  linear_combination -hp

/-- Unconditional $\mathrm{GL}_2$ producer (`\label{prop:af-sp-concrete-witnesses}`). -/
theorem isShintaniPieriSol_fin_two_ones :
    IsShintaniPieriSol (![1, 1] : Fin 2 → ℤ) (schurWhittaker (![1, 1] : Fin 2 → ℤ)) :=
  isShintaniPieriSol_schurWhittaker (![1, 1] : Fin 2 → ℤ)

/-- Unconditional $\mathrm{GL}_3$ producer (`\label{prop:af-sp-concrete-witnesses}`). -/
theorem isShintaniPieriSol_fin_three_ones :
    IsShintaniPieriSol (![1, 1, 1] : Fin 3 → ℤ) (schurWhittaker (![1, 1, 1] : Fin 3 → ℤ)) :=
  isShintaniPieriSol_schurWhittaker (![1, 1, 1] : Fin 3 → ℤ)

/-- Unconditional $\mathrm{GL}_2$ Laurent producer (`\label{prop:af-sp-concrete-witnesses}`). -/
theorem isLaurentPieriSol_fin_two_ones :
    IsLaurentPieriSol (![1, 1] : Fin 2 → ℤˣ)
      (shintaniLaurentEval (![1, 1] : Fin 2 → ℤˣ)) :=
  isLaurentPieriSol_shintaniLaurentEval (![1, 1] : Fin 2 → ℤˣ)

/-- Unconditional $\mathrm{GL}_3$ Laurent producer (`\label{prop:af-sp-concrete-witnesses}`). -/
theorem isLaurentPieriSol_fin_three_ones :
    IsLaurentPieriSol (![1, 1, 1] : Fin 3 → ℤˣ)
      (shintaniLaurentEval (![1, 1, 1] : Fin 3 → ℤˣ)) :=
  isLaurentPieriSol_shintaniLaurentEval (![1, 1, 1] : Fin 3 → ℤˣ)

end Automorphic.ShintaniPieri
