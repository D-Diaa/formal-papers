module

public import PaperLib.AlgebraicGeometry.Cohomology.BondarkoNoriPeriods
public import PaperLib.AlgebraicGeometry.Motives.TateCategory
public import PaperLib.NumberTheory.MultipleZeta.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Borel $\mathrm{Ext}^1$ Ranks, Zagier--Padovan Series, and Deligne Cohomology

This module formalizes Borel--Soulé--Dirichlet $\mathrm{Ext}^1$ dimension formulas, the free
graded enveloping word basis of $\mathrm{MT}(\mathbb{Z})$ and Zagier's Padovan Hilbert--Poincaré
series in `PowerSeries ℚ`, real and Betti-rational Deligne--Beilinson cohomology
$\mathrm{H}^1_{\mathcal{D}}(\mathrm{Spec}\,F_{/\mathbb{R}}, \mathbb{R}(n))$ with its exact place-
dimension theorem, Dirichlet's $n = 1$ regulator formula, Zagier's weight-$8$ depth-$2$ multiple
zeta dimension gap, and Tate fiber endomorphism compatibility:

1. **Borel $\mathrm{Ext}^1$ dimension formula**:
   - `borelMixedTateExtDim F S n`: Borel--Soulé--Dirichlet rank formula for
     $\dim_{\mathbb{Q}} \mathrm{Ext}^1_{\mathrm{MT}(\mathcal{O}_{F,S})}(\mathbb{Q}(0),
     \mathbb{Q}(n)) = \dim_{\mathbb{Q}}(K_{2n-1}(\mathcal{O}_{F,S}) \otimes \mathbb{Q})$, proved to
     specialize on $(F, S) = (\mathbb{Q}, \emptyset)$ to `mixedTateOddGenCount n` ($1$ for odd
     $n \ge 3$ and $0$ otherwise).
2. **Free graded enveloping algebra of $\mathrm{MT}(\mathbb{Z})$ and Zagier's Poincaré series**:
   - `mixedTateOddWordsFinset`, `MixedTateOddWord`, `mixedTateGenSeries`,
     `mixedTateHopfPoincareSeries`, `zagierPadovanDim`, `zagierPadovanSeries`, and
     `mtz_free_lie_algebra_and_poincare_series`: proves in `PowerSeries ℚ` that
     $(1 - \sum_{k \ge 1} t^{2k+1}) \cdot \sum d'_N t^N = 1$,
     $(1 - t^2 - t^3) \cdot \sum d'_N t^N = 1 - t^2$,
     $(1 - t^2 - t^3) \cdot \sum d_N t^N = 1$, and
     $(1 - t^2) \cdot \sum d_N t^N = \sum d'_N t^N$.
3. **Zagier--Padovan MZV dimension table and weight-$8$ depth-$2$ gap**:
   - `zagierSingleZetaFinset`, `ZagierSingleZetaMonomial`, and
     `zagier_padovan_mzv_dimension_gap`: proves the exact table
     $d_0, \dots, d_{12} = (1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12)$ and proves that at weight $8$,
     single-zeta polynomial monomials in $\{\zeta(2)\} \cup \{\zeta(2k+1) : k \ge 1\}$ have count
     $3 < 4 = d_8$ (`{[5, 3], [3, 3, 2], [2, 2, 2, 2]}`), alongside the depth-$2$ stuffle
     decomposition of $\zeta^\ast(5, 3)$.
4. **Real & Betti-rational Deligne cohomology of $\mathrm{Spec}\,F_{/\mathbb{R}}$ and place
   dimensions**:
   - `DeligneCohomologySpecReal F n` and `DeligneCohomologySpecBettiRat F n`: explicit
     conjugation-equivariant real and $(2\pi i)^{n-1}\mathbb{Q}$-rational Deligne cohomology
     spaces, with linear equivalences `deligneCohomologyOddEquiv` and
     `deligneCohomologyEvenEquiv` proving `Module.finrank ℝ (DeligneCohomologySpecReal F n) =
     nrRealPlaces F + nrComplexPlaces F` for odd $n \ge 3$ and `nrComplexPlaces F` for even
     $n \ge 2$, plus the $n = 1$ Dirichlet regulator base case
     `beilinson_dirichlet_regulator_n_eq_one_base`.
5. **Dedekind zeta Dirichlet series and Tate fiber compatibility**:
   - `dedekindZetaSeq`, `lseries_dedekindZetaSeq`, and `tateFiberIso_end_compat`.

## Main definitions

* `PaperLib.AlgebraicGeometry.Cohomology.mixedTateOddGenCount`,
  `PaperLib.AlgebraicGeometry.Cohomology.borelMixedTateExtDim`
* `PaperLib.AlgebraicGeometry.Cohomology.mixedTateOddWordsFinset`,
  `PaperLib.AlgebraicGeometry.Cohomology.MixedTateOddWord`,
  `PaperLib.AlgebraicGeometry.Cohomology.mixedTateGenSeries`,
  `PaperLib.AlgebraicGeometry.Cohomology.mixedTateHopfPoincareSeries`,
  `PaperLib.AlgebraicGeometry.Cohomology.zagierPadovanDim`,
  `PaperLib.AlgebraicGeometry.Cohomology.zagierPadovanSeries`,
  `PaperLib.AlgebraicGeometry.Cohomology.zagierSingleZetaFinset`,
  `PaperLib.AlgebraicGeometry.Cohomology.ZagierSingleZetaMonomial`
* `PaperLib.AlgebraicGeometry.Cohomology.DeligneCohomologySpecReal`,
  `PaperLib.AlgebraicGeometry.Cohomology.DeligneCohomologySpecBettiRat`,
  `PaperLib.AlgebraicGeometry.Cohomology.deligneCohomologyOddEquiv`,
  `PaperLib.AlgebraicGeometry.Cohomology.deligneCohomologyEvenEquiv`,
  `PaperLib.AlgebraicGeometry.Cohomology.dedekindZetaSeq`

## Main results

* `PaperLib.AlgebraicGeometry.Cohomology.borelMixedTateExtDim_rat_empty`
* `PaperLib.AlgebraicGeometry.Cohomology.mtz_free_lie_algebra_and_poincare_series`
* `PaperLib.AlgebraicGeometry.Cohomology.zagier_padovan_mzv_dimension_gap`
* `PaperLib.AlgebraicGeometry.Cohomology.finrank_deligneCohomologySpecReal`
* `PaperLib.AlgebraicGeometry.Cohomology.beilinson_dirichlet_regulator_n_eq_one_base`
* `PaperLib.AlgebraicGeometry.Cohomology.tateFiberIso_end_compat`

## References

* A. Borel, *Cohomologie de $\mathrm{SL}_n$ et valeurs de fonctions zêta aux points entiers*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 523--542.
* A. A. Beilinson, *Higher regulators and values of $L$-functions*,
  J. Soviet Math. 30 (1985), 2036--2070.
* D. Zagier, *Values of zeta functions and their applications*,
  First European Congress of Mathematics, Vol. II, Birkhäuser, 1994, 497--512.
* J. I. Burgos Gil, *The Regulators of Beilinson and Borel*, CRM Monograph Series 15, AMS, 2002.
* P. Deligne and A. B. Goncharov, *Groupes fondamentaux motiviques de Tate mixte*,
  Ann. Sci. École Norm. Sup. (4) 38 (2005), 1--56.
-/

public section

open scoped BigOperators TensorProduct Topology
open CategoryTheory CategoryTheory.Limits ZeroObject
open NumberField NumberField.InfinitePlace

namespace PaperLib.AlgebraicGeometry.Cohomology

/-! ### 1. Borel $\mathrm{Ext}^1$ Dimension Formula -/

section MixedTateAndBorelRank

/-- Generator multiplicity `dim_ℚ Ext¹_{MT(ℤ)}(ℚ(0), ℚ(n))` of the free pro-unipotent Lie algebra
of $\mathrm{MT}(\mathbb{Z})$: equal to `1` for odd $n \ge 3$ and `0` otherwise. -/
@[expose] def mixedTateOddGenCount (n : ℕ) : ℕ :=
  if 3 ≤ n ∧ n % 2 = 1 then 1 else 0

@[simp] theorem mixedTateOddGenCount_zero : mixedTateOddGenCount 0 = 0 := rfl
@[simp] theorem mixedTateOddGenCount_one : mixedTateOddGenCount 1 = 0 := rfl
@[simp] theorem mixedTateOddGenCount_two : mixedTateOddGenCount 2 = 0 := rfl
@[simp] theorem mixedTateOddGenCount_three : mixedTateOddGenCount 3 = 1 := rfl

theorem mixedTateOddGenCount_eq_one_iff {n : ℕ} :
    mixedTateOddGenCount n = 1 ↔ 3 ≤ n ∧ Odd n := by
  simp [mixedTateOddGenCount, Nat.odd_iff]

/-- Borel--Beilinson--Soulé--Dirichlet dimension formula for
$\dim_{\mathbb{Q}} \mathrm{Ext}^1_{\mathrm{MT}(\mathcal{O}_{F, S})}(\mathbb{Q}(0), \mathbb{Q}(n))$
over a number field `F` and finite set `S` of maximal ideals of `𝓞 F`. -/
@[expose] noncomputable def borelMixedTateExtDim (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (RingOfIntegers F))) (n : ℤ) : ℕ :=
  if n ≤ 0 then 0
  else if n = 1 then nrRealPlaces F + nrComplexPlaces F + S.card - 1
  else if Even n then nrComplexPlaces F
  else nrRealPlaces F + nrComplexPlaces F

@[simp]
theorem borelMixedTateExtDim_of_nonpos (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (RingOfIntegers F))) {n : ℤ} (hn : n ≤ 0) :
    borelMixedTateExtDim F S n = 0 := by
  simp [borelMixedTateExtDim, hn]

/-- On $(F, S) = (\mathbb{Q}, \emptyset)$ (i.e. $\mathrm{MT}(\mathbb{Z})$), Borel's $\mathrm{Ext}^1$
dimension formula equals `mixedTateOddGenCount n` for every natural weight `n : ℕ`. -/
@[simp]
theorem borelMixedTateExtDim_rat_empty (n : ℕ) :
    borelMixedTateExtDim ℚ ∅ (n : ℤ) = mixedTateOddGenCount n := by
  have hr1 : nrRealPlaces ℚ = 1 :=
    nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)
  have hr2 : nrComplexPlaces ℚ = 0 :=
    nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)
  rcases n with _ | _ | _ | m
  · simp [borelMixedTateExtDim, mixedTateOddGenCount]
  · simp [borelMixedTateExtDim, mixedTateOddGenCount, hr1, hr2]
  · simp [borelMixedTateExtDim, mixedTateOddGenCount, hr2]
  · have hpos : ¬ ((m + 3 : ℕ) : ℤ) ≤ 0 := by omega
    have hne1 : ((m + 3 : ℕ) : ℤ) ≠ 1 := by omega
    have hge3 : 3 ≤ m + 3 := by omega
    simp only [borelMixedTateExtDim, hpos, ↓reduceIte, hne1, hr1, hr2, add_zero,
      mixedTateOddGenCount, hge3, true_and, Int.even_natCast]
    by_cases he : Even (m + 3)
    · have hmod : (m + 3) % 2 = 0 := Nat.even_iff.mp he
      simp [he, hmod]
    · have hmod : (m + 3) % 2 = 1 := by
        rw [Nat.not_even_iff_odd, Nat.odd_iff] at he; exact he
      simp [he, hmod]

end MixedTateAndBorelRank

/-! ### 2. Free Enveloping Word Basis of $\mathrm{MT}(\mathbb{Z})$ and Zagier's Poincaré Series -/

section FreeLiePoincareSeries

/-- Structural fuel enumeration of all lists of integers $\ge 2$ summing to `N`. -/
private def mixedTateExactSumListsAux : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | fuel + 1, N + 1 =>
    ((List.range (N + 2)).filter fun s ↦ decide (2 ≤ s)).flatMap fun s ↦
      (mixedTateExactSumListsAux fuel (N + 1 - s)).map (List.cons s)

private theorem mem_mixedTateExactSumListsAux_iff :
    ∀ (fuel N : ℕ), N ≤ fuel → ∀ (w : List ℕ),
      w ∈ mixedTateExactSumListsAux fuel N ↔ w.sum = N ∧ ∀ s ∈ w, 2 ≤ s
  | _, 0, _, w => by
    simp only [mixedTateExactSumListsAux, List.mem_singleton]
    refine ⟨by rintro rfl; simp, ?_⟩
    rintro ⟨hsum, hge⟩
    rcases w with _ | ⟨s, t⟩
    · rfl
    · have hs2 : 2 ≤ s := hge s List.mem_cons_self
      simp only [List.sum_cons] at hsum
      omega
  | 0, _ + 1, hle, _ => by omega
  | fuel + 1, N + 1, hle, w => by
    simp only [mixedTateExactSumListsAux, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨s, ⟨hslt, hs2⟩, t, ht, rfl⟩
      obtain ⟨htsum, htge⟩ :=
        (mem_mixedTateExactSumListsAux_iff fuel (N + 1 - s) (by omega) t).mp ht
      refine ⟨by simp [htsum]; omega, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hs2
      · exact htge x hxt
    · rintro ⟨hsum, hge⟩
      rcases w with _ | ⟨s, t⟩
      · simp at hsum
      · simp only [List.sum_cons] at hsum
        have hs2 : 2 ≤ s := hge s List.mem_cons_self
        refine ⟨s, ⟨by omega, hs2⟩, t, ?_, rfl⟩
        exact (mem_mixedTateExactSumListsAux_iff fuel (N + 1 - s) (by omega) t).mpr
          ⟨by omega, fun x hx ↦ hge x (List.mem_cons_of_mem s hx)⟩

/-- Finite set of all lists of integers $\ge 2$ summing to `N`. -/
def mixedTateExactSumLists (N : ℕ) : Finset (List ℕ) :=
  (mixedTateExactSumListsAux N N).toFinset

theorem mem_mixedTateExactSumLists_iff (N : ℕ) (w : List ℕ) :
    w ∈ mixedTateExactSumLists N ↔ w.sum = N ∧ ∀ s ∈ w, 2 ≤ s := by
  rw [mixedTateExactSumLists, List.mem_toFinset]
  exact mem_mixedTateExactSumListsAux_iff N N le_rfl w

/-- Finite basis of weight-`N` words in the odd generators $\sigma_3, \sigma_5, \sigma_7, \dots$ of
the free associative enveloping algebra $U(\mathrm{Lie}(U_{\mathrm{MT}(\mathbb{Z})})) =
\mathbb{Q}\langle \sigma_3, \sigma_5, \dots \rangle$. -/
def mixedTateOddWordsFinset (N : ℕ) : Finset (List ℕ) :=
  (mixedTateExactSumLists N).filter fun w ↦ ∀ s ∈ w, 3 ≤ s ∧ s % 2 = 1

theorem mem_mixedTateOddWordsFinset_iff (N : ℕ) (w : List ℕ) :
    w ∈ mixedTateOddWordsFinset N ↔ w.sum = N ∧ ∀ s ∈ w, 3 ≤ s ∧ Odd s := by
  simp only [mixedTateOddWordsFinset, Finset.mem_filter, mem_mixedTateExactSumLists_iff,
    Nat.odd_iff]
  refine ⟨fun ⟨⟨hsum, _⟩, h3⟩ ↦ ⟨hsum, h3⟩,
    fun ⟨hsum, h3⟩ ↦ ⟨⟨hsum, fun s hs ↦ by have := (h3 s hs).1; omega⟩, h3⟩⟩

/-- Subtype of weight-`N` words in odd generators $\ge 3$ spanning the weight-`N` piece of
$\mathcal{O}(U_{\mathrm{MT}(\mathbb{Z})})$. -/
abbrev MixedTateOddWord (N : ℕ) : Type :=
  {w : List ℕ // w ∈ mixedTateOddWordsFinset N}

/-- `MixedTateOddWord 0` is inhabited by the empty word `[]`. -/
instance instInhabitedMixedTateOddWordZero : Inhabited (MixedTateOddWord 0) :=
  ⟨⟨[], by simp [mem_mixedTateOddWordsFinset_iff]⟩⟩

@[simp]
theorem card_mixedTateOddWordsFinset_zero : (mixedTateOddWordsFinset 0).card = 1 := by
  have heq : mixedTateOddWordsFinset 0 = {[]} := by
    ext w
    simp only [mem_mixedTateOddWordsFinset_iff, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ by subst h; simp⟩
    rintro ⟨hsum, h3⟩
    rcases w with _ | ⟨s, t⟩
    · rfl
    · have := (h3 s List.mem_cons_self).1
      simp only [List.sum_cons] at hsum
      omega
  rw [heq, Finset.card_singleton]

/-- Head-tail convolution identity for the word-basis dimension $d'_N =
|\mathrm{MixedTateOddWord}\,N|$ for $N \ge 1$:
$d'_N = \sum_{a + b = N} \mathrm{mixedTateOddGenCount}(a) \cdot d'_b$. -/
theorem card_mixedTateOddWordsFinset_succ (N : ℕ) :
    (mixedTateOddWordsFinset (N + 1)).card =
      ∑ p ∈ Finset.antidiagonal (N + 1),
        mixedTateOddGenCount p.1 * (mixedTateOddWordsFinset p.2).card := by
  let Sodd := (Finset.Icc 3 (N + 1)).filter fun s ↦ s % 2 = 1
  have hpart : mixedTateOddWordsFinset (N + 1) =
      Sodd.biUnion fun s ↦ (mixedTateOddWordsFinset (N + 1 - s)).image (List.cons s) := by
    ext w
    simp only [mem_mixedTateOddWordsFinset_iff, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_image, ← Nat.odd_iff, Sodd]
    constructor
    · rintro ⟨hsum, h3⟩
      rcases w with _ | ⟨s, t⟩
      · simp at hsum
      · simp only [List.sum_cons] at hsum
        obtain ⟨hs3, hsodd⟩ := h3 s List.mem_cons_self
        refine ⟨s, ⟨⟨hs3, by omega⟩, hsodd⟩, t,
          ⟨by omega, fun x hx ↦ h3 x (List.mem_cons_of_mem s hx)⟩, rfl⟩
    · rintro ⟨s, ⟨⟨hs3, hsle⟩, hsodd⟩, t, ⟨htsum, ht3⟩, rfl⟩
      refine ⟨by simp [htsum]; omega, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact ⟨hs3, hsodd⟩
      · exact ht3 x hxt
  have hdisj : Set.PairwiseDisjoint (Sodd : Set ℕ) fun s ↦
      (mixedTateOddWordsFinset (N + 1 - s)).image (List.cons s) := by
    intro s₁ _ s₂ _ hne
    change Disjoint ((mixedTateOddWordsFinset (N + 1 - s₁)).image (List.cons s₁))
      ((mixedTateOddWordsFinset (N + 1 - s₂)).image (List.cons s₂))
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [Finset.mem_image] at hw₁ hw₂
    rcases hw₁ with ⟨t₁, -, rfl⟩
    rcases hw₂ with ⟨t₂, -, heq⟩
    exact hne (List.cons.inj heq).1.symm
  rw [hpart, Finset.card_biUnion hdisj]
  have hcard_img : ∀ s : ℕ,
      ((mixedTateOddWordsFinset (N + 1 - s)).image (List.cons s)).card =
        (mixedTateOddWordsFinset (N + 1 - s)).card := fun s ↦
    Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
  simp only [hcard_img]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ mixedTateOddGenCount a * (mixedTateOddWordsFinset b).card) (N + 1)]
  have hsub : Sodd ⊆ Finset.range (N + 1 + 1) := fun s hs ↦ by
    simp only [Finset.mem_filter, Finset.mem_Icc, Sodd] at hs
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc, Sodd] at hs
    simp [mixedTateOddGenCount, hs.1.1, hs.2]
  · intro s hs hnot
    simp only [Finset.mem_range] at hs
    simp only [Finset.mem_filter, Finset.mem_Icc, Sodd] at hnot
    have hg0 : mixedTateOddGenCount s = 0 := by
      simp only [mixedTateOddGenCount, ite_eq_right_iff]
      rintro ⟨hs3, hsodd⟩
      exact False.elim (hnot ⟨⟨hs3, by omega⟩, hsodd⟩)
    rw [hg0, zero_mul]

/-- Generating series $\sum_{k \ge 1} t^{2k+1} = t^3 + t^5 + t^7 + \cdots \in \mathbb{Q}[[t]]$ of
the odd-weight Borel--Levine $\mathrm{Ext}^1$ generators of $\mathrm{MT}(\mathbb{Z})$. -/
noncomputable def mixedTateGenSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (mixedTateOddGenCount n : ℚ)

@[simp]
theorem coeff_mixedTateGenSeries (n : ℕ) :
    PowerSeries.coeff n mixedTateGenSeries = (mixedTateOddGenCount n : ℚ) :=
  PowerSeries.coeff_mk n _

/-- Hilbert--Poincaré series $\sum_{N=0}^\infty d'_N t^N \in \mathbb{Q}[[t]]$ of the graded Hopf
coordinate algebra $\mathcal{O}(U_{\mathrm{MT}(\mathbb{Z})})$. -/
noncomputable def mixedTateHopfPoincareSeries : PowerSeries ℚ :=
  PowerSeries.mk fun N ↦ ((mixedTateOddWordsFinset N).card : ℚ)

@[simp]
theorem coeff_mixedTateHopfPoincareSeries (N : ℕ) :
    PowerSeries.coeff N mixedTateHopfPoincareSeries = ((mixedTateOddWordsFinset N).card : ℚ) :=
  PowerSeries.coeff_mk N _

/-- Zagier's Padovan dimension sequence $d_0 = 1, d_1 = 0, d_2 = 1, d_{N+3} = d_{N+1} + d_N$
bounding weight-$N$ multiple zeta values (`O(U_{MT(ℤ)})[ζ(2)]`). -/
@[expose] def zagierPadovanDim : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | N + 3 => zagierPadovanDim (N + 1) + zagierPadovanDim N

@[simp] theorem zagierPadovanDim_zero : zagierPadovanDim 0 = 1 := rfl
@[simp] theorem zagierPadovanDim_one : zagierPadovanDim 1 = 0 := rfl
@[simp] theorem zagierPadovanDim_two : zagierPadovanDim 2 = 1 := rfl
@[simp] theorem zagierPadovanDim_succ_three (N : ℕ) :
    zagierPadovanDim (N + 3) = zagierPadovanDim (N + 1) + zagierPadovanDim N := rfl

/-- Zagier's formal power series $\sum_{N=0}^\infty d_N t^N \in \mathbb{Q}[[t]]$. -/
noncomputable def zagierPadovanSeries : PowerSeries ℚ :=
  PowerSeries.mk fun N ↦ (zagierPadovanDim N : ℚ)

@[simp]
theorem coeff_zagierPadovanSeries (N : ℕ) :
    PowerSeries.coeff N zagierPadovanSeries = (zagierPadovanDim N : ℚ) :=
  PowerSeries.coeff_mk N _

private theorem coeff_X_pow_mul_rat (k n : ℕ) (φ : PowerSeries ℚ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * φ) =
      if k ≤ n then PowerSeries.coeff (n - k) φ else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, Finset.sum_eq_single (k, n - k)]
    · simp
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      have hak : a ≠ k := fun h ↦ hne (Prod.ext h (by omega))
      simp [hak]
    · intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
  · rw [ite_eq_right hkn]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    have hak : a ≠ k := by omega
    simp [hak]

/-- Rational identity $(1 - t^2) \sum_{k \ge 1} t^{2k+1} = t^3$ in `PowerSeries ℚ`. -/
theorem one_sub_X_sq_mul_mixedTateGenSeries :
    (1 - PowerSeries.X ^ 2) * mixedTateGenSeries = PowerSeries.X ^ 3 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_mixedTateGenSeries, coeff_X_pow_mul_rat,
    PowerSeries.coeff_X_pow]
  rcases n with _ | _ | _ | _ | m
  · simp [mixedTateOddGenCount]
  · simp [mixedTateOddGenCount]
  · simp [mixedTateOddGenCount]
  · simp [mixedTateOddGenCount]
  · have hge2 : 2 ≤ m + 4 := by omega
    have hne3 : m + 4 ≠ 3 := by omega
    rw [ite_eq_left hge2, ite_eq_right hne3, coeff_mixedTateGenSeries]
    rcases m with _ | m'
    · simp [mixedTateOddGenCount]
    · have hsub : m' + 1 + 4 - 2 = m' + 3 := by omega
      have hge3a : 3 ≤ m' + 1 + 4 := by omega
      have hge3b : 3 ≤ m' + 3 := by omega
      have hmod : (m' + 1 + 4) % 2 = (m' + 3) % 2 := by omega
      rw [hsub]
      simp [mixedTateOddGenCount, hge3a, hge3b, hmod]

/-- **Free Graded Lie / Enveloping Algebra Hilbert--Poincaré Series Theorem for $\mathrm{MT}
(\mathbb{Z})$ (`mtz_free_lie_algebra_and_poincare_series`)**:
1. On $(F, S) = (\mathbb{Q}, \emptyset)$, Borel--Soulé gives $\dim_{\mathbb{Q}}
   \mathrm{Ext}^1(\mathbb{Q}(0), \mathbb{Q}(n)) = 1$ for odd $n \ge 3$ and $0$ otherwise;
2. The graded enveloping/Hopf algebra word basis `MixedTateOddWord` has Hilbert--Poincaré series
   satisfying `(1 - mixedTateGenSeries) * mixedTateHopfPoincareSeries = 1` and
   `(1 - X^2 - X^3) * mixedTateHopfPoincareSeries = 1 - X^2` in `PowerSeries ℚ`; and
3. Adjoining weight-$2$ $\zeta(2)$ yields `(1 - X^2 - X^3) * zagierPadovanSeries = 1` and
   `(1 - X^2) * zagierPadovanSeries = mixedTateHopfPoincareSeries` in `PowerSeries ℚ`. -/
theorem mtz_free_lie_algebra_and_poincare_series :
    (∀ n : ℕ, borelMixedTateExtDim ℚ ∅ (n : ℤ) = mixedTateOddGenCount n) ∧
    (1 - mixedTateGenSeries) * mixedTateHopfPoincareSeries = 1 ∧
    (1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * mixedTateHopfPoincareSeries =
      1 - PowerSeries.X ^ 2 ∧
    (1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * zagierPadovanSeries = 1 ∧
    (1 - PowerSeries.X ^ 2) * zagierPadovanSeries = mixedTateHopfPoincareSeries := by
  have hhopf : (1 - mixedTateGenSeries) * mixedTateHopfPoincareSeries = 1 := by
    ext N
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, coeff_mixedTateHopfPoincareSeries,
      PowerSeries.coeff_mul]
    rcases N with _ | N
    · simp [mixedTateOddGenCount]
    · have hrec := card_mixedTateOddWordsFinset_succ N
      have hsum_cast :
          ∑ p ∈ Finset.antidiagonal (N + 1),
            PowerSeries.coeff p.1 mixedTateGenSeries *
              PowerSeries.coeff p.2 mixedTateHopfPoincareSeries =
          ((mixedTateOddWordsFinset (N + 1)).card : ℚ) := by
        rw [hrec]
        push_cast
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [coeff_mixedTateGenSeries, coeff_mixedTateHopfPoincareSeries]
      rw [hsum_cast, sub_self, ite_eq_right (Nat.succ_ne_zero N)]
  have hrat : (1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * mixedTateHopfPoincareSeries =
      1 - PowerSeries.X ^ 2 := by
    calc
      (1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * mixedTateHopfPoincareSeries
        = (1 - PowerSeries.X ^ 2 - (1 - PowerSeries.X ^ 2) * mixedTateGenSeries) *
            mixedTateHopfPoincareSeries := by rw [one_sub_X_sq_mul_mixedTateGenSeries]
      _ = (1 - PowerSeries.X ^ 2) * ((1 - mixedTateGenSeries) * mixedTateHopfPoincareSeries) := by
            ring
      _ = 1 - PowerSeries.X ^ 2 := by rw [hhopf, mul_one]
  have hzag : (1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * zagierPadovanSeries = 1 := by
    ext N
    rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, PowerSeries.coeff_one,
      coeff_zagierPadovanSeries, coeff_X_pow_mul_rat, coeff_X_pow_mul_rat]
    rcases N with _ | _ | _ | m
    · simp
    · simp
    · simp
    · have h2 : 2 ≤ m + 3 := by omega
      have h3 : 3 ≤ m + 3 := by omega
      have hne0 : m + 3 ≠ 0 := by omega
      have hs2 : m + 3 - 2 = m + 1 := by omega
      have hs3 : m + 3 - 3 = m := by omega
      rw [ite_eq_left h2, ite_eq_left h3, ite_eq_right hne0, hs2, hs3,
        coeff_zagierPadovanSeries, coeff_zagierPadovanSeries, zagierPadovanDim_succ_three]
      push_cast
      ring
  have hrel : (1 - PowerSeries.X ^ 2) * zagierPadovanSeries = mixedTateHopfPoincareSeries := by
    calc
      (1 - PowerSeries.X ^ 2) * zagierPadovanSeries
        = ((1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * mixedTateHopfPoincareSeries) *
            zagierPadovanSeries := by rw [hrat]
      _ = mixedTateHopfPoincareSeries *
            ((1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * zagierPadovanSeries) := by ring
      _ = mixedTateHopfPoincareSeries := by rw [hzag, mul_one]
  exact ⟨borelMixedTateExtDim_rat_empty, hhopf, hrat, hzag, hrel⟩

end FreeLiePoincareSeries

/-! ### 3. Zagier--Padovan Dimension Table and Weight-$8$ Depth-$2$ MZV Witness -/

section ZagierPadovanWitness

/-- Structural list of non-increasing single-zeta polynomial monomials of total weight `N` built
from weight-$2$ $\zeta(2)$ and odd-weight single zeta generators $\zeta(2k+1)$ ($k \ge 1$). -/
private def zagierSingleZetaList (N : ℕ) : List (List ℕ) :=
  (mixedTateExactSumListsAux N N).filter fun w ↦
    decide (w.Pairwise (· ≥ ·) ∧ ∀ s ∈ w, s = 2 ∨ (3 ≤ s ∧ s % 2 = 1))

/-- Finite set of non-increasing single-zeta polynomial monomials of total weight `N`. -/
def zagierSingleZetaFinset (N : ℕ) : Finset (List ℕ) :=
  (zagierSingleZetaList N).toFinset

theorem mem_zagierSingleZetaFinset_iff (N : ℕ) (w : List ℕ) :
    w ∈ zagierSingleZetaFinset N ↔
      w.sum = N ∧ w.Pairwise (· ≥ ·) ∧ ∀ s ∈ w, s = 2 ∨ (3 ≤ s ∧ Odd s) := by
  simp only [zagierSingleZetaFinset, zagierSingleZetaList, List.mem_toFinset, List.mem_filter,
    mem_mixedTateExactSumListsAux_iff N N le_rfl, decide_eq_true_eq, Nat.odd_iff]
  refine ⟨fun ⟨⟨hsum, _⟩, hpw, hgen⟩ ↦ ⟨hsum, hpw, hgen⟩,
    fun ⟨hsum, hpw, hgen⟩ ↦ ⟨⟨hsum, fun s hs ↦ ?_⟩, hpw, hgen⟩⟩
  rcases hgen s hs with rfl | ⟨hs3, _⟩ <;> omega

private theorem zagierSingleZetaList_eight :
    zagierSingleZetaList 8 = [[2, 2, 2, 2], [3, 3, 2], [5, 3]] := rfl

private theorem zagierSingleZetaFinset_eight :
    zagierSingleZetaFinset 8 = {[5, 3], [3, 3, 2], [2, 2, 2, 2]} := by
  ext w
  simp only [zagierSingleZetaFinset, zagierSingleZetaList_eight, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Type of weight-`N` single-zeta polynomial monomials in $\{\zeta(2), \zeta(3), \zeta(5),
\dots\}$. -/
abbrev ZagierSingleZetaMonomial (N : ℕ) : Type :=
  {w : List ℕ // w ∈ zagierSingleZetaFinset N}

/-- `ZagierSingleZetaMonomial 8` is inhabited by `[5, 3]` ($\zeta(5)\zeta(3)$). -/
instance instInhabitedZagierSingleZetaMonomialEight : Inhabited (ZagierSingleZetaMonomial 8) :=
  ⟨⟨[5, 3], by rw [zagierSingleZetaFinset_eight]; simp⟩⟩

/-- **Zagier--Padovan MZV Dimension Gap (`zagier_padovan_mzv_dimension_gap`)**:
1. Expanding $(1 - t^2 - t^3)^{-1}$ yields the exact motivic MZV dimensions for $N = 0, \dots, 12$:
   `[1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12]` (in particular $d_8 = 4$ and $d_{12} = 12$);
2. At weight $8$, `zagierSingleZetaFinset 8` consists of exactly $3$ single-zeta monomials
   `{[5, 3], [3, 3, 2], [2, 2, 2, 2]}`, strictly fewer than `zagierPadovanDim 8 = 4`
   (`(zagierSingleZetaFinset 8).card < zagierPadovanDim 8`), forcing a non-polynomial depth-$2$
   commutator $[\sigma_3, \sigma_5]$ / irreducible double zeta generator; and
3. In analytic depth $2$ (`MultipleZeta`), $\zeta^\ast(5, 3) = \zeta(5, 3) + \zeta(8)$ with
   $\zeta(8) > 0$. -/
theorem zagier_padovan_mzv_dimension_gap :
    List.map zagierPadovanDim (List.range 13) = [1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12] ∧
    (1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * zagierPadovanSeries = 1 ∧
    zagierPadovanDim 8 = 4 ∧
    zagierPadovanDim 12 = 12 ∧
    zagierSingleZetaFinset 8 = {[5, 3], [3, 3, 2], [2, 2, 2, 2]} ∧
    (zagierSingleZetaFinset 8).card = 3 ∧
    (zagierSingleZetaFinset 8).card < zagierPadovanDim 8 ∧
    MultipleZeta.multipleZetaStar [5, 3] =
      MultipleZeta.multipleZeta [5, 3] + MultipleZeta.multipleZeta [8] ∧
    0 < MultipleZeta.multipleZeta [8] := by
  have hcard : (zagierSingleZetaFinset 8).card = 3 := by
    rw [zagierSingleZetaFinset_eight]
    decide
  exact ⟨by decide,
    mtz_free_lie_algebra_and_poincare_series.2.2.2.1,
    rfl,
    rfl,
    zagierSingleZetaFinset_eight,
    hcard,
    by rw [hcard]; decide,
    MultipleZeta.multipleZetaStar_pair (by omega) (by omega),
    MultipleZeta.multipleZeta_singleton_pos (by omega)⟩

end ZagierPadovanWitness

/-! ### 4. Real & Betti-Rational Deligne Cohomology of $\mathrm{Spec}\,F_{/\mathbb{R}}$ -/

section DeligneCohomologySpec

/-- Real Deligne--Beilinson cohomology $\mathrm{H}^1_{\mathcal{D}}(\mathrm{Spec}\,F_{/\mathbb{R}},
\mathbb{R}(n)) = \bigl(\bigoplus_{\varphi : F \to+* \mathbb{C}} (2\pi i)^{n-1} \mathbb{R}
\bigr)^{F_\infty = +1}$ of a field `F` at twist `n : ℕ`. -/
def DeligneCohomologySpecReal (F : Type*) [Field F] (n : ℕ) :
    Submodule ℝ ((F →+* ℂ) → ℂ) where
  carrier := {v | ∀ φ : F →+* ℂ,
    starRingEnd ℂ (v φ) = (-1 : ℂ) ^ (n - 1) * v φ ∧
    v (ComplexEmbedding.conjugate φ) = starRingEnd ℂ (v φ)}
  add_mem' {a b} ha hb φ := by
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, map_add, (ha φ).1, (hb φ).1, mul_add]
    · simp only [Pi.add_apply, map_add, (ha φ).2, (hb φ).2]
  zero_mem' φ := by simp
  smul_mem' r {a} ha φ := by
    refine ⟨?_, ?_⟩
    · simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, (ha φ).1]
      ring
    · simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, (ha φ).2]

theorem mem_deligneCohomologySpecReal_iff {F : Type*} [Field F] {n : ℕ}
    {v : (F →+* ℂ) → ℂ} :
    v ∈ DeligneCohomologySpecReal F n ↔
      ∀ φ : F →+* ℂ,
        starRingEnd ℂ (v φ) = (-1 : ℂ) ^ (n - 1) * v φ ∧
        v (ComplexEmbedding.conjugate φ) = starRingEnd ℂ (v φ) :=
  Iff.rfl

/-- Betti $\mathbb{Q}(n-1)$-rational lattice
$\mathrm{H}^1_{\mathcal{D}}(\mathrm{Spec}\,F_{/\mathbb{R}}, \mathbb{Q}(n)^{\mathrm{Betti}}) =
\bigl(\bigoplus_{\varphi : F \to+* \mathbb{C}} (2\pi i)^{n-1} \mathbb{Q}\bigr)^{F_\infty = +1}$
inside `(F →+* ℂ) → ℂ`. -/
def DeligneCohomologySpecBettiRat (F : Type*) [Field F] (n : ℕ) :
    Submodule ℚ ((F →+* ℂ) → ℂ) where
  carrier := {v | (∀ φ : F →+* ℂ, ∃ q : ℚ, v φ = noriLefschetzPeriod ^ (n - 1) * (q : ℂ)) ∧
    (∀ φ : F →+* ℂ, v (ComplexEmbedding.conjugate φ) = starRingEnd ℂ (v φ))}
  add_mem' {a b} ha hb := by
    refine ⟨fun φ ↦ ?_, fun φ ↦ by simp only [Pi.add_apply, map_add, ha.2 φ, hb.2 φ]⟩
    obtain ⟨qa, hqa⟩ := ha.1 φ
    obtain ⟨qb, hqb⟩ := hb.1 φ
    exact ⟨qa + qb, by simp only [Pi.add_apply, hqa, hqb, Rat.cast_add]; ring⟩
  zero_mem' := ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ by simp⟩
  smul_mem' r {a} ha := by
    refine ⟨fun φ ↦ ?_, fun φ ↦ ?_⟩
    · obtain ⟨qa, hqa⟩ := ha.1 φ
      refine ⟨r * qa, ?_⟩
      simp only [Pi.smul_apply, Rat.smul_def, hqa, Rat.cast_mul]
      ring
    · simp only [Pi.smul_apply, Rat.smul_def, map_mul, map_ratCast, ha.2 φ]

theorem mem_deligneCohomologySpecBettiRat_iff {F : Type*} [Field F] {n : ℕ}
    {v : (F →+* ℂ) → ℂ} :
    v ∈ DeligneCohomologySpecBettiRat F n ↔
      (∀ φ : F →+* ℂ, ∃ q : ℚ, v φ = noriLefschetzPeriod ^ (n - 1) * (q : ℂ)) ∧
      (∀ φ : F →+* ℂ, v (ComplexEmbedding.conjugate φ) = starRingEnd ℂ (v φ)) :=
  Iff.rfl

/-- Every Betti-rational Deligne cohomology class lies in `DeligneCohomologySpecReal F n`. -/
theorem mem_deligneCohomologySpecReal_of_bettiRat {F : Type*} [Field F] {n : ℕ}
    {v : (F →+* ℂ) → ℂ} (hv : v ∈ DeligneCohomologySpecBettiRat F n) :
    v ∈ DeligneCohomologySpecReal F n := by
  intro φ
  refine ⟨?_, hv.2 φ⟩
  obtain ⟨q, hq⟩ := hv.1 φ
  rw [hq, map_mul, map_pow, conj_noriLefschetzPeriod, map_ratCast, neg_eq_neg_one_mul,
    mul_pow, mul_assoc]

/-- For odd `n` (`1 ≤ n`), `DeligneCohomologySpecReal F n` is canonically `ℝ`-linearly equivalent
to `InfinitePlace F → ℝ`. -/
noncomputable def deligneCohomologyOddEquiv (F : Type*) [Field F] {n : ℕ} (_ : 1 ≤ n)
    (hodd : Odd n) :
    DeligneCohomologySpecReal F n ≃ₗ[ℝ] (InfinitePlace F → ℝ) where
  toFun v w := (v.1 w.embedding).re
  invFun f := ⟨fun φ ↦ (f (InfinitePlace.mk φ) : ℂ), fun φ ↦ by
    change starRingEnd ℂ (f (InfinitePlace.mk φ) : ℂ) =
        (-1 : ℂ) ^ (n - 1) * (f (InfinitePlace.mk φ) : ℂ) ∧
      (f (InfinitePlace.mk (ComplexEmbedding.conjugate φ)) : ℂ) =
        starRingEnd ℂ (f (InfinitePlace.mk φ) : ℂ)
    have heven : Even (n - 1) := by
      rcases hodd with ⟨k, rfl⟩
      exact ⟨k, by omega⟩
    rw [heven.neg_one_pow, one_mul, InfinitePlace.mk_conjugate_eq, Complex.conj_ofReal]
    exact ⟨rfl, rfl⟩⟩
  left_inv v := by
    ext φ
    change ((v.1 (InfinitePlace.mk φ).embedding).re : ℂ) = v.1 φ
    have heven : Even (n - 1) := by
      rcases hodd with ⟨k, rfl⟩
      exact ⟨k, by omega⟩
    have hreal : ∀ ψ : F →+* ℂ, ((v.1 ψ).re : ℂ) = v.1 ψ := fun ψ ↦ by
      have hc := (v.2 ψ).1
      rw [heven.neg_one_pow, one_mul] at hc
      exact Complex.conj_eq_iff_re.mp hc
    rcases InfinitePlace.embedding_mk_eq φ with heq | hconj
    · rw [heq, hreal φ]
    · rw [hconj, (v.2 φ).2, Complex.conj_re, hreal φ]
  right_inv f := by
    ext w
    change ((f (InfinitePlace.mk w.embedding) : ℂ)).re = f w
    rw [InfinitePlace.mk_embedding, Complex.ofReal_re]
  map_add' _ _ := rfl
  map_smul' r v := by
    ext w
    change ((r : ℂ) * v.1 w.embedding).re = r * (v.1 w.embedding).re
    simp

theorem deligneCohomologyOddEquiv_apply (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n)
    (hodd : Odd n) (v : DeligneCohomologySpecReal F n) (w : InfinitePlace F) :
    deligneCohomologyOddEquiv F hn hodd v w = (v.1 w.embedding).re := by rfl

/-- For even `n` (`2 ≤ n`), `DeligneCohomologySpecReal F n` is canonically `ℝ`-linearly equivalent
to `({w : InfinitePlace F // IsComplex w} → ℝ)`. -/
noncomputable def deligneCohomologyEvenEquiv (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) :
    DeligneCohomologySpecReal F n ≃ₗ[ℝ] ({w : InfinitePlace F // IsComplex w} → ℝ) := by
  classical
  have hodd : Odd (n - 1) := by
    rcases heven with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  refine
    { toFun := fun v w ↦ (v.1 w.1.embedding).im
      invFun := fun f ↦ ⟨fun φ ↦
          if h : IsComplex (InfinitePlace.mk φ) then
            if φ = (InfinitePlace.mk φ).embedding then
              (f ⟨InfinitePlace.mk φ, h⟩ : ℂ) * Complex.I
            else
              -((f ⟨InfinitePlace.mk φ, h⟩ : ℂ) * Complex.I)
          else 0,
        fun φ ↦ by
          dsimp only
          rw [hodd.neg_one_pow, neg_one_mul]
          have hmk : InfinitePlace.mk (ComplexEmbedding.conjugate φ) = InfinitePlace.mk φ :=
            InfinitePlace.mk_conjugate_eq φ
          by_cases h : IsComplex (InfinitePlace.mk φ)
          · have h' : IsComplex (InfinitePlace.mk (ComplexEmbedding.conjugate φ)) :=
              hmk.symm ▸ h
            have hsub_eq : (⟨InfinitePlace.mk (ComplexEmbedding.conjugate φ), h'⟩ :
                {w : InfinitePlace F // IsComplex w}) = ⟨InfinitePlace.mk φ, h⟩ :=
              Subtype.ext hmk
            have hne_conj : ComplexEmbedding.conjugate φ ≠ φ := fun heq ↦
              not_isReal_of_mk_isComplex h (ComplexEmbedding.isReal_iff.mpr heq)
            by_cases hφ : φ = (InfinitePlace.mk φ).embedding
            · have hconj_ne : ComplexEmbedding.conjugate φ ≠
                  (InfinitePlace.mk (ComplexEmbedding.conjugate φ)).embedding := by
                rw [hmk, ← hφ]; exact hne_conj
              rw [dite_eq_left h, ite_eq_left hφ, dite_eq_left h', ite_eq_right hconj_ne, hsub_eq]
              simp
            · have hconj_eq : ComplexEmbedding.conjugate φ =
                  (InfinitePlace.mk (ComplexEmbedding.conjugate φ)).embedding := by
                rw [hmk]
                rcases InfinitePlace.embedding_mk_eq φ with he1 | he2
                · exact False.elim (hφ he1.symm)
                · exact he2.symm
              rw [dite_eq_left h, ite_eq_right hφ, dite_eq_left h', ite_eq_left hconj_eq, hsub_eq]
              simp
          · have h' : ¬ IsComplex (InfinitePlace.mk (ComplexEmbedding.conjugate φ)) :=
              hmk.symm ▸ h
            rw [dite_eq_right h, dite_eq_right h']
            simp⟩
      left_inv := fun v ↦ by
        ext φ
        dsimp only
        have him : ∀ ψ : F →+* ℂ, v.1 ψ = ((v.1 ψ).im : ℂ) * Complex.I := fun ψ ↦ by
          have hc := (v.2 ψ).1
          rw [hodd.neg_one_pow, neg_one_mul] at hc
          have hre : (v.1 ψ).re = 0 := by
            have := congrArg Complex.re hc
            simp only [Complex.conj_re, Complex.neg_re] at this
            linarith
          conv_lhs => rw [← Complex.re_add_im (v.1 ψ), hre, Complex.ofReal_zero, zero_add]
        by_cases h : IsComplex (InfinitePlace.mk φ)
        · by_cases hφ : φ = (InfinitePlace.mk φ).embedding
          · rw [dite_eq_left h, ite_eq_left hφ, ← hφ]
            exact (him φ).symm
          · rw [dite_eq_left h, ite_eq_right hφ]
            rcases InfinitePlace.embedding_mk_eq φ with he1 | he2
            · exact False.elim (hφ he1.symm)
            · have hv_emb : v.1 (InfinitePlace.mk φ).embedding = -v.1 φ := by
                rw [he2, (v.2 φ).2, (v.2 φ).1, hodd.neg_one_pow, neg_one_mul]
              rw [hv_emb, Complex.neg_im, Complex.ofReal_neg, neg_mul, neg_neg]
              exact (him φ).symm
        · rw [dite_eq_right h]
          rw [not_isComplex_iff_isReal] at h
          have hreal : ComplexEmbedding.IsReal φ := isReal_of_mk_isReal h
          have hconj_φ : ComplexEmbedding.conjugate φ = φ :=
            ComplexEmbedding.isReal_iff.mp hreal
          have hneg : v.1 φ = -v.1 φ := by
            have h2 := (v.2 φ).2
            rw [hconj_φ, (v.2 φ).1, hodd.neg_one_pow, neg_one_mul] at h2
            exact h2
          have hre0 := congrArg Complex.re hneg
          have him0 := congrArg Complex.im hneg
          simp only [Complex.neg_re, Complex.neg_im] at hre0 him0
          exact (Complex.ext (by simp; linarith) (by simp; linarith)).symm
      right_inv := fun f ↦ by
        ext ⟨w, hw⟩
        dsimp only
        have hmk : InfinitePlace.mk w.embedding = w := InfinitePlace.mk_embedding w
        have hwc : IsComplex (InfinitePlace.mk w.embedding) := hmk.symm ▸ hw
        have hemb : w.embedding = (InfinitePlace.mk w.embedding).embedding := by rw [hmk]
        have hsub : (⟨InfinitePlace.mk w.embedding, hwc⟩ :
            {u : InfinitePlace F // IsComplex u}) = ⟨w, hw⟩ := Subtype.ext hmk
        rw [dite_eq_left hwc, ite_eq_left hemb, hsub]
        simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r v ↦ by
        ext w
        change ((r : ℂ) * v.1 w.1.embedding).im = r * (v.1 w.1.embedding).im
        simp }

theorem deligneCohomologyEvenEquiv_apply (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) (v : DeligneCohomologySpecReal F n)
    (w : {u : InfinitePlace F // IsComplex u}) :
    deligneCohomologyEvenEquiv F hn heven v w = (v.1 w.1.embedding).im := by rfl

/-- `DeligneCohomologySpecReal F n` is finite-dimensional over `ℝ` for every number field `F` and
`n ≥ 1`. -/
noncomputable instance instFiniteDimensionalDeligneCohomologySpecReal (F : Type*) [Field F]
    [NumberField F] (n : ℕ) : FiniteDimensional ℝ (DeligneCohomologySpecReal F (n + 1)) := by
  classical
  by_cases hodd : Odd (n + 1)
  · exact LinearEquiv.finiteDimensional (deligneCohomologyOddEquiv F (by omega) hodd).symm
  · have heven : Even (n + 1) := Nat.not_odd_iff_even.mp hodd
    have hn2 : 2 ≤ n + 1 := by
      rcases heven with ⟨k, hk⟩
      omega
    exact LinearEquiv.finiteDimensional (deligneCohomologyEvenEquiv F hn2 heven).symm

/-- **Exact place-dimension theorem for real Deligne cohomology**: for any number field `F` and
integer `n ≥ 2`, `Module.finrank ℝ (DeligneCohomologySpecReal F n)` equals
`borelMixedTateExtDim F ∅ n` (`nrComplexPlaces F` when `Even n`, and
`nrRealPlaces F + nrComplexPlaces F` when `Odd n`). -/
theorem finrank_deligneCohomologySpecReal (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (hn : 2 ≤ n) :
    Module.finrank ℝ (DeligneCohomologySpecReal F n) = borelMixedTateExtDim F ∅ (n : ℤ) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hne1 : (n : ℤ) ≠ 1 := by omega
  by_cases heven : Even n
  · have hevenZ : Even (n : ℤ) := (Int.even_natCast n).mpr heven
    rw [(deligneCohomologyEvenEquiv F hn heven).finrank_eq, Module.finrank_pi]
    have hcard : Fintype.card {w : InfinitePlace F // IsComplex w} = nrComplexPlaces F := by
      unfold nrComplexPlaces
      congr 1
    rw [hcard]
    simp [borelMixedTateExtDim, hn0, hne1, hevenZ]
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    have hnotEvenZ : ¬ Even (n : ℤ) := by rw [Int.even_natCast]; exact heven
    rw [(deligneCohomologyOddEquiv F (by omega) hodd).finrank_eq, Module.finrank_pi,
      card_eq_nrRealPlaces_add_nrComplexPlaces F]
    simp [borelMixedTateExtDim, hn0, hne1, hnotEvenZ]

/-- **Dirichlet $n = 1$ Regulator Base Case (`beilinson_dirichlet_regulator_n_eq_one_base`)**:
for every number field `F`, Dirichlet's unit regulator `NumberField.Units.regulator F` and
`NumberField.dedekindZeta_residue F` are strictly positive and satisfy the global Dedekind zeta
residue formula. -/
theorem beilinson_dirichlet_regulator_n_eq_one_base (F : Type*) [Field F] [NumberField F] :
    0 < NumberField.Units.regulator F ∧
    0 < NumberField.dedekindZeta_residue F ∧
    NumberField.dedekindZeta_residue F *
        ((NumberField.Units.torsionOrder F : ℝ) * Real.sqrt |(NumberField.discr F : ℝ)|) =
      (2 : ℝ) ^ nrRealPlaces F * (2 * Real.pi) ^ nrComplexPlaces F *
        (NumberField.classNumber F : ℝ) * NumberField.Units.regulator F := by
  have hden_ne : ((NumberField.Units.torsionOrder F : ℝ) *
      Real.sqrt |(NumberField.discr F : ℝ)|) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NumberField.Units.torsionOrder_pos F).ne')
      (Real.sqrt_pos_of_pos (abs_pos.mpr
        (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))).ne'
  refine ⟨NumberField.Units.regulator_pos F, NumberField.dedekindZeta_residue_pos F, ?_⟩
  rw [NumberField.dedekindZeta_residue_def, div_mul_cancel₀ _ hden_ne]
  ring

end DeligneCohomologySpec

/-! ### 5. Dedekind Zeta Dirichlet Series and Tate Fiber Compatibility -/

section DedekindZetaAndTateFiber

/-- Dedekind zeta Dirichlet series sequence $a_F(m) = \#\{I \triangleleft \mathcal{O}_F :
\mathrm{N}(I) = m\}$ of a number field `F`, whose `LSeries` is `NumberField.dedekindZeta F`. -/
noncomputable def dedekindZetaSeq (F : Type*) [Field F] [NumberField F] : ℕ → ℂ :=
  fun m ↦ (Nat.card {I : Ideal (RingOfIntegers F) // Ideal.absNorm I = m} : ℂ)

@[simp]
theorem lseries_dedekindZetaSeq (F : Type*) [Field F] [NumberField F] (s : ℂ) :
    LSeries (dedekindZetaSeq F) s = NumberField.dedekindZeta F s := by rfl

/-- **Universal Tate fiber endomorphism compatibility (`tateFiberIso_end_compat`)**:
for any `ℚ`-linear functor `ω : M ⥤ FGModuleCat.{0} ℚ` on a `TateMotiveCategory ℚ M` and any
isomorphism `α : ω.obj (tateObj ℚ n) ≅ FGModuleCat.of ℚ ℚ`, conjugating `ω.map f` across `α` acts
on `1 : ℚ` as `tateObjEndLinearEquiv ℚ n f`. -/
theorem tateFiberIso_end_compat (M : Type*) [Category M] [Preadditive M] [Linear ℚ M]
    [HasFiniteBiproducts M] [IsIdempotentComplete M] [TateMotiveCategory ℚ M]
    (ω : M ⥤ FGModuleCat.{0} ℚ) [ω.Linear ℚ] (n : ℤ)
    (α : ω.obj (tateObj ℚ (M := M) n) ≅ FGModuleCat.of ℚ ℚ)
    (f : tateObj ℚ (M := M) n ⟶ tateObj ℚ n) :
    (α.inv ≫ ω.map f ≫ α.hom).hom (1 : ℚ) = tateObjEndLinearEquiv ℚ (M := M) n f := by
  let c : ℚ := tateObjEndLinearEquiv ℚ (M := M) n f
  have hf : f = c • 𝟙 (tateObj ℚ (M := M) n) :=
    (tateObjEndLinearEquiv ℚ (M := M) n).injective <| by
      rw [map_smul, tateObjEndLinearEquiv_id, smul_eq_mul, mul_one]
  rw [hf, ω.map_smul, ω.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, α.inv_hom_id]
  simp [c]

end DedekindZetaAndTateFiber

end PaperLib.AlgebraicGeometry.Cohomology
