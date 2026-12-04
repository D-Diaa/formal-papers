module

public import PaperLib.InformationTheory.Coding.JohnsonElias
public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FinCases

/-!
# Classical Distance Bounds for Finite Block Codes

This module extends the canonical `Mathlib.InformationTheory.Hamming`,
`TauCeti.InformationTheory.Coding`, and `PaperLib.InformationTheory.Coding` (`SpherePacking`,
`SingletonBound`, `PlotkinGriesmer`, `JohnsonElias`) libraries with finite-code distance bounds
over arbitrary finite index types $\iota$ and finite alphabets $\alpha$:

1. **Hamming ball volume extensions**: monotonicity in radius
   (`InformationTheory.CodingBounds.hammingBallVolume_mono_radius`) and saturation at full ambient
   cardinality (`InformationTheory.CodingBounds.hammingBallVolume_eq_pow_of_le`) for canonical
   `TauCeti.hammingBallVolume`.
2. **Unique error-correction radius and Hamming sphere-packing**:
   `InformationTheory.CodingBounds.uniqueDecodingRadius` ($t(d) = \lfloor (d - 1) / 2 \rfloor$,
   with $t(0) = 0$), pairwise disjointness of radius-$t$ decoding balls, unique nearest-codeword
   decoding (`unique_decoding_of_le_uniqueDecodingRadius`, `nearest_codeword_unique`), and the
   decoding-radius sphere-packing bound `hamming_spherePacking_bound`.
3. **Guarded pairwise Singleton bound and nonlinear MDS codes**:
   `InformationTheory.CodingBounds.singleton_bound_of_pairwise_dist` (with explicit
   $d \le |\iota|$ guard), the nonlinear MDS predicate `InformationTheory.CodingBounds.IsMDSCode`
   extending linear-only `TauCeti.IsMDS`, and the coordinate-projection bijection characterization
   `InformationTheory.CodingBounds.isMDSCode_iff_forall_bijective_restrict`.
4. **Strict nontrivial Gilbert–Varshamov existence bound**:
   `InformationTheory.CodingBounds.gilbert_varshamov_bound` producing a finite code $C$ with
   $|C| \ge 2$, $d_{\min}(C) \ge d$, and $|C| \cdot V_q(n, d - 1) \ge q^n$ whenever
   $V_q(n, d - 1) < q^n$.
5. **Real-floor and shortened Plotkin bounds**: two-sided real average pairwise distance bounds
   `InformationTheory.CodingBounds.sum_hammingDist_bounds`, the real-floor $q$-ary Plotkin bound
   `InformationTheory.CodingBounds.plotkin_bound`, and the shortened Plotkin bound
   `InformationTheory.CodingBounds.plotkin_bound_shortened`.
6. **$q$-ary Johnson radius, bounded-weight Johnson, and Elias–Bassalygo specialization**:
   `InformationTheory.CodingBounds.qAryJohnsonRadius`, quadratic positivity below the Johnson
   radius (`elias_quadratic_pos_of_lt_qAryJohnsonRadius`), the bounded-weight Johnson bounds
   (`johnson_boundedWeight_bound`, `johnson_boundedWeight_floor_bound`), and the Johnson-radius
   specialization of `TauCeti.elias_bound` (`elias_bassalygo_of_lt_qAryJohnsonRadius`).
7. **Sharpness and non-vacuity witnesses**: binary repetition, negative non-MDS, ternary
   tetracode MDS/Plotkin sharpness, binary Gilbert–Varshamov, shortened Plotkin, and binary
   length-$8$ distance-$4$ Elias–Bassalygo witnesses.

## Main declarations

* `InformationTheory.CodingBounds.hammingBallVolume_mono_radius`
* `InformationTheory.CodingBounds.hammingBallVolume_eq_pow_of_le`
* `InformationTheory.CodingBounds.uniqueDecodingRadius`
* `InformationTheory.CodingBounds.pairwiseDisjoint_hammingBall_uniqueDecodingRadius`
* `InformationTheory.CodingBounds.unique_decoding_of_le_uniqueDecodingRadius`
* `InformationTheory.CodingBounds.nearest_codeword_unique`
* `InformationTheory.CodingBounds.hamming_spherePacking_bound`
* `InformationTheory.CodingBounds.singleton_bound_of_pairwise_dist`
* `InformationTheory.CodingBounds.IsMDSCode`
* `InformationTheory.CodingBounds.isMDSCode_iff_forall_bijective_restrict`
* `InformationTheory.CodingBounds.gilbert_varshamov_bound`
* `InformationTheory.CodingBounds.sum_hammingDist_bounds`
* `InformationTheory.CodingBounds.plotkin_bound`
* `InformationTheory.CodingBounds.plotkin_bound_shortened`
* `InformationTheory.CodingBounds.qAryJohnsonRadius`
* `InformationTheory.CodingBounds.elias_quadratic_pos_of_lt_qAryJohnsonRadius`
* `InformationTheory.CodingBounds.johnson_boundedWeight_bound`
* `InformationTheory.CodingBounds.johnson_boundedWeight_floor_bound`
* `InformationTheory.CodingBounds.elias_bassalygo_of_lt_qAryJohnsonRadius`

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  (1977), Chapters 1, 2, 17.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press (2003), Chapter 2.
* J. H. van Lint, *Introduction to Coding Theory*, 3rd ed., Springer (1999), Chapter 5.
-/

public section

namespace InformationTheory.CodingBounds

/-! ### Hamming ball volume extensions -/

section BallVolumeExtensions

/-- `TauCeti.hammingBallVolume q n r` is monotone in the radius `r`. -/
theorem hammingBallVolume_mono_radius {q n r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    TauCeti.hammingBallVolume q n r₁ ≤ TauCeti.hammingBallVolume q n r₂ := by
  rw [TauCeti.hammingBallVolume_def, TauCeti.hammingBallVolume_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right h 1))

/-- For `1 ≤ q` and `n ≤ r`, `TauCeti.hammingBallVolume q n r` saturates at `q ^ n`. -/
theorem hammingBallVolume_eq_pow_of_le {q n r : ℕ} (hq : 1 ≤ q) (h : n ≤ r) :
    TauCeti.hammingBallVolume q n r = q ^ n := by
  rw [← TauCeti.hammingBallVolume_self hq, TauCeti.hammingBallVolume_def,
    TauCeti.hammingBallVolume_def]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right h 1)) fun j _ hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

end BallVolumeExtensions

/-! ### Unique decoding radius and Hamming sphere-packing -/

section UniqueDecoding

/-- The unique error-correction radius `t(d) = ⌊(d - 1) / 2⌋` for a code of minimum Hamming
distance `d` (with the convention `t(0) = 0`). -/
def uniqueDecodingRadius (d : ℕ) : ℕ := (d - 1) / 2

/-- Definitional unfolding of `uniqueDecodingRadius`. -/
theorem uniqueDecodingRadius_def (d : ℕ) :
    uniqueDecodingRadius d = (d - 1) / 2 := by
  rfl

/-- `uniqueDecodingRadius 0 = 0`. -/
@[simp, grind =]
theorem uniqueDecodingRadius_zero : uniqueDecodingRadius 0 = 0 := by
  rfl

/-- `uniqueDecodingRadius 1 = 0`. -/
@[simp, grind =]
theorem uniqueDecodingRadius_one : uniqueDecodingRadius 1 = 0 := by
  rfl

/-- For odd distance `2 * t + 1`, `uniqueDecodingRadius (2 * t + 1) = t`. -/
@[simp, grind =]
theorem uniqueDecodingRadius_two_mul_add_one (t : ℕ) :
    uniqueDecodingRadius (2 * t + 1) = t := by
  rw [uniqueDecodingRadius_def]
  omega

/-- For even distance `2 * t + 2`, `uniqueDecodingRadius (2 * t + 2) = t`. -/
@[simp, grind =]
theorem uniqueDecodingRadius_two_mul_add_two (t : ℕ) :
    uniqueDecodingRadius (2 * t + 2) = t := by
  rw [uniqueDecodingRadius_def]
  omega

/-- Whenever `1 ≤ d`, the unique decoding radius satisfies `2 * t + 1 ≤ d`. -/
theorem two_mul_uniqueDecodingRadius_add_one_le {d : ℕ} (hd : 1 ≤ d) :
    2 * uniqueDecodingRadius d + 1 ≤ d := by
  rw [uniqueDecodingRadius_def]
  omega

/-- `uniqueDecodingRadius` is monotone in `d`. -/
theorem uniqueDecodingRadius_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    uniqueDecodingRadius d₁ ≤ uniqueDecodingRadius d₂ := by
  rw [uniqueDecodingRadius_def, uniqueDecodingRadius_def]
  omega

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Closed Hamming balls of radius `uniqueDecodingRadius d` centered at codewords of a code `C`
of size at least `2` are pairwise disjoint. -/
theorem pairwiseDisjoint_hammingBall_uniqueDecodingRadius [Fintype α] {C : Finset (ι → α)}
    (hC : 2 ≤ C.card) :
    (C : Set (ι → α)).PairwiseDisjoint
      (fun c ↦ TauCeti.hammingBall c (uniqueDecodingRadius (C : Set (ι → α)).hammingMinDist)) := by
  have hd : 1 ≤ (C : Set (ι → α)).hammingMinDist :=
    Set.hammingMinDist_pos_iff.mpr (Finset.one_lt_card_iff_nontrivial.mp (by omega))
  exact TauCeti.pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist
    (two_mul_uniqueDecodingRadius_add_one_le hd)

/-- **Unique decoding within `⌊(d - 1) / 2⌋`**: for any received word `y`, there is at most one
codeword `c ∈ C` at Hamming distance at most `uniqueDecodingRadius d` from `y`. -/
theorem unique_decoding_of_le_uniqueDecodingRadius {C : Finset (ι → α)} {c₁ c₂ y : ι → α}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hy₁ : hammingDist y c₁ ≤ uniqueDecodingRadius (C : Set (ι → α)).hammingMinDist)
    (hy₂ : hammingDist y c₂ ≤ uniqueDecodingRadius (C : Set (ι → α)).hammingMinDist) :
    c₁ = c₂ := by
  by_contra hne
  have hd : 1 ≤ (C : Set (ι → α)).hammingMinDist :=
    Set.hammingMinDist_pos_iff.mpr ⟨c₁, hc₁, c₂, hc₂, hne⟩
  have h2t : 2 * uniqueDecodingRadius (C : Set (ι → α)).hammingMinDist + 1 ≤
      (C : Set (ι → α)).hammingMinDist := two_mul_uniqueDecodingRadius_add_one_le hd
  have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ y + hammingDist y c₂ :=
    hammingDist_triangle c₁ y c₂
  have hmin : (C : Set (ι → α)).hammingMinDist ≤ hammingDist c₁ c₂ :=
    Set.hammingMinDist_le hc₁ hc₂ hne
  rw [hammingDist_comm c₁ y] at htri
  omega

/-- **Unique nearest-codeword decoding**: if `c₁ ∈ C` lies within `uniqueDecodingRadius d` of a
received word `y`, then every other codeword `c₂ ∈ C` is strictly farther from `y`. -/
theorem nearest_codeword_unique {C : Finset (ι → α)} {c₁ c₂ y : ι → α}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hne : c₁ ≠ c₂)
    (hy₁ : hammingDist y c₁ ≤ uniqueDecodingRadius (C : Set (ι → α)).hammingMinDist) :
    hammingDist y c₁ < hammingDist y c₂ := by
  have hd : 1 ≤ (C : Set (ι → α)).hammingMinDist :=
    Set.hammingMinDist_pos_iff.mpr ⟨c₁, hc₁, c₂, hc₂, hne⟩
  have h2t : 2 * uniqueDecodingRadius (C : Set (ι → α)).hammingMinDist + 1 ≤
      (C : Set (ι → α)).hammingMinDist := two_mul_uniqueDecodingRadius_add_one_le hd
  have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ y + hammingDist y c₂ :=
    hammingDist_triangle c₁ y c₂
  have hmin : (C : Set (ι → α)).hammingMinDist ≤ hammingDist c₁ c₂ :=
    Set.hammingMinDist_le hc₁ hc₂ hne
  rw [hammingDist_comm c₁ y] at htri
  omega

/-- **Hamming sphere-packing bound** at the unique decoding radius
`t = uniqueDecodingRadius d`: for every finite `q`-ary block code `C` of length `n`,
`|C| · V_q(n, ⌊(d - 1) / 2⌋) ≤ q ^ n`. -/
theorem hamming_spherePacking_bound [Fintype α] (C : Finset (ι → α)) :
    C.card * TauCeti.hammingBallVolume (Fintype.card α) (Fintype.card ι)
        (uniqueDecodingRadius (C : Set (ι → α)).hammingMinDist) ≤
      Fintype.card α ^ Fintype.card ι := by
  have hcond : (C : Set (ι → α)).Subsingleton ∨
      2 * uniqueDecodingRadius (C : Set (ι → α)).hammingMinDist + 1 ≤
        (C : Set (ι → α)).hammingMinDist := by
    by_cases hC : 2 ≤ C.card
    · right
      exact two_mul_uniqueDecodingRadius_add_one_le
        (Set.hammingMinDist_pos_iff.mpr (Finset.one_lt_card_iff_nontrivial.mp (by omega)))
    · left
      exact Finset.card_le_one.mp (by omega)
  have h := TauCeti.sphere_packing_bound hcond
  simpa [Nat.card_eq_fintype_card] using h

end UniqueDecoding

/-! ### Guarded pairwise Singleton bound and nonlinear MDS codes -/

section SingletonAndMDS

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- **Guarded pairwise Singleton bound**: if `α` is nonempty, `d ≤ Fintype.card ι`, and every two
distinct codewords of `C` are at Hamming distance at least `d`, then
`C.card ≤ q ^ (n - d + 1)`. -/
theorem singleton_bound_of_pairwise_dist [Nonempty α] {C : Finset (ι → α)} {d : ℕ}
    (hd : d ≤ Fintype.card ι)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    C.card ≤ Fintype.card α ^ (Fintype.card ι - d + 1) := by
  by_cases hC : 2 ≤ C.card
  · have hnt : (C : Set (ι → α)).Nontrivial := Finset.one_lt_card_iff_nontrivial.mp (by omega)
    have hd_le : d ≤ (C : Set (ι → α)).hammingMinDist :=
      (Set.le_hammingMinDist_iff hnt).mpr hdist
    have hsing : C.card ≤
        Fintype.card α ^ (Fintype.card ι - (C : Set (ι → α)).hammingMinDist + 1) := by
      simpa [Nat.card_eq_fintype_card] using Set.natCard_le_pow_card_sub_hammingMinDist_add_one hnt
    exact hsing.trans (Nat.pow_le_pow_right Fintype.card_pos (by omega))
  · by_cases h0 : C.card = 0
    · simp [h0]
    · have h1 : C.card = 1 := by omega
      rw [h1]
      exact Nat.one_le_pow _ _ Fintype.card_pos

/-- A finite `q`-ary block code `C : Finset (ι → α)` is **Maximum Distance Separable (MDS)** if
it has at least two codewords and attains the Singleton bound with equality:
`C.card = q ^ (n - d + 1)`. This generalizes `TauCeti.IsMDS` to arbitrary nonlinear codes. -/
def IsMDSCode (C : Finset (ι → α)) : Prop :=
  2 ≤ C.card ∧ C.card = Fintype.card α ^ (Fintype.card ι - (C : Set (ι → α)).hammingMinDist + 1)

/-- Definitional unfolding of `IsMDSCode`. -/
theorem isMDSCode_def (C : Finset (ι → α)) :
    IsMDSCode C =
      (2 ≤ C.card ∧
        C.card = Fintype.card α ^ (Fintype.card ι - (C : Set (ι → α)).hammingMinDist + 1)) := by
  rfl

/-- Characterization of `IsMDSCode`. -/
@[simp, grind =]
theorem isMDSCode_iff {C : Finset (ι → α)} :
    IsMDSCode C ↔
      2 ≤ C.card ∧
        C.card = Fintype.card α ^ (Fintype.card ι - (C : Set (ι → α)).hammingMinDist + 1) := by
  rfl

/-- Every MDS code contains at least two codewords. -/
theorem IsMDSCode.two_le_card {C : Finset (ι → α)} (h : IsMDSCode C) : 2 ≤ C.card :=
  h.1

/-- An MDS code attains exact Singleton-bound cardinality `q ^ (n - d + 1)`. -/
theorem IsMDSCode.card_eq {C : Finset (ι → α)} (h : IsMDSCode C) :
    C.card = Fintype.card α ^ (Fintype.card ι - (C : Set (ι → α)).hammingMinDist + 1) :=
  h.2

/-- **Nonlinear MDS coordinate-projection characterization**: a code `C` of size at least `2` is
MDS iff for every coordinate subset `s : Finset ι` of cardinality `n - d + 1`, the coordinate
restriction map `c ↦ (fun i : s ↦ c.1 i)` from `C` to `s → α` is bijective. -/
theorem isMDSCode_iff_forall_bijective_restrict {C : Finset (ι → α)} (hC : 2 ≤ C.card) :
    IsMDSCode C ↔
      ∀ s : Finset ι, s.card = Fintype.card ι - (C : Set (ι → α)).hammingMinDist + 1 →
        Function.Bijective (fun c : C ↦ fun i : s ↦ c.1 i) := by
  classical
  have hd_pos : 1 ≤ (C : Set (ι → α)).hammingMinDist :=
    Set.hammingMinDist_pos_iff.mpr (Finset.one_lt_card_iff_nontrivial.mp (by omega))
  have hd_le : (C : Set (ι → α)).hammingMinDist ≤ Fintype.card ι :=
    Set.hammingMinDist_le_card
  constructor
  · intro hmds s hs
    have hcard_eq : Fintype.card C = Fintype.card (s → α) := by
      rw [Fintype.card_coe, hmds.card_eq, Fintype.card_fun, Fintype.card_coe, hs]
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard_eq⟩
    have hcompl : (s : Set ι)ᶜ.ncard < (C : Set (ι → α)).hammingMinDist := by
      have hfin : (s : Set ι)ᶜ.ncard = Fintype.card ι - s.card := by
        rw [← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl]
      omega
    intro c₁ c₂ hres
    have hinj := Set.injective_restrict_of_ncard_compl_lt_hammingMinDist
      (C := (C : Set (ι → α))) hcompl
    have heq : (⟨c₁.1, c₁.2⟩ : (C : Set (ι → α))) = ⟨c₂.1, c₂.2⟩ :=
      hinj (funext fun i ↦ congrFun hres ⟨i.1, i.2⟩)
    exact Subtype.ext (congrArg Subtype.val heq)
  · intro hbij
    have hk_le : Fintype.card ι - (C : Set (ι → α)).hammingMinDist + 1 ≤
        (Finset.univ : Finset ι).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨s, hs⟩ := Finset.exists_subset_card_eq hk_le
    have hcard := Fintype.card_of_bijective (hbij s hs.2)
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, hs.2] at hcard
    exact ⟨hC, hcard⟩

end SingletonAndMDS

/-! ### Strict nontrivial Gilbert–Varshamov existence bound -/

section GilbertVarshamov

variable {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α] [DecidableEq α]

/-- **Gilbert–Varshamov existence bound**: when `1 ≤ d` and `V_q(n, d - 1) < q ^ n`, there exists
a finite `q`-ary block code `C` of size at least `2` and minimum Hamming distance at least `d`
satisfying `q ^ n ≤ C.card * V_q(n, d - 1)`. -/
theorem gilbert_varshamov_bound {d : ℕ} (hd : 1 ≤ d)
    (hvol : TauCeti.hammingBallVolume (Fintype.card α) (Fintype.card ι) (d - 1) <
      Fintype.card α ^ Fintype.card ι) :
    ∃ C : Finset (ι → α), 2 ≤ C.card ∧ d ≤ (C : Set (ι → α)).hammingMinDist ∧
      Fintype.card α ^ Fintype.card ι ≤
        C.card * TauCeti.hammingBallVolume (Fintype.card α) (Fintype.card ι) (d - 1) := by
  classical
  obtain ⟨S, _, hdist, _, hbound⟩ := TauCeti.exists_code_gilbert_bound (ι := ι) (α := α) hd
  have hcard_eq : Nat.card S = S.toFinset.card := by
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  rw [hcard_eq] at hbound
  have hcard2 : 2 ≤ S.toFinset.card := by
    by_contra hlt
    have hle1 : S.toFinset.card ≤ 1 := by omega
    have hmul : S.toFinset.card *
        TauCeti.hammingBallVolume (Fintype.card α) (Fintype.card ι) (d - 1) ≤
        1 * TauCeti.hammingBallVolume (Fintype.card α) (Fintype.card ι) (d - 1) :=
      Nat.mul_le_mul_right _ hle1
    omega
  refine ⟨S.toFinset, hcard2, ?_, hbound⟩
  have hnt : (S.toFinset : Set (ι → α)).Nontrivial :=
    Finset.one_lt_card_iff_nontrivial.mp (by omega)
  exact (Set.le_hammingMinDist_iff hnt).mpr fun x hx y hy hxy ↦
    hdist x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy) hxy

end GilbertVarshamov

/-! ### Real-floor and shortened Plotkin bounds -/

section PlotkinBound

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- **Double-counting average pairwise Hamming distance bounds**: for any finite `q`-ary block
code `C` of length `n` with `q ≥ 1` and minimum Hamming distance `d`,
`|C| (|C| - 1) d ≤ ∑_{x ∈ C} ∑_{y ∈ C} hammingDist x y ≤ (1 - 1 / q) n |C| ^ 2`. -/
theorem sum_hammingDist_bounds {C : Finset (ι → α)} (hq : 1 ≤ Fintype.card α) :
    (C.card : ℝ) * ((C.card : ℝ) - 1) * ((C : Set (ι → α)).hammingMinDist : ℝ) ≤
        ∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ) ∧
      ∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ) ≤
        (1 - (Fintype.card α : ℝ)⁻¹) * (Fintype.card ι : ℝ) * (C.card : ℝ) ^ 2 := by
  constructor
  · have hlow_nat : C.card * (C.card - 1) * (C : Set (ι → α)).hammingMinDist ≤
        ∑ x ∈ C, ∑ y ∈ C, hammingDist x y := by
      calc C.card * (C.card - 1) * (C : Set (ι → α)).hammingMinDist
          = ∑ x ∈ C, (C.erase x).card * (C : Set (ι → α)).hammingMinDist := by
            rw [Finset.sum_congr rfl fun x hx ↦ by rw [Finset.card_erase_of_mem hx]]
            rw [Finset.sum_const, smul_eq_mul, mul_assoc]
        _ = ∑ x ∈ C, ∑ _y ∈ C.erase x, (C : Set (ι → α)).hammingMinDist := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ C, ∑ y ∈ C.erase x, hammingDist x y := by
            refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
            have hne : y ≠ x := (Finset.mem_erase.mp hy).1
            exact Set.hammingMinDist_le hx (Finset.mem_erase.mp hy).2 hne.symm
        _ = ∑ x ∈ C, ∑ y ∈ C, hammingDist x y := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [← Finset.add_sum_erase C (fun y ↦ hammingDist x y) hx, hammingDist_self, zero_add]
    by_cases h0 : C.card = 0
    · rw [h0]
      simp only [Nat.cast_zero, zero_mul]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    · have h1 : 1 ≤ C.card := Nat.pos_of_ne_zero h0
      have hcast : ((C.card * (C.card - 1) * (C : Set (ι → α)).hammingMinDist : ℕ) : ℝ) ≤
          ((∑ x ∈ C, ∑ y ∈ C, hammingDist x y : ℕ) : ℝ) := Nat.cast_le.mpr hlow_nat
      simpa [Nat.cast_sub h1] using hcast
  · have hnat := TauCeti.card_mul_sum_hammingDist_le C
    have hq_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hq
    have hreal : (Fintype.card α : ℝ) * (∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ)) ≤
        ((Fintype.card α : ℝ) - 1) * (Fintype.card ι : ℝ) * (C.card : ℝ) ^ 2 := by
      have hc : ((Fintype.card α * ∑ x ∈ C, ∑ y ∈ C, hammingDist x y : ℕ) : ℝ) ≤
          ((Fintype.card ι * (Fintype.card α - 1) * C.card ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      have hc' : (Fintype.card α : ℝ) * (∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ)) ≤
          (Fintype.card ι : ℝ) * ((Fintype.card α : ℝ) - 1) * (C.card : ℝ) ^ 2 := by
        simpa [Nat.cast_sub hq] using hc
      linarith
    have hdiv : ∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ) ≤
        (((Fintype.card α : ℝ) - 1) * (Fintype.card ι : ℝ) * (C.card : ℝ) ^ 2) /
          (Fintype.card α : ℝ) :=
      (le_div_iff₀' hq_pos).mpr hreal
    have hrhs : (((Fintype.card α : ℝ) - 1) * (Fintype.card ι : ℝ) * (C.card : ℝ) ^ 2) /
        (Fintype.card α : ℝ) =
        (1 - (Fintype.card α : ℝ)⁻¹) * (Fintype.card ι : ℝ) * (C.card : ℝ) ^ 2 := by
      field_simp [hq_pos.ne']
    linarith

/-- **The Plotkin bound (real-floor form)**: for any finite `q`-ary block code `C` of length `n`
(`q ≥ 1`) whose minimum Hamming distance `d` satisfies `(1 - 1 / q) * n < d`,
`C.card ≤ ⌊d / (d - (1 - 1 / q) * n)⌋`. -/
theorem plotkin_bound {C : Finset (ι → α)} (hq : 1 ≤ Fintype.card α)
    (hd : (1 - (Fintype.card α : ℝ)⁻¹) * (Fintype.card ι : ℝ) <
      ((C : Set (ι → α)).hammingMinDist : ℝ)) :
    C.card ≤ Nat.floor (((C : Set (ι → α)).hammingMinDist : ℝ) /
      (((C : Set (ι → α)).hammingMinDist : ℝ) -
        (1 - (Fintype.card α : ℝ)⁻¹) * (Fintype.card ι : ℝ))) := by
  have hden : 0 < ((C : Set (ι → α)).hammingMinDist : ℝ) -
      (1 - (Fintype.card α : ℝ)⁻¹) * (Fintype.card ι : ℝ) := sub_pos.mpr hd
  apply Nat.le_floor
  rw [le_div_iff₀ hden]
  by_cases h0 : C.card = 0
  · rw [h0]
    simp only [Nat.cast_zero, zero_mul]
    exact Nat.cast_nonneg _
  · have hC_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    obtain ⟨hlow, hup⟩ := sum_hammingDist_bounds (C := C) hq
    have hmul : (C.card : ℝ) * ((C.card : ℝ) * (((C : Set (ι → α)).hammingMinDist : ℝ) -
        (1 - (Fintype.card α : ℝ)⁻¹) * (Fintype.card ι : ℝ))) ≤
        (C.card : ℝ) * ((C : Set (ι → α)).hammingMinDist : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left hmul hC_pos

/-- **Shortened Plotkin bound**: for any reduced length `n' ≤ Fintype.card ι` satisfying
`(q - 1) n' < q d`, every code `C` of pairwise distance at least `d` satisfies
`C.card ≤ q ^ (n - n') * ((q * d) / (q * d - (q - 1) * n'))`. -/
theorem plotkin_bound_shortened {C : Finset (ι → α)} {d n' : ℕ}
    (hn' : n' ≤ Fintype.card ι)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (h : (Fintype.card α - 1) * n' < Fintype.card α * d) :
    C.card ≤ Fintype.card α ^ (Fintype.card ι - n') *
      ((Fintype.card α * d) / (Fintype.card α * d - (Fintype.card α - 1) * n')) := by
  classical
  obtain ⟨s, hs_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := Fintype.card ι - n') (by simp)
  let proj : (ι → α) → (s → α) := fun x i ↦ x i.1
  let fiber : (s → α) → Finset (ι → α) := fun p ↦ C.filter (fun x ↦ proj x = p)
  have hpart : C.card = ∑ p : s → α, (fiber p).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := C) (t := (Finset.univ : Finset (s → α)))
      (f := proj) (fun _ _ ↦ Finset.mem_univ _)
    exact h1
  have hcompl_card : Fintype.card {i : ι // i ∉ s} = n' := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hs_card.2]
    omega
  have hfiber_le : ∀ p : s → α, (fiber p).card ≤
      (Fintype.card α * d) / (Fintype.card α * d - (Fintype.card α - 1) * n') := by
    intro p
    let rest : (ι → α) → ({i : ι // i ∉ s} → α) := fun x j ↦ x j.1
    have hrest_inj : Set.InjOn rest (fiber p : Set (ι → α)) := by
      intro x hx y hy hxy
      have hxp : proj x = p := (Finset.mem_filter.mp hx).2
      have hyp : proj y = p := (Finset.mem_filter.mp hy).2
      funext i
      by_cases hi : i ∈ s
      · exact (congrFun hxp ⟨i, hi⟩).trans (congrFun hyp ⟨i, hi⟩).symm
      · exact congrFun hxy ⟨i, hi⟩
    have hrest_dist : ∀ u ∈ (fiber p).image rest, ∀ v ∈ (fiber p).image rest, u ≠ v →
        d ≤ hammingDist u v := by
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := fun heq ↦ huv (congrArg rest heq)
      have hxC : x ∈ C := (Finset.mem_filter.mp hx).1
      have hyC : y ∈ C := (Finset.mem_filter.mp hy).1
      have hxp : proj x = p := (Finset.mem_filter.mp hx).2
      have hyp : proj y = p := (Finset.mem_filter.mp hy).2
      have hd_eq : hammingDist (rest x) (rest y) = hammingDist x y := by
        rw [hammingDist, hammingDist]
        refine Finset.card_bij (fun (j : {i : ι // i ∉ s}) _ ↦ j.1)
          (fun j hj ↦ ?_) (fun _ _ _ _ heq ↦ Subtype.ext heq) (fun i hi ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have his : i ∉ s := fun his ↦ hi ((congrFun hxp ⟨i, his⟩).trans
            (congrFun hyp ⟨i, his⟩).symm)
          exact ⟨⟨i, his⟩, by simpa [rest] using hi, rfl⟩
      rw [hd_eq]
      exact hdist x hxC y hyC hxy
    have hcard_img : ((fiber p).image rest).card = (fiber p).card :=
      Finset.card_image_of_injOn hrest_inj
    rw [← hcard_img]
    exact (TauCeti.card_le_maxHammingCodeCard hrest_dist hcompl_card rfl).trans
      (TauCeti.maxHammingCodeCard_plotkin_le h)
  calc C.card = ∑ p : s → α, (fiber p).card := hpart
    _ ≤ ∑ _p : s → α, (Fintype.card α * d) /
        (Fintype.card α * d - (Fintype.card α - 1) * n') :=
        Finset.sum_le_sum fun p _ ↦ hfiber_le p
    _ = Fintype.card α ^ (Fintype.card ι - n') *
        ((Fintype.card α * d) / (Fintype.card α * d - (Fintype.card α - 1) * n')) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hs_card.2,
          smul_eq_mul]

end PlotkinBound

/-! ### The `q`-ary Johnson radius, bounded-weight Johnson, and Elias–Bassalygo specialization -/

section JohnsonAndEliasBassalygo

/-- The `q`-ary Johnson radius
`J_q(n, d) = (1 - 1 / q) * n * (1 - √(1 - (q / (q - 1)) * (d / n)))`. -/
noncomputable def qAryJohnsonRadius (q n d : ℕ) : ℝ :=
  (1 - (q : ℝ)⁻¹) * (n : ℝ) * (1 - Real.sqrt (1 - (q : ℝ) / ((q : ℝ) - 1) * (d : ℝ) / (n : ℝ)))

/-- Definitional unfolding of `qAryJohnsonRadius`. -/
theorem qAryJohnsonRadius_def (q n d : ℕ) :
    qAryJohnsonRadius q n d =
      (1 - (q : ℝ)⁻¹) * (n : ℝ) *
        (1 - Real.sqrt (1 - (q : ℝ) / ((q : ℝ) - 1) * (d : ℝ) / (n : ℝ))) := by
  rfl

/-- `qAryJohnsonRadius q 0 d = 0`. -/
@[simp, grind =]
theorem qAryJohnsonRadius_zero_middle (q d : ℕ) : qAryJohnsonRadius q 0 d = 0 := by
  rw [qAryJohnsonRadius_def]
  simp

/-- `qAryJohnsonRadius q n 0 = 0`. -/
@[simp, grind =]
theorem qAryJohnsonRadius_zero_right (q n : ℕ) : qAryJohnsonRadius q n 0 = 0 := by
  rw [qAryJohnsonRadius_def]
  simp

/-- In the valid regime `2 ≤ q`, `0 < n`, and `q * d ≤ (q - 1) * n` (where the square-root
radicand lies in `[0, 1]`), the `q`-ary Johnson radius is nonnegative. -/
theorem qAryJohnsonRadius_nonneg {q n d : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (hdn : q * d ≤ (q - 1) * n) :
    0 ≤ qAryJohnsonRadius q n d := by
  rw [qAryJohnsonRadius_def]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrad_nonneg : 0 ≤ 1 - (q : ℝ) / ((q : ℝ) - 1) * (d : ℝ) / (n : ℝ) := by
    have hqd : (q : ℝ) * (d : ℝ) ≤ ((q : ℝ) - 1) * (n : ℝ) := by
      have h1 : 1 ≤ q := by omega
      have hcast : ((q * d : ℕ) : ℝ) ≤ (((q - 1) * n : ℕ) : ℝ) := Nat.cast_le.mpr hdn
      simpa [Nat.cast_sub h1] using hcast
    have hdiv : (q : ℝ) / ((q : ℝ) - 1) * (d : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos, mul_comm, ← mul_div_assoc, div_le_iff₀ hq1_pos]
      linarith
    linarith
  have h1q : 0 ≤ 1 - (q : ℝ)⁻¹ := by
    have : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
    linarith
  have hterm_nonneg : 0 ≤ (q : ℝ) / ((q : ℝ) - 1) * (d : ℝ) / (n : ℝ) := by positivity
  have hsqrt_le : Real.sqrt (1 - (q : ℝ) / ((q : ℝ) - 1) * (d : ℝ) / (n : ℝ)) ≤ 1 := by
    have hsq := Real.sq_sqrt hrad_nonneg
    have hnn := Real.sqrt_nonneg (1 - (q : ℝ) / ((q : ℝ) - 1) * (d : ℝ) / (n : ℝ))
    nlinarith
  exact mul_nonneg (mul_nonneg h1q hn_pos.le) (sub_nonneg.mpr hsqrt_le)

/-- For `2 ≤ q`, `0 < n`, and `q * d ≤ (q - 1) * n`, any radius `w < qAryJohnsonRadius q n d`
lies strictly below `(1 - 1 / q) * n` and makes the Elias–Bassalygo quadratic
`w ^ 2 - 2 * (1 - 1 / q) * n * w + (1 - 1 / q) * n * d` strictly positive. -/
theorem elias_quadratic_pos_of_lt_qAryJohnsonRadius {q n d : ℕ} {w : ℝ}
    (hq : 2 ≤ q) (hn : 0 < n) (hdn : q * d ≤ (q - 1) * n)
    (hw : w < qAryJohnsonRadius q n d) :
    w < (1 - (q : ℝ)⁻¹) * (n : ℝ) ∧
      0 < w ^ 2 - 2 * (1 - (q : ℝ)⁻¹) * (n : ℝ) * w + (1 - (q : ℝ)⁻¹) * (n : ℝ) * (d : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set θ : ℝ := (1 - (q : ℝ)⁻¹) * (n : ℝ)
  have hθ_eq : θ = ((q : ℝ) - 1) * (n : ℝ) / (q : ℝ) := by
    dsimp [θ]
    field_simp [hq_pos.ne']
  have hθ_pos : 0 < θ := by
    rw [hθ_eq]
    positivity
  set r : ℝ := 1 - (q : ℝ) / ((q : ℝ) - 1) * (d : ℝ) / (n : ℝ)
  have hr_nonneg : 0 ≤ r := by
    have hqd : (q : ℝ) * (d : ℝ) ≤ ((q : ℝ) - 1) * (n : ℝ) := by
      have h1 : 1 ≤ q := by omega
      have hcast : ((q * d : ℕ) : ℝ) ≤ (((q - 1) * n : ℕ) : ℝ) := Nat.cast_le.mpr hdn
      simpa [Nat.cast_sub h1] using hcast
    have hdiv : (q : ℝ) / ((q : ℝ) - 1) * (d : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos, mul_comm, ← mul_div_assoc, div_le_iff₀ hq1_pos]
      linarith
    dsimp [r]
    linarith
  have hw' : w < θ * (1 - Real.sqrt r) := by
    simpa [qAryJohnsonRadius_def, θ, r] using hw
  have hsqrt_nonneg : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hw_lt_θ : w < θ := by nlinarith
  have hθ_sub_gt : θ * Real.sqrt r < θ - w := by linarith
  have hsq : (θ * Real.sqrt r) ^ 2 < (θ - w) ^ 2 := by
    have hnonneg : 0 ≤ θ * Real.sqrt r := mul_nonneg hθ_pos.le hsqrt_nonneg
    nlinarith
  have hθr : (θ * Real.sqrt r) ^ 2 = θ ^ 2 - θ * (d : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hr_nonneg]
    dsimp [r]
    rw [hθ_eq]
    field_simp [hq_pos.ne', hq1_pos.ne', hn_pos.ne']
  refine ⟨hw_lt_θ, ?_⟩
  nlinarith

/-- **Bounded-weight Johnson bound**: for a `q`-ary code `C : Finset (ι → α)` (`|ι| > 0`,
`|α| > 1`, `Zero α`) where every codeword has Hamming weight at most `w ≤ (1 - 1 / q) n` and
distinct codewords are at distance at least `d`, whenever
`D = d - 2 w + q w^2 / ((q - 1) n) > 0`, one has `|C| ≤ d / D`. -/
theorem johnson_boundedWeight_bound {ι α : Type*} [Fintype ι] [Fintype α] [Zero α] [DecidableEq α]
    (hι : 0 < Fintype.card ι) (hα : 1 < Fintype.card α) {C : Finset (ι → α)} {d w : ℕ}
    (hw : ∀ c ∈ C, hammingNorm c ≤ w)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hwr : (w : ℝ) ≤ (1 - (Fintype.card α : ℝ)⁻¹) * (Fintype.card ι : ℝ))
    (hden : 0 < (d : ℝ) - 2 * (w : ℝ) +
      (Fintype.card α : ℝ) * (w : ℝ) ^ 2 /
        (((Fintype.card α : ℝ) - 1) * (Fintype.card ι : ℝ))) :
    (C.card : ℝ) ≤ (d : ℝ) / ((d : ℝ) - 2 * (w : ℝ) +
      (Fintype.card α : ℝ) * (w : ℝ) ^ 2 /
        (((Fintype.card α : ℝ) - 1) * (Fintype.card ι : ℝ))) := by
  have hq_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by positivity
  have hq1_pos : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_le.mpr hα
    linarith
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hι
  by_cases h0 : C.card = 0
  · rw [h0]
    simp only [Nat.cast_zero]
    exact div_nonneg (Nat.cast_nonneg d) hden.le
  · have hC_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hineq := TauCeti.boundedWeight_johnson_ineq hι hα hw hdist hwr
    have hfrac : (w : ℝ) ^ 2 / ((1 - (Fintype.card α : ℝ)⁻¹) * (Fintype.card ι : ℝ)) =
        (Fintype.card α : ℝ) * (w : ℝ) ^ 2 /
          (((Fintype.card α : ℝ) - 1) * (Fintype.card ι : ℝ)) := by
      field_simp [hq_pos.ne', hq1_pos.ne', hn_pos.ne']
    rw [hfrac] at hineq
    have hmul : (C.card : ℝ) * ((C.card : ℝ) * ((d : ℝ) - 2 * (w : ℝ) +
        (Fintype.card α : ℝ) * (w : ℝ) ^ 2 /
          (((Fintype.card α : ℝ) - 1) * (Fintype.card ι : ℝ)))) ≤
        (C.card : ℝ) * (d : ℝ) := by
      linarith
    have hlin : (C.card : ℝ) * ((d : ℝ) - 2 * (w : ℝ) +
        (Fintype.card α : ℝ) * (w : ℝ) ^ 2 /
          (((Fintype.card α : ℝ) - 1) * (Fintype.card ι : ℝ))) ≤ (d : ℝ) :=
      le_of_mul_le_mul_left hmul hC_pos
    exact (le_div_iff₀ hden).mpr hlin

/-- Integer-floor form of the bounded-weight Johnson bound. -/
theorem johnson_boundedWeight_floor_bound {ι α : Type*}
    [Fintype ι] [Fintype α] [Zero α] [DecidableEq α]
    (hι : 0 < Fintype.card ι) (hα : 1 < Fintype.card α) {C : Finset (ι → α)} {d w : ℕ}
    (hw : ∀ c ∈ C, hammingNorm c ≤ w)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hwr : (w : ℝ) ≤ (1 - (Fintype.card α : ℝ)⁻¹) * (Fintype.card ι : ℝ))
    (hden : 0 < (d : ℝ) - 2 * (w : ℝ) +
      (Fintype.card α : ℝ) * (w : ℝ) ^ 2 /
        (((Fintype.card α : ℝ) - 1) * (Fintype.card ι : ℝ))) :
    C.card ≤ Nat.floor ((d : ℝ) / ((d : ℝ) - 2 * (w : ℝ) +
      (Fintype.card α : ℝ) * (w : ℝ) ^ 2 /
        (((Fintype.card α : ℝ) - 1) * (Fintype.card ι : ℝ)))) :=
  Nat.le_floor (johnson_boundedWeight_bound hι hα hw hdist hwr hden)

/-- Specialization of `TauCeti.elias_bound` to any integer radius
`w < qAryJohnsonRadius q n d` in the regime `q * d ≤ (q - 1) * n`. -/
theorem elias_bassalygo_of_lt_qAryJohnsonRadius {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α]
    (hι : 0 < Fintype.card ι) (hα : 1 < Fintype.card α) {C : Finset (ι → α)} {d w : ℕ}
    (hdn : Fintype.card α * d ≤ (Fintype.card α - 1) * Fintype.card ι)
    (hw : (w : ℝ) < qAryJohnsonRadius (Fintype.card α) (Fintype.card ι) d)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    (C.card : ℝ) ≤
      (((1 - (Fintype.card α : ℝ)⁻¹) * (Fintype.card ι : ℝ) * (d : ℝ)) /
        ((w : ℝ) ^ 2 - 2 * (1 - (Fintype.card α : ℝ)⁻¹) * (Fintype.card ι : ℝ) * (w : ℝ) +
          (1 - (Fintype.card α : ℝ)⁻¹) * (Fintype.card ι : ℝ) * (d : ℝ))) *
        ((Fintype.card α : ℝ) ^ Fintype.card ι /
          (TauCeti.hammingBallVolume (Fintype.card α) (Fintype.card ι) w : ℝ)) := by
  obtain ⟨hwr, hden⟩ := elias_quadratic_pos_of_lt_qAryJohnsonRadius hα hι hdn hw
  exact TauCeti.elias_bound hι hα hdist hwr.le hden

end JohnsonAndEliasBassalygo

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

/-- Sharpness witness: the binary repetition code `{000, 111} ⊆ Fin 3 → ZMod 2` attains exact
equality simultaneously in the Singleton bound (hence is MDS), the Hamming sphere-packing bound
(hence is `1`-perfect), and the real-floor Plotkin bound (`2 = ⌊3 / (3 - 3 / 2)⌋`). -/
theorem witness_binary_repetition_fin_three :
    let C : Finset (Fin 3 → ZMod 2) := {0, Function.const (Fin 3) 1}
    C.card = 2 ∧
      (C : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 ∧
      IsMDSCode C ∧
      C.card * TauCeti.hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin 3))
          (uniqueDecodingRadius (C : Set (Fin 3 → ZMod 2)).hammingMinDist) =
        Fintype.card (ZMod 2) ^ Fintype.card (Fin 3) ∧
      C.card = Nat.floor (((C : Set (Fin 3 → ZMod 2)).hammingMinDist : ℝ) /
        (((C : Set (Fin 3 → ZMod 2)).hammingMinDist : ℝ) -
          (1 - (Fintype.card (ZMod 2) : ℝ)⁻¹) * (Fintype.card (Fin 3) : ℝ))) := by
  dsimp only
  set C : Finset (Fin 3 → ZMod 2) := {0, Function.const (Fin 3) 1}
  have hne : (0 : Fin 3 → ZMod 2) ≠ Function.const (Fin 3) 1 := by decide
  have hcard : C.card = 2 := Finset.card_pair hne
  have hdist : hammingDist (0 : Fin 3 → ZMod 2) (Function.const (Fin 3) 1) = 3 := by decide
  have hmin : (C : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 := by
    rw [show (C : Set (Fin 3 → ZMod 2)) = {0, Function.const (Fin 3) 1} by simp [C],
      Set.hammingMinDist_pair, hdist]
  refine ⟨hcard, hmin, ?_, ?_, ?_⟩
  · rw [isMDSCode_iff, hcard, hmin]
    decide
  · rw [hcard, hmin, uniqueDecodingRadius_def, TauCeti.hammingBallVolume_def]
    decide
  · rw [hcard, hmin]
    have hval : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) -
        (1 - (Fintype.card (ZMod 2) : ℝ)⁻¹) * (Fintype.card (Fin 3) : ℝ)) = 2 := by
      norm_num
    rw [hval]
    norm_num

/-- Negative non-vacuity witness for `IsMDSCode`: the two-word binary code `{000, 110}` in
`Fin 3 → ZMod 2` has minimum distance `2`, size `2 < 2 ^ (3 - 2 + 1) = 4`, and is not MDS. -/
theorem witness_not_isMDSCode_fin_three :
    let C : Finset (Fin 3 → ZMod 2) := {0, ![1, 1, 0]}
    C.card = 2 ∧ (C : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 ∧ ¬ IsMDSCode C := by
  dsimp only
  set C : Finset (Fin 3 → ZMod 2) := {0, ![1, 1, 0]}
  have hne : (0 : Fin 3 → ZMod 2) ≠ ![1, 1, 0] := by decide
  have hcard : C.card = 2 := Finset.card_pair hne
  have hdist : hammingDist (0 : Fin 3 → ZMod 2) ![1, 1, 0] = 2 := by decide
  have hmin : (C : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 := by
    rw [show (C : Set (Fin 3 → ZMod 2)) = {0, ![1, 1, 0]} by simp [C],
      Set.hammingMinDist_pair, hdist]
  refine ⟨hcard, hmin, ?_⟩
  rw [isMDSCode_iff, hcard, hmin]
  decide

/-- Sharpness witness: the ternary tetracode (`Fin 4 → ZMod 3`, size `9`, minimum distance `3`)
is MDS and attains exact equality in the ternary Plotkin bound
`9 = ⌊3 / (3 - (1 - 1 / 3) · 4)⌋`. -/
theorem witness_ternary_tetracode_mds_and_plotkin :
    ∃ C : Finset (Fin 4 → ZMod 3),
      C.card = 9 ∧ (C : Set (Fin 4 → ZMod 3)).hammingMinDist = 3 ∧ IsMDSCode C ∧
      C.card = Nat.floor (((C : Set (Fin 4 → ZMod 3)).hammingMinDist : ℝ) /
        (((C : Set (Fin 4 → ZMod 3)).hammingMinDist : ℝ) -
          (1 - (Fintype.card (ZMod 3) : ℝ)⁻¹) * (Fintype.card (Fin 4) : ℝ))) := by
  classical
  let C : Finset (Fin 4 → ZMod 3) := (TauCeti.tetracode : Set (Fin 4 → ZMod 3)).toFinset
  have hcard : C.card = 9 := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact TauCeti.natCard_tetracode
  have hmin : (C : Set (Fin 4 → ZMod 3)).hammingMinDist = 3 := by
    have hcoe : (C : Set (Fin 4 → ZMod 3)) = (TauCeti.tetracode : Set (Fin 4 → ZMod 3)) :=
      Set.coe_toFinset _
    rw [hcoe, TauCeti.hammingMinDist_tetracode]
  refine ⟨C, hcard, hmin, ?_, ?_⟩
  · rw [isMDSCode_iff, hcard, hmin]
    decide
  · rw [hcard, hmin]
    have hval : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) -
        (1 - (Fintype.card (ZMod 3) : ℝ)⁻¹) * (Fintype.card (Fin 4) : ℝ)) = 9 := by
      norm_num
    rw [hval]
    norm_num

/-- Non-vacuity witness for `gilbert_varshamov_bound`: for `q = 2, n = 5, d = 3`,
`V_2(5, 2) = 16 < 32`, yielding a binary code of size at least `2` and minimum distance at
least `3`. -/
theorem witness_gilbert_varshamov_binary_five_three :
    ∃ C : Finset (Fin 5 → ZMod 2), 2 ≤ C.card ∧
      3 ≤ (C : Set (Fin 5 → ZMod 2)).hammingMinDist ∧ 32 ≤ C.card * 16 := by
  have hball : TauCeti.hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin 5)) (3 - 1) =
      16 := by
    rw [TauCeti.hammingBallVolume_def]; decide
  have hvol : TauCeti.hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin 5)) (3 - 1) <
      Fintype.card (ZMod 2) ^ Fintype.card (Fin 5) := by
    rw [hball]; decide
  obtain ⟨C, h2, hd, hbound⟩ := gilbert_varshamov_bound (ι := Fin 5) (α := ZMod 2) (d := 3)
    (by decide) hvol
  rw [hball] at hbound
  exact ⟨C, h2, hd, by simpa using hbound⟩

/-- Non-vacuity witness for `plotkin_bound_shortened`: for `q = 2, n = 5, d = 2, n' = 3`,
`(2 - 1) * 3 = 3 < 4 = 2 * 2`, yielding `C.card ≤ 2 ^ 2 * (4 / 1) = 16` for every binary code of
length `5` and pairwise distance at least `2`. -/
theorem witness_plotkin_shortened_binary_five_two {C : Finset (Fin 5 → ZMod 2)}
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ hammingDist x y) :
    C.card ≤ 16 := by
  have h := plotkin_bound_shortened (C := C) (d := 2) (n' := 3) (by decide) hdist (by decide)
  simpa using h

/-- Concrete non-vacuity witness for `elias_bassalygo_of_lt_qAryJohnsonRadius`: for binary codes
of length `8` and pairwise distance at least `4`, we have `q * d = 8 ≤ 8 = (q - 1) * n` and
`w = 2 < 4 = J_2(8, 4)`, bounding `|C| ≤ 1024 / 37` (hence `|C| ≤ 27`), and a concrete 4-word
binary code of pairwise distance `≥ 4` inhabits the hypotheses. -/
theorem witness_elias_bassalygo_binary_eight_four :
    (∃ C : Finset (Fin 8 → ZMod 2), C.card = 4 ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 4 ≤ hammingDist x y) ∧
    (∀ C : Finset (Fin 8 → ZMod 2),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 4 ≤ hammingDist x y) →
        (C.card : ℝ) ≤ 1024 / 37 ∧ C.card ≤ 27) := by
  constructor
  · let w0 : Fin 8 → ZMod 2 := ![0, 0, 0, 0, 0, 0, 0, 0]
    let w1 : Fin 8 → ZMod 2 := ![1, 1, 1, 1, 0, 0, 0, 0]
    let w2 : Fin 8 → ZMod 2 := ![0, 0, 0, 0, 1, 1, 1, 1]
    let w3 : Fin 8 → ZMod 2 := ![1, 1, 1, 1, 1, 1, 1, 1]
    refine ⟨{w0, w1, w2, w3}, ?_, ?_⟩
    · have h01 : w0 ≠ w1 := by decide
      have h02 : w0 ≠ w2 := by decide
      have h03 : w0 ≠ w3 := by decide
      have h12 : w1 ≠ w2 := by decide
      have h13 : w1 ≠ w3 := by decide
      have h23 : w2 ≠ w3 := by decide
      simp [Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact absurd rfl hxy
      · decide
      · decide
      · decide
      · decide
      · exact absurd rfl hxy
      · decide
      · decide
      · decide
      · decide
      · exact absurd rfl hxy
      · decide
      · decide
      · decide
      · decide
      · exact absurd rfl hxy
  · intro C hdist
    have hlt : ((2 : ℕ) : ℝ) <
        qAryJohnsonRadius (Fintype.card (ZMod 2)) (Fintype.card (Fin 8)) 4 := by
      rw [qAryJohnsonRadius_def]
      have hcard2 : (Fintype.card (ZMod 2) : ℝ) = 2 := by norm_num
      have hcard8 : (Fintype.card (Fin 8) : ℝ) = 8 := by norm_num
      rw [hcard2, hcard8]
      norm_num
    have heb := elias_bassalygo_of_lt_qAryJohnsonRadius (C := C) (d := 4) (w := 2)
      (by decide) (by decide) (by decide) hlt hdist
    have hball : TauCeti.hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin 8)) 2 =
        37 := by
      rw [TauCeti.hammingBallVolume_def]; decide
    rw [hball] at heb
    have hval : (C.card : ℝ) ≤ 1024 / 37 := by
      have hnum : (((1 - (Fintype.card (ZMod 2) : ℝ)⁻¹) * (Fintype.card (Fin 8) : ℝ) * (4 : ℝ)) /
          (((2 : ℕ) : ℝ) ^ 2 -
              2 * (1 - (Fintype.card (ZMod 2) : ℝ)⁻¹) * (Fintype.card (Fin 8) : ℝ) *
                ((2 : ℕ) : ℝ) +
            (1 - (Fintype.card (ZMod 2) : ℝ)⁻¹) * (Fintype.card (Fin 8) : ℝ) * (4 : ℝ))) *
          ((Fintype.card (ZMod 2) : ℝ) ^ Fintype.card (Fin 8) / ((37 : ℕ) : ℝ)) = 1024 / 37 := by
        norm_num
      linarith
    have hnat : C.card ≤ 27 := by
      by_contra hgt
      have h28 : (28 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast (show 28 ≤ C.card by omega)
      linarith
    exact ⟨hval, hnat⟩

end Witnesses

end InformationTheory.CodingBounds
