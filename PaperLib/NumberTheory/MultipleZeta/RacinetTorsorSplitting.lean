module

public import PaperLib.NumberTheory.MultipleZeta.RacinetAnalyticPoint
public import PaperLib.NumberTheory.MultipleZeta.RacinetWeightLift
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# $\mathsf{DM}_0$-Torsor Transitivity, Even Rational Point, and Splitting of $\mathcal{Z}^f$

Assuming the single published action theorem that left Ihara multiplication by $\mathsf{DM}_0(R)$
preserves $\mathsf{DM}(R)$ for every commutative $\mathbb{Q}$-algebra $R$, this module proves:

1. **Torsor transitivity (`exists_dmZero_iharaMul_eq`)**: any two elements
   $H_1, H_2 \in \mathsf{DM}_\mu(R)$ differ by left Ihara action of some $G \in \mathsf{DM}_0(R)$,
   constructed weight-by-weight from `exists_dmZero_weight_lift`.
2. **Even rational point (`exists_even_isInDMLambda_rat_one`)**: starting from the real analytic
   point in $\mathsf{DM}_1(\mathbb{R})$ (`exists_isInDMLambda_real_one`), weight-by-weight
   rationalization and evenization produce an even rational point
   $\Phi_{\mathrm{even}} \in \mathsf{DM}_1(\mathbb{Q})$.
3. **Polynomial section (`exists_isInDMLambda_poly_X`)**: weight-scaling $\Phi_{\mathrm{even}}$
   by $X^{|w|/2}$ yields $\Phi_X \in \mathsf{DM}_X(\mathbb{Q}[X])$.
4. **Splitting isomorphism (`exists_formalMZVAlgebra_algEquiv_polyTensorUEADual_of_action`)**:
   combines the torsor splitting $\mathcal{Z}^f \simeq \mathbb{Q}[X] \otimes_{\mathbb{Q}}
   \mathcal{Z}^f_0$ with `formalMZVZeroAlgEquivGradedDualUEA` to obtain a $\mathbb{Q}$-algebra
   isomorphism $\mathcal{Z}^f \simeq \mathbb{Q}[X] \otimes_{\mathbb{Q}} \mathcal{U}(L)^\vee$
   sending $\zeta^f(2)$ to $X \otimes 1$.

## References

* G. Racinet, *Doubles mélanges des polylogarithmes multiples aux racines de l'unité*,
  *Publ. Math. IHÉS* **95** (2002), 185–231, DOI: `10.1007/s102400200004`, §§3–4.
* K. Ihara, M. Kaneko, and D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, *Compos. Math.* **142** (2006), no. 2, 307–338, DOI: `10.1112/S0010437X0500182X`.
* H. Furusho, *Double shuffle relation for associators*, *Ann. of Math. (2)* **174** (2011),
  no. 1, 341–360, DOI: `10.4007/annals.2011.174.1.9`.
-/

public section

open MultipleZeta Finset
open scoped TensorProduct

namespace PaperLib.MultipleZeta

/-! ### Section 1: Leading-Term and Linearization Lemmas -/

section LeadingAndLinearization

private lemma isInDMLambda_iharaMul_of_action
    (haction : ∀ (R : Type) [CommRing R] [Algebra ℚ R] {G H : DoubleShuffleSeries R},
      IsInDMZero G → IsInDM H → IsInDM (iharaMul G H))
    {R : Type} [CommRing R] [Algebra ℚ R] {μ : R} {G H : DoubleShuffleSeries R}
    (hG : IsInDMZero G) (hH : IsInDMLambda μ H) :
    IsInDMLambda μ (iharaMul G H) := by
  refine ⟨haction R hG hH.1, ?_⟩
  rw [iharaMul_coeff_x_y_of_degOne_zero hG.1.coeff_nil hH.1.coeff_nil hG.1.1 hH.1.1 hH.1.2.1,
    hG.2, hH.2, zero_add]

private lemma isInDMZero_iharaMul_of_action
    (haction : ∀ (R : Type) [CommRing R] [Algebra ℚ R] {G H : DoubleShuffleSeries R},
      IsInDMZero G → IsInDM H → IsInDM (iharaMul G H))
    {R : Type} [CommRing R] [Algebra ℚ R] {G H : DoubleShuffleSeries R}
    (hG : IsInDMZero G) (hH : IsInDMZero H) :
    IsInDMZero (iharaMul G H) :=
  isInDMLambda_iharaMul_of_action haction hG hH

private lemma invSeries_coeff_eq_zero_of_lt {R : Type*} [CommRing R]
    {G : DoubleShuffleSeries R} {n : ℕ} (hG0 : G.coeff [] = 1)
    (hGlt : ∀ u : List HoffmanLetter, 1 ≤ u.length → u.length < n → G.coeff u = 0) :
    ∀ w : List HoffmanLetter, 1 ≤ w.length → w.length < n →
      (WordPowerSeries.invSeries G).coeff w = 0 := by
  intro w hw1 hwn
  have hmul : (G * WordPowerSeries.invSeries G).coeff w = 0 := by
    rw [WordPowerSeries.mul_invSeries_self hG0, WordPowerSeries.coeff_one_of_ne_nil
      (List.ne_nil_of_length_pos (by omega))]
  rw [WordPowerSeries.coeff_mul, Finset.sum_eq_single (0 : Fin (w.length + 1))] at hmul
  · simpa [hG0] using hmul
  · intro i _ hi0
    have hpos : 1 ≤ (w.take i.val).length := by
      have hi0' : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      rw [List.length_take]; have := i.isLt; omega
    have hlt : (w.take i.val).length < n := lt_of_le_of_lt (List.length_take_le' _ _) hwn
    rw [hGlt _ hpos hlt, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma kappaLetter_coeff_eq_of_le {R : Type*} [CommRing R]
    {G : DoubleShuffleSeries R} {n : ℕ} (hG0 : G.coeff [] = 1)
    (hGlt : ∀ u : List HoffmanLetter, 1 ≤ u.length → u.length < n → G.coeff u = 0)
    (a : HoffmanLetter) {w : List HoffmanLetter} (hw : w.length ≤ n) :
    (kappaLetter G a).coeff w = (WordPowerSeries.ofWord [a] : DoubleShuffleSeries R).coeff w := by
  cases a with
  | x => rw [kappaLetter_x]
  | y =>
    have hinv0 : (WordPowerSeries.invSeries G).coeff [] = 1 :=
      WordPowerSeries.invSeries_coeff_nil G
    have hinvlt := invSeries_coeff_eq_zero_of_lt hG0 hGlt
    rw [kappaLetter_y, mul_assoc, WordPowerSeries.coeff_mul]
    have hright : ∀ v : List HoffmanLetter, v.length ≤ n →
        (WordPowerSeries.ofWord [HoffmanLetter.y] * G : DoubleShuffleSeries R).coeff v =
          (WordPowerSeries.ofWord [HoffmanLetter.y] : DoubleShuffleSeries R).coeff v := by
      intro v hv
      rw [WordPowerSeries.coeff_mul]
      by_cases hv1 : 1 ≤ v.length
      · rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · simp only [WordPowerSeries.coeff_ofWord]
          by_cases htake : v.take 1 = [.y]
          · rw [ite_eq_left htake, one_mul]
            by_cases hdrop : v.drop 1 = []
            · have hv_eq : v = [.y] := by
                have := List.take_append_drop 1 v
                rw [htake, hdrop, List.append_nil] at this
                exact this.symm
              rw [hdrop, hG0, ite_eq_left hv_eq]
            · have hpos : 1 ≤ (v.drop 1).length := List.length_pos_iff.mpr hdrop
              have hlt : (v.drop 1).length < n := by rw [List.length_drop]; omega
              have hv_ne : v ≠ [.y] := fun heq ↦ hdrop (by simp [heq])
              rw [hGlt _ hpos hlt, ite_eq_right hv_ne]
          · rw [ite_eq_right htake, zero_mul]
            have hv_ne : v ≠ [.y] := fun heq ↦ htake (by simp [heq])
            rw [ite_eq_right hv_ne]
        · intro i _ hi
          have hne : v.take i.val ≠ [.y] := fun heq ↦ by
            have hlen := congrArg List.length heq
            rw [List.length_take, List.length_singleton] at hlen
            have := i.isLt
            exact hi (Fin.ext (show i.val = 1 by omega))
          rw [WordPowerSeries.coeff_ofWord, ite_eq_right hne, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hv0
        simp [WordPowerSeries.coeff_ofWord]
    have hsum : ∑ i : Fin (w.length + 1),
        (WordPowerSeries.invSeries G).coeff (w.take i.val) *
          (WordPowerSeries.ofWord [HoffmanLetter.y] * G : DoubleShuffleSeries R).coeff
            (w.drop i.val) =
        ∑ i : Fin (w.length + 1),
          (WordPowerSeries.invSeries G).coeff (w.take i.val) *
            (WordPowerSeries.ofWord [HoffmanLetter.y] : DoubleShuffleSeries R).coeff
              (w.drop i.val) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hright (w.drop i.val) (by rw [List.length_drop]; omega)]
    rw [hsum]
    rw [Finset.sum_eq_single (0 : Fin (w.length + 1))]
    · simp [hinv0]
    · intro i _ hi0
      by_cases hdrop : w.drop i.val = [.y]
      · have hpos : 1 ≤ (w.take i.val).length := by
          have hi0' : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          rw [List.length_take]; have := i.isLt; omega
        have hlt : (w.take i.val).length < n := by
          have hadd : (w.take i.val).length + (w.drop i.val).length = w.length := by
            rw [← List.length_append, List.take_append_drop]
          rw [hdrop, List.length_singleton] at hadd; omega
        rw [hinvlt _ hpos hlt, zero_mul]
      · rw [WordPowerSeries.coeff_ofWord, ite_eq_right hdrop, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma kappaWord_coeff_eq_of_le {R : Type*} [CommRing R]
    {G : DoubleShuffleSeries R} {n : ℕ} (hG0 : G.coeff [] = 1)
    (hGlt : ∀ u : List HoffmanLetter, 1 ≤ u.length → u.length < n → G.coeff u = 0)
    (u : List HoffmanLetter) :
    ∀ {w : List HoffmanLetter}, w.length ≤ n →
      (kappaWord G u).coeff w = (WordPowerSeries.ofWord u : DoubleShuffleSeries R).coeff w := by
  induction u with
  | nil => intro w _; simp
  | cons a u ih =>
    intro w hw
    rw [kappaWord_cons, WordPowerSeries.coeff_mul]
    have hof : (WordPowerSeries.ofWord (a :: u) : DoubleShuffleSeries R) =
        WordPowerSeries.ofWord [a] * WordPowerSeries.ofWord u := by
      rw [WordPowerSeries.ofWord_mul_ofWord]; rfl
    rw [hof, WordPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [kappaLetter_coeff_eq_of_le hG0 hGlt a ((List.length_take_le' _ _).trans hw),
      ih (by rw [List.length_drop]; omega)]

private lemma kappaSeries_coeff_eq_of_le {R : Type*} [CommRing R]
    {G : DoubleShuffleSeries R} {n : ℕ} (hG0 : G.coeff [] = 1)
    (hGlt : ∀ u : List HoffmanLetter, 1 ≤ u.length → u.length < n → G.coeff u = 0)
    (H : DoubleShuffleSeries R) {w : List HoffmanLetter} (hw : w.length ≤ n) :
    (kappaSeries G H).coeff w = H.coeff w := by
  rw [coeff_kappaSeries]
  rw [Finset.sum_eq_single w]
  · rw [kappaWord_coeff_eq_of_le hG0 hGlt w hw, WordPowerSeries.coeff_ofWord_self, mul_one]
  · intro u _ huw
    rw [kappaWord_coeff_eq_of_le hG0 hGlt u hw, WordPowerSeries.coeff_ofWord,
      ite_eq_right huw.symm, mul_zero]
  · intro h; exact absurd (mem_wordsOfLengthLT_succ.mpr le_rfl) h

private lemma iharaMul_coeff_lt {R : Type*} [CommRing R]
    {G H : DoubleShuffleSeries R} {n : ℕ} (hG0 : G.coeff [] = 1)
    (hGlt : ∀ u : List HoffmanLetter, 1 ≤ u.length → u.length < n → G.coeff u = 0)
    {w : List HoffmanLetter} (hw : w.length < n) :
    (iharaMul G H).coeff w = H.coeff w := by
  rw [iharaMul_def, WordPowerSeries.coeff_mul, Finset.sum_eq_single (0 : Fin (w.length + 1))]
  · simp [hG0, kappaSeries_coeff_eq_of_le hG0 hGlt H (le_of_lt hw)]
  · intro i _ hi0
    have hpos : 1 ≤ (w.take i.val).length := by
      have hi0' : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      rw [List.length_take]; have := i.isLt; omega
    have hlt : (w.take i.val).length < n := lt_of_le_of_lt (List.length_take_le' _ _) hw
    rw [hGlt _ hpos hlt, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma iharaMul_coeff_eq {R : Type*} [CommRing R]
    {G H : DoubleShuffleSeries R} {n : ℕ} (hn : 1 ≤ n)
    (hG0 : G.coeff [] = 1) (hH0 : H.coeff [] = 1)
    (hGlt : ∀ u : List HoffmanLetter, 1 ≤ u.length → u.length < n → G.coeff u = 0)
    {w : List HoffmanLetter} (hw : w.length = n) :
    (iharaMul G H).coeff w = H.coeff w + G.coeff w := by
  rw [iharaMul_def, WordPowerSeries.coeff_mul]
  have hne : (0 : Fin (w.length + 1)) ≠ Fin.last w.length := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hsub : ({0, Fin.last w.length} : Finset (Fin (w.length + 1))) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
    have h0 : G.coeff (w.take 0) * (kappaSeries G H).coeff (w.drop 0) = H.coeff w := by
      simp [hG0, kappaSeries_coeff_eq_of_le hG0 hGlt H (le_of_eq hw)]
    have hl : G.coeff (w.take w.length) * (kappaSeries G H).coeff (w.drop w.length) =
        G.coeff w := by
      simp [hH0]
    exact congrArg₂ (· + ·) h0 hl
  · intro i _ hnot
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hpos : 1 ≤ (w.take i.val).length := by
      rw [List.length_take]; have := i.isLt
      have hne0 : i.val ≠ 0 := fun h ↦ hnot.1 (Fin.ext h)
      omega
    have hlt : (w.take i.val).length < n := by
      rw [List.length_take]; have := i.isLt
      have hnel : i.val ≠ w.length := fun h ↦ hnot.2 (Fin.ext h)
      omega
    rw [hGlt _ hpos hlt, zero_mul]

private lemma wordWeightY_pos_of_ne_nil {u : List ℕ+} (hu : u ≠ []) : 1 ≤ wordWeightY u := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a u => simp only [wordWeightY_cons]; have hpos : 1 ≤ (a : ℕ) := a.pos; omega

private lemma wordWeightY_take_add_drop (u : List ℕ+) (i : ℕ) :
    wordWeightY (u.take i) + wordWeightY (u.drop i) = wordWeightY u := by
  rw [← wordWeightY_append, List.take_append_drop]

private lemma wordWeightY_replicate_one (k : ℕ) :
    wordWeightY (List.replicate k (1 : ℕ+)) = k := by
  induction k with
  | zero => exact wordWeightY_nil
  | succ k ih => rw [List.replicate_succ, wordWeightY_cons, ih]; exact Nat.add_comm 1 k

private lemma length_wordYToX_replicate_one {u : List ℕ+}
    (hrep : u = List.replicate u.length 1 ∧ 2 ≤ u.length) :
    (wordYToX [Nat.toPNat' u.length]).length = wordWeightY u := by
  have h1 : (wordYToX [Nat.toPNat' u.length]).length = u.length := by
    rw [length_wordYToX, wordWeightY_cons, wordWeightY_nil, add_zero]
    simp [Nat.toPNat', show 1 ≤ u.length by omega]
  have h2 : wordWeightY u = u.length := by
    conv_lhs => rw [hrep.1]
    exact wordWeightY_replicate_one u.length
  omega

private lemma map_shufflePairing_ofWord {S : Type*} [CommRing S] [Algebra ℚ S]
    (φ : DoubleShuffleSeries S) (l : List (List HoffmanLetter)) :
    l.map (shufflePairing φ ∘ ShuffleAlgebra.ofWord) = l.map (fun w ↦ φ.coeff w) :=
  List.map_congr_left fun w _ ↦ by simp

private lemma map_stufflePairing_ofWord {S : Type*} [CommRing S] [Algebra ℚ S]
    (Ψ : WordPowerSeries ℕ+ S) (l : List (List ℕ+)) :
    l.map (stufflePairing Ψ ∘ StuffleAlgebra.ofWord) = l.map (fun w ↦ Ψ.coeff w) :=
  List.map_congr_left fun w _ ↦ by simp

private lemma corrLogSeries_coeff_nil {R : Type*} [CommRing R] [Algebra ℚ R]
    (H : DoubleShuffleSeries R) : (corrLogSeries H).coeff [] = 0 := by
  simp [coeff_corrLogSeries]

private lemma corrLogSeries_eq_of_lt {R : Type*} [CommRing R] [Algebra ℚ R]
    {H₁ H₂ : DoubleShuffleSeries R} {n : ℕ}
    (hagree : ∀ w : List HoffmanLetter, w.length < n → H₁.coeff w = H₂.coeff w)
    {u : List ℕ+} (hu : wordWeightY u < n) :
    (corrLogSeries H₁).coeff u = (corrLogSeries H₂).coeff u := by
  simp only [coeff_corrLogSeries, coeff_projY]
  split_ifs with hrep
  · congr 1
    exact hagree _ (by rw [length_wordYToX_replicate_one hrep]; exact hu)
  · rfl

private lemma corrLogSeries_diff_of_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {H₁ H₂ : DoubleShuffleSeries R} {n : ℕ}
    (d : DoubleShuffleSeries R)
    (hd : ∀ w : List HoffmanLetter, d.coeff w = if w.length = n then H₁.coeff w - H₂.coeff w else 0)
    {u : List ℕ+} (hu : wordWeightY u = n) :
    (corrLogSeries H₁).coeff u - (corrLogSeries H₂).coeff u = (corrLogSeries d).coeff u := by
  simp only [coeff_corrLogSeries, coeff_projY]
  split_ifs with hrep
  · have hlen : (wordYToX [Nat.toPNat' u.length]).length = n :=
      (length_wordYToX_replicate_one hrep).trans hu
    rw [hd, ite_eq_left hlen, smul_sub]
  · simp

private lemma corrLogSeries_pow_eq_of_lt {R : Type*} [CommRing R] [Algebra ℚ R]
    {H₁ H₂ : DoubleShuffleSeries R} {n : ℕ}
    (hagree : ∀ w : List HoffmanLetter, w.length < n → H₁.coeff w = H₂.coeff w) :
    ∀ (k : ℕ) {u : List ℕ+}, wordWeightY u < n →
      ((corrLogSeries H₁) ^ k).coeff u = ((corrLogSeries H₂) ^ k).coeff u := by
  intro k
  induction k with
  | zero => intro u _; simp
  | succ k ih =>
    intro u hu
    rw [pow_succ, pow_succ, WordPowerSeries.coeff_mul, WordPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum := wordWeightY_take_add_drop u i.val
    rw [ih (by omega), corrLogSeries_eq_of_lt hagree (by omega)]

private lemma corrLogSeries_pow_eq_of_eq_ge_two {R : Type*} [CommRing R] [Algebra ℚ R]
    {H₁ H₂ : DoubleShuffleSeries R} {n : ℕ}
    (hagree : ∀ w : List HoffmanLetter, w.length < n → H₁.coeff w = H₂.coeff w) :
    ∀ {k : ℕ}, 2 ≤ k → ∀ {u : List ℕ+}, wordWeightY u = n →
      ((corrLogSeries H₁) ^ k).coeff u = ((corrLogSeries H₂) ^ k).coeff u := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro u hu
    rw [pow_succ, pow_succ, WordPowerSeries.coeff_mul, WordPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hdrop : u.drop i.val = []
    · rw [hdrop, corrLogSeries_coeff_nil, corrLogSeries_coeff_nil, mul_zero, mul_zero]
    · have hpos_d : 1 ≤ wordWeightY (u.drop i.val) := wordWeightY_pos_of_ne_nil hdrop
      have hsum := wordWeightY_take_add_drop u i.val
      have hlt_t : wordWeightY (u.take i.val) < n := by omega
      by_cases htake : u.take i.val = []
      · have hzero : ∀ (H : DoubleShuffleSeries R), ((corrLogSeries H) ^ k).coeff [] = 0 := by
          intro H
          cases k with
          | zero => omega
          | succ m =>
            rw [pow_succ, WordPowerSeries.coeff_mul]
            simp [corrLogSeries_coeff_nil]
        rw [htake, hzero H₁, hzero H₂, zero_mul, zero_mul]
      · have hpos_t : 1 ≤ wordWeightY (u.take i.val) := wordWeightY_pos_of_ne_nil htake
        have hlt_d : wordWeightY (u.drop i.val) < n := by omega
        rw [corrLogSeries_pow_eq_of_lt hagree k hlt_t, corrLogSeries_eq_of_lt hagree hlt_d]

private lemma corrFactor_eq_of_lt {R : Type*} [CommRing R] [Algebra ℚ R]
    {H₁ H₂ : DoubleShuffleSeries R} {n : ℕ}
    (hagree : ∀ w : List HoffmanLetter, w.length < n → H₁.coeff w = H₂.coeff w)
    {u : List ℕ+} (hu : wordWeightY u < n) :
    (corrFactor H₁).coeff u = (corrFactor H₂).coeff u := by
  simp only [corrFactor_def, WordPowerSeries.coeff_expSeries]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [corrLogSeries_pow_eq_of_lt hagree k hu]

private lemma corrFactor_diff_of_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {H₁ H₂ : DoubleShuffleSeries R} {n : ℕ} (hn : 1 ≤ n)
    (hagree : ∀ w : List HoffmanLetter, w.length < n → H₁.coeff w = H₂.coeff w)
    (d : DoubleShuffleSeries R)
    (hd : ∀ w : List HoffmanLetter, d.coeff w = if w.length = n then H₁.coeff w - H₂.coeff w else 0)
    {u : List ℕ+} (hu : wordWeightY u = n) :
    (corrFactor H₁).coeff u - (corrFactor H₂).coeff u = (corrLogSeries d).coeff u := by
  have hu_ne : u ≠ [] := fun h ↦ by simp [h] at hu; omega
  have h1_mem : 1 ∈ Finset.range (u.length + 1) :=
    Finset.mem_range.mpr (by have := List.length_pos_iff.mpr hu_ne; omega)
  simp only [corrFactor_def, WordPowerSeries.coeff_expSeries, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one]
    exact corrLogSeries_diff_of_eq d hd hu
  · intro k _ hk1
    rcases k with _ | _ | k
    · simp
    · exact absurd rfl hk1
    · rw [corrLogSeries_pow_eq_of_eq_ge_two hagree (by omega) hu, sub_self]
  · intro h; exact absurd h1_mem h

private lemma phiStar_eq_of_lt {R : Type*} [CommRing R] [Algebra ℚ R]
    {H₁ H₂ : DoubleShuffleSeries R} {n : ℕ}
    (hagree : ∀ w : List HoffmanLetter, w.length < n → H₁.coeff w = H₂.coeff w)
    {u : List ℕ+} (hu : wordWeightY u < n) :
    (phiStar H₁).coeff u = (phiStar H₂).coeff u := by
  simp only [phiStar_def, WordPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum := wordWeightY_take_add_drop u i.val
  rw [corrFactor_eq_of_lt hagree (by omega), coeff_projY, coeff_projY,
    hagree _ (by rw [length_wordYToX]; omega)]

private lemma phiStar_diff_of_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {H₁ H₂ : DoubleShuffleSeries R} {n : ℕ} (hn : 1 ≤ n)
    (hH₁0 : H₁.coeff [] = 1) (hH₂0 : H₂.coeff [] = 1)
    (hagree : ∀ w : List HoffmanLetter, w.length < n → H₁.coeff w = H₂.coeff w)
    (d : DoubleShuffleSeries R)
    (hd : ∀ w : List HoffmanLetter, d.coeff w = if w.length = n then H₁.coeff w - H₂.coeff w else 0)
    {u : List ℕ+} (hu : wordWeightY u = n) :
    (phiStar H₁).coeff u - (phiStar H₂).coeff u = (projY d + corrLogSeries d).coeff u := by
  have hu_ne : u ≠ [] := fun h ↦ by simp [h] at hu; omega
  have hu_pos : 1 ≤ u.length := List.length_pos_iff.mpr hu_ne
  simp only [phiStar_def, WordPowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
  have hne : (0 : Fin (u.length + 1)) ≠ Fin.last u.length := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hsub : ({0, Fin.last u.length} : Finset (Fin (u.length + 1))) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne, WordPowerSeries.coeff_add]
    have h0 : (corrFactor H₁).coeff (u.take 0) * (projY H₁).coeff (u.drop 0) -
        (corrFactor H₂).coeff (u.take 0) * (projY H₂).coeff (u.drop 0) = (projY d).coeff u := by
      simp only [List.take_zero, List.drop_zero, corrFactor_def,
        WordPowerSeries.expSeries_coeff_nil, one_mul, coeff_projY, hd, length_wordYToX,
        ite_eq_left hu]
    have hl : (corrFactor H₁).coeff (u.take u.length) * (projY H₁).coeff (u.drop u.length) -
        (corrFactor H₂).coeff (u.take u.length) * (projY H₂).coeff (u.drop u.length) =
        (corrLogSeries d).coeff u := by
      simp only [List.take_length, List.drop_length, coeff_projY, wordYToX_nil, hH₁0, hH₂0,
        mul_one]
      exact corrFactor_diff_of_eq hn hagree d hd hu
    exact congrArg₂ (· + ·) h0 hl
  · intro i _ hnot
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hi0 : i.val ≠ 0 := fun h ↦ hnot.1 (Fin.ext h)
    have hil : i.val ≠ u.length := fun h ↦ hnot.2 (Fin.ext h)
    have htake_ne : u.take i.val ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this; have := i.isLt; omega
    have hdrop_ne : u.drop i.val ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this; have := i.isLt; omega
    have hpos_t := wordWeightY_pos_of_ne_nil htake_ne
    have hpos_d := wordWeightY_pos_of_ne_nil hdrop_ne
    have hsum := wordWeightY_take_add_drop u i.val
    rw [corrFactor_eq_of_lt hagree (by omega), coeff_projY, coeff_projY,
      hagree _ (by rw [length_wordYToX]; omega), sub_self]

private lemma dm0_mem_of_dmLambda_diff {R : Type*} [CommRing R] [Algebra ℚ R]
    {μ : R} {H₁ H₂ : DoubleShuffleSeries R} {n : ℕ} (hn : 1 ≤ n)
    (hH₁ : IsInDMLambda μ H₁) (hH₂ : IsInDMLambda μ H₂)
    (hagree : ∀ w : List HoffmanLetter, w.length < n → H₁.coeff w = H₂.coeff w)
    (ℓ : R →ₗ[ℚ] ℚ) :
    (⟨⟨fun w ↦ if w.length = n then ℓ (H₁.coeff w - H₂.coeff w) else 0⟩, by
      simp [show (0 : ℕ) ≠ n by omega]⟩ : IharaLie) ∈ dm0Submodule := by
  let d : DoubleShuffleSeries R :=
    ⟨fun w ↦ if w.length = n then H₁.coeff w - H₂.coeff w else 0⟩
  let f : IharaLie :=
    ⟨⟨fun w ↦ if w.length = n then ℓ (H₁.coeff w - H₂.coeff w) else 0⟩, by
      simp [show (0 : ℕ) ≠ n by omega]⟩
  have h1 : f.val.coeff [.x] = 0 := by
    change (if 1 = n then ℓ (H₁.coeff [.x] - H₂.coeff [.x]) else 0) = 0
    rw [hH₁.1.1, hH₂.1.1, sub_self, map_zero, ite_self]
  have h2 : f.val.coeff [.y] = 0 := by
    change (if 1 = n then ℓ (H₁.coeff [.y] - H₂.coeff [.y]) else 0) = 0
    rw [hH₁.1.2.1, hH₂.1.2.1, sub_self, map_zero, ite_self]
  have h3 : f.val.coeff [.x, .y] = 0 := by
    change (if 2 = n then ℓ (H₁.coeff [.x, .y] - H₂.coeff [.x, .y]) else 0) = 0
    rw [hH₁.2, hH₂.2, sub_self, map_zero, ite_self]
  have hsh : IsShufflePrimitive f.val := by
    intro u v hu hv
    rw [ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map, map_shufflePairing_ofWord]
    by_cases hlen : u.length + v.length = n
    · have hu_pos : 1 ≤ u.length := List.length_pos_iff.mpr hu
      have hv_pos : 1 ≤ v.length := List.length_pos_iff.mpr hv
      have hEq1 := hH₁.1.2.2.1.2 u v
      have hEq2 := hH₂.1.2.2.1.2 u v
      rw [ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map,
        map_shufflePairing_ofWord] at hEq1 hEq2
      have hdiff0 : ((listShuffle u v).map (fun w ↦ H₁.coeff w - H₂.coeff w)).sum = 0 := by
        have hsum_sub : ∀ (l : List (List HoffmanLetter)),
            (l.map (fun w ↦ H₁.coeff w - H₂.coeff w)).sum =
              (l.map (fun w ↦ H₁.coeff w)).sum - (l.map (fun w ↦ H₂.coeff w)).sum := by
          intro l; induction l with | nil => simp | cons a l ih => simp [ih]; ring
        rw [hsum_sub, hEq1, hEq2, hagree u (by omega), hagree v (by omega), sub_self]
      have hmap_f : (listShuffle u v).map (fun w ↦ f.val.coeff w) =
          ((listShuffle u v).map (fun w ↦ H₁.coeff w - H₂.coeff w)).map ℓ := by
        rw [List.map_map]
        refine List.map_congr_left fun w hw ↦ ?_
        have hwl : w.length = n := by rw [length_mem_listShuffle hw, hlen]
        simp [f, hwl]
      rw [hmap_f, ← map_list_sum, hdiff0, map_zero]
    · refine List.sum_eq_zero fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      have hwl : w.length ≠ n := by rw [length_mem_listShuffle hw]; exact hlen
      simp [f, hwl]
  have hst : IsStufflePrimitive (projY f.val + linCorr f.val) := by
    have hcoeff : ∀ u : List ℕ+, (projY f.val + linCorr f.val).coeff u =
        if wordWeightY u = n then ℓ ((phiStar H₁).coeff u - (phiStar H₂).coeff u) else 0 := by
      intro u
      change (projY f.val).coeff u + (corrLogSeries f.val).coeff u = _
      by_cases hu : wordWeightY u = n
      · rw [ite_eq_left hu,
          phiStar_diff_of_eq hn hH₁.1.coeff_nil hH₂.1.coeff_nil hagree d (fun _ ↦ rfl) hu,
          WordPowerSeries.coeff_add, map_add, coeff_projY, coeff_projY, coeff_corrLogSeries,
          coeff_corrLogSeries]
        have hleft : f.val.coeff (wordYToX u) = ℓ (d.coeff (wordYToX u)) := by
          simp [f, d, length_wordYToX, hu]
        rw [hleft]
        congr 1
        split_ifs with hrep
        · have hlen_n : (wordYToX [Nat.toPNat' u.length]).length = n :=
            (length_wordYToX_replicate_one hrep).trans hu
          rw [coeff_projY, coeff_projY, map_smul]
          congr 1
          change (if (wordYToX [Nat.toPNat' u.length]).length = n then _ else 0) =
            ℓ (if (wordYToX [Nat.toPNat' u.length]).length = n then _ else 0)
          rw [ite_eq_left hlen_n, ite_eq_left hlen_n]
        · rw [map_zero]
      · rw [ite_eq_right hu, coeff_projY, coeff_corrLogSeries]
        have hleft : f.val.coeff (wordYToX u) = 0 := by simp [f, length_wordYToX, hu]
        rw [hleft, zero_add]
        split_ifs with hrep
        · have hne : (wordYToX [Nat.toPNat' u.length]).length ≠ n := by
            rw [length_wordYToX_replicate_one hrep]; exact hu
          rw [coeff_projY]
          change _ • (if (wordYToX [Nat.toPNat' u.length]).length = n then _ else 0) = 0
          rw [ite_eq_right hne, smul_zero]
        · rfl
    intro u v hu hv
    rw [StuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map, map_stufflePairing_ofWord]
    by_cases hwt : wordWeightY u + wordWeightY v = n
    · have hu_pos := wordWeightY_pos_of_ne_nil hu
      have hv_pos := wordWeightY_pos_of_ne_nil hv
      have hEq1 := hH₁.1.2.2.2.2 u v
      have hEq2 := hH₂.1.2.2.2.2 u v
      rw [StuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map,
        map_stufflePairing_ofWord] at hEq1 hEq2
      have hdiff0 :
          ((indexStuffle u v).map (fun w ↦ (phiStar H₁).coeff w - (phiStar H₂).coeff w)).sum = 0 :=
        by
        have hsum_sub : ∀ (l : List (List ℕ+)),
            (l.map (fun w ↦ (phiStar H₁).coeff w - (phiStar H₂).coeff w)).sum =
              (l.map (fun w ↦ (phiStar H₁).coeff w)).sum -
                (l.map (fun w ↦ (phiStar H₂).coeff w)).sum := by
          intro l; induction l with | nil => simp | cons a l ih => simp [ih]; ring
        rw [hsum_sub, hEq1, hEq2, phiStar_eq_of_lt hagree (by omega),
          phiStar_eq_of_lt hagree (by omega), sub_self]
      have hmap_f : (indexStuffle u v).map (fun w ↦ (projY f.val + linCorr f.val).coeff w) =
          ((indexStuffle u v).map (fun w ↦ (phiStar H₁).coeff w - (phiStar H₂).coeff w)).map ℓ := by
        rw [List.map_map]
        refine List.map_congr_left fun w hw ↦ ?_
        rw [hcoeff w, ite_eq_left (by rw [wordWeightY_mem_indexStuffle hw, hwt])]; rfl
      rw [hmap_f, ← map_list_sum, hdiff0, map_zero]
    · refine List.sum_eq_zero fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      rw [hcoeff w, ite_eq_right (by rw [wordWeightY_mem_indexStuffle hw]; exact hwt)]
  exact ⟨h1, h2, h3, hsh, hst⟩

private lemma rat_range_mul {x y : ℝ}
    (hx : x ∈ Set.range (algebraMap ℚ ℝ)) (hy : y ∈ Set.range (algebraMap ℚ ℝ)) :
    x * y ∈ Set.range (algebraMap ℚ ℝ) := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
  exact ⟨a * b, map_mul _ a b⟩

private lemma rat_range_add {x y : ℝ}
    (hx : x ∈ Set.range (algebraMap ℚ ℝ)) (hy : y ∈ Set.range (algebraMap ℚ ℝ)) :
    x + y ∈ Set.range (algebraMap ℚ ℝ) := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
  exact ⟨a + b, map_add _ a b⟩

private lemma rat_range_smul (q : ℚ) {x : ℝ} (hx : x ∈ Set.range (algebraMap ℚ ℝ)) :
    q • x ∈ Set.range (algebraMap ℚ ℝ) := by
  rcases hx with ⟨a, rfl⟩
  exact ⟨q * a, by rw [Algebra.smul_def, map_mul]⟩

private lemma rat_range_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Set.range (algebraMap ℚ ℝ)) :
    (∑ i ∈ s, f i) ∈ Set.range (algebraMap ℚ ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, map_zero _⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact rat_range_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma dm0_mem_of_rat_lt
    {Φ : DoubleShuffleSeries ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hΦ : IsInDMLambda (1 : ℝ) Φ)
    (hrat : ∀ w : List HoffmanLetter, w.length < n → Φ.coeff w ∈ Set.range (algebraMap ℚ ℝ))
    (ℓ : ℝ →ₗ[ℚ] ℚ) (hℓ_rat : ∀ q : ℚ, ℓ (algebraMap ℚ ℝ q) = 0) :
    (⟨⟨fun w ↦ if w.length = n then ℓ (Φ.coeff w) else 0⟩, by
      simp [show (0 : ℕ) ≠ n by omega]⟩ : IharaLie) ∈ dm0Submodule := by
  have hℓ_mem : ∀ {x : ℝ}, x ∈ Set.range (algebraMap ℚ ℝ) → ℓ x = 0 := by
    rintro _ ⟨q, rfl⟩; exact hℓ_rat q
  have hlog_rat : ∀ {u : List ℕ+}, wordWeightY u < n →
      (corrLogSeries Φ).coeff u ∈ Set.range (algebraMap ℚ ℝ) := by
    intro u hu
    simp only [coeff_corrLogSeries, coeff_projY]
    split_ifs with hrep
    · exact rat_range_smul _ (hrat _ (by rw [length_wordYToX_replicate_one hrep]; exact hu))
    · exact ⟨0, map_zero _⟩
  have hlog_pow_rat : ∀ (k : ℕ) {u : List ℕ+}, wordWeightY u < n →
      ((corrLogSeries Φ) ^ k).coeff u ∈ Set.range (algebraMap ℚ ℝ) := by
    intro k
    induction k with
    | zero =>
      intro u _
      simp only [pow_zero, WordPowerSeries.coeff_one]
      split_ifs
      · exact ⟨1, map_one _⟩
      · exact ⟨0, map_zero _⟩
    | succ k ih =>
      intro u hu
      rw [pow_succ, WordPowerSeries.coeff_mul]
      refine rat_range_sum _ _ fun i _ ↦ ?_
      have hsum := wordWeightY_take_add_drop u i.val
      exact rat_range_mul (ih (by omega)) (hlog_rat (by omega))
  have hlog_pow_rat_eq : ∀ {k : ℕ}, 2 ≤ k → ∀ {u : List ℕ+}, wordWeightY u = n →
      ((corrLogSeries Φ) ^ k).coeff u ∈ Set.range (algebraMap ℚ ℝ) := by
    intro k hk u hu
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ, WordPowerSeries.coeff_mul]
      refine rat_range_sum _ _ fun i _ ↦ ?_
      by_cases hdrop : u.drop i.val = []
      · rw [hdrop, corrLogSeries_coeff_nil, mul_zero]; exact ⟨0, map_zero _⟩
      · have hpos_d := wordWeightY_pos_of_ne_nil hdrop
        have hsum := wordWeightY_take_add_drop u i.val
        by_cases htake : u.take i.val = []
        · have h0 : ((corrLogSeries Φ) ^ k).coeff [] = 0 := by
            cases k with
            | zero => omega
            | succ m => rw [pow_succ, WordPowerSeries.coeff_mul]; simp [corrLogSeries_coeff_nil]
          rw [htake, h0, zero_mul]; exact ⟨0, map_zero _⟩
        · have hpos_t := wordWeightY_pos_of_ne_nil htake
          exact rat_range_mul (hlog_pow_rat k (by omega)) (hlog_rat (by omega))
  have hcf_rat : ∀ {u : List ℕ+}, wordWeightY u < n →
      (corrFactor Φ).coeff u ∈ Set.range (algebraMap ℚ ℝ) := fun hu ↦ by
    rw [corrFactor_def, WordPowerSeries.coeff_expSeries]
    exact rat_range_sum _ _ fun k _ ↦ rat_range_smul _ (hlog_pow_rat k hu)
  have hps_rat : ∀ {u : List ℕ+}, wordWeightY u < n →
      (phiStar Φ).coeff u ∈ Set.range (algebraMap ℚ ℝ) := by
    intro u hu
    rw [phiStar_def, WordPowerSeries.coeff_mul]
    refine rat_range_sum _ _ fun i _ ↦ ?_
    have hsum := wordWeightY_take_add_drop u i.val
    exact rat_range_mul (hcf_rat (by omega)) (hrat _ (by rw [length_wordYToX]; omega))
  let f : IharaLie :=
    ⟨⟨fun w ↦ if w.length = n then ℓ (Φ.coeff w) else 0⟩, by
      simp [show (0 : ℕ) ≠ n by omega]⟩
  have h1 : f.val.coeff [.x] = 0 := by
    change (if 1 = n then ℓ (Φ.coeff [.x]) else 0) = 0
    rw [hΦ.1.1, map_zero, ite_self]
  have h2 : f.val.coeff [.y] = 0 := by
    change (if 1 = n then ℓ (Φ.coeff [.y]) else 0) = 0
    rw [hΦ.1.2.1, map_zero, ite_self]
  have h3 : f.val.coeff [.x, .y] = 0 := by
    change (if 2 = n then ℓ (Φ.coeff [.x, .y]) else 0) = 0
    rw [hΦ.2, hℓ_mem ⟨1, map_one _⟩, ite_self]
  have hsh : IsShufflePrimitive f.val := by
    intro u v hu hv
    rw [ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map, map_shufflePairing_ofWord]
    by_cases hlen : u.length + v.length = n
    · have hu_pos : 1 ≤ u.length := List.length_pos_iff.mpr hu
      have hv_pos : 1 ≤ v.length := List.length_pos_iff.mpr hv
      have hEq := hΦ.1.2.2.1.2 u v
      rw [ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map,
        map_shufflePairing_ofWord] at hEq
      have hmap_f : (listShuffle u v).map (fun w ↦ f.val.coeff w) =
          ((listShuffle u v).map (fun w ↦ Φ.coeff w)).map ℓ := by
        rw [List.map_map]
        refine List.map_congr_left fun w hw ↦ ?_
        have hwl : w.length = n := by rw [length_mem_listShuffle hw, hlen]
        simp [f, hwl]
      rw [hmap_f, ← map_list_sum, hEq, hℓ_mem (rat_range_mul (hrat u (by omega))
        (hrat v (by omega)))]
    · refine List.sum_eq_zero fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      have hwl : w.length ≠ n := by rw [length_mem_listShuffle hw]; exact hlen
      simp [f, hwl]
  have hst : IsStufflePrimitive (projY f.val + linCorr f.val) := by
    have hcoeff : ∀ u : List ℕ+, (projY f.val + linCorr f.val).coeff u =
        if wordWeightY u = n then ℓ ((phiStar Φ).coeff u) else 0 := by
      intro u
      change (projY f.val).coeff u + (corrLogSeries f.val).coeff u = _
      by_cases hu : wordWeightY u = n
      · rw [ite_eq_left hu]
        have hu_ne : u ≠ [] := fun h ↦ by simp [h] at hu; omega
        have hu_pos : 1 ≤ u.length := List.length_pos_iff.mpr hu_ne
        have hcf_ell : ℓ ((corrFactor Φ).coeff u) = ℓ ((corrLogSeries Φ).coeff u) := by
          rw [corrFactor_def, WordPowerSeries.coeff_expSeries, map_sum]
          have h1_mem : 1 ∈ Finset.range (u.length + 1) := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single 1]
          · simp
          · intro k _ hk1
            rcases k with _ | _ | k
            · rw [pow_zero]
              refine hℓ_mem (rat_range_smul _ ?_)
              simp only [WordPowerSeries.coeff_one]
              split_ifs
              · exact ⟨1, map_one _⟩
              · exact ⟨0, map_zero _⟩
            · exact absurd rfl hk1
            · exact hℓ_mem (rat_range_smul _ (hlog_pow_rat_eq (by omega) hu))
          · intro h; exact absurd h1_mem h
        have hps_ell : ℓ ((phiStar Φ).coeff u) =
            ℓ ((projY Φ).coeff u) + ℓ ((corrLogSeries Φ).coeff u) := by
          rw [phiStar_def, WordPowerSeries.coeff_mul, map_sum]
          have hne : (0 : Fin (u.length + 1)) ≠ Fin.last u.length := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hsub : ({0, Fin.last u.length} : Finset (Fin (u.length + 1))) ⊆ Finset.univ :=
            Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair hne]
            have h0 : ℓ ((corrFactor Φ).coeff (u.take 0) * (projY Φ).coeff (u.drop 0)) =
                ℓ ((projY Φ).coeff u) := by
              simp [corrFactor_def]
            have hl : ℓ ((corrFactor Φ).coeff (u.take u.length) *
                (projY Φ).coeff (u.drop u.length)) = ℓ ((corrLogSeries Φ).coeff u) := by
              simp only [List.take_length, List.drop_length, coeff_projY, wordYToX_nil,
                hΦ.1.coeff_nil, mul_one]
              exact hcf_ell
            exact congrArg₂ (· + ·) h0 hl
          · intro i _ hnot
            rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hi0 : i.val ≠ 0 := fun h ↦ hnot.1 (Fin.ext h)
            have hil : i.val ≠ u.length := fun h ↦ hnot.2 (Fin.ext h)
            have htake_ne : u.take i.val ≠ [] := by
              intro h; have := congrArg List.length h
              simp only [List.length_take, List.length_nil] at this; have := i.isLt; omega
            have hdrop_ne : u.drop i.val ≠ [] := by
              intro h; have := congrArg List.length h
              simp only [List.length_drop, List.length_nil] at this; have := i.isLt; omega
            have hpos_t := wordWeightY_pos_of_ne_nil htake_ne
            have hpos_d := wordWeightY_pos_of_ne_nil hdrop_ne
            have hsum := wordWeightY_take_add_drop u i.val
            exact hℓ_mem (rat_range_mul (hcf_rat (by omega))
              (hrat _ (by rw [length_wordYToX]; omega)))
        rw [hps_ell, coeff_projY, coeff_projY, coeff_corrLogSeries, coeff_corrLogSeries]
        have hleft : f.val.coeff (wordYToX u) = ℓ (Φ.coeff (wordYToX u)) := by
          simp [f, length_wordYToX, hu]
        rw [hleft]
        congr 1
        split_ifs with hrep
        · have hlen_n : (wordYToX [Nat.toPNat' u.length]).length = n :=
            (length_wordYToX_replicate_one hrep).trans hu
          rw [coeff_projY, coeff_projY, map_smul]
          congr 1
          change (if (wordYToX [Nat.toPNat' u.length]).length = n then _ else 0) = _
          rw [ite_eq_left hlen_n]
        · rw [map_zero]
      · rw [ite_eq_right hu, coeff_projY, coeff_corrLogSeries]
        have hleft : f.val.coeff (wordYToX u) = 0 := by simp [f, length_wordYToX, hu]
        rw [hleft, zero_add]
        split_ifs with hrep
        · have hne : (wordYToX [Nat.toPNat' u.length]).length ≠ n := by
            rw [length_wordYToX_replicate_one hrep]; exact hu
          rw [coeff_projY]
          change _ • (if (wordYToX [Nat.toPNat' u.length]).length = n then _ else 0) = 0
          rw [ite_eq_right hne, smul_zero]
        · rfl
    intro u v hu hv
    rw [StuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map, map_stufflePairing_ofWord]
    by_cases hwt : wordWeightY u + wordWeightY v = n
    · have hu_pos := wordWeightY_pos_of_ne_nil hu
      have hv_pos := wordWeightY_pos_of_ne_nil hv
      have hEq := hΦ.1.2.2.2.2 u v
      rw [StuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map,
        map_stufflePairing_ofWord] at hEq
      have hmap_f : (indexStuffle u v).map (fun w ↦ (projY f.val + linCorr f.val).coeff w) =
          ((indexStuffle u v).map (fun w ↦ (phiStar Φ).coeff w)).map ℓ := by
        rw [List.map_map]
        refine List.map_congr_left fun w hw ↦ ?_
        rw [hcoeff w, ite_eq_left (by rw [wordWeightY_mem_indexStuffle hw, hwt])]; rfl
      rw [hmap_f, ← map_list_sum, hEq, hℓ_mem (rat_range_mul (hps_rat (by omega))
        (hps_rat (by omega)))]
    · refine List.sum_eq_zero fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      rw [hcoeff w, ite_eq_right (by rw [wordWeightY_mem_indexStuffle hw]; exact hwt)]
  exact ⟨h1, h2, h3, hsh, hst⟩

end LeadingAndLinearization

/-! ### Section 2: Finite-Dimensional Span Lifting and Torsor Transitivity -/

section TorsorTransitivity

private lemma dm0Weight_span_of_functional
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule)
    {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n)
    (v : List HoffmanLetter → R)
    (hv : ∀ ℓ : R →ₗ[ℚ] ℚ,
      (⟨⟨fun w ↦ if w.length = n then ℓ (v w) else 0⟩, by
        simp [show (0 : ℕ) ≠ n by omega]⟩ : IharaLie) ∈ dm0Submodule) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → lieWeight L n) (r : ι → R),
      ∀ w : List HoffmanLetter, w.length = n →
        v w = ∑ i, r i * algebraMap ℚ R (((f i : L) : IharaLie).val.coeff w) := by
  classical
  let V := { w : List HoffmanLetter // w ∈ wordsOfLength n } → ℚ
  let ev : lieWeight L n →ₗ[ℚ] V :=
    { toFun := fun x w ↦ ((x : L) : IharaLie).val.coeff w.1
      map_add' := fun x y ↦ rfl
      map_smul' := fun c x ↦ rfl }
  have hev_inj : Function.Injective ev := by
    intro x y hxy
    apply Subtype.ext; apply Subtype.ext; apply IharaLie.ext; ext w
    by_cases hw : w.length = n
    · exact congrFun hxy ⟨w, mem_wordsOfLength.mpr hw⟩
    · exact (x.2 w hw).trans (y.2 w hw).symm
  have hfin : Module.Finite ℚ (lieWeight L n) := Module.Finite.of_injective ev hev_inj
  rcases LinearMap.exists_leftInverse_of_injective ev (LinearMap.ker_eq_bot.mpr hev_inj) with
    ⟨ρ, hρ⟩
  let bL := Module.finBasis ℚ (lieWeight L n)
  let r : Fin (Module.finrank ℚ (lieWeight L n)) → R :=
    fun i ↦ ∑ u : { w : List HoffmanLetter // w ∈ wordsOfLength n },
      (bL.coord i (ρ (Pi.single u 1))) • v u.1
  refine ⟨Fin (Module.finrank ℚ (lieWeight L n)), inferInstance, fun i ↦ bL i, r, fun w hw ↦ ?_⟩
  by_contra hne
  have hdiff_ne : v w - ∑ i, r i * algebraMap ℚ R (((bL i : L) : IharaLie).val.coeff w) ≠ 0 :=
    sub_ne_zero.mpr hne
  let bR := Module.Basis.ofVectorSpace ℚ R
  have hrepr_ne : bR.repr (v w - ∑ i, r i * algebraMap ℚ R (((bL i : L) : IharaLie).val.coeff w)) ≠
      0 := fun h ↦ hdiff_ne (bR.repr.injective (h.trans (map_zero _).symm))
  rcases Finsupp.ne_iff.mp hrepr_ne with ⟨k, hk⟩
  let ℓ : R →ₗ[ℚ] ℚ := bR.coord k
  have hℓ_ne : ℓ (v w - ∑ i, r i * algebraMap ℚ R (((bL i : L) : IharaLie).val.coeff w)) ≠ 0 := hk
  let x_val : IharaLie :=
    ⟨⟨fun u ↦ if u.length = n then ℓ (v u) else 0⟩, by simp [show (0 : ℕ) ≠ n by omega]⟩
  have hx_L : x_val ∈ L := by rw [← LieSubalgebra.mem_toSubmodule, hL]; exact hv ℓ
  let x : lieWeight L n := ⟨⟨x_val, hx_L⟩, fun u hu ↦ by simp [x_val, hu]⟩
  have hev_x : ev x = ∑ u : { w : List HoffmanLetter // w ∈ wordsOfLength n },
      ℓ (v u.1) • Pi.single u (1 : ℚ) := by
    ext u
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    have hu_len : u.1.length = n := mem_wordsOfLength.mp u.2
    simp [x, x_val, hu_len]
  have hℓ_r : ∀ i, ℓ (r i) = bL.coord i x := by
    intro i
    simp only [r, map_sum, map_smul, smul_eq_mul]
    calc ∑ u : { w : List HoffmanLetter // w ∈ wordsOfLength n },
          bL.coord i (ρ (Pi.single u 1)) * ℓ (v u.1)
        = bL.coord i (ρ (∑ u : { w : List HoffmanLetter // w ∈ wordsOfLength n },
            ℓ (v u.1) • Pi.single u 1)) := by
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [map_smul, map_smul, smul_eq_mul, mul_comm]
      _ = bL.coord i (ρ (ev x)) := by rw [← hev_x]
      _ = bL.coord i x := congrArg (bL.coord i) (LinearMap.congr_fun hρ x)
  have hℓ_rhs : ℓ (∑ i, r i * algebraMap ℚ R (((bL i : L) : IharaLie).val.coeff w)) = ℓ (v w) := by
    rw [map_sum]
    have hterm : ∀ i, ℓ (r i * algebraMap ℚ R (((bL i : L) : IharaLie).val.coeff w)) =
        (bL.coord i x) * ((bL i : L) : IharaLie).val.coeff w := fun i ↦ by
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, hℓ_r i, mul_comm]
    simp_rw [hterm]
    have hrepr := bL.sum_repr x
    have hcoeff := congrArg (fun y : lieWeight L n ↦ ((y : L) : IharaLie).val.coeff w) hrepr
    have hsum_val : ((∑ i, bL.repr x i • bL i : lieWeight L n) : IharaLie).val.coeff w =
        ∑ i, (bL.coord i x) * ((bL i : L) : IharaLie).val.coeff w := by
      have h1 : (((∑ i, bL.repr x i • bL i : lieWeight L n) : L) : IharaLie) =
          ∑ i, bL.repr x i • ((bL i : L) : IharaLie) := by
        rw [Submodule.coe_sum]
        simp
      rw [h1]
      clear h1 hcoeff hrepr
      induction (Finset.univ : Finset (Fin (Module.finrank ℚ (lieWeight L n)))) using
          Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih, Module.Basis.coord_apply]
    rw [← hsum_val, hcoeff]
    simp [x, x_val, hw]
  exact hℓ_ne (by rw [map_sub, hℓ_rhs, sub_self])

private lemma exists_dmZero_step_eq
    (haction : ∀ (R : Type) [CommRing R] [Algebra ℚ R] {G H : DoubleShuffleSeries R},
      IsInDMZero G → IsInDM H → IsInDM (iharaMul G H))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule)
    {R : Type} [CommRing R] [Algebra ℚ R] {μ : R} {H₁ H₂ : DoubleShuffleSeries R}
    {n : ℕ} (hn : 1 ≤ n)
    (hH₁ : IsInDMLambda μ H₁) (hH₂ : IsInDMLambda μ H₂)
    (hagree : ∀ w : List HoffmanLetter, w.length < n → H₁.coeff w = H₂.coeff w) :
    ∃ G : DoubleShuffleSeries R, IsInDMZero G ∧
      (∀ w : List HoffmanLetter, 1 ≤ w.length → w.length < n → G.coeff w = 0) ∧
      (∀ w : List HoffmanLetter, w.length ≤ n → (iharaMul G H₂).coeff w = H₁.coeff w) := by
  have hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries) :=
    isInDMZero_iharaMul_of_action haction
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _)
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _)
  rcases dm0Weight_span_of_functional L hL hn (fun w ↦ H₁.coeff w - H₂.coeff w)
    (fun ℓ ↦ dm0_mem_of_dmLambda_diff hn hH₁ hH₂ hagree ℓ) with ⟨ι, _, f, r, hspan⟩
  rcases exists_dmZero_weight_lift hmul L hL R hn f r with ⟨G, hG, hGlt, hGeq⟩
  refine ⟨G, hG, hGlt, fun w hw ↦ ?_⟩
  rcases lt_or_eq_of_le hw with hlt | heq
  · rw [iharaMul_coeff_lt hG.1.coeff_nil hGlt hlt, hagree w hlt]
  · rw [iharaMul_coeff_eq hn hG.1.coeff_nil hH₂.1.coeff_nil hGlt heq, hGeq w heq, ← hspan w heq]
    ring

private lemma isInDMLambda_of_approx {R : Type*} [CommRing R] [Algebra ℚ R] {μ : R}
    (Φ : DoubleShuffleSeries R)
    (happrox : ∀ N : ℕ, ∃ Ψ : DoubleShuffleSeries R, IsInDMLambda μ Ψ ∧
      ∀ w : List HoffmanLetter, w.length ≤ N → Φ.coeff w = Ψ.coeff w) :
    IsInDMLambda μ Φ := by
  have h1 : Φ.coeff [.x] = 0 := by
    rcases happrox 1 with ⟨Ψ, hΨ, h⟩; rw [h [.x] le_rfl, hΨ.1.1]
  have h2 : Φ.coeff [.y] = 0 := by
    rcases happrox 1 with ⟨Ψ, hΨ, h⟩; rw [h [.y] le_rfl, hΨ.1.2.1]
  have hxy : Φ.coeff [.x, .y] = μ := by
    rcases happrox 2 with ⟨Ψ, hΨ, h⟩; rw [h [.x, .y] le_rfl, hΨ.2]
  have hnil : Φ.coeff [] = 1 := by
    rcases happrox 0 with ⟨Ψ, hΨ, h⟩; rw [h [] le_rfl, hΨ.1.coeff_nil]
  have hsh : IsShuffleGrouplike Φ := by
    refine ⟨hnil, fun u v ↦ ?_⟩
    rcases happrox (u.length + v.length) with ⟨Ψ, hΨ, h⟩
    have hEq := hΨ.1.2.2.1.2 u v
    rw [ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map] at hEq ⊢
    have hmap : ∀ φ : DoubleShuffleSeries R,
        (listShuffle u v).map (shufflePairing φ ∘ ShuffleAlgebra.ofWord) =
          (listShuffle u v).map (fun w ↦ φ.coeff w) := fun φ ↦
      List.map_congr_left fun w _ ↦ by simp
    rw [hmap Ψ] at hEq
    rw [hmap Φ]
    have hcongr : (listShuffle u v).map (fun w ↦ Φ.coeff w) =
        (listShuffle u v).map (fun w ↦ Ψ.coeff w) :=
      List.map_congr_left fun w hw ↦ h w (le_of_eq (length_mem_listShuffle hw))
    rw [hcongr, hEq, h u (Nat.le_add_right _ _), h v (Nat.le_add_left _ _)]
  have hst : IsStuffleGrouplike (phiStar Φ) := by
    refine ⟨by simp [hnil], fun u v ↦ ?_⟩
    rcases happrox (wordWeightY u + wordWeightY v) with ⟨Ψ, hΨ, h⟩
    have hlt : ∀ w : List HoffmanLetter, w.length < wordWeightY u + wordWeightY v + 1 →
        Φ.coeff w = Ψ.coeff w := fun w hw ↦ h w (Nat.lt_succ_iff.mp hw)
    have hEq := hΨ.1.2.2.2.2 u v
    rw [StuffleAlgebra.ofWord_mul_ofWord, map_list_sum, List.map_map] at hEq ⊢
    have hmap : ∀ φ : WordPowerSeries ℕ+ R,
        (indexStuffle u v).map (stufflePairing φ ∘ StuffleAlgebra.ofWord) =
          (indexStuffle u v).map (fun w ↦ φ.coeff w) := fun φ ↦
      List.map_congr_left fun w _ ↦ by simp
    rw [hmap (phiStar Ψ)] at hEq
    rw [hmap (phiStar Φ)]
    have hcongr : (indexStuffle u v).map (fun w ↦ (phiStar Φ).coeff w) =
        (indexStuffle u v).map (fun w ↦ (phiStar Ψ).coeff w) :=
      List.map_congr_left fun w hw ↦
        phiStar_eq_of_lt hlt (by rw [wordWeightY_mem_indexStuffle hw]; omega)
    rw [hcongr, hEq, phiStar_eq_of_lt hlt (by omega), phiStar_eq_of_lt hlt (by omega)]
  exact ⟨⟨h1, h2, hsh, hst⟩, hxy⟩

private lemma iharaMul_eq_of_agree_le {R : Type*} [CommRing R]
    {G₁ G₂ H : DoubleShuffleSeries R} {N : ℕ}
    (hG : ∀ w : List HoffmanLetter, w.length ≤ N → G₁.coeff w = G₂.coeff w) :
    ∀ w : List HoffmanLetter, w.length ≤ N → (iharaMul G₁ H).coeff w = (iharaMul G₂ H).coeff w := by
  have hpow : ∀ k (w : List HoffmanLetter), w.length ≤ N →
      ((1 - G₁) ^ k).coeff w = ((1 - G₂) ^ k).coeff w := by
    intro k
    induction k with
    | zero => intro w _; rfl
    | succ k ih =>
      intro w hw
      rw [pow_succ, pow_succ, WordPowerSeries.coeff_mul, WordPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have htake : (w.take i.val).length ≤ N := (List.length_take_le' _ _).trans hw
      have hdrop : (w.drop i.val).length ≤ N := by rw [List.length_drop]; omega
      rw [ih _ htake, WordPowerSeries.coeff_sub, WordPowerSeries.coeff_sub, hG _ hdrop]
  have hinv : ∀ w : List HoffmanLetter, w.length ≤ N →
      (WordPowerSeries.invSeries G₁).coeff w = (WordPowerSeries.invSeries G₂).coeff w := by
    intro w hw
    rw [WordPowerSeries.coeff_invSeries, WordPowerSeries.coeff_invSeries]
    exact Finset.sum_congr rfl fun k _ ↦ hpow k w hw
  have hkl : ∀ a (w : List HoffmanLetter), w.length ≤ N →
      (kappaLetter G₁ a).coeff w = (kappaLetter G₂ a).coeff w := by
    intro a w hw
    cases a with
    | x => rw [kappaLetter_x, kappaLetter_x]
    | y =>
      rw [kappaLetter_y, kappaLetter_y]
      simp only [WordPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have htake : (w.take i.val).length ≤ N := (List.length_take_le' _ _).trans hw
      have hdrop : (w.drop i.val).length ≤ N := by rw [List.length_drop]; omega
      rw [hG _ hdrop]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hinv _ ((List.length_take_le' _ _).trans htake)]
  have hkw : ∀ u (w : List HoffmanLetter), w.length ≤ N →
      (kappaWord G₁ u).coeff w = (kappaWord G₂ u).coeff w := by
    intro u
    induction u with
    | nil => intro w _; simp
    | cons a u ih =>
      intro w hw
      rw [kappaWord_cons, kappaWord_cons, WordPowerSeries.coeff_mul, WordPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hkl a _ ((List.length_take_le' _ _).trans hw), ih _ (by rw [List.length_drop]; omega)]
  intro w hw
  rw [iharaMul_def, iharaMul_def, WordPowerSeries.coeff_mul, WordPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htake : (w.take i.val).length ≤ N := (List.length_take_le' _ _).trans hw
  have hdrop : (w.drop i.val).length ≤ N := by rw [List.length_drop]; omega
  rw [hG _ htake, coeff_kappaSeries, coeff_kappaSeries]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hkw u _ hdrop]

private lemma exists_series_limit {R : Type*} {P : ℕ → DoubleShuffleSeries R → Prop}
    (p0 : { S : DoubleShuffleSeries R // P 0 S })
    (hstep : ∀ k (p : { S : DoubleShuffleSeries R // P k S }),
      ∃ q : { S : DoubleShuffleSeries R // P (k + 1) S },
        ∀ w : List HoffmanLetter, w.length ≤ k → q.1.coeff w = p.1.coeff w) :
    ∃ seq : ∀ k, { S : DoubleShuffleSeries R // P k S },
      ∀ {m n} (_ : m ≤ n) (w : List HoffmanLetter), w.length ≤ m →
        (seq n).1.coeff w = (seq m).1.coeff w := by
  let seq : ∀ k, { S : DoubleShuffleSeries R // P k S } :=
    Nat.rec p0 (fun k p ↦ (hstep k p).choose)
  have hseq_agree : ∀ k w, w.length ≤ k → (seq (k + 1)).1.coeff w = (seq k).1.coeff w :=
    fun k ↦ (hstep k (seq k)).choose_spec
  refine ⟨seq, fun hmn w hw ↦ ?_⟩
  induction hmn with
  | refl => rfl
  | @step k hmk ih => rw [hseq_agree k w (hw.trans hmk), ih]

/-- **Torsor transitivity of $\mathsf{DM}_0(R)$ on $\mathsf{DM}_\mu(R)$**: assuming left Ihara
multiplication by $\mathsf{DM}_0$ preserves $\mathsf{DM}$, any two elements
$H_1, H_2 \in \mathsf{DM}_\mu(R)$ satisfy $H_1 = G \circledast H_2$ for some
$G \in \mathsf{DM}_0(R)$. -/
theorem exists_dmZero_iharaMul_eq
    (haction : ∀ (R : Type) [CommRing R] [Algebra ℚ R] {G H : DoubleShuffleSeries R},
      IsInDMZero G → IsInDM H → IsInDM (iharaMul G H))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule)
    {R : Type} [CommRing R] [Algebra ℚ R] {μ : R} {H₁ H₂ : DoubleShuffleSeries R}
    (hH₁ : IsInDMLambda μ H₁) (hH₂ : IsInDMLambda μ H₂) :
    ∃ G : DoubleShuffleSeries R, IsInDMZero G ∧ iharaMul G H₂ = H₁ := by
  let P (k : ℕ) (G : DoubleShuffleSeries R) : Prop := IsInDMZero G ∧
    ∀ w : List HoffmanLetter, w.length ≤ k → (iharaMul G H₂).coeff w = H₁.coeff w
  have hstep : ∀ k (p : { G // P k G }), ∃ q : { G // P (k + 1) G },
      ∀ w : List HoffmanLetter, w.length ≤ k → q.1.coeff w = p.1.coeff w := by
    intro k ⟨Gk, hGk, hagree⟩
    have hGH2 : IsInDMLambda μ (iharaMul Gk H₂) :=
      isInDMLambda_iharaMul_of_action haction hGk hH₂
    rcases exists_dmZero_step_eq haction L hL (n := k + 1) (by omega) hH₁ hGH2
      (fun w hw ↦ (hagree w (Nat.lt_succ_iff.mp hw)).symm) with ⟨S, hS, hSlt, hSeq⟩
    refine ⟨⟨iharaMul S Gk, isInDMZero_iharaMul_of_action haction hS hGk, fun w hw ↦ ?_⟩,
      fun w hw ↦ iharaMul_coeff_lt hS.1.coeff_nil hSlt (Nat.lt_succ_of_le hw)⟩
    rw [iharaMul_assoc hS.1.coeff_nil hGk.1.coeff_nil H₂]
    exact hSeq w hw
  let p0 : { G // P 0 G } := ⟨1, isInDMZero_one, fun w hw ↦ by
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
    subst hw0; simp [hH₁.1.coeff_nil, hH₂.1.coeff_nil]⟩
  rcases exists_series_limit (P := P) p0 hstep with ⟨seq, hseq_mono⟩
  let G : DoubleShuffleSeries R := ⟨fun w ↦ (seq w.length).1.coeff w⟩
  have hG_approx : ∀ N w, w.length ≤ N → G.coeff w = (seq N).1.coeff w := fun N w hw ↦
    (hseq_mono hw w le_rfl).symm
  have hG_dm0 : IsInDMZero G :=
    isInDMLambda_of_approx G fun N ↦ ⟨(seq N).1, (seq N).2.1, hG_approx N⟩
  refine ⟨G, hG_dm0, ?_⟩
  ext w
  rw [iharaMul_eq_of_agree_le (hG_approx w.length) w le_rfl]
  exact (seq w.length).2.2 w le_rfl

end TorsorTransitivity

/-! ### Section 3: Even Rational Point, Polynomial Section, and Splitting Isomorphism -/

section SplittingIsomorphism

private lemma exists_isInDMLambda_rat_one
    (haction : ∀ (R : Type) [CommRing R] [Algebra ℚ R] {G H : DoubleShuffleSeries R},
      IsInDMZero G → IsInDM H → IsInDM (iharaMul G H))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule) :
    ∃ Φ : DoubleShuffleSeries ℚ, IsInDMLambda (1 : ℚ) Φ := by
  have hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries) :=
    isInDMZero_iharaMul_of_action haction
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _)
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _)
  rcases exists_isInDMLambda_real_one with ⟨Φ₀, hΦ₀⟩
  have hinj : Function.Injective (Algebra.linearMap ℚ ℝ) := Rat.cast_injective
  rcases LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.mpr hinj) with ⟨π, hπ⟩
  have hπ_rat : ∀ q : ℚ, π (algebraMap ℚ ℝ q) = q := fun q ↦ LinearMap.congr_fun hπ q
  let P (k : ℕ) (Φ : DoubleShuffleSeries ℝ) : Prop := IsInDMLambda (1 : ℝ) Φ ∧
    ∀ w : List HoffmanLetter, w.length ≤ k → Φ.coeff w ∈ Set.range (algebraMap ℚ ℝ)
  have hstep : ∀ k (p : { Φ // P k Φ }), ∃ q : { Φ // P (k + 1) Φ },
      ∀ w : List HoffmanLetter, w.length ≤ k → q.1.coeff w = p.1.coeff w := by
    intro k ⟨Φk, hΦk, hrat⟩
    let v : List HoffmanLetter → ℝ := fun w ↦ algebraMap ℚ ℝ (π (Φk.coeff w)) - Φk.coeff w
    have hv : ∀ ℓ : ℝ →ₗ[ℚ] ℚ,
        (⟨⟨fun w ↦ if w.length = k + 1 then ℓ (v w) else 0⟩, by simp⟩ : IharaLie) ∈
          dm0Submodule := by
      intro ℓ
      let ℓ' : ℝ →ₗ[ℚ] ℚ := ℓ.comp ((Algebra.linearMap ℚ ℝ).comp π - LinearMap.id)
      have hℓ'_rat : ∀ q : ℚ, ℓ' (algebraMap ℚ ℝ q) = 0 := fun q ↦ by
        change ℓ (algebraMap ℚ ℝ (π (algebraMap ℚ ℝ q)) - algebraMap ℚ ℝ q) = 0
        rw [hπ_rat q, sub_self, map_zero]
      exact dm0_mem_of_rat_lt (n := k + 1) (by omega) hΦk
        (fun w hw ↦ hrat w (Nat.lt_succ_iff.mp hw)) ℓ' hℓ'_rat
    rcases dm0Weight_span_of_functional L hL (n := k + 1) (by omega) v hv with
      ⟨ι, _, f, r, hspan⟩
    rcases exists_dmZero_weight_lift hmul L hL ℝ (n := k + 1) (by omega) f r with
      ⟨G, hG, hGlt, hGeq⟩
    refine ⟨⟨iharaMul G Φk, isInDMLambda_iharaMul_of_action haction hG hΦk, fun w hw ↦ ?_⟩,
      fun w hw ↦ iharaMul_coeff_lt hG.1.coeff_nil hGlt (Nat.lt_succ_of_le hw)⟩
    rcases lt_or_eq_of_le hw with hlt | heq
    · rw [iharaMul_coeff_lt hG.1.coeff_nil hGlt hlt]
      exact hrat w (Nat.lt_succ_iff.mp hlt)
    · rw [iharaMul_coeff_eq (by omega) hG.1.coeff_nil hΦk.1.coeff_nil hGlt heq,
        hGeq w heq, ← hspan w heq]
      exact ⟨π (Φk.coeff w), by simp [v]⟩
  let p0 : { Φ // P 0 Φ } := ⟨Φ₀, hΦ₀, fun w hw ↦ by
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
    subst hw0; rw [hΦ₀.1.coeff_nil]; exact ⟨1, map_one _⟩⟩
  rcases exists_series_limit (P := P) p0 hstep with ⟨seq, hseq_mono⟩
  let Φ_rat : DoubleShuffleSeries ℚ := ⟨fun w ↦ π ((seq w.length).1.coeff w)⟩
  have hcast : ∀ N w, w.length ≤ N →
      (WordPowerSeries.mapAlgHom (Algebra.ofId ℚ ℝ) Φ_rat).coeff w = (seq N).1.coeff w := by
    intro N w hw
    rw [WordPowerSeries.coeff_mapAlgHom]
    rcases (seq w.length).2.2 w le_rfl with ⟨q, hq⟩
    change algebraMap ℚ ℝ (π ((seq w.length).1.coeff w)) = (seq N).1.coeff w
    rw [← hq, hπ_rat q, hq, hseq_mono hw w le_rfl]
  have hdm_real : IsInDMLambda (1 : ℝ) (WordPowerSeries.mapAlgHom (Algebra.ofId ℚ ℝ) Φ_rat) :=
    isInDMLambda_of_approx _ fun N ↦ ⟨(seq N).1, (seq N).2.1, hcast N⟩
  refine ⟨Φ_rat, ⟨⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩⟩
  · exact hinj (by simpa using hdm_real.1.1)
  · exact hinj (by simpa using hdm_real.1.2.1)
  · exact hinj (by simpa using hdm_real.1.coeff_nil)
  · intro u v
    apply hinj
    have h := hdm_real.1.2.2.1.2 u v
    simpa [shufflePairing_mapAlgHom, map_mul] using h
  · exact hinj (by simpa [← mapAlgHom_phiStar] using hdm_real.1.2.2.2.1)
  · intro u v
    apply hinj
    have h := hdm_real.1.2.2.2.2 u v
    simpa [← mapAlgHom_phiStar, stufflePairing_mapAlgHom, map_mul] using h
  · exact hinj (by simpa using hdm_real.2)

private lemma exists_even_isInDMLambda_rat_one
    (haction : ∀ (R : Type) [CommRing R] [Algebra ℚ R] {G H : DoubleShuffleSeries R},
      IsInDMZero G → IsInDM H → IsInDM (iharaMul G H))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule) :
    ∃ Φ : DoubleShuffleSeries ℚ, IsInDMLambda (1 : ℚ) Φ ∧
      ∀ w : List HoffmanLetter, Odd w.length → Φ.coeff w = 0 := by
  have hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries) :=
    isInDMZero_iharaMul_of_action haction
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _)
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _)
  rcases exists_isInDMLambda_rat_one haction L hL with ⟨Φ₀, hΦ₀⟩
  let P (k : ℕ) (Φ : DoubleShuffleSeries ℚ) : Prop := IsInDMLambda (1 : ℚ) Φ ∧
    ∀ w : List HoffmanLetter, w.length ≤ k → Odd w.length → Φ.coeff w = 0
  have hstep : ∀ k (p : { Φ // P k Φ }), ∃ q : { Φ // P (k + 1) Φ },
      ∀ w : List HoffmanLetter, w.length ≤ k → q.1.coeff w = p.1.coeff w := by
    intro k ⟨Φk, hΦk, heven⟩
    by_cases hodd : Odd (k + 1)
    · have hsc : IsInDMLambda (1 : ℚ) (scaleSeries (-1 : ℚ) Φk) := by
        simpa using isInDMLambda_scaleSeries (-1 : ℚ) hΦk
      have hagree : ∀ w : List HoffmanLetter, w.length < k + 1 →
          (scaleSeries (-1 : ℚ) Φk).coeff w = Φk.coeff w := by
        intro w hw
        rw [coeff_scaleSeries]
        rcases Nat.even_or_odd w.length with he | ho
        · rw [he.neg_one_pow, one_mul]
        · rw [heven w (Nat.lt_succ_iff.mp hw) ho, mul_zero]
      have hdiff_dm0 := dm0_mem_of_dmLambda_diff (n := k + 1) (by omega) hsc hΦk hagree
        LinearMap.id
      let f_val : IharaLie :=
        ⟨⟨fun w ↦ if w.length = k + 1 then -Φk.coeff w else 0⟩, by simp⟩
      have hf_eq : f_val = ((2 : ℚ)⁻¹) •
          (⟨⟨fun w ↦ if w.length = k + 1 then
            (scaleSeries (-1 : ℚ) Φk).coeff w - Φk.coeff w else 0⟩, by simp⟩ : IharaLie) := by
        apply IharaLie.ext; ext w
        simp only [coeff_scaleSeries]
        change (if w.length = k + 1 then -Φk.coeff w else 0) =
          (2 : ℚ)⁻¹ * (if w.length = k + 1 then (-1 : ℚ) ^ w.length * Φk.coeff w - Φk.coeff w
            else 0)
        split_ifs with hw
        · rw [hw, hodd.neg_one_pow]; ring
        · simp
      have hf_L : f_val ∈ L := by
        rw [← LieSubalgebra.mem_toSubmodule, hL, hf_eq]
        exact Submodule.smul_mem _ _ hdiff_dm0
      let f_wt : lieWeight L (k + 1) := ⟨⟨f_val, hf_L⟩, fun w hw ↦ by simp [f_val, hw]⟩
      rcases exists_dmZero_weight_lift hmul L hL ℚ (n := k + 1) (by omega) (ι := Unit)
        (fun _ ↦ f_wt) (fun _ ↦ (1 : ℚ)) with ⟨G, hG, hGlt, hGeq⟩
      refine ⟨⟨iharaMul G Φk, isInDMLambda_iharaMul_of_action haction hG hΦk, fun w hw hwo ↦ ?_⟩,
        fun w hw ↦ iharaMul_coeff_lt hG.1.coeff_nil hGlt (Nat.lt_succ_of_le hw)⟩
      rcases lt_or_eq_of_le hw with hlt | heq
      · rw [iharaMul_coeff_lt hG.1.coeff_nil hGlt hlt]
        exact heven w (Nat.lt_succ_iff.mp hlt) hwo
      · rw [iharaMul_coeff_eq (by omega) hG.1.coeff_nil hΦk.1.coeff_nil hGlt heq, hGeq w heq]
        simp [f_wt, f_val, heq]
    · refine ⟨⟨Φk, hΦk, fun w hw hwo ↦ ?_⟩, fun _ _ ↦ rfl⟩
      rcases lt_or_eq_of_le hw with hlt | heq
      · exact heven w (Nat.lt_succ_iff.mp hlt) hwo
      · exact absurd (heq ▸ hwo) hodd
  let p0 : { Φ // P 0 Φ } := ⟨Φ₀, hΦ₀, fun w hw hwo ↦ by
    have hw0 : w.length = 0 := Nat.eq_zero_of_le_zero hw
    rw [hw0] at hwo; exact absurd hwo (by decide)⟩
  rcases exists_series_limit (P := P) p0 hstep with ⟨seq, hseq_mono⟩
  let Φ_even : DoubleShuffleSeries ℚ := ⟨fun w ↦ (seq w.length).1.coeff w⟩
  have happrox : ∀ N w, w.length ≤ N → Φ_even.coeff w = (seq N).1.coeff w := fun N w hw ↦
    (hseq_mono hw w le_rfl).symm
  refine ⟨Φ_even, isInDMLambda_of_approx Φ_even fun N ↦ ⟨(seq N).1, (seq N).2.1, happrox N⟩,
    fun w hwo ↦ (seq w.length).2.2 w le_rfl hwo⟩

private lemma poly_eq_zero_of_aeval_sq (p : Polynomial ℚ)
    (hp : ∀ t : ℚ, Polynomial.aeval (t ^ 2) p = 0) : p = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot p ?_
  have hsub : Set.range (fun k : ℕ ↦ ((k : ℚ) ^ 2)) ⊆ { x : ℚ | p.IsRoot x } := by
    rintro _ ⟨k, rfl⟩
    change Polynomial.eval ((k : ℚ) ^ 2) p = 0
    have h := hp (k : ℚ)
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h
  refine Set.Infinite.mono hsub (Set.infinite_range_of_injective fun a b hab ↦ ?_)
  have hsq : ((a : ℚ) - (b : ℚ)) * ((a : ℚ) + (b : ℚ)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hsq with h1 | h2
  · exact Nat.cast_injective (sub_eq_zero.mp h1)
  · have : (a : ℚ) + (b : ℚ) = ((a + b : ℕ) : ℚ) := by push_cast; rfl
    rw [this, Nat.cast_eq_zero] at h2
    omega

private lemma exists_isInDMLambda_poly_X
    (haction : ∀ (R : Type) [CommRing R] [Algebra ℚ R] {G H : DoubleShuffleSeries R},
      IsInDMZero G → IsInDM H → IsInDM (iharaMul G H))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule) :
    ∃ ΦX : DoubleShuffleSeries (Polynomial ℚ), IsInDMLambda Polynomial.X ΦX := by
  rcases exists_even_isInDMLambda_rat_one haction L hL with ⟨Φ, hΦ, heven⟩
  let ΦX : DoubleShuffleSeries (Polynomial ℚ) :=
    ⟨fun w ↦ if Even w.length then Polynomial.C (Φ.coeff w) * Polynomial.X ^ (w.length / 2) else 0⟩
  have haeval : ∀ t : ℚ,
      WordPowerSeries.mapAlgHom (Polynomial.aeval (t ^ 2)) ΦX = scaleSeries t Φ := by
    intro t
    ext w
    rw [WordPowerSeries.coeff_mapAlgHom, coeff_scaleSeries]
    change Polynomial.aeval (t ^ 2)
      (if Even w.length then Polynomial.C (Φ.coeff w) * Polynomial.X ^ (w.length / 2) else 0) = _
    split_ifs with he
    · rcases he with ⟨m, hm⟩
      have hdiv : w.length / 2 = m := by omega
      simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, hdiv]
      change Φ.coeff w * (t ^ 2) ^ m = t ^ w.length * Φ.coeff w
      rw [← pow_mul, mul_comm (Φ.coeff w), show 2 * m = w.length by omega]
    · have hodd : Odd w.length := Nat.not_even_iff_odd.mp he
      rw [map_zero, heven w hodd, mul_zero]
  have h1 : ΦX.coeff [.x] = 0 := by simp [ΦX]
  have h2 : ΦX.coeff [.y] = 0 := by simp [ΦX]
  have hxy : ΦX.coeff [.x, .y] = Polynomial.X := by
    change (if Even 2 then Polynomial.C (Φ.coeff [.x, .y]) * Polynomial.X ^ (2 / 2) else 0) = _
    simp [hΦ.2]
  have hnil : ΦX.coeff [] = 1 := by
    change (if Even 0 then Polynomial.C (Φ.coeff []) * Polynomial.X ^ (0 / 2) else 0) = 1
    simp [hΦ.1.coeff_nil]
  have hsh : IsShuffleGrouplike ΦX := by
    refine ⟨hnil, fun u v ↦ ?_⟩
    apply sub_eq_zero.mp
    refine poly_eq_zero_of_aeval_sq _ fun t ↦ ?_
    let ev : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval (t ^ 2)
    change ev (shufflePairing ΦX (ShuffleAlgebra.ofWord u * ShuffleAlgebra.ofWord v) -
      ΦX.coeff u * ΦX.coeff v) = 0
    rw [map_sub ev, map_mul ev, ← shufflePairing_mapAlgHom ev ΦX,
      ← WordPowerSeries.coeff_mapAlgHom ev ΦX, ← WordPowerSeries.coeff_mapAlgHom ev ΦX, haeval t]
    exact sub_eq_zero.mpr ((isInDMLambda_scaleSeries t hΦ).1.2.2.1.2 u v)
  have hst : IsStuffleGrouplike (phiStar ΦX) := by
    refine ⟨by simp [hnil], fun u v ↦ ?_⟩
    apply sub_eq_zero.mp
    refine poly_eq_zero_of_aeval_sq _ fun t ↦ ?_
    let ev : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval (t ^ 2)
    change ev (stufflePairing (phiStar ΦX) (StuffleAlgebra.ofWord u * StuffleAlgebra.ofWord v) -
      (phiStar ΦX).coeff u * (phiStar ΦX).coeff v) = 0
    rw [map_sub ev, map_mul ev, ← stufflePairing_mapAlgHom ev (phiStar ΦX),
      ← WordPowerSeries.coeff_mapAlgHom ev (phiStar ΦX),
      ← WordPowerSeries.coeff_mapAlgHom ev (phiStar ΦX), mapAlgHom_phiStar, haeval t]
    exact sub_eq_zero.mpr ((isInDMLambda_scaleSeries t hΦ).1.2.2.2.2 u v)
  exact ⟨ΦX, ⟨⟨h1, h2, hsh, hst⟩, hxy⟩⟩

/-- **Racinet's torsor splitting and Cartier–Milnor–Moore isomorphism**: assuming left Ihara
multiplication by $\mathsf{DM}_0$ preserves $\mathsf{DM}$, for any Lie subalgebra
`L : LieSubalgebra ℚ IharaLie` with `L.toSubmodule = dm0Submodule`, there exists a
$\mathbb{Q}$-algebra isomorphism $\mathcal{Z}^f \simeq \mathbb{Q}[X] \otimes_{\mathbb{Q}}
\mathcal{U}(L)^\vee$ sending $\zeta^f(2)$ to $X \otimes 1$. -/
theorem exists_formalMZVAlgebra_algEquiv_polyTensorUEADual_of_action
    (haction : ∀ (R : Type) [CommRing R] [Algebra ℚ R] {G H : DoubleShuffleSeries R},
      IsInDMZero G → IsInDM H → IsInDM (iharaMul G H))
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule) :
    ∃ e : FormalMZVAlgebra ≃ₐ[ℚ] TensorProduct ℚ (Polynomial ℚ) (GradedDualUEA L),
      e (zetaFormal [2]) = Polynomial.X ⊗ₜ[ℚ] 1 := by
  have hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries) :=
    isInDMZero_iharaMul_of_action haction
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _)
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _)
  rcases exists_isInDMLambda_poly_X haction L hL with ⟨ΦX, hΦX⟩
  let B := Polynomial ℚ ⊗[ℚ] FormalMZVZeroAlgebra
  let ιL : Polynomial ℚ →ₐ[ℚ] B := Algebra.TensorProduct.includeLeft
  let ιR : FormalMZVZeroAlgebra →ₐ[ℚ] B := Algebra.TensorProduct.includeRight
  let G_B : DoubleShuffleSeries B := WordPowerSeries.mapAlgHom ιR univFormalMZVZeroSeries
  let H_B : DoubleShuffleSeries B := WordPowerSeries.mapAlgHom ιL ΦX
  have hGB : IsInDMZero G_B := isInDMZero_univFormalMZVZeroSeries.mapAlgHom ιR
  have hHB : IsInDMLambda (Polynomial.X ⊗ₜ[ℚ] (1 : FormalMZVZeroAlgebra)) H_B := hΦX.mapAlgHom ιL
  let Ψ_B : DoubleShuffleSeries B := iharaMul G_B H_B
  have hΨB : IsInDMLambda (Polynomial.X ⊗ₜ[ℚ] (1 : FormalMZVZeroAlgebra)) Ψ_B :=
    isInDMLambda_iharaMul_of_action haction hGB hHB
  let toFun : FormalMZVAlgebra →ₐ[ℚ] B := dmEquivAlgHom B ⟨Ψ_B, hΨB.1⟩
  have hto_z2 : toFun (zetaFormal [2]) = Polynomial.X ⊗ₜ[ℚ] 1 := by
    rw [dmEquivAlgHom_apply_zetaFormal]
    exact hΨB.2
  let evA : Polynomial ℚ →ₐ[ℚ] FormalMZVAlgebra := Polynomial.aeval (zetaFormal [2])
  let H_A : DoubleShuffleSeries FormalMZVAlgebra := WordPowerSeries.mapAlgHom evA ΦX
  have hHA : IsInDMLambda (zetaFormal [2]) H_A := by
    simpa [evA] using hΦX.mapAlgHom evA
  have huniv : IsInDMLambda (zetaFormal [2]) univFormalMZVSeries :=
    ⟨isInDM_univFormalMZVSeries, by
      change zetaShuffleFormal (ShuffleAlgebra.ofWord [.x, .y]) = zetaFormal [2]
      rw [zetaFormal_two_eq]⟩
  rcases exists_dmZero_iharaMul_eq haction L hL huniv hHA with ⟨G_A, hGA, hGA_eq⟩
  let gA : FormalMZVZeroAlgebra →ₐ[ℚ] FormalMZVAlgebra :=
    dmZeroEquivAlgHom FormalMZVAlgebra ⟨G_A, hGA⟩
  let invFun : B →ₐ[ℚ] FormalMZVAlgebra :=
    Algebra.TensorProduct.lift evA gA (fun _ _ ↦ Commute.all _ _)
  have hcompL : invFun.comp ιL = evA :=
    Algebra.TensorProduct.lift_comp_includeLeft evA gA (fun _ _ ↦ Commute.all _ _)
  have hcompR : invFun.comp ιR = gA :=
    Algebra.TensorProduct.lift_comp_includeRight evA gA (fun _ _ ↦ Commute.all _ _)
  have hleft : invFun.comp toFun = AlgHom.id ℚ FormalMZVAlgebra := by
    apply (dmEquivAlgHom FormalMZVAlgebra).symm.injective
    apply Subtype.ext
    rw [dmEquivAlgHom_symm_comp]
    have hto_symm : ((dmEquivAlgHom B).symm toFun).1 = Ψ_B :=
      congrArg Subtype.val ((dmEquivAlgHom B).symm_apply_apply ⟨Ψ_B, hΨB.1⟩)
    rw [hto_symm]
    change WordPowerSeries.mapAlgHom invFun (iharaMul G_B H_B) =
      WordPowerSeries.mapAlgHom (AlgHom.id ℚ FormalMZVAlgebra) univFormalMZVSeries
    rw [mapAlgHom_iharaMul]
    have h1 : WordPowerSeries.mapAlgHom invFun G_B = G_A := by
      ext w
      rw [WordPowerSeries.coeff_mapAlgHom, WordPowerSeries.coeff_mapAlgHom]
      change (invFun.comp ιR) (univFormalMZVZeroSeries.coeff w) = G_A.coeff w
      rw [hcompR, coeff_univFormalMZVZeroSeries]
      exact congrArg (fun S : DoubleShuffleZeroSet FormalMZVAlgebra ↦ S.1.coeff w)
        ((dmZeroEquivAlgHom FormalMZVAlgebra).symm_apply_apply ⟨G_A, hGA⟩)
    have h2 : WordPowerSeries.mapAlgHom invFun H_B = H_A := by
      ext w
      rw [WordPowerSeries.coeff_mapAlgHom, WordPowerSeries.coeff_mapAlgHom,
        WordPowerSeries.coeff_mapAlgHom]
      change (invFun.comp ιL) (ΦX.coeff w) = evA (ΦX.coeff w)
      rw [hcompL]
    rw [h1, h2, hGA_eq]
    ext w; simp
  have hright : toFun.comp invFun = AlgHom.id ℚ B := by
    have hL_eq : (toFun.comp invFun).comp ιL = ιL := by
      rw [AlgHom.comp_assoc, hcompL]
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, evA, Polynomial.aeval_X, hto_z2, ιL]
      rfl
    have hR_eq : (toFun.comp invFun).comp ιR = ιR := by
      rw [AlgHom.comp_assoc, hcompR]
      apply (dmZeroEquivAlgHom B).symm.injective
      apply Subtype.ext
      have hG'_def : ((dmZeroEquivAlgHom B).symm (toFun.comp gA)).1 =
          WordPowerSeries.mapAlgHom toFun G_A := by
        rw [dmZeroEquivAlgHom_symm_comp]
        have hg : ((dmZeroEquivAlgHom FormalMZVAlgebra).symm gA).1 = G_A :=
          congrArg Subtype.val ((dmZeroEquivAlgHom FormalMZVAlgebra).symm_apply_apply ⟨G_A, hGA⟩)
        rw [hg]
      have hH_map : WordPowerSeries.mapAlgHom toFun H_A = H_B := by
        have hcomp : toFun.comp evA = ιL := by rw [← hL_eq, AlgHom.comp_assoc, hcompL]
        ext w
        rw [WordPowerSeries.coeff_mapAlgHom, WordPowerSeries.coeff_mapAlgHom,
          WordPowerSeries.coeff_mapAlgHom]
        change (toFun.comp evA) (ΦX.coeff w) = ιL (ΦX.coeff w)
        rw [hcomp]
      have hprod : iharaMul (WordPowerSeries.mapAlgHom toFun G_A) H_B = iharaMul G_B H_B := by
        calc iharaMul (WordPowerSeries.mapAlgHom toFun G_A) H_B
            = iharaMul (WordPowerSeries.mapAlgHom toFun G_A)
                (WordPowerSeries.mapAlgHom toFun H_A) := by rw [hH_map]
          _ = WordPowerSeries.mapAlgHom toFun (iharaMul G_A H_A) := (mapAlgHom_iharaMul _ _ _).symm
          _ = WordPowerSeries.mapAlgHom toFun univFormalMZVSeries := by rw [hGA_eq]
          _ = Ψ_B := congrArg Subtype.val ((dmEquivAlgHom B).symm_apply_apply ⟨Ψ_B, hΨB.1⟩)
          _ = iharaMul G_B H_B := rfl
      have hG'_eq : WordPowerSeries.mapAlgHom toFun G_A = G_B := by
        have hG'0 : (WordPowerSeries.mapAlgHom toFun G_A).coeff [] = 1 := by simp [hGA.1.coeff_nil]
        calc WordPowerSeries.mapAlgHom toFun G_A
            = iharaMul (WordPowerSeries.mapAlgHom toFun G_A) 1 := (iharaMul_one _).symm
          _ = iharaMul (WordPowerSeries.mapAlgHom toFun G_A) (iharaMul H_B (iharaInv H_B)) := by
              rw [iharaMul_iharaInv_self hHB.1.coeff_nil]
          _ = iharaMul (iharaMul (WordPowerSeries.mapAlgHom toFun G_A) H_B) (iharaInv H_B) := by
              rw [iharaMul_assoc hG'0 hHB.1.coeff_nil]
          _ = iharaMul (iharaMul G_B H_B) (iharaInv H_B) := by rw [hprod]
          _ = iharaMul G_B (iharaMul H_B (iharaInv H_B)) := by
              rw [← iharaMul_assoc hGB.1.coeff_nil hHB.1.coeff_nil]
          _ = iharaMul G_B 1 := by rw [iharaMul_iharaInv_self hHB.1.coeff_nil]
          _ = G_B := iharaMul_one _
      rw [hG'_def, hG'_eq]
      rfl
    exact Algebra.TensorProduct.ext hL_eq hR_eq
  let e₀ : FormalMZVAlgebra ≃ₐ[ℚ] B :=
    AlgEquiv.ofAlgHom toFun invFun hright hleft
  let e : FormalMZVAlgebra ≃ₐ[ℚ] TensorProduct ℚ (Polynomial ℚ) (GradedDualUEA L) :=
    e₀.trans (Algebra.TensorProduct.congr AlgEquiv.refl
      (formalMZVZeroAlgEquivGradedDualUEA hmul L hL))
  refine ⟨e, ?_⟩
  change Algebra.TensorProduct.congr AlgEquiv.refl (formalMZVZeroAlgEquivGradedDualUEA hmul L hL)
      (toFun (zetaFormal [2])) = Polynomial.X ⊗ₜ[ℚ] 1
  rw [hto_z2]
  change (AlgEquiv.refl : Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ) Polynomial.X ⊗ₜ[ℚ]
    formalMZVZeroAlgEquivGradedDualUEA hmul L hL 1 = Polynomial.X ⊗ₜ[ℚ] 1
  rw [map_one]
  rfl

end SplittingIsomorphism

end PaperLib.MultipleZeta
