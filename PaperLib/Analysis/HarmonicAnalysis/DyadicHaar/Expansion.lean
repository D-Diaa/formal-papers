module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Dyadic Haar Expansions, Lattice Rectangles, and Approximation

This module develops finite dyadic Haar expansions of dyadic boxes and lattice rectangles on
$[0, 1)^d$, dyadic decompositions of lattice rectangles, and inner/outer lattice rectangle
approximations of arbitrary axis-aligned rectangles in $[0, 1)^d$.

## Main declarations

* `PaperLib.MeasureTheory.haarInner1D`, `PaperLib.MeasureTheory.haarNormSq1D`,
  `PaperLib.MeasureTheory.haarCoeff1D`, `PaperLib.MeasureTheory.haar1DFinset`,
  `PaperLib.MeasureTheory.indicator_dyadicInterval1D_eq_sum`,
  `PaperLib.MeasureTheory.sum_abs_haarCoeff1D_indicator_dyadicInterval1D_eq_one`:
  1D Haar coefficients, exact dyadic interval expansions, and $\ell^1$-coefficient normalization.
* `PaperLib.MeasureTheory.indicator_dyadicBox_eq_sum_haarFinset`,
  `PaperLib.MeasureTheory.haarCoeff_indicator_dyadicBox_const`,
  `PaperLib.MeasureTheory.indicator_dyadicBox_sub_volume_eq_sum`,
  `PaperLib.MeasureTheory.abs_haarCoeff_indicator_dyadicBox_le_one`,
  `PaperLib.MeasureTheory.sum_abs_haarCoeff_indicator_dyadicBox_eq_one`,
  `PaperLib.MeasureTheory.sum_abs_haarCoeff_indicator_dyadicBox_one_eq`:
  $d$-dimensional dyadic box Haar expansion, centered volume subtraction, and $\ell^1$ bounds.
* `PaperLib.MeasureTheory.LatticeRect`, `PaperLib.MeasureTheory.LatticeRect.SubUnitCube`,
  `PaperLib.MeasureTheory.LatticeRect.toSet`, `PaperLib.MeasureTheory.latticeRectFinset`,
  `PaperLib.MeasureTheory.strictLatticeRectFinset`: axis-aligned lattice rectangles on
  $2^{-\ell}\mathbb{Z}^d$, measurability, volume, and cardinality bounds.
* `PaperLib.MeasureTheory.exists_dyadicDecomp1D`, `PaperLib.MeasureTheory.exists_dyadicBox_decomp`,
  `PaperLib.MeasureTheory.smallCornerLatticeRect`,
  `PaperLib.MeasureTheory.not_exists_dyadicBox_subset_smallCube_of_totalOrder_le`,
  `PaperLib.MeasureTheory.exists_haar_expansion_latticeRect`: dyadic decompositions of 1D intervals
  and $d$-dimensional lattice rectangles, total-order sharpness counterexample for $d \ge 2$, and
  Haar expansions of lattice rectangles.
* `PaperLib.MeasureTheory.innerLatticeRect`, `PaperLib.MeasureTheory.outerLatticeRect`,
  `PaperLib.MeasureTheory.innerLatticeRect_subUnitCube`,
  `PaperLib.MeasureTheory.outerLatticeRect_subUnitCube`,
  `PaperLib.MeasureTheory.innerLatticeRect_toSet_subset`,
  `PaperLib.MeasureTheory.subset_outerLatticeRect_toSet`,
  `PaperLib.MeasureTheory.volume_real_outerLatticeRect_sub_innerLatticeRect_le`,
  `PaperLib.MeasureTheory.volume_real_outerLatticeRect_sdiff_innerLatticeRect_le`:
  inner and outer lattice rectangle approximations of axis-aligned rectangles with
  $2 d \cdot 2^{-\ell}$ volume-difference bound.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace PaperLib.MeasureTheory

/-! ### 1. One-Dimensional and Multidimensional Dyadic Box Haar Expansions -/

/-- The 1D $L^2([0, 1))$ inner product $\int_{[0, 1)} f(t) h_{s, p}(t)\, dt$. -/
noncomputable def haarInner1D (f : ℝ → ℝ) (s p : ℕ) : ℝ :=
  ∫ t in Set.Ico (0 : ℝ) 1, f t * haar1D s p t

theorem haarInner1D_def (f : ℝ → ℝ) (s p : ℕ) :
    haarInner1D f s p = ∫ t in Set.Ico (0 : ℝ) 1, f t * haar1D s p t := by rfl

/-- The squared $L^2([0, 1))$ norm of the 1D Haar wavelet `haar1D s p`. -/
noncomputable def haarNormSq1D (s p : ℕ) : ℝ := haarInner1D (haar1D s p) s p

theorem haarNormSq1D_def (s p : ℕ) :
    haarNormSq1D s p = haarInner1D (haar1D s p) s p := by rfl

/-- The normalized 1D Haar coefficient
$\langle f, h_{s, p} \rangle / \langle h_{s, p}, h_{s, p} \rangle$. -/
noncomputable def haarCoeff1D (f : ℝ → ℝ) (s p : ℕ) : ℝ :=
  haarInner1D f s p / haarNormSq1D s p

theorem haarCoeff1D_def (f : ℝ → ℝ) (s p : ℕ) :
    haarCoeff1D f s p = haarInner1D f s p / haarNormSq1D s p := by rfl

/-- Finite set of valid 1D Haar wavelet index pairs $(s, p)$ with $s \le h$ and
$p < \mathrm{haarPosBound}(s)$. -/
def haar1DFinset (h : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (h + 1)).biUnion fun s ↦
    (Finset.range (haarPosBound s)).map ⟨fun p ↦ (s, p), fun _ _ hEq ↦ by cases hEq; rfl⟩

@[simp, grind =] theorem mem_haar1DFinset_iff {h : ℕ} {q : ℕ × ℕ} :
    q ∈ haar1DFinset h ↔ q.1 ≤ h ∧ q.2 < haarPosBound q.1 := by
  simp only [haar1DFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
  exact ⟨fun ⟨s, hs, p, hp, hEq⟩ ↦ hEq ▸ ⟨Nat.lt_succ_iff.mp hs, hp⟩,
    fun ⟨hs, hp⟩ ↦ ⟨q.1, Nat.lt_succ_iff.mpr hs, q.2, hp, by cases q; rfl⟩⟩

private lemma haarNormSq1D_pos {s p : ℕ} (hp : p < haarPosBound s) : 0 < haarNormSq1D s p := by
  rw [haarNormSq1D_def, haarInner1D_def, setIntegral_Ico_haar1D_mul_haar1D_self hp]
  split_ifs
  · exact zero_lt_one
  · exact zpow_pos two_pos _

private lemma integrableOn_haar1D_mul_haar1D (s₁ p₁ s₂ p₂ : ℕ) :
    IntegrableOn (fun t ↦ haar1D s₁ p₁ t * haar1D s₂ p₂ t) (Set.Ico (0 : ℝ) 1) volume := by
  refine IntegrableOn.of_bound (by rw [Real.volume_Ico]; simp)
    (((measurable_haar1D s₁ p₁).mul (measurable_haar1D s₂ p₂)).aestronglyMeasurable) 1 ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (abs_haar1D_le_one s₁ p₁ t) (abs_haar1D_le_one s₂ p₂ t)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma dyadicInterval1D_succ_subset (k a : ℕ) :
    dyadicInterval1D ((k + 1 : ℕ) : ℤ) (a : ℤ) ⊆ dyadicInterval1D (k : ℤ) ((a / 2 : ℕ) : ℤ) := by
  have hsplit := dyadicInterval1D_eq_even_union_odd (k : ℤ) ((a / 2 : ℕ) : ℤ)
  rcases Nat.mod_two_eq_zero_or_one a with hm | hm
  · have h : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) := by exact_mod_cast (by omega : a = 2 * (a / 2))
    rw [Nat.cast_add, Nat.cast_one, h, ← dyadicInterval1DEven_def, hsplit]
    exact Set.subset_union_left
  · have h : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) + 1 := by
      exact_mod_cast (by omega : a = 2 * (a / 2) + 1)
    rw [Nat.cast_add, Nat.cast_one, h, ← dyadicInterval1DOdd_def, hsplit]
    exact Set.subset_union_right

private lemma indicator_dyadicInterval1D_succ (k a : ℕ) (x : ℝ) :
    (dyadicInterval1D ((k + 1 : ℕ) : ℤ) (a : ℤ)).indicator (1 : ℝ → ℝ) x =
      (1 / 2 : ℝ) * (dyadicInterval1D (k : ℤ) ((a / 2 : ℕ) : ℤ)).indicator (1 : ℝ → ℝ) x +
        (if a % 2 = 0 then (1 / 2 : ℝ) else -(1 / 2)) * haar1D (k + 1) (a / 2) x := by
  have hpar : (dyadicInterval1D (k : ℤ) ((a / 2 : ℕ) : ℤ)).indicator (1 : ℝ → ℝ) x =
      (dyadicInterval1DEven (k : ℤ) ((a / 2 : ℕ) : ℤ)).indicator (1 : ℝ → ℝ) x +
        (dyadicInterval1DOdd (k : ℤ) ((a / 2 : ℕ) : ℤ)).indicator (1 : ℝ → ℝ) x := by
    rw [dyadicInterval1D_eq_even_union_odd,
      Set.indicator_union_of_disjoint (disjoint_dyadicInterval1DEven_odd _ _)]
  rw [haar1D_succ, hpar, dyadicInterval1DEven_def, dyadicInterval1DOdd_def]
  rcases Nat.mod_two_eq_zero_or_one a with hm | hm
  · have h : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) := by exact_mod_cast (by omega : a = 2 * (a / 2))
    simp only [hm, ↓reduceIte, Nat.cast_add, Nat.cast_one, h]; ring
  · have h : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) + 1 := by
      exact_mod_cast (by omega : a = 2 * (a / 2) + 1)
    simp only [hm, Nat.one_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, h]; ring

private lemma haar1D_succ_on_dyadicInterval1D {k a : ℕ} {x : ℝ}
    (hx : x ∈ dyadicInterval1D ((k + 1 : ℕ) : ℤ) (a : ℤ)) :
    haar1D (k + 1) (a / 2) x = if a % 2 = 0 then 1 else -1 := by
  rcases Nat.mod_two_eq_zero_or_one a with hm | hm
  · have h : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) := by exact_mod_cast (by omega : a = 2 * (a / 2))
    have he : x ∈ dyadicInterval1DEven (k : ℤ) ((a / 2 : ℕ) : ℤ) := by
      rw [dyadicInterval1DEven_def, ← h]; exact hx
    have ho : x ∉ dyadicInterval1DOdd (k : ℤ) ((a / 2 : ℕ) : ℤ) :=
      Set.disjoint_left.mp (disjoint_dyadicInterval1DEven_odd _ _) he
    rw [dyadicInterval1DEven_def] at he; rw [dyadicInterval1DOdd_def] at ho
    rw [haar1D_succ, Set.indicator_of_mem he, Set.indicator_of_notMem ho, Pi.one_apply, sub_zero]
    simp [hm]
  · have h : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) + 1 := by
      exact_mod_cast (by omega : a = 2 * (a / 2) + 1)
    have ho : x ∈ dyadicInterval1DOdd (k : ℤ) ((a / 2 : ℕ) : ℤ) := by
      rw [dyadicInterval1DOdd_def, ← h]; exact hx
    have he : x ∉ dyadicInterval1DEven (k : ℤ) ((a / 2 : ℕ) : ℤ) :=
      Set.disjoint_right.mp (disjoint_dyadicInterval1DEven_odd _ _) ho
    rw [dyadicInterval1DEven_def] at he; rw [dyadicInterval1DOdd_def] at ho
    rw [haar1D_succ, Set.indicator_of_notMem he, Set.indicator_of_mem ho, Pi.one_apply, zero_sub]
    simp [hm]

private lemma exists_dyadicInterval1D_expansion (ℓ a : ℕ) (ha : a < 2 ^ ℓ) :
    ∃ c : ℕ → ℕ → ℝ,
      (∀ x, (dyadicInterval1D (ℓ : ℤ) (a : ℤ)).indicator (1 : ℝ → ℝ) x =
        ∑ q ∈ haar1DFinset ℓ, c q.1 q.2 * haar1D q.1 q.2 x) ∧
      (∑ q ∈ haar1DFinset ℓ, |c q.1 q.2| = 1) ∧
      (∀ s p, ∀ x ∈ dyadicInterval1D (ℓ : ℤ) (a : ℤ), 0 ≤ c s p * haar1D s p x) := by
  induction ℓ generalizing a with
  | zero =>
    obtain rfl : a = 0 := by simpa using ha
    let c : ℕ → ℕ → ℝ := fun s p ↦ if s = 0 ∧ p = 0 then 1 else 0
    have hfin : haar1DFinset 0 = {(0, 0)} := by
      ext ⟨s, p⟩; simp only [mem_haar1DFinset_iff, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hs, hp⟩
        obtain rfl : s = 0 := Nat.le_zero.mp hs
        rw [haarPosBound_zero] at hp; exact ⟨rfl, by omega⟩
      · rintro ⟨rfl, rfl⟩; simp [haarPosBound_zero]
    have heq0 : dyadicInterval1D ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) = Set.Ico (0 : ℝ) 1 := by
      ext x; simp [mem_dyadicInterval1D]
    refine ⟨c, fun x ↦ by rw [hfin, Finset.sum_singleton, heq0]; simp [c, haar1D_zero],
      by rw [hfin, Finset.sum_singleton]; simp [c], fun s p x hx ↦ ?_⟩
    by_cases hsp : s = 0 ∧ p = 0
    · rcases hsp with ⟨rfl, rfl⟩; rw [heq0] at hx; simp [c, haar1D_zero, hx]
    · simp [c, hsp]
  | succ k ih =>
    have hq : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
    obtain ⟨c0, h0_exp, h0_norm, h0_nn⟩ := ih (a / 2) hq
    let r : ℝ := if a % 2 = 0 then 1 / 2 else -(1 / 2)
    let c : ℕ → ℕ → ℝ := fun s p ↦
      if s ≤ k then (1 / 2 : ℝ) * c0 s p else if s = k + 1 ∧ p = a / 2 then r else 0
    let emb : ℕ ↪ ℕ × ℕ := ⟨fun p ↦ (k + 1, p), fun _ _ h ↦ by cases h; rfl⟩
    have hsplit : haar1DFinset (k + 1) =
        haar1DFinset k ∪ (Finset.range (haarPosBound (k + 1))).map emb := by
      ext ⟨s, p⟩
      simp only [Finset.mem_union, mem_haar1DFinset_iff, Finset.mem_map, Finset.mem_range]
      constructor
      · rintro ⟨hs, hp⟩; rcases Nat.eq_or_lt_of_le hs with rfl | hlt
        · exact Or.inr ⟨p, hp, rfl⟩
        · exact Or.inl ⟨Nat.lt_succ_iff.mp hlt, hp⟩
      · rintro (⟨hs, hp⟩ | ⟨p', hp', hEq⟩)
        · exact ⟨Nat.le_succ_of_le hs, hp⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨le_rfl, hp'⟩
    have hdisj : Disjoint (haar1DFinset k) ((Finset.range (haarPosBound (k + 1))).map emb) := by
      rw [Finset.disjoint_left]; intro q hq1 hq2
      rw [mem_haar1DFinset_iff] at hq1; rw [Finset.mem_map] at hq2
      rcases hq2 with ⟨p, _, rfl⟩; have h1 := hq1.1; change k + 1 ≤ k at h1; omega
    have hmem : a / 2 ∈ Finset.range (haarPosBound (k + 1)) := by
      rw [Finset.mem_range, haarPosBound_succ]; exact hq
    have hknot : ¬ k + 1 ≤ k := Nat.not_succ_le_self k
    refine ⟨c, ?_, ?_, ?_⟩
    · intro x
      rw [indicator_dyadicInterval1D_succ, h0_exp x, Finset.mul_sum, hsplit,
        Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun q hqm ↦ ?_
        simp only [c, (mem_haar1DFinset_iff.mp hqm).1, ↓reduceIte]; ring
      · symm; rw [Finset.sum_map, Finset.sum_eq_single (a / 2)]
        · change c (k + 1) (a / 2) * haar1D (k + 1) (a / 2) x = _
          simp only [c, hknot, ↓reduceIte, and_self, r]
        · intro p _ hne; change c (k + 1) p * _ = _
          simp only [c, hknot, ↓reduceIte, true_and, hne, zero_mul]
        · exact fun h ↦ (h hmem).elim
    · rw [hsplit, Finset.sum_union hdisj]
      have hL : ∑ q ∈ haar1DFinset k, |c q.1 q.2| = 1 / 2 := by
        have hc : ∑ q ∈ haar1DFinset k, |c q.1 q.2| =
            ∑ q ∈ haar1DFinset k, (1 / 2 : ℝ) * |c0 q.1 q.2| :=
          Finset.sum_congr rfl fun q hqm ↦ by
            simp only [c, (mem_haar1DFinset_iff.mp hqm).1, ↓reduceIte, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        rw [hc, ← Finset.mul_sum, h0_norm, mul_one]
      have hR : ∑ q ∈ (Finset.range (haarPosBound (k + 1))).map emb, |c q.1 q.2| = 1 / 2 := by
        rw [Finset.sum_map, Finset.sum_eq_single (a / 2)]
        · change |c (k + 1) (a / 2)| = 1 / 2
          simp only [c, hknot, ↓reduceIte, and_self]
          rcases Nat.mod_two_eq_zero_or_one a with hm | hm <;> simp [r, hm]
        · intro p _ hne; change |c (k + 1) p| = 0
          simp only [c, hknot, ↓reduceIte, true_and, hne, abs_zero]
        · exact fun h ↦ (h hmem).elim
      rw [hL, hR]; norm_num
    · intro s p x hx
      by_cases hs : s ≤ k
      · simp only [c, hs, ↓reduceIte, mul_assoc]
        exact mul_nonneg (by norm_num) (h0_nn s p x (dyadicInterval1D_succ_subset k a hx))
      · by_cases hsp : s = k + 1 ∧ p = a / 2
        · rcases hsp with ⟨rfl, rfl⟩
          simp only [c, hs, ↓reduceIte, and_self, haar1D_succ_on_dyadicInterval1D hx]
          rcases Nat.mod_two_eq_zero_or_one a with hm | hm <;> simp [r, hm]
        · simp [c, hs, hsp]

private lemma haarCoeff1D_eq_of_expansion {f : ℝ → ℝ} {h : ℕ} {c : ℕ → ℕ → ℝ}
    (hf : ∀ x, f x = ∑ q ∈ haar1DFinset h, c q.1 q.2 * haar1D q.1 q.2 x)
    {q : ℕ × ℕ} (hq : q ∈ haar1DFinset h) :
    haarCoeff1D f q.1 q.2 = c q.1 q.2 := by
  have hinner : haarInner1D f q.1 q.2 = c q.1 q.2 * haarNormSq1D q.1 q.2 := by
    rw [haarInner1D_def]
    have hmul : ∀ t, f t * haar1D q.1 q.2 t =
        ∑ r ∈ haar1DFinset h, c r.1 r.2 * (haar1D r.1 r.2 t * haar1D q.1 q.2 t) := fun t ↦ by
      rw [hf t, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hmul]
    rw [integral_finsetSum (haar1DFinset h) fun r _ ↦
      (integrableOn_haar1D_mul_haar1D r.1 r.2 q.1 q.2).const_mul (c r.1 r.2),
      Finset.sum_eq_single q]
    · simp_rw [integral_const_mul]; rfl
    · intro r hr hrne
      have hne' : r.1 ≠ q.1 ∨ r.2 ≠ q.2 := by
        by_contra hc; push Not at hc; exact hrne (Prod.ext hc.1 hc.2)
      rw [integral_const_mul, setIntegral_Ico_haar1D_mul_haar1D_of_ne
        (mem_haar1DFinset_iff.mp hr).2 (mem_haar1DFinset_iff.mp hq).2 hne', mul_zero]
    · exact fun hnot ↦ (hnot hq).elim
  rw [haarCoeff1D_def, hinner,
    mul_div_cancel_right₀ _ (haarNormSq1D_pos (mem_haar1DFinset_iff.mp hq).2).ne']

/-- The 1D Haar coefficient of a dyadic interval indicator of order $\ell$ vanishes at every valid
higher-order 1D Haar wavelet $(s, p)$ with $s > \ell$. -/
theorem haarCoeff1D_indicator_dyadicInterval1D_eq_zero_of_lt {ℓ s p : ℕ} {a : ℤ}
    (hℓs : ℓ < s) (hp : p < haarPosBound s) :
    haarCoeff1D ((dyadicInterval1D (ℓ : ℤ) a).indicator (1 : ℝ → ℝ)) s p = 0 := by
  rw [haarCoeff1D_def, haarInner1D_def,
    setIntegral_Ico_indicator_dyadicInterval1D_mul_haar1D_eq_zero hℓs hp, zero_div]

/-- Exact finite Haar wavelet expansion of a 1D dyadic interval indicator inside $[0, 1)$ over
1D Haar wavelets of order $\le h$ whenever $\ell \le h$. -/
theorem indicator_dyadicInterval1D_eq_sum {ℓ h : ℕ} {a : ℤ} (ha0 : 0 ≤ a)
    (ha : a < (2 : ℤ) ^ ℓ) (hh : ℓ ≤ h) (x : ℝ) :
    (dyadicInterval1D (ℓ : ℤ) a).indicator (1 : ℝ → ℝ) x =
      ∑ q ∈ haar1DFinset h,
        haarCoeff1D ((dyadicInterval1D (ℓ : ℤ) a).indicator 1) q.1 q.2 * haar1D q.1 q.2 x := by
  lift a to ℕ using ha0
  obtain ⟨c, hexp, _, _⟩ := exists_dyadicInterval1D_expansion ℓ a (by exact_mod_cast ha)
  have hsub : haar1DFinset ℓ ⊆ haar1DFinset h := fun q hq ↦ by
    rw [mem_haar1DFinset_iff] at hq ⊢; exact ⟨hq.1.trans hh, hq.2⟩
  rw [hexp x, ← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun q hq ↦ by rw [haarCoeff1D_eq_of_expansion hexp hq]
  · intro q hqh hqℓ
    rw [mem_haar1DFinset_iff] at hqh hqℓ
    have hlt : ℓ < q.1 := by by_contra hle; exact hqℓ ⟨Nat.le_of_not_lt hle, hqh.2⟩
    rw [haarCoeff1D_indicator_dyadicInterval1D_eq_zero_of_lt hlt hqh.2, zero_mul]

/-- Every term in the 1D Haar expansion of `dyadicInterval1D ℓ a` is nonnegative on
`dyadicInterval1D ℓ a`. -/
theorem haarCoeff1D_indicator_dyadicInterval1D_mul_nonneg {ℓ s p : ℕ} {a : ℤ} (ha0 : 0 ≤ a)
    (ha : a < (2 : ℤ) ^ ℓ) (hp : p < haarPosBound s) {x : ℝ}
    (hx : x ∈ dyadicInterval1D (ℓ : ℤ) a) :
    0 ≤ haarCoeff1D ((dyadicInterval1D (ℓ : ℤ) a).indicator 1) s p * haar1D s p x := by
  lift a to ℕ using ha0
  by_cases hs : s ≤ ℓ
  · obtain ⟨c, hexp, _, hnn⟩ := exists_dyadicInterval1D_expansion ℓ a (by exact_mod_cast ha)
    have hmem : (s, p) ∈ haar1DFinset ℓ := mem_haar1DFinset_iff.mpr ⟨hs, hp⟩
    rw [haarCoeff1D_eq_of_expansion hexp hmem]
    exact hnn s p x hx
  · rw [haarCoeff1D_indicator_dyadicInterval1D_eq_zero_of_lt (Nat.lt_of_not_ge hs) hp, zero_mul]

/-- The $\ell^1$-norm of the 1D Haar coefficients of a dyadic interval in $[0, 1)$ equals $1$. -/
theorem sum_abs_haarCoeff1D_indicator_dyadicInterval1D_eq_one {ℓ h : ℕ} {a : ℤ} (ha0 : 0 ≤ a)
    (ha : a < (2 : ℤ) ^ ℓ) (hh : ℓ ≤ h) :
    ∑ q ∈ haar1DFinset h,
      |haarCoeff1D ((dyadicInterval1D (ℓ : ℤ) a).indicator 1) q.1 q.2| = 1 := by
  lift a to ℕ using ha0
  obtain ⟨c, hexp, hnorm, _⟩ := exists_dyadicInterval1D_expansion ℓ a (by exact_mod_cast ha)
  have hsub : haar1DFinset ℓ ⊆ haar1DFinset h := fun q hq ↦ by
    rw [mem_haar1DFinset_iff] at hq ⊢; exact ⟨hq.1.trans hh, hq.2⟩
  rw [← hnorm, ← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun q hq ↦ by rw [haarCoeff1D_eq_of_expansion hexp hq]
  · intro q hqh hqℓ
    rw [mem_haar1DFinset_iff] at hqh hqℓ
    have hlt : ℓ < q.1 := by by_contra hle; exact hqℓ ⟨Nat.le_of_not_lt hle, hqh.2⟩
    rw [haarCoeff1D_indicator_dyadicInterval1D_eq_zero_of_lt hlt hqh.2, abs_zero]

/-! ### 2. Multidimensional Dyadic Box Haar Expansion -/

private lemma setIntegral_unitCube_prod_eq {d : ℕ} (g : Fin d → ℝ → ℝ) :
    ∫ x in unitCube d, ∏ i, g i (x i) = ∏ i, ∫ t in Set.Ico (0 : ℝ) 1, g i t := by
  have hmeas : (volume : Measure (Fin d → ℝ)).restrict (unitCube d) =
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [unitCube_def, volume_pi, Measure.restrict_pi_pi]
  rw [hmeas, integral_fintype_prod_eq_prod]

private lemma indicator_dyadicBox_eq_prod {d : ℕ} (B : DyadicBox d) (x : Fin d → ℝ) :
    B.toSet.indicator (1 : (Fin d → ℝ) → ℝ) x =
      ∏ i, (dyadicInterval1D (B.order i) (B.pos i)).indicator (1 : ℝ → ℝ) (x i) := by
  by_cases hx : x ∈ B.toSet
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ by
      rw [Set.indicator_of_mem (DyadicBox.mem_toSet.mp hx i), Pi.one_apply]).symm
  · rw [Set.indicator_of_notMem hx]
    rw [DyadicBox.mem_toSet, not_forall] at hx; obtain ⟨i, hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (Set.indicator_of_notMem hi (1 : ℝ → ℝ))).symm

/-- Factorization of the $d$-dimensional Haar inner product of a dyadic box indicator into the
product of 1D Haar inner products. -/
theorem haarInner_indicator_dyadicBox_eq_prod {d : ℕ} (B : DyadicBox d) (H : HaarIndex d) :
    haarInner (B.toSet.indicator 1) H =
      ∏ i, haarInner1D ((dyadicInterval1D (B.order i) (B.pos i)).indicator 1)
        (H.shape i) (H.pos i) := by
  rw [haarInner_def]
  simp_rw [indicator_dyadicBox_eq_prod B, HaarIndex.haarFun_def, ← Finset.prod_mul_distrib]
  exact setIntegral_unitCube_prod_eq fun i t ↦
    (dyadicInterval1D (B.order i) (B.pos i)).indicator (1 : ℝ → ℝ) t *
      haar1D (H.shape i) (H.pos i) t

/-- Factorization of the $d$-dimensional Haar coefficient of a dyadic box indicator into the
product of 1D Haar coefficients. -/
theorem haarCoeff_indicator_dyadicBox_eq_prod {d : ℕ} (B : DyadicBox d) (H : HaarIndex d) :
    haarCoeff (B.toSet.indicator 1) H =
      ∏ i, haarCoeff1D ((dyadicInterval1D (B.order i) (B.pos i)).indicator 1)
        (H.shape i) (H.pos i) := by
  rw [haarCoeff_def, haarInner_indicator_dyadicBox_eq_prod, haarNormSq_eq_prod,
    ← Finset.prod_div_distrib]; rfl

private def boxHaarIndexEmb {d : ℕ} : (Fin d → ℕ × ℕ) ↪ HaarIndex d where
  toFun f := ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
  inj' _ _ h := funext fun i ↦
    Prod.ext (congrFun (congrArg HaarIndex.shape h) i) (congrFun (congrArg HaarIndex.pos h) i)

private def boxHaarIndexFinset {d : ℕ} (B : DyadicBox d) : Finset (HaarIndex d) :=
  (Fintype.piFinset fun i : Fin d ↦ haar1DFinset (B.order i)).map boxHaarIndexEmb

private lemma mem_boxHaarIndexFinset_iff {d : ℕ} {B : DyadicBox d} {H : HaarIndex d} :
    H ∈ boxHaarIndexFinset B ↔ H.InUnitCube ∧ ∀ i, H.shape i ≤ B.order i := by
  simp only [boxHaarIndexFinset, boxHaarIndexEmb, Finset.mem_map, Fintype.mem_piFinset,
    mem_haar1DFinset_iff]
  exact ⟨fun ⟨f, hf, hEq⟩ ↦ hEq ▸ ⟨fun i ↦ (hf i).2, fun i ↦ (hf i).1⟩,
    fun ⟨hH, ho⟩ ↦ ⟨fun i ↦ (H.shape i, H.pos i), fun i ↦ ⟨ho i, hH i⟩, by cases H; rfl⟩⟩

private lemma boxHaarIndexFinset_subset_haarFinset {d h : ℕ} {B : DyadicBox d}
    (hh : B.totalOrder ≤ h) : boxHaarIndexFinset B ⊆ haarFinset d 0 h := fun H hH ↦ by
  rw [mem_boxHaarIndexFinset_iff] at hH; rw [mem_haarFinset_iff]
  refine ⟨hH.1, Nat.zero_le _, ?_⟩
  rw [HaarIndex.totalOrder_def]
  exact (Finset.sum_le_sum fun i _ ↦ hH.2 i).trans (DyadicBox.totalOrder_def B ▸ hh)

private lemma haarCoeff_indicator_dyadicBox_eq_zero_of_notMem {d : ℕ} {B : DyadicBox d}
    {H : HaarIndex d} (hH : H.InUnitCube) (hnot : H ∉ boxHaarIndexFinset B) :
    haarCoeff (B.toSet.indicator 1) H = 0 := by
  rw [mem_boxHaarIndexFinset_iff] at hnot
  have hnot_ord : ¬ ∀ i, H.shape i ≤ B.order i := fun hall ↦ hnot ⟨hH, hall⟩
  push Not at hnot_ord; obtain ⟨i₀, hi₀⟩ := hnot_ord
  rw [haarCoeff_indicator_dyadicBox_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀)
    (haarCoeff1D_indicator_dyadicInterval1D_eq_zero_of_lt hi₀ (hH i₀))

/-- Exact finite Haar wavelet expansion of a dyadic box indicator in $[0, 1)^d$ over
$\mathcal{H}_0^h$ whenever $\mathrm{totalOrder}(B) \le h$. -/
theorem indicator_dyadicBox_eq_sum_haarFinset {d h : ℕ} {B : DyadicBox d}
    (hB : B.SubUnitCube) (hh : B.totalOrder ≤ h) (x : Fin d → ℝ) :
    B.toSet.indicator (1 : (Fin d → ℝ) → ℝ) x =
      ∑ H ∈ haarFinset d 0 h, haarCoeff (B.toSet.indicator 1) H * H.haarFun x := by
  have hbox : B.toSet.indicator (1 : (Fin d → ℝ) → ℝ) x =
      ∑ H ∈ boxHaarIndexFinset B, haarCoeff (B.toSet.indicator 1) H * H.haarFun x := by
    rw [indicator_dyadicBox_eq_prod B x]
    simp_rw [fun i : Fin d ↦ indicator_dyadicInterval1D_eq_sum (hB.pos_nonneg i) (hB.pos_lt i)
      le_rfl (x i)]
    rw [Finset.prod_univ_sum, boxHaarIndexFinset, Finset.sum_map]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    change ∏ i : Fin d, _ = haarCoeff (B.toSet.indicator 1) ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩ *
      (⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩ : HaarIndex d).haarFun x
    rw [Finset.prod_mul_distrib, haarCoeff_indicator_dyadicBox_eq_prod, HaarIndex.haarFun_def]
  rw [hbox, ← Finset.sum_subset (boxHaarIndexFinset_subset_haarFinset hh)]
  exact fun H hHh hnot ↦ by
    rw [haarCoeff_indicator_dyadicBox_eq_zero_of_notMem (mem_haarFinset_iff.mp hHh).1 hnot,
      zero_mul]

/-- The order-$0$ Haar coefficient of a dyadic box indicator in $[0, 1)^d$ equals its Lebesgue
volume. -/
theorem haarCoeff_indicator_dyadicBox_const {d : ℕ} {B : DyadicBox d} (hB : B.SubUnitCube) :
    haarCoeff (B.toSet.indicator 1) (constHaarIndex d) = volume.real B.toSet := by
  have hnorm : haarNormSq (constHaarIndex d) = 1 := by
    rw [haarNormSq_eq_volume_real_suppSet]
    have hsupp : (constHaarIndex d).suppSet = unitCube d := by
      ext x; simp [HaarIndex.mem_suppSet, constHaarIndex_haarFun_eq_indicator]
    rw [hsupp, volume_real_unitCube]
  rw [haarCoeff_def, hnorm, div_one, haarInner_def]
  have hcongr : Set.EqOn
      (fun x ↦ B.toSet.indicator (1 : (Fin d → ℝ) → ℝ) x * (constHaarIndex d).haarFun x)
      (B.toSet.indicator (1 : (Fin d → ℝ) → ℝ)) (unitCube d) := fun x hx ↦ by
    dsimp only; rw [constHaarIndex_haarFun_eq_indicator, Set.indicator_of_mem hx, Pi.one_apply,
      mul_one]
  rw [setIntegral_congr_fun (measurableSet_unitCube d) hcongr,
    setIntegral_indicator B.measurableSet_toSet,
    Set.inter_eq_right.mpr (B.toSet_subset_unitCube hB),
    show (1 : (Fin d → ℝ) → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
    setIntegral_const, smul_eq_mul, mul_one]

/-- Centered Haar wavelet expansion of a dyadic box indicator in $[0, 1)^d$ over the non-constant
slice $\mathcal{H}_1^h$ whenever $\mathrm{totalOrder}(B) \le h$. -/
theorem indicator_dyadicBox_sub_volume_eq_sum {d h : ℕ} {B : DyadicBox d}
    (hB : B.SubUnitCube) (hh : B.totalOrder ≤ h) (x : Fin d → ℝ) :
    B.toSet.indicator (1 : (Fin d → ℝ) → ℝ) x -
        volume.real B.toSet * (unitCube d).indicator (1 : (Fin d → ℝ) → ℝ) x =
      ∑ H ∈ haarFinset d 1 h, haarCoeff (B.toSet.indicator 1) H * H.haarFun x := by
  have hnot : constHaarIndex d ∉ haarFinset d 1 h := by
    rw [mem_haarFinset_iff]; rintro ⟨_, h1, _⟩; rw [constHaarIndex_totalOrder] at h1; omega
  rw [indicator_dyadicBox_eq_sum_haarFinset hB hh x, haarFinset_zero_eq_insert,
    Finset.sum_insert hnot, haarCoeff_indicator_dyadicBox_const hB,
    constHaarIndex_haarFun_eq_indicator, add_sub_cancel_left]

/-- The $\ell^1$-norm of the Haar coefficients of a dyadic box in $[0, 1)^d$ over $\mathcal{H}_0^h$
equals $1$ whenever $\mathrm{totalOrder}(B) \le h$. -/
theorem sum_abs_haarCoeff_indicator_dyadicBox_eq_one {d h : ℕ} {B : DyadicBox d}
    (hB : B.SubUnitCube) (hh : B.totalOrder ≤ h) :
    ∑ H ∈ haarFinset d 0 h, |haarCoeff (B.toSet.indicator 1) H| = 1 := by
  have hbox : ∑ H ∈ boxHaarIndexFinset B, |haarCoeff (B.toSet.indicator 1) H| = 1 := by
    rw [boxHaarIndexFinset, Finset.sum_map]
    have hcongr : ∀ f ∈ Fintype.piFinset (fun i : Fin d ↦ haar1DFinset (B.order i)),
        |haarCoeff (B.toSet.indicator 1) (boxHaarIndexEmb f)| =
          ∏ i : Fin d, |haarCoeff1D ((dyadicInterval1D (B.order i) (B.pos i)).indicator 1)
            (f i).1 (f i).2| := fun f _ ↦ by
      rw [haarCoeff_indicator_dyadicBox_eq_prod, Finset.abs_prod]; rfl
    rw [Finset.sum_congr rfl hcongr,
      ← Finset.prod_univ_sum (t := fun i : Fin d ↦ haar1DFinset (B.order i))
        (f := fun i p ↦
          |haarCoeff1D ((dyadicInterval1D (B.order i) (B.pos i)).indicator 1) p.1 p.2|)]
    exact Finset.prod_eq_one fun i _ ↦
      sum_abs_haarCoeff1D_indicator_dyadicInterval1D_eq_one (hB.pos_nonneg i) (hB.pos_lt i) le_rfl
  rw [← hbox, ← Finset.sum_subset (boxHaarIndexFinset_subset_haarFinset hh)]
  exact fun H hHh hnot ↦ by
    rw [haarCoeff_indicator_dyadicBox_eq_zero_of_notMem (mem_haarFinset_iff.mp hHh).1 hnot,
      abs_zero]

/-- The $\ell^1$-norm of the non-constant Haar coefficients of a dyadic box in $[0, 1)^d$ equals
$1 - |B|$. -/
theorem sum_abs_haarCoeff_indicator_dyadicBox_one_eq {d h : ℕ} {B : DyadicBox d}
    (hB : B.SubUnitCube) (hh : B.totalOrder ≤ h) :
    ∑ H ∈ haarFinset d 1 h, |haarCoeff (B.toSet.indicator 1) H| = 1 - volume.real B.toSet := by
  have hnot : constHaarIndex d ∉ haarFinset d 1 h := by
    rw [mem_haarFinset_iff]; rintro ⟨_, h1, _⟩; rw [constHaarIndex_totalOrder] at h1; omega
  have h0 := sum_abs_haarCoeff_indicator_dyadicBox_eq_one hB hh
  rw [haarFinset_zero_eq_insert, Finset.sum_insert hnot, haarCoeff_indicator_dyadicBox_const hB,
    abs_of_nonneg measureReal_nonneg] at h0
  linarith

/-- The $\ell^1$-norm of the non-constant Haar coefficients of a dyadic box in $[0, 1)^d$ is at
most $1$. -/
theorem sum_abs_haarCoeff_indicator_dyadicBox_one_le_one {d h : ℕ} {B : DyadicBox d}
    (hB : B.SubUnitCube) (hh : B.totalOrder ≤ h) :
    ∑ H ∈ haarFinset d 1 h, |haarCoeff (B.toSet.indicator 1) H| ≤ 1 := by
  rw [sum_abs_haarCoeff_indicator_dyadicBox_one_eq hB hh]
  linarith [measureReal_nonneg (μ := (volume : Measure (Fin d → ℝ))) (s := B.toSet)]

/-- Uniform pointwise coefficient bound $|\mathrm{haarCoeff}(\mathbf{1}_B, H)| \le 1$ for every
dyadic box $B \subseteq [0, 1)^d$ and every Haar index $H$. -/
theorem abs_haarCoeff_indicator_dyadicBox_le_one {d : ℕ} (B : DyadicBox d) (H : HaarIndex d) :
    |haarCoeff (B.toSet.indicator 1) H| ≤ 1 := by
  rw [haarCoeff_def]
  by_cases h0 : haarNormSq H = 0
  · rw [h0, div_zero, abs_zero]; exact zero_le_one
  · have hpos : 0 < haarNormSq H := by
      rw [haarNormSq_eq_volume_real_suppSet] at h0 ⊢
      exact lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos, haarInner_def, haarNormSq_eq_volume_real_suppSet]
    have hle : ∀ x ∈ unitCube d, |B.toSet.indicator (1 : (Fin d → ℝ) → ℝ) x * H.haarFun x| ≤
        H.suppSet.indicator (1 : (Fin d → ℝ) → ℝ) x := fun x hx ↦ by
      rw [abs_mul, H.abs_haarFun_eq_indicator_suppSet hx]
      have h1 : |B.toSet.indicator (1 : (Fin d → ℝ) → ℝ) x| ≤ 1 := by
        by_cases hxb : x ∈ B.toSet <;> simp [hxb]
      have h2 : 0 ≤ H.suppSet.indicator (1 : (Fin d → ℝ) → ℝ) x := by
        by_cases hxs : x ∈ H.suppSet <;> simp [hxs]
      exact (mul_le_mul_of_nonneg_right h1 h2).trans_eq (one_mul _)
    have hintL : IntegrableOn (fun x ↦ |B.toSet.indicator (1 : (Fin d → ℝ) → ℝ) x * H.haarFun x|)
        (unitCube d) volume := by
      refine IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
        (continuous_abs.measurable.comp
          ((measurable_const.indicator B.measurableSet_toSet).mul
            H.measurable_haarFun)).aestronglyMeasurable 1 ?_
      filter_upwards with x; rw [Real.norm_eq_abs, abs_abs, abs_mul]
      have h1 : |B.toSet.indicator (1 : (Fin d → ℝ) → ℝ) x| ≤ 1 := by
        by_cases hxb : x ∈ B.toSet <;> simp [hxb]
      exact (mul_le_mul h1 (H.abs_haarFun_le_one x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hintR : IntegrableOn (H.suppSet.indicator (1 : (Fin d → ℝ) → ℝ)) (unitCube d) volume := by
      refine IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
        (measurable_const.indicator H.measurableSet_suppSet).aestronglyMeasurable 1 ?_
      filter_upwards with x; by_cases hxs : x ∈ H.suppSet <;> simp [hxs]
    exact (abs_integral_le_integral_abs).trans <|
      (setIntegral_mono_on hintL hintR (measurableSet_unitCube d) hle).trans_eq <| by
        rw [setIntegral_indicator H.measurableSet_suppSet,
          Set.inter_eq_right.mpr H.suppSet_subset_unitCube,
          show (1 : (Fin d → ℝ) → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
          setIntegral_const, smul_eq_mul, mul_one]

/-! ### 3. Lattice Rectangles, Dyadic Decomposition, and Sharpness Counterexample -/

/-- A $d$-dimensional axis-aligned lattice rectangle on the grid $2^{-\ell}\mathbb{Z}^d$,
representing $\prod_{i=1}^d [\mathrm{lower}_i 2^{-\ell}, \mathrm{upper}_i 2^{-\ell})$. -/
@[ext] structure LatticeRect (d : ℕ) where
  /-- Dyadic grid resolution $\ell \in \mathbb{N}$ (spacing $2^{-\ell}$). -/
  gridOrder : ℕ
  /-- Lower lattice endpoints $a_i \in \mathbb{N}$. -/
  lower : Fin d → ℕ
  /-- Upper lattice endpoints $b_i \in \mathbb{N}$. -/
  upper : Fin d → ℕ
  deriving DecidableEq

namespace LatticeRect

variable {d : ℕ}

/-- Predicate asserting that `R` defines a well-ordered lattice rectangle inside $[0, 1)^d$. -/
@[expose] def SubUnitCube (R : LatticeRect d) : Prop :=
  ∀ i, R.lower i ≤ R.upper i ∧ R.upper i ≤ 2 ^ R.gridOrder

@[grind =] theorem subUnitCube_iff {R : LatticeRect d} :
    R.SubUnitCube ↔ ∀ i, R.lower i ≤ R.upper i ∧ R.upper i ≤ 2 ^ R.gridOrder := Iff.rfl

theorem SubUnitCube.lower_le_upper {R : LatticeRect d} (hR : R.SubUnitCube) (i : Fin d) :
    R.lower i ≤ R.upper i := (hR i).1

theorem SubUnitCube.upper_le_two_pow {R : LatticeRect d} (hR : R.SubUnitCube) (i : Fin d) :
    R.upper i ≤ 2 ^ R.gridOrder := (hR i).2

/-- The subset $\prod_i [a_i 2^{-\ell}, b_i 2^{-\ell}) \subset \mathbb{R}^d$ of `R`. -/
noncomputable def toSet (R : LatticeRect d) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i ↦
    Set.Ico ((R.lower i : ℝ) * (2 : ℝ) ^ (-(R.gridOrder : ℤ)))
      ((R.upper i : ℝ) * (2 : ℝ) ^ (-(R.gridOrder : ℤ)))

theorem toSet_def (R : LatticeRect d) :
    R.toSet = Set.pi Set.univ fun i ↦
      Set.Ico ((R.lower i : ℝ) * (2 : ℝ) ^ (-(R.gridOrder : ℤ)))
        ((R.upper i : ℝ) * (2 : ℝ) ^ (-(R.gridOrder : ℤ))) := by rfl

@[simp, grind =] theorem mem_toSet {R : LatticeRect d} {x : Fin d → ℝ} :
    x ∈ R.toSet ↔ ∀ i,
      (R.lower i : ℝ) * (2 : ℝ) ^ (-(R.gridOrder : ℤ)) ≤ x i ∧
        x i < (R.upper i : ℝ) * (2 : ℝ) ^ (-(R.gridOrder : ℤ)) := by
  simp [toSet]

@[measurability] theorem measurableSet_toSet (R : LatticeRect d) : MeasurableSet R.toSet :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- A lattice rectangle satisfying `R.SubUnitCube` is contained in `[0, 1)^d`. -/
theorem toSet_subset_unitCube {R : LatticeRect d} (hR : R.SubUnitCube) : R.toSet ⊆ unitCube d := by
  intro x hx; rw [mem_toSet] at hx; rw [mem_unitCube]; intro i
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(R.gridOrder : ℤ)) := zpow_pos two_pos _
  have hu : (R.upper i : ℝ) ≤ (2 : ℝ) ^ R.gridOrder := by exact_mod_cast hR.upper_le_two_pow i
  refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) hpos.le) (hx i).1, (hx i).2.trans_le ?_⟩
  exact (mul_le_mul_of_nonneg_right hu hpos.le).trans_eq <| by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]

/-- Lebesgue measure of a lattice rectangle `R`. -/
theorem volume_toSet (R : LatticeRect d) :
    volume R.toSet = ∏ i : Fin d, ENNReal.ofReal
      (((R.upper i : ℝ) - (R.lower i : ℝ)) * (2 : ℝ) ^ (-(R.gridOrder : ℤ))) := by
  rw [toSet, Real.volume_pi_Ico]; exact Finset.prod_congr rfl fun _ _ ↦ by congr 1; ring

/-- Real-valued Lebesgue volume of a lattice rectangle `R` satisfying `R.SubUnitCube`. -/
theorem volume_real_toSet {R : LatticeRect d} (hR : R.SubUnitCube) :
    volume.real R.toSet =
      ∏ i : Fin d, (((R.upper i : ℝ) - (R.lower i : ℝ)) * (2 : ℝ) ^ (-(R.gridOrder : ℤ))) := by
  have hnn : ∀ i : Fin d,
      0 ≤ ((R.upper i : ℝ) - (R.lower i : ℝ)) * (2 : ℝ) ^ (-(R.gridOrder : ℤ)) := fun i ↦
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hR.lower_le_upper i)) (zpow_nonneg zero_le_two _)
  rw [measureReal_def, volume_toSet, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hnn i),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ hnn i)]

/-- In positive dimension, `LatticeRect d` is nontrivial. -/
instance instNontrivial [NeZero d] : Nontrivial (LatticeRect d) :=
  ⟨⟨⟨0, 0, 0⟩, ⟨0, 0, fun _ ↦ 1⟩, fun h ↦ by
    have := congrArg (fun R : LatticeRect d ↦ R.upper ⟨0, NeZero.pos d⟩) h; norm_num at this⟩⟩

/-- Positive witness for `LatticeRect.SubUnitCube`. -/
theorem exists_subUnitCube (d : ℕ) : ∃ R : LatticeRect d, R.SubUnitCube :=
  ⟨⟨0, 0, fun _ ↦ 1⟩, fun _ ↦ ⟨Nat.zero_le 1, by simp⟩⟩

/-- Negative witness: in positive dimension, not every `LatticeRect d` satisfies `SubUnitCube`. -/
theorem exists_not_subUnitCube [NeZero d] : ∃ R : LatticeRect d, ¬ R.SubUnitCube :=
  ⟨⟨0, fun _ ↦ 1, 0⟩, fun h ↦ by have := h.lower_le_upper ⟨0, NeZero.pos d⟩; simp at this⟩

end LatticeRect

/-- Finite set of all `SubUnitCube` lattice rectangles of grid order $\ell$ in $[0, 1)^d$. -/
def latticeRectFinset (d ℓ : ℕ) : Finset (LatticeRect d) :=
  let ep := Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ ℓ + 1)
  ((ep ×ˢ ep).filter fun p ↦ ∀ i, p.1 i ≤ p.2 i).map
    ⟨fun p ↦ ⟨ℓ, p.1, p.2⟩, fun p q h ↦ by
      cases p; cases q
      exact Prod.ext (congrArg LatticeRect.lower h) (congrArg LatticeRect.upper h)⟩

@[simp, grind =] theorem mem_latticeRectFinset_iff {d ℓ : ℕ} {R : LatticeRect d} :
    R ∈ latticeRectFinset d ℓ ↔ R.gridOrder = ℓ ∧ R.SubUnitCube := by
  simp only [latticeRectFinset, Finset.mem_map, Finset.mem_filter,
    Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range, LatticeRect.subUnitCube_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨_, hb⟩, hab⟩, rfl⟩; exact ⟨rfl, fun i ↦ ⟨hab i, Nat.lt_succ_iff.mp (hb i)⟩⟩
  · rintro ⟨hℓ, hsub⟩
    refine ⟨(R.lower, R.upper), ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ (hsub i).1⟩, ?_⟩
    · change R.lower i < 2 ^ ℓ + 1
      have h1 := (hsub i).1; have h2 := (hsub i).2; rw [hℓ] at h2; omega
    · change R.upper i < 2 ^ ℓ + 1; have h2 := (hsub i).2; rw [hℓ] at h2; omega
    · cases R; simp only at hℓ; subst hℓ; rfl

/-- Cardinality upper bound: there are at most $(2^\ell + 1)^{2d}$ valid lattice rectangles of
grid order $\ell$ in $[0, 1)^d$. -/
theorem card_latticeRectFinset_le (d ℓ : ℕ) :
    (latticeRectFinset d ℓ).card ≤ (2 ^ ℓ + 1) ^ (2 * d) := by
  rw [latticeRectFinset, Finset.card_map]
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Finset.card_product, Fintype.card_piFinset]
  simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_add, two_mul]

/-- Finite set of all nonempty (`lower i < upper i`) `SubUnitCube` lattice rectangles of grid
order $\ell$ in $[0, 1)^d$. -/
def strictLatticeRectFinset (d ℓ : ℕ) : Finset (LatticeRect d) :=
  let lo := Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ ℓ)
  let hi := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 (2 ^ ℓ)
  ((lo ×ˢ hi).filter fun p ↦ ∀ i, p.1 i < p.2 i).map
    ⟨fun p ↦ ⟨ℓ, p.1, p.2⟩, fun p q h ↦ by
      cases p; cases q
      exact Prod.ext (congrArg LatticeRect.lower h) (congrArg LatticeRect.upper h)⟩

@[grind =] theorem mem_strictLatticeRectFinset_iff {d ℓ : ℕ} {R : LatticeRect d} :
    R ∈ strictLatticeRectFinset d ℓ ↔
      R.gridOrder = ℓ ∧ R.SubUnitCube ∧ ∀ i, R.lower i < R.upper i := by
  simp only [strictLatticeRectFinset, Finset.mem_map, Finset.mem_filter,
    Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_Icc,
    LatticeRect.subUnitCube_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨_, hb⟩, hab⟩, rfl⟩; exact ⟨rfl, fun i ↦ ⟨(hab i).le, (hb i).2⟩, hab⟩
  · rintro ⟨hℓ, hsub, hlt⟩
    refine ⟨(R.lower, R.upper), ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, hlt⟩, ?_⟩
    · change R.lower i < 2 ^ ℓ; have h2 := (hsub i).2; have h1 := hlt i; rw [hℓ] at h2; omega
    · change 1 ≤ R.upper i ∧ R.upper i ≤ 2 ^ ℓ
      have h2 := (hsub i).2; have h1 := hlt i; rw [hℓ] at h2; omega
    · cases R; simp only at hℓ; subst hℓ; rfl

/-- Sharp cardinality bound for nonempty lattice rectangles of grid order $\ell$:
$|\mathrm{strictLatticeRectFinset}(d, \ell)| \le 2^{2 d \ell}$. -/
theorem card_strictLatticeRectFinset_le (d ℓ : ℕ) :
    (strictLatticeRectFinset d ℓ).card ≤ 2 ^ (2 * d * ℓ) := by
  rw [strictLatticeRectFinset, Finset.card_map]
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  simp only [Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← pow_add, ← pow_mul]; congr 1; ring

private lemma exists_dyadicDecomp1D_step {k a b : ℕ} (hk1 : 1 ≤ k) (hlt : a < b)
    (hb : b ≤ 2 ^ (k + 1)) (hcross : a + a % 2 ≤ b - b % 2)
    (ih : ∀ a' b' : ℕ, a' ≤ b' → b' ≤ 2 ^ k →
      ∃ S : Finset (ℕ × ℕ), S.card ≤ max 1 (2 * k) ∧
        (∀ p ∈ S, p.1 ≤ k ∧ p.2 < 2 ^ p.1) ∧
        (S : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ dyadicInterval1D (p.1 : ℤ) (p.2 : ℤ)) ∧
        (⋃ p ∈ S, dyadicInterval1D (p.1 : ℤ) (p.2 : ℤ)) =
          Set.Ico ((a' : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) ((b' : ℝ) * (2 : ℝ) ^ (-(k : ℤ)))) :
    ∃ S : Finset (ℕ × ℕ), S.card ≤ max 1 (2 * (k + 1)) ∧
      (∀ p ∈ S, p.1 ≤ k + 1 ∧ p.2 < 2 ^ p.1) ∧
      (S : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ dyadicInterval1D (p.1 : ℤ) (p.2 : ℤ)) ∧
      (⋃ p ∈ S, dyadicInterval1D (p.1 : ℤ) (p.2 : ℤ)) =
        Set.Ico ((a : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
          ((b : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) := by
  let a' : ℕ := a + a % 2; let b' : ℕ := b - b % 2
  let s : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
  have hs_pos : (0 : ℝ) < s := zpow_pos two_pos _
  have h2s : (2 : ℝ) * s = (2 : ℝ) ^ (-(k : ℤ)) := by
    change (2 : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(k : ℤ))
    rw [Nat.cast_add, Nat.cast_one, show -((k : ℤ) + 1) = -(k : ℤ) - 1 by ring,
      zpow_sub₀ two_ne_zero, zpow_one]; ring
  have hqb : b' / 2 ≤ 2 ^ k := by rw [pow_succ'] at hb; omega
  obtain ⟨Sm, hSm_card, hSm_bd, hSm_disj, hSm_union⟩ := ih (a' / 2) (b' / 2) (by omega) hqb
  let Sl : Finset (ℕ × ℕ) := if a % 2 = 1 then {(k + 1, a)} else ∅
  let Sr : Finset (ℕ × ℕ) := if b % 2 = 1 then {(k + 1, b - 1)} else ∅
  have hSl_u : (⋃ p ∈ Sl, dyadicInterval1D (p.1 : ℤ) (p.2 : ℤ)) =
      Set.Ico ((a : ℝ) * s) ((a' : ℝ) * s) := by
    rcases Nat.mod_two_eq_zero_or_one a with hm | hm
    · simp [Sl, hm, (by omega : a' = a)]
    · have ha' : (a' : ℝ) = (a : ℝ) + 1 := by exact_mod_cast (by omega : a' = a + 1)
      simp only [Sl, hm, ↓reduceIte, Finset.mem_singleton, Set.iUnion_iUnion_eq_left,
        dyadicInterval1D_def, ha', s]; rfl
  have hSr_u : (⋃ p ∈ Sr, dyadicInterval1D (p.1 : ℤ) (p.2 : ℤ)) =
      Set.Ico ((b' : ℝ) * s) ((b : ℝ) * s) := by
    rcases Nat.mod_two_eq_zero_or_one b with hm | hm
    · simp [Sr, hm, (by omega : b' = b)]
    · have hb' : (b' : ℝ) = ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : b' = b - 1)
      have hb1 : (b : ℝ) = ((b - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : b = (b - 1) + 1)
      simp only [Sr, hm, ↓reduceIte, Finset.mem_singleton, Set.iUnion_iUnion_eq_left,
        dyadicInterval1D_def, hb', hb1, s]; rfl
  have hSm_u : (⋃ p ∈ Sm, dyadicInterval1D (p.1 : ℤ) (p.2 : ℤ)) =
      Set.Ico ((a' : ℝ) * s) ((b' : ℝ) * s) := by
    rw [hSm_union, ← h2s, ← mul_assoc, ← mul_assoc]
    have ha' : ((a' / 2 : ℕ) : ℝ) * 2 = (a' : ℝ) := by exact_mod_cast (by omega : (a' / 2) * 2 = a')
    have hb' : ((b' / 2 : ℕ) : ℝ) * 2 = (b' : ℝ) := by exact_mod_cast (by omega : (b' / 2) * 2 = b')
    rw [ha', hb']
  let S : Finset (ℕ × ℕ) := Sl ∪ (Sm ∪ Sr)
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · have hSl_c : Sl.card ≤ 1 := by by_cases h : a % 2 = 1 <;> simp [Sl, h]
    have hSr_c : Sr.card ≤ 1 := by by_cases h : b % 2 = 1 <;> simp [Sr, h]
    have hcard : S.card ≤ Sl.card + (Sm.card + Sr.card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    have h1 : max 1 (2 * k) = 2 * k := max_eq_right (by omega)
    have h2 : max 1 (2 * (k + 1)) = 2 * (k + 1) := max_eq_right (by omega)
    omega
  · intro p hp; simp only [S, Finset.mem_union] at hp
    rcases hp with hp | hp | hp
    · by_cases hm : a % 2 = 1
      · simp only [Sl, hm, ↓reduceIte, Finset.mem_singleton] at hp; subst hp
        exact ⟨le_rfl, by change a < 2 ^ (k + 1); omega⟩
      · simp [Sl, hm] at hp
    · exact ⟨Nat.le_succ_of_le (hSm_bd p hp).1, (hSm_bd p hp).2⟩
    · by_cases hm : b % 2 = 1
      · simp only [Sr, hm, ↓reduceIte, Finset.mem_singleton] at hp; subst hp
        exact ⟨le_rfl, by change b - 1 < 2 ^ (k + 1); omega⟩
      · simp [Sr, hm] at hp
  · let fam : ℕ × ℕ → Set ℝ := fun q ↦ dyadicInterval1D (q.1 : ℤ) (q.2 : ℤ)
    have hSubL : ∀ p ∈ Sl, fam p ⊆ Set.Ico ((a : ℝ) * s) ((a' : ℝ) * s) :=
      fun _ hp ↦ hSl_u ▸ Set.subset_biUnion_of_mem (u := fam) hp
    have hSubM : ∀ p ∈ Sm, fam p ⊆ Set.Ico ((a' : ℝ) * s) ((b' : ℝ) * s) :=
      fun _ hp ↦ hSm_u ▸ Set.subset_biUnion_of_mem (u := fam) hp
    have hSubR : ∀ p ∈ Sr, fam p ⊆ Set.Ico ((b' : ℝ) * s) ((b : ℝ) * s) :=
      fun _ hp ↦ hSr_u ▸ Set.subset_biUnion_of_mem (u := fam) hp
    have hDLM : Disjoint (Set.Ico ((a : ℝ) * s) ((a' : ℝ) * s))
        (Set.Ico ((a' : ℝ) * s) ((b' : ℝ) * s)) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
    have hDMR : Disjoint (Set.Ico ((a' : ℝ) * s) ((b' : ℝ) * s))
        (Set.Ico ((b' : ℝ) * s) ((b : ℝ) * s)) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
    have hDLR : Disjoint (Set.Ico ((a : ℝ) * s) ((a' : ℝ) * s))
        (Set.Ico ((b' : ℝ) * s) ((b : ℝ) * s)) := Set.disjoint_left.2 fun _ h1 h2 ↦ by
      have : (a' : ℝ) * s ≤ (b' : ℝ) * s :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcross) hs_pos.le
      linarith [h1.2, h2.1]
    intro p hp q hq hne; simp only [Finset.mem_coe, S, Finset.mem_union] at hp hq
    rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq
    · by_cases hm : a % 2 = 1
      · simp only [Sl, hm, ↓reduceIte, Finset.mem_singleton] at hp hq
        exact (hne (hp.trans hq.symm)).elim
      · simp [Sl, hm] at hp
    · exact hDLM.mono (hSubL p hp) (hSubM q hq)
    · exact hDLR.mono (hSubL p hp) (hSubR q hq)
    · exact hDLM.symm.mono (hSubM p hp) (hSubL q hq)
    · exact hSm_disj hp hq hne
    · exact hDMR.mono (hSubM p hp) (hSubR q hq)
    · exact hDLR.symm.mono (hSubR p hp) (hSubL q hq)
    · exact hDMR.symm.mono (hSubR p hp) (hSubM q hq)
    · by_cases hm : b % 2 = 1
      · simp only [Sr, hm, ↓reduceIte, Finset.mem_singleton] at hp hq
        exact (hne (hp.trans hq.symm)).elim
      · simp [Sr, hm] at hp
  · simp only [S, Finset.set_biUnion_union, hSl_u, hSm_u, hSr_u]
    have ha_a' : (a : ℝ) * s ≤ (a' : ℝ) * s :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : a ≤ a')) hs_pos.le
    have ha'_b' : (a' : ℝ) * s ≤ (b' : ℝ) * s :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcross) hs_pos.le
    have hb'_b : (b' : ℝ) * s ≤ (b : ℝ) * s :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : b' ≤ b)) hs_pos.le
    rw [Set.Ico_union_Ico_eq_Ico ha'_b' hb'_b, Set.Ico_union_Ico_eq_Ico ha_a' (ha'_b'.trans hb'_b)]

/-- One-dimensional dyadic decomposition valid for every grid order $\ell \ge 0$: for any
$0 \le a \le b \le 2^\ell$, $[a 2^{-\ell}, b 2^{-\ell})$ is a pairwise disjoint union of at most
$\max(1, 2\ell)$ dyadic intervals of order $\le \ell$ inside $[0, 1)$. -/
theorem exists_dyadicDecomp1D_of_le (ℓ a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 ^ ℓ) :
    ∃ S : Finset (ℕ × ℕ), S.card ≤ max 1 (2 * ℓ) ∧
      (∀ p ∈ S, p.1 ≤ ℓ ∧ p.2 < 2 ^ p.1) ∧
      (S : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ dyadicInterval1D (p.1 : ℤ) (p.2 : ℤ)) ∧
      (⋃ p ∈ S, dyadicInterval1D (p.1 : ℤ) (p.2 : ℤ)) =
        Set.Ico ((a : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))) ((b : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))) := by
  induction ℓ generalizing a b with
  | zero =>
    have hb1 : b ≤ 1 := by simpa using hb
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨∅, by simp, by simp, by simp, by simp⟩
    · obtain rfl : a = 0 := by omega
      obtain rfl : b = 1 := by omega
      exact ⟨{(0, 0)}, by simp, by simp, by simp, by ext x; simp [mem_dyadicInterval1D]⟩
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨∅, by simp, by simp, by simp, by simp⟩
    · by_cases hk0 : k = 0
      · subst hk0; have hb2 : b ≤ 2 := by simpa using hb
        by_cases hfull : a = 0 ∧ b = 2
        · rcases hfull with ⟨rfl, rfl⟩
          exact ⟨{(0, 0)}, by simp, by simp, by simp, by ext x; simp [mem_dyadicInterval1D]⟩
        · obtain rfl : b = a + 1 := by omega
          refine ⟨{(1, a)}, by simp, fun p hp ↦ ?_, by simp, by
            ext x; simp [mem_dyadicInterval1D]⟩
          rw [Finset.mem_singleton] at hp; subst hp; exact ⟨le_rfl, by change a < 2 ^ 1; omega⟩
      · by_cases hcross : a + a % 2 ≤ b - b % 2
        · exact exists_dyadicDecomp1D_step (Nat.pos_of_ne_zero hk0) hlt hb hcross ih
        · obtain rfl : b = a + 1 := by omega
          refine ⟨{(k + 1, a)}, by simp, fun p hp ↦ ?_, by simp, by
            ext x; simp [mem_dyadicInterval1D]⟩
          rw [Finset.mem_singleton] at hp; subst hp
          exact ⟨le_rfl, by change a < 2 ^ (k + 1); omega⟩

/-- One-dimensional dyadic decomposition: for any $\ell \ge 1$ and $0 \le a \le b \le 2^\ell$,
the lattice interval $[a 2^{-\ell}, b 2^{-\ell})$ is a pairwise disjoint union of at most $2\ell$
dyadic intervals of order $\le \ell$ inside $[0, 1)$. -/
theorem exists_dyadicDecomp1D {ℓ a b : ℕ} (hℓ : 1 ≤ ℓ) (hab : a ≤ b) (hb : b ≤ 2 ^ ℓ) :
    ∃ S : Finset (ℕ × ℕ), S.card ≤ 2 * ℓ ∧
      (∀ p ∈ S, p.1 ≤ ℓ ∧ p.2 < 2 ^ p.1) ∧
      (S : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ dyadicInterval1D (p.1 : ℤ) (p.2 : ℤ)) ∧
      (⋃ p ∈ S, dyadicInterval1D (p.1 : ℤ) (p.2 : ℤ)) =
        Set.Ico ((a : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))) ((b : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))) := by
  obtain ⟨S, hcard, hbd, hdisj, hunion⟩ := exists_dyadicDecomp1D_of_le ℓ a b hab hb
  exact ⟨S, (max_eq_right (by omega : 1 ≤ 2 * ℓ)) ▸ hcard, hbd, hdisj, hunion⟩

/-- Multidimensional dyadic decomposition of a lattice rectangle: for $\ell \ge 1$ and a
`SubUnitCube` lattice rectangle `R` of grid order $\ell$, `R.toSet` is the pairwise disjoint union
of at most $(2\ell)^d$ `SubUnitCube` dyadic boxes, each with coordinate orders $\le \ell$ and
total order $\le d\ell$. -/
theorem exists_dyadicBox_decomp {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R : LatticeRect d}
    (hR : R.SubUnitCube) (hord : R.gridOrder = ℓ) :
    ∃ S : Finset (DyadicBox d), S.card ≤ (2 * ℓ) ^ d ∧
      (∀ B ∈ S, B.SubUnitCube ∧ (∀ i, B.order i ≤ ℓ) ∧ B.totalOrder ≤ d * ℓ) ∧
      (S : Set (DyadicBox d)).PairwiseDisjoint DyadicBox.toSet ∧
      R.toSet = ⋃ B ∈ S, B.toSet := by
  have h1d : ∀ i : Fin d, ∃ Si : Finset (ℕ × ℕ), Si.card ≤ 2 * ℓ ∧
      (∀ p ∈ Si, p.1 ≤ ℓ ∧ p.2 < 2 ^ p.1) ∧
      (Si : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ dyadicInterval1D (p.1 : ℤ) (p.2 : ℤ)) ∧
      (⋃ p ∈ Si, dyadicInterval1D (p.1 : ℤ) (p.2 : ℤ)) =
        Set.Ico ((R.lower i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)))
          ((R.upper i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))) := fun i ↦
    exists_dyadicDecomp1D hℓ (hR.lower_le_upper i) (hord ▸ hR.upper_le_two_pow i)
  choose Si hSi_card hSi_bd hSi_disj hSi_union using h1d
  let boxEmb : (Fin d → ℕ × ℕ) ↪ DyadicBox d :=
    ⟨fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ ((f i).2 : ℤ)⟩, fun f g h ↦ funext fun i ↦
      Prod.ext (congrFun (congrArg DyadicBox.order h) i)
        (Int.ofNat.inj (congrFun (congrArg DyadicBox.pos h) i))⟩
  refine ⟨(Fintype.piFinset Si).map boxEmb, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_map, Fintype.card_piFinset]
    exact (Finset.prod_le_prod fun i _ ↦ hSi_card i).trans_eq (by simp)
  · intro B hB; rw [Finset.mem_map] at hB; rcases hB with ⟨f, hf, rfl⟩
    rw [Fintype.mem_piFinset] at hf
    have hcoord : ∀ i, (boxEmb f).order i ≤ ℓ := fun i ↦ (hSi_bd i (f i) (hf i)).1
    refine ⟨fun i ↦ ⟨Int.natCast_nonneg _, by
      change ((f i).2 : ℤ) < (2 : ℤ) ^ (f i).1; exact_mod_cast (hSi_bd i (f i) (hf i)).2⟩,
      hcoord, ?_⟩
    rw [DyadicBox.totalOrder_def]
    exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by simp)
  · intro B₁ hB₁ B₂ hB₂ hne; rw [Finset.mem_coe, Finset.mem_map] at hB₁ hB₂
    rcases hB₁ with ⟨f₁, hf₁, rfl⟩; rcases hB₂ with ⟨f₂, hf₂, rfl⟩
    have ⟨i₀, hi₀⟩ : ∃ i, f₁ i ≠ f₂ i := by
      by_contra hall; push Not at hall; exact hne (congrArg boxEmb (funext hall))
    rw [Fintype.mem_piFinset] at hf₁ hf₂
    exact Set.disjoint_left.2 fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp (hSi_disj i₀ (hf₁ i₀) (hf₂ i₀) hi₀)
        (DyadicBox.mem_toSet.mp hx₁ i₀) (DyadicBox.mem_toSet.mp hx₂ i₀)
  · ext x; rw [LatticeRect.mem_toSet, hord, Set.mem_iUnion₂]
    constructor
    · intro hx
      have hex : ∀ i : Fin d, ∃ p ∈ Si i, x i ∈ dyadicInterval1D (p.1 : ℤ) (p.2 : ℤ) := fun i ↦ by
        have hxi : x i ∈ Set.Ico ((R.lower i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)))
            ((R.upper i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))) := hx i
        rw [← hSi_union i, Set.mem_iUnion₂] at hxi
        rcases hxi with ⟨p, hp, hxp⟩; exact ⟨p, hp, hxp⟩
      choose f hf_mem hf_x using hex
      exact ⟨boxEmb f, Finset.mem_map.mpr ⟨f, Fintype.mem_piFinset.mpr hf_mem, rfl⟩,
        DyadicBox.mem_toSet.mpr hf_x⟩
    · rintro ⟨B, hB, hxB⟩; rw [Finset.mem_map] at hB; rcases hB with ⟨f, hf, rfl⟩
      rw [Fintype.mem_piFinset] at hf; intro i
      change x i ∈ Set.Ico ((R.lower i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)))
        ((R.upper i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)))
      rw [← hSi_union i]; exact Set.mem_biUnion (hf i) (DyadicBox.mem_toSet.mp hxB i)

/-- The corner lattice rectangle $[0, 2^{-\ell})^d$ of grid order $\ell$ in $[0, 1)^d$. -/
def smallCornerLatticeRect (d ℓ : ℕ) : LatticeRect d := ⟨ℓ, 0, fun _ ↦ 1⟩

@[simp, grind =] theorem smallCornerLatticeRect_gridOrder (d ℓ : ℕ) :
    (smallCornerLatticeRect d ℓ).gridOrder = ℓ := by rfl

@[simp, grind =] theorem smallCornerLatticeRect_lower (d ℓ : ℕ) :
    (smallCornerLatticeRect d ℓ).lower = 0 := by rfl

@[simp, grind =] theorem smallCornerLatticeRect_upper (d ℓ : ℕ) :
    (smallCornerLatticeRect d ℓ).upper = fun _ ↦ 1 := by rfl

/-- The corner lattice rectangle $[0, 2^{-\ell})^d$ satisfies `SubUnitCube`. -/
theorem subUnitCube_smallCornerLatticeRect (d ℓ : ℕ) :
    (smallCornerLatticeRect d ℓ).SubUnitCube :=
  fun _ ↦ ⟨Nat.zero_le 1, Nat.one_le_two_pow⟩

/-- Sharpness counterexample in dimension $d \ge 2$: for $2 \le d$ and $1 \le \ell$, no
`SubUnitCube` dyadic box $B$ with total order $\le \ell$ can be contained in the corner lattice
rectangle $[0, 2^{-\ell})^d$ (since $|B| \ge 2^{-\ell} > 2^{-d\ell} = |[0, 2^{-\ell})^d|$). -/
theorem not_exists_dyadicBox_subset_smallCube_of_totalOrder_le {d ℓ : ℕ} (hd : 2 ≤ d)
    (hℓ : 1 ≤ ℓ) :
    ¬ ∃ B : DyadicBox d, B.SubUnitCube ∧ B.totalOrder ≤ ℓ ∧
        B.toSet ⊆ (smallCornerLatticeRect d ℓ).toSet := by
  rintro ⟨B, _, hord, hsub⟩
  have hfin : volume (smallCornerLatticeRect d ℓ).toSet ≠ ⊤ :=
    ((measure_mono ((smallCornerLatticeRect d ℓ).toSet_subset_unitCube
      (subUnitCube_smallCornerLatticeRect d ℓ))).trans_lt
      (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
  have hmono : volume.real B.toSet ≤ volume.real (smallCornerLatticeRect d ℓ).toSet :=
    measureReal_mono hsub hfin
  rw [B.volume_real_toSet, (smallCornerLatticeRect d ℓ).volume_real_toSet
    (subUnitCube_smallCornerLatticeRect d ℓ), smallCornerLatticeRect_gridOrder,
    smallCornerLatticeRect_lower, smallCornerLatticeRect_upper] at hmono
  dsimp only [Pi.zero_apply] at hmono
  have hvol_small :
      ∏ _i : Fin d, (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(ℓ : ℤ)) =
        (2 : ℝ) ^ (-((d * ℓ : ℕ) : ℤ)) := by
    simp only [Nat.cast_one, Nat.cast_zero, sub_zero, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← zpow_natCast, ← zpow_mul, Nat.cast_mul]; congr 1; ring
  rw [hvol_small] at hmono
  have hlt_exp : -((d * ℓ : ℕ) : ℤ) < -(B.totalOrder : ℤ) := by
    have : B.totalOrder < d * ℓ := by nlinarith
    omega
  exact not_lt.mpr hmono (zpow_lt_zpow_right₀ one_lt_two hlt_exp)

/-- Haar wavelet expansion of a centered lattice rectangle indicator: for any `SubUnitCube` lattice
rectangle $R$ of grid order $\ell \ge 1$ and $d\ell \le h$, there exist coefficients
$c : \mathrm{HaarIndex}\, d \to \mathbb{R}$ with $\sum_{H \in \mathcal{H}_1^h} |c_H| \le (2\ell)^d$
representing $\mathbf{1}_R - |R|\mathbf{1}_{[0, 1)^d}$ over $\mathcal{H}_1^h$. -/
theorem exists_haar_expansion_latticeRect {d ℓ h : ℕ} (hℓ : 1 ≤ ℓ) {R : LatticeRect d}
    (hR : R.SubUnitCube) (hord : R.gridOrder = ℓ) (hh : d * ℓ ≤ h) :
    ∃ c : HaarIndex d → ℝ,
      (∑ H ∈ haarFinset d 1 h, |c H| ≤ (2 * (ℓ : ℝ)) ^ d) ∧
      (∀ x, R.toSet.indicator (1 : (Fin d → ℝ) → ℝ) x -
          volume.real R.toSet * (unitCube d).indicator (1 : (Fin d → ℝ) → ℝ) x =
        ∑ H ∈ haarFinset d 1 h, c H * H.haarFun x) := by
  classical
  obtain ⟨S, hcard, hbd, hdisj, hunion⟩ := exists_dyadicBox_decomp hℓ hR hord
  let c : HaarIndex d → ℝ := fun H ↦ ∑ B ∈ S, haarCoeff (B.toSet.indicator 1) H
  refine ⟨c, ?_, fun x ↦ ?_⟩
  · calc ∑ H ∈ haarFinset d 1 h, |c H|
        ≤ ∑ H ∈ haarFinset d 1 h, ∑ B ∈ S, |haarCoeff (B.toSet.indicator 1) H| :=
          Finset.sum_le_sum fun H _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ B ∈ S, ∑ H ∈ haarFinset d 1 h, |haarCoeff (B.toSet.indicator 1) H| := Finset.sum_comm
      _ ≤ ∑ _B ∈ S, (1 : ℝ) := Finset.sum_le_sum fun B hB ↦
          sum_abs_haarCoeff_indicator_dyadicBox_one_le_one (hbd B hB).1 ((hbd B hB).2.2.trans hh)
      _ = (S.card : ℝ) := by simp
      _ ≤ (2 * (ℓ : ℝ)) ^ d := by exact_mod_cast hcard
  · have hind : R.toSet.indicator (1 : (Fin d → ℝ) → ℝ) x =
        ∑ B ∈ S, B.toSet.indicator (1 : (Fin d → ℝ) → ℝ) x := by
      by_cases hx : x ∈ R.toSet
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        rw [hunion, Set.mem_iUnion₂] at hx; obtain ⟨B₀, hB₀, hx₀⟩ := hx
        symm; rw [Finset.sum_eq_single B₀]
        · rw [Set.indicator_of_mem hx₀, Pi.one_apply]
        · intro B hB hne
          rw [Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hB₀ hB hne.symm) hx₀)]
        · exact fun hnot ↦ (hnot hB₀).elim
      · rw [Set.indicator_of_notMem hx]; symm
        exact Finset.sum_eq_zero fun B hB ↦
          Set.indicator_of_notMem (fun hxB ↦ hx (hunion ▸ Set.mem_biUnion hB hxB)) _
    have hvol : volume.real R.toSet = ∑ B ∈ S, volume.real B.toSet := by
      rw [hunion, measureReal_biUnion_finset hdisj (fun B _ ↦ B.measurableSet_toSet)
        (fun B _ ↦ by rw [B.volume_toSet]; exact ENNReal.ofReal_ne_top)]
    rw [hind, hvol, Finset.sum_mul, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun B hB ↦
        indicator_dyadicBox_sub_volume_eq_sum (hbd B hB).1 ((hbd B hB).2.2.trans hh) x,
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul]

/-! ### 4. Inner and Outer Lattice Rectangle Approximation -/

/-- The contracted inner lattice rectangle $R^- = \prod_i [\min(\lceil 2^\ell a_i \rceil,
\lfloor 2^\ell b_i \rfloor) 2^{-\ell}, \lfloor 2^\ell b_i \rfloor 2^{-\ell})$ of grid order
$\ell$. -/
noncomputable def innerLatticeRect {d : ℕ} (ℓ : ℕ) (lower upper : Fin d → ℝ) : LatticeRect d where
  gridOrder := ℓ
  lower := fun i ↦ min ⌈(2 : ℝ) ^ ℓ * lower i⌉₊ ⌊(2 : ℝ) ^ ℓ * upper i⌋₊
  upper := fun i ↦ ⌊(2 : ℝ) ^ ℓ * upper i⌋₊

/-- The expanded outer lattice rectangle $R^+ = \prod_i [\lfloor 2^\ell a_i \rfloor 2^{-\ell},
\lceil 2^\ell b_i \rceil 2^{-\ell})$ of grid order $\ell$. -/
noncomputable def outerLatticeRect {d : ℕ} (ℓ : ℕ) (lower upper : Fin d → ℝ) : LatticeRect d where
  gridOrder := ℓ
  lower := fun i ↦ ⌊(2 : ℝ) ^ ℓ * lower i⌋₊
  upper := fun i ↦ ⌈(2 : ℝ) ^ ℓ * upper i⌉₊

@[simp, grind =] theorem innerLatticeRect_gridOrder {d : ℕ} (ℓ : ℕ) (lower upper : Fin d → ℝ) :
    (innerLatticeRect ℓ lower upper).gridOrder = ℓ := by rfl

@[simp, grind =] theorem innerLatticeRect_lower {d : ℕ} (ℓ : ℕ) (lower upper : Fin d → ℝ)
    (i : Fin d) :
    (innerLatticeRect ℓ lower upper).lower i =
      min ⌈(2 : ℝ) ^ ℓ * lower i⌉₊ ⌊(2 : ℝ) ^ ℓ * upper i⌋₊ := by rfl

@[simp, grind =] theorem innerLatticeRect_upper {d : ℕ} (ℓ : ℕ) (lower upper : Fin d → ℝ)
    (i : Fin d) :
    (innerLatticeRect ℓ lower upper).upper i = ⌊(2 : ℝ) ^ ℓ * upper i⌋₊ := by rfl

@[simp, grind =] theorem outerLatticeRect_gridOrder {d : ℕ} (ℓ : ℕ) (lower upper : Fin d → ℝ) :
    (outerLatticeRect ℓ lower upper).gridOrder = ℓ := by rfl

@[simp, grind =] theorem outerLatticeRect_lower {d : ℕ} (ℓ : ℕ) (lower upper : Fin d → ℝ)
    (i : Fin d) :
    (outerLatticeRect ℓ lower upper).lower i = ⌊(2 : ℝ) ^ ℓ * lower i⌋₊ := by rfl

@[simp, grind =] theorem outerLatticeRect_upper {d : ℕ} (ℓ : ℕ) (lower upper : Fin d → ℝ)
    (i : Fin d) :
    (outerLatticeRect ℓ lower upper).upper i = ⌈(2 : ℝ) ^ ℓ * upper i⌉₊ := by rfl

/-- The inner lattice rectangle `innerLatticeRect ℓ lower upper` satisfies `SubUnitCube` whenever
`∀ i, upper i ≤ 1`. -/
theorem innerLatticeRect_subUnitCube {d : ℕ} (ℓ : ℕ) (lower : Fin d → ℝ) {upper : Fin d → ℝ}
    (hu : ∀ i, upper i ≤ 1) : (innerLatticeRect ℓ lower upper).SubUnitCube := fun i ↦
  ⟨min_le_right _ _, Nat.floor_le_of_le <|
    (mul_le_mul_of_nonneg_left (hu i) (by positivity)).trans_eq (by simp)⟩

/-- The outer lattice rectangle `outerLatticeRect ℓ lower upper` satisfies `SubUnitCube` whenever
`∀ i, lower i ≤ upper i ∧ upper i ≤ 1`. -/
theorem outerLatticeRect_subUnitCube {d : ℕ} (ℓ : ℕ) {lower upper : Fin d → ℝ}
    (hlu : ∀ i, lower i ≤ upper i) (hu : ∀ i, upper i ≤ 1) :
    (outerLatticeRect ℓ lower upper).SubUnitCube := fun i ↦
  ⟨(Nat.floor_le_ceil _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left (hlu i) (by positivity))),
    Nat.ceil_le.mpr <| (mul_le_mul_of_nonneg_left (hu i) (by positivity)).trans_eq (by simp)⟩

/-- The inner lattice rectangle is contained in the target axis-aligned rectangle
$\prod_i [\mathrm{lower}_i, \mathrm{upper}_i)$. -/
theorem innerLatticeRect_toSet_subset {d : ℕ} (ℓ : ℕ) {lower upper : Fin d → ℝ}
    (hu0 : ∀ i, 0 ≤ upper i) :
    (innerLatticeRect ℓ lower upper).toSet ⊆
      Set.pi Set.univ fun i ↦ Set.Ico (lower i) (upper i) := by
  intro x hx; rw [LatticeRect.mem_toSet] at hx; rw [Set.mem_univ_pi]; intro i
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hinv : (2 : ℝ) ^ (-(ℓ : ℤ)) = ((2 : ℝ) ^ ℓ)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have hxi := hx i
  simp only [innerLatticeRect_gridOrder, innerLatticeRect_lower, innerLatticeRect_upper,
    hinv] at hxi
  have hlt : min ⌈(2 : ℝ) ^ ℓ * lower i⌉₊ ⌊(2 : ℝ) ^ ℓ * upper i⌋₊ < ⌊(2 : ℝ) ^ ℓ * upper i⌋₊ := by
    exact_mod_cast lt_of_mul_lt_mul_right (hxi.1.trans_lt hxi.2) (inv_nonneg.mpr h2pos.le)
  have hmin : min ⌈(2 : ℝ) ^ ℓ * lower i⌉₊ ⌊(2 : ℝ) ^ ℓ * upper i⌋₊ = ⌈(2 : ℝ) ^ ℓ * lower i⌉₊ :=
    min_eq_left <| (le_total ⌈(2 : ℝ) ^ ℓ * lower i⌉₊ ⌊(2 : ℝ) ^ ℓ * upper i⌋₊).elim id
      fun h ↦ by rw [min_eq_right h] at hlt; exact (lt_irrefl _ hlt).elim
  rw [hmin] at hxi
  refine ⟨?_, ?_⟩
  · calc lower i = ((2 : ℝ) ^ ℓ * lower i) * ((2 : ℝ) ^ ℓ)⁻¹ := by field_simp [h2pos.ne']
      _ ≤ (⌈(2 : ℝ) ^ ℓ * lower i⌉₊ : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹ :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (inv_nonneg.mpr h2pos.le)
      _ ≤ x i := hxi.1
  · calc x i < (⌊(2 : ℝ) ^ ℓ * upper i⌋₊ : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹ := hxi.2
      _ ≤ ((2 : ℝ) ^ ℓ * upper i) * ((2 : ℝ) ^ ℓ)⁻¹ :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg h2pos.le (hu0 i)))
            (inv_nonneg.mpr h2pos.le)
      _ = upper i := by field_simp [h2pos.ne']

/-- The target axis-aligned rectangle $\prod_i [\mathrm{lower}_i, \mathrm{upper}_i)$ is contained
in the outer lattice rectangle. -/
theorem subset_outerLatticeRect_toSet {d : ℕ} (ℓ : ℕ) {lower upper : Fin d → ℝ}
    (hl0 : ∀ i, 0 ≤ lower i) :
    (Set.pi Set.univ fun i ↦ Set.Ico (lower i) (upper i)) ⊆
      (outerLatticeRect ℓ lower upper).toSet := by
  intro x hx; rw [Set.mem_univ_pi] at hx; rw [LatticeRect.mem_toSet]; intro i
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hinv : (2 : ℝ) ^ (-(ℓ : ℤ)) = ((2 : ℝ) ^ ℓ)⁻¹ := by rw [zpow_neg, zpow_natCast]
  simp only [outerLatticeRect_gridOrder, outerLatticeRect_lower, outerLatticeRect_upper, hinv]
  refine ⟨?_, ?_⟩
  · calc (⌊(2 : ℝ) ^ ℓ * lower i⌋₊ : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹
        ≤ ((2 : ℝ) ^ ℓ * lower i) * ((2 : ℝ) ^ ℓ)⁻¹ :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg h2pos.le (hl0 i)))
            (inv_nonneg.mpr h2pos.le)
      _ = lower i := by field_simp [h2pos.ne']
      _ ≤ x i := (hx i).1
  · calc x i < upper i := (hx i).2
      _ = ((2 : ℝ) ^ ℓ * upper i) * ((2 : ℝ) ^ ℓ)⁻¹ := by field_simp [h2pos.ne']
      _ ≤ (⌈(2 : ℝ) ^ ℓ * upper i⌉₊ : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹ :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (inv_nonneg.mpr h2pos.le)

private lemma prod_sub_prod_le_sum_sub {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    ∏ i ∈ s, b i - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (b i - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have ha0' : ∀ i ∈ t, 0 ≤ a i := fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    have hab' : ∀ i ∈ t, a i ≤ b i := fun i hi ↦ hab i (Finset.mem_insert_of_mem hi)
    have hb1' : ∀ i ∈ t, b i ≤ 1 := fun i hi ↦ hb1 i (Finset.mem_insert_of_mem hi)
    have hih := ih ha0' hab' hb1'
    have h1 := mul_le_mul_of_nonneg_right (hb1 j (Finset.mem_insert_self j t))
      (sub_nonneg.mpr (Finset.prod_le_prod₀ ha0' hab'))
    have h2 := mul_le_mul_of_nonneg_left
      (Finset.prod_le_one₀ ha0' fun i hi ↦ (hab' i hi).trans (hb1' i hi))
      (sub_nonneg.mpr (hab j (Finset.mem_insert_self j t)))
    linarith

/-- Volume difference bound between the outer and inner lattice rectangle approximations:
$|R^+| - |R^-| \le 2 d \cdot 2^{-\ell}$. -/
theorem volume_real_outerLatticeRect_sub_innerLatticeRect_le {d : ℕ} (ℓ : ℕ)
    {lower upper : Fin d → ℝ}
    (h : ∀ i, 0 ≤ lower i ∧ lower i ≤ upper i ∧ upper i ≤ 1) :
    volume.real (outerLatticeRect ℓ lower upper).toSet -
        volume.real (innerLatticeRect ℓ lower upper).toSet ≤
      2 * (d : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  have hsub_in := innerLatticeRect_subUnitCube ℓ lower (fun i ↦ (h i).2.2)
  have hsub_out := outerLatticeRect_subUnitCube ℓ (fun i ↦ (h i).2.1) (fun i ↦ (h i).2.2)
  rw [LatticeRect.volume_real_toSet hsub_out, LatticeRect.volume_real_toSet hsub_in]
  let a : Fin d → ℝ := fun i ↦
    (((innerLatticeRect ℓ lower upper).upper i : ℝ) -
      ((innerLatticeRect ℓ lower upper).lower i : ℝ)) * (2 : ℝ) ^ (-(ℓ : ℤ))
  let b : Fin d → ℝ := fun i ↦
    (((outerLatticeRect ℓ lower upper).upper i : ℝ) -
      ((outerLatticeRect ℓ lower upper).lower i : ℝ)) * (2 : ℝ) ^ (-(ℓ : ℤ))
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℤ)) := zpow_pos two_pos _
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have ha0 : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ a i := fun i _ ↦
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hsub_in.lower_le_upper i)) h2pos.le
  have hab : ∀ i ∈ (Finset.univ : Finset (Fin d)), a i ≤ b i := fun i _ ↦ by
    refine mul_le_mul_of_nonneg_right ?_ h2pos.le
    have hlo : ((outerLatticeRect ℓ lower upper).lower i : ℝ) ≤
        ((innerLatticeRect ℓ lower upper).lower i : ℝ) := by
      simp only [outerLatticeRect_lower, innerLatticeRect_lower]
      exact_mod_cast le_min (Nat.floor_le_ceil _)
        (Nat.floor_mono (mul_le_mul_of_nonneg_left (h i).2.1 h2pow_pos.le))
    have hhi : ((innerLatticeRect ℓ lower upper).upper i : ℝ) ≤
        ((outerLatticeRect ℓ lower upper).upper i : ℝ) := by
      simp only [innerLatticeRect_upper, outerLatticeRect_upper]
      exact_mod_cast Nat.floor_le_ceil _
    linarith
  have hb1 : ∀ i ∈ (Finset.univ : Finset (Fin d)), b i ≤ 1 := fun i _ ↦ by
    have hu : ((outerLatticeRect ℓ lower upper).upper i : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      exact_mod_cast hsub_out.upper_le_two_pow i
    have hlo0 : (0 : ℝ) ≤ ((outerLatticeRect ℓ lower upper).lower i : ℝ) := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_right (by linarith) h2pos.le).trans_eq <| by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ h2pow_pos.ne']
  have hgap : ∀ t : ℝ, 0 ≤ t → (⌈t⌉₊ : ℝ) - (⌊t⌋₊ : ℝ) ≤ 1 := fun t ht ↦ by
    have h1 := Nat.ceil_lt_add_one ht; have h2 := Nat.lt_floor_add_one t
    have hlt2_r : (⌈t⌉₊ : ℝ) < ((⌊t⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hlt2 : ⌈t⌉₊ < ⌊t⌋₊ + 2 := by exact_mod_cast hlt2_r
    have hnat : (⌈t⌉₊ : ℝ) ≤ (⌊t⌋₊ : ℝ) + 1 := by exact_mod_cast (by omega : ⌈t⌉₊ ≤ ⌊t⌋₊ + 1)
    linarith
  have hdiff : ∀ i : Fin d, b i - a i ≤ 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := fun i ↦ by
    dsimp only [a, b]; rw [← sub_mul]; refine mul_le_mul_of_nonneg_right ?_ h2pos.le
    simp only [outerLatticeRect_upper, outerLatticeRect_lower, innerLatticeRect_upper,
      innerLatticeRect_lower]
    have hup := hgap ((2 : ℝ) ^ ℓ * upper i) (mul_nonneg h2pow_pos.le ((h i).1.trans (h i).2.1))
    have hlo := hgap ((2 : ℝ) ^ ℓ * lower i) (mul_nonneg h2pow_pos.le (h i).1)
    have hmin : ((min ⌈(2 : ℝ) ^ ℓ * lower i⌉₊ ⌊(2 : ℝ) ^ ℓ * upper i⌋₊ : ℕ) : ℝ) ≤
        (⌈(2 : ℝ) ^ ℓ * lower i⌉₊ : ℝ) := by exact_mod_cast min_le_left _ _
    linarith
  calc ∏ i : Fin d, b i - ∏ i : Fin d, a i
      ≤ ∑ i : Fin d, (b i - a i) := prod_sub_prod_le_sum_sub Finset.univ a b ha0 hab hb1
    _ ≤ ∑ _i : Fin d, (2 * (2 : ℝ) ^ (-(ℓ : ℤ))) := Finset.sum_le_sum fun i _ ↦ hdiff i
    _ = 2 * (d : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Set-difference volume bound between the outer and inner lattice rectangle approximations:
$|R^+ \setminus R^-| \le 2 d \cdot 2^{-\ell}$. -/
theorem volume_real_outerLatticeRect_sdiff_innerLatticeRect_le {d : ℕ} (ℓ : ℕ)
    {lower upper : Fin d → ℝ}
    (h : ∀ i, 0 ≤ lower i ∧ lower i ≤ upper i ∧ upper i ≤ 1) :
    volume.real ((outerLatticeRect ℓ lower upper).toSet \
        (innerLatticeRect ℓ lower upper).toSet) ≤
      2 * (d : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  have hsub : (innerLatticeRect ℓ lower upper).toSet ⊆ (outerLatticeRect ℓ lower upper).toSet :=
    (innerLatticeRect_toSet_subset ℓ (fun i ↦ (h i).1.trans (h i).2.1)).trans
      (subset_outerLatticeRect_toSet ℓ (fun i ↦ (h i).1))
  have hfin : volume (outerLatticeRect ℓ lower upper).toSet ≠ ⊤ :=
    ((measure_mono ((outerLatticeRect ℓ lower upper).toSet_subset_unitCube
      (outerLatticeRect_subUnitCube ℓ (fun i ↦ (h i).2.1) (fun i ↦ (h i).2.2)))).trans_lt
      (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
  rw [measureReal_sdiff hsub (LatticeRect.measurableSet_toSet _) hfin]
  exact volume_real_outerLatticeRect_sub_innerLatticeRect_le ℓ h

end PaperLib.MeasureTheory
