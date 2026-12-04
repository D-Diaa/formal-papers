module

public import PaperLib.Algebra.ContinuedFractions.Hurwitz.Cylinder

import Mathlib.Analysis.PSeries

/-!
# Gaussian Lattice Shell Counting for Hurwitz Continued Fractions

Exact $\ell_\infty$-shell Gaussian lattice counting theory, exact boundary counts on
$\iota[\mathfrak{F}^*]$ and $\iota[\mathfrak{F}_1(-1 - i) \setminus \{0\}]$, uniform linear
two-sided shell bounds for arbitrary regular prefixes, Erratum 4 counterexamples, and elementary
telescoping $\sum_{m \ge M} m^{-3}$ tail comparison bounds for `HurwitzContFract`:

1. **Full $\ell_\infty$-shells (`linfShell`)**: definition, finiteness, exact cardinalities
   `# (linfShell 0) = 1` and `# (linfShell m) = 8 * m` (`1 ≤ m`), and unit rotation invariance
   under $b \mapsto i^k b$.
2. **Exact counts on $\iota[\mathfrak{F}^*]$ (`puncturedSquare`)**: exact counts `14` at $m = 2$
   (excluding $2$ and $-2i$), `8 * m` for $m \ge 3$, and upper bound $\le 8 * m$ for $m \ge 1$.
3. **Exact open quadrant and $\iota[\mathfrak{F}_1(-1 - i) \setminus \{0\}]$ counts**: exact count
   `2 * m - 1` on `openNegQuadrant` and its right-angle rotations ($m \ge 2$), exact count
   `2 * m + 1` on `range 1 ![⟨-1, -1⟩] \ {0}` ($m \ge 2$), and refutation of `2 * m - 1`.
4. **Uniform shell bounds for all regular prefixes**: bridge lemma
   `isRegularPrefix_snoc_of_inv_mem_interior_range`, uniform two-sided linear bounds and
   `Asymptotics.IsTheta` estimates on both `linfShell m ∩ (·⁻¹) '' (range n a \ {0})` and
   `linfShell m ∩ {b | IsRegularPrefix (n + 1) (Fin.snoc a b)}`.
5. **Erratum 4 un-absoluted $\max(\mathrm{Re}, \mathrm{Im})$ refutation**: emptiness on
   `range 1 ![⟨-1, 1⟩] \ {0}` for $m \ge 1$ and failure of `Asymptotics.IsTheta`.
6. **Telescoping cubic tail bounds**: pure algebraic upper and lower bounds for
   $\sum_{m \ge M} m^{-3}$ via exact telescoping of $(m - 1)^{-2} - m^{-2}$ and
   $(m + 1)^{-2} - (m + 2)^{-2}$.

## Main declarations

- `HurwitzContFract.linfShell`, `HurwitzContFract.finite_linfShell`,
  `HurwitzContFract.ncard_linfShell_zero`, `HurwitzContFract.ncard_linfShell`,
  `HurwitzContFract.linfShell_mul_pow_I`.
- `HurwitzContFract.ncard_linfShell_inter_inv_puncturedSquare_two`,
  `HurwitzContFract.ncard_linfShell_inter_inv_puncturedSquare_ne_sixteen`,
  `HurwitzContFract.ncard_linfShell_inter_inv_puncturedSquare_of_three_le`,
  `HurwitzContFract.ncard_linfShell_inter_inv_puncturedSquare_le`.
- `HurwitzContFract.ncard_linfShell_inter_inv_openNegQuadrant`,
  `HurwitzContFract.ncard_linfShell_inter_inv_pow_I_openNegQuadrant`,
  `HurwitzContFract.ncard_linfShell_inter_inv_range_neg_one_sub_I`,
  `HurwitzContFract.ncard_linfShell_inter_inv_range_neg_one_sub_I_ne`.
- `HurwitzContFract.isRegularPrefix_snoc_of_inv_mem_interior_range`,
  `HurwitzContFract.two_mul_sub_one_le_ncard_linfShell_inter_inv_range`,
  `HurwitzContFract.ncard_linfShell_inter_inv_range_le_eight_mul`,
  `HurwitzContFract.isTheta_ncard_linfShell_inter_inv_range`,
  `HurwitzContFract.two_mul_sub_one_le_ncard_linfShell_inter_regularChild`,
  `HurwitzContFract.ncard_linfShell_inter_regularChild_le_eight_mul`,
  `HurwitzContFract.isTheta_ncard_linfShell_inter_regularChild`.
- `HurwitzContFract.max_re_im_inter_inv_range_neg_one_add_I_eq_empty`,
  `HurwitzContFract.not_isTheta_ncard_max_re_im_inter_inv_range`.
- `HurwitzContFract.tsum_inv_cube_lower_bound`,
  `HurwitzContFract.tsum_inv_cube_le_pred_inv_sq`,
  `HurwitzContFract.tsum_inv_cube_upper_bound`.
-/

@[expose] public section

namespace HurwitzContFract

open Asymptotics Complex Filter Set Topology

/-! ### Full $\ell_\infty$-shells and rotation invariance -/

/-- The $\ell_\infty$-shell $S_m = \{b \in \mathbb{Z}[i] \mid \ell_\infty(b) = m\}$ of Gaussian
integers of $\ell_\infty$-norm $m \in \mathbb{N}$. -/
def linfShell (m : ℕ) : Set GaussianInt := {b : GaussianInt | b.linfNorm = (m : ℤ)}

theorem linfShell_def (m : ℕ) : linfShell m = {b : GaussianInt | b.linfNorm = (m : ℤ)} := rfl

@[simp, grind =]
theorem mem_linfShell_iff {m : ℕ} {b : GaussianInt} :
    b ∈ linfShell m ↔ b.linfNorm = (m : ℤ) := Iff.rfl

private def linfBox (m : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(m : ℤ)) (m : ℤ)) ×ˢ (Finset.Icc (-(m : ℤ)) (m : ℤ))).map
    ⟨fun p : ℤ × ℤ ↦ (⟨p.1, p.2⟩ : GaussianInt), fun _ _ h ↦
      Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)⟩

private lemma mem_linfBox_iff {m : ℕ} {b : GaussianInt} :
    b ∈ linfBox m ↔ b.linfNorm ≤ (m : ℤ) := by
  simp only [linfBox, Finset.mem_map, Finset.mem_product, Finset.mem_Icc,
    GaussianInt.linfNorm_def, max_le_iff, abs_le]
  exact ⟨fun ⟨⟨_, _⟩, hxy, h⟩ ↦ h ▸ hxy, fun hb ↦ ⟨(b.re, b.im), hb, by ext <;> rfl⟩⟩

private lemma card_linfBox (m : ℕ) : (linfBox m).card = (2 * m + 1) ^ 2 := by
  rw [linfBox, Finset.card_map, Finset.card_product, Int.card_Icc,
    show ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 by omega, sq]

private lemma linfShell_subset_linfBox (m : ℕ) : linfShell m ⊆ (linfBox m : Set GaussianInt) :=
  fun _ hb ↦ mem_linfBox_iff.mpr (le_of_eq hb)

/-- Every $\ell_\infty$-shell `linfShell m` is finite. -/
theorem finite_linfShell (m : ℕ) : (linfShell m).Finite :=
  (linfBox m).finite_toSet.subset (linfShell_subset_linfBox m)

private lemma linfShell_zero_eq : linfShell 0 = {0} := by ext b; simp [mem_linfShell_iff]

/-- The $\ell_\infty$-shell at radius $0$ has cardinality $1$. -/
@[simp, grind =]
theorem ncard_linfShell_zero : (linfShell 0).ncard = 1 := by
  rw [linfShell_zero_eq, ncard_singleton]

private lemma linfShell_succ_eq_sdiff (n : ℕ) :
    linfShell (n + 1) = (linfBox (n + 1) : Set GaussianInt) \ (linfBox n : Set GaussianInt) := by
  ext b; simp only [mem_linfShell_iff, Set.mem_sdiff, Finset.mem_coe, mem_linfBox_iff]
  push_cast; omega

/-- Exact cardinality of the $\ell_\infty$-shell `linfShell m` for $m \ge 1$:
`(linfShell m).ncard = 8 * m`. -/
theorem ncard_linfShell {m : ℕ} (hm : 1 ≤ m) : (linfShell m).ncard = 8 * m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hsub : (linfBox n : Set GaussianInt) ⊆ (linfBox (n + 1) : Set GaussianInt) := fun b hb ↦ by
    rw [Finset.mem_coe, mem_linfBox_iff] at hb ⊢; push_cast; omega
  rw [linfShell_succ_eq_sdiff, Set.ncard_sdiff hsub (linfBox n).finite_toSet,
    Set.ncard_coe_finset, Set.ncard_coe_finset, card_linfBox, card_linfBox]
  have hle : (2 * n + 1) ^ 2 ≤ (2 * (n + 1) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  zify [hle]; ring

private lemma isUnit_I : IsUnit (⟨0, 1⟩ : GaussianInt) :=
  GaussianInt.isUnit_iff_eq.mpr (Or.inr (Or.inr (Or.inl rfl)))

/-- Multiplication by any power $i^k$ ($k \in \mathbb{N}$) maps `linfShell m` onto itself. -/
theorem linfShell_mul_pow_I (m k : ℕ) :
    (fun b : GaussianInt ↦ (⟨0, 1⟩ : GaussianInt) ^ k * b) '' linfShell m = linfShell m := by
  have hu : IsUnit ((⟨0, 1⟩ : GaussianInt) ^ k) := isUnit_I.pow k
  ext b; refine ⟨fun ⟨a, ha, h⟩ ↦ ?_, fun hb ↦ ?_⟩
  · simpa [← h, mem_linfShell_iff, GaussianInt.linfNorm_mul_of_isUnit_left hu] using ha
  · obtain ⟨u, hu_eq⟩ := hu
    refine ⟨(u⁻¹ : GaussianIntˣ) * b, ?_, by dsimp only; rw [← hu_eq, ← mul_assoc, Units.mul_inv,
      one_mul]⟩
    simpa [mem_linfShell_iff, GaussianInt.linfNorm_mul_of_isUnit_left u⁻¹.isUnit] using hb

/-! ### Exact counts on $\iota[\mathfrak{F}^*]$ -/

private lemma one_le_norm_sub_of_two_le_linfNorm {b u : GaussianInt}
    (hb : 2 ≤ b.linfNorm) (hu : IsUnit u) : 1 ≤ ‖(b : ℂ) - (u : ℂ)‖ := by
  have hlinf_u : u.linfNorm = 1 := by
    rcases GaussianInt.isUnit_iff_eq.mp hu with rfl | rfl | rfl | rfl <;> decide
  have hne : b - u ≠ 0 := fun h ↦ by rw [sub_eq_zero.mp h, hlinf_u] at hb; omega
  have hnorm : (1 : ℝ) ≤ ‖(b : ℂ) - (u : ℂ)‖ ^ 2 := by
    rw [← GaussianInt.toComplex_sub, norm_toComplex_sq_eq_norm]
    exact_mod_cast GaussianInt.norm_pos.mpr hne
  nlinarith [norm_nonneg ((b : ℂ) - (u : ℂ))]

private lemma one_lt_norm_sub_of_three_le_linfNorm {b u : GaussianInt}
    (hb : 3 ≤ b.linfNorm) (hu : IsUnit u) : 1 < ‖(b : ℂ) - (u : ℂ)‖ := by
  have hlinf_u : u.linfNorm = 1 := by
    rcases GaussianInt.isUnit_iff_eq.mp hu with rfl | rfl | rfl | rfl <;> decide
  have hsub : 2 ≤ (b - u).linfNorm := by
    have htri := GaussianInt.linfNorm_add_le (b - u) u
    rw [sub_add_cancel, hlinf_u] at htri; omega
  have hnorm : (4 : ℝ) ≤ ‖(b : ℂ) - (u : ℂ)‖ ^ 2 := by
    rw [← GaussianInt.toComplex_sub, norm_toComplex_sq_eq_norm]
    exact_mod_cast (by have := GaussianInt.linfNorm_sq_le_norm (b - u); nlinarith)
  nlinarith [norm_nonneg ((b : ℂ) - (u : ℂ))]

private lemma toComplex_I_eq : ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I := by
  simp [GaussianInt.toComplex_def']

private lemma mem_inv_puncturedSquare_of_three_le_linfNorm {b : GaussianInt}
    (hb : 3 ≤ b.linfNorm) : (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' puncturedSquare := by
  rw [image_inv_puncturedSquare]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mem_closedExterior_iff, sub_neg_eq_add,
      show (b : ℂ) + 1 = (b : ℂ) - ((-1 : GaussianInt) : ℂ) by
        rw [GaussianInt.toComplex_neg, GaussianInt.toComplex_one, sub_neg_eq_add]]
    exact (one_lt_norm_sub_of_three_le_linfNorm hb isUnit_one.neg).le
  · rw [mem_closedExterior_iff, ← toComplex_I_eq]
    exact (one_lt_norm_sub_of_three_le_linfNorm hb isUnit_I).le
  · rw [mem_openExterior_iff, ← GaussianInt.toComplex_one]
    exact one_lt_norm_sub_of_three_le_linfNorm hb isUnit_one
  · rw [mem_openExterior_iff, sub_neg_eq_add,
      show (b : ℂ) + Complex.I = (b : ℂ) - ((-⟨0, 1⟩ : GaussianInt) : ℂ) by
        rw [GaussianInt.toComplex_neg, toComplex_I_eq, sub_neg_eq_add]]
    exact one_lt_norm_sub_of_three_le_linfNorm hb isUnit_I.neg

/-- For every $m \ge 3$, every Gaussian integer in `linfShell m` lies in `ι[puncturedSquare]`, so
the intersection has exact cardinality `8 * m`. -/
theorem ncard_linfShell_inter_inv_puncturedSquare_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    {b : GaussianInt |
      b.linfNorm = (m : ℤ) ∧ (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' puncturedSquare}.ncard = 8 * m := by
  have heq : {b : GaussianInt |
      b.linfNorm = (m : ℤ) ∧ (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' puncturedSquare} = linfShell m := by
    ext b; exact ⟨fun h ↦ h.1, fun hb ↦ ⟨hb, mem_inv_puncturedSquare_of_three_le_linfNorm
      (by rw [mem_linfShell_iff] at hb; omega)⟩⟩
  rw [heq, ncard_linfShell (by omega)]

/-- For every $m \ge 1$, the shell count on `ι[puncturedSquare]` is at most `8 * m`. -/
theorem ncard_linfShell_inter_inv_puncturedSquare_le {m : ℕ} (hm : 1 ≤ m) :
    {b : GaussianInt |
      b.linfNorm = (m : ℤ) ∧ (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' puncturedSquare}.ncard ≤ 8 * m := by
  rw [← ncard_linfShell hm]
  exact Set.ncard_le_ncard (fun _ hb ↦ hb.1) (finite_linfShell m)

private lemma norm_sub_eq_one_iff_isUnit {b u : GaussianInt} :
    ‖(b : ℂ) - (u : ℂ)‖ = 1 ↔ IsUnit (b - u) := by
  have hsq : ‖(b : ℂ) - (u : ℂ)‖ = 1 ↔ ‖(b : ℂ) - (u : ℂ)‖ ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg ((b : ℂ) - (u : ℂ))]⟩
  rw [hsq, ← GaussianInt.toComplex_sub, norm_toComplex_sq_eq_norm,
    ← Zsqrtd.norm_eq_one_iff' (d := -1) (by decide)]
  exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

private lemma one_lt_norm_sub_of_linfNorm_eq_two {b u : GaussianInt} (hb : b.linfNorm = 2)
    (hu : IsUnit u) (hnot : b ≠ 2 * u) : 1 < ‖(b : ℂ) - (u : ℂ)‖ := by
  refine lt_of_le_of_ne (one_le_norm_sub_of_two_le_linfNorm (by omega) hu) fun heq ↦ ?_
  have hu' := norm_sub_eq_one_iff_isUnit.mp heq.symm
  have hb_eq : b = (b - u) + u := by ring
  rw [GaussianInt.linfNorm_def] at hb
  rcases GaussianInt.isUnit_iff_eq.mp hu with rfl | rfl | rfl | rfl <;>
    rcases GaussianInt.isUnit_iff_eq.mp hu' with hd | hd | hd | hd <;>
    (rw [hd] at hb_eq
     first
     | exact hnot (hb_eq.trans (by decide))
     | (have h1 : (b.re = 0 ∨ b.re = 1 ∨ b.re = -1) ∧ (b.im = 0 ∨ b.im = 1 ∨ b.im = -1) := by
          rw [hb_eq]; decide
        rcases h1 with ⟨hr | hr | hr, hi | hi | hi⟩ <;> simp [hr, hi] at hb))

private lemma linfShell_two_inter_inv_puncturedSquare_eq :
    {b : GaussianInt |
        b.linfNorm = 2 ∧ (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' puncturedSquare} =
      linfShell 2 \ {⟨2, 0⟩, ⟨0, -2⟩} := by
  ext b; constructor
  · rintro ⟨hb, hmem⟩
    rw [image_inv_puncturedSquare] at hmem
    refine ⟨hb, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h; have hbad := mem_openExterior_iff.mp hmem.1.2
      rw [show ((⟨2, 0⟩ : GaussianInt) : ℂ) = (2 : ℂ) by simp [GaussianInt.toComplex_def']] at hbad
      norm_num at hbad
    · subst h; have hbad := mem_openExterior_iff.mp hmem.2
      rw [show ((⟨0, -2⟩ : GaussianInt) : ℂ) = (-2 : ℂ) * Complex.I by
          simp [GaussianInt.toComplex_def'], sub_neg_eq_add,
        show (-2 : ℂ) * Complex.I + Complex.I = -Complex.I by ring, norm_neg,
        Complex.norm_I] at hbad
      linarith
  · rintro ⟨hb, hnot⟩
    have hb2 : 2 ≤ b.linfNorm := by rw [mem_linfShell_iff] at hb; omega
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    refine ⟨hb, ?_⟩
    rw [image_inv_puncturedSquare]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_closedExterior_iff, sub_neg_eq_add,
        show (b : ℂ) + 1 = (b : ℂ) - ((-1 : GaussianInt) : ℂ) by
          rw [GaussianInt.toComplex_neg, GaussianInt.toComplex_one, sub_neg_eq_add]]
      exact one_le_norm_sub_of_two_le_linfNorm hb2 isUnit_one.neg
    · rw [mem_closedExterior_iff, ← toComplex_I_eq]
      exact one_le_norm_sub_of_two_le_linfNorm hb2 isUnit_I
    · rw [mem_openExterior_iff, ← GaussianInt.toComplex_one]
      exact one_lt_norm_sub_of_linfNorm_eq_two hb isUnit_one fun h ↦
        hnot.1 (h.trans (by decide))
    · rw [mem_openExterior_iff, sub_neg_eq_add,
        show (b : ℂ) + Complex.I = (b : ℂ) - ((-⟨0, 1⟩ : GaussianInt) : ℂ) by
          rw [GaussianInt.toComplex_neg, toComplex_I_eq, sub_neg_eq_add]]
      exact one_lt_norm_sub_of_linfNorm_eq_two hb isUnit_I.neg fun h ↦
        hnot.2 (h.trans (by decide))

/-- At $m = 2$, the shell count on `ι[puncturedSquare]` equals `14` (missing `2` and `-2i`). -/
theorem ncard_linfShell_inter_inv_puncturedSquare_two :
    {b : GaussianInt |
      b.linfNorm = (2 : ℕ) ∧ (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' puncturedSquare}.ncard = 14 := by
  have hsub : ({⟨2, 0⟩, ⟨0, -2⟩} : Set GaussianInt) ⊆ linfShell 2 := fun b hb ↦ by
    rcases hb with rfl | rfl <;> simp [mem_linfShell_iff, GaussianInt.linfNorm_def]
  have h16 : (linfShell 2).ncard = 16 := by simpa using ncard_linfShell (m := 2) (by decide)
  rw [show ((2 : ℕ) : ℤ) = 2 from rfl, linfShell_two_inter_inv_puncturedSquare_eq,
    Set.ncard_sdiff hsub (by simp), h16, Set.ncard_pair (by decide)]

/-- At $m = 2$, the shell count on `ι[puncturedSquare]` is $14 \ne 8 \cdot 2$. -/
theorem ncard_linfShell_inter_inv_puncturedSquare_ne_sixteen :
    {b : GaussianInt |
      b.linfNorm = (2 : ℕ) ∧ (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' puncturedSquare}.ncard ≠ 8 * 2 := by
  rw [ncard_linfShell_inter_inv_puncturedSquare_two]; decide

/-! ### Exact open quadrant (`2 * m - 1`) and `ι[range 1 ![⟨-1, -1⟩] \ {0}]` (`2 * m + 1`) counts -/

private lemma inv_mem_openNegQuadrant_iff {b : GaussianInt} (hm : 2 ≤ b.linfNorm) :
    (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' openNegQuadrant ↔ b.re < 0 ∧ 0 < b.im := by
  have hb0 : b ≠ 0 := fun h ↦ by subst h; simp at hm
  have hbC : (b : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hb0
  have hns_pos : 0 < Complex.normSq (b : ℂ) := Complex.normSq_pos.mpr hbC
  have hns_eq : Complex.normSq (b : ℂ) = (b.re : ℝ) ^ 2 + (b.im : ℝ) ^ 2 := by
    rw [Complex.normSq_apply, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]; ring
  constructor
  · rintro ⟨z, hz, hzb⟩
    change z⁻¹ = (b : ℂ) at hzb
    have hinv : (b : ℂ)⁻¹ = z := by rw [← hzb, inv_inv]
    rw [← hinv, mem_openNegQuadrant_iff, Complex.inv_re, Complex.inv_im] at hz
    have hre : (b.re : ℝ) < 0 := by
      rcases div_neg_iff.mp hz.2.1 with ⟨_, hbad⟩ | ⟨hre, _⟩
      · linarith
      · simpa [← GaussianInt.intCast_re] using hre
    have him : 0 < (b.im : ℝ) := by
      rcases div_neg_iff.mp hz.2.2 with ⟨_, hbad⟩ | ⟨him, _⟩
      · linarith
      · rw [← GaussianInt.intCast_im] at him; linarith
    exact ⟨by exact_mod_cast hre, by exact_mod_cast him⟩
  · rintro ⟨hre, him⟩
    refine ⟨(b : ℂ)⁻¹, ?_, inv_inv _⟩
    rw [mem_openNegQuadrant_iff, interior_square, Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo,
      Complex.inv_re, Complex.inv_im, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
    have hreR : (b.re : ℝ) ≤ -1 := by exact_mod_cast (by omega : b.re ≤ -1)
    have himR : (1 : ℝ) ≤ b.im := by exact_mod_cast (by omega : 1 ≤ b.im)
    have hm_sq : (4 : ℝ) ≤ (b.re : ℝ) ^ 2 + (b.im : ℝ) ^ 2 := by
      have := GaussianInt.linfNorm_sq_le_norm b
      rw [GaussianInt.norm_eq_sq_add_sq] at this
      exact_mod_cast (by nlinarith : (4 : ℤ) ≤ b.re ^ 2 + b.im ^ 2)
    have hre_lt : (b.re : ℝ) / Complex.normSq (b : ℂ) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hns_pos
    have him_lt : -(b.im : ℝ) / Complex.normSq (b : ℂ) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hns_pos
    exact ⟨⟨⟨by rw [lt_div_iff₀ hns_pos, hns_eq]; nlinarith, by linarith⟩,
      ⟨by rw [lt_div_iff₀ hns_pos, hns_eq]; nlinarith, by linarith⟩⟩, hre_lt, him_lt⟩

private def secondQuadLeft (m : ℕ) : Finset GaussianInt :=
  (Finset.Icc (1 : ℤ) (m : ℤ)).map
    ⟨fun y : ℤ ↦ (⟨-(m : ℤ), y⟩ : GaussianInt), fun _ _ h ↦ congrArg Zsqrtd.im h⟩

private def secondQuadTop (m : ℕ) : Finset GaussianInt :=
  (Finset.Ico (1 : ℤ) (m : ℤ)).map
    ⟨fun x : ℤ ↦ (⟨-x, (m : ℤ)⟩ : GaussianInt), fun _ _ h ↦ by
      have := congrArg Zsqrtd.re h; change -_ = -_ at this; omega⟩

private lemma mem_secondQuadLeft_iff {m : ℕ} {b : GaussianInt} :
    b ∈ secondQuadLeft m ↔ b.re = -(m : ℤ) ∧ 1 ≤ b.im ∧ b.im ≤ (m : ℤ) := by
  simp only [secondQuadLeft, Finset.mem_map, Finset.mem_Icc]
  exact ⟨fun ⟨y, ⟨hy1, hy2⟩, h⟩ ↦
      ⟨by rw [← h]; rfl, by rw [← h]; exact hy1, by rw [← h]; exact hy2⟩,
    fun ⟨hre, him1, him2⟩ ↦ ⟨b.im, ⟨him1, him2⟩, Zsqrtd.ext hre.symm rfl⟩⟩

private lemma mem_secondQuadTop_iff {m : ℕ} {b : GaussianInt} :
    b ∈ secondQuadTop m ↔ -(m : ℤ) < b.re ∧ b.re ≤ -1 ∧ b.im = (m : ℤ) := by
  simp only [secondQuadTop, Finset.mem_map, Finset.mem_Ico]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    change -_ < -x ∧ -x ≤ -1 ∧ (m : ℤ) = (m : ℤ); omega
  · exact fun ⟨hre1, hre2, him⟩ ↦ ⟨-b.re, ⟨by omega, by omega⟩, Zsqrtd.ext (neg_neg b.re) him.symm⟩

private lemma secondQuad_union_eq (m : ℕ) :
    ((secondQuadLeft m ∪ secondQuadTop m : Finset GaussianInt) : Set GaussianInt) =
      {b : GaussianInt | b.linfNorm = (m : ℤ) ∧ b.re < 0 ∧ 0 < b.im} := by
  ext b
  simp only [Finset.coe_union, mem_union, Finset.mem_coe, mem_secondQuadLeft_iff,
    mem_secondQuadTop_iff, mem_ofPred_eq, GaussianInt.linfNorm_def]
  constructor
  · rintro (⟨hre, him1, him2⟩ | ⟨hre1, hre2, him⟩)
    · rw [hre, abs_neg, abs_of_nonneg (Int.natCast_nonneg m), abs_of_nonneg (by omega : 0 ≤ b.im)]
      omega
    · rw [him, abs_of_neg (by omega : b.re < 0), abs_of_nonneg (Int.natCast_nonneg m)]; omega
  · rintro ⟨hmax, hre, him⟩; rw [abs_of_neg hre, abs_of_pos him] at hmax; omega

private lemma disjoint_secondQuadLeft_secondQuadTop (m : ℕ) :
    Disjoint (secondQuadLeft m) (secondQuadTop m) := by
  rw [Finset.disjoint_left]
  intro b hb1 hb2; rw [mem_secondQuadLeft_iff] at hb1; rw [mem_secondQuadTop_iff] at hb2; omega

/-- For every $m \ge 2$, the shell count on `ι[openNegQuadrant]` equals `2 * m - 1`. -/
theorem ncard_linfShell_inter_inv_openNegQuadrant {m : ℕ} (hm : 2 ≤ m) :
    {b : GaussianInt |
      b.linfNorm = (m : ℤ) ∧ (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' openNegQuadrant}.ncard =
      2 * m - 1 := by
  have heq : {b : GaussianInt |
      b.linfNorm = (m : ℤ) ∧ (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' openNegQuadrant} =
      {b : GaussianInt | b.linfNorm = (m : ℤ) ∧ b.re < 0 ∧ 0 < b.im} := by
    ext b; exact and_congr_right fun hb ↦
      inv_mem_openNegQuadrant_iff (by rw [hb]; exact_mod_cast hm)
  rw [heq, ← secondQuad_union_eq m, Set.ncard_coe_finset,
    Finset.card_union_of_disjoint (disjoint_secondQuadLeft_secondQuadTop m),
    secondQuadLeft, secondQuadTop, Finset.card_map, Finset.card_map, Int.card_Icc, Int.card_Ico]
  omega

private lemma pow_I_toComplex (k : ℕ) :
    (((⟨0, 1⟩ : GaussianInt) ^ k : GaussianInt) : ℂ) = Complex.I ^ k := by
  induction k with
  | zero => simp [GaussianInt.toComplex_one]
  | succ k ih => rw [pow_succ, pow_succ, GaussianInt.toComplex_mul, ih, toComplex_I_eq]

/-- For every $k \in \mathrm{Fin}\, 4$ and $m \ge 2$, the shell count on the rotated open quadrant
`ι[i^k * openNegQuadrant]` equals `2 * m - 1`. -/
theorem ncard_linfShell_inter_inv_pow_I_openNegQuadrant (k : Fin 4) {m : ℕ} (hm : 2 ≤ m) :
    {b : GaussianInt |
      b.linfNorm = (m : ℤ) ∧
        (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) ''
          ((fun z : ℂ ↦ Complex.I ^ (k : ℕ) * z) '' openNegQuadrant)}.ncard = 2 * m - 1 := by
  obtain ⟨u', hu'⟩ := isUnit_I.pow (k : ℕ)
  have huC : ((u' : GaussianInt) : ℂ) = Complex.I ^ (k : ℕ) := by
    rw [hu']; exact pow_I_toComplex (k : ℕ)
  have hinj : Function.Injective (fun b : GaussianInt ↦ (u'⁻¹ : GaussianIntˣ) * b) :=
    fun _ _ h ↦ by simpa using congrArg (fun x ↦ (u' : GaussianInt) * x) h
  have himg : (fun b : GaussianInt ↦ (u'⁻¹ : GaussianIntˣ) * b) ''
      {b : GaussianInt | b.linfNorm = (m : ℤ) ∧
        (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' openNegQuadrant} =
      {b : GaussianInt | b.linfNorm = (m : ℤ) ∧
        (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) ''
          ((fun z : ℂ ↦ Complex.I ^ (k : ℕ) * z) '' openNegQuadrant)} := by
    ext b; constructor
    · rintro ⟨a, ⟨ha_norm, z, hz, hza⟩, rfl⟩
      change z⁻¹ = (a : ℂ) at hza
      refine ⟨by simpa [GaussianInt.linfNorm_mul_of_isUnit_left (u'⁻¹).isUnit] using ha_norm,
        ⟨Complex.I ^ (k : ℕ) * z, ⟨z, hz, rfl⟩, ?_⟩⟩
      dsimp only; rw [mul_inv, ← huC, hza, GaussianInt.toComplex_mul]
      congr 1; symm; apply eq_inv_of_mul_eq_one_left
      rw [← GaussianInt.toComplex_mul, Units.inv_mul, GaussianInt.toComplex_one]
    · rintro ⟨hb_norm, _, ⟨z, hz, rfl⟩, hzb⟩
      change (Complex.I ^ (k : ℕ) * z)⁻¹ = (b : ℂ) at hzb
      refine ⟨(u' : GaussianInt) * b,
        ⟨by simpa [GaussianInt.linfNorm_mul_of_isUnit_left u'.isUnit] using hb_norm, ⟨z, hz, ?_⟩⟩,
        by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]⟩
      dsimp only; rw [GaussianInt.toComplex_mul, huC, ← hzb, mul_inv]
      field_simp [pow_ne_zero (k : ℕ) Complex.I_ne_zero]
  rw [← himg, Set.ncard_image_of_injective _ hinj, ncard_linfShell_inter_inv_openNegQuadrant hm]

private lemma inv_mem_range_neg_one_sub_I_iff {b : GaussianInt} (hm : 2 ≤ b.linfNorm) :
    (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' (range 1 ![⟨-1, -1⟩] \ {0}) ↔ b.re ≤ 0 ∧ 0 ≤ b.im := by
  have hb0 : b ≠ 0 := fun h ↦ by subst h; simp at hm
  have hbC : (b : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hb0
  have hns_pos : 0 < Complex.normSq (b : ℂ) := Complex.normSq_pos.mpr hbC
  have hns_eq : Complex.normSq (b : ℂ) = (b.re : ℝ) ^ 2 + (b.im : ℝ) ^ 2 := by
    rw [Complex.normSq_apply, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]; ring
  constructor
  · rintro ⟨w, ⟨hw, _⟩, hwb⟩
    change w⁻¹ = (b : ℂ) at hwb
    have hw_inv : w = (b : ℂ)⁻¹ := by rw [← hwb, inv_inv]
    rw [hw_inv, range_one_neg_one_sub_I] at hw
    have hre_lt : (b.re : ℝ) < 1 := by
      have h1 := (re_lt_half_iff_lt_norm_inv_sub_one hbC).mpr hw.2.1
      rw [← GaussianInt.intCast_re] at h1; linarith
    have him_gt : (-1 : ℝ) < b.im := by
      have hI := (neg_half_le_im_iff_le_norm_inv_sub_I hbC).mpr hw.2.2
      rw [← GaussianInt.intCast_im] at hI; linarith
    have hltZ : b.re < 1 := by exact_mod_cast hre_lt
    have hgtZ : (-1 : ℤ) < b.im := by exact_mod_cast him_gt
    exact ⟨by omega, by omega⟩
  · rintro ⟨hre, him⟩
    refine ⟨(b : ℂ)⁻¹, ⟨?_, inv_ne_zero hbC⟩, inv_inv _⟩
    rw [range_one_neg_one_sub_I]
    have hreR : (b.re : ℝ) ≤ 0 := by exact_mod_cast hre
    have himR : (0 : ℝ) ≤ b.im := by exact_mod_cast him
    have hm_sq : (4 : ℝ) ≤ (b.re : ℝ) ^ 2 + (b.im : ℝ) ^ 2 := by
      have := GaussianInt.linfNorm_sq_le_norm b
      rw [GaussianInt.norm_eq_sq_add_sq] at this
      exact_mod_cast (by nlinarith : (4 : ℤ) ≤ b.re ^ 2 + b.im ^ 2)
    have hinv_sq : (b : ℂ)⁻¹ ∈ square := by
      rw [mem_square_iff, Set.mem_Ico, Set.mem_Ico, Complex.inv_re, Complex.inv_im,
        ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
      exact ⟨⟨by rw [le_div_iff₀ hns_pos, hns_eq]; nlinarith,
          by rw [div_lt_iff₀ hns_pos, hns_eq]; nlinarith⟩,
        ⟨by rw [le_div_iff₀ hns_pos, hns_eq]; nlinarith,
          by rw [div_lt_iff₀ hns_pos, hns_eq]; nlinarith⟩⟩
    exact ⟨hinv_sq,
      (re_lt_half_iff_lt_norm_inv_sub_one hbC).mp (by rw [← GaussianInt.intCast_re]; linarith),
      (neg_half_le_im_iff_le_norm_inv_sub_I hbC).mp (by rw [← GaussianInt.intCast_im]; linarith)⟩

private lemma closedSecondQuad_eq_insert (m : ℕ) :
    {b : GaussianInt | b.linfNorm = (m : ℤ) ∧ b.re ≤ 0 ∧ 0 ≤ b.im} =
      insert ⟨-(m : ℤ), 0⟩ (insert ⟨0, (m : ℤ)⟩
        {b : GaussianInt | b.linfNorm = (m : ℤ) ∧ b.re < 0 ∧ 0 < b.im}) := by
  ext b; simp only [mem_insert_iff, mem_ofPred_eq, GaussianInt.linfNorm_def]
  constructor
  · rintro ⟨hmax, hre, him⟩
    rcases eq_or_lt_of_le hre with hr0 | hrlt
    · right; left; ext
      · exact hr0
      · rw [hr0, abs_zero, abs_of_nonneg him, max_eq_right him] at hmax; exact hmax
    · rcases eq_or_lt_of_le him with hi0 | hilt
      · left; ext
        · rw [← hi0, abs_zero, abs_of_neg hrlt, max_eq_left (by omega)] at hmax
          change b.re = -(m : ℤ); omega
        · exact hi0.symm
      · exact Or.inr (Or.inr ⟨hmax, hrlt, hilt⟩)
  · rintro (rfl | rfl | ⟨hmax, hrlt, hilt⟩)
    · exact ⟨by simp [abs_neg, abs_of_nonneg (Int.natCast_nonneg m)], by simp, by simp⟩
    · exact ⟨by simp [abs_of_nonneg (Int.natCast_nonneg m)], by simp, by simp⟩
    · exact ⟨hmax, hrlt.le, hilt.le⟩

/-- For every $m \ge 2$, the shell count on `ι[range 1 ![⟨-1, -1⟩] \ {0}]` equals `2 * m + 1`. -/
theorem ncard_linfShell_inter_inv_range_neg_one_sub_I {m : ℕ} (hm : 2 ≤ m) :
    {b : GaussianInt |
      b.linfNorm = (m : ℤ) ∧
        (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' (range 1 ![⟨-1, -1⟩] \ {0})}.ncard = 2 * m + 1 := by
  have heq : {b : GaussianInt |
      b.linfNorm = (m : ℤ) ∧
        (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' (range 1 ![⟨-1, -1⟩] \ {0})} =
      {b : GaussianInt | b.linfNorm = (m : ℤ) ∧ b.re ≤ 0 ∧ 0 ≤ b.im} := by
    ext b; exact and_congr_right fun hb ↦
      inv_mem_range_neg_one_sub_I_iff (by rw [hb]; exact_mod_cast hm)
  have hfin : {b : GaussianInt | b.linfNorm = (m : ℤ) ∧ b.re < 0 ∧ 0 < b.im}.Finite :=
    (finite_linfShell m).subset fun _ hb ↦ hb.1
  have hcard : {b : GaussianInt | b.linfNorm = (m : ℤ) ∧ b.re < 0 ∧ 0 < b.im}.ncard =
      2 * m - 1 := by
    rw [← secondQuad_union_eq m, Set.ncard_coe_finset,
      Finset.card_union_of_disjoint (disjoint_secondQuadLeft_secondQuadTop m),
      secondQuadLeft, secondQuadTop, Finset.card_map, Finset.card_map, Int.card_Icc, Int.card_Ico]
    omega
  have hm0 : (⟨0, (m : ℤ)⟩ : GaussianInt) ∉
      {b : GaussianInt | b.linfNorm = (m : ℤ) ∧ b.re < 0 ∧ 0 < b.im} := by simp
  have hm1 : (⟨-(m : ℤ), 0⟩ : GaussianInt) ∉
      insert (⟨0, (m : ℤ)⟩ : GaussianInt)
        {b : GaussianInt | b.linfNorm = (m : ℤ) ∧ b.re < 0 ∧ 0 < b.im} := by
    simp only [mem_insert_iff, mem_ofPred_eq, Zsqrtd.ext_iff]
    rintro (⟨h1, _⟩ | ⟨_, _, him⟩)
    · change -(m : ℤ) = 0 at h1; omega
    · change 0 < (0 : ℤ) at him; omega
  rw [heq, closedSecondQuad_eq_insert m, Set.ncard_insert_of_notMem hm1 (hfin.insert _),
    Set.ncard_insert_of_notMem hm0 hfin, hcard]
  omega

/-- For every $m \ge 2$, the shell count on `ι[range 1 ![⟨-1, -1⟩] \ {0}]` is
$2 m + 1 \ne 2 m - 1$. -/
theorem ncard_linfShell_inter_inv_range_neg_one_sub_I_ne {m : ℕ} (hm : 2 ≤ m) :
    {b : GaussianInt |
      b.linfNorm = (m : ℤ) ∧
        (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' (range 1 ![⟨-1, -1⟩] \ {0})}.ncard ≠ 2 * m - 1 := by
  rw [ncard_linfShell_inter_inv_range_neg_one_sub_I hm]; omega

/-! ### Uniform two-sided shell bounds for all regular prefixes -/

/-- **Interior range extension bridge**: if $b \in \mathbb{Z}[i] \setminus \{0\}$ satisfies
`b⁻¹ ∈ interior (range n a)`, then `Fin.snoc a b` is a regular prefix of length $n + 1$. -/
theorem isRegularPrefix_snoc_of_inv_mem_interior_range {n : ℕ} {a : Fin n → GaussianInt}
    {b : GaussianInt} (hb : b ≠ 0) (hmem : (b : ℂ)⁻¹ ∈ interior (range n a)) :
    IsRegularPrefix (n + 1) (Fin.snoc a b) := by
  have hbC : (b : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hb
  have hcont : ContinuousAt (fun w : ℂ ↦ (w + (b : ℂ))⁻¹) 0 :=
    ContinuousAt.inv₀ (continuousAt_id.add continuousAt_const) (by simpa using hbC)
  have hnhds : (fun w : ℂ ↦ (w + (b : ℂ))⁻¹) ⁻¹'
      (interior (range n a) \ {0}) ∈ 𝓝 (0 : ℂ) := by
    refine hcont.preimage_mem_nhds ?_
    rw [zero_add]
    exact (isOpen_interior.sdiff isClosed_singleton).mem_nhds ⟨hmem, inv_ne_zero hbC⟩
  have hsq : interior square ∈ 𝓝 (0 : ℂ) :=
    isOpen_interior.mem_nhds (by rw [interior_square, Complex.mem_reProdIm]; norm_num)
  obtain ⟨U, hUsub, hUopen, h0U⟩ := mem_nhds_iff.mp (Filter.inter_mem hsq hnhds)
  refine isRegularPrefix_iff_interior_range_nonempty.mpr ⟨0, mem_interior.mpr ?_⟩
  refine ⟨U, fun w hwU ↦ ?_, hUopen, h0U⟩
  have hw := hUsub hwU
  rw [range_snoc, mem_rangeStep_iff]
  exact ⟨interior_subset hw.1, interior_subset hw.2.1, hw.2.2⟩

private lemma rotated_openNegQuadrant_subset_interior_range_diff_zero {n : ℕ}
    {a : Fin n → GaussianInt} (k : Fin 4)
    (hk : (fun z : ℂ ↦ Complex.I ^ (k : ℕ) * z) '' interior (range 1 ![⟨-1, -1⟩]) ⊆
      interior (range n a)) :
    (fun z : ℂ ↦ Complex.I ^ (k : ℕ) * z) '' openNegQuadrant ⊆
      interior (range n a) ∩ {0}ᶜ := by
  rintro w ⟨z, hz, rfl⟩
  refine ⟨hk ⟨z, openNegQuadrant_subset_interior_range_neg_one_sub_I hz, rfl⟩,
    mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) fun hz0 ↦ ?_⟩
  have hlt := hz.2.1; rw [hz0, Complex.zero_re] at hlt; exact lt_irrefl 0 hlt

private lemma isTheta_atTop_nat_of_bounds {f : ℕ → ℕ}
    (hlo : ∀ m : ℕ, 2 ≤ m → 2 * m - 1 ≤ f m) (hhi : ∀ m : ℕ, 1 ≤ m → f m ≤ 8 * m) :
    (fun m : ℕ ↦ (f m : ℝ)) =Θ[atTop] fun m : ℕ ↦ (m : ℝ) := by
  refine ⟨IsBigO.of_bound 8 ?_, IsBigO.of_bound 1 ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hle : (f m : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast hhi m hm
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hle
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hle : (m : ℝ) ≤ (f m : ℝ) := by
      exact_mod_cast (show m ≤ 2 * m - 1 by omega).trans (hlo m hm)
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hle

/-- Uniform lower bound on `linfShell m ∩ ι[range n a \ {0}]` for any regular prefix `a`: for
every $m \ge 2$, the intersection has at least $2 m - 1$ elements. -/
theorem two_mul_sub_one_le_ncard_linfShell_inter_inv_range {n : ℕ} {a : Fin n → GaussianInt}
    (ha : IsRegularPrefix n a) {m : ℕ} (hm : 2 ≤ m) :
    2 * m - 1 ≤
      {b : GaussianInt |
        b.linfNorm = (m : ℤ) ∧ (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' (range n a \ {0})}.ncard := by
  obtain ⟨k, hk⟩ := exists_pow_I_mul_interior_range_subset ha
  have hsub_set : (fun z : ℂ ↦ Complex.I ^ (k : ℕ) * z) '' openNegQuadrant ⊆ range n a \ {0} :=
    fun w hw ↦
      let hw' := rotated_openNegQuadrant_subset_interior_range_diff_zero k hk hw
      ⟨interior_subset hw'.1, hw'.2⟩
  rw [← ncard_linfShell_inter_inv_pow_I_openNegQuadrant k hm]
  exact Set.ncard_le_ncard (fun b ⟨hb, z, hz, hzb⟩ ↦ ⟨hb, z, hsub_set hz, hzb⟩)
    ((finite_linfShell m).subset fun _ h ↦ h.1)

/-- Uniform upper bound on `linfShell m ∩ ι[range n a \ {0}]` for any prefix `a`: for every
$m \ge 1$, the intersection has at most $8 m$ elements. -/
theorem ncard_linfShell_inter_inv_range_le_eight_mul {n : ℕ} (a : Fin n → GaussianInt) {m : ℕ}
    (hm : 1 ≤ m) :
    {b : GaussianInt |
      b.linfNorm = (m : ℤ) ∧ (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' (range n a \ {0})}.ncard ≤ 8 * m := by
  rw [← ncard_linfShell hm]
  exact Set.ncard_le_ncard (fun _ h ↦ h.1) (finite_linfShell m)

/-- Asymptotic `Θ(m)` estimate on the shell count of `ι[range n a \ {0}]` for any regular prefix
`a` as $m \to \infty$. -/
theorem isTheta_ncard_linfShell_inter_inv_range {n : ℕ} {a : Fin n → GaussianInt}
    (ha : IsRegularPrefix n a) :
    (fun m : ℕ ↦
      (({b : GaussianInt |
          b.linfNorm = (m : ℤ) ∧ (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' (range n a \ {0})}.ncard :
          ℕ) : ℝ)) =Θ[atTop] fun m : ℕ ↦ (m : ℝ) :=
  isTheta_atTop_nat_of_bounds
    (fun _ hm ↦ two_mul_sub_one_le_ncard_linfShell_inter_inv_range ha hm)
    (fun _ hm ↦ ncard_linfShell_inter_inv_range_le_eight_mul a hm)

/-- Uniform lower bound on regular extensions in `linfShell m`: for every regular prefix `a` of
length `n` and every $m \ge 2$, at least $2 m - 1$ elements $b \in \mathrm{linfShell}\,m$ give
regular extensions `Fin.snoc a b`. -/
theorem two_mul_sub_one_le_ncard_linfShell_inter_regularChild {n : ℕ}
    {a : Fin n → GaussianInt} (ha : IsRegularPrefix n a) {m : ℕ} (hm : 2 ≤ m) :
    2 * m - 1 ≤
      {b : GaussianInt | b.linfNorm = (m : ℤ) ∧ IsRegularPrefix (n + 1) (Fin.snoc a b)}.ncard := by
  obtain ⟨k, hk⟩ := exists_pow_I_mul_interior_range_subset ha
  have hsub : {b : GaussianInt | b.linfNorm = (m : ℤ) ∧
      (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) ''
        ((fun z : ℂ ↦ Complex.I ^ (k : ℕ) * z) '' openNegQuadrant)} ⊆
      {b : GaussianInt | b.linfNorm = (m : ℤ) ∧ IsRegularPrefix (n + 1) (Fin.snoc a b)} := by
    rintro b ⟨hb_norm, w, hw, hwb⟩
    change w⁻¹ = (b : ℂ) at hwb
    have hb0 : b ≠ 0 := fun h ↦ by rw [h, GaussianInt.linfNorm_zero] at hb_norm; omega
    have hw' := rotated_openNegQuadrant_subset_interior_range_diff_zero k hk hw
    exact ⟨hb_norm, isRegularPrefix_snoc_of_inv_mem_interior_range hb0
      (by rw [← hwb, inv_inv]; exact hw'.1)⟩
  rw [← ncard_linfShell_inter_inv_pow_I_openNegQuadrant k hm]
  exact Set.ncard_le_ncard hsub ((finite_linfShell m).subset fun _ h ↦ h.1)

/-- Uniform upper bound on regular extensions in `linfShell m`: for every prefix `a` of length `n`
and every $m \ge 1$, at most $8 m$ elements $b \in \mathrm{linfShell}\,m$ give regular extensions
`Fin.snoc a b`. -/
theorem ncard_linfShell_inter_regularChild_le_eight_mul {n : ℕ} (a : Fin n → GaussianInt)
    {m : ℕ} (hm : 1 ≤ m) :
    {b : GaussianInt |
      b.linfNorm = (m : ℤ) ∧ IsRegularPrefix (n + 1) (Fin.snoc a b)}.ncard ≤ 8 * m := by
  rw [← ncard_linfShell hm]
  exact Set.ncard_le_ncard (fun _ h ↦ h.1) (finite_linfShell m)

/-- Asymptotic `Θ(m)` estimate on the count of regular children `Fin.snoc a b` in `linfShell m` for
any regular prefix `a` as $m \to \infty$. -/
theorem isTheta_ncard_linfShell_inter_regularChild {n : ℕ} {a : Fin n → GaussianInt}
    (ha : IsRegularPrefix n a) :
    (fun m : ℕ ↦
      (({b : GaussianInt |
          b.linfNorm = (m : ℤ) ∧ IsRegularPrefix (n + 1) (Fin.snoc a b)}.ncard : ℕ) : ℝ)) =Θ[atTop]
      fun m : ℕ ↦ (m : ℝ) :=
  isTheta_atTop_nat_of_bounds
    (fun _ hm ↦ two_mul_sub_one_le_ncard_linfShell_inter_regularChild ha hm)
    (fun _ hm ↦ ncard_linfShell_inter_regularChild_le_eight_mul a hm)

/-! ### Un-absoluted `max b.re b.im` counterexample -/

/-- With the literal un-absoluted quantity `max b.re b.im`, the shell intersection with
`ι[range 1 ![⟨-1, 1⟩] \ {0}]` is empty for every $m \ge 1$. -/
theorem max_re_im_inter_inv_range_neg_one_add_I_eq_empty {m : ℤ} (hm : 1 ≤ m) :
    {b : GaussianInt |
      max b.re b.im = m ∧
        (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' (range 1 ![⟨-1, 1⟩] \ {0})} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro b ⟨hmax, w, ⟨hw, hw0⟩, hwb⟩
  change w⁻¹ = (b : ℂ) at hwb
  have hw_inv : w = (b : ℂ)⁻¹ := by rw [← hwb, inv_inv]
  have hbC : (b : ℂ) ≠ 0 := fun h0 ↦ hw0 (by rw [hw_inv, h0, inv_zero]; rfl)
  rw [range_one_eq_inter] at hw
  have hdisks := hw.2
  simp only [mem_preimage, mem_inter_iff, mem_closedExterior_iff, mem_openExterior_iff,
    sub_neg_eq_add] at hdisks
  have hw_add_I : 1 ≤ ‖w + Complex.I‖ := by
    have := hdisks.1.1.1
    rwa [show w + ((⟨-1, 1⟩ : GaussianInt) : ℂ) + 1 = w + Complex.I by
      simp [GaussianInt.toComplex_def']; ring] at this
  have hw_sub_one : 1 ≤ ‖w - 1‖ := by
    have := hdisks.1.1.2
    rwa [show w + ((⟨-1, 1⟩ : GaussianInt) : ℂ) - Complex.I = w - 1 by
      simp [GaussianInt.toComplex_def']; ring] at this
  have hre : (b.re : ℝ) ≤ 1 / 2 := by
    have := (re_le_half_iff_le_norm_inv_sub_one hbC).mpr (by rwa [← hw_inv])
    rwa [← GaussianInt.intCast_re] at this
  have him : (b.im : ℝ) ≤ 1 / 2 := by
    have := (im_le_half_iff_le_norm_inv_add_I hbC).mpr (by rwa [← hw_inv])
    rwa [← GaussianInt.intCast_im] at this
  have hre_lt : b.re < 1 := by exact_mod_cast (show (b.re : ℝ) < 1 by linarith)
  have him_lt : b.im < 1 := by exact_mod_cast (show (b.im : ℝ) < 1 by linarith)
  omega

/-- The literal un-absoluted `max b.re b.im` shell count on `ι[range 1 ![⟨-1, 1⟩] \ {0}]` vanishes
identically for $m \ge 1$ and hence is not `Θ(m)`. -/
theorem not_isTheta_ncard_max_re_im_inter_inv_range :
    ¬ ((fun m : ℕ ↦
      (({b : GaussianInt |
          max b.re b.im = (m : ℤ) ∧
            (b : ℂ) ∈ (fun z : ℂ ↦ z⁻¹) '' (range 1 ![⟨-1, 1⟩] \ {0})}.ncard : ℕ) : ℝ)) =Θ[atTop]
      fun m : ℕ ↦ (m : ℝ)) := by
  intro htheta
  obtain ⟨c, hc⟩ := htheta.isBigO_symm.bound
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  set m : ℕ := max N 1
  have hm1 : 1 ≤ m := le_max_right N 1
  have hemp := max_re_im_inter_inv_range_neg_one_add_I_eq_empty
    (m := (m : ℤ)) (by exact_mod_cast hm1)
  have hle := hN m (le_max_left N 1)
  rw [hemp, Set.ncard_empty] at hle
  simp only [Nat.cast_zero, norm_zero, mul_zero, Real.norm_natCast] at hle
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  linarith

/-! ### Elementary telescoping bounds for $\sum_{m \ge M} m^{-3}$ -/

private lemma summable_inv_cube_tail (M : ℕ) :
    Summable (fun m : ℕ ↦ if M ≤ m then ((m : ℝ) ^ 3)⁻¹ else 0) :=
  (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)).of_nonneg_of_le
    (fun _ ↦ by split_ifs <;> positivity)
    (fun m ↦ by
      by_cases h : M ≤ m
      · simp only [h, ↓reduceIte, le_refl]
      · simp only [h, ↓reduceIte]; positivity)

private lemma inv_sq_sub_succ_le_three_mul_inv_cube {m : ℕ} (hm : 1 ≤ m) :
    (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ - (((m + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 3 * ((m : ℝ) ^ 3)⁻¹ := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 0 < ((m : ℝ) + 1) ^ 2 := by positivity
  have h2 : 0 < ((m : ℝ) + 2) ^ 2 := by positivity
  have h3 : 0 < (m : ℝ) ^ 3 := by positivity
  push_cast
  have hnum : 3 * ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) ^ 2 - (m : ℝ) ^ 3 * (2 * (m : ℝ) + 3) =
      (m : ℝ) ^ 4 + 15 * (m : ℝ) ^ 3 + 39 * (m : ℝ) ^ 2 + 36 * (m : ℝ) + 12 := by ring
  have hdiff : 3 * ((m : ℝ) ^ 3)⁻¹ - ((((m : ℝ) + 1) ^ 2)⁻¹ - (((m : ℝ) + 2) ^ 2)⁻¹) =
      (3 * ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) ^ 2 - (m : ℝ) ^ 3 * (2 * (m : ℝ) + 3)) /
        ((m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) ^ 2) := by
    field_simp [h1.ne', h2.ne', h3.ne']; ring
  have hpos : 0 ≤ 3 * ((m : ℝ) ^ 3)⁻¹ - ((((m : ℝ) + 1) ^ 2)⁻¹ - (((m : ℝ) + 2) ^ 2)⁻¹) := by
    rw [hdiff, hnum]; positivity
  linarith

private lemma inv_cube_le_pred_inv_sq_sub {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) ^ 3)⁻¹ ≤ (((m - 1 : ℕ) : ℝ) ^ 2)⁻¹ - ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast Nat.zero_le k
  have h1 : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
  have h2 : 0 < ((k : ℝ) + 2) ^ 2 := by positivity
  have h3 : 0 < ((k : ℝ) + 2) ^ 3 := by positivity
  rw [show k + 2 - 1 = k + 1 by omega]
  push_cast
  have hnum : ((k : ℝ) + 2) ^ 3 * (2 * (k : ℝ) + 3) - ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) ^ 2 =
      ((k : ℝ) + 2) ^ 2 * ((k : ℝ) ^ 2 + 5 * (k : ℝ) + 5) := by ring
  have hdiff : ((((k : ℝ) + 1) ^ 2)⁻¹ - (((k : ℝ) + 2) ^ 2)⁻¹) - (((k : ℝ) + 2) ^ 3)⁻¹ =
      (((k : ℝ) + 2) ^ 3 * (2 * (k : ℝ) + 3) - ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) ^ 2) /
        (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 2) ^ 3) := by
    field_simp [h1.ne', h2.ne', h3.ne']; ring
  have hpos : 0 ≤ ((((k : ℝ) + 1) ^ 2)⁻¹ - (((k : ℝ) + 2) ^ 2)⁻¹) - (((k : ℝ) + 2) ^ 3)⁻¹ := by
    rw [hdiff, hnum]; positivity
  linarith

private lemma tsum_inv_cube_tail_eq_shift (M : ℕ) :
    ∑' m : ℕ, (if M ≤ m then ((m : ℝ) ^ 3)⁻¹ else 0) =
      ∑' k : ℕ, (((M + k : ℕ) : ℝ) ^ 3)⁻¹ := by
  have hsplit := (summable_inv_cube_tail M).sum_add_tsum_nat_add M
  have hzero : ∑ i ∈ Finset.range M, (if M ≤ i then ((i : ℝ) ^ 3)⁻¹ else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp only [Finset.mem_range] at hi; exact ite_eq_right_iff.mpr fun h ↦ (by omega)
  rw [hzero, zero_add] at hsplit
  rw [← hsplit]
  exact tsum_congr fun k ↦ by
    rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_left M k)).elim, add_comm k M]

private lemma sum_inv_sq_sub_succ (M N : ℕ) :
    ∑ k ∈ Finset.range N,
      (((((M + k : ℕ) + 1 : ℕ) : ℝ) ^ 2)⁻¹ - ((((M + k : ℕ) + 2 : ℕ) : ℝ) ^ 2)⁻¹) =
      (((M : ℝ) + 1) ^ 2)⁻¹ - ((((M + N : ℕ) : ℝ) + 1) ^ 2)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **Elementary telescoping lower bound for cubic tails**: for every $M \ge 1$,
$\frac{1}{3 (M + 1)^2} \le \sum_{m \ge M} m^{-3}$. -/
theorem tsum_inv_cube_lower_bound {M : ℕ} (hM : 1 ≤ M) :
    (1 / 3 : ℝ) / ((M : ℝ) + 1) ^ 2 ≤
      ∑' m : ℕ, if M ≤ m then ((m : ℝ) ^ 3)⁻¹ else 0 := by
  rw [tsum_inv_cube_tail_eq_shift M]
  have hsum_shift : Summable (fun k : ℕ ↦ (((M + k : ℕ) : ℝ) ^ 3)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)).comp_injective (add_right_injective M)
  have htend := hsum_shift.hasSum.tendsto_sum_nat
  have htele : ∀ N : ℕ, (1 / 3 : ℝ) * ((((M : ℝ) + 1) ^ 2)⁻¹ -
      ((((M + N : ℕ) : ℝ) + 1) ^ 2)⁻¹) ≤
      ∑ k ∈ Finset.range N, (((M + k : ℕ) : ℝ) ^ 3)⁻¹ := fun N ↦ by
    have hsum_le : ∑ k ∈ Finset.range N,
        (((((M + k : ℕ) + 1 : ℕ) : ℝ) ^ 2)⁻¹ - ((((M + k : ℕ) + 2 : ℕ) : ℝ) ^ 2)⁻¹) ≤
        3 * ∑ k ∈ Finset.range N, (((M + k : ℕ) : ℝ) ^ 3)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ inv_sq_sub_succ_le_three_mul_inv_cube (by omega)
    rw [sum_inv_sq_sub_succ M N] at hsum_le; linarith
  have hzero : Tendsto (fun N : ℕ ↦ ((((M + N : ℕ) : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <| (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp <|
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (M + 1))).congr fun N ↦ by
        dsimp only [Function.comp_apply]; push_cast; ring
  have hlim : Tendsto (fun N : ℕ ↦ (1 / 3 : ℝ) * ((((M : ℝ) + 1) ^ 2)⁻¹ -
      ((((M + N : ℕ) : ℝ) + 1) ^ 2)⁻¹)) atTop (𝓝 ((1 / 3 : ℝ) / ((M : ℝ) + 1) ^ 2)) := by
    simpa [div_eq_mul_inv, sub_zero] using
      (tendsto_const_nhds (x := (1 / 3 : ℝ))).mul (tendsto_const_nhds.sub hzero)
  exact le_of_tendsto_of_tendsto hlim htend (Eventually.of_forall htele)

/-- **Exact telescoping upper bound for cubic tails**: for every $M \ge 2$,
$\sum_{m \ge M} m^{-3} \le (M - 1)^{-2}$. -/
theorem tsum_inv_cube_le_pred_inv_sq {M : ℕ} (hM : 2 ≤ M) :
    ∑' m : ℕ, (if M ≤ m then ((m : ℝ) ^ 3)⁻¹ else 0) ≤ (((M - 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  rw [tsum_inv_cube_tail_eq_shift M]
  have hsum_shift : Summable (fun k : ℕ ↦ (((M + k : ℕ) : ℝ) ^ 3)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)).comp_injective (add_right_injective M)
  refine hsum_shift.tsum_le_of_sum_range_le fun N ↦ ?_
  calc
    ∑ k ∈ Finset.range N, (((M + k : ℕ) : ℝ) ^ 3)⁻¹
      ≤ ∑ k ∈ Finset.range N,
          (((((M + k : ℕ) - 1 : ℕ) : ℝ) ^ 2)⁻¹ - (((M + k : ℕ) : ℝ) ^ 2)⁻¹) :=
        Finset.sum_le_sum fun k _ ↦ inv_cube_le_pred_inv_sq_sub (by omega)
    _ = (((M - 1 : ℕ) : ℝ) ^ 2)⁻¹ - ((((M - 1 + N : ℕ) : ℝ)) ^ 2)⁻¹ := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, show (M + N - 1 : ℕ) = M - 1 + N by omega,
            show (M - 1 + (N + 1) : ℕ) = M + N by omega]
          ring
    _ ≤ (((M - 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        have : 0 ≤ ((((M - 1 + N : ℕ) : ℝ)) ^ 2)⁻¹ := by positivity
        linarith

/-- **Elementary telescoping upper bound for cubic tails**: for every $M \ge 2$,
$\sum_{m \ge M} m^{-3} \le 4 / M^2$. -/
theorem tsum_inv_cube_upper_bound {M : ℕ} (hM : 2 ≤ M) :
    ∑' m : ℕ, (if M ≤ m then ((m : ℝ) ^ 3)⁻¹ else 0) ≤ 4 / (M : ℝ) ^ 2 := by
  have hpred : (M : ℝ) ≤ 2 * ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * (M - 1))
  have hpred_pos : 0 < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
  refine (tsum_inv_cube_le_pred_inv_sq hM).trans ?_
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end HurwitzContFract
