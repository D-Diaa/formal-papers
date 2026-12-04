module

public import TauCeti.Algebra.Bigraded.Stabilization

/-!
# Bigraded Alexander-Degree Invariants on Poincaré Series

This module defines (under standard Lean axioms) Alexander-degree invariants on bigraded Poincaré
series `TauCeti.Bigraded.Series` (reusing `TauCeti.Bigraded.totalDim` and
`TauCeti.Bigraded.euler`):

- `PaperLib.KnotTheory.FloerHomology.Bigraded.alexanderDim`: the Alexander-graded slice dimension
  summing `P.coeff (m, a)` over all Maslov gradings `m ∈ ℤ`.
- `PaperLib.KnotTheory.FloerHomology.Bigraded.maxAlexanderDegree`: the maximal supported
  Alexander degree valued in `WithBot ℤ` (with `⊥` on `0` so no totalized junk value arises).
- `PaperLib.KnotTheory.FloerHomology.Bigraded.topAlexanderDim`: the dimension in the top
  supported Alexander degree (`0` on `0`).

We establish their additive, monomial, Euler-characteristic, total-dimension, and
`⊗ W`-stabilization invariance APIs.

## Main definitions

- `PaperLib.KnotTheory.FloerHomology.Bigraded.alexanderDim`
- `PaperLib.KnotTheory.FloerHomology.Bigraded.maxAlexanderDegree`
- `PaperLib.KnotTheory.FloerHomology.Bigraded.topAlexanderDim`

## Main results

- `PaperLib.KnotTheory.FloerHomology.Bigraded.alexanderDim_eq_zero_iff`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.alexanderDim_pos_iff`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.alexanderDim_le_totalDim`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.sum_alexanderDim_eq_totalDim`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.abs_coeff_euler_le_alexanderDim`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.alexanderDim_mul_W`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.alexanderDim_eq_of_coeff_equiv`.
- `PaperLib.KnotTheory.FloerHomology.Bigraded.maxAlexanderDegree_eq_bot_iff`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.le_maxAlexanderDegree_of_alexanderDim_ne_zero`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.alexanderDim_eq_zero_of_gt_maxAlexanderDegree`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.maxAlexanderDegree_eq_coe_iff`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.maxAlexanderDegree_mul_W`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.maxAlexanderDegree_mul_W_pow`.
- `PaperLib.KnotTheory.FloerHomology.Bigraded.topAlexanderDim_eq_zero_iff`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.topAlexanderDim_pos_iff`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.topAlexanderDim_le_totalDim`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.totalDim_eq_one_iff`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.topAlexanderDim_eq_one_of_totalDim_eq_one`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.topAlexanderDim_mul_W`,
  `PaperLib.KnotTheory.FloerHomology.Bigraded.topAlexanderDim_mul_W_pow`.

## Implementation notes

- `PaperLib.KnotTheory.FloerHomology.Bigraded.maxAlexanderDegree` takes values in `WithBot ℤ`
  with value `⊥` on `0` so no totalized default arises; `topAlexanderDim 0 = 0`.

## References

- P. S. Ozsváth, A. I. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*,
  Mathematical Surveys and Monographs 208, American Mathematical Society, 2015,
  DOI: 10.1090/surv/208.
- C. Manolescu, P. Ozsváth, Z. Szabó, and D. Thurston, *On combinatorial link Floer homology*,
  Geometry & Topology 11 (2007), 2339–2412, DOI: 10.2140/gt.2007.11.2339.
-/

public section

namespace PaperLib.KnotTheory.FloerHomology.Bigraded

open TauCeti.Bigraded

open AddMonoidAlgebra

/-- The dimension of a bigraded Poincaré series `P` in Alexander grading `a`, obtained by summing
the coefficients `P.coeff (m, a)` over all Maslov gradings `m ∈ ℤ`. -/
noncomputable def alexanderDim (P : Series) (a : ℤ) : ℕ :=
  P.coeff.sum fun g c ↦ if g.2 = a then c else 0

/-- The zero bigraded Poincaré series has Alexander slice dimension `0` in every degree `a`. -/
@[simp]
theorem alexanderDim_zero (a : ℤ) : alexanderDim 0 a = 0 := by
  simp [alexanderDim]

/-- Alexander slice dimension is additive in the bigraded Poincaré series. -/
@[simp]
theorem alexanderDim_add (P Q : Series) (a : ℤ) :
    alexanderDim (P + Q) a = alexanderDim P a + alexanderDim Q a := by
  unfold alexanderDim
  rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · intro g; split_ifs <;> rfl
  · intro g b₁ b₂; split_ifs <;> simp

/-- Alexander slice dimension of a single bidegree term `single (m, a') r` at degree `a`. -/
@[simp]
theorem alexanderDim_single (m a' : ℤ) (r : ℕ) (a : ℤ) :
    alexanderDim (single (m, a') r) a = if a' = a then r else 0 := by
  unfold alexanderDim
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  split_ifs <;> rfl

/-- Alexander slice dimension of `single (m, a) r` at its own Alexander degree `a` equals `r`. -/
theorem alexanderDim_single_self (m a : ℤ) (r : ℕ) :
    alexanderDim (single (m, a) r) a = r := by
  simp

/-- The unit bigraded Poincaré series `1` has Alexander slice dimension `1` in degree `0` and `0`
elsewhere. -/
@[simp]
theorem alexanderDim_one (a : ℤ) :
    alexanderDim 1 a = if a = 0 then 1 else 0 := by
  rw [AddMonoidAlgebra.one_def]
  have h0 : (0 : ℤ × ℤ) = (0, 0) := rfl
  rw [h0, alexanderDim_single]
  by_cases ha : a = 0 <;> simp [ha, eq_comm]

/-- The Alexander-degree-`a` dimension vanishes if and only if every bidegree `(m, a)` has zero
coefficient. -/
theorem alexanderDim_eq_zero_iff (P : Series) (a : ℤ) :
    alexanderDim P a = 0 ↔ ∀ m : ℤ, P.coeff (m, a) = 0 := by
  unfold alexanderDim
  rw [Finsupp.sum, Finset.sum_eq_zero_iff]
  constructor
  · intro h m
    by_cases hmem : (m, a) ∈ P.coeff.support
    · simpa using h (m, a) hmem
    · exact Finsupp.notMem_support_iff.mp hmem
  · intro h g _
    split_ifs with hga
    · have : g = (g.1, a) := Prod.ext rfl hga
      rw [this]
      exact h g.1
    · rfl

/-- The Alexander-degree-`a` dimension is positive if and only if some bidegree `(m, a)` has
nonzero coefficient. -/
theorem alexanderDim_pos_iff (P : Series) (a : ℤ) :
    0 < alexanderDim P a ↔ ∃ m : ℤ, P.coeff (m, a) ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, alexanderDim_eq_zero_iff]
  push Not
  rfl

/-- Each Alexander slice dimension is bounded above by the total dimension. -/
theorem alexanderDim_le_totalDim (P : Series) (a : ℤ) :
    alexanderDim P a ≤ totalDim P := by
  unfold alexanderDim
  rw [totalDim_apply, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  split_ifs <;> omega

/-- Summing `alexanderDim P a` over all supported Alexander degrees recovers `totalDim P`. -/
theorem sum_alexanderDim_eq_totalDim (P : Series) :
    ∑ a ∈ P.coeff.support.image Prod.snd, alexanderDim P a = totalDim P := by
  classical
  unfold alexanderDim
  simp only [Finsupp.sum]
  rw [Finset.sum_comm, totalDim_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_image_of_mem _ hg]

/-- The absolute value of the `T^a` coefficient of `TauCeti.Bigraded.euler P` is at most
`alexanderDim P a`. -/
theorem abs_coeff_euler_le_alexanderDim (P : Series) (a : ℤ) :
    |(euler P).coeff a| ≤ (alexanderDim P a : ℤ) := by
  unfold alexanderDim
  rw [coeff_euler, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  calc
    |∑ g ∈ P.coeff.support, if g.2 = a then (g.1.negOnePow : ℤ) * ↑(P.coeff g) else 0|
      ≤ ∑ g ∈ P.coeff.support,
          |if g.2 = a then (g.1.negOnePow : ℤ) * ↑(P.coeff g) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ g ∈ P.coeff.support, ↑(if g.2 = a then P.coeff g else 0) := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        split_ifs with hga
        · rw [abs_mul, Int.abs_negOnePow, one_mul, Nat.abs_cast]
        · simp

private lemma W_eq : W = 1 + single (-1, -1) 1 := by
  ext g
  have h := coeff_mul_W 1 g
  rw [one_mul] at h
  rw [h, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
  congr 1
  simp only [Finsupp.single_apply]
  have hiff : (0 : ℤ × ℤ) = g + (1, 1) ↔ ((-1 : ℤ), (-1 : ℤ)) = g := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    omega
  simp [hiff]

/-- Tensoring with the stabilization factor `W` adds the Alexander-degree `a + 1` slice to the
Alexander-degree `a` slice. -/
theorem alexanderDim_mul_W (P : Series) (a : ℤ) :
    alexanderDim (P * W) a = alexanderDim P a + alexanderDim P (a + 1) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ =>
    rw [add_mul, alexanderDim_add, alexanderDim_add, alexanderDim_add, hP, hQ]; omega
  | single g r =>
    obtain ⟨m, a'⟩ := g
    rw [W_eq, mul_add, mul_one, alexanderDim_add, alexanderDim_single,
      AddMonoidAlgebra.single_mul_single, mul_one,
      show (m, a') + (-1, -1) = (m + -1, a' + -1) from rfl,
      alexanderDim_single, alexanderDim_single]
    split_ifs <;> omega

/-- Reindexing an Alexander slice along a bidegree equivalence `e : ℤ × ℤ ≃ ℤ × ℤ` matching
coefficients `Q.coeff g = P.coeff (e g)` and relating Alexander degrees `a` and `a'`. -/
theorem alexanderDim_eq_of_coeff_equiv {P Q : Series} (e : ℤ × ℤ ≃ ℤ × ℤ)
    (hcoeff : ∀ g : ℤ × ℤ, Q.coeff g = P.coeff (e g)) {a a' : ℤ}
    (hdeg : ∀ g : ℤ × ℤ, g.2 = a ↔ (e g).2 = a') :
    alexanderDim Q a = alexanderDim P a' := by
  classical
  have hsupp : Q.coeff.support = P.coeff.support.image e.symm := by
    ext g
    simp only [Finsupp.mem_support_iff, Finset.mem_image, hcoeff g]
    refine ⟨fun hg ↦ ⟨e g, by simpa using hg, e.symm_apply_apply g⟩, ?_⟩
    rintro ⟨g', hg', rfl⟩
    simpa using hg'
  unfold alexanderDim
  rw [Finsupp.sum, Finsupp.sum, hsupp, Finset.sum_image (fun _ _ _ _ h ↦ e.symm.injective h)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hg : Q.coeff (e.symm g) = P.coeff g := by
    simpa using hcoeff (e.symm g)
  have hdg : (e.symm g).2 = a ↔ g.2 = a' := by
    simpa using hdeg (e.symm g)
  simp only [hg, hdg]

/-- The maximal Alexander degree of a bigraded Poincaré series `P`, valued in `WithBot ℤ` so that
the zero series has `maxAlexanderDegree 0 = ⊥` with no totalized default value. -/
noncomputable def maxAlexanderDegree (P : Series) : WithBot ℤ :=
  (P.coeff.support.image Prod.snd).max

/-- The zero bigraded Poincaré series has maximal Alexander degree `⊥`. -/
@[simp]
theorem maxAlexanderDegree_zero : maxAlexanderDegree 0 = ⊥ := by
  simp [maxAlexanderDegree]

/-- A bigraded Poincaré series has maximal Alexander degree `⊥` if and only if it is `0`. -/
@[simp]
theorem maxAlexanderDegree_eq_bot_iff (P : Series) :
    maxAlexanderDegree P = ⊥ ↔ P = 0 := by
  unfold maxAlexanderDegree
  rw [Finset.max_eq_bot, Finset.image_eq_empty, Finsupp.support_eq_empty]
  exact ⟨fun h ↦ by ext g; simpa using DFunLike.congr_fun h g, fun h ↦ by subst h; rfl⟩

/-- A nonzero single bidegree term `single (m, a) r` has maximal Alexander degree `a`. -/
theorem maxAlexanderDegree_single {m a : ℤ} {r : ℕ} (hr : r ≠ 0) :
    maxAlexanderDegree (single (m, a) r) = (a : ℤ) := by
  unfold maxAlexanderDegree
  simp [AddMonoidAlgebra.coeff_single, Finsupp.support_single, hr]

/-- The unit bigraded Poincaré series `1` has maximal Alexander degree `0`. -/
@[simp]
theorem maxAlexanderDegree_one : maxAlexanderDegree 1 = (0 : ℤ) := by
  rw [AddMonoidAlgebra.one_def, show (0 : ℤ × ℤ) = (0, 0) from rfl]
  exact maxAlexanderDegree_single one_ne_zero

/-- The maximal Alexander degree of a sum is the supremum of the maximal Alexander degrees. -/
theorem maxAlexanderDegree_add (P Q : Series) :
    maxAlexanderDegree (P + Q) = maxAlexanderDegree P ⊔ maxAlexanderDegree Q := by
  classical
  have hsupp : (P + Q).coeff.support = P.coeff.support ∪ Q.coeff.support := by
    ext g
    simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finset.mem_union, ne_eq, Nat.add_eq_zero_iff, not_and_or]
  unfold maxAlexanderDegree
  rw [hsupp, Finset.image_union, Finset.max_union]

/-- Any nonzero coefficient in bidegree `(m, a)` bounds `maxAlexanderDegree P` from below by `a`. -/
theorem le_maxAlexanderDegree_of_coeff_ne_zero {P : Series} {m a : ℤ}
    (h : P.coeff (m, a) ≠ 0) :
    (a : WithBot ℤ) ≤ maxAlexanderDegree P := by
  unfold maxAlexanderDegree
  exact Finset.le_max (Finset.mem_image.mpr ⟨(m, a), Finsupp.mem_support_iff.mpr h, rfl⟩)

/-- Any nonzero Alexander slice in degree `a` bounds `maxAlexanderDegree P` from below by `a`. -/
theorem le_maxAlexanderDegree_of_alexanderDim_ne_zero {P : Series} {a : ℤ}
    (h : alexanderDim P a ≠ 0) :
    (a : WithBot ℤ) ≤ maxAlexanderDegree P := by
  obtain ⟨m, hm⟩ := (alexanderDim_pos_iff P a).mp (Nat.pos_of_ne_zero h)
  exact le_maxAlexanderDegree_of_coeff_ne_zero hm

/-- All Alexander slices strictly above `maxAlexanderDegree P` vanish. -/
theorem alexanderDim_eq_zero_of_gt_maxAlexanderDegree {P : Series} {a : ℤ}
    (h : maxAlexanderDegree P < (a : WithBot ℤ)) :
    alexanderDim P a = 0 := by
  by_contra hne
  exact not_le_of_gt h (le_maxAlexanderDegree_of_alexanderDim_ne_zero hne)

/-- If `maxAlexanderDegree P = a`, then the Alexander slice in degree `a` has positive dimension. -/
theorem alexanderDim_pos_of_maxAlexanderDegree_eq {P : Series} {a : ℤ}
    (h : maxAlexanderDegree P = (a : ℤ)) :
    0 < alexanderDim P a := by
  have hmem : a ∈ P.coeff.support.image Prod.snd := Finset.mem_of_max h
  obtain ⟨⟨m, a'⟩, hsupp, ha'⟩ := Finset.mem_image.mp hmem
  dsimp only at ha'
  rw [← ha']
  exact (alexanderDim_pos_iff P a').mpr ⟨m, Finsupp.mem_support_iff.mp hsupp⟩

/-- Characterization of `maxAlexanderDegree P = a`: the degree-`a` slice is nonzero and every
strictly higher Alexander slice vanishes. -/
theorem maxAlexanderDegree_eq_coe_iff {P : Series} {a : ℤ} :
    maxAlexanderDegree P = (a : ℤ) ↔
      alexanderDim P a ≠ 0 ∧ ∀ b : ℤ, a < b → alexanderDim P b = 0 := by
  constructor
  · intro h
    refine ⟨(alexanderDim_pos_of_maxAlexanderDegree_eq h).ne', fun b hb ↦ ?_⟩
    exact alexanderDim_eq_zero_of_gt_maxAlexanderDegree (h ▸ WithBot.coe_lt_coe.mpr hb)
  · rintro ⟨ha, hgt⟩
    apply le_antisymm
    · dsimp [maxAlexanderDegree]
      rw [Finset.max_le_iff]
      intro b hb
      obtain ⟨⟨m, b'⟩, hsupp, hb'⟩ := Finset.mem_image.mp hb
      dsimp only at hb'
      subst hb'
      by_contra hnot
      have hlt : a < b' := WithBot.coe_lt_coe.mp (lt_of_not_ge hnot)
      have hdim : alexanderDim P b' ≠ 0 :=
        ((alexanderDim_pos_iff P b').mpr ⟨m, Finsupp.mem_support_iff.mp hsupp⟩).ne'
      exact hdim (hgt b' hlt)
    · exact le_maxAlexanderDegree_of_alexanderDim_ne_zero ha

/-- Tensoring with the stabilization factor `W` preserves `maxAlexanderDegree`. -/
@[simp]
theorem maxAlexanderDegree_mul_W (P : Series) :
    maxAlexanderDegree (P * W) = maxAlexanderDegree P := by
  cases hdeg : maxAlexanderDegree P with
  | bot =>
    have hP : P = 0 := (maxAlexanderDegree_eq_bot_iff P).mp hdeg
    simp [hP]
  | coe a =>
    rw [maxAlexanderDegree_eq_coe_iff] at hdeg ⊢
    rcases hdeg with ⟨ha, hgt⟩
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rw [alexanderDim_mul_W, hgt (a + 1) (by omega), add_zero]
      exact ha
    · rw [alexanderDim_mul_W, hgt b hb, hgt (b + 1) (by omega)]

/-- Iterated `⊗ W`-stabilization preserves `maxAlexanderDegree`. -/
@[simp]
theorem maxAlexanderDegree_mul_W_pow (P : Series) (k : ℕ) :
    maxAlexanderDegree (P * W ^ k) = maxAlexanderDegree P := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, maxAlexanderDegree_mul_W, ih]

/-- The dimension of a bigraded Poincaré series `P` in its top supported Alexander degree, equal to
`0` when `P = 0`. -/
noncomputable def topAlexanderDim (P : Series) : ℕ :=
  match maxAlexanderDegree P with
  | ⊥ => 0
  | (a : ℤ) => alexanderDim P a

/-- The zero bigraded Poincaré series has top Alexander dimension `0`. -/
@[simp]
theorem topAlexanderDim_zero : topAlexanderDim 0 = 0 := by
  simp [topAlexanderDim]

/-- When `maxAlexanderDegree P = a`, `topAlexanderDim P` equals `alexanderDim P a`. -/
theorem topAlexanderDim_eq_alexanderDim_of_maxAlexanderDegree_eq {P : Series} {a : ℤ}
    (h : maxAlexanderDegree P = (a : ℤ)) :
    topAlexanderDim P = alexanderDim P a := by
  dsimp [topAlexanderDim]
  rw [h]

/-- The unit bigraded Poincaré series `1` has top Alexander dimension `1`. -/
@[simp]
theorem topAlexanderDim_one : topAlexanderDim 1 = 1 := by
  rw [topAlexanderDim_eq_alexanderDim_of_maxAlexanderDegree_eq maxAlexanderDegree_one,
    alexanderDim_one]
  simp

/-- A single bidegree term `single (m, a) r` has top Alexander dimension `r`. -/
@[simp]
theorem topAlexanderDim_single (m a : ℤ) (r : ℕ) :
    topAlexanderDim (single (m, a) r) = r := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [topAlexanderDim_eq_alexanderDim_of_maxAlexanderDegree_eq (maxAlexanderDegree_single hr),
      alexanderDim_single_self]

/-- Only the zero series has top Alexander dimension zero. -/
@[simp]
theorem topAlexanderDim_eq_zero_iff (P : Series) :
    topAlexanderDim P = 0 ↔ P = 0 := by
  cases hdeg : maxAlexanderDegree P with
  | bot => simp [(maxAlexanderDegree_eq_bot_iff P).mp hdeg]
  | coe a =>
    have hpos := alexanderDim_pos_of_maxAlexanderDegree_eq hdeg
    have hP : P ≠ 0 := fun h0 ↦ by rw [h0, maxAlexanderDegree_zero] at hdeg; cases hdeg
    rw [topAlexanderDim_eq_alexanderDim_of_maxAlexanderDegree_eq hdeg]
    exact ⟨fun h0 ↦ absurd h0 hpos.ne', fun h0 ↦ absurd h0 hP⟩

/-- The top Alexander dimension is positive if and only if the series is nonzero. -/
theorem topAlexanderDim_pos_iff (P : Series) :
    0 < topAlexanderDim P ↔ P ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, topAlexanderDim_eq_zero_iff]

/-- The top Alexander dimension is bounded above by the total dimension. -/
theorem topAlexanderDim_le_totalDim (P : Series) :
    topAlexanderDim P ≤ totalDim P := by
  cases hdeg : maxAlexanderDegree P with
  | bot =>
    dsimp [topAlexanderDim]
    rw [hdeg]
    exact Nat.zero_le _
  | coe a =>
    rw [topAlexanderDim_eq_alexanderDim_of_maxAlexanderDegree_eq hdeg]
    exact alexanderDim_le_totalDim P a

/-- A bigraded Poincaré series has total dimension `1` if and only if it is concentrated with
multiplicity `1` in a single bidegree `(m, a)`. -/
theorem totalDim_eq_one_iff (P : Series) :
    totalDim P = 1 ↔ ∃ m a : ℤ, P = single (m, a) 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨m, a, h⟩ ↦ h ▸ totalDim_single (m, a) 1⟩
  have hne : P ≠ 0 := fun h0 ↦ by simp [h0] at h
  have hsupp : P.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦
    hne (by ext g; simpa using DFunLike.congr_fun h0 g)
  obtain ⟨⟨m, a⟩, hmem⟩ := hsupp
  have hpos : 1 ≤ P.coeff (m, a) := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)
  have hsum : ∑ g ∈ P.coeff.support, P.coeff g = 1 := by
    simpa only [totalDim_apply, Finsupp.sum] using h
  have hsplit := Finset.add_sum_erase P.coeff.support (fun g ↦ P.coeff g) hmem
  have hval : P.coeff (m, a) = 1 := by omega
  have herase : ∑ g ∈ P.coeff.support.erase (m, a), P.coeff g = 0 := by omega
  refine ⟨m, a, ?_⟩
  ext g
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hg : (m, a) = g
  · subst hg; simp [hval]
  · simp only [hg, ↓reduceIte]
    by_cases hgm : g ∈ P.coeff.support
    · exact (Finset.sum_eq_zero_iff.mp herase) g (Finset.mem_erase.mpr ⟨Ne.symm hg, hgm⟩)
    · exact Finsupp.notMem_support_iff.mp hgm

/-- Any bigraded Poincaré series of total dimension `1` has top Alexander dimension `1`. -/
theorem topAlexanderDim_eq_one_of_totalDim_eq_one {P : Series} (h : totalDim P = 1) :
    topAlexanderDim P = 1 := by
  obtain ⟨m, a, rfl⟩ := (totalDim_eq_one_iff P).mp h
  exact topAlexanderDim_single m a 1

/-- Tensoring with the stabilization factor `W` preserves `topAlexanderDim`. -/
@[simp]
theorem topAlexanderDim_mul_W (P : Series) :
    topAlexanderDim (P * W) = topAlexanderDim P := by
  cases hdeg : maxAlexanderDegree P with
  | bot =>
    have hP : P = 0 := (maxAlexanderDegree_eq_bot_iff P).mp hdeg
    simp [hP]
  | coe a =>
    have hdegW : maxAlexanderDegree (P * W) = (a : ℤ) := by
      rw [maxAlexanderDegree_mul_W, hdeg]
    rw [topAlexanderDim_eq_alexanderDim_of_maxAlexanderDegree_eq hdegW,
      topAlexanderDim_eq_alexanderDim_of_maxAlexanderDegree_eq hdeg, alexanderDim_mul_W,
      ((maxAlexanderDegree_eq_coe_iff.mp hdeg).2 (a + 1) (by omega)), add_zero]

/-- Iterated `⊗ W`-stabilization preserves `topAlexanderDim`. -/
@[simp]
theorem topAlexanderDim_mul_W_pow (P : Series) (k : ℕ) :
    topAlexanderDim (P * W ^ k) = topAlexanderDim P := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, topAlexanderDim_mul_W, ih]

end PaperLib.KnotTheory.FloerHomology.Bigraded
