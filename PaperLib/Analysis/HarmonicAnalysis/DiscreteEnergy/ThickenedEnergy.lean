module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.MeanInequalities

/-!
# Discretized Additive 3-Energy and Euclidean Grid-Cube Decomposition

This module develops exact and thickened additive 3-energy in seminormed additive commutative
groups together with Euclidean $h$-grid cube discretization bounds:

1. **Thickened and exact 3-energy** (`PaperLib.Metric.thickenedThreeEnergy`,
   `PaperLib.Metric.exactThreeEnergy`):
   the count of additive 6-tuples $(p_0, \dots, p_5) \in P^6$ satisfying
   $\|p_0 + p_1 + p_2 - p_3 - p_4 - p_5\| \le r$ (respectively,
   $p_0 + p_1 + p_2 = p_3 + p_4 + p_5$), with monotonicity, zero-radius identification, exact
   triple-sum representation $\sum_q r_3(q)^2$, product equivalences, and cardinality bounds.
2. **Grid-cube decomposition** (`PaperLib.Metric.gridIndex`, `PaperLib.Metric.gridCenter`,
   `PaperLib.Metric.activeTripleCubes`, `PaperLib.Metric.tripleCubeCount`): Euclidean $h$-grid
   discretization of triple sums, center-distance bound $\frac{\sqrt{d}}{2} h$, the upper bound
   $\mathrm{E}_{3, r}(P) \le (2(\lceil r / h \rceil + 1) + 1)^d \sum_z m(z)^2$, and the
   Cauchy–Schwarz lower bound $(\# P)^6 / \# \mathcal{Q}_h(P) \le \mathrm{E}_{3, r}(P)$ for
   $\sqrt{d}\, h \le r$.

## Main definitions

- `PaperLib.Metric.exactThreeEnergy`, `PaperLib.Metric.thickenedThreeEnergy`.
- `PaperLib.Metric.gridIndex`, `PaperLib.Metric.gridCenter`,
  `PaperLib.Metric.activeTripleCubes`, `PaperLib.Metric.tripleCubeCount`.

## Main results

- `PaperLib.Metric.thickenedThreeEnergy_zero_eq_exactThreeEnergy`,
  `PaperLib.Metric.exactThreeEnergy_eq_sum_sq`,
  `PaperLib.Metric.thickenedThreeEnergy_le_card_pow_six`.
- `PaperLib.Metric.norm_sub_gridCenter_le`,
  `PaperLib.Metric.sum_tripleCubeCount_eq_card_cube`,
  `PaperLib.Metric.thickenedThreeEnergy_le_sum_tripleCubeCount_sq`,
  `PaperLib.Metric.card_pow_six_div_le_thickenedThreeEnergy`.

## References

- J. Bourgain, *On the Erdős–Volkmann and Katz–Tao ring conjectures*, Geom. Funct. Anal. 13
  (2003), 334–365 (DOI: 10.1007/s000390300008).
- J. Bourgain, *The discretized sum-product and projection theorems*, J. Anal. Math. 112 (2010),
  193–236 (DOI: 10.1007/s11854-010-0028-x).
- J. Bourgain and C. Demeter, *The proof of the $\ell^2$ Decoupling Conjecture*, Ann. of Math.
  (2) 182 (2015), 351–389 (DOI: 10.4007/annals.2015.182.1.9).
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces: Fractals and Rectifiability*,
  Cambridge University Press, 1995 (DOI: 10.1017/cbo9780511623813).
-/

public section

open Function Real Set
open scoped BigOperators

namespace PaperLib.Metric

/-! ### Exact and thickened additive 3-energy -/

section ThreeEnergy

variable {E : Type*}

/-- The exact additive 3-energy of a finite subset $P$ of an additive commutative monoid $E$:
the number of 6-tuples $(p_0, \dots, p_5) \in P^6$ satisfying
$p_0 + p_1 + p_2 = p_3 + p_4 + p_5$. -/
noncomputable def exactThreeEnergy [AddCommMonoid E] (P : Finset E) : ℕ :=
  @Finset.card (Fin 6 → E)
    (@Finset.filter (Fin 6 → E)
      (fun p ↦ p 0 + p 1 + p 2 = p 3 + p 4 + p 5)
      (Classical.decPred _)
      (Fintype.piFinset fun _ : Fin 6 ↦ P))

/-- Definitional unfolding of `PaperLib.Metric.exactThreeEnergy`. -/
lemma exactThreeEnergy_def [AddCommMonoid E] (P : Finset E) :
    exactThreeEnergy P =
      @Finset.card (Fin 6 → E)
        (@Finset.filter (Fin 6 → E)
          (fun p ↦ p 0 + p 1 + p 2 = p 3 + p 4 + p 5)
          (Classical.decPred _)
          (Fintype.piFinset fun _ : Fin 6 ↦ P)) := by
  rfl

/-- The thickened $(3, r)$-energy of a finite subset $P$ of a seminormed additive commutative
group $E$: the number of 6-tuples $(p_0, \dots, p_5) \in P^6$ satisfying
$\|p_0 + p_1 + p_2 - p_3 - p_4 - p_5\| \le r$. -/
noncomputable def thickenedThreeEnergy [SeminormedAddCommGroup E] (r : ℝ) (P : Finset E) : ℕ :=
  @Finset.card (Fin 6 → E)
    (@Finset.filter (Fin 6 → E)
      (fun p ↦ ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ r)
      (Classical.decPred _)
      (Fintype.piFinset fun _ : Fin 6 ↦ P))

/-- Definitional unfolding of `PaperLib.Metric.thickenedThreeEnergy`. -/
lemma thickenedThreeEnergy_def [SeminormedAddCommGroup E] (r : ℝ) (P : Finset E) :
    thickenedThreeEnergy r P =
      @Finset.card (Fin 6 → E)
        (@Finset.filter (Fin 6 → E)
          (fun p ↦ ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ r)
          (Classical.decPred _)
          (Fintype.piFinset fun _ : Fin 6 ↦ P)) := by
  rfl

/-- Equivalence between `Fin 6 → α` and the nested Cartesian product of two triples
`(α × α × α) × (α × α × α)`. -/
private def finSixEquivTripleProd (α : Type*) :
    (Fin 6 → α) ≃ (α × α × α) × (α × α × α) where
  toFun p := ((p 0, p 1, p 2), (p 3, p 4, p 5))
  invFun q i :=
    match i with
    | ⟨0, _⟩ => q.1.1
    | ⟨1, _⟩ => q.1.2.1
    | ⟨2, _⟩ => q.1.2.2
    | ⟨3, _⟩ => q.2.1
    | ⟨4, _⟩ => q.2.2.1
    | ⟨5, _⟩ => q.2.2.2
  left_inv p := by
    ext i
    fin_cases i <;> rfl
  right_inv q := by
    rcases q with ⟨⟨a, b, c⟩, ⟨d, e, f⟩⟩
    rfl

private lemma mem_piFinset_fin6_iff {α : Type*} {P : Finset α} {p : Fin 6 → α} :
    p ∈ Fintype.piFinset (fun _ : Fin 6 ↦ P) ↔
      p 0 ∈ P ∧ p 1 ∈ P ∧ p 2 ∈ P ∧ p 3 ∈ P ∧ p 4 ∈ P ∧ p 5 ∈ P := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
    fin_cases i <;> assumption

/-- Characterization of `PaperLib.Metric.exactThreeEnergy` as the cardinality of filtered pairs of
triples in `(P ×ˢ P ×ˢ P) ×ˢ (P ×ˢ P ×ˢ P)`. -/
theorem exactThreeEnergy_eq_card_prod [AddCommMonoid E] [DecidableEq E] (P : Finset E) :
    exactThreeEnergy P =
      (((P ×ˢ P ×ˢ P) ×ˢ (P ×ˢ P ×ˢ P)).filter fun q ↦
        q.1.1 + q.1.2.1 + q.1.2.2 = q.2.1 + q.2.2.1 + q.2.2.2).card := by
  classical
  rw [exactThreeEnergy_def]
  refine Finset.card_bij (fun p _ ↦ finSixEquivTripleProd E p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, mem_piFinset_fin6_iff, Finset.mem_product] at hp ⊢
    rcases hp with ⟨⟨h0, h1, h2, h3, h4, h5⟩, heq⟩
    exact ⟨⟨⟨h0, h1, h2⟩, ⟨h3, h4, h5⟩⟩, heq⟩
  · intro p₁ _ p₂ _ h
    exact (finSixEquivTripleProd E).injective h
  · intro q hq
    refine ⟨(finSixEquivTripleProd E).symm q, ?_, (finSixEquivTripleProd E).apply_symm_apply q⟩
    rcases q with ⟨⟨a, b, c⟩, ⟨d, e, f⟩⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    simp only [Finset.mem_filter, mem_piFinset_fin6_iff, finSixEquivTripleProd,
      Equiv.coe_fn_symm_mk]
    exact ⟨⟨hq.1.1.1, hq.1.1.2.1, hq.1.1.2.2, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2⟩, hq.2⟩

/-- Characterization of `PaperLib.Metric.thickenedThreeEnergy` as the cardinality of filtered pairs
of triples in `(P ×ˢ P ×ˢ P) ×ˢ (P ×ˢ P ×ˢ P)`. -/
theorem thickenedThreeEnergy_eq_card_prod [SeminormedAddCommGroup E] (r : ℝ) (P : Finset E) :
    thickenedThreeEnergy r P =
      @Finset.card ((E × E × E) × (E × E × E))
        (@Finset.filter ((E × E × E) × (E × E × E))
          (fun q ↦ ‖(q.1.1 + q.1.2.1 + q.1.2.2) - (q.2.1 + q.2.2.1 + q.2.2.2)‖ ≤ r)
          (Classical.decPred _)
          ((P ×ˢ P ×ˢ P) ×ˢ (P ×ˢ P ×ˢ P))) := by
  classical
  rw [thickenedThreeEnergy_def]
  refine Finset.card_bij (fun p _ ↦ finSixEquivTripleProd E p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, mem_piFinset_fin6_iff, Finset.mem_product] at hp ⊢
    rcases hp with ⟨⟨h0, h1, h2, h3, h4, h5⟩, hle⟩
    refine ⟨⟨⟨h0, h1, h2⟩, ⟨h3, h4, h5⟩⟩, ?_⟩
    simpa only [sub_add_eq_sub_sub, finSixEquivTripleProd, Equiv.coe_fn_mk] using hle
  · intro p₁ _ p₂ _ h
    exact (finSixEquivTripleProd E).injective h
  · intro q hq
    refine ⟨(finSixEquivTripleProd E).symm q, ?_, (finSixEquivTripleProd E).apply_symm_apply q⟩
    rcases q with ⟨⟨a, b, c⟩, ⟨d, e, f⟩⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    simp only [Finset.mem_filter, mem_piFinset_fin6_iff, finSixEquivTripleProd,
      Equiv.coe_fn_symm_mk]
    refine ⟨⟨hq.1.1.1, hq.1.1.2.1, hq.1.1.2.2, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2⟩, ?_⟩
    simpa only [sub_add_eq_sub_sub] using hq.2

@[simp, grind =]
lemma exactThreeEnergy_empty [AddCommMonoid E] : exactThreeEnergy (∅ : Finset E) = 0 := by
  classical
  rw [exactThreeEnergy_def]
  have hpi : Fintype.piFinset (fun _ : Fin 6 ↦ (∅ : Finset E)) = ∅ := by
    ext p
    simp
  simp [hpi]

@[simp, grind =]
lemma thickenedThreeEnergy_empty [SeminormedAddCommGroup E] (r : ℝ) :
    thickenedThreeEnergy r (∅ : Finset E) = 0 := by
  classical
  rw [thickenedThreeEnergy_def]
  have hpi : Fintype.piFinset (fun _ : Fin 6 ↦ (∅ : Finset E)) = ∅ := by
    ext p
    simp
  simp [hpi]

@[simp, grind =]
lemma exactThreeEnergy_singleton [AddCommMonoid E] (x : E) :
    exactThreeEnergy ({x} : Finset E) = 1 := by
  classical
  rw [exactThreeEnergy_def]
  have hpi : Fintype.piFinset (fun _ : Fin 6 ↦ ({x} : Finset E)) = {fun _ ↦ x} := by
    ext p
    simp only [Fintype.mem_piFinset, Finset.mem_singleton, funext_iff]
  rw [hpi, Finset.filter_singleton]
  simp

/-- The thickened 3-energy of a singleton is `1` when `0 ≤ r` and `0` when `r < 0`. -/
@[simp, grind =]
lemma thickenedThreeEnergy_singleton [SeminormedAddCommGroup E] (r : ℝ) (x : E) :
    thickenedThreeEnergy r ({x} : Finset E) = if 0 ≤ r then 1 else 0 := by
  classical
  rw [thickenedThreeEnergy_def]
  have hpi : Fintype.piFinset (fun _ : Fin 6 ↦ ({x} : Finset E)) = {fun _ ↦ x} := by
    ext p
    simp only [Fintype.mem_piFinset, Finset.mem_singleton, funext_iff]
  rw [hpi, Finset.filter_singleton]
  by_cases hr : 0 ≤ r <;> simp [hr]

/-- For negative radius `r < 0`, the thickened 3-energy vanishes identically. -/
lemma thickenedThreeEnergy_of_neg [SeminormedAddCommGroup E] {r : ℝ} (hr : r < 0) (P : Finset E) :
    thickenedThreeEnergy r P = 0 := by
  classical
  rw [thickenedThreeEnergy_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  exact not_le_of_gt (hr.trans_le (norm_nonneg _))

/-- Monotonicity of `PaperLib.Metric.thickenedThreeEnergy` in the radius parameter `r`. -/
theorem thickenedThreeEnergy_mono_radius [SeminormedAddCommGroup E] {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (P : Finset E) :
    thickenedThreeEnergy r₁ P ≤ thickenedThreeEnergy r₂ P := by
  classical
  rw [thickenedThreeEnergy_def, thickenedThreeEnergy_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.trans hr⟩

/-- Monotonicity of `PaperLib.Metric.thickenedThreeEnergy` under finite-set inclusion `P ⊆ Q`. -/
theorem thickenedThreeEnergy_mono_finset [SeminormedAddCommGroup E] (r : ℝ) {P Q : Finset E}
    (hPQ : P ⊆ Q) :
    thickenedThreeEnergy r P ≤ thickenedThreeEnergy r Q := by
  classical
  rw [thickenedThreeEnergy_def, thickenedThreeEnergy_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Fintype.mem_piFinset] at hp ⊢
  exact ⟨fun i ↦ hPQ (hp.1 i), hp.2⟩

/-- Monotonicity of `PaperLib.Metric.exactThreeEnergy` under finite-set inclusion `P ⊆ Q`. -/
theorem exactThreeEnergy_mono_finset [AddCommMonoid E] {P Q : Finset E} (hPQ : P ⊆ Q) :
    exactThreeEnergy P ≤ exactThreeEnergy Q := by
  classical
  rw [exactThreeEnergy_def, exactThreeEnergy_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Fintype.mem_piFinset] at hp ⊢
  exact ⟨fun i ↦ hPQ (hp.1 i), hp.2⟩

/-- On any normed additive commutative group, zero-radius thickened 3-energy equals exact
3-energy. -/
@[simp, grind =]
theorem thickenedThreeEnergy_zero_eq_exactThreeEnergy [NormedAddCommGroup E] (P : Finset E) :
    thickenedThreeEnergy 0 P = exactThreeEnergy P := by
  classical
  rw [thickenedThreeEnergy_def, exactThreeEnergy_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  have hiff : ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ 0 ↔
      p 0 + p 1 + p 2 = p 3 + p 4 + p 5 := by
    rw [norm_le_zero_iff]
    have hsub : p 0 + p 1 + p 2 - p 3 - p 4 - p 5 =
        (p 0 + p 1 + p 2) - (p 3 + p 4 + p 5) := by abel
    rw [hsub, sub_eq_zero]
  exact hiff

/-- On any seminormed additive commutative group, exact 3-energy is at most thickened 3-energy
at every nonnegative radius `0 ≤ r`. -/
theorem exactThreeEnergy_le_thickenedThreeEnergy [SeminormedAddCommGroup E] {r : ℝ} (hr : 0 ≤ r)
    (P : Finset E) :
    exactThreeEnergy P ≤ thickenedThreeEnergy r P := by
  classical
  rw [exactThreeEnergy_def, thickenedThreeEnergy_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, ?_⟩
  have hsub : p 0 + p 1 + p 2 - p 3 - p 4 - p 5 = (p 0 + p 1 + p 2) - (p 3 + p 4 + p 5) := by abel
  rw [hsub, hp.2, sub_self, norm_zero]
  exact hr

/-- Trivial upper bound `thickenedThreeEnergy r P ≤ P.card ^ 6`. -/
theorem thickenedThreeEnergy_le_card_pow_six [SeminormedAddCommGroup E] (r : ℝ) (P : Finset E) :
    thickenedThreeEnergy r P ≤ P.card ^ 6 := by
  classical
  rw [thickenedThreeEnergy_def]
  calc
    (@Finset.filter (Fin 6 → E) (fun p ↦ ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ r)
        (Classical.decPred _) (Fintype.piFinset fun _ : Fin 6 ↦ P)).card
      ≤ (Fintype.piFinset fun _ : Fin 6 ↦ P).card := Finset.card_filter_le _ _
    _ = P.card ^ 6 := by simp [Fintype.card_piFinset]

/-- Trivial upper bound `exactThreeEnergy P ≤ P.card ^ 6`. -/
theorem exactThreeEnergy_le_card_pow_six [AddCommMonoid E] (P : Finset E) :
    exactThreeEnergy P ≤ P.card ^ 6 := by
  classical
  rw [exactThreeEnergy_def]
  calc
    (@Finset.filter (Fin 6 → E) (fun p ↦ p 0 + p 1 + p 2 = p 3 + p 4 + p 5)
        (Classical.decPred _) (Fintype.piFinset fun _ : Fin 6 ↦ P)).card
      ≤ (Fintype.piFinset fun _ : Fin 6 ↦ P).card := Finset.card_filter_le _ _
    _ = P.card ^ 6 := by simp [Fintype.card_piFinset]

/-- Representation of exact 3-energy as the sum of squares of triple-sum multiplicities over
the triple sumset `(P ×ˢ P ×ˢ P).image (fun t ↦ t.1 + t.2.1 + t.2.2)`. -/
theorem exactThreeEnergy_eq_sum_sq [AddCommMonoid E] [DecidableEq E] (P : Finset E) :
    exactThreeEnergy P =
      ∑ q ∈ (P ×ˢ P ×ˢ P).image (fun t ↦ t.1 + t.2.1 + t.2.2),
        ((P ×ˢ P ×ˢ P).filter fun t ↦ t.1 + t.2.1 + t.2.2 = q).card ^ 2 := by
  rw [exactThreeEnergy_eq_card_prod]
  let T : Finset (E × E × E) := P ×ˢ P ×ˢ P
  let f : E × E × E → E := fun t ↦ t.1 + t.2.1 + t.2.2
  have hpart :
      ((T ×ˢ T).filter fun q ↦ f q.1 = f q.2) =
        (T.image f).biUnion fun q ↦ (T.filter fun t ↦ f t = q) ×ˢ (T.filter fun t ↦ f t = q) := by
    ext ⟨t₁, t₂⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨ht₁, ht₂⟩, heq⟩
      exact ⟨f t₁, ⟨t₁, ht₁, rfl⟩, ⟨ht₁, rfl⟩, ⟨ht₂, heq.symm⟩⟩
    · rintro ⟨q, -, ⟨ht₁, h1⟩, ⟨ht₂, h2⟩⟩
      exact ⟨⟨ht₁, ht₂⟩, h1.trans h2.symm⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.card_product, sq]
  · intro q₁ _ q₂ _ hne
    refine Finset.disjoint_left.mpr fun ⟨t₁, t₂⟩ h1 h2 ↦ ?_
    simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
    exact hne (h1.1.2.symm.trans h2.1.2)

end ThreeEnergy

/-! ### Grid-cube decomposition in Euclidean space -/

section GridCubes

variable {d : ℕ}

/-- Coordinatewise integer grid index of $x \in \mathbb{R}^d$ at mesh size $h$, mapping each
coordinate $i \in \mathrm{Fin}\, d$ to $\lfloor x_i / h \rfloor$. -/
noncomputable def gridIndex (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i ↦ ⌊x i / h⌋

/-- Definitional unfolding of `PaperLib.Metric.gridIndex`. -/
lemma gridIndex_def (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gridIndex h x = fun i ↦ ⌊x i / h⌋ := by
  rfl

/-- Coordinatewise evaluation of `PaperLib.Metric.gridIndex`. -/
@[grind =]
lemma gridIndex_apply (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gridIndex h x i = ⌊x i / h⌋ := by
  rfl

/-- Center of the $h$-grid cube indexed by $z : \mathrm{Fin}\, d \to \mathbb{Z}$, with $i$-th
coordinate $(z_i + 1/2) h$. -/
noncomputable def gridCenter (h : ℝ) (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ ((z i : ℝ) + 1 / 2) * h)

/-- Definitional unfolding of `PaperLib.Metric.gridCenter`. -/
lemma gridCenter_def (h : ℝ) (z : Fin d → ℤ) :
    gridCenter h z = WithLp.toLp 2 (fun i ↦ ((z i : ℝ) + 1 / 2) * h) := by
  rfl

/-- Coordinatewise evaluation of `PaperLib.Metric.gridCenter`. -/
@[grind =]
lemma gridCenter_apply (h : ℝ) (z : Fin d → ℤ) (i : Fin d) :
    gridCenter h z i = ((z i : ℝ) + 1 / 2) * h := by
  rfl

/-- The finite set of $h$-grid cube indices occupied by triple sums $p_1 + p_2 + p_3$ with
$p_1, p_2, p_3 \in P$. -/
noncomputable def activeTripleCubes (h : ℝ) (P : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (Fin d → ℤ) :=
  (P ×ˢ P ×ˢ P).image fun p ↦ gridIndex h (p.1 + p.2.1 + p.2.2)

/-- Definitional unfolding of `PaperLib.Metric.activeTripleCubes`. -/
lemma activeTripleCubes_def (h : ℝ) (P : Finset (EuclideanSpace ℝ (Fin d))) :
    activeTripleCubes h P = (P ×ˢ P ×ˢ P).image fun p ↦ gridIndex h (p.1 + p.2.1 + p.2.2) := by
  rfl

/-- Number of ordered triples $(p_1, p_2, p_3) \in P^3$ whose sum lands in the $h$-grid cube
indexed by $z : \mathrm{Fin}\, d \to \mathbb{Z}$. -/
noncomputable def tripleCubeCount (h : ℝ) (P : Finset (EuclideanSpace ℝ (Fin d)))
    (z : Fin d → ℤ) : ℕ :=
  ((P ×ˢ P ×ˢ P).filter fun p ↦ gridIndex h (p.1 + p.2.1 + p.2.2) = z).card

/-- Definitional unfolding of `PaperLib.Metric.tripleCubeCount`. -/
lemma tripleCubeCount_def (h : ℝ) (P : Finset (EuclideanSpace ℝ (Fin d))) (z : Fin d → ℤ) :
    tripleCubeCount h P z =
      ((P ×ˢ P ×ˢ P).filter fun p ↦ gridIndex h (p.1 + p.2.1 + p.2.2) = z).card := by
  rfl

/-- Every point $x \in \mathbb{R}^d$ in the $h$-grid cube indexed by $z$ (with $h > 0$) lies at
Euclidean distance at most $\frac{\sqrt{d}}{2} h$ from `gridCenter h z`. -/
theorem norm_sub_gridCenter_le {h : ℝ} (hh : 0 < h) {x : EuclideanSpace ℝ (Fin d)}
    {z : Fin d → ℤ} (hz : gridIndex h x = z) :
    ‖x - gridCenter h z‖ ≤ (Real.sqrt d / 2) * h := by
  have hcoord : ∀ i : Fin d, |x i - gridCenter h z i| ≤ h / 2 := by
    intro i
    have hzi : ⌊x i / h⌋ = z i := congrFun hz i
    have hlo : (z i : ℝ) ≤ x i / h := by
      rw [← hzi]
      exact Int.floor_le (x i / h)
    have hhi : x i / h < (z i : ℝ) + 1 := by
      rw [← hzi]
      exact Int.lt_floor_add_one (x i / h)
    have hlo' : (z i : ℝ) * h ≤ x i := (le_div_iff₀ hh).mp hlo
    have hhi' : x i < ((z i : ℝ) + 1) * h := (div_lt_iff₀ hh).mp hhi
    rw [gridCenter_apply, abs_le]
    constructor <;> linarith
  have hsq : ‖x - gridCenter h z‖ ^ 2 ≤ ((Real.sqrt d / 2) * h) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin d, ‖(x - gridCenter h z) i‖ ^ 2
        = ∑ i : Fin d, |x i - gridCenter h z i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin d, (h / 2) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (d : ℝ) * (h / 2) ^ 2 := by
          simp
      _ = ((Real.sqrt d / 2) * h) ^ 2 := by
          have hsqd : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
          ring_nf
          rw [hsqd]
          ring
  have hrhs : 0 ≤ (Real.sqrt d / 2) * h := by positivity
  nlinarith [norm_nonneg (x - gridCenter h z)]

/-- The sum of `tripleCubeCount h P z` over all active $h$-grid cubes $z$ equals $(\# P)^3$. -/
theorem sum_tripleCubeCount_eq_card_cube (h : ℝ) (P : Finset (EuclideanSpace ℝ (Fin d))) :
    ∑ z ∈ activeTripleCubes h P, tripleCubeCount h P z = P.card ^ 3 := by
  let T := P ×ˢ P ×ˢ P
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      (Fin d → ℤ) :=
    fun p ↦ gridIndex h (p.1 + p.2.1 + p.2.2)
  have hsum :
      ∑ z ∈ T.image f, (T.filter fun p ↦ f p = z).card = T.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨f p, ⟨p, hp, rfl⟩, hp, rfl⟩⟩
    · intro z₁ _ z₂ _ hne
      refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hT : T.card = P.card ^ 3 := by
    simp only [T, Finset.card_product]
    ring
  rw [activeTripleCubes_def]
  simpa only [tripleCubeCount_def, hT] using hsum

/-- **Grid-cube upper bound for thickened 3-energy**: for any mesh size $h > 0$, radius
$r \in \mathbb{R}$, and $M := \lceil r / h \rceil + 1$, every thickened additive 6-tuple pairs two
triple sums whose cube indices differ by at most $M$ in every coordinate, yielding
$\mathrm{E}_{3, r}(P) \le (2M + 1)^d \sum_{z \in \mathcal{Q}_h(P)} m_h(P, z)^2$. -/
theorem thickenedThreeEnergy_le_sum_tripleCubeCount_sq {h : ℝ} (hh : 0 < h) (r : ℝ)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    (thickenedThreeEnergy r P : ℝ) ≤
      (((2 * (⌈r / h⌉₊ + 1) + 1 : ℕ) ^ d : ℕ) : ℝ) *
        ∑ z ∈ activeTripleCubes h P, (tripleCubeCount h P z : ℝ) ^ 2 := by
  classical
  set M : ℕ := ⌈r / h⌉₊ + 1
  set Q : Finset (Fin d → ℤ) := activeTripleCubes h P
  set T := P ×ˢ P ×ˢ P
  let idx : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      (Fin d → ℤ) :=
    fun p ↦ gridIndex h (p.1 + p.2.1 + p.2.2)
  let offsets : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M
  have hoff_card : offsets.card = (2 * M + 1) ^ d := by
    have hIcc : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
      rw [Int.card_Icc]
      omega
    simp [offsets, Fintype.card_piFinset, hIcc]
  have hclose : ∀ {x y : EuclideanSpace ℝ (Fin d)}, ‖x - y‖ ≤ r →
      gridIndex h x - gridIndex h y ∈ offsets := by
    intro x y hxy
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hcoord : |x i - y i| ≤ r := by
      have h1 : ‖(x - y) i‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
      simpa [Real.norm_eq_abs] using h1.trans hxy
    have hdiv : |x i / h - y i / h| ≤ r / h := by
      rw [← sub_div, abs_div, abs_of_pos hh]
      exact div_le_div_of_nonneg_right hcoord hh.le
    have hceil : r / h ≤ (⌈r / h⌉₊ : ℝ) := Nat.le_ceil (r / h)
    have hx_lo : (⌊x i / h⌋ : ℝ) ≤ x i / h := Int.floor_le _
    have hx_hi : x i / h < (⌊x i / h⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hy_lo : (⌊y i / h⌋ : ℝ) ≤ y i / h := Int.floor_le _
    have hy_hi : y i / h < (⌊y i / h⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiff_abs : |(⌊x i / h⌋ : ℝ) - (⌊y i / h⌋ : ℝ)| < (M : ℝ) := by
      rw [abs_lt]
      have h1 : x i / h - y i / h ≤ (⌈r / h⌉₊ : ℝ) := (le_abs_self _).trans (hdiv.trans hceil)
      have h2 : -(⌈r / h⌉₊ : ℝ) ≤ x i / h - y i / h :=
        neg_le_of_abs_le (hdiv.trans hceil)
      have hM : (M : ℝ) = (⌈r / h⌉₊ : ℝ) + 1 := by
        simp only [M, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith
    have hcast : |((gridIndex h x - gridIndex h y) i : ℝ)| ≤ (M : ℝ) := by
      simpa [Pi.sub_apply, gridIndex_apply] using hdiff_abs.le
    have hint : |(gridIndex h x - gridIndex h y) i| ≤ (M : ℤ) := by
      exact_mod_cast hcast
    exact abs_le.mp hint
  have hsub_sets :
      (@Finset.filter ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (fun q ↦ ‖(q.1.1 + q.1.2.1 + q.1.2.2) - (q.2.1 + q.2.2.1 + q.2.2.2)‖ ≤ r)
        (Classical.decPred _) (T ×ˢ T)) ⊆
      offsets.biUnion fun u ↦ Q.biUnion fun z ↦
        (T.filter fun t ↦ idx t = z + u) ×ˢ (T.filter fun t ↦ idx t = z) := by
    intro ⟨t₁, t₂⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter]
    refine ⟨idx t₁ - idx t₂, hclose hq.2, idx t₂, ?_, ⟨hq.1.1, by abel⟩, ⟨hq.1.2, rfl⟩⟩
    exact Finset.mem_image.mpr ⟨t₂, hq.1.2, rfl⟩
  have hnat :
      thickenedThreeEnergy r P ≤
        ∑ u ∈ offsets, ∑ z ∈ Q, tripleCubeCount h P (z + u) * tripleCubeCount h P z := by
    rw [thickenedThreeEnergy_eq_card_prod]
    calc
      _ ≤ (offsets.biUnion fun u ↦ Q.biUnion fun z ↦
            (T.filter fun t ↦ idx t = z + u) ×ˢ (T.filter fun t ↦ idx t = z)).card :=
        Finset.card_le_card hsub_sets
      _ ≤ ∑ u ∈ offsets, (Q.biUnion fun z ↦
            (T.filter fun t ↦ idx t = z + u) ×ˢ (T.filter fun t ↦ idx t = z)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ u ∈ offsets, ∑ z ∈ Q,
            ((T.filter fun t ↦ idx t = z + u) ×ˢ (T.filter fun t ↦ idx t = z)).card := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.card_biUnion_le
      _ = ∑ u ∈ offsets, ∑ z ∈ Q, tripleCubeCount h P (z + u) * tripleCubeCount h P z := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.card_product, tripleCubeCount_def, tripleCubeCount_def]
  have hreal :
      (thickenedThreeEnergy r P : ℝ) ≤
        ∑ u ∈ offsets, ∑ z ∈ Q,
          (tripleCubeCount h P (z + u) : ℝ) * (tripleCubeCount h P z : ℝ) := by
    exact_mod_cast hnat
  have hzero_out : ∀ w : Fin d → ℤ, w ∉ Q → tripleCubeCount h P w = 0 := by
    intro w hw
    rw [tripleCubeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht hwt
    exact hw (Finset.mem_image.mpr ⟨t, ht, hwt⟩)
  have hshift : ∀ u : Fin d → ℤ,
      ∑ z ∈ Q, (tripleCubeCount h P (z + u) : ℝ) ^ 2 ≤
        ∑ z ∈ Q, (tripleCubeCount h P z : ℝ) ^ 2 := by
    intro u
    calc
      ∑ z ∈ Q, (tripleCubeCount h P (z + u) : ℝ) ^ 2
        = ∑ w ∈ Q.image (· + u), (tripleCubeCount h P w : ℝ) ^ 2 := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact add_right_cancel hab
      _ = ∑ w ∈ (Q.image (· + u)) ∩ Q, (tripleCubeCount h P w : ℝ) ^ 2 := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left fun w _ hw ↦ ?_
          have hnotQ : w ∉ Q := fun hQ ↦ hw (Finset.mem_inter.mpr ⟨by assumption, hQ⟩)
          simp [hzero_out w hnotQ]
      _ ≤ ∑ w ∈ Q, (tripleCubeCount h P w : ℝ) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right ?_
          intro _ _ _
          positivity
  have hper_u : ∀ u ∈ offsets,
      ∑ z ∈ Q, (tripleCubeCount h P (z + u) : ℝ) * (tripleCubeCount h P z : ℝ) ≤
        ∑ z ∈ Q, (tripleCubeCount h P z : ℝ) ^ 2 := by
    intro u _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Q
      (fun z ↦ (tripleCubeCount h P (z + u) : ℝ)) (fun z ↦ (tripleCubeCount h P z : ℝ))
    have h1 : (∑ z ∈ Q, (tripleCubeCount h P (z + u) : ℝ) * (tripleCubeCount h P z : ℝ)) ^ 2 ≤
        (∑ z ∈ Q, (tripleCubeCount h P z : ℝ) ^ 2) ^ 2 := by
      calc
        _ ≤ (∑ z ∈ Q, (tripleCubeCount h P (z + u) : ℝ) ^ 2) *
              (∑ z ∈ Q, (tripleCubeCount h P z : ℝ) ^ 2) := hcs
        _ ≤ (∑ z ∈ Q, (tripleCubeCount h P z : ℝ) ^ 2) *
              (∑ z ∈ Q, (tripleCubeCount h P z : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (hshift u) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = (∑ z ∈ Q, (tripleCubeCount h P z : ℝ) ^ 2) ^ 2 := (sq _).symm
    have hnn2 : 0 ≤ ∑ z ∈ Q, (tripleCubeCount h P z : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  calc
    (thickenedThreeEnergy r P : ℝ)
      ≤ ∑ u ∈ offsets, ∑ z ∈ Q,
          (tripleCubeCount h P (z + u) : ℝ) * (tripleCubeCount h P z : ℝ) := hreal
    _ ≤ ∑ _u ∈ offsets, ∑ z ∈ Q, (tripleCubeCount h P z : ℝ) ^ 2 :=
        Finset.sum_le_sum hper_u
    _ = (offsets.card : ℝ) * ∑ z ∈ Q, (tripleCubeCount h P z : ℝ) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (((2 * (⌈r / h⌉₊ + 1) + 1 : ℕ) ^ d : ℕ) : ℝ) *
          ∑ z ∈ activeTripleCubes h P, (tripleCubeCount h P z : ℝ) ^ 2 := by
        rw [hoff_card]

/-- **Cauchy–Schwarz cube-counting lower bound for thickened 3-energy**: if $h > 0$,
$\sqrt{d}\, h \le r$, and $P$ occupies at least one active triple cube, then pairs of triples
in the same $h$-grid cube contribute to `thickenedThreeEnergy r P`, giving
$(\# P)^6 / \# \mathcal{Q}_h(P) \le \mathrm{E}_{3, r}(P)$. -/
theorem card_pow_six_div_le_thickenedThreeEnergy {h r : ℝ} (hh : 0 < h)
    (hr : Real.sqrt d * h ≤ r) {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hQ : 0 < (activeTripleCubes h P).card) :
    (P.card : ℝ) ^ 6 / ((activeTripleCubes h P).card : ℝ) ≤ (thickenedThreeEnergy r P : ℝ) := by
  classical
  set Q := activeTripleCubes h P
  set T := P ×ˢ P ×ˢ P
  let idx : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      (Fin d → ℤ) :=
    fun p ↦ gridIndex h (p.1 + p.2.1 + p.2.2)
  have hsub :
      (Q.biUnion fun z ↦ (T.filter fun t ↦ idx t = z) ×ˢ (T.filter fun t ↦ idx t = z)) ⊆
        @Finset.filter ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d)) ×
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
          (fun q ↦ ‖(q.1.1 + q.1.2.1 + q.1.2.2) - (q.2.1 + q.2.2.1 + q.2.2.2)‖ ≤ r)
          (Classical.decPred _) (T ×ˢ T) := by
    intro ⟨t₁, t₂⟩ hmem
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter] at hmem ⊢
    rcases hmem with ⟨z, -, ⟨ht₁, hz₁⟩, ⟨ht₂, hz₂⟩⟩
    refine ⟨⟨ht₁, ht₂⟩, ?_⟩
    set s₁ := t₁.1 + t₁.2.1 + t₁.2.2
    set s₂ := t₂.1 + t₂.2.1 + t₂.2.2
    have h1 : ‖s₁ - gridCenter h z‖ ≤ (Real.sqrt d / 2) * h := norm_sub_gridCenter_le hh hz₁
    have h2 : ‖s₂ - gridCenter h z‖ ≤ (Real.sqrt d / 2) * h := norm_sub_gridCenter_le hh hz₂
    calc
      ‖s₁ - s₂‖ = ‖(s₁ - gridCenter h z) - (s₂ - gridCenter h z)‖ := by abel_nf
      _ ≤ ‖s₁ - gridCenter h z‖ + ‖s₂ - gridCenter h z‖ := norm_sub_le _ _
      _ ≤ (Real.sqrt d / 2) * h + (Real.sqrt d / 2) * h := add_le_add h1 h2
      _ = Real.sqrt d * h := by ring
      _ ≤ r := hr
  have hsum_sq_le : ∑ z ∈ Q, (tripleCubeCount h P z : ℝ) ^ 2 ≤ (thickenedThreeEnergy r P : ℝ) := by
    have hnat : ∑ z ∈ Q, tripleCubeCount h P z ^ 2 ≤ thickenedThreeEnergy r P := by
      rw [thickenedThreeEnergy_eq_card_prod]
      calc
        ∑ z ∈ Q, tripleCubeCount h P z ^ 2
          = ∑ z ∈ Q, ((T.filter fun t ↦ idx t = z) ×ˢ (T.filter fun t ↦ idx t = z)).card := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.card_product, sq, tripleCubeCount_def]
        _ = (Q.biUnion fun z ↦
              (T.filter fun t ↦ idx t = z) ×ˢ (T.filter fun t ↦ idx t = z)).card := by
            symm
            refine Finset.card_biUnion fun z₁ _ z₂ _ hne ↦ Finset.disjoint_left.mpr fun q h1 h2 ↦ ?_
            simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
            exact hne (h1.1.2.symm.trans h2.1.2)
        _ ≤ _ := Finset.card_le_card hsub
    exact_mod_cast hnat
  have hsum_eq : ∑ z ∈ Q, (tripleCubeCount h P z : ℝ) = (P.card : ℝ) ^ 3 := by
    exact_mod_cast sum_tripleCubeCount_eq_card_cube h P
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Q
    (fun _ ↦ (1 : ℝ)) (fun z ↦ (tripleCubeCount h P z : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsum_eq] at hcs
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast hQ
  rw [div_le_iff₀ hQ_pos]
  calc
    (P.card : ℝ) ^ 6 = ((P.card : ℝ) ^ 3) ^ 2 := by ring
    _ ≤ (Q.card : ℝ) * ∑ z ∈ Q, (tripleCubeCount h P z : ℝ) ^ 2 := hcs
    _ ≤ (Q.card : ℝ) * (thickenedThreeEnergy r P : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_sq_le hQ_pos.le
    _ = (thickenedThreeEnergy r P : ℝ) * (Q.card : ℝ) := mul_comm _ _

end GridCubes

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Explicit positive witness on `ℝ`: for `{0, 1}`, the exact 3-energy equals `20`
(the sum of squares of triple-sum counts `1² + 3² + 3² + 1² = 20`). -/
private theorem exactThreeEnergy_pair_zero_one_witness :
    exactThreeEnergy ({(0 : ℝ), 1} : Finset ℝ) = 20 := by
  rw [exactThreeEnergy_eq_sum_sq]
  have himg :
      (({(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} : Finset (ℝ × ℝ × ℝ)).image
        fun t ↦ t.1 + t.2.1 + t.2.2) = {0, 1, 2, 3} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, rfl⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        norm_num
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨(0, 0, 0), by simp, by norm_num⟩
      · exact ⟨(1, 0, 0), by simp, by norm_num⟩
      · exact ⟨(1, 1, 0), by simp, by norm_num⟩
      · exact ⟨(1, 1, 1), by simp, by norm_num⟩
  rw [himg]
  have hsum :
      ∑ q ∈ ({(0 : ℝ), 1, 2, 3} : Finset ℝ),
        (({(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} : Finset (ℝ × ℝ × ℝ)).filter
          fun t ↦ t.1 + t.2.1 + t.2.2 = q).card ^ 2 =
      ((({(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} : Finset (ℝ × ℝ × ℝ)).filter
          fun t ↦ t.1 + t.2.1 + t.2.2 = 0).card ^ 2) +
      ((({(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} : Finset (ℝ × ℝ × ℝ)).filter
          fun t ↦ t.1 + t.2.1 + t.2.2 = 1).card ^ 2) +
      ((({(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} : Finset (ℝ × ℝ × ℝ)).filter
          fun t ↦ t.1 + t.2.1 + t.2.2 = 2).card ^ 2) +
      ((({(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} : Finset (ℝ × ℝ × ℝ)).filter
          fun t ↦ t.1 + t.2.1 + t.2.2 = 3).card ^ 2) := by
    simp only [Finset.sum_insert (by norm_num : (0 : ℝ) ∉ ({1, 2, 3} : Finset ℝ)),
      Finset.sum_insert (by norm_num : (1 : ℝ) ∉ ({2, 3} : Finset ℝ)),
      Finset.sum_insert (by norm_num : (2 : ℝ) ∉ ({3} : Finset ℝ)),
      Finset.sum_singleton]
    ring
  rw [hsum]
  have hc0 : (({(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} : Finset (ℝ × ℝ × ℝ)).filter
      fun t ↦ t.1 + t.2.1 + t.2.2 = 0).card = 1 := by
    have heq : (({(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} : Finset (ℝ × ℝ × ℝ)).filter
        fun t ↦ t.1 + t.2.1 + t.2.2 = 0) = {(0, 0, 0)} := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb, hc⟩, h⟩
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
          norm_num at h
        simp
      · rintro ⟨rfl, rfl, rfl⟩
        norm_num
    rw [heq, Finset.card_singleton]
  have hc1 : (({(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} : Finset (ℝ × ℝ × ℝ)).filter
      fun t ↦ t.1 + t.2.1 + t.2.2 = 1).card = 3 := by
    have heq : (({(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} : Finset (ℝ × ℝ × ℝ)).filter
        fun t ↦ t.1 + t.2.1 + t.2.2 = 1) = {(1, 0, 0), (0, 1, 0), (0, 0, 1)} := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb, hc⟩, h⟩
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
          norm_num at h <;> simp
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
    rw [heq]
    simp [Finset.card_insert_of_notMem]
  have hc2 : (({(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} : Finset (ℝ × ℝ × ℝ)).filter
      fun t ↦ t.1 + t.2.1 + t.2.2 = 2).card = 3 := by
    have heq : (({(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} : Finset (ℝ × ℝ × ℝ)).filter
        fun t ↦ t.1 + t.2.1 + t.2.2 = 2) = {(1, 1, 0), (1, 0, 1), (0, 1, 1)} := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb, hc⟩, h⟩
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
          norm_num at h <;> simp
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
    rw [heq]
    simp [Finset.card_insert_of_notMem]
  have hc3 : (({(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} : Finset (ℝ × ℝ × ℝ)).filter
      fun t ↦ t.1 + t.2.1 + t.2.2 = 3).card = 1 := by
    have heq : (({(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1} : Finset (ℝ × ℝ × ℝ)).filter
        fun t ↦ t.1 + t.2.1 + t.2.2 = 3) = {(1, 1, 1)} := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb, hc⟩, h⟩
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
          norm_num at h
        simp
      · rintro ⟨rfl, rfl, rfl⟩
        norm_num
    rw [heq, Finset.card_singleton]
  rw [hc0, hc1, hc2, hc3]
  norm_num

/-- Explicit thickened 3-energy witness on `ℝ`: at radius `r = 0`, `thickenedThreeEnergy 0 {0, 1} =
20`, while at radius `r = 3`, all `2 ^ 6 = 64` 6-tuples contribute. -/
private theorem thickenedThreeEnergy_pair_zero_one_witness :
    thickenedThreeEnergy 0 ({(0 : ℝ), 1} : Finset ℝ) = 20 ∧
      thickenedThreeEnergy 3 ({(0 : ℝ), 1} : Finset ℝ) = 64 := by
  refine ⟨?_, ?_⟩
  · rw [thickenedThreeEnergy_zero_eq_exactThreeEnergy, exactThreeEnergy_pair_zero_one_witness]
  · classical
    rw [thickenedThreeEnergy_def]
    have hfilt :
        @Finset.filter (Fin 6 → ℝ) (fun p ↦ ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ 3)
          (Classical.decPred _) (Fintype.piFinset fun _ : Fin 6 ↦ ({(0 : ℝ), 1} : Finset ℝ)) =
        Fintype.piFinset fun _ : Fin 6 ↦ ({(0 : ℝ), 1} : Finset ℝ) := by
      rw [Finset.filter_eq_self]
      intro p hp
      rw [Fintype.mem_piFinset] at hp
      have hb : ∀ i : Fin 6, 0 ≤ p i ∧ p i ≤ 1 := fun i ↦ by
        rcases Finset.mem_insert.mp (hp i) with h | h
        · rw [h]; norm_num
        · rw [Finset.mem_singleton.mp h]; norm_num
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2, (hb 2).1, (hb 2).2,
        (hb 3).1, (hb 3).2, (hb 4).1, (hb 4).2, (hb 5).1, (hb 5).2]
    rw [hfilt, Fintype.card_piFinset]
    simp

end Witnesses

end PaperLib.Metric
