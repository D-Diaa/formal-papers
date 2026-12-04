module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Real.Sqrt
import PaperLib.Combinatorics.Configuration.BezoutLines
import PaperLib.Combinatorics.Configuration.ElekesSharir
import PaperLib.Combinatorics.Configuration.LineIncidences3D
import PaperLib.Combinatorics.Configuration.QuadricRulings

/-!
# Planar Distinct Distances and the Guth–Katz Theorem

Establishes the pairwise distance set `PaperLib.Configuration.distSet` and off-diagonal distinct
distance set `PaperLib.Configuration.distinctDistances` on any `[Dist α]`, develops their
combinatorial, metric, and isometry invariance API, proves exact and linear lower bounds for base
cases and collinear point configurations together with singleton and pseudometric sharpness
counterexamples, and proves the Guth–Katz planar distinct distances theorem (2015)
`PaperLib.Configuration.guth_katz_distinctDistances` together with its corollaries under standard
Lean axioms via the Elekes–Sharir reduction and the 3D `k`-rich points bound.

## Main definitions

- `PaperLib.Configuration.distSet`: full pairwise distance set $\{d(x, y) : x, y \in P\}$.
- `PaperLib.Configuration.distinctDistances`: off-diagonal distinct distance set
  $\{d(x, y) : x, y \in P,\, x \neq y\}$.

## Main results

- **Combinatorial, metric, and isometry API**:
  `PaperLib.Configuration.distSet_def`, `PaperLib.Configuration.distinctDistances_def`,
  `PaperLib.Configuration.mem_distSet_iff`, `PaperLib.Configuration.mem_distinctDistances_iff`,
  `PaperLib.Configuration.dist_mem_distSet`, `PaperLib.Configuration.dist_mem_distinctDistances`,
  `PaperLib.Configuration.distSet_empty`, `PaperLib.Configuration.distinctDistances_empty`,
  `PaperLib.Configuration.distinctDistances_singleton`, `PaperLib.Configuration.distSet_singleton`,
  `PaperLib.Configuration.distinctDistances_subset_distSet`, `PaperLib.Configuration.distSet_mono`,
  `PaperLib.Configuration.distinctDistances_mono`,
  `PaperLib.Configuration.one_le_card_distinctDistances`,
  `PaperLib.Configuration.distSet_eq_insert_zero`, `PaperLib.Configuration.distinctDistances_pair`,
  `PaperLib.Configuration.card_distinctDistances_pair`,
  `PaperLib.Configuration.card_distinctDistances_le_choose_two`,
  `PaperLib.Configuration.distSet_map_isometry`,
  `PaperLib.Configuration.distinctDistances_map_isometry`,
  `PaperLib.Configuration.distSet_image_isometry`,
  `PaperLib.Configuration.zero_notMem_distinctDistances`,
  `PaperLib.Configuration.pos_of_mem_distinctDistances`,
  `PaperLib.Configuration.card_distSet_eq_card_distinctDistances_add_one`,
  `PaperLib.Configuration.distinctDistances_image_isometry`.
- **Collinear linear and exact bounds**:
  `PaperLib.Configuration.sub_one_le_card_distinctDistances_real`,
  `PaperLib.Configuration.card_distinctDistances_range_cast`,
  `PaperLib.Configuration.distinctDistances_image_add_smul`,
  `PaperLib.Configuration.sub_one_le_card_distinctDistances_add_smul`,
  `PaperLib.Configuration.sub_one_le_card_distinctDistances_affineLine`,
  `PaperLib.Configuration.mul_div_log_le_card_distinctDistances_affineLine`.
- **Sharpness counterexamples**:
  `PaperLib.Configuration.not_exists_pos_distinctDistances_at_singleton`,
  `PaperLib.Configuration.exists_pseudoMetricSpace_distinctDistances_le_one`,
  `PaperLib.Configuration.not_exists_pos_distinctDistances_pseudoMetricSpace`.
- **Guth–Katz planar distinct distances theorem and corollaries**:
  `PaperLib.Configuration.guth_katz_distinctDistances`,
  `PaperLib.Configuration.guth_katz_distSet`,
  `PaperLib.Configuration.guth_katz_distSet_nonempty`,
  `PaperLib.Configuration.guth_katz_distinctDistances_of_isometry`.

## References

- L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. (2) **181** (2015), no. 1, 155–190, doi:10.4007/annals.2015.181.1.2.
- L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*,
  Combin. Probab. Comput. **6** (1997), no. 3, 353–358, doi:10.1017/S0963548397002976.
- J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics, vol. 212,
  Springer, New York, 2002, doi:10.1007/978-1-4613-0039-7.
- L. Guth, *Polynomial Methods in Combinatorics*, University Lecture Series, vol. 64,
  American Mathematical Society, Providence, RI, 2016, doi:10.1090/ulect/064.
-/

public section

namespace PaperLib.Configuration

open Finset

/-! ### 1. Pairwise and Off-Diagonal Distance Sets -/

section DistAPI

variable {α : Type*} [Dist α]

/-- Full pairwise distance set $\{d(x, y) : x, y \in P\}$ of a finite set `P : Finset α`,
including diagonal self-distances $d(x, x)$ when $P$ is nonempty. -/
noncomputable def distSet (P : Finset α) : Finset ℝ := by
  classical exact (P ×ˢ P).image fun pq ↦ dist pq.1 pq.2

/-- Off-diagonal distinct distance set $\{d(x, y) : x, y \in P,\, x \neq y\}$ of a finite set
`P : Finset α`. In a metric space, every element of `distinctDistances P` is strictly positive. -/
noncomputable def distinctDistances (P : Finset α) : Finset ℝ := by
  classical exact P.offDiag.image fun pq ↦ dist pq.1 pq.2

/-- Definitional expansion of `PaperLib.Configuration.distSet`. -/
theorem distSet_def [DecidableEq ℝ] (P : Finset α) :
    distSet P = (P ×ˢ P).image fun pq ↦ dist pq.1 pq.2 := by
  unfold distSet
  ext r
  simp

/-- Definitional expansion of `PaperLib.Configuration.distinctDistances`. -/
theorem distinctDistances_def [DecidableEq ℝ] (P : Finset α) :
    distinctDistances P = P.offDiag.image fun pq ↦ dist pq.1 pq.2 := by
  unfold distinctDistances
  ext r
  simp

/-- Membership characterization for `PaperLib.Configuration.distSet`. -/
@[grind =]
theorem mem_distSet_iff {P : Finset α} {r : ℝ} :
    r ∈ distSet P ↔ ∃ x ∈ P, ∃ y ∈ P, dist x y = r := by
  classical
  simp only [distSet_def, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨hx, hy⟩, hd⟩ ↦ ⟨x, hx, y, hy, hd⟩,
    fun ⟨x, hx, y, hy, hd⟩ ↦ ⟨x, y, ⟨hx, hy⟩, hd⟩⟩

/-- Membership characterization for `PaperLib.Configuration.distinctDistances`. -/
@[grind =]
theorem mem_distinctDistances_iff {P : Finset α} {r : ℝ} :
    r ∈ distinctDistances P ↔ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ dist x y = r := by
  classical
  simp only [distinctDistances_def, mem_image, mem_offDiag, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨hx, hy, hne⟩, hd⟩ ↦ ⟨x, hx, y, hy, hne, hd⟩,
    fun ⟨x, hx, y, hy, hne, hd⟩ ↦ ⟨x, y, ⟨hx, hy, hne⟩, hd⟩⟩

/-- Any pair of points `x, y ∈ P` contributes `dist x y` to `distSet P`. -/
theorem dist_mem_distSet {P : Finset α} {x y : α} (hx : x ∈ P) (hy : y ∈ P) :
    dist x y ∈ distSet P :=
  mem_distSet_iff.mpr ⟨x, hx, y, hy, rfl⟩

/-- Any pair of distinct points `x, y ∈ P` (`x ≠ y`) contributes `dist x y` to
`distinctDistances P`. -/
theorem dist_mem_distinctDistances {P : Finset α} {x y : α} (hx : x ∈ P) (hy : y ∈ P)
    (hne : x ≠ y) : dist x y ∈ distinctDistances P :=
  mem_distinctDistances_iff.mpr ⟨x, hx, y, hy, hne, rfl⟩

/-- The full pairwise distance set of the empty `Finset` is empty. -/
@[simp, grind =]
theorem distSet_empty : distSet (∅ : Finset α) = ∅ := by
  ext r
  simp [mem_distSet_iff]

/-- The off-diagonal distinct distance set of the empty `Finset` is empty. -/
@[simp, grind =]
theorem distinctDistances_empty : distinctDistances (∅ : Finset α) = ∅ := by
  ext r
  simp [mem_distinctDistances_iff]

/-- A singleton `Finset` determines zero off-diagonal distinct distances. -/
@[simp, grind =]
theorem distinctDistances_singleton (a : α) : distinctDistances ({a} : Finset α) = ∅ := by
  ext r
  simp [mem_distinctDistances_iff]

/-- Every off-diagonal distance belongs to the full distance set `distSet P`. -/
theorem distinctDistances_subset_distSet (P : Finset α) : distinctDistances P ⊆ distSet P := by
  intro r hr
  rcases mem_distinctDistances_iff.mp hr with ⟨x, hx, y, hy, _, rfl⟩
  exact dist_mem_distSet hx hy

/-- Monotonicity of `PlanarIncidence.distSet` under subset inclusion. -/
theorem distSet_mono {P₁ P₂ : Finset α} (h : P₁ ⊆ P₂) : distSet P₁ ⊆ distSet P₂ := by
  intro r hr
  rcases mem_distSet_iff.mp hr with ⟨x, hx, y, hy, rfl⟩
  exact dist_mem_distSet (h hx) (h hy)

/-- Monotonicity of `PlanarIncidence.distinctDistances` under subset inclusion. -/
theorem distinctDistances_mono {P₁ P₂ : Finset α} (h : P₁ ⊆ P₂) :
    distinctDistances P₁ ⊆ distinctDistances P₂ := by
  intro r hr
  rcases mem_distinctDistances_iff.mp hr with ⟨x, hx, y, hy, hne, rfl⟩
  exact dist_mem_distinctDistances (h hx) (h hy) hne

/-- Any finite set of at least two elements determines at least one off-diagonal distance. -/
theorem one_le_card_distinctDistances {P : Finset α} (hP : 2 ≤ P.card) :
    1 ≤ (distinctDistances P).card := by
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (by omega : 1 < P.card)
  exact card_pos.mpr ⟨dist x y, dist_mem_distinctDistances hx hy hne⟩

end DistAPI

section PseudoMetricAPI

variable {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

/-- The full pairwise distance set of a singleton in a pseudometric space is `{0}`. -/
@[simp, grind =]
theorem distSet_singleton (a : α) : distSet ({a} : Finset α) = {0} := by
  ext r
  simp [mem_distSet_iff, eq_comm]

/-- For any nonempty finite set `P` in a pseudometric space, `distSet P` is obtained from
`distinctDistances P` by adjoining `0`. -/
theorem distSet_eq_insert_zero [DecidableEq ℝ] {P : Finset α} (hP : P.Nonempty) :
    distSet P = insert 0 (distinctDistances P) := by
  ext r
  simp only [mem_distSet_iff, mem_insert, mem_distinctDistances_iff]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    by_cases hxy : x = y
    · subst hxy
      exact Or.inl (dist_self x)
    · exact Or.inr ⟨x, hx, y, hy, hxy, rfl⟩
  · rintro (rfl | ⟨x, hx, y, hy, _, rfl⟩)
    · obtain ⟨x, hx⟩ := hP
      exact ⟨x, hx, x, hx, dist_self x⟩
    · exact ⟨x, hx, y, hy, rfl⟩

/-- The off-diagonal distance set of a pair of distinct points `{a, b}` in a pseudometric space is
the singleton `{dist a b}`. -/
theorem distinctDistances_pair [DecidableEq α] {a b : α} (hab : a ≠ b) :
    distinctDistances ({a, b} : Finset α) = {dist a b} := by
  ext r
  simp only [mem_distinctDistances_iff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨x, hx | hx, y, hy | hy, hne, rfl⟩
    · exact (hne (hx.trans hy.symm)).elim
    · rw [hx, hy]
    · rw [hx, hy, dist_comm]
    · exact (hne (hx.trans hy.symm)).elim
  · rintro rfl
    exact ⟨a, Or.inl rfl, b, Or.inr rfl, hab, rfl⟩

/-- Two distinct points in a pseudometric space determine exactly one off-diagonal distance. -/
theorem card_distinctDistances_pair [DecidableEq α] {a b : α} (hab : a ≠ b) :
    (distinctDistances ({a, b} : Finset α)).card = 1 := by
  rw [distinctDistances_pair hab, card_singleton]

/-- Upper bound $|D(P)| \le \binom{|P|}{2}$ in any pseudometric space: each unordered pair of
distinct points contributes at most one value $d(x, y) = d(y, x)$. -/
theorem card_distinctDistances_le_choose_two (P : Finset α) :
    (distinctDistances P).card ≤ P.card.choose 2 := by
  classical
  have htwo_le : 2 * (distinctDistances P).card ≤ P.offDiag.card := by
    rw [distinctDistances_def, card_eq_sum_card_image (fun pq : α × α ↦ dist pq.1 pq.2) P.offDiag,
      card_eq_sum_ones, mul_sum]
    refine sum_le_sum fun r hr ↦ ?_
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hr
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hxy
    have hsub : ({(x, y), (y, x)} : Finset (α × α)) ⊆
        P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = dist x y := by
      intro pq hpq
      simp only [mem_insert, mem_singleton] at hpq
      rcases hpq with rfl | rfl
      · exact mem_filter.mpr ⟨hxy, rfl⟩
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy, hx, hne.symm⟩, dist_comm y x⟩
    have hpair : ({(x, y), (y, x)} : Finset (α × α)).card = 2 :=
      card_pair fun h ↦ hne (congrArg Prod.fst h)
    simpa [hpair] using card_le_card hsub
  have hoff : P.offDiag.card = 2 * P.card.choose 2 := by
    rw [offDiag_card, Nat.choose_two_right]
    rcases P.card with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      have heven : 2 ∣ (m + 1) * m := (Nat.even_mul_pred_self (m + 1)).two_dvd
      rw [Nat.mul_div_cancel' heven, show (m + 1) * (m + 1) = (m + 1) * m + (m + 1) by ring]
      omega
  omega

/-- Isometric embeddings preserve `PaperLib.Configuration.distSet`. -/
theorem distSet_map_isometry {f : α ↪ β} (hf : Isometry f) (P : Finset α) :
    distSet (P.map f) = distSet P := by
  ext r
  simp [mem_distSet_iff, hf.dist_eq]

/-- Isometric embeddings preserve `PaperLib.Configuration.distinctDistances`. -/
theorem distinctDistances_map_isometry {f : α ↪ β} (hf : Isometry f) (P : Finset α) :
    distinctDistances (P.map f) = distinctDistances P := by
  ext r
  simp [mem_distinctDistances_iff, hf.dist_eq]

/-- Isometric maps preserve `PaperLib.Configuration.distSet` under `Finset.image`. -/
theorem distSet_image_isometry [DecidableEq β] {f : α → β} (hf : Isometry f) (P : Finset α) :
    distSet (P.image f) = distSet P := by
  ext r
  simp [mem_distSet_iff, hf.dist_eq]

end PseudoMetricAPI

section MetricAPI

variable {α β : Type*} [MetricSpace α] [PseudoMetricSpace β]

/-- In a metric space, `0` never belongs to the off-diagonal distance set
`distinctDistances P`. -/
theorem zero_notMem_distinctDistances (P : Finset α) : (0 : ℝ) ∉ distinctDistances P := by
  intro h0
  rcases mem_distinctDistances_iff.mp h0 with ⟨x, _, y, _, hne, hd⟩
  exact hne (dist_eq_zero.mp hd)

/-- Every off-diagonal distance of a finite set in a metric space is strictly positive. -/
theorem pos_of_mem_distinctDistances {P : Finset α} {r : ℝ} (hr : r ∈ distinctDistances P) :
    0 < r := by
  rcases mem_distinctDistances_iff.mp hr with ⟨x, _, y, _, hne, rfl⟩
  exact dist_pos.mpr hne

/-- For any nonempty finite set `P` in a metric space, `distSet P` has exactly one more element
(namely `0`) than `distinctDistances P`. -/
theorem card_distSet_eq_card_distinctDistances_add_one {P : Finset α} (hP : P.Nonempty) :
    (distSet P).card = (distinctDistances P).card + 1 := by
  classical
  rw [distSet_eq_insert_zero hP, card_insert_of_notMem (zero_notMem_distinctDistances P)]

/-- Isometric maps from a metric space preserve `PaperLib.Configuration.distinctDistances` under
`Finset.image`. -/
theorem distinctDistances_image_isometry [DecidableEq β] {f : α → β} (hf : Isometry f)
    (P : Finset α) : distinctDistances (P.image f) = distinctDistances P := by
  have heq : P.image f = P.map ⟨f, hf.injective⟩ := (map_eq_image ⟨f, hf.injective⟩ P).symm
  rw [heq, distinctDistances_map_isometry hf]

end MetricAPI

/-! ### 2. Collinear / One-Dimensional Exact and Linear Bounds (Under Standard Lean Axioms) -/

section CollinearBounds

/-- Every finite set `P : Finset ℝ` of `|P| ≥ 1` real numbers determines at least `|P| - 1`
distinct distances, realized by measuring from the minimum element of `P` to all remaining
elements. -/
theorem sub_one_le_card_distinctDistances_real {P : Finset ℝ} (hP : 1 ≤ P.card) :
    P.card - 1 ≤ (distinctDistances P).card := by
  classical
  have hne : P.Nonempty := card_pos.mp hP
  let m : ℝ := P.min' hne
  have hm : m ∈ P := P.min'_mem hne
  have hsub : (P.erase m).image (fun x ↦ dist m x) ⊆ distinctDistances P := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    exact dist_mem_distinctDistances hm (mem_of_mem_erase hx) (ne_of_mem_erase hx).symm
  have hinj : Set.InjOn (fun x : ℝ ↦ dist m x) (P.erase m : Set ℝ) := by
    intro x hx y hy hdist
    have hmx : m ≤ x := P.min'_le x (mem_of_mem_erase (mem_coe.mp hx))
    have hmy : m ≤ y := P.min'_le y (mem_of_mem_erase (mem_coe.mp hy))
    have hdx : dist m x = x - m := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmx)]
    have hdy : dist m y = y - m := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmy)]
    linarith
  calc P.card - 1
      = (P.erase m).card := (card_erase_of_mem hm).symm
    _ = ((P.erase m).image fun x ↦ dist m x).card := (card_image_of_injOn hinj).symm
    _ ≤ (distinctDistances P).card := card_le_card hsub

/-- The `n`-point arithmetic progression `{0, 1, …, n - 1} ⊆ ℝ` (`n ≥ 1`) determines
exact cardinality `n - 1` of distinct distances, demonstrating sharpness of the linear bound
`sub_one_le_card_distinctDistances_real`. -/
theorem card_distinctDistances_range_cast [DecidableEq ℝ] {n : ℕ} (hn : 1 ≤ n) :
    (distinctDistances ((Finset.range n).image (Nat.cast : ℕ → ℝ))).card = n - 1 := by
  let P : Finset ℝ := (Finset.range n).image (Nat.cast : ℕ → ℝ)
  have hcard : P.card = n := by
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
  apply le_antisymm
  · have hsub : distinctDistances P ⊆
        (Finset.range (n - 1)).image (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) := by
      intro r hr
      rcases mem_distinctDistances_iff.mp hr with ⟨x, hx, y, hy, hne, rfl⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      rw [mem_range] at hi hj
      have hij : i ≠ j := fun h ↦ hne (congrArg Nat.cast h)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine mem_image.mpr ⟨j - i - 1, mem_range.mpr (by omega), ?_⟩
        have hnat : j - i - 1 + 1 = j - i := by omega
        rw [hnat, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le)), Nat.cast_sub hlt.le]
      · refine mem_image.mpr ⟨i - j - 1, mem_range.mpr (by omega), ?_⟩
        have hnat : i - j - 1 + 1 = i - j := by omega
        rw [hnat, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hgt.le)), Nat.cast_sub hgt.le]
    calc (distinctDistances P).card
        ≤ ((Finset.range (n - 1)).image (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ))).card := card_le_card hsub
      _ ≤ (Finset.range (n - 1)).card := card_image_le
      _ = n - 1 := card_range (n - 1)
  · have hge : P.card - 1 ≤ (distinctDistances P).card :=
      sub_one_le_card_distinctDistances_real (hcard.symm ▸ hn)
    rwa [hcard] at hge

/-- Parametric unit-speed line parameterization `t ↦ p₀ + t • u` (`‖u‖ = 1`) preserves
`PaperLib.Configuration.distinctDistances`. -/
theorem distinctDistances_image_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (p₀ : E) {u : E} (hu : ‖u‖ = 1) (S : Finset ℝ) :
    distinctDistances (S.image fun t : ℝ ↦ p₀ + t • u) = distinctDistances S := by
  have hiso : Isometry (fun t : ℝ ↦ p₀ + t • u) := Isometry.of_dist_eq fun s t ↦ by
    rw [dist_eq_norm, Real.dist_eq, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs, hu, mul_one]
  exact distinctDistances_image_isometry hiso S

/-- Any finite subset `S.image (fun t ↦ p₀ + t • u)` along a unit-direction line (`‖u‖ = 1`) in a
real normed space determines at least `S.card - 1` distinct distances whenever `1 ≤ S.card`. -/
theorem sub_one_le_card_distinctDistances_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DecidableEq E] (p₀ : E) {u : E} (hu : ‖u‖ = 1) {S : Finset ℝ}
    (hS : 1 ≤ S.card) :
    S.card - 1 ≤ (distinctDistances (S.image fun t : ℝ ↦ p₀ + t • u)).card := by
  rw [distinctDistances_image_add_smul p₀ hu S]
  exact sub_one_le_card_distinctDistances_real hS

/-- Any finite set `P` of `|P| ≥ 1` collinear points contained in a one-dimensional affine line `ℓ`
(`Module.finrank ℝ ℓ.direction = 1`) of a real normed space determines at least `|P| - 1` distinct
distances. -/
theorem sub_one_le_card_distinctDistances_affineLine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Finset E} {ℓ : AffineSubspace ℝ E}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) (hPℓ : ∀ p ∈ P, p ∈ ℓ) (hP : 1 ≤ P.card) :
    P.card - 1 ≤ (distinctDistances P).card := by
  classical
  obtain ⟨p₀, hp₀P⟩ := card_pos.mp hP
  have hp₀ : p₀ ∈ ℓ := hPℓ p₀ hp₀P
  obtain ⟨v, hv0, hspan⟩ := (finrank_eq_one_iff' (K := ℝ) (V := ℓ.direction)).mp hℓ
  have hnorm_pos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr fun h ↦ hv0 (Subtype.ext h)
  let u : E := ‖(v : E)‖⁻¹ • (v : E)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hex : ∀ p : {x : E // x ∈ P}, ∃ t : ℝ, p₀ + t • u = p.1 := fun p ↦ by
    have hmem : p.1 - p₀ ∈ ℓ.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hPℓ p.1 p.2) hp₀
    obtain ⟨c, hc⟩ := hspan ⟨p.1 - p₀, hmem⟩
    refine ⟨c * ‖(v : E)‖, ?_⟩
    have hcu : (c * ‖(v : E)‖) • u = p.1 - p₀ := by
      dsimp only [u]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', mul_one]
      exact congrArg Subtype.val hc
    rw [hcu, add_sub_cancel]
  let coord : {x : E // x ∈ P} → ℝ := fun p ↦ Classical.choose (hex p)
  let f : ℝ → E := fun t ↦ p₀ + t • u
  have hf_iso : Isometry f := Isometry.of_dist_eq fun s t ↦ by
    dsimp only [f]
    rw [dist_eq_norm, Real.dist_eq, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs, hu, mul_one]
  let S : Finset ℝ := P.attach.image coord
  have hSf : S.image f = P := by
    dsimp only [S]
    rw [image_image]
    have hcomp : (f ∘ coord) = Subtype.val := funext fun p ↦ Classical.choose_spec (hex p)
    rw [hcomp, attach_image_val]
  have hScard : S.card = P.card := by
    have hcard_img : (S.image f).card = S.card := card_image_of_injective S hf_iso.injective
    rw [← hcard_img, hSf]
  have hlin := sub_one_le_card_distinctDistances_add_smul p₀ hu (hScard.symm ▸ hP)
  simpa [hScard, f, hSf] using hlin

/-- Explicit-constant Guth–Katz lower bound under standard Lean axioms for collinear point sets:
every finite set `P` of `|P| ≥ 2` points on an affine line `ℓ` satisfies
$$\frac{\log 2}{2} \cdot \frac{|P|}{\log |P|} \le |D(P)|.$$ -/
theorem mul_div_log_le_card_distinctDistances_affineLine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Finset E} {ℓ : AffineSubspace ℝ E}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) (hPℓ : ∀ p ∈ P, p ∈ ℓ) (hP : 2 ≤ P.card) :
    (Real.log 2 / 2) * (P.card : ℝ) / Real.log (P.card : ℝ) ≤
      ((distinctDistances P).card : ℝ) := by
  have hsub : P.card - 1 ≤ (distinctDistances P).card :=
    sub_one_le_card_distinctDistances_affineLine hℓ hPℓ (by omega)
  have hcard_two : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.log 2 ≤ Real.log (P.card : ℝ) :=
    Real.log_le_log (by positivity) hcard_two
  have hlogP_pos : 0 < Real.log (P.card : ℝ) := lt_of_lt_of_le hlog2_pos hlog_le
  have hdiv_le : (Real.log 2 / 2) * (P.card : ℝ) / Real.log (P.card : ℝ) ≤ (P.card : ℝ) / 2 := by
    rw [div_le_iff₀ hlogP_pos]
    have hprod : (P.card : ℝ) / 2 * Real.log 2 ≤ (P.card : ℝ) / 2 * Real.log (P.card : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    linarith
  have hhalf_le : (P.card : ℝ) / 2 ≤ ((P.card - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ P.card), Nat.cast_one]
    linarith
  have hsub_real : ((P.card - 1 : ℕ) : ℝ) ≤ ((distinctDistances P).card : ℝ) := by
    exact_mod_cast hsub
  linarith

end CollinearBounds

/-! ### 3. Hypothesis-Sharpness Counterexamples (Under Standard Lean Axioms) -/

section SharpnessWitnesses

/-- Sharpness of `2 ≤ P.card` for `PaperLib.Configuration.distinctDistances`: even with the
denominator guarded as `Real.log (max 2 |P|)`, no positive constant `c > 0` can satisfy
`c * |P| / log (max 2 |P|) ≤ |distinctDistances P|` over all nonempty planar point sets, as
witnessed by the singleton `{0}`. -/
theorem not_exists_pos_distinctDistances_at_singleton :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty →
        c * (P.card : ℝ) / Real.log (max 2 (P.card : ℝ)) ≤
          ((distinctDistances P).card : ℝ) := by
  rintro ⟨c, hc, hbound⟩
  have h0 := hbound ({0} : Finset (EuclideanSpace ℝ (Fin 2))) (singleton_nonempty 0)
  rw [card_singleton, Nat.cast_one, distinctDistances_singleton, card_empty, Nat.cast_zero,
    max_eq_left (by norm_num : (1 : ℝ) ≤ 2), mul_one] at h0
  have hpos : 0 < c / Real.log 2 := div_pos hc (Real.log_pos one_lt_two)
  linarith

/-- Sharpness of `[MetricSpace]` versus `[PseudoMetricSpace]`: for every `n ≥ 2`, `Fin n` equipped
with the zero pseudometric satisfies `(univ : Finset (Fin n)).card = n ≥ 2` while determining at
most one off-diagonal distance (`(distinctDistances univ).card ≤ 1`). -/
theorem exists_pseudoMetricSpace_distinctDistances_le_one {n : ℕ} (hn : 2 ≤ n) :
    ∃ inst : PseudoMetricSpace (Fin n),
      2 ≤ (Finset.univ : Finset (Fin n)).card ∧
        (Finset.univ : Finset (Fin n)).card = n ∧
        (@distinctDistances (Fin n) inst.toDist Finset.univ).card ≤ 1 := by
  classical
  let inst : PseudoMetricSpace (Fin n) :=
    PseudoMetricSpace.induced (fun _ : Fin n ↦ (0 : ℝ)) inferInstance
  refine ⟨inst, by simpa using hn, card_fin n, ?_⟩
  have hsub : @distinctDistances (Fin n) inst.toDist Finset.univ ⊆ {0} := by
    intro r hr
    rcases (@mem_distinctDistances_iff (Fin n) inst.toDist Finset.univ r).mp hr with
      ⟨x, _, y, _, _, rfl⟩
    exact mem_singleton.mpr (dist_self (0 : ℝ))
  exact (card_le_card hsub).trans (by simp)

private lemma sq_le_two_pow_of_four_le {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
    calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

/-- No Guth–Katz lower bound `c * |P| / log |P| ≤ |D(P)|` with `c > 0` holds uniformly across
finite subsets of pseudometric spaces when separation (`dist x y = 0 → x = y`) is omitted. -/
theorem not_exists_pos_distinctDistances_pseudoMetricSpace :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (inst : PseudoMetricSpace (Fin n)) (P : Finset (Fin n)),
        2 ≤ P.card →
          c * (P.card : ℝ) / Real.log (P.card : ℝ) ≤
            ((@distinctDistances (Fin n) inst.toDist P).card : ℝ) := by
  rintro ⟨c, hc, hbound⟩
  let k : ℕ := max 4 (Nat.ceil (1 / c) + 1)
  have hk4 : 4 ≤ k := le_max_left _ _
  have hkc : 1 / c < (k : ℝ) := by
    have hk_ge : Nat.ceil (1 / c) + 1 ≤ k := le_max_right _ _
    have hceil : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil (1 / c)
    have hk_cast : ((Nat.ceil (1 / c) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    push_cast at hk_cast
    linarith
  have hck : 1 < c * (k : ℝ) := by
    rwa [div_lt_iff₀ hc, mul_comm] at hkc
  let n : ℕ := 2 ^ k
  have hn2 : 2 ≤ n := by
    have h16 : 16 ≤ 2 ^ k := (Nat.pow_le_pow_left hk4 2).trans (sq_le_two_pow_of_four_le hk4)
    omega
  obtain ⟨inst, hcard2, hcard_eq, hdist_le⟩ :=
    exists_pseudoMetricSpace_distinctDistances_le_one hn2
  have hb := hbound n inst Finset.univ hcard2
  have hdist_real : ((@distinctDistances (Fin n) inst.toDist Finset.univ).card : ℝ) ≤ 1 := by
    exact_mod_cast hdist_le
  rw [hcard_eq] at hb
  have hn_cast : (n : ℝ) = (2 : ℝ) ^ k := by simp [n]
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le : Real.log (n : ℝ) ≤ (k : ℝ) := by
    rw [hn_cast, Real.log_pow]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hk_sq : (k : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast sq_le_two_pow_of_four_le hk4
  have hgt : Real.log (n : ℝ) < c * (n : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    calc Real.log (n : ℝ) ≤ (k : ℝ) := hlog_le
      _ = 1 * (k : ℝ) := (one_mul _).symm
      _ < (c * (k : ℝ)) * (k : ℝ) := mul_lt_mul_of_pos_right hck hk_pos
      _ = c * (k : ℝ) ^ 2 := by ring
      _ ≤ c * (n : ℝ) := mul_le_mul_of_nonneg_left hk_sq hc.le
  have hdiv_gt : 1 < c * (n : ℝ) / Real.log (n : ℝ) := (one_lt_div hlog_pos).mpr hgt
  linarith

end SharpnessWitnesses

/-! ### 4. Guth–Katz Planar Distinct Distances Theorem and Corollaries -/

section GuthKatz

/-- **Guth–Katz Planar Distinct Distances Theorem** (L. Guth and N. H. Katz, *On the Erdős distinct
distances problem in the plane*, Ann. of Math. (2) **181** (2015), no. 1, 155–190, Thm. 1.1,
doi:10.4007/annals.2015.181.1.2): there exists an absolute constant `c > 0` such that every finite
set `P` of `|P| ≥ 2` points in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` determines at least
`c * |P| / log |P|` positive distinct distances. -/
theorem guth_katz_distinctDistances :
    ∃ c : ℝ, 0 < c ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card →
        c * (P.card : ℝ) / Real.log (P.card : ℝ) ≤ ((distinctDistances P).card : ℝ) := by
  let C : ℝ := 4 * (10 : ℝ) ^ 16
  have hC : 0 < C := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 / (4 * (1 + 4 * C)), by positivity, fun P hP ↦ ?_⟩
  classical
  let L := elekesSharirLines P
  have hL_aff : ∀ ℓ ∈ L, IsAffineLine ℓ := by
    intro ℓ hℓ
    obtain ⟨p, _, q, _, rfl⟩ := mem_elekesSharirLines_iff.mp hℓ
    refine ⟨![(p 0 + q 0) / 2, (p 1 + q 1) / 2, 0],
      ![(q 1 - p 1) / 2, -(q 0 - p 0) / 2, 1], ?_,
      elekesSharirLine_eq_ray p q⟩
    intro h0
    have h2 := congrFun h0 2
    simp at h2
  have hplane : ∀ (a b c d : ℝ), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ∀ S : Finset (Set (Fin 3 → ℝ)), S ⊆ L →
        (∀ ℓ ∈ S, ∀ x ∈ ℓ, a * x 0 + b * x 1 + c * x 2 + d = 0) →
        S.card ≤ 4 * P.card := by
    intro a b c d habc S hS hvan
    exact (card_elekesSharirLines_in_plane_le P hS habc hvan).trans (by omega)
  have hquad : ∀ f : MvPolynomial (Fin 3) ℝ, IsDoublyRuledQuadric f →
      ∀ S : Finset (Set (Fin 3 → ℝ)), S ⊆ L →
        (∀ ℓ ∈ S, ∀ x ∈ ℓ, MvPolynomial.eval x f = 0) →
        S.card ≤ 4 * P.card := by
    intro f hf S hS hvan
    obtain ⟨R₁, R₂, hR₁_inf, hR₂_inf, hR₁_prop, hR₂_prop, hcov, hmeet₁, hmeet₂⟩ :=
      doublyRuledQuadric_rulings hf
    let S₁ := S.filter fun ℓ ↦ ℓ ∈ R₁
    let S₂ := S.filter fun ℓ ↦ ℓ ∈ R₂
    have hS_sub : S ⊆ S₁ ∪ S₂ := by
      intro ℓ hℓ
      rw [Finset.mem_union]
      rcases hcov ℓ (hL_aff ℓ (hS hℓ)) (hvan ℓ hℓ) with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨hℓ, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hℓ, h2⟩)
    have hS₁_le : S₁.card ≤ 2 * P.card :=
      card_elekesSharirLines_transversal_le P ((Finset.filter_subset _ _).trans hS) hR₂_inf
        (fun M hM ↦ (hR₂_prop M hM).1)
        (fun ℓ hℓ ↦ hmeet₁ ℓ (Finset.mem_filter.mp hℓ).2)
    have hS₂_le : S₂.card ≤ 2 * P.card :=
      card_elekesSharirLines_transversal_le P ((Finset.filter_subset _ _).trans hS) hR₁_inf
        (fun M hM ↦ (hR₁_prop M hM).1)
        (fun ℓ hℓ ↦ hmeet₂ ℓ (Finset.mem_filter.mp hℓ).2)
    calc S.card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hS_sub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le _ _
      _ ≤ 2 * P.card + 2 * P.card := add_le_add hS₁_le hS₂_le
      _ = 4 * P.card := by ring
  have hrich : ∀ k : ℕ, 2 ≤ k → k ≤ P.card →
      ((richPoints3D (elekesSharirLines P) k).card : ℝ) ≤
        C * (P.card : ℝ) ^ 3 / (k : ℝ) ^ 2 := by
    intro k hk hkP
    have h3d := card_richPoints3D_le_of_plane_quadric_bound L hL_aff (4 * P.card) hplane hquad hk
    have hLcard : (L.card : ℝ) = (P.card : ℝ) ^ 2 := by
      have : L.card = P.card ^ 2 := card_elekesSharirLines P
      exact_mod_cast this
    have hsqrt : Real.sqrt (L.card : ℝ) = (P.card : ℝ) := by
      rw [hLcard, Real.sqrt_sq (Nat.cast_nonneg _)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkP_r : (k : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hkP
    have hP0 : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
    have ht1 : (L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 =
        (P.card : ℝ) ^ 3 / (k : ℝ) ^ 2 := by
      rw [hsqrt, hLcard]; ring
    have ht2 : (L.card : ℝ) * ((4 * P.card : ℕ) : ℝ) / (k : ℝ) ^ 3 ≤
        2 * ((P.card : ℝ) ^ 3 / (k : ℝ) ^ 2) := by
      rw [hLcard, Nat.cast_mul, Nat.cast_ofNat]
      have hdiv : (4 : ℝ) / (k : ℝ) ≤ 2 := by rw [div_le_iff₀ hk_pos]; linarith
      have hrew : (P.card : ℝ) ^ 2 * (4 * (P.card : ℝ)) / (k : ℝ) ^ 3 =
          ((4 : ℝ) / (k : ℝ)) * ((P.card : ℝ) ^ 3 / (k : ℝ) ^ 2) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hdiv (by positivity)
    have ht3 : (L.card : ℝ) / (k : ℝ) ≤ (P.card : ℝ) ^ 3 / (k : ℝ) ^ 2 := by
      rw [hLcard]
      have hrew : (P.card : ℝ) ^ 2 / (k : ℝ) =
          ((k : ℝ) * (P.card : ℝ) ^ 2) / (k : ℝ) ^ 2 := by field_simp
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      calc (k : ℝ) * (P.card : ℝ) ^ 2 ≤ (P.card : ℝ) * (P.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hkP_r (sq_nonneg _)
        _ = (P.card : ℝ) ^ 3 := by ring
    have hsum : (L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
        (L.card : ℝ) * ((4 * P.card : ℕ) : ℝ) / (k : ℝ) ^ 3 +
        (L.card : ℝ) / (k : ℝ) ≤ 4 * ((P.card : ℝ) ^ 3 / (k : ℝ) ^ 2) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 16)
    have hrhs : (10 : ℝ) ^ 16 * (4 * ((P.card : ℝ) ^ 3 / (k : ℝ) ^ 2)) =
        C * (P.card : ℝ) ^ 3 / (k : ℝ) ^ 2 := by
      dsimp only [C]; ring
    exact h3d.trans (hrhs ▸ hmul)
  have hmain := distinctDistances_lower_of_richPoints3D_bound P hP hC hrich
  simpa [distinctDistances_def] using hmain

/-- **Guth–Katz Lower Bound for Full Distance Sets (`2 ≤ |P|`)**: there exists an absolute constant
`c > 0` such that every finite set `P ⊆ EuclideanSpace ℝ (Fin 2)` with `2 ≤ P.card` satisfies
`c * |P| / log |P| ≤ |distSet P|`. -/
theorem guth_katz_distSet :
    ∃ c : ℝ, 0 < c ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card →
        c * (P.card : ℝ) / Real.log (P.card : ℝ) ≤ ((distSet P).card : ℝ) := by
  obtain ⟨c, hc, hgk⟩ := guth_katz_distinctDistances
  refine ⟨c, hc, fun P hP ↦ (hgk P hP).trans ?_⟩
  exact_mod_cast card_le_card (distinctDistances_subset_distSet P)

/-- **Guth–Katz Lower Bound for All Nonempty Planar Point Sets**: there exists an absolute constant
`c > 0` such that every nonempty finite set `P ⊆ EuclideanSpace ℝ (Fin 2)` satisfies
`c * |P| / log (max 2 |P|) ≤ |distSet P|`. -/
theorem guth_katz_distSet_nonempty :
    ∃ c : ℝ, 0 < c ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty →
        c * (P.card : ℝ) / Real.log (max 2 (P.card : ℝ)) ≤ ((distSet P).card : ℝ) := by
  obtain ⟨c₀, hc₀, hgk⟩ := guth_katz_distSet
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨min c₀ (Real.log 2), lt_min hc₀ hlog2, fun P hP ↦ ?_⟩
  have h1 : 1 ≤ P.card := card_pos.mpr hP
  rcases eq_or_lt_of_le h1 with hcard1 | hcard2
  · obtain ⟨a, rfl⟩ := card_eq_one.mp hcard1.symm
    rw [card_singleton, Nat.cast_one, distSet_singleton, card_singleton, Nat.cast_one,
      max_eq_left (by norm_num : (1 : ℝ) ≤ 2), mul_one]
    exact (div_le_one hlog2).mpr (min_le_right c₀ (Real.log 2))
  · have h2 : 2 ≤ P.card := hcard2
    have h2_real : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast h2
    rw [max_eq_right h2_real]
    have hlog_pos : 0 < Real.log (P.card : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < P.card))
    have hle : min c₀ (Real.log 2) * (P.card : ℝ) / Real.log (P.card : ℝ) ≤
        c₀ * (P.card : ℝ) / Real.log (P.card : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hlog_pos.le
      exact mul_le_mul_of_nonneg_right (min_le_left c₀ (Real.log 2)) (Nat.cast_nonneg _)
    exact hle.trans (hgk P h2)

/-- **Isometry-Invariant Guth–Katz Theorem**: there exists an absolute constant `c > 0` such that
for any metric space `α` admitting an isometric map `f : α → EuclideanSpace ℝ (Fin 2)`, every
finite set `P : Finset α` with `2 ≤ P.card` determines at least `c * |P| / log |P|` distinct
distances. -/
theorem guth_katz_distinctDistances_of_isometry :
    ∃ c : ℝ, 0 < c ∧
      ∀ {α : Type*} [MetricSpace α] {f : α → EuclideanSpace ℝ (Fin 2)},
        Isometry f → ∀ P : Finset α, 2 ≤ P.card →
          c * (P.card : ℝ) / Real.log (P.card : ℝ) ≤ ((distinctDistances P).card : ℝ) := by
  obtain ⟨c, hc, hgk⟩ := guth_katz_distinctDistances
  refine ⟨c, hc, fun {α} _ {f} hf P hP ↦ ?_⟩
  let e : α ↪ EuclideanSpace ℝ (Fin 2) := ⟨f, hf.injective⟩
  have hcard : (P.map e).card = P.card := card_map e
  have hdist : distinctDistances (P.map e) = distinctDistances P :=
    distinctDistances_map_isometry hf P
  simpa [hcard, hdist] using hgk (P.map e) (hcard.symm ▸ hP)

end GuthKatz

end PaperLib.Configuration
